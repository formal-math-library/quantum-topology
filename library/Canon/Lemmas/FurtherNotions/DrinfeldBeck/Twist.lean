/-
Pullbacks of type one modules along homomorphisms of quantum loop algebras.
-/
import Canon.Lemmas.QuantumAffine.Borel.PositivePart
import Canon.QuantumGroup.QuantumAffineBorelClasses

/-!
# Pullbacks of type one modules and the principal grading

A homomorphism of quantum loop algebras that fixes or inverts the `k_i` pulls type one modules back
to type one modules, if the one parameter is a power of the other.  The principal grading gives
every Drinfeld–Jimbo generator `e_o` the degree `1` and every `f_o` the degree `-1`; its
automorphisms are `x^±_{i,r} ↦ c^{±1} b^r x^±_{i,r}` for a power `b` of `c`.

## Main definitions

* `FurtherNotions.currentScale`: the automorphism `x^±_{i,r} ↦ c^{±1} x^±_{i,r}`.

## Main statements

* `FurtherNotions.exists_pullback`: the pullbacks.
* `FurtherNotions.exists_principal`: the automorphisms of the principal grading.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop

namespace FurtherNotions

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- The action of the quantum loop algebra on a type one module. -/
theorem loopEnd_toLoop (V : TypeOneModule C q) (u : QuantumAffine C q) (v : V) :
    V.loopEnd (toLoop C q u) v = u • v :=
  LinearMap.congr_fun (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _) v

/-- **Pullbacks of type one modules** along a homomorphism from the quantum loop algebra at `q'` to
the one at `q = q' ^ t` that fixes the `k_i` or inverts them. -/
theorem exists_pullback {q' : ℂˣ} (σ : QuantumLoop C q' →ₐ[ℂ] QuantumLoop C q) (s : ℤˣ)
    (hσ : ∀ i, σ (toLoop C q' (k C q' 1 i)) = toLoop C q (k C q s i)) {t : ℤ} (hq : q = q' ^ t)
    (V : TypeOneModule C q) :
    ∃ (V' : TypeOneModule C q') (e : V ≃ₗ[ℂ] V'), ∀ u v, V'.loopEnd u (e v) =
      e (V.loopEnd (σ u) v) := by
  let ρ : QuantumAffine C q' →ₐ[ℂ] End ℂ V := (V.loopEnd.comp σ).comp (toLoop C q')
  have hρ : ∀ u v, u • RepModule.of ρ v = RepModule.of ρ (ρ u v) := fun _ _ => rfl
  have hfin : Module.Finite ℂ (RepModule ρ) := inferInstanceAs (Module.Finite ℂ V)
  have hk : ∀ i y, ∀ v ∈ weightSpace C q V y,
      k C q s i • v = ((qPow C q i ^ ((s : ℤ) * y i) : ℂˣ) : ℂ) • v := by
    intro i y v hv
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using hv i
    · have h : k C q (-1) i • k C q 1 i • v = _ := congrArg (k C q (-1) i • ·) (hv i)
      rw [← mul_smul, show k C q (-1) i * k C q 1 i = 1 by
        simpa using k_mul_k_neg (C := C) (q := q) (-1) i, one_smul, smul_comm] at h
      rw [Units.val_neg, Units.val_one, neg_one_mul, zpow_neg]
      conv_rhs => rw [h, smul_smul, Units.inv_mul, one_smul]
  have hpow : ∀ i, qPow C q i = qPow C q' i ^ t := fun i => by
    rw [hq, qPow, qPow, ← zpow_natCast, ← zpow_natCast, zpow_comm]
  have htype : IsTypeOne C q' (RepModule ρ) := by
    refine ⟨fun w => ?_, Submodule.eq_top_iff'.2 fun w => ?_⟩
    · obtain ⟨v, rfl⟩ := (RepModule.of ρ).surjective w
      rw [hρ]
      simp only [ρ, AlgHom.comp_apply, CategoryO.toLoop_cHalf_one, map_one, End.one_apply]
    · obtain ⟨v, rfl⟩ := (RepModule.of ρ).surjective w
      have hv : v ∈ ⨆ y, weightSpace C q V y := V.typeOne.2 ▸ Submodule.mem_top
      induction hv using Submodule.iSup_induction' with
      | mem y v hv =>
        refine Submodule.mem_iSup_of_mem (fun i => t * ((s : ℤ) * y i)) fun i => ?_
        rw [hρ]
        simp only [ρ, AlgHom.comp_apply]
        rw [hσ, loopEnd_toLoop, hk i y v hv, map_smul, hpow, ← zpow_mul]
      | zero => rw [map_zero]; exact zero_mem _
      | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  refine ⟨⟨RepModule ρ, htype⟩, RepModule.of ρ, fun u v => ?_⟩
  obtain ⟨u, rfl⟩ := toLoop_surjective u
  exact loopEnd_toLoop _ _ _

variable (C q) in
/-- The realisation of the change of the currents `x^±_{i,r}` by the factors `c^{±1}`. -/
noncomputable def currentRealisation (c : ℂˣ) : Realisation C q (QuantumLoop C q) where
  x s i r := ((c ^ (s : ℤ) : ℂˣ) : ℂ) • xgen C q s i r
  h := hgen C q
  k := kgen C q
  k_comm := kgen_comm
  k_h i j r _ := kgen_comm_hgen i j r
  h_h i j r t _ _ := hgen_comm i j r t
  k_x s i j r := by rw [mul_smul_comm, kgen_mul_xgen, smul_mul_assoc, smul_comm]
  h_x s i j r l _ := by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hgen_commutator_xgen, smul_comm]
  exchange s i j r l := by
    have h := congrArg (fun z => (((c ^ (s : ℤ) : ℂˣ) : ℂ) * ((c ^ (s : ℤ) : ℂˣ) : ℂ)) • z)
      (xgen_exchange (C := C) (q := q) s i j r l)
    simp only [smul_sub] at h
    simp only [smul_mul_smul]
    rw [smul_comm, h, smul_comm]
  commutator i r l := by
    rw [smul_mul_smul, smul_mul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    simpa only [Units.val_neg, Units.val_one, add_neg_cancel, neg_add_cancel, zpow_zero, one_smul,
      realPhi_gen] using xgen_commutator i r l
  commute_of_ne i j r l hij := ((xgen_commute_of_ne hij _ _).smul_right _).smul_left _
  serre s i j r l hij := by
    set a : ℂ := ((c ^ (s : ℤ) : ℂˣ) : ℂ)
    suffices h : serreExpr C q (fun i' r' => a • xgen C q s i' r') i j r l =
        a ^ (C.serreExp i j + 1) • serreExpr C q (xgen C q s) i j r l by
      rw [h, serreExpr_xgen s hij r l, smul_zero]
    unfold serreExpr
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun t ht => ?_
    rw [smul_comm]
    refine congrArg _ ?_
    have hprod : ∀ L : List (Fin (C.serreExp i j)),
        (L.map fun p => a • xgen C q s i (r (π p))).prod =
          a ^ L.length • (L.map fun p => xgen C q s i (r (π p))).prod := by
      intro L
      induction L with
      | nil => simp
      | cons p L ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, List.length_cons,
          pow_succ', smul_mul_smul]
    have ht' : t ≤ C.serreExp i j := Finset.mem_range_succ_iff.1 ht
    simp only [List.ofFn_eq_map, ← List.map_take, ← List.map_drop, hprod, smul_mul_smul,
      List.length_take, List.length_drop, List.length_finRange, min_eq_left ht']
    rw [← pow_succ, ← pow_add]
    congr 2
    omega

variable (C q) in
/-- The automorphism `x^±_{i,r} ↦ c^{±1} x^±_{i,r}`, which fixes the Cartan part. -/
noncomputable def currentScale (c : ℂˣ) : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q :=
  (currentRealisation C q c).hom

/-- The value of `currentScale` on the currents. -/
theorem currentScale_x (c : ℂˣ) (s : ℤˣ) (i : I) (r : ℤ) :
    currentScale C q c (toLoop C q (x C q s i r)) =
      ((c ^ (s : ℤ) : ℂˣ) : ℂ) • toLoop C q (x C q s i r) :=
  (currentRealisation C q c).hom_xgen s i r

/-- The value of `currentScale` on the `k_i`. -/
theorem currentScale_k (c : ℂˣ) (i : I) :
    currentScale C q c (toLoop C q (k C q 1 i)) = toLoop C q (k C q 1 i) :=
  (currentRealisation C q c).hom_kgen i

/-- An endomorphism that fixes the `k_i` fixes the monomials. -/
theorem map_kMonomial_of_fix {σ : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q}
    (hσ : ∀ i, σ (toLoop C q (k C q 1 i)) = toLoop C q (k C q 1 i)) (μ : I →₀ ℤ) :
    σ (toLoop C q (kMonomial C q μ : QuantumAffine C q)) =
      toLoop C q (kMonomial C q μ : QuantumAffine C q) := by
  set g : (QuantumAffine C q)ˣ →* (QuantumLoop C q)ˣ := Units.map (toLoop C q)
  have h : ∀ i, Units.map (σ : QuantumLoop C q →* QuantumLoop C q) (g (kUnit C q i)) =
      g (kUnit C q i) := fun i => Units.ext (hσ i)
  suffices h' : Units.map (σ : QuantumLoop C q →* QuantumLoop C q) (g (kMonomial C q μ)) =
      g (kMonomial C q μ) from congrArg Units.val h'
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add μ ν hμ hν => rw [kMonomial_add, map_mul, map_mul, hμ, hν]
  | single i n => rw [kMonomial_single, map_zpow, map_zpow, h]

variable [Fintype I] [DecidableEq I]

/-- **The principal grading**: for every `c` an endomorphism that multiplies the raising generators
of all affine nodes by `c` and the lowering generators by `c⁻¹`. -/
theorem exists_principal (l : List I) (j : I) (c : ℂˣ) :
    ∃ σ : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q,
      (∀ i, σ (toLoop C q (k C q 1 i)) = toLoop C q (k C q 1 i)) ∧
      (∀ i, σ (toLoop C q (x C q 1 i 0)) = (c : ℂ) • toLoop C q (x C q 1 i 0)) ∧
      (∀ i, σ (toLoop C q (x C q (-1) i 0)) = ((c⁻¹ : ℂˣ) : ℂ) • toLoop C q (x C q (-1) i 0)) ∧
      σ (toLoop C q (eZero C q l j)) = (c : ℂ) • toLoop C q (eZero C q l j) ∧
      σ (toLoop C q (fZero C q l j)) = ((c⁻¹ : ℂˣ) : ℂ) • toLoop C q (fZero C q l j) := by
  set b : ℂˣ := c ^ (l.length + 2)
  let σ := (currentScale C q c).comp (Loop.scale C q b)
  have hk : ∀ i, σ (toLoop C q (k C q 1 i)) = toLoop C q (k C q 1 i) := fun i =>
    (congrArg (currentScale C q c) (scale_kgen b i)).trans (currentScale_k c i)
  have hx : ∀ (s : ℤˣ) i r, σ (toLoop C q (x C q s i r)) =
      ((c ^ (s : ℤ) * b ^ r : ℂˣ) : ℂ) • toLoop C q (x C q s i r) := fun s i r => by
    refine (congrArg (currentScale C q c) (scale_xgen b s i r)).trans ?_
    rw [map_smul]
    refine (congrArg _ (currentScale_x c s i r)).trans ?_
    rw [smul_smul, mul_comm, Units.val_mul]
  have hk' : ∀ (s : ℤˣ) i, σ (toLoop C q (k C q s i)) = toLoop C q (k C q s i) := fun s i => by
    have h := map_kMonomial_of_fix hk (Finsupp.single i (s : ℤ))
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact hk i
    · rwa [kMonomial_single, Units.val_neg, Units.val_one, zpow_neg_one] at h
  have hfold : ∀ (s : ℤˣ) (t : List I),
      σ (toLoop C q (t.foldr (wOperator C q s) (x C q s j (-(s : ℤ))))) =
        ((c ^ ((s : ℤ) * (t.length + 1)) * b ^ (-(s : ℤ)) : ℂˣ) : ℂ) •
          toLoop C q (t.foldr (wOperator C q s) (x C q s j (-(s : ℤ)))) := fun s t => by
    induction t with
    | nil => simp [hx]
    | cons i t ih =>
      simp only [List.foldr_cons, wOperator, map_sub, map_mul, hx, hk', ih, smul_mul_assoc,
        mul_smul_comm, smul_smul, zpow_zero, mul_one, ← Units.val_mul]
      have e : c ^ (s : ℤ) * (c ^ ((s : ℤ) * ((t.length : ℤ) + 1)) * b ^ (-(s : ℤ))) =
          c ^ ((s : ℤ) * (((i :: t).length : ℤ) + 1)) * b ^ (-(s : ℤ)) := by
        rw [← mul_assoc, ← zpow_add, List.length_cons]
        congr 2
        push_cast
        ring
      rw [mul_comm _ (c ^ (s : ℤ)), e, smul_sub]
  have hθ : ∀ s, σ (toLoop C q (kTheta C q l j s)) = toLoop C q (kTheta C q l j s) := fun s =>
    map_kMonomial_of_fix hk _
  have he : c ^ (-((l.length : ℤ) + 1)) * b = c := by
    rw [show b = c ^ ((l.length + 2 : ℕ) : ℤ) from (zpow_natCast _ _).symm, ← zpow_add]
    rw [show -((l.length : ℤ) + 1) + ((l.length + 2 : ℕ) : ℤ) = 1 by push_cast; ring, zpow_one]
  refine ⟨σ, hk, fun i => by simpa using hx 1 i 0, fun i => by simpa using hx (-1) i 0, ?_, ?_⟩
  · have h := hfold (-1) l
    rw [Units.val_neg, Units.val_one, neg_neg, zpow_one, neg_one_mul, he] at h
    rw [eZero, map_mul, map_mul, h, hθ, smul_mul_assoc]
  · have h := hfold 1 l
    have he' : c ^ ((l.length : ℤ) + 1) * b⁻¹ = c⁻¹ := by
      rw [← inv_inj.2 he, mul_inv, zpow_neg, inv_inv]
    rw [Units.val_one, one_mul, zpow_neg_one, he'] at h
    rw [fZero, map_mul, map_mul, h, hθ, mul_smul_comm]

end FurtherNotions
