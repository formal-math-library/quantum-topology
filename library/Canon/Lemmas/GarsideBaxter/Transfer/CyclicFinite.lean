/-
Cyclicity of the tensor product of two finite-dimensional simple modules at one spectral point.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.Cyclic
import Canon.Lemmas.GarsideBaxter.Transfer.Infinity
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Cyclicity at a generic spectral point

For a finite-dimensional `V` a polynomial in the shift `x⁻_{j,r} ↦ x⁻_{j,r+1}` kills all these
operators on `V`.  At all but finitely many spectral points the same polynomial in the scaled
shift is invertible on the span of the antipodes of the modes on `W`, so these are combinations of
antipodes of lowering elements that act as zero on `V`, and `v ⊗ w₀` generates `V ⊗ W`.

## Main statements

* `GarsideBaxter.Transfer.finite_setOf_not_le_map_aeval`.
* `GarsideBaxter.Transfer.exists_span_nodeAt_eq_top`.
-/

open Module TensorProduct Polynomial QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Borel (toLoop_cHalf act loweringPart strictBelow rootWeight scaleLoop
  scaleLoop_x)
open scoped ModuleCat

namespace GarsideBaxter.Transfer

/-- For an operator mapping a subspace onto itself, a nonzero polynomial in its multiples is
onto there for all but finitely many multiples. -/
theorem finite_setOf_not_le_map_aeval {A : Type*} [AddCommGroup A] [Module ℂ A]
    [FiniteDimensional ℂ A] (T : End ℂ A) {L : Submodule ℂ A} (hL : L.map T = L) {Q : ℂ[X]}
    (hQ : Q ≠ 0) : {w : ℂˣ | ¬ L ≤ L.map (aeval ((w : ℂ) • T) Q)}.Finite := by
  have hTL : ∀ x ∈ L, T x ∈ L := fun x hx => hL.le (Submodule.mem_map_of_mem hx)
  set T' := T.restrict hTL
  have hsurj : Function.Surjective T' := fun y => by
    obtain ⟨x, hx, hxy⟩ := hL.ge y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hne : ∀ μ ∈ spectrum ℂ T', μ ≠ 0 := fun μ hμ h0 => by
    rw [h0, spectrum.zero_mem_iff] at hμ
    exact hμ ((End.isUnit_iff T').2 ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩)
  have hcoe : ∀ (c : ℂ) (P : ℂ[X]) (x : L),
      ((aeval (c • T') P x : L) : A) = aeval (c • T) P x := fun c P => by
    induction P using Polynomial.induction_on with
    | C a => intro x; simp [Module.algebraMap_end_apply]
    | add p r hp hr => intro x; simp [hp, hr]
    | monomial n a ih =>
      intro x
      rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval (c • T)), aeval_X, aeval_X, End.mul_apply,
        End.mul_apply, ih]
      rfl
  have hfin :
      ((fun p : ℂ × ℂ => p.1 / p.2) '' ((↑Q.roots.toFinset : Set ℂ) ×ˢ spectrum ℂ T')).Finite :=
    ((Finset.finite_toSet _).prod (End.finite_spectrum T')).image _
  refine (hfin.preimage Units.val_injective.injOn).subset fun w hw => ?_
  by_contra hnot
  refine hw fun x hx => ?_
  have hunit : IsUnit (aeval ((w : ℂ) • T') Q) := by
    rcases (Nat.eq_zero_or_pos Q.natDegree) with hd | hd
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hd, aeval_C]
      refine (Ne.isUnit fun h0 => hQ ?_).map _
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_zero]
    by_contra hu
    have h0 : (0 : ℂ) ∈ spectrum ℂ (aeval ((w : ℂ) • T') Q) := (spectrum.zero_mem_iff ℂ).2 hu
    rw [spectrum.map_polynomial_aeval_of_degree_pos _ _ (natDegree_pos_iff_degree_pos.1 hd)] at h0
    obtain ⟨k, hk, hk0⟩ := h0
    rw [← Units.smul_def, spectrum.unit_smul_eq_smul] at hk
    obtain ⟨μ, hμ, rfl⟩ := hk
    refine hnot ⟨(w • μ, μ), ⟨?_, hμ⟩, ?_⟩
    · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ]
      exact hk0
    · simp [Units.smul_def, hne μ hμ]
  obtain ⟨y, hy⟩ := ((End.isUnit_iff _).1 hunit).2 ⟨x, hx⟩
  exact ⟨y, y.2, by rw [← hcoe, hy]⟩

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

section shift

variable {A : Type*} [Ring A] [Algebra ℂ A] (π : QuantumLoop C q →ₐ[ℂ] A)

/-- The commutator with the image of `h_{j,1}`, scaled to shift the modes `x⁻_{j,r}` by one. -/
noncomputable def modeShift (j : I) : End ℂ A :=
  (-qInt (qPow C q j) 2)⁻¹ •
    (LinearMap.mulLeft ℂ (π (toLoop C q (h C q j ⟨1, one_ne_zero⟩))) -
      LinearMap.mulRight ℂ (π (toLoop C q (h C q j ⟨1, one_ne_zero⟩))))

/-- The shift of a mode. -/
theorem modeShift_x (hq : ¬ IsOfFinOrder q) (j : I) (r : ℤ) :
    modeShift π j (π (toLoop C q (x C q (-1) j r))) = π (toLoop C q (x C q (-1) j (r + 1))) := by
  have h := map_h_commutator_x (π := π.comp (toLoop C q))
    (by rw [AlgHom.comp_apply, toLoop_cHalf, map_one]) (-1) j j
    (⟨1, one_ne_zero⟩ : {r : ℤ // r ≠ 0}) r
  simp only [AlgHom.comp_apply, C.cartan_diag, Int.cast_one, inv_one, mul_one, one_mul,
    Units.val_neg, Units.val_one, Int.cast_neg, neg_mul, add_comm (1 : ℤ)] at h
  rw [modeShift, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, h, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2
      (qInt_ne_zero (Borel.not_isOfFinOrder_qPow hq j) two_ne_zero)), one_smul]

/-- The powers of the shift. -/
theorem modeShift_pow_x (hq : ¬ IsOfFinOrder q) (j : I) (r : ℤ) (t : ℕ) :
    (modeShift π j ^ t) (π (toLoop C q (x C q (-1) j r))) =
      π (toLoop C q (x C q (-1) j (r + t))) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', End.mul_apply, ih, modeShift_x π hq, Nat.cast_succ, add_assoc]

/-- A polynomial in the multiples of the shift on a mode. -/
theorem aeval_modeShift_x (hq : ¬ IsOfFinOrder q) (j : I) (r : ℤ) (w : ℂ) (P : ℂ[X]) :
    aeval (w • modeShift π j) P (π (toLoop C q (x C q (-1) j r))) =
      π (P.sum fun t a => (a * w ^ t) • toLoop C q (x C q (-1) j (r + t))) := by
  induction P using Polynomial.induction_on' with
  | add p p' hp hp' =>
    rw [map_add, LinearMap.add_apply, hp, hp', Polynomial.sum_add_index _ _ _ (by simp)
      (fun t a b => by rw [add_mul, add_smul]), map_add]
  | monomial t a =>
    rw [aeval_monomial, Polynomial.sum_monomial_index _ _ (by simp), map_smul, End.mul_apply,
      Module.algebraMap_end_apply, _root_.smul_pow, LinearMap.smul_apply, modeShift_pow_x π hq,
      smul_smul]

end shift

variable [Fintype I] [DecidableEq I] {V W : TypeOneModule C q}

omit [Fintype I] [DecidableEq I] in
/-- **The antipodes of the modes are antipodes of elements killing `V`**, at all but finitely many
spectral points. -/
theorem finite_setOf_antipode_modes_notMem (hq : ¬ IsOfFinOrder q)
    (S : QuantumLoop C q →ₐ[ℂ] (End ℂ W)ᵐᵒᵖ) (j : I) :
    {z : ℂˣ | ∃ r, S.comp (scaleLoop C q z⁻¹) (toLoop C q (x C q (-1) j r)) ∉
      Submodule.span ℂ (S.comp (scaleLoop C q z⁻¹) ''
        {g | g ∈ loweringPart C q ∧ V.loopEnd g = 0})}.Finite := by
  set T := modeShift S j
  set Q := minpoly ℂ (modeShift V.loopEnd j)
  set s : ℤ → (End ℂ W)ᵐᵒᵖ := fun r => S (toLoop C q (x C q (-1) j r))
  set L := Submodule.span ℂ (Set.range s)
  have hT : ∀ r, T (s r) = s (r + 1) := modeShift_x S hq j
  have hLT : L.map T = L := by
    rw [Submodule.map_span, ← Set.range_comp]
    refine congrArg _ (Set.Subset.antisymm ?_ ?_)
    · rintro _ ⟨r, rfl⟩; exact ⟨r + 1, (hT r).symm⟩
    · rintro _ ⟨r, rfl⟩
      exact ⟨r - 1, (hT (r - 1)).trans (congrArg s (sub_add_cancel r 1))⟩
  refine ((finite_setOf_not_le_map_aeval T hLT (minpoly.ne_zero (Algebra.IsIntegral.isIntegral
    (modeShift V.loopEnd j)))).preimage inv_injective.injOn).subset fun z ⟨r, hr⟩ => ?_
  intro hle
  set w : ℂ := ((z⁻¹ : ℂˣ) : ℂ)
  set σ := S.comp (scaleLoop C q z⁻¹)
  have hσ : ∀ m : ℤ, σ (toLoop C q (x C q (-1) j m)) = w ^ m • s m := fun m => by
    rw [AlgHom.comp_apply, scaleLoop_x, map_smul, Units.val_zpow_eq_zpow_val]
  have hsub : ∀ m, 1 ≤ m → aeval (w • T) Q (s m) ∈ Submodule.span ℂ
      (σ '' {g | g ∈ loweringPart C q ∧ V.loopEnd g = 0}) := by
    intro m hm
    set g := Q.sum fun t a => a • toLoop C q (x C q (-1) j (m + t)) with hgdef
    have hx : ∀ t : ℕ, toLoop C q (x C q (-1) j (m + t)) ∈ loweringPart C q := fun t =>
      Algebra.subset_adjoin (Or.inl ⟨j, m + t, by omega, rfl⟩)
    have hg : g ∈ loweringPart C q := by
      rw [hgdef, Polynomial.sum_def]
      exact sum_mem fun t _ => Subalgebra.smul_mem _ (hx t) _
    have hg0 : V.loopEnd g = 0 := by
      have h := aeval_modeShift_x V.loopEnd hq j m 1 Q
      simp only [one_smul, one_pow, mul_one] at h
      rw [← h, minpoly.aeval, LinearMap.zero_apply]
    have hgσ : σ g = w ^ m • aeval (w • T) Q (s m) := by
      simp only [hgdef, s, T, aeval_modeShift_x S hq, Polynomial.sum_def, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, map_smul, hσ, smul_smul, smul_smul, zpow_add₀ (Units.ne_zero _), zpow_natCast]
      congr 1
      ring
    have hmem : σ g ∈ Submodule.span ℂ (σ '' {g | g ∈ loweringPart C q ∧ V.loopEnd g = 0}) :=
      Submodule.subset_span ⟨g, ⟨hg, hg0⟩, rfl⟩
    rwa [hgσ, Submodule.smul_mem_iff _ (zpow_ne_zero _ (Units.ne_zero _))] at hmem
  refine hr ?_
  rw [hσ]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨y, hy, hyr⟩ := hle (Submodule.subset_span (Set.mem_range_self r))
  rw [← hyr]
  refine ((Submodule.span_le.2 ?_ : L ≤ Submodule.span ℂ (s '' Set.Ici 1)).trans
    (Submodule.span_le.2 ?_) : L ≤ (Submodule.span ℂ _).comap (aeval (w • T) Q)) hy
  · rintro _ ⟨r', rfl⟩
    exact map_x_mem_span_ge (π := S.comp (toLoop C q))
      (by rw [AlgHom.comp_apply, toLoop_cHalf, map_one]) hq (-1) j 1 r'
  · rintro _ ⟨m, hm, rfl⟩
    exact hsub m hm

variable {y₁ y₀ : I → ℤ} {v : V} {w₀ : W}

/-- An element of the Borel algebra on the restriction. -/
theorem act_toRestrict {u : QuantumLoop C q} (hu : u ∈ borel C q) (t : V) :
    act C q (Borel.restrict C q V) u (Baxter.toRestrict V t) =
      Baxter.toRestrict V (V.loopEnd u t) := by
  rw [Borel.act_apply hu]
  rfl

/-- A nonzero vector of a simple module generates its restriction to the Borel algebra. -/
theorem exists_act_toRestrict_eq (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) [IsSimpleModule (QuantumAffine C q) V] (hv0 : v ≠ 0)
    (v' : Borel.restrict C q V) :
    ∃ u ∈ borel C q, act C q (Borel.restrict C q V) u (Baxter.toRestrict V v) = v' := by
  set U : Submodule ℂ V :=
    (Subalgebra.toSubmodule (borel C q)).map ((LinearMap.applyₗ v).comp V.loopEnd.toLinearMap)
  have hUtop : U = ⊤ := by
    let U' : Submodule (QuantumAffine C q) V :=
      { U with smul_mem' := fun a _ ht =>
          smul_mem_of_borel_mem hq hC hind (T := U) (fun u hu => by
            rintro _ ⟨u', hu', rfl⟩
            exact ⟨u * u', (borel C q).mul_mem hu hu', by simp⟩) a ht }
    rcases eq_bot_or_eq_top U' with h | h
    · have h1 : v ∈ U' := ⟨1, (borel C q).one_mem, by simp⟩
      rw [h, Submodule.mem_bot] at h1
      exact absurd h1 hv0
    · exact eq_top_iff.2 fun t _ => (h.symm ▸ Submodule.mem_top : t ∈ U')
  obtain ⟨t, rfl⟩ := (Baxter.toRestrict V).surjective v'
  obtain ⟨u, hu, rfl⟩ := (hUtop.symm ▸ Submodule.mem_top : t ∈ U)
  exact ⟨u, hu, act_toRestrict hu v⟩

/-- The restriction of a module with a top line is that line and what lies strictly below. -/
theorem top_eq_span_sup_strictBelow (hv : QuantumAffine.weightSpace C q V y₁ = ℂ ∙ v)
    (hbelow : ∀ y, QuantumAffine.weightSpace C q V y ≠ ⊥ →
      ∃ n : I → ℕ, y₁ - y = C.toWeight fun i => (n i : ℤ)) :
    (⊤ : Submodule ℂ (Borel.restrict C q V)) = ℂ ∙ Baxter.toRestrict V v ⊔
      strictBelow C q (Borel.restrict C q V) (QuantumAffine.Borel.weightCharacter C q y₁) := by
  refine (eq_top_iff.2 fun v' _ => ?_).symm
  obtain ⟨t, rfl⟩ := (Baxter.toRestrict V).surjective v'
  refine (iSup_le fun y t ht => ?_ : (⨆ y, QuantumAffine.weightSpace C q V y) ≤
    (ℂ ∙ Baxter.toRestrict V v ⊔ strictBelow C q _ _).comap (Baxter.toRestrict V).toLinearMap)
      (V.typeOne.2.symm ▸ Submodule.mem_top)
  rcases eq_or_ne t 0 with rfl | hne
  · exact zero_mem _
  obtain ⟨n, hn⟩ := hbelow y fun h => hne (by simpa [h] using ht)
  rw [Submodule.mem_comap, LinearEquiv.coe_coe]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [show (fun i => ((0 : I → ℕ) i : ℤ)) = 0 from rfl, C.toWeight_zero, sub_eq_zero] at hn
    subst hn
    rw [hv] at ht
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
    refine Submodule.mem_sup_left ?_
    erw [(Baxter.toRestrict V).map_smul]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self (Baxter.toRestrict V v))
  · refine Submodule.mem_sup_right (Borel.weightSpace_le_strictBelow _ hn0 ?_)
    convert (Baxter.mem_weightSpace_restrict V (QuantumAffine.Borel.weightCharacter C q y) t).2 ht
      using 2
    funext i
    simp only [Pi.mul_apply, QuantumAffine.Borel.weightCharacter, Borel.rootWeight_apply,
      C.toWeight_neg, Pi.neg_apply, ← zpow_add]
    congr 1
    have := congrFun hn i
    simp only [Pi.sub_apply] at this
    omega

/-- **A tensor of tops is cyclic at some spectral point**: the words in the pencils applied to it
span. -/
theorem exists_span_nodeAt_eq_top (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) [IsSimpleModule (QuantumAffine C q) V]
    [IsSimpleModule (QuantumAffine C q) W] {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (hp : IsNodeZeroPair C q e₀ f₀) (hv0 : v ≠ 0)
    (hv : QuantumAffine.weightSpace C q V y₁ = ℂ ∙ v)
    (hVbelow : ∀ y, QuantumAffine.weightSpace C q V y ≠ ⊥ →
      ∃ n : I → ℕ, y₁ - y = C.toWeight fun i => (n i : ℤ))
    (hw0 : w₀ ≠ 0) (hw : QuantumAffine.weightSpace C q W y₀ = ℂ ∙ w₀)
    (hWbelow : ∀ y, QuantumAffine.weightSpace C q W y ≠ ⊥ →
      ∃ n : I → ℕ, y₀ - y = C.toWeight fun i => (n i : ℤ)) :
    ∃ z : ℂ, z ≠ 0 ∧ Submodule.span ℂ (Set.range fun l : List (Option I) =>
      (l.map (nodeAt V W e₀ z)).prod (Baxter.toRestrict V v ⊗ₜ w₀)) = ⊤ := by
  obtain ⟨S, hS⟩ := exists_antipodeAction hC hind hq W
  have : Infinite ℂˣ := Infinite.of_injective (fun n : ℕ => Units.mk0 ((n : ℂ) + 1)
    (Nat.cast_add_one_ne_zero n)) fun m n h => by simpa using congrArg Units.val h
  obtain ⟨z, hz⟩ := (Set.finite_iUnion fun j =>
    finite_setOf_antipode_modes_notMem (V := V) hq S j).exists_notMem
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hz
  refine ⟨z, Units.ne_zero z, ?_⟩
  set tv := Baxter.toRestrict V v
  set x := tv ⊗ₜ[ℂ] w₀
  have hvy : v ∈ QuantumAffine.weightSpace C q V y₁ := hv ▸ Submodule.mem_span_singleton_self v
  have hwy : w₀ ∈ QuantumAffine.weightSpace C q W y₀ := hw ▸ Submodule.mem_span_singleton_self w₀
  have hmem : ∀ {u : V} {y : I → ℤ}, u ∈ QuantumAffine.weightSpace C q V y →
      Baxter.toRestrict V u ∈ QuantumAffine.Borel.weightSpace C q (Borel.restrict C q V)
        (QuantumAffine.Borel.weightCharacter C q y) := fun hu =>
    (Baxter.mem_weightSpace_restrict V _ _).2 hu
  -- elements of weight zero act on the top by scalars
  have hraise := weightSpace_add_root_eq_bot hC hVbelow
  have hx : ∀ i, Borel.xPlus C q (Borel.restrict C q V) i 0 tv = 0 := fun i => by
    have h1 := loopEnd_mem_weightSpace (by
      simpa using Borel.x_mem_adWeight (C := C) (q := q) 1 i 0) hvy
    rw [hraise, Submodule.mem_bot] at h1
    rw [Borel.xPlus, act_toRestrict (Borel.xPlus_mem_borel hC hind hq i le_rfl), h1, map_zero]
  have hφ : ∀ i (n : ℕ), ∃ c : ℂ,
      Borel.phiPlus C q (Borel.restrict C q V) i n tv = c • tv := fun i n => by
    have h1 : phi C q 1 i n • v ∈ QuantumAffine.weightSpace C q V y₁ := fun l => by
      have hcomm := LinearMap.congr_fun (commute_lsmul_k_phi (V := V) V.typeOne.1 l 1 i n).eq v
      simp only [End.mul_apply, Algebra.lsmul_coe] at hcomm
      rw [hcomm, hvy l, smul_comm]
    rw [hv, Submodule.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    exact ⟨c, by rw [Borel.phiPlus, act_toRestrict (Borel.phi_mem_borel hC hind hq i n),
      Baxter.loopEnd_toLoop_apply, ← hc, map_smul]⟩
  have hgen := exists_act_toRestrict_eq hC hind hq hv0
  have htop := top_eq_span_sup_strictBelow hv hVbelow
  -- the Cartan factor carries the pencils to the coproducts
  obtain ⟨h, hh⟩ : ∃ h : ℂ, Complex.exp h = q :=
    ⟨Complex.log q, Complex.exp_log (Units.ne_zero q)⟩
  set D := pairCartan V W (-h)
  set M := Submodule.span ℂ (Set.range fun l : List (Option I) =>
    (l.map (nodeAt V W e₀ z)).prod x)
  have hconj : ∀ o, D * nodeAt V W e₀ z o = deltaOp (Borel.restrict C q V) W e₀ z o * D := by
    intro o
    obtain ⟨h1, h2, -, -⟩ := pairCartan_neg_mul_node (V := V) (W := W) hC hq hh hp o
    simp only [Subalgebra.coe_one] at h1 h2
    have hs : o.elim (z : ℂ) (fun _ => 1) = (z : ℂ) ^ nodeStep o := by
      cases o <;> simp [nodeStep]
    rw [nodeAt, deltaOp, mul_add, mul_smul_comm, h1, h2, hs, add_mul, smul_mul_assoc, add_comm]
  have hDx : D x = Complex.exp (-(-h) * (weightPairing C y₁ y₀ : ℂ)) • x :=
    pairCartan_tmul hq (-h) hvy hwy
  set κ := Complex.exp (-(-h) * (weightPairing C y₁ y₀ : ℂ))
  set Δ := fun l : List (Option I) =>
    ((l.map (deltaOp (Borel.restrict C q V) W e₀ z)).prod x)
  have hword : ∀ l : List (Option I), D ((l.map (nodeAt V W e₀ z)).prod x) = κ • Δ l := by
    intro l
    induction l with
    | nil => simpa [Δ] using hDx
    | cons o l ih =>
      rw [List.map_cons, List.prod_cons, End.mul_apply, ← End.mul_apply D, hconj, End.mul_apply,
        ih, map_smul]
      simp [Δ]
  have htorus : ∀ μ l, ∃ c : ℂ, torusOp (Borel.restrict C q V) W μ (Δ l) = c • Δ l := by
    intro μ l
    induction l with
    | nil =>
      refine ⟨((q ^ C.form μ y₁ : ℂˣ) : ℂ) * ((q ^ C.form μ y₀ : ℂˣ) : ℂ), ?_⟩
      simp only [Δ, List.map_nil, List.prod_nil, End.one_apply, x, torusOp, pairEnd_tmul]
      rw [show torus C q μ • tv = ((q ^ C.form μ y₁ : ℂˣ) : ℂ) • tv from
          (Loop.torus_smul hvy μ).trans ((Baxter.toRestrict V).map_smul _ v),
        show W.loopEnd (torus C q μ : QuantumLoop C q) w₀ = _ from Loop.torus_smul hwy μ,
        TensorProduct.smul_tmul_smul]
    | cons o l ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨(pairQ C q μ (Loop.affineRoot C o) : ℂ) * c, ?_⟩
      simp only [Δ, List.map_cons, List.prod_cons, End.mul_apply]
      rw [← End.mul_apply (torusOp _ W μ), torusOp_mul_deltaOp hp, LinearMap.smul_apply,
        End.mul_apply, hc, map_smul, smul_smul]
  have hfull : Submodule.span ℂ (Set.range Δ) = ⊤ := by
    refine cyclic hC hind hq hp (hmem hvy) htop hx hφ hgen hw0 hwy hw.le hWbelow hS z
      (fun j r => ?_) (Submodule.subset_span ⟨[], rfl⟩) (fun o => ?_) fun μ => ?_
    · refine Submodule.span_mono ?_ (hz j r)
      rintro _ ⟨g, ⟨hg, hg0⟩, rfl⟩
      exact ⟨g, ⟨hg, by rw [act_toRestrict (Borel.loweringPart_le_borel hC hind hq hg), hg0,
        LinearMap.zero_apply, map_zero]⟩, rfl⟩
    · intro t ht
      refine (Submodule.span_le.2 ?_ : _ ≤ (Submodule.span ℂ (Set.range Δ)).comap
        (deltaOp (Borel.restrict C q V) W e₀ z o)) ht
      rintro _ ⟨l, rfl⟩
      exact Submodule.subset_span ⟨o :: l, by simp [Δ]⟩
    · intro t ht
      refine (Submodule.span_le.2 ?_ : _ ≤ (Submodule.span ℂ (Set.range Δ)).comap
        (torusOp (Borel.restrict C q V) W μ)) ht
      rintro _ ⟨l, rfl⟩
      obtain ⟨c, hc⟩ := htorus μ l
      change _ ∈ Submodule.span ℂ (Set.range Δ)
      rw [hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨l, rfl⟩)
  refine eq_top_iff.2 fun t _ => ?_
  have hmap : Submodule.span ℂ (Set.range Δ) ≤ M.map D := Submodule.span_le.2 <| by
    rintro _ ⟨l, rfl⟩
    refine ⟨κ⁻¹ • (l.map (nodeAt V W e₀ z)).prod x,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩), ?_⟩
    rw [map_smul, hword, smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul]
  obtain ⟨t', ht', he⟩ := hmap (hfull ▸ Submodule.mem_top : D t ∈ Submodule.span ℂ (Set.range Δ))
  have hinv : pairCartan V W h * D = 1 := by
    simpa only [D, neg_neg] using pairCartan_neg_mul (V := V) (W := W) hq (-h)
  have h1 := congrArg (pairCartan V W h) he
  rw [← End.mul_apply, ← End.mul_apply, hinv, End.one_apply, End.one_apply] at h1
  exact h1 ▸ ht'

end GarsideBaxter.Transfer
