import Canon.Lemmas.GarsideBaxter.Borel.Action
import Canon.Lemmas.GarsideBaxter.Borel.DrinfeldModes
import Canon.Lemmas.GarsideBaxter.Borel.LoweringPart
import Canon.Lemmas.GarsideBaxter.Borel.WeightSpaces
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff

/-!
# The orbit of a highest vector under the Borel algebra

A vector killed by the `e_i` that is a common eigenvector of the `φ^+_{i,n}` has as its orbit
under the Borel algebra its orbit under the lowering part. In particular the weights of a highest
ℓ-weight module lie below the top one and the top weight occurs only on the multiples of the
highest vector.

## Main statements

* `GarsideBaxter.Borel.cartanPart_le_adjoin_phi`: the `h_{i,r}`, `r ≥ 1`, are polynomials in the
  `k_i⁻¹` and `φ^+_{i,n}`.
* `GarsideBaxter.Borel.exists_act_eq_act_loweringPart`: `U_q(𝔟) v = G v`.
* `GarsideBaxter.Borel.act_loweringPart_mem_sup`: the weights of `G v`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter

namespace Borel

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- **The positive `h_{i,r}` are polynomials in the `k_i⁻¹` and the `φ^+_{i,n}`.** -/
theorem cartanPart_le_adjoin_phi (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) :
    cartanPart C q ≤ Algebra.adjoin ℂ
      (Set.range (fun p : ℤˣ × I => toLoop C q (k C q p.1 p.2)) ∪
        Set.range fun p : I × ℕ => toLoop C q (phi C q 1 p.1 p.2)) := by
  set S := Algebra.adjoin ℂ (Set.range (fun p : ℤˣ × I => toLoop C q (k C q p.1 p.2)) ∪
    Set.range fun p : I × ℕ => toLoop C q (phi C q 1 p.1 p.2)) with hS
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, ⟨r, hr0⟩, hr, rfl⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = n := ⟨r.toNat, (Int.toNat_of_nonneg hr.le).symm⟩
  clear hr
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  set a : ℕ → FreeAlgebra ℂ (Gen I) := fun m =>
    if hm : m = 0 then 0
    else ((((1 : ℤˣ) : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) •
      freeH i ⟨((1 : ℤˣ) : ℤ) * m, mul_ne_zero (Units.ne_zero _) (Nat.cast_ne_zero.2 hm)⟩
    with ha
  have ha' : ∀ m : ℕ, ∀ hm : (m : ℤ) ≠ 0, toLoop C q (mk C q (a m)) =
      ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) • toLoop C q (h C q i ⟨m, hm⟩) := fun m hm => by
    rw [ha]
    simp only [dif_neg (show ¬ m = 0 by omega), map_smul, Units.val_one, Int.cast_one, one_mul]
    rfl
  have hn : n ≠ 0 := fun h => hr0 (by omega)
  have hmem : expCoeff a n - a n ∈ S.comap ((toLoop C q).comp (mk C q)) :=
    expCoeff_sub_mem _ hn fun m hm => by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [ha, zero_mem]
      rw [Subalgebra.mem_comap, AlgHom.comp_apply, ha' m (by omega)]
      exact S.smul_mem (ih m hm (by omega)) _
  rw [Subalgebra.mem_comap, map_sub, AlgHom.comp_apply, AlgHom.comp_apply, ha' n hr0] at hmem
  have hphi : toLoop C q (k C q (-1) i) * toLoop C q (phi C q 1 i n) =
      toLoop C q (mk C q (expCoeff a n)) := by
    rw [← map_mul, phi, freePhi, if_pos (by simp), map_mul (QuantumAffine.mk C q)]
    rw [show mk C q (freeK 1 i) = k C q 1 i from rfl, ← mul_assoc,
      show k C q (-1) i * k C q 1 i = 1 by simpa using k_mul_k_neg (C := C) (q := q) (-1) i,
      one_mul]
    simp only [Units.val_one, one_mul, Int.toNat_natCast, ha]
  have hw : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  have hX : toLoop C q (mk C q (expCoeff a n)) ∈ S := hphi ▸ mul_mem
    (Algebra.subset_adjoin (.inl ⟨(-1, i), rfl⟩)) (Algebra.subset_adjoin (.inr ⟨(i, n), rfl⟩))
  have := S.smul_mem (sub_mem hX hmem) ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹
  rwa [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hw, one_smul] at this

variable [Fintype I] [DecidableEq I]

/-- The join of lowering and Cartan part lies in the Borel algebra. -/
theorem loweringCartan_le_borel (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) : loweringCartan C q ≤ borel C q :=
  sup_le (loweringPart_le_borel hC hind hq) (cartanPart_le_borel hC hind hq)

omit [Fintype I] [DecidableEq I] in
/-- `e_i g = adE i g · k_i + g e_i`. -/
theorem x_zero_mul_eq (i : I) (g : QuantumLoop C q) :
    toLoop C q (x C q 1 i 0) * g =
      adE C q i g * loopK C q i + g * toLoop C q (x C q 1 i 0) := by
  rw [adE_eq, adRaise_apply, Units.inv_mul_cancel_right, sub_add_cancel]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

/-- The elements of the Borel algebra of which a vector is an eigenvector. -/
noncomputable def eigenSubalgebra (v : V) : Subalgebra ℂ (QuantumLoop C q) where
  carrier := {u | u ∈ borel C q ∧ ∃ c : ℂ, act C q V u v = c • v}
  mul_mem' {a b} := fun ⟨ha, c, hc⟩ ⟨hb, d, hd⟩ => ⟨mul_mem ha hb, d * c, by
    rw [act_mul ha hb, End.mul_apply, hd, map_smul, hc, smul_smul]⟩
  add_mem' {a b} := fun ⟨ha, c, hc⟩ ⟨hb, d, hd⟩ => ⟨add_mem ha hb, c + d, by
    rw [act_add ha hb, LinearMap.add_apply, hc, hd, add_smul]⟩
  algebraMap_mem' c := ⟨Subalgebra.algebraMap_mem _ c, c, by
    rw [Algebra.algebraMap_eq_smul_one, act_smul c (one_mem _), act_one, LinearMap.smul_apply,
      End.one_apply]⟩

/-- An eigenvector of the `φ^+` is an eigenvector of the `k_i^{±1}`. -/
theorem k_mem_eigenSubalgebra {v : V} (hv : ∀ i (n : ℕ), ∃ c : ℂ, phiPlus C q V i n v = c • v)
    (s : ℤˣ) (i : I) : toLoop C q (k C q s i) ∈ eigenSubalgebra (C := C) (q := q) v := by
  refine ⟨toLoop_k_mem_borel s i, ?_⟩
  obtain ⟨c, hc⟩ := hv i 0
  rw [phiPlus, Nat.cast_zero, phi_zero] at hc
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨c, hc⟩
  · refine ⟨c⁻¹, ?_⟩
    have h := congrArg (act C q V (toLoop C q (k C q (-1) i))) hc
    rw [← End.mul_apply, ← act_mul (toLoop_k_mem_borel _ i) (toLoop_k_mem_borel _ i), ← map_mul,
      show k C q (-1) i * k C q 1 i = 1 by simpa using k_mul_k_neg (C := C) (q := q) (-1) i,
      map_one, act_one, End.one_apply, map_smul] at h
    by_cases hc0 : c = 0
    · rw [hc0, zero_smul] at h
      rw [h, map_zero, smul_zero]
    · conv_rhs => rw [h, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- **The Borel orbit of a highest vector is its orbit under the lowering part.** -/
theorem exists_act_eq_act_loweringPart (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {v : V} (hx : ∀ i, xPlus C q V i 0 v = 0)
    (hv : ∀ i (n : ℕ), ∃ c : ℂ, phiPlus C q V i n v = c • v) {u : QuantumLoop C q}
    (hu : u ∈ borel C q) :
    ∃ g ∈ loweringPart C q, act C q V u v = act C q V g v := by
  have hG := loweringPart_le_borel hC hind hq
  set N : Submodule ℂ V :=
    { carrier := {w | ∃ g ∈ loweringPart C q, w = act C q V g v}
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, add_mem ha hb, by rw [act_add (hG ha) (hG hb), LinearMap.add_apply]⟩
      zero_mem' := ⟨0, zero_mem _, by rw [act_zero, LinearMap.zero_apply]⟩
      smul_mem' := by
        rintro c _ ⟨a, ha, rfl⟩
        exact ⟨c • a, Subalgebra.smul_mem _ ha c, by rw [act_smul c (hG ha),
          LinearMap.smul_apply]⟩ } with hN
  have hmemN : ∀ g ∈ loweringPart C q, act C q V g v ∈ N := fun g hg => ⟨g, hg, rfl⟩
  have hLC := loweringCartan_le_borel hC hind hq
  have hcart : cartanPart C q ≤ eigenSubalgebra (C := C) (q := q) v :=
    (cartanPart_le_adjoin_phi (not_isOfFinOrder_qPow hq)).trans <| Algebra.adjoin_le <| by
      rintro _ (⟨⟨s, i⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩)
      exacts [k_mem_eigenSubalgebra hv s i, ⟨phi_mem_borel hC hind hq i n, hv i n⟩]
  have hP : ∀ y ∈ loweringCartan C q, act C q V y v ∈ N := by
    intro y hy
    have hy' : y ∈ Subalgebra.toSubmodule (loweringPart C q) *
        Subalgebra.toSubmodule (cartanPart C q) := loweringCartan_le_mul hy
    suffices y ∈ borel C q ∧ act C q V y v ∈ N from this.2
    refine Submodule.mul_induction_on hy' (fun g hg e he => ?_) fun a b ha hb => ?_
    · obtain ⟨heb, c, hc⟩ := hcart he
      refine ⟨mul_mem (hG hg) heb, ?_⟩
      rw [act_mul (hG hg) heb, End.mul_apply, hc, map_smul]
      exact N.smul_mem c (hmemN g hg)
    · refine ⟨add_mem ha.1 hb.1, ?_⟩
      rw [act_add ha.1 hb.1, LinearMap.add_apply]
      exact N.add_mem ha.2 hb.2
  have hK : ∀ s i, ∀ g ∈ loweringPart C q,
      act C q V (toLoop C q (k C q s i)) (act C q V g v) ∈ N := by
    intro s i g hg
    obtain ⟨hkb, c, hc⟩ := k_mem_eigenSubalgebra hv s i
    obtain ⟨g', hg', he⟩ : ∃ g' ∈ loweringPart C q,
        toLoop C q (k C q s i) * g = g' * toLoop C q (k C q s i) := by
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact ⟨_, (conj_mem_loweringPart i hg).2, (Units.inv_mul_cancel_right _ _).symm⟩
      · exact ⟨_, (conj_mem_loweringPart i hg).1, (Units.mul_inv_cancel_right _ _).symm⟩
    rw [← End.mul_apply, ← act_mul hkb (hG hg), he, act_mul (hG hg') hkb, End.mul_apply, hc,
      map_smul]
    exact N.smul_mem c (hmemN g' hg')
  have hmon : ∀ (μ : I →₀ ℤ), ∀ w ∈ N,
      act C q V (toLoop C q (kMonomial C q μ : (QuantumAffine C q)ˣ)) w ∈ N := by
    intro μ
    induction μ using Finsupp.induction with
    | zero => intro w hw; simpa using hw
    | single_add i n ν _ _ ih =>
      intro w hw
      have hpow : ∀ (s : ℤˣ) (m : ℕ), ∀ w ∈ N,
          act C q V (toLoop C q (k C q s i) ^ m) w ∈ N := by
        intro s m
        induction m with
        | zero => intro w hw; simpa using hw
        | succ m ihm =>
          intro w hw
          rw [pow_succ, act_mul (pow_mem (toLoop_k_mem_borel s i) m) (toLoop_k_mem_borel s i),
            End.mul_apply]
          obtain ⟨g, hg, rfl⟩ := hw
          exact ihm _ (hK s i g hg)
      rw [kMonomial_add, Units.val_mul, map_mul, kMonomial_single]
      have hn : ∃ (s : ℤˣ) (m : ℕ),
          ((kUnit C q i ^ n : (QuantumAffine C q)ˣ) : QuantumAffine C q) = k C q s i ^ m := by
        rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
        · exact ⟨1, m, by rw [zpow_natCast, Units.val_pow_eq_pow_val]; rfl⟩
        · exact ⟨-1, m, by rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]; rfl⟩
      obtain ⟨s, m, he⟩ := hn
      rw [he, map_pow, act_mul (pow_mem (toLoop_k_mem_borel s i) m)
        (toLoop_kMonomial_mem_borel C q ν), End.mul_apply]
      exact hpow s m _ (ih w hw)
  have hstab : ∀ y ∈ borelGenerators C q, ∀ w ∈ N, act C q V y w ∈ N := by
    rintro _ (⟨s, i, rfl⟩ | ⟨i, rfl⟩ | ⟨l, j, hlj, rfl⟩) _ ⟨g, hg, rfl⟩
    · exact hK s i g hg
    · have hex : act C q V (toLoop C q (x C q 1 i 0)) v = 0 := hx i
      obtain ⟨hkb, c, hc⟩ := k_mem_eigenSubalgebra hv 1 i
      have hE := hLC (adE_mem_loweringCartan i hg)
      have hxb := toLoop_x_zero_mem_borel (C := C) (q := q) i
      rw [← End.mul_apply, ← act_mul hxb (hG hg), x_zero_mul_eq,
        show (loopK C q i : QuantumLoop C q) = toLoop C q (k C q 1 i) from rfl,
        act_add (mul_mem hE hkb) (mul_mem (hG hg) hxb), act_mul hE hkb, act_mul (hG hg) hxb,
        LinearMap.add_apply, End.mul_apply, End.mul_apply, hc, hex, map_zero, add_zero, map_smul]
      exact N.smul_mem c (hP _ (adE_mem_loweringCartan i hg))
    · have hw := hG (lowerWord_mem_loweringPart (C := C) (q := q) l j)
      rw [eZero, map_mul, toLoop_foldr_wOperator, kTheta, act_mul hw
        (toLoop_kMonomial_mem_borel C q _), End.mul_apply]
      obtain ⟨g', hg', he⟩ := hmon (Finsupp.equivFunOnFinite.symm fun a =>
        ((-1 : ℤˣ) : ℤ) * pathSum l j a) _ (hmemN g hg)
      rw [he, ← End.mul_apply, ← act_mul hw (hG hg')]
      exact hmemN _ (mul_mem (lowerWord_mem_loweringPart l j) hg')
  suffices h : ∀ w ∈ N, act C q V u w ∈ N by
    have := h v ⟨1, one_mem _, by rw [act_one, End.one_apply]⟩
    exact this
  rw [borel] at hu
  induction hu using Algebra.adjoin_induction with
  | mem y hy => exact hstab y hy
  | algebraMap c =>
    intro w hw
    rw [Algebra.algebraMap_eq_smul_one, act_smul c (one_mem _), act_one]
    exact N.smul_mem c hw
  | add a b ha hb iha ihb =>
    intro w hw
    rw [act_add ha hb]
    exact N.add_mem (iha w hw) (ihb w hw)
  | mul a b ha hb iha ihb =>
    intro w hw
    rw [act_mul ha hb]
    exact iha _ (ihb w hw)

/-- A weight vector of the lowering part moves a weight space by its root weight. -/
theorem act_mem_weightSpace_of_mem_adWeight {μ : I → ℤ} {g : QuantumLoop C q}
    (hg : g ∈ borel C q) (hμ : g ∈ adWeight C (qPow C q) (loopK C q) μ) {ω : I → ℂˣ} {v : V}
    (hv : v ∈ QuantumAffine.Borel.weightSpace C q V ω) :
    act C q V g v ∈ QuantumAffine.Borel.weightSpace C q V (ω * rootWeight C q μ) :=
  act_apply_mem_weightSpace hg (fun i => mem_adWeight.1 hμ i) hv

/-- **The weights of `G v`**: the line of `v`, and weights strictly below the one of `v`. -/
theorem act_loweringPart_mem_sup (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {ω : I → ℂˣ} {v : V}
    (hv : v ∈ QuantumAffine.Borel.weightSpace C q V ω) {g : QuantumLoop C q}
    (hg : g ∈ loweringPart C q) :
    act C q V g v ∈ ℂ ∙ v ⊔ strictBelow C q V ω := by
  have hG := loweringPart_le_borel hC hind hq
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (loweringPart_le_sup hg)
  obtain ⟨c, rfl⟩ := Submodule.mem_one.1 ha
  have hbB : b ∈ borel C q := hG ((iSup₂_le fun n _ => inf_le_left :
    (⨆ (n : I → ℕ) (_ : n ≠ 0), Subalgebra.toSubmodule (loweringPart C q) ⊓
      adWeight C (qPow C q) (loopK C q) (fun a => -(n a : ℤ))) ≤
        Subalgebra.toSubmodule (loweringPart C q)) hb)
  rw [act_add (Subalgebra.algebraMap_mem _ c) hbB, LinearMap.add_apply,
    Algebra.algebraMap_eq_smul_one, act_smul c (one_mem _), act_one, LinearMap.smul_apply,
    End.one_apply]
  refine add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ c
    (Submodule.mem_span_singleton_self v))) (Submodule.mem_sup_right ?_)
  suffices h : b ∈ borel C q ∧ act C q V b v ∈ strictBelow C q V ω from h.2
  clear hg hbB
  induction hb using Submodule.iSup_induction' with
  | mem n y hy =>
    by_cases hn : n = 0
    · simp [hn] at hy
      subst hy
      exact ⟨zero_mem _, by simp⟩
    · rw [iSup_pos hn] at hy
      exact ⟨hG hy.1, weightSpace_le_strictBelow ω hn
        (act_mem_weightSpace_of_mem_adWeight (hG hy.1) hy.2 hv)⟩
  | zero => exact ⟨zero_mem _, by simp⟩
  | add y z _ _ hy hz =>
    exact ⟨add_mem hy.1 hz.1, by rw [act_add hy.1 hz.1]; exact add_mem hy.2 hz.2⟩

end Borel

end GarsideBaxter
