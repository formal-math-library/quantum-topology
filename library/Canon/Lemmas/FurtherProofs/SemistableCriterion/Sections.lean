/-
The number of sections of a bundle without destabilising subbundles.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Restrict

/-!
# The number of sections

If no subbundle of a vector bundle on a curve has more than `e` times its rank as Euler
characteristic, where `e` is larger than the genus, then no subbundle has more than `e` times its
rank sections.

## Main definitions

* `CurveField.IsSemistableFamily`.

## Main results

* `CurveField.finrank_H0_twist_le`, `CurveField.IsSemistableFamily.finrank_H0_twist`.
-/

open AlgebraicSet KaehlerDifferential Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Isomorphic families have the same Euler characteristic. -/
theorem chi_congr {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    {L : Place k K → Submodule k V} {L' : Place k K → Submodule k V'} (hL : IsFiniteFamily L)
    (e : V ≃ₗ[k] V') (h : ∀ x v, e v ∈ L' x ↔ v ∈ L x) : chi L' = chi L := by
  rw [← (isFiniteFamily_map e hL).2]
  congr 1
  funext x
  ext v
  obtain ⟨v, rfl⟩ := e.surjective v
  exact (h x v).trans ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨u, hu, huv⟩ => e.injective huv ▸ hu⟩

/-- The dimension of an inverse image under the map to a quotient. -/
theorem finrank_comap_mkQ {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W : Submodule K V) (U : Submodule K (V ⧸ W)) :
    finrank K (U.comap W.mkQ) = finrank K W + finrank K U := by
  let T : U.comap W.mkQ →ₗ[K] U := W.mkQ.restrict fun w hw => hw
  have hT : T.range = ⊤ := LinearMap.range_eq_top.2 fun ⟨u, hu⟩ => by
    obtain ⟨v, rfl⟩ := W.mkQ_surjective u
    exact ⟨⟨v, hu⟩, rfl⟩
  have hker : T.ker.map (U.comap W.mkQ).subtype = W := by
    ext w
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero W).1 (congrArg Subtype.val hw)
    · intro hw
      have h : W.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero W).2 hw
      exact ⟨⟨w, by rw [Submodule.mem_comap, h]; exact zero_mem U⟩, Subtype.ext h, rfl⟩
  rw [← T.finrank_range_add_finrank_ker, hT, finrank_top, add_comm,
    ← Submodule.finrank_map_subtype_eq, hker]

variable {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V] {L : Place k K → Submodule k V}

/-- A subbundle of a subbundle is a subbundle. -/
theorem chi_restrict_restrict (hL : IsLatticeFamily L) (W : Submodule K V) (U : Submodule K W) :
    chi (restrict (restrict L W) U) = chi (restrict L (U.map W.subtype)) :=
  (chi_congr ((hL.restrict W).restrict U).isFiniteFamily
    ((U.equivMapOfInjective W.subtype W.subtype_injective).restrictScalars k)
    fun _ _ => Iff.rfl).symm

/-- The whole bundle as a subbundle. -/
theorem chi_restrict_top (hL : IsLatticeFamily L) : chi (restrict L ⊤) = chi L :=
  (chi_congr (hL.restrict ⊤).isFiniteFamily
    ((LinearEquiv.ofTop (⊤ : Submodule K V) rfl).restrictScalars k) fun _ _ => Iff.rfl).symm

/-- The subbundles of a quotient are quotients of subbundles. -/
theorem chi_restrict_quotient (hL : IsLatticeFamily L) (W : Submodule K V)
    (U : Submodule K (V ⧸ W)) :
    chi (restrict L W) + chi (restrict (quotient L W) U) = chi (restrict L (U.comap W.mkQ)) := by
  set W' := U.comap W.mkQ with hW'
  have hle : W ≤ W' := fun w hw => by
    rw [hW', Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).2 hw]
    exact zero_mem U
  have hL' := hL.restrict W'
  rw [← chi_restrict_add_chi_quotient hL' (W.comap W'.subtype), chi_restrict_restrict hL,
    Submodule.map_comap_subtype, inf_eq_right.2 hle]
  congr 1
  let T : W' →ₗ[K] U := W.mkQ.restrict fun w hw => hw
  have hT : Function.Surjective T := fun ⟨u, hu⟩ => by
    obtain ⟨v, rfl⟩ := W.mkQ_surjective u
    exact ⟨⟨v, hu⟩, rfl⟩
  have hker : W.comap W'.subtype = T.ker := by
    ext w
    exact (Submodule.Quotient.mk_eq_zero W).symm.trans
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  refine chi_congr (hL'.quotient _).isFiniteFamily
    ((Submodule.quotEquivOfEq _ _ hker ≪≫ₗ T.quotKerEquivOfSurjective hT).restrictScalars k)
    fun x v => ?_
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
  constructor
  · rintro ⟨u, hu, huw⟩
    have huw' : W.mkQ u = W.mkQ w := huw
    have huW : u ∈ W' := by
      rw [hW', Submodule.mem_comap, huw']
      exact w.2
    exact ⟨⟨u, huW⟩, hu, (Submodule.Quotient.eq _).2 ((Submodule.Quotient.eq W).1 huw')⟩
  · rintro ⟨u, hu, huw⟩
    exact ⟨u, hu, (Submodule.Quotient.eq W).2 ((Submodule.Quotient.eq (W.comap W'.subtype)).1 huw)⟩

variable [CharZero k]

/-- **A bundle with first cohomology has a subbundle of corank one with almost as many sections**,
since it has a map to the canonical bundle. -/
theorem exists_finrank_H0_restrict (hL : IsLatticeFamily L) (h1 : finrank k (H1 L) ≠ 0) :
    ∃ W : Submodule K V, finrank K W + 1 = finrank K V ∧
      finrank k (H0 L) ≤ finrank k (H0 (restrict L W)) + genus k K := by
  rw [← finrank_dualForms hL] at h1
  obtain ⟨φ, hφ⟩ : ∃ φ : dualForms L, φ ≠ 0 := by
    by_contra! h
    have : Subsingleton (dualForms L) := ⟨fun a b => (h a).trans (h b).symm⟩
    exact h1 finrank_zero_of_subsingleton
  obtain ⟨v, hv⟩ : ∃ v, φ.1 v ≠ 0 := by
    by_contra! h
    exact hφ (Subtype.ext (LinearMap.ext h))
  have hrange : φ.1.range = ⊤ := LinearMap.range_eq_top.2 fun ω => by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_ne_zero hv ω
    exact ⟨c • v, by rw [map_smul, hc]⟩
  have hone : finrank K Ω[K⁄k] = 1 := finrank_eq_one _ hv (exists_smul_eq_of_ne_zero hv)
  have hrank := φ.1.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, hone] at hrank
  refine ⟨φ.1.ker, by omega, ?_⟩
  let T : H0 L →ₗ[k] dualForms (regular : Place k K → Submodule k K) :=
    { toFun := fun v => ⟨LinearMap.toSpanSingleton K _ (φ.1 v), fun x f hf =>
        smul_mem_regularForms hf (φ.2 x v (mem_H0.1 v.2 x))⟩
      map_add' := fun v w => Subtype.ext (LinearMap.ext_ring (by simp))
      map_smul' := fun c v => Subtype.ext (LinearMap.ext_ring (by simp)) }
  have hreg := isLatticeFamily_regular (k := k) (K := K)
  have := hreg.isFiniteFamily.2
  have := hL.isFiniteFamily.1
  have := ((hL.restrict φ.1.ker).isFiniteFamily).1
  have : Module.Finite k (dualForms (regular : Place k K → Submodule k K)) :=
    Module.Finite.equiv (LinearEquiv.ofBijective _ (bijective_dualityPairing hreg)).symm
  have h2 : finrank k T.range ≤ genus k K := by
    refine (Submodule.finrank_le _).trans_eq ?_
    rw [finrank_dualForms hreg, genus]
  let S : T.ker →ₗ[k] H0 (restrict L φ.1.ker) :=
    { toFun := fun v => ⟨⟨v.1, LinearMap.mem_ker.2 <| by
          have h : (1 : K) • φ.1 v.1 = 0 :=
            LinearMap.congr_fun (congrArg Subtype.val (LinearMap.mem_ker.1 v.2)) (1 : K)
          rwa [one_smul] at h⟩, mem_H0.2 fun x => mem_H0.1 v.1.2 x⟩
      map_add' := fun v w => rfl
      map_smul' := fun c v => rfl }
  have h3 := LinearMap.finrank_le_finrank_of_injective (f := S) fun v w h =>
    Subtype.ext (Subtype.ext (congrArg (fun u => (u.1 : V)) h))
  have h4 := T.finrank_range_add_finrank_ker
  omega

/-- The induction for `finrank_H0_le`. -/
private theorem finrank_H0_le_aux.{v} {e : ℕ} (hg : genus k K < e) (n : ℕ) :
    ∀ {V : Type v} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
      [FiniteDimensional K V] {L : Place k K → Submodule k V} (_ : IsLatticeFamily L)
      (_ : ∀ W : Submodule K V, chi (restrict L W) ≤ finrank K W * e) (_ : finrank K V = n),
      finrank k (H0 L) ≤ n * e ∧ (finrank k (H1 L) ≠ 0 → finrank k (H0 L) < n * e) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ _ _ L hL h hV
    by_cases h1 : finrank k (H1 L) = 0
    · have hchi := h ⊤
      rw [chi_restrict_top hL, finrank_top, hV, chi, h1, Nat.cast_zero, sub_zero] at hchi
      exact ⟨by exact_mod_cast hchi, fun h => absurd h1 h⟩
    obtain ⟨W, hW, hle⟩ := exists_finrank_H0_restrict hL h1
    have h2 := (ih (finrank K W) (by omega) (hL.restrict W) (fun U => by
      rw [chi_restrict_restrict hL, ← Submodule.finrank_map_subtype_eq]
      exact h _) rfl).1
    have h3 : n * e = finrank K W * e + e := by rw [← hV, ← hW, add_mul, one_mul]
    exact ⟨by omega, fun _ => by omega⟩

/-- **The number of sections** of a bundle none of whose subbundles has too large Euler
characteristic; a bundle with first cohomology has fewer. -/
theorem finrank_H0_le (hL : IsLatticeFamily L) {e : ℕ} (hg : genus k K < e)
    (h : ∀ W : Submodule K V, chi (restrict L W) ≤ finrank K W * e) :
    finrank k (H0 L) ≤ finrank K V * e ∧
      (finrank k (H1 L) ≠ 0 → finrank k (H0 L) < finrank K V * e) :=
  finrank_H0_le_aux hg _ hL h rfl

omit [CharZero k] in
/-- The subbundles of a twist. -/
theorem chi_restrict_twist (hL : IsLatticeFamily L) {D : Place k K →₀ ℤ} {e : ℕ}
    (he : degree D + 1 - genus k K = e) (W : Submodule K V) :
    chi (restrict (twist L D) W) =
      chi (restrict L W) - finrank K W * (1 - genus k K : ℤ) + finrank K W * e := by
  rw [← twist_restrict, chi_twist_eq (hL.restrict W), ← he]
  ring

/-- The number of sections of a twist of a bundle without subbundles of positive degree. -/
theorem finrank_H0_twist_le (hL : IsLatticeFamily L)
    (h : ∀ W : Submodule K V, chi (restrict L W) ≤ finrank K W * (1 - genus k K : ℤ))
    {D : Place k K →₀ ℤ} {e : ℕ} (he : degree D + 1 - genus k K = e) (hg : genus k K < e) :
    finrank k (H0 (twist L D)) ≤ finrank K V * e ∧
      (chi L < finrank K V * (1 - genus k K : ℤ) →
        finrank k (H0 (twist L D)) < finrank K V * e) := by
  have h1 := finrank_H0_le (hL.twist D) hg fun W => by
    have := h W
    rw [chi_restrict_twist hL he]
    omega
  refine ⟨h1.1, fun h2 => ?_⟩
  by_cases h3 : finrank k (H1 (twist L D)) = 0
  · have h4 := chi_restrict_twist hL he ⊤
    rw [chi_restrict_top (hL.twist D), chi_restrict_top hL, finrank_top, chi, h3, Nat.cast_zero,
      sub_zero] at h4
    have h5 : (finrank k (H0 (twist L D)) : ℤ) < (finrank K V * e : ℕ) := by
      push_cast
      omega
    exact_mod_cast h5
  · exact h1.2 h3

variable (L) in
/-- The bundle has degree zero and no subbundle of positive degree. -/
structure IsSemistableFamily : Prop extends IsLatticeFamily L where
  /-- The degree is zero. -/
  chi_eq : chi L = finrank K V * (1 - genus k K : ℤ)
  /-- No subbundle has positive degree. -/
  chi_restrict_le (W : Submodule K V) :
    chi (restrict L W) ≤ finrank K W * (1 - genus k K : ℤ)

/-- **The number of sections of a twist of a semistable bundle**, which has no first
cohomology. -/
theorem IsSemistableFamily.finrank_H0_twist (h : IsSemistableFamily L) {D : Place k K →₀ ℤ} {e : ℕ}
    (he : degree D + 1 - genus k K = e) (hg : genus k K < e) :
    finrank k (H0 (twist L D)) = finrank K V * e := by
  refine le_antisymm (finrank_H0_twist_le h.toIsLatticeFamily h.chi_restrict_le he hg).1 ?_
  have h1 := chi_restrict_twist h.toIsLatticeFamily he ⊤
  rw [chi_restrict_top (h.twist D), chi_restrict_top h.toIsLatticeFamily, finrank_top, h.chi_eq,
    sub_self, zero_add, chi] at h1
  have h2 : ((finrank K V * e : ℕ) : ℤ) ≤ finrank k (H0 (twist L D)) := by
    push_cast
    omega
  exact_mod_cast h2

omit [CharZero k] in
/-- A subbundle of degree zero of a semistable bundle is semistable. -/
theorem IsSemistableFamily.restrict (h : IsSemistableFamily L) {W : Submodule K V}
    (hW : chi (restrict L W) = finrank K W * (1 - genus k K : ℤ)) :
    IsSemistableFamily (CurveField.restrict L W) where
  toIsLatticeFamily := h.toIsLatticeFamily.restrict W
  chi_eq := hW
  chi_restrict_le U := by
    rw [chi_restrict_restrict h.toIsLatticeFamily, ← Submodule.finrank_map_subtype_eq]
    exact h.chi_restrict_le _

omit [CharZero k] in
/-- The quotient by a subbundle of degree zero of a semistable bundle is semistable. -/
theorem IsSemistableFamily.quotient (h : IsSemistableFamily L) {W : Submodule K V}
    (hW : chi (CurveField.restrict L W) = finrank K W * (1 - genus k K : ℤ)) :
    IsSemistableFamily (CurveField.quotient L W) where
  toIsLatticeFamily := h.toIsLatticeFamily.quotient W
  chi_eq := by
    have h1 := chi_restrict_add_chi_quotient h.toIsLatticeFamily W
    rw [hW, h.chi_eq, ← W.finrank_quotient_add_finrank] at h1
    push_cast at h1
    linarith
  chi_restrict_le U := by
    have h1 := chi_restrict_quotient h.toIsLatticeFamily W U
    have h2 := h.chi_restrict_le (U.comap W.mkQ)
    rw [hW] at h1
    rw [← h1, finrank_comap_mkQ] at h2
    push_cast at h2
    linarith

end CurveField
