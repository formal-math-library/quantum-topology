/-
The dual group of a Cartan datum of finite type is a group.
-/
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.FilteredExp
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.RootParts
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.Torus

/-!
# The dual group is a group

For a Cartan datum of finite type the unipotent elements of each nilradical form a group: the
product of two is an automorphism that is the identity to first order for the filtration by
height. Torus elements normalise these groups, so the dual group is closed under products and
inverses.

* `FurtherTheory.DualPoissonClosure.mul_mem_dualGroup`, `exists_inverse_mem_dualGroup`.
-/

noncomputable section

open CartanMatrix QuantumGroup FurtherTheory.DualPoissonExp FurtherTheory.DualPoissonRoots
  FurtherTheory.DualPoissonTorus FurtherTheory.DualPoissonFiniteType

namespace FurtherTheory.DualPoissonClosure

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

variable (C) in
/-- The filtration by height, upwards for `ε = 1` and downwards for `ε = -1`. -/
def filtration (ε : ℤˣ) (m : ℤ) : Submodule ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
  rootSum C {β | m ≤ ε * ∑ i, β i}

/-- A multiple of the element that grades by height acts by the height. -/
theorem lie_heightElement {β : I → ℤ} {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ rootPart C β) :
    ⁅DualPoissonUnique.heightElement C, x⁆ = ((C.index * ∑ i, β i : ℤ) : ℂ) • x := by
  rw [DualPoissonUnique.heightElement, sum_lie]
  simp only [smul_lie, mem_rootPart.1 hx, smul_smul, ← Finset.sum_smul, ← Int.cast_mul,
    ← Int.cast_sum]
  congr 2
  simp only [CartanDatum.toWeight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    CartanDatum.simpleRoot, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← DualPoissonUnique.sum_adjugate_mul_cartan C i, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The parts of large height lie in the filtration. -/
theorem mem_filtration {ε : ℤˣ} {m : ℤ} {β : I → ℤ} (hβ : m ≤ ε * ∑ i, β i)
    {x : Matrix.ToLieAlgebra ℂ C.cartan} (hx : x ∈ rootPart C β) : x ∈ filtration C ε m :=
  mem_rootSum hβ hx

/-- The parts of large height span the filtration. -/
theorem filtration_le {ε : ℤˣ} {m : ℤ} {W : Submodule ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (h : ∀ β : I → ℤ, m ≤ ε * ∑ i, β i → rootPart C β ≤ W) : filtration C ε m ≤ W :=
  iSup_le fun β => h β.1 β.2

/-- The filtration by height has a grading element. -/
theorem exists_isGradedBy (hC : C.IsFiniteType) (ε : ℤˣ) :
    ∃ h N, IsGradedBy (filtration C ε) h N := by
  obtain ⟨N, hN⟩ := exists_height_lt hC
  have hi : (C.index : ℂ) ≠ 0 := Int.cast_ne_zero.2 (C.index_ne_zero hC)
  have habs : ∀ (β : I → ℤ) (x : Matrix.ToLieAlgebra ℂ C.cartan), x ∈ rootPart C β → x ≠ 0 →
      -(N : ℤ) < ε * ∑ i, β i ∧ ε * ∑ i, β i < N := fun β x hx h0 => by
    have h := abs_lt.1 (hN β x hx h0)
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa using h
    · constructor <;> simp <;> omega
  refine ⟨((ε : ℤ) : ℂ) • (C.index : ℂ)⁻¹ • DualPoissonUnique.heightElement C, N, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro a b hab
    exact filtration_le fun β hβ x hx => mem_filtration (hab.trans hβ) hx
  · intro a b x y hx hy
    refine lie_mem_rootSum (fun β hβ γ hγ => ?_) hx hy
    change a ≤ _ at hβ
    change b ≤ _ at hγ
    change a + b ≤ ε * ∑ i, (β i + γ i)
    rw [Finset.sum_add_distrib, mul_add]
    exact add_le_add hβ hγ
  · refine mem_filtration (β := 0) (by simp) (cartanSpan_le_rootPart (Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_))))
    exact Submodule.subset_span ⟨j, rfl⟩
  · intro m x hx
    refine (filtration_le (W := (filtration C ε (m + 1)).comap (LieAlgebra.ad ℂ _
      (((ε : ℤ) : ℂ) • (C.index : ℂ)⁻¹ • DualPoissonUnique.heightElement C) - (m : ℂ) • 1))
      fun β hβ y hy => ?_) hx
    have e : (LieAlgebra.ad ℂ _ (((ε : ℤ) : ℂ) • (C.index : ℂ)⁻¹ •
        DualPoissonUnique.heightElement C) - (m : ℂ) • 1) y =
          ((ε * ∑ i, β i - m : ℤ) : ℂ) • y := by
      rw [LinearMap.sub_apply, LieAlgebra.ad_apply, smul_lie, smul_lie, lie_heightElement hy,
        LinearMap.smul_apply, Module.End.one_apply, smul_smul, smul_smul, ← sub_smul]
      congr 1
      push_cast
      field_simp
    change _ ∈ filtration C ε (m + 1)
    rw [e]
    rcases hβ.eq_or_lt with h | h
    · rw [← h, sub_self, Int.cast_zero, zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (mem_filtration h hy)
  · refine eq_top_iff.2 (rootSum_eq_top.ge.trans (iSup_le fun β x hx => ?_))
    by_cases h0 : x = 0
    · rw [h0]
      exact zero_mem _
    · exact mem_filtration (habs _ x hx h0).1.le hx
  · refine eq_bot_iff.2 (filtration_le fun β hβ x hx => ?_)
    by_contra h0
    exact absurd hβ (not_le.2 (habs _ x hx h0).2)

/-- The nilradical `𝔫₊` is the first step upwards. -/
theorem posNilradical_eq (hC : C.IsFiniteType) :
    (posNilradical C.cartan).toSubmodule = filtration C 1 1 := by
  have hle : (posNilradical C.cartan).toSubmodule ≤ filtration C 1 1 :=
    posNilradical_le_rootSum.trans (rootSum_mono fun β (hβ : 0 < β) => by
      change (1 : ℤ) ≤ ((1 : ℤˣ) : ℤ) * _
      have := Fintype.sum_pos hβ
      simp
      omega)
  refine le_antisymm hle fun x hx => ?_
  obtain ⟨p, hp, h, hh, m, hm, rfl⟩ := exists_decomposition (C := C) x
  have h1 : h + m ∈ filtration C 1 1 := by
    have := sub_mem hx (hle hp)
    rwa [add_assoc, add_sub_cancel_left] at this
  have h2 : h + m ∈ rootSum C {β | ∑ i, β i ≤ 0} := by
    refine add_mem (mem_rootSum (β := 0) (by simp) (cartanSpan_le_rootPart hh))
      (rootSum_mono (fun β (hβ : β < 0) => ?_) (negNilradical_le_rootSum hm))
    exact Finset.sum_nonpos fun i _ => hβ.le i
  have h0 : h + m = 0 := eq_zero_of_mem_rootSum hC (Set.disjoint_left.2 fun β
    (hβ : 1 ≤ ((1 : ℤˣ) : ℤ) * ∑ i, β i) (hβ' : ∑ i, β i ≤ 0) => by simp at hβ; omega) h1 h2
  rwa [add_assoc, h0, add_zero]

/-- The nilradical `𝔫₋` is the first step downwards. -/
theorem negNilradical_eq (hC : C.IsFiniteType) :
    (negNilradical C.cartan).toSubmodule = filtration C (-1) 1 := by
  have hle : (negNilradical C.cartan).toSubmodule ≤ filtration C (-1) 1 :=
    negNilradical_le_rootSum.trans (rootSum_mono fun β (hβ : β < 0) => by
      change (1 : ℤ) ≤ ((-1 : ℤˣ) : ℤ) * _
      have := Fintype.sum_pos (neg_pos.2 hβ)
      simp at this ⊢
      omega)
  refine le_antisymm hle fun x hx => ?_
  obtain ⟨p, hp, h, hh, m, hm, rfl⟩ := exists_decomposition (C := C) x
  have h1 : p + h ∈ filtration C (-1) 1 := by
    have := sub_mem hx (hle hm)
    rwa [add_sub_cancel_right] at this
  have h2 : p + h ∈ rootSum C {β | 0 ≤ ∑ i, β i} := by
    refine add_mem (rootSum_mono (fun β (hβ : 0 < β) => ?_) (posNilradical_le_rootSum hp))
      (mem_rootSum (β := 0) (by simp) (cartanSpan_le_rootPart hh))
    exact Finset.sum_nonneg fun i _ => hβ.le i
  have h0 : p + h = 0 := eq_zero_of_mem_rootSum hC (Set.disjoint_left.2 fun β
    (hβ : 1 ≤ ((-1 : ℤˣ) : ℤ) * ∑ i, β i) (hβ' : 0 ≤ ∑ i, β i) => by simp at hβ; omega) h1 h2
  rwa [h0, zero_add]

/-- The unipotent elements of a nilradical are closed under products. -/
theorem mul_unipotent (hC : C.IsFiniteType) {ε : ℤˣ}
    {n : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hn : n.toSubmodule = filtration C ε 1) {u v : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hu : IsUnipotentElement C.cartan n u) (hv : IsUnipotentElement C.cartan n v) :
    IsUnipotentElement C.cartan n (u * v) := by
  let : Module ℚ (Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan)) :=
    Module.compHom _ (algebraMap ℚ ℂ)
  obtain ⟨h, N, hF⟩ := exists_isGradedBy hC ε
  obtain ⟨x, hx, hxn, rfl⟩ := hu
  obtain ⟨y, hy, hyn, rfl⟩ := hv
  rw [← LieSubalgebra.mem_toSubmodule, hn] at hx hy
  have h1 := hF.exp_sub_one_mem (hF.ad_mem hx)
  have h2 := hF.exp_sub_one_mem (hF.ad_mem hy)
  obtain ⟨z, hz, hzn, he⟩ := hF.exists_exp_ad_eq
    (φ := IsNilpotent.exp (LieAlgebra.ad ℂ _ x) * IsNilpotent.exp (LieAlgebra.ad ℂ _ y))
    (fun a b => by
      rw [Module.End.mul_apply, exp_ad_lie hyn, exp_ad_lie hxn]
      rfl) (by
      have e : ∀ a b : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan),
          a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := fun a b => by noncomm_ring
      rw [e]
      exact add_mem (add_mem (hF.raising_mono (by norm_num) (mul_mem_raising h1 h2)) h1) h2)
  exact ⟨z, by rwa [← LieSubalgebra.mem_toSubmodule, hn], hzn, he⟩

/-- A torus element preserves degrees. -/
theorem torus_mem {c : I → ℂˣ} {t : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (ht : IsTorusElement C.cartan c t) {ε : ℤˣ} {m : ℤ} {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ filtration C ε m) : t x ∈ filtration C ε m := by
  refine (filtration_le (W := (filtration C ε m).comap t) fun β hβ y hy => ?_) hx
  refine mem_filtration hβ (mem_rootPart.2 fun j => ?_)
  have hH : t (serreH C.cartan j) = serreH C.cartan j := by
    have h : serreH C.cartan j = ⁅serreE C.cartan j, serreF C.cartan j⁆ := by
      rw [serre_lie_E_F, if_pos rfl]
    rw [h, ht.1, (ht.2 j).1, (ht.2 j).2, smul_lie, lie_smul, smul_smul, Units.mul_inv, one_smul]
  rw [← hH, ← ht.1, mem_rootPart.1 hy, map_smul]

/-- Torus elements normalise the unipotent elements of a nilradical. -/
theorem exists_torus_mul (hC : C.IsFiniteType) {ε : ℤˣ}
    {n : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hn : n.toSubmodule = filtration C ε 1) {c : I → ℂˣ}
    {t u : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan)} (ht : IsTorusElement C.cartan c t)
    (hu : IsUnipotentElement C.cartan n u) :
    ∃ v, IsUnipotentElement C.cartan n v ∧ t * u = v * t := by
  let : Module ℚ (Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan)) :=
    Module.compHom _ (algebraMap ℚ ℂ)
  let : Module ℚ (Matrix.ToLieAlgebra ℂ C.cartan) := Module.compHom _ (algebraMap ℚ ℂ)
  obtain ⟨h, N, hF⟩ := exists_isGradedBy hC ε
  obtain ⟨x, hx, hxn, rfl⟩ := hu
  rw [← LieSubalgebra.mem_toSubmodule, hn] at hx
  have hx' := torus_mem ht hx
  have hn' : IsNilpotent (LieAlgebra.ad ℂ _ (t x)) := ⟨_, hF.pow_eq_zero (hF.ad_mem hx')⟩
  refine ⟨_, ⟨t x, by rwa [← LieSubalgebra.mem_toSubmodule, hn], hn', rfl⟩, ?_⟩
  exact (Module.End.commute_exp_left_of_commute (g := t) hxn hn'
    (LinearMap.ext fun y => (ht.1 x y).symm)).symm

/-- **The dual group is closed under products.** -/
theorem mul_mem_dualGroup (hC : C.IsFiniteType)
    {p q : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan) ×
      Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hp : p ∈ dualGroup C.cartan) (hq : q ∈ dualGroup C.cartan) : p * q ∈ dualGroup C.cartan := by
  obtain ⟨c, u, t, v, t', hu, ht, hv, ht', rfl⟩ := hp
  obtain ⟨d, u₂, s, v₂, s', hu₂, hs, hv₂, hs', rfl⟩ := hq
  obtain ⟨w, hw, he⟩ := exists_torus_mul hC (posNilradical_eq hC) ht hu₂
  obtain ⟨w', hw', he'⟩ := exists_torus_mul hC (negNilradical_eq hC) ht' hv₂
  refine ⟨c * d, u * w, t * s, v * w', t' * s', mul_unipotent hC (posNilradical_eq hC) hu hw,
    ht.mul hs, mul_unipotent hC (negNilradical_eq hC) hv hw', ?_, Prod.ext ?_ ?_⟩
  · convert ht'.mul hs' using 1
    funext i
    simp [mul_comm]
  · change u * t * (u₂ * s) = u * w * (t * s)
    rw [mul_assoc u t, ← mul_assoc t, he]
    simp only [mul_assoc]
  · change v * t' * (v₂ * s') = v * w' * (t' * s')
    rw [mul_assoc v t', ← mul_assoc t', he']
    simp only [mul_assoc]

/-- **The dual group has inverses.** -/
theorem exists_inverse_mem_dualGroup (hC : C.IsFiniteType)
    {p : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan) ×
      Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan)} (hp : p ∈ dualGroup C.cartan) :
    ∃ q ∈ dualGroup C.cartan, p * q = 1 ∧ q * p = 1 := by
  obtain ⟨c, u, t, v, t', hu, ht, hv, ht', rfl⟩ := hp
  obtain ⟨u', hu', huu', hu'u⟩ := exists_unipotent_inverse hu
  obtain ⟨v', hv', hvv', hv'v⟩ := exists_unipotent_inverse hv
  have h1 : t * t' = 1 := isTorusElement_unique (by convert ht.mul ht' using 1; funext i; simp)
    isTorusElement_one
  have h2 : t' * t = 1 := isTorusElement_unique (by convert ht'.mul ht using 1; funext i; simp)
    isTorusElement_one
  obtain ⟨w, hw, he⟩ := exists_torus_mul hC (posNilradical_eq hC) ht' hu'
  obtain ⟨w', hw', he'⟩ := exists_torus_mul hC (negNilradical_eq hC) ht hv'
  have key : ∀ {a b x y : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}, a * b = 1 → x * y = 1 →
      x * a * (b * y) = 1 := fun {a b x y} hab hxy => by
    rw [mul_assoc, ← mul_assoc a, hab, one_mul, hxy]
  refine ⟨(w * t', w' * t), ⟨fun i => (c i)⁻¹, w, t', w', t, hw, ht', hw', by simpa using ht, rfl⟩,
    ?_, ?_⟩ <;> rw [← he, ← he']
  · exact Prod.ext (key h1 huu') (key h2 hvv')
  · exact Prod.ext (key hu'u h2) (key hv'v h1)

end FurtherTheory.DualPoissonClosure

end
