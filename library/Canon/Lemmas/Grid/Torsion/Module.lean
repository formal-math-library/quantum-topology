/-
Bounds for the torsion order and the range distance of modules from maps between them.
-/
import Canon.KnotFloer.TorsionOrder

/-!
# The torsion order and the range distance under maps

Injective maps compare torsion orders.  Maps `F : M → N` and `G : N → M` whose composites are
the identity up to what a power of `v` kills bound the distance of the two modules.  The range
distance is an ultrametric: the powers `d` with isomorphic ranges form an upward closed set.

## Main results

* `Module.powTorsionOrder_le_of_injective`: an injective map does not raise the torsion order.
* `Module.powRangeDistance_le_of_maps`: inverse maps up to what `v ^ d` kills give distance `≤ d`.
* `Module.powRangeDistance_triangle`: the distance is at most the larger of two consecutive ones.
* `Module.max_powTorsionOrder_le_powRangeDistance`: modules with different torsion orders are at
  distance at least the larger of them.
-/

namespace Module

variable {R : Type*} [CommRing R] {v : R} {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- A linear map carries torsion to torsion. -/
theorem map_mem_torsion (f : M →ₗ[R] N) {x : M} (hx : x ∈ Submodule.torsion R M) :
    f x ∈ Submodule.torsion R N := by
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).1 hx
  refine (Submodule.mem_torsion_iff _).2 ⟨a, ?_⟩
  rw [Submonoid.smul_def] at ha ⊢
  rw [← map_smul, ha, map_zero]

/-- The powers that kill the torsion bound the torsion order, and are those above it. -/
theorem powTorsionOrder_le_natCast_iff (k : ℕ) :
    powTorsionOrder v M ≤ k ↔ ∀ x ∈ Submodule.torsion R M, v ^ k • x = 0 := by
  refine ⟨fun h x hx => ?_, fun h => sInf_le ⟨k, h, rfl⟩⟩
  unfold powTorsionOrder at h
  rcases Set.eq_empty_or_nonempty {k : ℕ | ∀ y ∈ Submodule.torsion R M, v ^ k • y = 0} with
    he | hne
  · rw [he, Set.image_empty, sInf_empty] at h
    exact absurd h (not_le.2 (ENat.natCast_lt_top _))
  · obtain ⟨m, hm, hmeq⟩ := csInf_mem (hne.image ((↑) : ℕ → ℕ∞))
    rw [← hmeq, ENat.natCast_le_natCast] at h
    rw [← Nat.sub_add_cancel h, pow_add, mul_smul, hm x hx, smul_zero]

/-- A module with a bound on each finite bound of another has at most its torsion order. -/
theorem powTorsionOrder_le_of_forall {k : ℕ∞}
    (h : ∀ m : ℕ, k ≤ m → ∀ x ∈ Submodule.torsion R M, v ^ m • x = 0) :
    powTorsionOrder v M ≤ k := by
  cases k with
  | top => exact le_top
  | coe m => exact (powTorsionOrder_le_natCast_iff m).2 (h m le_rfl)

/-- A module that embeds has at most the torsion order of the other. -/
theorem powTorsionOrder_le_of_injective (f : M →ₗ[R] N) (hf : Function.Injective f) :
    powTorsionOrder v M ≤ powTorsionOrder v N :=
  powTorsionOrder_le_of_forall fun m hm x hx => hf <| by
    rw [map_smul, map_zero]
    exact (powTorsionOrder_le_natCast_iff m).1 hm _ (map_mem_torsion f hx)

/-- Isomorphic modules have the same torsion order. -/
theorem powTorsionOrder_congr_linearEquiv (e : M ≃ₗ[R] N) :
    powTorsionOrder v M = powTorsionOrder v N :=
  le_antisymm (powTorsionOrder_le_of_injective e.toLinearMap e.injective)
    (powTorsionOrder_le_of_injective e.symm.toLinearMap e.symm.injective)

/-- Finitely many copies of a module, at least one, have the torsion order of the module. -/
theorem powTorsionOrder_pi {ι : Type*} [Nonempty ι] :
    powTorsionOrder v (ι → M) = powTorsionOrder v M := by
  refine le_antisymm (powTorsionOrder_le_of_forall fun m hm x hx => funext fun i => ?_) ?_
  · exact (powTorsionOrder_le_natCast_iff m).1 hm _
      (map_mem_torsion (LinearMap.proj i : (ι → M) →ₗ[R] M) hx)
  · exact powTorsionOrder_le_of_injective
      (LinearMap.pi (fun _ : ι => (LinearMap.id : M →ₗ[R] M)))
      (fun x y h => congrFun h (Classical.arbitrary ι))

/-- A module without torsion has torsion order zero. -/
theorem powTorsionOrder_eq_zero_of_isTorsionFree [IsTorsionFree R M] :
    powTorsionOrder v M = 0 := by
  refine nonpos_iff_eq_zero.1 ((powTorsionOrder_le_natCast_iff 0).2 fun x hx => ?_)
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).1 hx
  rw [Submonoid.smul_def] at ha
  have : x = 0 := (isRegular_iff_mem_nonZeroDivisors.2 a.2).smul_eq_zero_iff_right.1 ha
  rw [this, smul_zero]

/-- Linear maps of ranges of `v ^ d` preserve the ranges of higher powers. -/
private theorem apply_mem_range_pow_add {d k : ℕ}
    (f : LinearMap.range (LinearMap.lsmul R M (v ^ d)) →ₗ[R]
      LinearMap.range (LinearMap.lsmul R N (v ^ d))) (x : M) :
    (f ⟨v ^ d • v ^ k • x, v ^ k • x, rfl⟩ : N) ∈
      LinearMap.range (LinearMap.lsmul R N (v ^ (d + k))) := by
  obtain ⟨y, hy⟩ := (f ⟨v ^ d • x, x, rfl⟩).2
  refine ⟨y, ?_⟩
  have hx : (⟨v ^ d • v ^ k • x, v ^ k • x, rfl⟩ : LinearMap.range (LinearMap.lsmul R M (v ^ d))) =
      v ^ k • ⟨v ^ d • x, x, rfl⟩ :=
    Subtype.ext (smul_comm _ _ _)
  rw [hx, map_smul, Submodule.coe_smul, ← hy, LinearMap.lsmul_apply, LinearMap.lsmul_apply,
    smul_smul, add_comm, pow_add]

/-- Isomorphic ranges of `v ^ d` give isomorphic ranges of all higher powers. -/
theorem nonempty_range_equiv_of_le {d d' : ℕ} (hd : d ≤ d')
    (h : Nonempty (LinearMap.range (LinearMap.lsmul R M (v ^ d)) ≃ₗ[R]
      LinearMap.range (LinearMap.lsmul R N (v ^ d)))) :
    Nonempty (LinearMap.range (LinearMap.lsmul R M (v ^ d')) ≃ₗ[R]
      LinearMap.range (LinearMap.lsmul R N (v ^ d'))) := by
  obtain ⟨e⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hM : LinearMap.range (LinearMap.lsmul R M (v ^ (d + k))) ≤
      LinearMap.range (LinearMap.lsmul R M (v ^ d)) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨v ^ k • x, by simp [smul_smul, pow_add, mul_comm]⟩
  have hN : LinearMap.range (LinearMap.lsmul R N (v ^ (d + k))) ≤
      LinearMap.range (LinearMap.lsmul R N (v ^ d)) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨v ^ k • x, by simp [smul_smul, pow_add, mul_comm]⟩
  refine ⟨LinearEquiv.ofLinearMap
    (((LinearMap.range (LinearMap.lsmul R N (v ^ d))).subtype.comp
      (e.toLinearMap.comp (Submodule.inclusion hM))).codRestrict _ ?_)
    (((LinearMap.range (LinearMap.lsmul R M (v ^ d))).subtype.comp
      (e.symm.toLinearMap.comp (Submodule.inclusion hN))).codRestrict _ ?_) ?_ ?_⟩
  · rintro ⟨_, x, rfl⟩
    convert apply_mem_range_pow_add e.toLinearMap x using 3
    simp [Submodule.inclusion_apply, smul_smul, pow_add]
  · rintro ⟨_, x, rfl⟩
    convert apply_mem_range_pow_add e.symm.toLinearMap x using 3
    simp [Submodule.inclusion_apply, smul_smul, pow_add]
  · exact LinearMap.ext fun y => Subtype.ext (by simp [Submodule.inclusion_apply])
  · exact LinearMap.ext fun y => Subtype.ext (by simp [Submodule.inclusion_apply])

/-- The range distance is at most `d` exactly when the ranges of `v ^ d` are isomorphic. -/
theorem powRangeDistance_le_natCast_iff (d : ℕ) :
    powRangeDistance v M N ≤ d ↔ Nonempty (LinearMap.range (LinearMap.lsmul R M (v ^ d)) ≃ₗ[R]
      LinearMap.range (LinearMap.lsmul R N (v ^ d))) := by
  refine ⟨fun h => ?_, fun h => sInf_le ⟨d, h, rfl⟩⟩
  unfold powRangeDistance at h
  rcases Set.eq_empty_or_nonempty {d : ℕ | Nonempty (LinearMap.range (LinearMap.lsmul R M (v ^ d))
      ≃ₗ[R] LinearMap.range (LinearMap.lsmul R N (v ^ d)))} with he | hne
  · rw [he, Set.image_empty, sInf_empty] at h
    exact absurd h (not_le.2 (ENat.natCast_lt_top _))
  · obtain ⟨m, hm, hmeq⟩ := csInf_mem (hne.image ((↑) : ℕ → ℕ∞))
    rw [← hmeq, ENat.natCast_le_natCast] at h
    exact nonempty_range_equiv_of_le h hm

/-- The range distance is symmetric. -/
theorem powRangeDistance_comm : powRangeDistance v M N = powRangeDistance v N M := by
  unfold powRangeDistance
  congr 2
  ext d
  exact ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩

/-- Isomorphic modules are at distance zero. -/
theorem powRangeDistance_eq_zero_of_linearEquiv (e : M ≃ₗ[R] N) :
    powRangeDistance v M N = 0 := by
  refine nonpos_iff_eq_zero.1 ((powRangeDistance_le_natCast_iff 0).2 ⟨?_⟩)
  refine (LinearEquiv.ofTop _ ?_).trans (e.trans (LinearEquiv.ofTop _ ?_).symm) <;>
    exact LinearMap.range_eq_top.2 fun x => ⟨x, by simp⟩

/-- **The range distance is an ultrametric.** -/
theorem powRangeDistance_triangle :
    powRangeDistance v M P ≤ max (powRangeDistance v M N) (powRangeDistance v N P) := by
  by_cases h1 : powRangeDistance v M N = ⊤
  · simp [h1]
  by_cases h2 : powRangeDistance v N P = ⊤
  · simp [h2]
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 h1
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 h2
  rw [← ha, ← hb, ← Nat.mono_cast.map_max, powRangeDistance_le_natCast_iff]
  obtain ⟨e⟩ := nonempty_range_equiv_of_le (le_max_left a b)
    ((powRangeDistance_le_natCast_iff a).1 ha.ge)
  obtain ⟨e'⟩ := nonempty_range_equiv_of_le (le_max_right a b)
    ((powRangeDistance_le_natCast_iff b).1 hb.ge)
  exact ⟨e.trans e'⟩

/-- **Inverse maps up to what `v ^ d` kills bound the distance by `d`.** -/
theorem powRangeDistance_le_of_maps (F : M →ₗ[R] N) (G : N →ₗ[R] M) {d : ℕ}
    (hGF : ∀ x, v ^ d • (G (F x) - x) = 0) (hFG : ∀ y, v ^ d • (F (G y) - y) = 0) :
    powRangeDistance v M N ≤ d := by
  refine (powRangeDistance_le_natCast_iff d).2 ⟨LinearEquiv.ofLinearMap
    (F.restrict fun x hx => ?_) (G.restrict fun y hy => ?_) ?_ ?_⟩
  · obtain ⟨x, rfl⟩ := hx
    exact ⟨F x, by simp⟩
  · obtain ⟨y, rfl⟩ := hy
    exact ⟨G y, by simp⟩
  · refine LinearMap.ext fun ⟨_, y, rfl⟩ => Subtype.ext ?_
    have := hFG y
    rw [smul_sub, sub_eq_zero] at this
    simpa using this
  · refine LinearMap.ext fun ⟨_, x, rfl⟩ => Subtype.ext ?_
    have := hGF x
    rw [smul_sub, sub_eq_zero] at this
    simpa using this

/-- The torsion order of the range of `v ^ d`. -/
theorem powTorsionOrder_range_le_iff (hv : v ∈ nonZeroDivisors R) (d j : ℕ) :
    powTorsionOrder v (LinearMap.range (LinearMap.lsmul R M (v ^ d))) ≤ j ↔
      powTorsionOrder v M ≤ (d + j : ℕ) := by
  rw [powTorsionOrder_le_natCast_iff, powTorsionOrder_le_natCast_iff]
  constructor
  · intro h x hx
    have := h ⟨v ^ d • x, x, rfl⟩ ((Submodule.mem_torsion_iff _).2 ?_)
    · rw [pow_add, mul_comm, mul_smul]
      exact congrArg Subtype.val this
    · obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).1 hx
      refine ⟨a, Subtype.ext ?_⟩
      rw [Submonoid.smul_def] at ha ⊢
      rw [Submodule.coe_smul, smul_comm, ha, smul_zero, ZeroMemClass.coe_zero]
  · rintro h ⟨_, x, rfl⟩ hy
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).1 hy
    refine Subtype.ext ?_
    have hx : x ∈ Submodule.torsion R M :=
      (Submodule.mem_torsion_iff _).2 ⟨a * ⟨v ^ d, pow_mem hv d⟩, by
        rw [mul_smul]
        exact congrArg Subtype.val ha⟩
    simpa [smul_smul, ← pow_add, add_comm] using h x hx

/-- **Modules with different torsion orders are at distance at least the larger of them.** -/
theorem max_powTorsionOrder_le_powRangeDistance (hv : v ∈ nonZeroDivisors R)
    (hne : powTorsionOrder v M ≠ powTorsionOrder v N) :
    max (powTorsionOrder v M) (powTorsionOrder v N) ≤ powRangeDistance v M N := by
  by_contra hlt
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 (not_le.1 hlt).ne_top
  obtain ⟨e⟩ := (powRangeDistance_le_natCast_iff d).1 hd.ge
  have key : ∀ j : ℕ, powTorsionOrder v M ≤ (d + j : ℕ) ↔ powTorsionOrder v N ≤ (d + j : ℕ) := by
    intro j
    rw [← powTorsionOrder_range_le_iff hv, ← powTorsionOrder_range_le_iff hv,
      powTorsionOrder_congr_linearEquiv e]
  have key' : ∀ m : ℕ, d ≤ m → (powTorsionOrder v M ≤ m ↔ powTorsionOrder v N ≤ m) := by
    intro m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact key j
  apply hlt
  rw [← hd]
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.1 h.ne_top
    rcases le_total s d with hsd | hsd
    · exact max_le (hs.ge.trans (by exact_mod_cast hsd))
        ((key' d le_rfl).1 (hs.ge.trans (by exact_mod_cast hsd)))
    · exact absurd ((key' s hsd).1 hs.ge) (not_le.2 (hs ▸ h))
  · obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.1 h.ne_top
    rcases le_total s d with hsd | hsd
    · exact max_le ((key' d le_rfl).2 (hs.ge.trans (by exact_mod_cast hsd)))
        (hs.ge.trans (by exact_mod_cast hsd))
    · exact absurd ((key' s hsd).2 hs.ge) (not_le.2 (hs ▸ h))

end Module
