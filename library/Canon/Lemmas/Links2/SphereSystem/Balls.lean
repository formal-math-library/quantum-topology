/-
Removing closed balls from a manifold and removing points.
-/
import Canon.Lemmas.Links2.SphereSystem.Capping

/-!
# Balls and points

In a 3-manifold the complement of finitely many disjoint closed balls is homeomorphic to the
complement of their centres.

* `Published2.SphereSystem.nonempty_homeomorph_compl_image`: a homeomorphism between two open
  subsets of a coordinate domain that is the identity away from a compact set extends by the
  identity.
* `Published2.SphereSystem.exists_homeomorph_radial`: the complement of the closed unit ball and
  that of its centre in Euclidean space.
* `Published2.SphereSystem.nonempty_homeomorph_compl_balls`: the complement of finitely many
  disjoint closed balls in a Hausdorff space.
-/

open Set Topology

namespace Published2.SphereSystem

open Classical in
/-- Extension by the identity of a map between the complements of two subsets of a coordinate
domain. -/
noncomputable def extendMap {A N : Type*} (e : A → N) {S T : Set A}
    (h : (Sᶜ : Set A) → (Tᶜ : Set A)) (y : N) : N :=
  if hy : ∃ a : (Sᶜ : Set A), e a = y then e (h hy.choose) else y

theorem extendMap_apply {A N : Type*} {e : A → N} (he : Function.Injective e) {S T : Set A}
    (h : (Sᶜ : Set A) → (Tᶜ : Set A)) (a : (Sᶜ : Set A)) : extendMap e h (e a) = e (h a) := by
  have hy : ∃ b : (Sᶜ : Set A), e b = e a := ⟨a, rfl⟩
  rw [extendMap, dif_pos hy, Subtype.ext (he hy.choose_spec)]

theorem extendMap_of_notMem {A N : Type*} {e : A → N} {S T : Set A}
    (h : (Sᶜ : Set A) → (Tᶜ : Set A)) {y : N} (hy : y ∉ range e) : extendMap e h y = y :=
  dif_neg fun ⟨a, ha⟩ => hy ⟨a, ha⟩

/-- The extension takes the complement of the image of `S` to that of the image of `T`. -/
theorem extendMap_mem {A N : Type*} {e : A → N} (he : Function.Injective e) {S T : Set A}
    (h : (Sᶜ : Set A) → (Tᶜ : Set A)) {y : N} (hy : y ∈ (e '' S)ᶜ) :
    extendMap e h y ∈ (e '' T)ᶜ := by
  by_cases hye : y ∈ range e
  · obtain ⟨a, rfl⟩ := hye
    rw [extendMap_apply he h ⟨a, fun ha => hy ⟨a, ha, rfl⟩⟩]
    rintro ⟨b, hb, hab⟩
    exact (h _).2 (he hab ▸ hb)
  · rw [extendMap_of_notMem h hye]
    rintro ⟨b, -, rfl⟩
    exact hye ⟨b, rfl⟩

/-- Extensions by the identity of inverse maps are inverse to each other. -/
theorem extendMap_extendMap {A N : Type*} {e : A → N} (he : Function.Injective e) {S T : Set A}
    {h : (Sᶜ : Set A) → (Tᶜ : Set A)} {k : (Tᶜ : Set A) → (Sᶜ : Set A)} (hk : ∀ a, k (h a) = a)
    {y : N} (hy : y ∈ (e '' S)ᶜ) : extendMap e k (extendMap e h y) = y := by
  by_cases hye : y ∈ range e
  · obtain ⟨a, rfl⟩ := hye
    rw [extendMap_apply he h ⟨a, fun ha => hy ⟨a, ha, rfl⟩⟩, extendMap_apply he k, hk]
  · rw [extendMap_of_notMem h hye, extendMap_of_notMem k hye]

variable {A N : Type*} [TopologicalSpace A] [TopologicalSpace N] [T2Space N] {e : A → N}
  (he : IsOpenEmbedding e) {S T K : Set A}

include he in
/-- The extension is continuous when the map is the identity away from a compact set. -/
theorem continuousOn_extendMap (hS : IsClosed S) (hK : IsCompact K) (hSK : S ⊆ K)
    {h : (Sᶜ : Set A) → (Tᶜ : Set A)} (hc : Continuous h)
    (hhK : ∀ a : (Sᶜ : Set A), (a : A) ∉ K → (h a : A) = a) :
    ContinuousOn (extendMap e h) (e '' S)ᶜ := by
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hye : y ∈ range e
  · obtain ⟨a, rfl⟩ := hye
    have h1 : IsOpenEmbedding fun a : (Sᶜ : Set A) => e a :=
      he.comp hS.isOpen_compl.isOpenEmbedding_subtypeVal
    refine (h1.continuousAt_iff (x := ⟨a, fun h => hy ⟨a, h, rfl⟩⟩)).1 ?_
    have h2 : (extendMap e h ∘ fun a : (Sᶜ : Set A) => e a) = fun a => e (h a) :=
      funext (extendMap_apply he.injective h)
    rw [h2]
    exact (he.continuous.comp (continuous_subtype_val.comp hc)).continuousAt
  · have h1 : IsOpen (e '' K)ᶜ := (hK.image he.continuous).isClosed.isOpen_compl
    refine continuousAt_id.congr (Filter.eventuallyEq_iff_exists_mem.2 ⟨_, h1.mem_nhds ?_, ?_⟩)
    · rintro ⟨a, -, rfl⟩
      exact hye ⟨a, rfl⟩
    · intro z hz
      by_cases hze : z ∈ range e
      · obtain ⟨a, rfl⟩ := hze
        have haK : a ∉ K := fun h => hz ⟨a, h, rfl⟩
        exact ((extendMap_apply he.injective h ⟨a, fun h => haK (hSK h)⟩).trans
          (congrArg e (hhK _ haK))).symm
      · exact (extendMap_of_notMem h hze).symm

include he in
/-- A homeomorphism between the complements of two closed subsets of a coordinate domain that is the
identity away from a compact set extends to the ambient space. -/
theorem nonempty_homeomorph_compl_image (hS : IsClosed S) (hT : IsClosed T) (hK : IsCompact K)
    (hSK : S ⊆ K) (hTK : T ⊆ K) (h : (Sᶜ : Set A) ≃ₜ (Tᶜ : Set A))
    (hhK : ∀ a : (Sᶜ : Set A), (a : A) ∉ K → (h a : A) = a) :
    Nonempty (((e '' S)ᶜ : Set N) ≃ₜ ((e '' T)ᶜ : Set N)) := by
  have hhK' : ∀ a : (Tᶜ : Set A), (a : A) ∉ K → (h.symm a : A) = a := fun a ha => by
    have h1 : h ⟨a, fun h => ha (hSK h)⟩ = a := Subtype.ext (hhK _ ha)
    rw [← h1, h.symm_apply_apply, h1]
  refine ⟨⟨⟨fun y => ⟨extendMap e h y, extendMap_mem he.injective h y.2⟩,
    fun y => ⟨extendMap e h.symm y, extendMap_mem he.injective h.symm y.2⟩, fun y => ?_,
    fun y => ?_⟩, ?_, ?_⟩⟩
  · exact Subtype.ext (extendMap_extendMap he.injective h.symm_apply_apply y.2)
  · exact Subtype.ext (extendMap_extendMap he.injective h.apply_symm_apply y.2)
  · exact (continuousOn_iff_continuous_domRestrict.1
      (continuousOn_extendMap he hS hK hSK h.continuous hhK)).subtype_mk _
  · exact (continuousOn_iff_continuous_domRestrict.1
      (continuousOn_extendMap he hT hK hTK h.symm.continuous hhK')).subtype_mk _

/-- The factor that stretches the complement of the unit ball to that of its centre, and the one
that shrinks it back. -/
theorem max_mul_min_eq_one {r : ℝ} (hr : 1 < r) :
    max 1 (1 / 2 + 1 / (min 1 (2 - 2 / r) * r)) * min 1 (2 - 2 / r) = 1 := by
  have hr0 : 0 < r := by linarith
  rcases le_total r 2 with h | h
  · have h1 : 2 - 2 / r ≤ 1 := by
      have : 1 ≤ 2 / r := (one_le_div hr0).2 h
      linarith
    have h2 : (2 - 2 / r) * r = 2 * (r - 1) := by
      field_simp
    have h3 : 1 ≤ 1 / 2 + 1 / (2 * (r - 1)) := by
      have : 1 / 2 ≤ 1 / (2 * (r - 1)) := one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
    rw [min_eq_right h1, h2, max_eq_right h3]
    have : r - 1 ≠ 0 := by linarith
    field_simp
    ring
  · have h1 : 1 ≤ 2 - 2 / r := by
      have : 2 / r ≤ 1 := (div_le_one hr0).2 h
      linarith
    have h2 : 1 / 2 + 1 / r ≤ 1 := by
      have : 1 / r ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h
      linarith
    rw [min_eq_left h1, one_mul, max_eq_left h2, one_mul]

/-- The factor that shrinks the complement of a point to that of the unit ball, and the one that
stretches it back. -/
theorem min_mul_max_eq_one {r : ℝ} (hr : 0 < r) :
    min 1 (2 - 2 / (max 1 (1 / 2 + 1 / r) * r)) * max 1 (1 / 2 + 1 / r) = 1 := by
  rcases le_total r 2 with h | h
  · have h1 : 1 ≤ 1 / 2 + 1 / r := by
      have : 1 / 2 ≤ 1 / r := one_div_le_one_div_of_le hr h
      linarith
    have h2 : (1 / 2 + 1 / r) * r = (r + 2) / 2 := by
      field_simp
    have h3 : 2 - 2 / ((r + 2) / 2) ≤ 1 := by
      have : 1 ≤ 2 / ((r + 2) / 2) := (one_le_div (by linarith)).2 (by linarith)
      linarith
    rw [max_eq_right h1, h2, min_eq_right h3]
    have : r + 2 ≠ 0 := by linarith
    field_simp
    ring
  · have h2 : 1 / 2 + 1 / r ≤ 1 := by
      have : 1 / r ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h
      linarith
    have h1 : 1 ≤ 2 - 2 / r := by
      have : 2 / r ≤ 1 := (div_le_one hr).2 h
      linarith
    rw [max_eq_left h2, one_mul, min_eq_left h1, one_mul]

/-- The complement of a family of closed unit balls is homeomorphic to that of their centres, by a
homeomorphism that is the identity outside the balls of radius two. -/
theorem exists_homeomorph_radial (ι V : Type*) [TopologicalSpace ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] :
    ∃ h : ((univ ×ˢ Metric.closedBall (0 : V) 1 : Set (ι × V))ᶜ : Set (ι × V)) ≃ₜ
      ((univ ×ˢ {0} : Set (ι × V))ᶜ : Set (ι × V)),
      ∀ a : ((univ ×ˢ Metric.closedBall (0 : V) 1 : Set (ι × V))ᶜ : Set (ι × V)),
        (a : ι × V) ∉ univ ×ˢ Metric.closedBall (0 : V) 2 → (h a : ι × V) = a := by
  have h1 : ∀ a : ((univ ×ˢ Metric.closedBall (0 : V) 1 : Set (ι × V))ᶜ : Set (ι × V)),
      1 < ‖(a : ι × V).2‖ := fun a => not_le.1 fun h =>
    a.2 ⟨trivial, mem_closedBall_zero_iff.2 h⟩
  have h2 : ∀ a : ((univ ×ˢ {0} : Set (ι × V))ᶜ : Set (ι × V)), 0 < ‖(a : ι × V).2‖ := fun a =>
    norm_pos_iff.2 fun h => a.2 ⟨trivial, h⟩
  have h3 : ∀ r : ℝ, 1 < r → 0 < min 1 (2 - 2 / r) := fun r hr =>
    lt_min one_pos (sub_pos.2 ((div_lt_iff₀ (by linarith)).2 (by linarith)))
  have h4 : ∀ r : ℝ, 0 < r → 0 < max 1 (1 / 2 + 1 / r) := fun r hr => lt_max_of_lt_left one_pos
  have h5 : ∀ a : ((univ ×ˢ Metric.closedBall (0 : V) 1 : Set (ι × V))ᶜ : Set (ι × V)),
      ‖min 1 (2 - 2 / ‖a.1.2‖) • a.1.2‖ = min 1 (2 - 2 / ‖a.1.2‖) * ‖a.1.2‖ := fun a => by
    rw [norm_smul, Real.norm_of_nonneg (h3 _ (h1 a)).le]
  have h6 : ∀ a : ((univ ×ˢ {0} : Set (ι × V))ᶜ : Set (ι × V)),
      ‖max 1 (1 / 2 + 1 / ‖a.1.2‖) • a.1.2‖ = max 1 (1 / 2 + 1 / ‖a.1.2‖) * ‖a.1.2‖ := fun a => by
    rw [norm_smul, Real.norm_of_nonneg (h4 _ (h2 a)).le]
  refine ⟨⟨⟨fun a => ⟨(a.1.1, min 1 (2 - 2 / ‖a.1.2‖) • a.1.2), fun h => ?_⟩,
    fun a => ⟨(a.1.1, max 1 (1 / 2 + 1 / ‖a.1.2‖) • a.1.2), fun h => ?_⟩, fun a => ?_, fun a => ?_⟩,
    ?_, ?_⟩, fun a ha => ?_⟩
  · exact (smul_ne_zero (h3 _ (h1 a)).ne' (norm_pos_iff.1 (one_pos.trans (h1 a)))) h.2
  · have h7 := mem_closedBall_zero_iff.1 h.2
    rw [h6] at h7
    have h8 := mul_le_mul_of_nonneg_right (le_max_right 1 (1 / 2 + 1 / ‖a.1.2‖)) (h2 a).le
    have h9 : (1 / 2 + 1 / ‖a.1.2‖) * ‖a.1.2‖ = ‖a.1.2‖ / 2 + 1 := by
      have := (h2 a).ne'
      field_simp
    linarith [h2 a]
  · refine Subtype.ext (Prod.ext rfl ?_)
    change max 1 (1 / 2 + 1 / ‖min 1 (2 - 2 / ‖a.1.2‖) • a.1.2‖) •
      min 1 (2 - 2 / ‖a.1.2‖) • a.1.2 = _
    rw [h5, smul_smul, max_mul_min_eq_one (h1 a), one_smul]
  · refine Subtype.ext (Prod.ext rfl ?_)
    change min 1 (2 - 2 / ‖max 1 (1 / 2 + 1 / ‖a.1.2‖) • a.1.2‖) •
      max 1 (1 / 2 + 1 / ‖a.1.2‖) • a.1.2 = _
    rw [h6, smul_smul, min_mul_max_eq_one (h2 a), one_smul]
  · have h7 : Continuous fun a : ((univ ×ˢ Metric.closedBall (0 : V) 1 : Set (ι × V))ᶜ :
        Set (ι × V)) => 2 / ‖a.1.2‖ :=
      continuous_const.div₀ (by fun_prop) fun a => (one_pos.trans (h1 a)).ne'
    exact Continuous.subtype_mk (by fun_prop) _
  · have h7 : Continuous fun a : ((univ ×ˢ {0} : Set (ι × V))ᶜ : Set (ι × V)) => 1 / ‖a.1.2‖ :=
      continuous_const.div₀ (by fun_prop) fun a => (h2 a).ne'
    exact Continuous.subtype_mk (by fun_prop) _
  · have h7 : 2 < ‖a.1.2‖ := not_le.1 fun h => ha ⟨trivial, mem_closedBall_zero_iff.2 h⟩
    have h8 : 1 ≤ 2 - 2 / ‖a.1.2‖ := by
      have : 2 / ‖a.1.2‖ ≤ 1 := (div_le_one (two_pos.trans h7)).2 h7.le
      linarith
    exact Prod.ext rfl ((congrArg (· • a.1.2) (min_eq_left h8)).trans (one_smul ℝ _))

/-- Let `e` be a finite family of disjoint copies of a finite-dimensional vector space in a
Hausdorff space.  The complement of their closed unit balls is homeomorphic to that of their
centres. -/
theorem nonempty_homeomorph_compl_balls {ι V N : Type*} [TopologicalSpace ι] [CompactSpace ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace N]
    [T2Space N] {e : ι × V → N} (he : IsOpenEmbedding e) :
    Nonempty (((e '' univ ×ˢ Metric.closedBall 0 1)ᶜ : Set N) ≃ₜ
      ((e '' univ ×ˢ {0})ᶜ : Set N)) := by
  obtain ⟨h, hh⟩ := exists_homeomorph_radial ι V
  have := FiniteDimensional.proper ℝ V
  exact nonempty_homeomorph_compl_image he (isClosed_univ.prod Metric.isClosed_closedBall)
    (isClosed_univ.prod isClosed_singleton)
    (isCompact_univ.prod (isCompact_closedBall (0 : V) 2))
    (prod_mono subset_rfl (Metric.closedBall_subset_closedBall one_le_two))
    (prod_mono subset_rfl (singleton_subset_iff.2 (Metric.mem_closedBall_self zero_le_two))) h hh

end Published2.SphereSystem
