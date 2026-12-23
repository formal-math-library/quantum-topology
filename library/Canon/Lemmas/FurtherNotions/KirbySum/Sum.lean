/-
Two relative 2-handlebodies side by side.
-/
import Canon.Lemmas.FurtherNotions.KirbySum.Wall
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.CarriedFeet
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardFeet

/-!
# The boundary connected sum of relative 2-handlebodies

A relative 2-handlebody built on `M_{s,t}` and one built on `M_{s',t'}` are put side by side, on the
two sides of a wall.  The result is built on `M_{s + s',t + t'}`.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Handlebody.beside`: the boundary connected sum.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.isEmbedding_putLeft`,
  `FurtherNotions.RelativeHandlebody.OneHandlebody.isEmbedding_putRight`: the front boundaries of the
  two handlebodies are embedded in that of the sum.
* `FurtherNotions.RelativeHandlebody.Handlebody.trace_beside`: the framed link of the sum is drawn as
  the union of the two framed links.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbySum

open RelativeHandlebody

variable {s t : ℕ} {h : ℝ}

/-- The first coordinates of the feet of a standard handle. -/
theorem standardFoot_apply_zero_mem (i : ℕ) (z : ℝ) (b : Bool) {v : Space}
    (hv : v ∈ closedBall (0 : Space) 2) : standardFoot i z b v 0 ∈ Icc (2 * i + 1 / 4 : ℝ)
      (2 * i + 7 / 4) := by
  have := abs_le.1 (abs_apply_le hv 0)
  cases b <;> simp only [standardFoot] <;> constructor <;> simp <;> linarith

/-- Away from the wall, the map to the left side only compresses the slab. -/
theorem putLeft_eq {p : Space} (hp : p 0 + 1 / 4 ≤ wall s t (compress h (p 2))) :
    putLeft s t h p = !₂[p 0, p 1, compress h (p 2)] := by
  simp only [putLeft, warp]
  rw [squeeze_of_ge (by linarith), sub_sub_cancel]

/-- Away from the wall, the map to the right side compresses the slab and moves everything to the
right by the distance of the wall. -/
theorem putRight_eq {p : Space} (hp : 1 / 4 ≤ p 0) :
    putRight s t h p = !₂[wall s t (compress h (p 2)) + p 0, p 1, compress h (p 2)] := by
  simp only [putRight, warp]
  rw [squeeze_of_ge hp]

/-- On the left side the handles on the floor stay where they are. -/
theorem carriesFeet_putLeft_floor (hh : 1 ≤ h) {i : ℕ} (hi : i < s) :
    CarriesFeet (putLeft s t h) (standardFoot i 0) (standardFoot i 0) := fun b v hv => by
  have h0 := standardFoot_apply_zero_mem i 0 b hv
  have h2 := abs_le.1 (abs_apply_le hv 2)
  have hi' : (i : ℝ) + 1 ≤ s := by exact_mod_cast hi
  have hz : compress h (standardFoot i 0 b v 2) = v 2 / 8 := by
    rw [standardFoot_apply_two, zero_add, compress_of_le hh (by linarith)]
  rw [comp_apply, putLeft_eq (by rw [hz, wall_of_le s t (by linarith)]; linarith [h0.2]), hz]
  ext j
  cases b <;> fin_cases j <;> simp [standardFoot]

/-- On the left side the handles on the ceiling of the slab of height `h` become the same handles
on the ceiling of the slab of height `1`. -/
theorem carriesFeet_putLeft_ceiling (hh : 1 ≤ h) {i : ℕ} (hi : i < t) :
    CarriesFeet (putLeft s t h) (standardFoot i h) (standardFoot i 1) := fun b v hv => by
  have h0 := standardFoot_apply_zero_mem i h b hv
  have h2 := abs_le.1 (abs_apply_le hv 2)
  have hi' : (i : ℝ) + 1 ≤ t := by exact_mod_cast hi
  have hz : compress h (standardFoot i h b v 2) = 1 + v 2 / 8 := by
    rw [standardFoot_apply_two, compress_of_ge hh (by linarith)]
    ring
  rw [comp_apply, putLeft_eq (by rw [hz, wall_of_ge s t (by linarith)]; linarith [h0.2]), hz]
  ext j
  cases b <;> fin_cases j <;> simp [standardFoot]

/-- On the right side the handle `i` on the floor becomes the handle `s + i`. -/
theorem carriesFeet_putRight_floor (hh : 1 ≤ h) (i : ℕ) :
    CarriesFeet (putRight s t h) (standardFoot i 0) (standardFoot (s + i) 0) := fun b v hv => by
  have h0 := standardFoot_apply_zero_mem i 0 b hv
  have h2 := abs_le.1 (abs_apply_le hv 2)
  have hz : compress h (standardFoot i 0 b v 2) = v 2 / 8 := by
    rw [standardFoot_apply_two, zero_add, compress_of_le hh (by linarith)]
  rw [comp_apply, putRight_eq (by linarith [h0.1, i.cast_nonneg (α := ℝ)]), hz,
    wall_of_le s t (by linarith)]
  ext j
  cases b <;> fin_cases j <;> simp [standardFoot] <;> ring

/-- On the right side the handle `i` on the ceiling of the slab of height `h` becomes the handle
`t + i` on the ceiling of the slab of height `1`. -/
theorem carriesFeet_putRight_ceiling (hh : 1 ≤ h) (i : ℕ) :
    CarriesFeet (putRight s t h) (standardFoot i h) (standardFoot (t + i) 1) := fun b v hv => by
  have h0 := standardFoot_apply_zero_mem i h b hv
  have h2 := abs_le.1 (abs_apply_le hv 2)
  have hz : compress h (standardFoot i h b v 2) = 1 + v 2 / 8 := by
    rw [standardFoot_apply_two, compress_of_ge hh (by linarith)]
    ring
  rw [comp_apply, putRight_eq (by linarith [h0.1, i.cast_nonneg (α := ℝ)]), hz,
    wall_of_ge s t (by linarith)]
  ext j
  cases b <;> fin_cases j <;> simp [standardFoot] <;> ring

/-- A map of space induces an embedding of front boundaries when it carries feet to feet and the
other feet do not meet its range. -/
theorem IsPositiveEmbedding.isEmbedding {R R' : Region} {g : Space → Space}
    (hg : IsPositiveEmbedding g) (hc : ∀ p ∈ R.carrier, g p ∈ R'.carrier)
    (hf : ∀ φ ∈ R.feet, ∃ φ' ∈ R'.feet, CarriesFeet g φ φ')
    (hf' : ∀ φ' ∈ R'.feet, (∃ φ ∈ R.feet, CarriesFeet g φ φ') ∨
      ∀ b, ∀ v ∈ closedBall (0 : Space) 2, φ' b v ∉ range g)
    (hs : ∀ φ ∈ R.feet, ∀ b, ∀ v ∈ shell, φ b v ∈ R.carrier → φ (!b) (invert v) ∈ R.carrier) :
    R.IsEmbedding R' g := by
  have key : ∀ φ' ∈ R'.feet, ∀ b, ∀ v ∈ closedBall (0 : Space) 2, ∀ p, φ' b v = g p →
      ∃ φ ∈ R.feet, CarriesFeet g φ φ' := fun φ' hφ' b v hv p e =>
    (hf' φ' hφ').resolve_right fun h => h b v hv ⟨p, e.symm⟩
  have h2 : closedBall (0 : Space) (1 / 2) ⊆ closedBall 0 2 :=
    closedBall_subset_closedBall (by norm_num)
  refine ⟨hg.contDiff, fun p _ => hg.injective_fderiv p, fun p hp => ⟨hc p hp.1, fun h => ?_⟩,
    fun p _ q _ => ⟨?_, ?_⟩, fun p hp q hq h => ?_⟩
  · simp only [mem_iUnion] at h
    obtain ⟨φ', hφ', b, v, hv, e⟩ := h
    obtain ⟨φ, hφ, hφφ'⟩ := key φ' hφ' b v (h2 hv) p e
    rw [hφφ' b (h2 hv)] at e
    exact hp.2 (mem_biUnion hφ (mem_iUnion.2 ⟨b, v, hv, hg.injective e⟩))
  · rintro (e | ⟨φ', hφ', b, v, hv, e, e'⟩)
    · exact Or.inl (hg.injective e)
    · obtain ⟨φ, hφ, hφφ'⟩ := key φ' hφ' b v (mem_closedBall_of_mem_shell hv) p e.symm
      rw [hφφ' b (mem_closedBall_of_mem_shell hv)] at e
      rw [hφφ' (!b) (mem_closedBall_of_mem_shell (invert_mem_shell hv))] at e'
      exact Or.inr ⟨φ, hφ, b, v, hv, hg.injective e, hg.injective e'⟩
  · rintro (rfl | ⟨φ, hφ, b, v, hv, rfl, rfl⟩)
    · exact Or.inl rfl
    · obtain ⟨φ', hφ', hφφ'⟩ := hf φ hφ
      exact Or.inr ⟨φ', hφ', b, v, hv, (hφφ' b (mem_closedBall_of_mem_shell hv)).symm,
        (hφφ' (!b) (mem_closedBall_of_mem_shell (invert_mem_shell hv))).symm⟩
  · obtain rfl | ⟨φ', hφ', b, v, hv, e, rfl⟩ := h
    · exact ⟨p, hp, rfl⟩
    obtain ⟨φ, hφ, hφφ'⟩ := key φ' hφ' b v (mem_closedBall_of_mem_shell hv) p e.symm
    have hv' := mem_closedBall_of_mem_shell (invert_mem_shell hv)
    rw [hφφ' b (mem_closedBall_of_mem_shell hv)] at e
    obtain rfl := hg.injective e
    refine ⟨φ (!b) (invert v), ⟨hs φ hφ b v hv hp.1, fun h => ?_⟩, (hφφ' (!b) hv').symm⟩
    simp only [mem_iUnion] at h
    obtain ⟨ψ, hψ, c, w, hw, e'⟩ := h
    obtain ⟨-, -, rfl⟩ := R.isFeet.injective ψ hψ φ hφ c (!b) w (h2 hw) _ hv' e'
    exact (invert_mem_shell hv).1.not_ge (mem_closedBall_zero_iff.1 hw)

/-- The standard feet below and above are those of the two sides. -/
theorem exists_carriesFeet_of_mem_standardFeet {s' t' : ℕ} {h' : ℝ} (hh : 1 ≤ h) (hh' : 1 ≤ h')
    {φ' : AttachingMap} (hφ' : φ' ∈ standardFeet (s + s') 0 ∪ standardFeet (t + t') 1) :
    (∃ φ ∈ standardFeet s 0 ∪ standardFeet t h, CarriesFeet (putLeft s t h) φ φ') ∨
      ∃ φ ∈ standardFeet s' 0 ∪ standardFeet t' h', CarriesFeet (putRight s t h') φ φ' := by
  obtain ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ := hφ'
  · rcases lt_or_ge i s with his | his
    · exact Or.inl ⟨_, Or.inl ⟨i, his, rfl⟩, carriesFeet_putLeft_floor hh his⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le his
      exact Or.inr ⟨_, Or.inl ⟨j, by omega, rfl⟩, carriesFeet_putRight_floor hh' j⟩
  · rcases lt_or_ge i t with hit | hit
    · exact Or.inl ⟨_, Or.inr ⟨i, hit, rfl⟩, carriesFeet_putLeft_ceiling hh hit⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hit
      exact Or.inr ⟨_, Or.inr ⟨j, by omega, rfl⟩, carriesFeet_putRight_ceiling hh' j⟩

end FurtherNotions.KirbySum

namespace FurtherNotions.RelativeHandlebody

open KirbySum

namespace OneHandlebody

variable {s t s' t' : ℕ}

/-- The standard feet on the floor and on the ceiling are feet of the region. -/
theorem standardFeet_union_subset (V : OneHandlebody s t) :
    standardFeet s 0 ∪ standardFeet t V.height ⊆ V.region.feet :=
  union_subset_union_left _ subset_union_left

/-- The standard feet are no feet of 1-handles in the slab. -/
theorem notMem_handles_of_mem_standardFeet (V : OneHandlebody s t) {φ : AttachingMap}
    (hφ : φ ∈ standardFeet s 0 ∪ standardFeet t V.height) : φ ∉ V.handles := fun h => by
  have h0 := V.mem_slab φ h false 0 (mem_closedBall_self zero_le_two)
  obtain ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ := hφ
  · exact (standardFoot_zero_two i 0 false).not_gt h0.1
  · exact (standardFoot_zero_two i V.height false).not_lt h0.2

/-- The 1-handles of two handlebodies side by side. -/
def beside (V : OneHandlebody s t) (V' : OneHandlebody s' t') :
    OneHandlebody (s + s') (t + t') where
  height := 1
  one_le_height := le_rfl
  handles := mapFeet (putLeft s t V.height) V.handles ∪
    mapFeet (putRight s t V'.height) V'.handles
  isFeet := by
    have hL := isPositiveEmbedding_putLeft s t V.one_le_height
    have hR := isPositiveEmbedding_putRight s t V'.one_le_height
    rw [union_right_comm]
    refine ((isFeet_standardFeet _ _).union (isFeet_standardFeet _ _) ?_).union
      ((hL.isFeet_mapFeet (V.isFeet.mono (subset_union_right.trans subset_union_left))).union
        (hR.isFeet_mapFeet (V'.isFeet.mono (subset_union_right.trans subset_union_left))) ?_) ?_
    · intro φ hφ ψ hψ b c v hv w hw e
      have h3 := abs_le.1 (abs_sub_le_of_mem_standardFeet hφ b hv)
      have h4 := abs_le.1 (abs_sub_le_of_mem_standardFeet hψ c hw)
      rw [e] at h3
      linarith
    · rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ b c v hv w hw e
      exact absurd e (putLeft_ne_putRight _ _)
    · rintro φ' hφ' ψ' hψ' b c v hv w hw e
      exfalso
      obtain ⟨φ, hφ, hφφ'⟩ | ⟨φ, hφ, hφφ'⟩ :=
        exists_carriesFeet_of_mem_standardFeet V.one_le_height V'.one_le_height hφ' <;>
      obtain ⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩ := hψ' <;> rw [hφφ' b hv] at e
      · obtain ⟨rfl, -, -⟩ := V.isFeet.injective φ (V.standardFeet_union_subset hφ) ψ
          (Or.inl (Or.inr hψ)) b c v hv w hw (hL.injective e)
        exact V.notMem_handles_of_mem_standardFeet hφ hψ
      · exact putLeft_ne_putRight _ _ e
      · exact putLeft_ne_putRight _ _ e.symm
      · obtain ⟨rfl, -, -⟩ := V'.isFeet.injective φ (V'.standardFeet_union_subset hφ) ψ
          (Or.inl (Or.inr hψ)) b c v hv w hw (hR.injective e)
        exact V'.notMem_handles_of_mem_standardFeet hφ hψ
  mem_slab := by
    rintro _ (⟨φ, hφ, rfl⟩ | ⟨φ, hφ, rfl⟩) b v hv
    · exact compress_mem_Ioo V.one_le_height (V.mem_slab φ hφ b v hv)
    · exact compress_mem_Ioo V'.one_le_height (V'.mem_slab φ hφ b v hv)

/-- Every handle of the boundary connected sum comes from a handle of one of the two parts. -/
theorem exists_carriesFeet_of_mem_beside (V : OneHandlebody s t) (V' : OneHandlebody s' t')
    {φ' : AttachingMap} (hφ' : φ' ∈ (V.beside V').region.feet) :
    (∃ φ ∈ V.region.feet, CarriesFeet (putLeft s t V.height) φ φ') ∨
      ∃ φ ∈ V'.region.feet, CarriesFeet (putRight s t V'.height) φ φ' := by
  by_cases h : φ' ∈ standardFeet (s + s') 0 ∪ standardFeet (t + t') 1
  · exact (exists_carriesFeet_of_mem_standardFeet V.one_le_height V'.one_le_height h).imp
      (fun ⟨φ, hφ, h⟩ => ⟨φ, V.standardFeet_union_subset hφ, h⟩)
      fun ⟨φ, hφ, h⟩ => ⟨φ, V'.standardFeet_union_subset hφ, h⟩
  · obtain (hφ' | ⟨φ, hφ, rfl⟩ | ⟨φ, hφ, rfl⟩) | hφ' := hφ'
    exacts [absurd (Or.inl hφ') h, Or.inl ⟨φ, Or.inl (Or.inr hφ), fun _ _ _ => rfl⟩,
      Or.inr ⟨φ, Or.inl (Or.inr hφ), fun _ _ _ => rfl⟩, absurd (Or.inr hφ') h]

/-- Every handle of the first handlebody is carried to a handle of the boundary connected sum. -/
theorem exists_carriesFeet_putLeft (V : OneHandlebody s t) (V' : OneHandlebody s' t')
    {φ : AttachingMap} (hφ : φ ∈ V.region.feet) :
    ∃ φ' ∈ (V.beside V').region.feet, CarriesFeet (putLeft s t V.height) φ φ' := by
  obtain (⟨i, hi, rfl⟩ | hφ) | ⟨i, hi, rfl⟩ := hφ
  · exact ⟨_, Or.inl (Or.inl ⟨i, by omega, rfl⟩), carriesFeet_putLeft_floor V.one_le_height hi⟩
  · exact ⟨_, Or.inl (Or.inr (Or.inl ⟨φ, hφ, rfl⟩)), fun _ _ _ => rfl⟩
  · exact ⟨_, Or.inr ⟨i, by omega, rfl⟩, carriesFeet_putLeft_ceiling V.one_le_height hi⟩

/-- Every handle of the second handlebody is carried to a handle of the boundary connected sum. -/
theorem exists_carriesFeet_putRight (V : OneHandlebody s t) (V' : OneHandlebody s' t')
    {φ : AttachingMap} (hφ : φ ∈ V'.region.feet) :
    ∃ φ' ∈ (V.beside V').region.feet, CarriesFeet (putRight s t V'.height) φ φ' := by
  obtain (⟨i, hi, rfl⟩ | hφ) | ⟨i, hi, rfl⟩ := hφ
  · exact ⟨_, Or.inl (Or.inl ⟨s + i, by omega, rfl⟩), carriesFeet_putRight_floor V'.one_le_height i⟩
  · exact ⟨_, Or.inl (Or.inr (Or.inr ⟨φ, hφ, rfl⟩)), fun _ _ _ => rfl⟩
  · exact ⟨_, Or.inr ⟨t + i, by omega, rfl⟩, carriesFeet_putRight_ceiling V'.one_le_height i⟩

/-- The first handlebody is the part to the left of the wall. -/
theorem isEmbedding_putLeft (V : OneHandlebody s t) (V' : OneHandlebody s' t') :
    V.region.IsEmbedding (V.beside V').region (putLeft s t V.height) := by
  refine (isPositiveEmbedding_putLeft s t V.one_le_height).isEmbedding
    (fun p hp => compress_mem_Ioo V.one_le_height hp) (fun φ => V.exists_carriesFeet_putLeft V')
    (fun φ' hφ' => (V.exists_carriesFeet_of_mem_beside V' hφ').imp_right ?_)
    fun φ hφ b v hv => apply_invert_mem_carrier hφ b hv
  rintro ⟨φ, hφ, hφφ'⟩ b v hv ⟨p, e⟩
  rw [hφφ' b hv] at e
  exact putLeft_ne_putRight _ _ e

/-- The second handlebody is the part to the right of the wall. -/
theorem isEmbedding_putRight (V : OneHandlebody s t) (V' : OneHandlebody s' t') :
    V'.region.IsEmbedding (V.beside V').region (putRight s t V'.height) := by
  refine (isPositiveEmbedding_putRight s t V'.one_le_height).isEmbedding
    (fun p hp => compress_mem_Ioo V'.one_le_height hp) (fun φ => V.exists_carriesFeet_putRight V')
    (fun φ' hφ' => (V.exists_carriesFeet_of_mem_beside V' hφ').symm.imp_right ?_)
    fun φ hφ b v hv => apply_invert_mem_carrier hφ b hv
  rintro ⟨φ, hφ, hφφ'⟩ b v hv ⟨p, e⟩
  rw [hφφ' b hv] at e
  exact putLeft_ne_putRight _ _ e.symm

/-- The two parts are disjoint. -/
theorem disjoint_range_map_beside (V : OneHandlebody s t) (V' : OneHandlebody s' t') : Disjoint
    (range (V.isEmbedding_putLeft V').map) (range (V.isEmbedding_putRight V').map) := by
  rw [← image_univ, ← image_univ, ← Region.disjoint_trace_iff, Region.IsEmbedding.trace_image,
    Region.IsEmbedding.trace_image, disjoint_left]
  rintro _ ⟨p, -, rfl⟩ ⟨q, -, e⟩
  exact putLeft_ne_putRight _ _ e.symm

end OneHandlebody

namespace Handlebody

variable {s t s' t' : ℕ} (W : Handlebody s t) (W' : Handlebody s' t')

/-- The **boundary connected sum** of two relative 2-handlebodies: they are put side by side, on the
two sides of a wall. -/
def beside : Handlebody (s + s') (t + t') where
  toOneHandlebody := W.toOneHandlebody.beside W'.toOneHandlebody
  link :=
    { carrier := (W.isEmbedding_putLeft W'.toOneHandlebody).map '' W.link ∪
        (W.isEmbedding_putRight W'.toOneHandlebody).map '' W'.link
      exists_bands := by
        obtain ⟨n, b, hb, hL⟩ :=
          ((W.isEmbedding_putLeft W'.toOneHandlebody).mapLink W.link).exists_bands
        obtain ⟨m, c, hc, hL'⟩ :=
          ((W.isEmbedding_putRight W'.toOneHandlebody).mapLink W'.link).exists_bands
        refine ⟨n + m, Fin.append b c, hb.append hc ?_, ?_⟩
        · rw [← hL, ← hL']
          exact (W.disjoint_range_map_beside W'.toOneHandlebody).mono (image_subset_range _ _)
            (image_subset_range _ _)
        · rw [bandSet_append, ← hL, ← hL']
          rfl }

/-- The framed link of the sum is drawn as the union of the two framed links. -/
theorem trace_beside : (W.beside W').trace =
    putLeft s t W.height '' W.trace ∪ putRight s t W'.height '' W'.trace :=
  (Region.trace_union _ _).trans (congrArg₂ (· ∪ ·)
    ((W.isEmbedding_putLeft W'.toOneHandlebody).trace_image _)
    ((W.isEmbedding_putRight W'.toOneHandlebody).trace_image _))

end Handlebody

end FurtherNotions.RelativeHandlebody

end
