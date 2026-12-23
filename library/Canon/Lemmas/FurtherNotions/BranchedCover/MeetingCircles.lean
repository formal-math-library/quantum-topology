/-
Two great circles of the 3-sphere that meet in two points.
-/
import Canon.Lemmas.BranchedCover.GreatCircleTame
import Canon.Lemmas.Topology.CircleMaps

/-!
# Two great circles that meet

The great circles `x 2 = x 3 = 0` and `x 1 = x 3 = 0` of the 3-sphere are tame knots with two common
points.  Their union is connected, and no tame knot, because a tame knot inside another one is the
whole of it.
-/

open Set Topology Metric Sphere3

namespace FurtherNotions.MeetingCircles

/-- The 3-sphere. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A tame knot is the image of an embedding of the circle. -/
theorem exists_isEmbedding {K : Set S3} (hK : Knot.IsTame K) :
    ∃ γ : Circle → S3, IsEmbedding γ ∧ range γ = K := by
  obtain ⟨ν, hν, rfl, -⟩ := hK
  refine ⟨fun z => ν (z, ⟨0, by simp⟩), hν.comp (isEmbedding_prodMkLeft _), ?_⟩
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    exact ⟨z, congrArg (fun v => ν (z, v)) (Subtype.ext (Eq.symm hw))⟩

/-- An embedded circle inside another one is the whole of it. -/
theorem range_eq_of_subset {X : Type*} [TopologicalSpace X] {γ γ' : Circle → X}
    (hγ : IsEmbedding γ) (hγ' : IsEmbedding γ') (h : range γ ⊆ range γ') : range γ = range γ' := by
  choose g hg using fun z => h (mem_range_self z)
  have hg' : γ' ∘ g = γ := funext hg
  refine h.antisymm ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨z, rfl⟩ := Circle.surjective_of_continuous_of_injective
    (hγ'.continuous_iff.2 (hg' ▸ hγ.continuous)) (.of_comp (f := γ') (hg' ▸ hγ.injective)) w
  exact ⟨z, (hg z).symm⟩

/-- The exchange of two coordinates. -/
noncomputable def swap : S3 ≃ₜ S3 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 4) 2)).toHomeomorph.subtype
    fun x => by simp

/-- The union of the two great circles. -/
def meeting : Set S3 := {x | x.1 3 = 0 ∧ (x.1 1 = 0 ∨ x.1 2 = 0)}

theorem meeting_eq : greatCircle ∪ swap '' greatCircle = meeting := by
  have h : swap '' greatCircle = {x | x.1 1 = 0 ∧ x.1 3 = 0} := by
    ext x
    constructor
    · rintro ⟨y, ⟨h2, h3⟩, rfl⟩
      exact ⟨h2, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨swap x, ⟨h1, h3⟩, Subtype.ext (by ext i; fin_cases i <;> rfl)⟩
  rw [h]
  ext x
  exact ⟨fun hx => hx.elim (fun h => ⟨h.2, .inr h.1⟩) fun h => ⟨h.2, .inl h.1⟩,
    fun hx => hx.2.symm.imp (fun h => ⟨h, hx.1⟩) fun h => ⟨h, hx.1⟩⟩

/-- The second great circle is tame. -/
theorem isTame_image_swap : Knot.IsTame (swap '' greatCircle) := by
  obtain ⟨ν, hν, h, -⟩ := isTame_greatCircle
  exact Knot.IsTame.of_isEmbedding (swap.isEmbedding.comp hν) (by rw [image_comp, h])

/-- The two circles together are connected. -/
theorem isConnected_meeting : IsConnected meeting := by
  have h : IsConnected greatCircle := by
    obtain ⟨γ, hγ, h⟩ := exists_isEmbedding isTame_greatCircle
    exact h ▸ isConnected_range hγ.continuous
  let a : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have ha : a ∈ greatCircle := ⟨by simp [a], by simp [a]⟩
  rw [← meeting_eq]
  exact h.union ⟨a, ha, a, ha, Subtype.ext (by ext i; fin_cases i <;> rfl)⟩
    (h.image _ swap.continuous.continuousOn)

/-- The two circles together are no tame knot. -/
theorem not_isTame_meeting : ¬ Knot.IsTame meeting := fun h => by
  obtain ⟨γ, hγ, hγG⟩ := exists_isEmbedding isTame_greatCircle
  obtain ⟨γ', hγ', hγM⟩ := exists_isEmbedding h
  have h1 : greatCircle = meeting := hγG ▸ hγM ▸ range_eq_of_subset hγ hγ'
    (by rw [hγG, hγM, ← meeting_eq]; exact subset_union_left)
  let b : S3 := ⟨EuclideanSpace.single 2 1, by simp⟩
  have hb : b ∈ meeting := ⟨by simp [b], .inl (by simp [b])⟩
  rw [← h1] at hb
  simpa [b] using hb.1

end FurtherNotions.MeetingCircles
