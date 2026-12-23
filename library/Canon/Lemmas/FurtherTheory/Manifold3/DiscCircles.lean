/-
A closed disc is no union of classes that are circles.
-/
import Canon.Lemmas.Jordan.CirclePartition
import Canon.Lemmas.Jordan.Mesh

/-!
# A closed disc is not a union of disjoint circles

* `FurtherTheory.not_saturated_disc`: if the classes of an equivalence relation are circles, no
  union of classes is a closed disc.  So a disc is no union of fibres of a Seifert fibration.
-/

open Set Metric

namespace FurtherTheory

/-- When the classes of `r` are circles, a union of classes is not homeomorphic to a closed
disc. -/
theorem not_saturated_disc {X : Type*} [TopologicalSpace X] (r : Setoid X)
    (hr : ∀ c ∈ r.classes, Nonempty (↥c ≃ₜ Circle)) {D : Set X}
    (e : ↥D ≃ₜ closedBall (0 : ℂ) 1) : ¬ ∀ x ∈ D, ∀ y, r y x → y ∈ D := by
  intro h
  let g : ↥(closedBall (0 : ℂ) 1) → X := fun z => (e.symm z).1
  have hg : ∀ z, g z ∈ D := fun z => (e.symm z).2
  let J : ↥D → Set ℂ := fun x => {z | ∃ hz : z ∈ closedBall (0 : ℂ) 1, r (g ⟨z, hz⟩) x.1}
  have hJ : ∀ x, Jordan.IsJordanCurve (J x) := fun x => by
    obtain ⟨f⟩ := hr _ (r.mem_classes x.1)
    have hD : ∀ ζ : Circle, (f.symm ζ).1 ∈ D := fun ζ => h x.1 x.2 _ (f.symm ζ).2
    refine ⟨fun ζ => (e ⟨(f.symm ζ).1, hD ζ⟩).1, by fun_prop, fun ζ ζ' hζ => ?_, ?_⟩
    · have h' := e.injective (Subtype.ext hζ)
      exact f.symm.injective (Subtype.ext (congrArg (fun d : ↥D => d.1) h'))
    · ext z
      constructor
      · rintro ⟨ζ, rfl⟩
        refine ⟨(e ⟨(f.symm ζ).1, hD ζ⟩).2, ?_⟩
        simp only [g, Subtype.coe_eta, e.symm_apply_apply]
        exact (f.symm ζ).2
      · rintro ⟨hz, hr⟩
        exact ⟨f ⟨_, hr⟩, by simp [g]⟩
  have hmem : ∀ x : ↥D, (e x).1 ∈ J x := fun x => ⟨(e x).2, by simp [g]⟩
  refine Jordan.not_inside_subset_sUnion (𝒥 := range J) (by rintro _ ⟨x, rfl⟩; exact hJ x) ?_
    ⟨e.symm ⟨0, by simp⟩, rfl⟩ fun z hz => ?_
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    refine disjoint_left.2 fun z hz hz' => hne ?_
    obtain ⟨hzB, hzx⟩ := hz
    obtain ⟨_, hzy⟩ := hz'
    have hxy : r x.1 y.1 := r.trans (r.symm hzx) hzy
    ext w
    exact ⟨fun ⟨a, b⟩ => ⟨a, r.trans b hxy⟩, fun ⟨a, b⟩ => ⟨a, r.trans b (r.symm hxy)⟩⟩
  · have hzB : z ∈ closedBall (0 : ℂ) 1 :=
      Jordan.inside_subset_closedBall (fun w hw => hw.1) hz
    exact ⟨J (e.symm ⟨z, hzB⟩), ⟨_, rfl⟩, by simpa using hmem (e.symm ⟨z, hzB⟩)⟩

end FurtherTheory
