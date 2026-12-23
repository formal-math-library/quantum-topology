/-
Embeddings of the plane changed in convex cells by motions of the plane.
-/
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.Jordan.PlaneMotion
import Canon.Lemmas.Jordan.Straighten

/-!
# Changes in convex cells

An embedding `h` of an open set of the plane is changed in convex cells without common inner points:
in each cell it gets new values with the same image, and it is kept on the frontier.  The new
embedding is `h` after a motion of the plane that keeps every cell.

## Main definitions

* `Jordan.IsCellChange h k A`: `k` is a change of `h` in the cell `A`.

## Main results

* `Jordan.IsCellChange.exists_homeomorph`: the homeomorphism of the plane for one cell.
* `Jordan.exists_motion_of_cells`: the motion for finitely many cells.
-/

open Set Function Topology
open scoped unitInterval

namespace Jordan

/-- The map `k` is injective and continuous on `A`, with the image of `h` there and the same values
on the frontier. -/
structure IsCellChange (h k : ℂ → ℂ) (A : Set ℂ) : Prop where
  continuousOn : ContinuousOn k A
  injOn : InjOn k A
  image_eq : k '' A = h '' A
  eqOn : EqOn k h (frontier A)

/-- A change in a compact set is a homeomorphism of the plane followed by the old map. -/
theorem IsCellChange.exists_homeomorph {h k : ℂ → ℂ} {A : Set ℂ} (H : IsCellChange h k A)
    (hA : IsCompact A) (hh : ContinuousOn h A) (hi : InjOn h A) :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ z, z ∉ interior A → Φ z = z) ∧ (∀ z ∈ A, Φ z ∈ A) ∧
      ∀ z ∈ A, h (Φ z) = k z := by
  have hinv : ContinuousOn (invFunOn h A) (h '' A) := continuousOn_iff_isClosed.2 fun C hC =>
    ⟨h '' (A ∩ C), ((hA.inter_right hC).image_of_continuousOn (hh.mono inter_subset_left)).isClosed,
      by
        ext y
        constructor
        · rintro ⟨hy, x, hx, rfl⟩
          exact ⟨⟨x, ⟨hx, by simpa [hi.leftInvOn_invFunOn hx] using hy⟩, rfl⟩, x, hx, rfl⟩
        · rintro ⟨⟨x, ⟨hx, hxC⟩, rfl⟩, -⟩
          exact ⟨by simpa [hi.leftInvOn_invFunOn hx] using hxC, x, hx, rfl⟩⟩
  have hm : ∀ z ∈ A, k z ∈ h '' A := fun z hz => H.image_eq ▸ mem_image_of_mem k hz
  set f : ℂ → ℂ := invFunOn h A ∘ k
  have hf : ∀ z ∈ A, f z ∈ A ∧ h (f z) = k z := fun z hz =>
    ⟨invFunOn_mem (hm z hz), invFunOn_eq (hm z hz)⟩
  have hfr : ∀ z ∈ A, z ∉ interior A → f z = z := fun z hz hzi =>
    hi (hf z hz).1 hz ((hf z hz).2.trans (H.eqOn ⟨subset_closure hz, hzi⟩))
  have hfi : InjOn f A := fun z hz w hw hzw =>
    H.injOn hz hw (by rw [← (hf z hz).2, ← (hf w hw).2, hzw])
  obtain ⟨g, hgc, hgi, hg₁, hg₂⟩ := exists_glue_of_isClosed hA.isClosed
    isOpen_interior.isClosed_compl (hinv.comp H.continuousOn hm)
    (continuousOn_id (s := (interior A)ᶜ)) hfi (injOn_id _) (fun z hz => hfr z hz.1 hz.2) (by
      rintro _ ⟨⟨z, hz, rfl⟩, w, hw, hwz⟩
      have hwA : w ∈ A := (show w = f z from hwz) ▸ (hf z hz).1
      exact ⟨w, ⟨hwA, hw⟩, (hfr w hwA hw).trans hwz⟩)
  have hu : A ∪ (interior A)ᶜ = univ := eq_univ_of_forall fun z =>
    (em (z ∈ interior A)).imp (fun h => interior_subset h) id
  rw [hu] at hgc hgi
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_bijective (continuousOn_univ.1 hgc)
    ⟨injOn_univ.1 hgi, fun w => by
      by_cases hw : w ∈ A
      · obtain ⟨z, hz, hzw⟩ := H.image_eq.superset (mem_image_of_mem h hw)
        exact ⟨z, (hg₁ hz).trans (hi (hf z hz).1 hw ((hf z hz).2.trans hzw))⟩
      · exact ⟨w, hg₂ fun h => hw (interior_subset h)⟩⟩
  refine ⟨Φ, fun z hz => (hΦ z).trans (hg₂ hz), fun z hz => ?_, fun z hz => ?_⟩
  · rw [hΦ, hg₁ hz]
    exact (hf z hz).1
  · rw [hΦ, hg₁ hz]
    exact (hf z hz).2

/-- **Changes in finitely many convex cells** without common inner points are made by a motion of
the plane that keeps the cells. -/
theorem exists_motion_of_cells {ι : Type*} (s : Finset ι) {A : ι → Set ℂ} {V : Set ℂ}
    (hA : ∀ i ∈ s, Convex ℝ (A i)) (hAc : ∀ i ∈ s, IsCompact (A i)) (hAV : ∀ i ∈ s, A i ⊆ V)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (interior (A j))) {h : ℂ → ℂ}
    (hh : ContinuousOn h V) (hi : InjOn h V) {k : ι → ℂ → ℂ}
    (hk : ∀ i ∈ s, IsCellChange h (k i) (A i)) :
    ∃ τ, IsPlaneMotion V τ ∧ (∀ i ∈ s, ∀ z ∈ A i, h (τ 1 z) = k i z) ∧
      (∀ t, ∀ i ∈ s, ∀ z ∈ A i, τ t z ∈ A i) ∧
      ∀ t z, (∀ i ∈ s, z ∉ interior (A i)) → τ t z = z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, .id V, by simp, by simp, fun _ _ _ => rfl⟩
  | insert j s hj ih =>
    obtain ⟨τ, hτ, h1, hm, hfix⟩ := ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
      (fun i hi => hAc i (Finset.mem_insert_of_mem hi))
      (fun i hi => hAV i (Finset.mem_insert_of_mem hi))
      (fun i hi i' hi' => hd i (Finset.mem_insert_of_mem hi) i' (Finset.mem_insert_of_mem hi'))
      (fun i hi => hk i (Finset.mem_insert_of_mem hi))
    have hjs := Finset.mem_insert_self j s
    have hne : ∀ i ∈ s, i ≠ j := fun i hi h => hj (h ▸ hi)
    obtain ⟨Φ, hΦ, -, hΦk⟩ := (hk j hjs).exists_homeomorph (hAc j hjs) (hh.mono (hAV j hjs))
      (hi.mono (hAV j hjs))
    obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨf⟩ := exists_family_of_convex (hA j hjs) (hAc j hjs).isBounded Φ hΦ
    have hΨA : ∀ t, ∀ z ∈ A j, Ψ t z ∈ A j := fun t z hz => by
      by_contra hc
      have h1 := (Ψ t).injective (hΨf t (Ψ t z) fun h => hc (interior_subset h))
      rw [h1] at hc
      exact hc hz
    have hoff : ∀ t, ∀ z ∈ A j, τ t (Ψ t z) = Ψ t z := fun t z hz => hfix t _ fun i hi h =>
      disjoint_left.1 (hd j hjs i (Finset.mem_insert_of_mem hi) (hne i hi).symm) (hΨA t z hz) h
    have hon : ∀ t, ∀ i ∈ s, ∀ z ∈ A i, Ψ t z = z := fun t i hi z hz => hΨf t z fun h =>
      disjoint_left.1 (hd i (Finset.mem_insert_of_mem hi) j hjs (hne i hi)) hz h
    have hmot : IsPlaneMotion V fun t z => Ψ t z :=
      isPlaneMotion_iff.2 ⟨hΨ, fun t => (Ψ t).bijective, fun z => by rw [hΨ0]; rfl, A j, hAV j hjs,
        hAc j hjs, fun t z hz => hΨf t z fun h => hz (interior_subset h)⟩
    refine ⟨_, hτ.comp hmot, fun i hi z hz => ?_, fun t i hi z hz => ?_, fun t z hz => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hoff 1 z hz, hΨ1, hΦk z hz]
      · rw [hon 1 i hi z hz, h1 i hi z hz]
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hoff t z hz]
        exact hΨA t z hz
      · rw [hon t i hi z hz]
        exact hm t i hi z hz
    · rw [hΨf t z (hz j hjs)]
      exact hfix t z fun i hi => hz i (Finset.mem_insert_of_mem hi)

end Jordan
