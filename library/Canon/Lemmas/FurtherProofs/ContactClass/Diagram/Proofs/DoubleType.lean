/-
The genus of the surface made of two opposite pages of an open book.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.PageSurface
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.HalfBook
import Canon.Lemmas.StableMappingClass.HomSpaces.SurfaceEuler
import Canon.Lemmas.Surface.PuncturedBorderedType

/-!
# The genus of the double of a page

The pages of angle `0` and `π` are copies of one surface, glued along the binding.  So for a page
of genus `g` with `n` boundary circles their double has Euler characteristic `4 - 4 g - 2 n`.

## Main results

* `FurtherProofs.ContactClass.isOfType_double`: the double has genus `2 g + n - 1`.
-/

open Set Function Topology AlgebraicTopology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open HeegaardFloer.IsContactDiagram (IsPageTurn)

/-- A closed connected oriented surface has a genus. -/
theorem exists_isOfType_of_closed {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (o : Manifold.Orientation (𝓡 2) X) : ∃ g, Surface.IsOfType X g 0 0 := by
  let Ψ := Manifold.OverHalfSpace.diffeomorph 2 X ∞
  obtain ⟨oK, -⟩ := (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    o Ψ).exists
  have := Ψ.toHomeomorph.t2Space
  have := Ψ.toHomeomorph.compactSpace
  have : ConnectedSpace (Manifold.OverHalfSpace 2 X) :=
    Ψ.toHomeomorph.surjective.connectedSpace Ψ.toHomeomorph.continuous
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨g, hg⟩ := Surface.exists_isOfType_connectedComponent_of_boundary_eq_empty oK
    ModelWithCorners.Boundaryless.boundary_eq_empty (Ψ x)
  refine ⟨g, hg.of_homeomorph (Homeomorph.trans ?_ Ψ.toHomeomorph.symm)⟩
  exact (Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ (Ψ x))).trans
    (Homeomorph.Set.univ _)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M ≃ₜ M}

/-- **The double of a page.**  For a page of genus `g` with `n` boundary circles the two pages of
angle `0` and `π` with the binding form a closed surface of genus `2 g + n - 1`. -/
theorem isOfType_double (o : Manifold.Orientation (𝓡 3) M) (hn : 0 < n)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (hH : IsPageTurn L π H)
    {g d : ℕ} (hg : Surface.IsOfType ↥((⋃ i, range (L i)) ∪ {q | π q = -1}) g n 0)
    (hd : d + 1 = 2 * g + n) {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (oX : Manifold.Orientation (𝓡 2) X) {ι : X → M} (hι : IsEmbedding ι)
    (hr : range ι = {q | q ∈ (⋃ i, range (L i)) ∨ π q = 1 ∨ π q = -1}) :
    ConnectedSpace X ∧ Surface.IsOfType X d 0 0 := by
  obtain ⟨P, _, _, _, _, _, _, oP, j, hj, -, -, hjr, hbd, -, -⟩ :=
    exists_pageSurface o hn hsm hπ
  set B := ⋃ i, range (L i) with hB
  have hP : Surface.IsOfType P g n 0 :=
    hg.of_homeomorph (hj.toHomeomorph.trans (Homeomorph.setCongr hjr)).symm
  let j' : P → M := H Real.pi ∘ j
  have hj' : IsEmbedding j' := (H Real.pi).isEmbedding.comp hj
  have hjr' : range j' = B ∪ {q | π q = 1} := by
    rw [range_comp, hjr, halfTurn_image hH]
  have hunion : range j' ∪ range j = range ι := by
    rw [hjr, hjr', hr, union_comm, union_closedPages]
  obtain ⟨b, hb⟩ : B.Nonempty := ⟨L ⟨0, hn⟩ 0, mem_iUnion.2 ⟨_, mem_range_self _⟩⟩
  -- the double is connected
  have hconn : ConnectedSpace X := by
    have h : IsConnected (range ι) := by
      rw [← hunion]
      exact IsConnected.union ⟨b, hjr'.ge (Or.inl hb), hjr.ge (Or.inl hb)⟩
        (isConnected_range hj'.continuous) (isConnected_range hj.continuous)
    have := isConnected_iff_connectedSpace.1 h
    exact hι.toHomeomorph.symm.surjective.connectedSpace hι.toHomeomorph.symm.continuous
  refine ⟨hconn, ?_⟩
  -- the height of the angle turned back by a quarter
  let π' : M → ℂ := fun x => -Complex.I * π x
  let T' := quarterTurnTube T
  have hπ' : ∀ i t (w : ℂ), w ≠ 0 → π' (T' i (t, w)) = w / (‖w‖ : ℂ) := fun i t w hw => by
    show -Complex.I * π (T i (t, Complex.I * w)) = _
    rw [hπ i t _ (mul_ne_zero Complex.I_ne_zero hw), norm_mul, Complex.norm_I, one_mul,
      ← mul_div_assoc, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have ht : Continuous (bookHeight π' T') := (contMDiff_bookHeight (fun x hx =>
    ((ContinuousLinearMap.mul ℝ ℂ) (-Complex.I)).contDiff.contMDiff.contMDiffAt.comp x
      (hsm x hx).1) hπ').continuous
  have hzero : ∀ x, bookHeight π' T' x = 0 ↔ x ∈ B ∨ π' x = 1 ∨ π' x = -1 := fun x =>
    bookHeight_eq_zero_iff (π := π') (fun x hx => by
      show ‖-Complex.I * π x‖ = 1
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, (hsm x hx).2.1]) x
  have hreal : ∀ x, π x = 1 ∨ π x = -1 → ¬ (π' x = 1 ∨ π' x = -1) := by
    rintro x (h | h) <;> simp [π', h, Complex.ext_iff]
  have hzB : ∀ x, x ∈ B ∨ π x = 1 ∨ π x = -1 → (bookHeight π' T' x = 0 ↔ x ∈ B) := fun x hx => by
    rw [hzero]
    exact ⟨fun h => by_contra fun hB => hreal x (hx.resolve_left hB) (h.resolve_left hB), Or.inl⟩
  have hjB : ∀ x, j x ∈ B ∨ π (j x) = -1 := fun x => hjr.le (mem_range_self x)
  have hjB' : ∀ x, j' x ∈ B ∨ π (j' x) = 1 := fun x => hjr'.le (mem_range_self x)
  have hfix : ∀ x, j' x ∈ B ↔ j x ∈ B := fun x => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rwa [← (H Real.pi).injective (hH.2.2.1 Real.pi _ h)]
    · show H Real.pi (j x) ∈ B
      rwa [hH.2.2.1 Real.pi _ h]
  have hbdj : ∀ x, x ∈ (𝓡∂ 2).boundary P ↔ j x ∈ B := fun x => by rw [hbd]; rfl
  have hχ := StableMappingClass.HomSpaces.eulerCharacteristic_union_of_levels oP oP hP
    hj'.continuous hj.continuous hj'.injective hj.injective ht (a := 1) (b := 0) (c := 1)
    one_ne_zero one_ne_zero
    (fun x => by
      rw [bookHeight_nonpos_iff]
      exact (hjB' x).imp id fun h => by simp [π', h])
    (fun x => by
      rw [nonneg_bookHeight_iff]
      exact (hjB x).imp id fun h => by simp [π', h])
    (fun x hx => Or.inr ((hzB _ ((hjB' x).imp id Or.inl)).2 ((hfix x).2 ((hbdj x).1 hx))))
    (fun x hx => Or.inr ((hzB _ ((hjB x).imp id Or.inr)).2 ((hbdj x).1 hx)))
    (fun x hx => (hbdj x).2 ((hfix x).1 ((hzB _ ((hjB' x).imp id Or.inl)).1 hx)))
    (fun x hx => (hbdj x).2 ((hzB _ ((hjB x).imp id Or.inr)).1 hx))
    (fun y hy => by
      rw [hjr, hjr']
      exact ⟨fun h => Or.inl ((hzB y (h.imp id Or.inl)).1 hy),
        fun h => Or.inl ((hzB y (h.imp id Or.inr)).1 hy)⟩)
  have hcount := StableMappingClass.HomSpaces.eulerCharacteristic_eq_of_isOfType hP
  obtain ⟨g', hg'⟩ := exists_isOfType_of_closed oX
  have hX := hg'.eulerCharacteristic_eq_of_punctured
  rw [eulerCharacteristic_eq_of_homeomorph (hι.toHomeomorph.trans (Homeomorph.setCongr
    hunion.symm)), hχ, hcount] at hX
  obtain rfl : g' = d := by
    push_cast at hX
    omega
  exact hg'

end FurtherProofs.ContactClass
