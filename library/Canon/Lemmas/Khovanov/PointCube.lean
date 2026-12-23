import Canon.Lemmas.Khovanov.OneCrossingCube

/-!
# A one-coordinate cube

A cube on one coordinate with one circle at the vertex `false` and two at the vertex `true`: the
edge splits.  Finite plane sets give such cubes, a component being a point.
-/

namespace Khovanov

open scoped TensorProduct

/-- The components of a finite plane set are its points. -/
theorem card_connectedComponents_finite (S : Set (ℝ × ℝ)) [Finite S] :
    Nat.card (ConnectedComponents S) = Nat.card S := by
  have : DiscreteTopology S := Finite.instDiscreteTopology
  exact (Nat.card_congr (Equiv.ofBijective ConnectedComponents.mk
    ⟨fun a b e => by
      rwa [ConnectedComponents.coe_eq_coe', connectedComponent_eq_singleton,
        Set.mem_singleton_iff] at e,
      ConnectedComponents.surjective_coe⟩)).symm

/-- A cube on one coordinate with one component at `false` and two at `true` is a signed
complex, whose edge splits. -/
theorem nonempty_cubeComplex_of_split {res : (Unit → Bool) → Set (ℝ × ℝ)}
    [∀ J, Fintype (ConnectedComponents (res J))]
    (h1 : ∀ J, J () = false → Nat.card (ConnectedComponents (res J)) = 1)
    (h2 : ∀ J, J () = true → Nat.card (ConnectedComponents (res J)) = 2) :
    ∃ edge, Nonempty (CubeComplex ℤ res edge) := by
  classical
  have hedge : ∀ (J : Unit → Bool) (x : Unit), J x = false → ∃ g :
      CubeModule ℤ res J →ₗ[ℤ] CubeModule ℤ res (Function.update J x true),
      IsSaddleMap ℤ g := by
    intro J x h
    have e1 := h1 J h
    have e2 := h2 (Function.update J x true) (Function.update_self _ _ _)
    obtain ⟨hs, ⟨i₀⟩⟩ := Nat.card_eq_one_iff_unique.1 e1
    have ⟨k₁⟩ : Nonempty (ConnectedComponents (res (Function.update J x true))) :=
      (Nat.card_pos_iff.1 (by omega)).1
    exact ⟨_, Or.inr ⟨fun _ => i₀, fun _ => k₁, fun i => Subsingleton.elim _ _,
      by simp only [← Nat.card_eq_fintype_card]; omega, rfl⟩⟩
  choose edge hedge using hedge
  exact ⟨edge, ⟨{
    isSaddleMap := hedge
    sign := fun _ _ => 1
    d_comp_d := differential_comp_differential_of_subsingleton ℤ edge _ }⟩⟩

end Khovanov
