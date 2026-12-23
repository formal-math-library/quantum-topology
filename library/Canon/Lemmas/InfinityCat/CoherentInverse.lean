import Canon.Lemmas.InfinityCat.CoherentTriangle
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# Homotopy inverse morphisms in a coherent nerve

Morphisms back and forth of a simplicial category whose composites are joined to the identities by
edges of the mapping objects give inverse edges of the homotopy coherent nerve.

## Main results

* `CoherentNerve.exists_invStruct_of_homotopies`
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A morphism with a homotopy inverse gives an edge with an inverse. -/
theorem exists_invStruct_of_homotopies {a b : C} (f : a ⟶ b) (g : b ⟶ a)
    (s : (sHom a a) _⦋1⦌) (hs1 : (sHom a a).δ 1 s = homEquiv' a a (𝟙 a))
    (hs0 : (sHom a a).δ 0 s = homEquiv' a a (f ≫ g))
    (t : (sHom b b) _⦋1⦌) (ht1 : (sHom b b).δ 1 t = homEquiv' b b (𝟙 b))
    (ht0 : (sHom b b).δ 0 t = homEquiv' b b (g ≫ f)) :
    ∃ e : SSet.Edge (X := SimplicialNerve C)
        ((ofNerve C).app _ (nerveEquiv.symm a)) ((ofNerve C).app _ (nerveEquiv.symm b)),
      e.edge = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧ Nonempty e.InvStruct := by
  let N := ofNerve C
  have hid : ∀ c : C, (SimplicialNerve C).σ 0
      (N.app _ (nerveEquiv.symm c)) = N.app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 c)) := fun c ↦
    (SSet.σ_naturality_apply N (0 : Fin 1) (nerveEquiv.symm c)).symm.trans
      (congrArg _ (nerve.σ_zero_nerveEquiv_symm c))
  have edge : ∀ {c d : C} (h : c ⟶ d), ∃ e : SSet.Edge (X := SimplicialNerve C)
      (N.app _ (nerveEquiv.symm c)) (N.app _ (nerveEquiv.symm d)),
      e.edge = N.app (op ⦋1⦌) (ComposableArrows.mk₁ h) := fun {c d} h ↦ by
    refine ⟨SSet.Edge.mk (N.app (op ⦋1⦌) (ComposableArrows.mk₁ h)) ?_ ?_, rfl⟩
    · exact (SSet.δ_naturality_apply N (1 : Fin 2) _).symm.trans
        (congrArg _ (ComposableArrows.ext₀ rfl))
    · exact (SSet.δ_naturality_apply N (0 : Fin 2) _).symm.trans
        (congrArg _ (ComposableArrows.ext₀ rfl))
  have comp : ∀ {c d : C} (h : c ⟶ d) (k : d ⟶ c) (r : (sHom c c) _⦋1⦌),
      (sHom c c).δ 1 r = homEquiv' c c (𝟙 c) → (sHom c c).δ 0 r = homEquiv' c c (h ≫ k) →
      ∀ (e : SSet.Edge (X := SimplicialNerve C)
          (N.app _ (nerveEquiv.symm c)) (N.app _ (nerveEquiv.symm d)))
        (e' : SSet.Edge (N.app _ (nerveEquiv.symm d)) (N.app _ (nerveEquiv.symm c))),
        e.edge = N.app (op ⦋1⦌) (ComposableArrows.mk₁ h) →
        e'.edge = N.app (op ⦋1⦌) (ComposableArrows.mk₁ k) →
        Nonempty (SSet.Edge.CompStruct e e' (SSet.Edge.id _)) := by
    intro c d h k r hr1 hr0 e e' he he'
    refine ⟨SSet.Edge.CompStruct.mk (triangle h k r hr0) ?_ ?_ ?_⟩
    · exact (δ_two_triangle h k r hr0).trans he.symm
    · exact (δ_zero_triangle h k r hr0).trans he'.symm
    · refine (δ_one_triangle h k r hr0).trans ?_
      refine (congrArg (fun z ↦ N.app (op ⦋1⦌) (ComposableArrows.mk₁
        ((homEquiv' c c).symm z))) hr1).trans ?_
      refine (congrArg (fun z ↦ N.app (op ⦋1⦌) (ComposableArrows.mk₁ z))
        (Equiv.symm_apply_apply _ _)).trans ?_
      exact (hid c).symm
  obtain ⟨e, he⟩ := edge f
  obtain ⟨e', he'⟩ := edge g
  obtain ⟨h1⟩ := comp f g s hs1 hs0 e e' he he'
  obtain ⟨h2⟩ := comp g f t ht1 ht0 e' e he' he
  exact ⟨e, he, ⟨⟨e', h1, h2⟩⟩⟩

end CoherentNerve
