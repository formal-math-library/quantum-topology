import Canon.Lemmas.CategoryTheory.RepresentableSquare

/-!
# Pushforward of a twisted value of a right adjoint

Let `w` be the value at the unit of a right adjoint of a monoidal `G`, as the skyscraper at a slice,
and let `K` be invertible.  The pushforward of `w ⊗ K` by a right adjoint of `F` is the value at
`G K` of a right adjoint of `F ⋙ G`: the integral transform of a skyscraper is the restriction of
the kernel to the slice.

See more: Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `LanglandsSpectral.RankOne.nonempty_pushforward_tensor_iso`
-/

universe v u₁ u₂ u₃

noncomputable section

open CategoryTheory Opposite MonoidalCategory

namespace LanglandsSpectral.RankOne

variable {D : Type u₁} [Category.{v} D] [MonoidalCategory D] {C : Type u₂} [Category.{v} C]
  [MonoidalCategory C] {A : Type u₃} [Category.{v} A]

/-- **Pushforward of a twisted value** of a right adjoint. -/
theorem nonempty_pushforward_tensor_iso {F : A ⥤ D} {π : D ⥤ A} (adjπ : F ⊣ π) {G : D ⥤ C}
    [G.Monoidal] {w : D} (e : (G.op ⋙ yoneda.obj (𝟙_ C)).RepresentableBy w) {K N : D}
    (i : K ⊗ N ≅ 𝟙_ D) (j : N ⊗ K ≅ 𝟙_ D) {g : A ⥤ C} (γ : F ⋙ G ≅ g) {Q : C ⥤ A}
    (adjQ : g ⊣ Q) : Nonempty (π.obj (w ⊗ K) ≅ Q.obj (G.obj K)) := by
  obtain ⟨e₁⟩ := e.nonempty_tensor i j
  let e₂ := e₁.ofIso (Functor.isoWhiskerLeft G.op (yoneda.mapIso (λ_ (G.obj K))))
  let e₃ : (g.op ⋙ yoneda.obj (G.obj K)).RepresentableBy (π.obj (w ⊗ K)) :=
    { homEquiv := fun {X} => (adjπ.homEquiv X (w ⊗ K)).symm.trans
        (e₂.homEquiv.trans (γ.app X).homFromEquiv)
      homEquiv_comp := fun {X X'} f h => by
        have h₂ := e₂.homEquiv_comp (F.map f) ((adjπ.homEquiv _ _).symm h)
        simp only [Functor.comp_map, Functor.op_map, yoneda_obj_map] at h₂
        have h₃ := γ.inv.naturality f
        simp only [Functor.comp_map] at h₃
        simp [adjπ.homEquiv_naturality_left_symm, h₂, reassoc_of% h₃] }
  let e₄ : (g.op ⋙ yoneda.obj (G.obj K)).RepresentableBy (Q.obj (G.obj K)) :=
    { homEquiv := fun {X} => (adjQ.homEquiv X (G.obj K)).symm
      homEquiv_comp := fun {X X'} f h => adjQ.homEquiv_naturality_left_symm f h }
  exact ⟨e₃.uniqueUpToIso e₄⟩

end LanglandsSpectral.RankOne

end
