/-
The evaluations of the objects `V* ⊗ V` determine the product of the internal endomorphisms of the
unit object.
-/
import Canon.Lemmas.Checks.CoendAlgebra.Legs

/-!
# Evaluations of external products

Let `A` be a braided category, and let `T : A × A ⥤ P` and `Φ : P ⥤ A` be monoidal functors with
`Φ (T (V, W)) ≅ V ⊗ W`.

* `Published.TensorCategory.map_comp_evaluation`: the evaluation of a map `T (V, W) ⟶ F` that comes
  from a map `V ⟶ W*`.
* `Published.TensorCategory.exists_iso_of_isUnitEnd`: the algebra of internal endomorphisms of the
  unit object is unique.
* `Published.TensorCategory.eq_braiding_of_isUnitEnd`: if `F` is the algebra of internal
  endomorphisms of the unit object, the maps `T (V*, V) ⟶ F` that correspond to the evaluations can
  only be multiplied through the braiding of the duals.
-/

open CategoryTheory MonoidalCategory BraidedCategory Checks.InternalEnd
open scoped MonObj

namespace Published.TensorCategory

universe v

variable {A : Type*} [Category.{v} A] [MonoidalCategory A]

/-- A map into a dual object is determined by its pairing. -/
theorem eq_of_whiskerRight_evaluation {X V V' : A} [ExactPairing V V'] {f g : X ⟶ V'}
    (h : f ▷ V ≫ ε_ V V' = g ▷ V ≫ ε_ V V') : f = g := by
  have key : ∀ a : X ⟶ V', (tensorRightHomEquiv X V V' (𝟙_ A)).symm (a ≫ (λ_ V').inv) =
      a ▷ V ≫ ε_ V V' := fun a => by simp [tensorRightHomEquiv, ← unitors_equal]
  rw [← cancel_mono (λ_ V').inv]
  exact (tensorRightHomEquiv X V V' (𝟙_ A)).symm.injective ((key f).trans (h.trans (key g).symm))

section Unique

variable {P : Type*} [Category.{v} P] [MonoidalCategory P] {Φ : P ⥤ A} [Φ.Monoidal] {E E' : Mon P}
  {ev : Φ.obj E.X ⟶ 𝟙_ A} {ev' : Φ.obj E'.X ⟶ 𝟙_ A}

/-- The algebra of internal endomorphisms of the unit object is unique up to an isomorphism that
respects the evaluations. -/
theorem exists_iso_of_isUnitEnd (h : IsUnitEnd Φ E.X ev) (h' : IsUnitEnd Φ E'.X ev') :
    ∃ i : E ≅ E', Φ.map i.hom.hom ≫ ev' = ev := by
  obtain ⟨f, hf, -⟩ := h'.existsUnique ev
  obtain ⟨g, hg, -⟩ := h.existsUnique ev'
  let i : E.X ≅ E'.X := ⟨f, g, h.hom_ext (by rw [Φ.map_comp, Category.assoc, hg, hf]; simp),
    h'.hom_ext (by rw [Φ.map_comp, Category.assoc, hf, hg]; simp)⟩
  refine ⟨Mon.mkIso i (h'.hom_ext ?_) (h'.hom_ext ?_), hf⟩
  · rw [Φ.map_comp, Category.assoc, h'.one_ev]
    exact (congrArg _ hf).trans h.one_ev
  · rw [Φ.map_comp, Φ.map_comp, Category.assoc, Category.assoc, h'.mul_ev]
    refine (congrArg _ hf).trans (h.mul_ev.trans ?_)
    rw [← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom_assoc]
    exact congrArg (fun u => _ ≫ (u ⊗ₘ u) ≫ _) hf.symm

end Unique

variable {P : Type*} [Category.{v} P] {T : A × A ⥤ P} {Φ : P ⥤ A} (e : T ⋙ Φ ≅ tensor A)

/-- The evaluation of a map `T (X, V) ⟶ F` that comes from a map `a : X ⟶ V'` into the dual
of `V`. -/
theorem map_comp_evaluation {F : P} {ev : Φ.obj F ⟶ 𝟙_ A} {V V' : A} [ExactPairing V V']
    {i : T.obj (V', V) ⟶ F} (hi : Φ.map i ≫ ev = e.hom.app (V', V) ≫ ε_ V V') {X : A} (a : X ⟶ V') :
    Φ.map (T.map (Prod.mkHom a (𝟙 V)) ≫ i) ≫ ev = e.hom.app (X, V) ≫ a ▷ V ≫ ε_ V V' := by
  have hn := e.hom.naturality (Prod.mkHom a (𝟙 V))
  rw [Φ.map_comp, Category.assoc, hi]
  exact ((reassoc_of% hn) _).trans (congrArg (e.hom.app (X, V) ≫ · ≫ ε_ V V') (tensorHom_id a V))

/-- Let `F` be the algebra of internal endomorphisms of the unit object, and let `i`, `j` and `l` be
the maps to `F` that correspond to the evaluations of `V`, of `W` and of `V ⊗ W`. If the product of
`i` and `j` is `l` after a crossing `c` of the duals, then `c` is the braiding. -/
theorem eq_braiding_of_isUnitEnd [BraidedCategory A] [MonoidalCategory P] [T.Monoidal] [Φ.Monoidal]
    [NatTrans.IsMonoidal e.hom] {F : P} [MonObj F] {ev : Φ.obj F ⟶ 𝟙_ A} (h : IsUnitEnd Φ F ev)
    {V V' W W' : A} [ExactPairing V V'] [ExactPairing W W'] {i : T.obj (V', V) ⟶ F}
    {j : T.obj (W', W) ⟶ F} {l : T.obj (W' ⊗ V', V ⊗ W) ⟶ F}
    (hi : Φ.map i ≫ ev = e.hom.app (V', V) ≫ ε_ V V')
    (hj : Φ.map j ≫ ev = e.hom.app (W', W) ≫ ε_ W W')
    (hl : Φ.map l ≫ ev = e.hom.app (W' ⊗ V', V ⊗ W) ≫
      @ExactPairing.evaluation A _ _ (V ⊗ W) (W' ⊗ V') ExactPairing.tensor)
    {c : V' ⊗ W' ⟶ W' ⊗ V'} (hc : (i ⊗ₘ j) ≫ μ[F] = Functor.LaxMonoidal.μ T (V', V) (W', W) ≫
      T.map (Prod.mkHom c (𝟙 (V ⊗ W))) ≫ l) : c = (β_ V' W').hom := by
  let _ : ExactPairing (V ⊗ W) (W' ⊗ V') := ExactPairing.tensor
  obtain rfl : i = h.coev e V V' := h.hom_ext (hi.trans (h.map_coev e V V').symm)
  obtain rfl : j = h.coev e W W' := h.hom_ext (hj.trans (h.map_coev e W W').symm)
  obtain rfl : l = h.coev e (V ⊗ W) (W' ⊗ V') := h.hom_ext (hl.trans (h.map_coev e _ _).symm)
  have h₁ := hc.symm.trans (h.coev_mul e V V' W W')
  rw [cancel_epi] at h₁
  refine eq_of_whiskerRight_evaluation (V := V ⊗ W) ?_
  rw [← cancel_epi (e.hom.app (V' ⊗ W', V ⊗ W)), ← map_comp_evaluation e hl,
    ← map_comp_evaluation e hl]
  exact congrArg (Φ.map · ≫ ev) h₁

end Published.TensorCategory
