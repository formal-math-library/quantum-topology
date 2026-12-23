import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Transition

/-!
# Torsors induced from torsors with sections on two pieces

Let `f : Q → G` be a homomorphism and `E` a `Q`-torsor with sections on two open pieces of its
base that differ by `γ`. The `G`-torsor with transition `f γ` receives an equivariant map from
`E`, and equivariant maps out of any such torsor are the maps out of `E` that are equivariant
along `f`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_inducedTorsor`: existence.
* `AlgebraicGeometry.SchemeTorsor.existsUnique_inducedTorsor_desc`: the universal property.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits BeilinsonDrinfeldGrassmannian
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {Q G : Over B} [GrpObj Q] [GrpObj G] (f : Q ⟶ G) [IsMonHom f]
  [Flat Q.hom] [LocallyOfFinitePresentation Q.hom]
  [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {Y V₀ V₁ D : Over B} {j₀ : V₀ ⟶ Y} {j₁ : V₁ ⟶ Y} {i₀ : D ⟶ V₀} {i₁ : D ⟶ V₁}

omit [IsMonHom f] [Flat Q.hom] [LocallyOfFinitePresentation Q.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] in
/-- The image of a point translated in a torsor is the point translated by the image. -/
theorem lift_act_induced {E : SchemeTorsor Q Y} {Z : Over B} (a : GrpObj.RightAction G Z)
    {x : E.tot ⟶ Z} (hx : E.act ≫ x = lift (fst E.tot Q ≫ x) (snd E.tot Q ≫ f) ≫ a.act)
    {T : Over B} (e : T ⟶ E.tot) (q : T ⟶ Q) :
    lift e q ≫ E.act ≫ x = lift (e ≫ x) (q ≫ f) ≫ a.act := by
  rw [hx, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]

/-- **The induced torsor exists** for a torsor with sections on two pieces. -/
theorem exists_inducedTorsor (E : SchemeTorsor Q Y) (hD : IsPullback i₀ i₁ j₀ j₁)
    (hV : IsOpenPair j₀ j₁) {e₀ : V₀ ⟶ E.tot} {e₁ : V₁ ⟶ E.tot} (he₀ : e₀ ≫ E.proj = j₀)
    (he₁ : e₁ ≫ E.proj = j₁) {γ : D ⟶ Q} (hγ : i₁ ≫ e₁ = lift (i₀ ≫ e₀) γ ≫ E.act) :
    ∃ (E' : SchemeTorsor G Y) (w : E.tot ⟶ E'.tot), w ≫ E'.proj = E.proj ∧
      E.act ≫ w = lift (fst E.tot Q ≫ w) (snd E.tot Q ≫ f) ≫ E'.act := by
  obtain ⟨E', s₀, s₁, hs₀, hs₁, hs⟩ := exists_transition hD hV (γ ≫ f)
  obtain ⟨w, ⟨hw, hw₀, hw₁⟩, -⟩ := existsUnique_desc_sections E hD hV he₀ he₁ hγ
    (E'.action.comap f) s₀ s₁ (by rw [GrpObj.RightAction.lift_comap]; exact hs)
  have hw' : E.act ≫ w = lift (fst E.tot Q ≫ w) (snd E.tot Q ≫ f) ≫ E'.act :=
    hw.trans (GrpObj.RightAction.lift_comap _ _ _ _)
  refine ⟨E', w, hom_ext_sections E hD hV he₀ he₁ hγ ?_ ?_ ?_ ?_, hw'⟩
  · rw [reassoc_of% hw', lift_act_proj, Category.assoc]
  · rw [E.act_proj]
  · rw [reassoc_of% hw₀, hs₀, he₀]
  · rw [reassoc_of% hw₁, hs₁, he₁]

/-- **Equivariant maps out of an induced torsor** are the maps out of the torsor that are
equivariant along the homomorphism. -/
theorem existsUnique_inducedTorsor_desc (E : SchemeTorsor Q Y) (hD : IsPullback i₀ i₁ j₀ j₁)
    (hV : IsOpenPair j₀ j₁) {e₀ : V₀ ⟶ E.tot} {e₁ : V₁ ⟶ E.tot} (he₀ : e₀ ≫ E.proj = j₀)
    (he₁ : e₁ ≫ E.proj = j₁) {γ : D ⟶ Q} (hγ : i₁ ≫ e₁ = lift (i₀ ≫ e₀) γ ≫ E.act)
    {E' : SchemeTorsor G Y} {w : E.tot ⟶ E'.tot} (hw : w ≫ E'.proj = E.proj)
    (hwa : E.act ≫ w = lift (fst E.tot Q ≫ w) (snd E.tot Q ≫ f) ≫ E'.act)
    {Z : Over B} (a : GrpObj.RightAction G Z) {x : E.tot ⟶ Z}
    (hx : E.act ≫ x = lift (fst E.tot Q ≫ x) (snd E.tot Q ≫ f) ≫ a.act) :
    ∃! v : E'.tot ⟶ Z, E'.act ≫ v = lift (fst E'.tot G ≫ v) (snd E'.tot G) ≫ a.act ∧
      w ≫ v = x := by
  have hγ' : i₁ ≫ e₁ ≫ w = lift (i₀ ≫ e₀ ≫ w) (γ ≫ f) ≫ E'.act := by
    rw [reassoc_of% hγ, lift_act_induced f E'.action hwa, Category.assoc]
  have hx' : i₁ ≫ e₁ ≫ x = lift (i₀ ≫ e₀ ≫ x) (γ ≫ f) ≫ a.act := by
    rw [reassoc_of% hγ, lift_act_induced f a hx, Category.assoc]
  obtain ⟨v, ⟨hv, hv₀, hv₁⟩, huniq⟩ := existsUnique_desc_sections E' hD hV
    (e₀ := e₀ ≫ w) (e₁ := e₁ ≫ w) (by rw [Category.assoc, hw, he₀])
    (by rw [Category.assoc, hw, he₁]) hγ' a (e₀ ≫ x) (e₁ ≫ x) hx'
  refine ⟨v, ⟨hv, ?_⟩, fun v' hv' ↦ huniq v' ⟨hv'.1, by rw [Category.assoc, hv'.2],
    by rw [Category.assoc, hv'.2]⟩⟩
  refine (existsUnique_desc_sections E hD hV he₀ he₁ hγ (a.comap f) (e₀ ≫ x) (e₁ ≫ x)
    (by rw [GrpObj.RightAction.lift_comap]; exact hx')).unique ⟨?_, ?_, ?_⟩
    ⟨?_, rfl, rfl⟩
  · rw [GrpObj.RightAction.lift_comap, reassoc_of% hwa, hv, comp_lift_assoc, lift_fst_assoc,
      lift_snd, Category.assoc]
  · exact (Category.assoc _ _ _).symm.trans hv₀
  · exact (Category.assoc _ _ _).symm.trans hv₁
  · rw [GrpObj.RightAction.lift_comap, hx]

omit [IsMonHom f] [Flat Q.hom] [LocallyOfFinitePresentation Q.hom] in
/-- Invariant maps out of an induced torsor are determined on the torsor. -/
theorem induced_hom_ext (E : SchemeTorsor Q Y) (hD : IsPullback i₀ i₁ j₀ j₁)
    (hV : IsOpenPair j₀ j₁) {e₀ : V₀ ⟶ E.tot} {e₁ : V₁ ⟶ E.tot} (he₀ : e₀ ≫ E.proj = j₀)
    (he₁ : e₁ ≫ E.proj = j₁) {γ : D ⟶ Q} (hγ : i₁ ≫ e₁ = lift (i₀ ≫ e₀) γ ≫ E.act)
    {E' : SchemeTorsor G Y} {w : E.tot ⟶ E'.tot} (hw : w ≫ E'.proj = E.proj)
    (hwa : E.act ≫ w = lift (fst E.tot Q ≫ w) (snd E.tot Q ≫ f) ≫ E'.act)
    {Z : Over B} {u v : E'.tot ⟶ Z} (hu : E'.act ≫ u = fst E'.tot G ≫ u)
    (hv : E'.act ≫ v = fst E'.tot G ≫ v) (h : w ≫ u = w ≫ v) : u = v :=
  hom_ext_sections E' hD hV (e₀ := e₀ ≫ w) (e₁ := e₁ ≫ w) (γ := γ ≫ f)
    (by rw [Category.assoc, hw, he₀]) (by rw [Category.assoc, hw, he₁])
    (by rw [reassoc_of% hγ, lift_act_induced f E'.action hwa, Category.assoc]) hu hv
    (by rw [Category.assoc, h, Category.assoc]) (by rw [Category.assoc, h, Category.assoc])

end AlgebraicGeometry.SchemeTorsor
