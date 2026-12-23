import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Base change of coCartesian fibrations

For a pullback square of simplicial sets

```
X' --t--> X
|         |
p'        p
v         v
S' --g--> S
```

an edge of `X'` whose image in `X` is `p`-coCartesian is `p'`-coCartesian, `p'` is a coCartesian
fibration as soon as `p` is one, the fibre of `p'` over a vertex `s` is isomorphic to the fibre
of `p` over `g s`, and a functor associated to the image of an edge `f` of `S'` gives a functor
associated to `f`.  A family of functors associated to the images of edges with a common
source whose product is an equivalence gives such a family for `p'`.

## Main definitions and results

* `InfinityCat.IsCoCartesianEdge.of_isPullback`, `InfinityCat.IsCoCartesianFibration.of_isPullback`
* `InfinityCat.fibreIsoOfIsPullback`: the isomorphism between the fibres.
* `InfinityCat.IsAssociatedFunctor.of_isPullback`
* `InfinityCat.exists_isAssociatedFunctor_of_isPullback`: the transfer of a product
  decomposition of a fibre.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-! ### Equivalences and isomorphisms -/

/-- Naturally equivalent maps stay naturally equivalent after precomposition with a map. -/
theorem AreNaturallyEquivalent.comp_left {W X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : AreNaturallyEquivalent f g) (φ : W ⟶ X) : AreNaturallyEquivalent (φ ≫ f) (φ ≫ g) := by
  obtain ⟨H, h0, h1, hH⟩ := h
  refine ⟨(φ ▷ Δ[1]) ≫ H, ?_, ?_, fun k => ?_⟩
  · rw [← Category.assoc, ι₀_comp, Category.assoc, h0]
  · rw [← Category.assoc, ι₁_comp, Category.assoc, h1]
  · have e : lift (const k) (𝟙 Δ[1]) ≫ (φ ▷ Δ[1]) ≫ H =
        lift (const (φ.app _ k)) (𝟙 Δ[1]) ≫ H := by
      rw [← Category.assoc, lift_whiskerRight, const_comp]
    exact isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (SSet.yonedaEquiv (lift (const (φ.app _ k)) (𝟙 Δ[1]) ≫ H)))
      (congrArg SSet.yonedaEquiv e).symm (hH (φ.app _ k))

/-- An equivalence composed with isomorphisms on both sides is an equivalence. -/
theorem IsEquivalence.iso_comp_iso {X' X Y Y' : SSet.{u}} {F : X ⟶ Y} (h : IsEquivalence F)
    (e : X' ≅ X) (e' : Y ≅ Y') : IsEquivalence (e.hom ≫ F ≫ e'.hom) := by
  obtain ⟨hX, hY, G, h₁, h₂⟩ := h
  refine ⟨quasicategory_of_iso e.symm, quasicategory_of_iso e', e'.inv ≫ G ≫ e.inv, ?_, ?_⟩
  · have := (h₁.comp_left e.hom).comp_right e.inv
    simpa using this
  · have := (h₂.comp_left e'.inv).comp_right e'.hom
    simpa using this

/-! ### Pullback squares of simplicial sets -/

variable {X' X S' S : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}

/-- Two simplices of the corner of a pullback square of simplicial sets with the same two
projections are equal. -/
theorem app_ext_of_isPullback (sq : IsPullback t p' p g) {Δ : SimplexCategoryᵒᵖ}
    {a b : X'.obj Δ} (h₁ : t.app Δ a = t.app Δ b) (h₂ : p'.app Δ a = p'.app Δ b) : a = b :=
  Types.ext_of_isPullback (sq.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj Δ)) h₁ h₂

/-- Two simplices with the same image in the base of a pullback square of simplicial sets are
the two projections of a simplex of the corner. -/
theorem exists_app_of_isPullback (sq : IsPullback t p' p g) {Δ : SimplexCategoryᵒᵖ}
    (x : X.obj Δ) (s : S'.obj Δ) (h : p.app Δ x = g.app Δ s) :
    ∃ a : X'.obj Δ, t.app Δ a = x ∧ p'.app Δ a = s :=
  Types.exists_of_isPullback (sq.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj Δ)) x s h

/-! ### CoCartesian edges and fibrations -/

/-- In a pullback square of simplicial sets, an edge of the corner whose image is coCartesian
for the right-hand map is coCartesian for the left-hand map. -/
theorem IsCoCartesianEdge.of_isPullback (sq : IsPullback t p' p g) {e : X' _⦋1⦌}
    (he : IsCoCartesianEdge p (t.app _ e)) : IsCoCartesianEdge p' e := by
  intro n σ₀ τ hτ hσ₀
  obtain ⟨σ, hσ, hσp⟩ := he n (σ₀ ≫ t) (τ ≫ g)
    (by rw [Category.assoc, sq.w, ← Category.assoc, hτ, Category.assoc])
    (by rw [← hσ₀]; rfl)
  refine ⟨sq.lift σ τ hσp, ?_, sq.lift_snd _ _ _⟩
  apply sq.hom_ext
  · rw [Category.assoc, sq.lift_fst, hσ]
  · rw [Category.assoc, sq.lift_snd, hτ]

/-- A base change of a coCartesian fibration is a coCartesian fibration. -/
theorem IsCoCartesianFibration.of_isPullback (sq : IsPullback t p' p g)
    (hp : IsCoCartesianFibration p) : IsCoCartesianFibration p' := by
  obtain ⟨hin, hlift⟩ := hp
  refine ⟨⟨MorphismProperty.of_isPullback sq hin.mem⟩, fun x f hxf => ?_⟩
  have hw : ∀ (Δ : SimplexCategoryᵒᵖ) (a : X'.obj Δ),
      p.app Δ (t.app Δ a) = g.app Δ (p'.app Δ a) :=
    fun Δ a => congrArg (fun φ => φ.app Δ a) sq.w
  obtain ⟨e, he1, hep, hco⟩ := hlift (t.app _ x) (g.app _ f)
    (by rw [← δ_naturality_apply, hxf, hw])
  obtain ⟨e', he't, he'p⟩ := exists_app_of_isPullback sq e f hep
  refine ⟨e', app_ext_of_isPullback sq ?_ ?_, he'p,
    IsCoCartesianEdge.of_isPullback sq (he't ▸ hco)⟩
  · rw [δ_naturality_apply, he't, he1]
  · rw [δ_naturality_apply, he'p, hxf]

/-! ### Fibres -/

/-- In a pullback square of simplicial sets, the fibre of the left-hand map over a vertex `s`
is isomorphic to the fibre of the right-hand map over the image of `s`. -/
noncomputable def fibreIsoOfIsPullback (sq : IsPullback t p' p g) (s : S' _⦋0⦌) :
    (fibre p' s : SSet.{u}) ≅ (fibre p (g.app _ s) : SSet.{u}) where
  hom := Subcomplex.lift ((fibre p' s).ι ≫ t) (range_le_fibre p _ _
    (by rw [Category.assoc, sq.w, ← Category.assoc, fibre_ι_comp, const_comp]))
  inv := Subcomplex.lift (sq.lift (fibre p (g.app _ s)).ι (const s)
    (by rw [fibre_ι_comp, const_comp])) (range_le_fibre p' s _ (sq.lift_snd _ _ _))
  hom_inv_id := by
    rw [← cancel_mono (fibre p' s).ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, Subcomplex.lift_ι]
    · rw [Category.assoc, sq.lift_snd, comp_const, fibre_ι_comp]
  inv_hom_id := by
    rw [← cancel_mono (fibre p (g.app _ s)).ι, Category.assoc, Subcomplex.lift_ι,
      ← Category.assoc, Subcomplex.lift_ι, sq.lift_fst, Category.id_comp]

/-- The isomorphism between the fibres in a pullback square is induced by the top map. -/
theorem fibreIsoOfIsPullback_hom_ι (sq : IsPullback t p' p g) (s : S' _⦋0⦌) :
    (fibreIsoOfIsPullback sq s).hom ≫ (fibre p (g.app _ s)).ι = (fibre p' s).ι ≫ t := by
  dsimp only [fibreIsoOfIsPullback]
  rw [Subcomplex.lift_ι]

/-- The inverse of the isomorphism between the fibres in a pullback square, followed by the
top map, is the inclusion of the fibre. -/
theorem fibreIsoOfIsPullback_inv_ι (sq : IsPullback t p' p g) (s : S' _⦋0⦌) :
    (fibreIsoOfIsPullback sq s).inv ≫ (fibre p' s).ι ≫ t = (fibre p (g.app _ s)).ι := by
  rw [← fibreIsoOfIsPullback_hom_ι sq, Iso.inv_hom_id_assoc]

/-! ### Functors associated to an edge -/

/-- In a pullback square of simplicial sets, a functor associated to the image of an edge `f`
for the right-hand map gives, through the isomorphisms of the fibres, a functor associated to
`f` for the left-hand map. -/
theorem IsAssociatedFunctor.of_isPullback (sq : IsPullback t p' p g) {s s' : S' _⦋0⦌}
    (f : Edge s s') {F : (fibre p (g.app _ s) : SSet.{u}) ⟶ (fibre p (g.app _ s') : SSet.{u})}
    (hF : IsAssociatedFunctor p (f.map g) F) :
    IsAssociatedFunctor p' f
      ((fibreIsoOfIsPullback sq s).hom ≫ F ≫ (fibreIsoOfIsPullback sq s').inv) := by
  obtain ⟨h, ⟨hp, hco⟩, h0, h1⟩ := hF
  have hcomp : (((fibreIsoOfIsPullback sq s).hom ▷ Δ[1]) ≫ h) ≫ p =
      (snd _ Δ[1] ≫ yonedaEquiv.symm f.edge) ≫ g := by
    rw [Category.assoc, hp, whiskerRight_snd_assoc, Category.assoc]
    congr 1
    rw [Edge.map_edge, yonedaEquiv_symm_comp]
  refine ⟨sq.lift _ _ hcomp, ⟨sq.lift_snd _ _ _, fun k => ?_⟩, ?_, ?_⟩
  · apply IsCoCartesianEdge.of_isPullback sq
    rw [← component_comp, sq.lift_fst, ← Category.assoc, lift_whiskerRight, const_comp]
    exact hco _
  · apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, ← Category.assoc, ι₀_comp, Category.assoc, h0,
        fibreIsoOfIsPullback_hom_ι]
    · rw [Category.assoc, sq.lift_snd, ι₀_snd_yonedaEquiv_symm, fibre_ι_comp, f.src_eq]
  · apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, ← Category.assoc, ι₁_comp, Category.assoc, h1]
      simp only [Category.assoc]
      rw [fibreIsoOfIsPullback_inv_ι]
    · rw [Category.assoc, sq.lift_snd, ι₁_snd_yonedaEquiv_symm]
      simp only [Category.assoc]
      rw [fibre_ι_comp, comp_const, comp_const, comp_const, f.tgt_eq]

/-- In a pullback square of simplicial sets, let `f i` be edges of the base of the left-hand
map with a common source `s`.  If functors associated to the images of the `f i` for the
right-hand map have a product that is an equivalence, then there are functors associated to
the `f i` for the left-hand map whose product is an equivalence. -/
theorem exists_isAssociatedFunctor_of_isPullback (sq : IsPullback t p' p g) {I : Type*}
    {s : S' _⦋0⦌} {c : I → S' _⦋0⦌} (f : ∀ i, Edge s (c i))
    [HasProduct fun i => (fibre p (g.app _ (c i)) : SSet.{u})]
    [HasProduct fun i => (fibre p' (c i) : SSet.{u})]
    (F : ∀ i, (fibre p (g.app _ s) : SSet.{u}) ⟶ fibre p (g.app _ (c i)))
    (hF : ∀ i, IsAssociatedFunctor p ((f i).map g) (F i)) (h : IsEquivalence (Pi.lift F)) :
    ∃ F' : ∀ i, (fibre p' s : SSet.{u}) ⟶ fibre p' (c i),
      (∀ i, IsAssociatedFunctor p' (f i) (F' i)) ∧ IsEquivalence (Pi.lift F') := by
  refine ⟨fun i => (fibreIsoOfIsPullback sq s).hom ≫ F i ≫ (fibreIsoOfIsPullback sq (c i)).inv,
    fun i => (hF i).of_isPullback sq (f i), ?_⟩
  let E : (∏ᶜ fun i => (fibre p (g.app _ (c i)) : SSet.{u})) ≅
      ∏ᶜ fun i => (fibre p' (c i) : SSet.{u}) :=
    { hom := Limits.Pi.map fun i => (fibreIsoOfIsPullback sq (c i)).inv
      inv := Limits.Pi.map fun i => (fibreIsoOfIsPullback sq (c i)).hom
      hom_inv_id := by
        apply Pi.hom_ext
        intro i
        simp
      inv_hom_id := by
        apply Pi.hom_ext
        intro i
        simp }
  have key : (Pi.lift fun i =>
      (fibreIsoOfIsPullback sq s).hom ≫ F i ≫ (fibreIsoOfIsPullback sq (c i)).inv) =
      (fibreIsoOfIsPullback sq s).hom ≫ Pi.lift F ≫ E.hom := by
    apply Pi.hom_ext
    intro i
    simp [E]
  rw [key]
  exact h.iso_comp_iso _ _

/-! ### Fibres and associated functors over named vertices and edges -/

/-- In a pullback square of simplicial sets, the fibre of the left-hand map over a vertex `s`
is isomorphic, by the top map, to the fibre of the right-hand map over any vertex known to be
the image of `s`. -/
theorem exists_fibre_iso_of_isPullback (sq : IsPullback t p' p g) {s : S' _⦋0⦌} {v : S _⦋0⦌}
    (hs : g.app _ s = v) :
    ∃ e : (fibre p' s : SSet.{u}) ≅ (fibre p v : SSet.{u}),
      e.hom ≫ (fibre p v).ι = (fibre p' s).ι ≫ t := by
  subst hs
  exact ⟨fibreIsoOfIsPullback sq s, fibreIsoOfIsPullback_hom_ι sq s⟩

/-- In a pullback square of simplicial sets, let `f i` be edges of the base of the left-hand
map with a common source `s`, whose images in the base of the right-hand map are the edges
`f' i`.  If functors associated to the `f' i` for the right-hand map have a product that is an
equivalence, then there are functors associated to the `f i` for the left-hand map whose
product is an equivalence. -/
theorem exists_isAssociatedFunctor_of_isPullback_of_eq (sq : IsPullback t p' p g) {I : Type*}
    {s : S' _⦋0⦌} {c : I → S' _⦋0⦌} (f : ∀ i, Edge s (c i))
    {v : S _⦋0⦌} {w : I → S _⦋0⦌} (f' : ∀ i, Edge v (w i))
    (hf : ∀ i, g.app _ (f i).edge = (f' i).edge) (hs : g.app _ s = v)
    (hc : ∀ i, g.app _ (c i) = w i)
    [HasProduct fun i => (fibre p (w i) : SSet.{u})]
    [HasProduct fun i => (fibre p' (c i) : SSet.{u})]
    (F : ∀ i, (fibre p v : SSet.{u}) ⟶ fibre p (w i))
    (hF : ∀ i, IsAssociatedFunctor p (f' i) (F i)) (h : IsEquivalence (Pi.lift F)) :
    ∃ F' : ∀ i, (fibre p' s : SSet.{u}) ⟶ fibre p' (c i),
      (∀ i, IsAssociatedFunctor p' (f i) (F' i)) ∧ IsEquivalence (Pi.lift F') := by
  subst hs
  obtain rfl : w = fun i => g.app _ (c i) := funext fun i => (hc i).symm
  have hff : ∀ i, f' i = (f i).map g := fun i => Edge.ext (hf i).symm
  exact exists_isAssociatedFunctor_of_isPullback sq f F (fun i => hff i ▸ hF i) h

end InfinityCat
