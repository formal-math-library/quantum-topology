import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianFunctorEdge
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Postcomposition with a coCartesian fibration

For a coCartesian fibration `p : X ⟶ S` over a quasicategory the map `Fun(K, X) ⟶ Fun(K, S)` is a
coCartesian fibration, with the pointwise coCartesian edges (Lurie, *Higher topos theory*,
Proposition 3.1.2.1).  Over a constant diagram its fibre is the functor category of the fibre of
`p`, and functors associated to a constant edge are given by postcomposition.

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_ihom_lift`: lifts with coCartesian values.
* `InfinityCat.IsCoCartesianFibration.ihom_map`: the coCartesian fibration.
* `InfinityCat.fibreIhomIso`: the fibres over constant diagrams.
* `InfinityCat.IsAssociatedFunctor.ihom_map`: the associated functors.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MonoidalClosed (curry uncurry)

variable {X S : SSet.{u}} (K : SSet.{u})

/-- The component at `l` of the edge of `Fun(K, X)` of a map. -/
theorem ev_app_component (g : Δ[1] ⟶ (ihom K).obj X) (l : K _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const l) g ≫ (ihom.ev K).app X) =
      ((ihom.ev K).app X).app _ (K.σ 0 l, SSet.yonedaEquiv g) := by
  rw [SSet.yonedaEquiv_comp]
  refine congrArg (((ihom.ev K).app X).app _) (Prod.ext ?_ rfl)
  exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => K.map r.op l) (Subsingleton.elim _ _)

/-- An edge of `Fun(K, S)` out of the image of a diagram in `X` has a lift with coCartesian
values at the vertices of `K`. -/
theorem IsCoCartesianFibration.exists_ihom_lift {p : X ⟶ S} (hp : IsCoCartesianFibration p)
    (x : ((ihom K).obj X) _⦋0⦌) (f : ((ihom K).obj S) _⦋1⦌)
    (hf : ((ihom K).obj S).δ 1 f = ((ihom K).map p).app _ x) :
    ∃ e : ((ihom K).obj X) _⦋1⦌, ((ihom K).obj X).δ 1 e = x ∧ ((ihom K).map p).app _ e = f ∧
      ∀ l : K _⦋0⦌, IsCoCartesianEdge p (((ihom.ev K).app X).app _ (K.σ 0 l, e)) := by
  obtain ⟨G, hG, hG₀, hco⟩ := hp.exists_coCartesian_homotopy
    (lift (𝟙 K) (SSet.const x) ≫ (ihom.ev K).app X)
    (uncurry (SSet.yonedaEquiv.symm f)) (by
      rw [Category.assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc,
        MonoidalClosed.uncurry_eq, ← Category.assoc]
      refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [Category.assoc, whiskerLeft_fst, ι₀_fst, lift_fst]
      · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, ι₀_snd, const_comp, lift_snd,
          const_comp, yonedaEquiv_symm_app_zero, hf])
  refine ⟨SSet.yonedaEquiv (curry G), ?_, ?_, fun l => ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← MonoidalClosed.curry_natural_left]
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq]
    calc (K ◁ stdSimplex.δ 1 ≫ G) = fst K Δ[0] ≫ ι₀ ≫ G := by
          rw [← Category.assoc (fst K Δ[0])]
          refine congrArg (· ≫ G) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
          · rw [whiskerLeft_fst, Category.assoc, ι₀_fst, Category.comp_id]
          · rw [whiskerLeft_snd, Category.assoc, ι₀_snd, comp_const]
            exact (congrArg (snd K Δ[0] ≫ ·) (SSet.yonedaEquiv.injective
              (by decide +kernel : _ = _) : stdSimplex.δ 1 = SSet.const (stdSimplex.obj₀Equiv.symm 0))).trans
              (comp_const _ _)
      _ = K ◁ SSet.yonedaEquiv.symm x ≫ (ihom.ev K).app X := by
          rw [hG₀, ← Category.assoc]
          refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
          · rw [Category.assoc, lift_fst, whiskerLeft_fst, Category.comp_id]
          · rw [Category.assoc, lift_snd, whiskerLeft_snd, comp_const]
            rw [show SSet.yonedaEquiv.symm x = (SSet.const x : Δ[0] ⟶ _) from
              SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (const_app_vertex (X := Δ[0]) x (stdSimplex.obj₀Equiv.symm 0)).symm),
              comp_const]
  · rw [← SSet.yonedaEquiv_comp, ← MonoidalClosed.curry_natural_right, hG,
      MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]
  · refine cast (congrArg (IsCoCartesianEdge p) ?_) (hco l)
    rw [← ev_app_component, ← Category.id_comp (curry G), ← lift_whiskerLeft, Category.assoc,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app]

/-- Postcomposition with a coCartesian fibration over a quasicategory is a coCartesian
fibration. -/
theorem IsCoCartesianFibration.ihom_map [Quasicategory S] {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) : IsCoCartesianFibration ((ihom K).map p) :=
  have := hp.1
  ⟨inferInstance, fun x f hf =>
    let ⟨e, he₁, he₂, he₃⟩ := hp.exists_ihom_lift K x f hf
    ⟨e, he₁, he₂, isCoCartesianEdge_ihom_map inferInstance _ he₃⟩⟩

/-- The vertex of `Fun(K, S)` of the constant diagram at a vertex of `S`. -/
noncomputable abbrev constVertex (s : S _⦋0⦌) : ((ihom K).obj S) _⦋0⦌ :=
  (curry (snd K S)).app _ s

/-- A map into `Fun(K, S)` constant at a constant diagram. -/
theorem const_constVertex {Y : SSet.{u}} (s : S _⦋0⦌) :
    (SSet.const (constVertex K s) : Y ⟶ (ihom K).obj S) =
      curry (SSet.const s : K ⊗ Y ⟶ S) := by
  rw [constVertex, ← const_comp, ← MonoidalClosed.curry_natural_left, whiskerLeft_snd, comp_const]

variable (p : X ⟶ S) (s : S _⦋0⦌)

/-- The fibre of postcomposition over a constant diagram, seen as maps into the fibre. -/
theorem ev_fibre_comp :
    (K ◁ (fibre ((ihom K).map p) (constVertex K s)).ι ≫ (ihom.ev K).app X) ≫ p = SSet.const s := by
  rw [Category.assoc, ← ihom.ev_naturality, ← MonoidalCategory.whiskerLeft_comp_assoc,
    fibre_ι_comp, const_constVertex, MonoidalClosed.whiskerLeft_curry_ihom_ev_app]

/-- Maps into the fibre lie in the fibre of postcomposition over the constant diagram. -/
theorem ihom_map_fibre_ι_comp :
    (ihom K).map (fibre p s).ι ≫ (ihom K).map p = SSet.const (constVertex K s) := by
  rw [← (ihom K).map_comp, fibre_ι_comp, const_constVertex]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq, ihom.ev_naturality, comp_const]

/-- The fibre of `Fun(K, X) ⟶ Fun(K, S)` over a constant diagram is the simplicial set of maps
from `K` to the fibre of `p`. -/
noncomputable def fibreIhomIso :
    (fibre ((ihom K).map p) (constVertex K s) : SSet.{u}) ≅
      (ihom K).obj (fibre p s : SSet.{u}) where
  hom := curry (Subcomplex.lift _ (range_le_fibre p s _ (ev_fibre_comp K p s)))
  inv := Subcomplex.lift ((ihom K).map (fibre p s).ι)
    (range_le_fibre _ _ ((ihom K).map (fibre p s).ι) (ihom_map_fibre_ι_comp K p s))
  hom_inv_id := by
    rw [← cancel_mono (fibre ((ihom K).map p) (constVertex K s)).ι, Category.assoc,
      Subcomplex.lift_ι, ← MonoidalClosed.curry_natural_right, Subcomplex.lift_ι,
      Category.id_comp]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq]
  inv_hom_id := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      ← cancel_mono (fibre p s).ι, Category.assoc, Subcomplex.lift_ι, MonoidalClosed.uncurry_eq,
      ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Subcomplex.lift_ι]
    exact ihom.ev_naturality _ _

theorem fibreIhomIso_inv_ι :
    (fibreIhomIso K p s).inv ≫ (fibre ((ihom K).map p) (constVertex K s)).ι =
      (ihom K).map (fibre p s).ι :=
  Subcomplex.lift_ι _ (range_le_fibre _ _ _ (ihom_map_fibre_ι_comp K p s))

variable {p s}

/-- Postcomposition with an associated functor is associated to the constant edge. -/
theorem IsAssociatedFunctor.ihom_map [Quasicategory S] [InnerFibration p] {t : S _⦋0⦌}
    {f : Edge s t} {F : (fibre p s : SSet.{u}) ⟶ (fibre p t : SSet.{u})}
    (hF : IsAssociatedFunctor p f F) :
    IsAssociatedFunctor ((ihom K).map p) (f.map (curry (snd K S)))
      ((fibreIhomIso K p s).hom ≫ (ihom K).map F ≫ (fibreIhomIso K p t).inv) := by
  obtain ⟨h, ⟨hp, hco⟩, h₀, h₁⟩ := hF
  let G : K ⊗ ((ihom K).obj (fibre p s : SSet.{u}) ⊗ Δ[1]) ⟶ X :=
    (α_ K _ Δ[1]).inv ≫ (ihom.ev K).app (fibre p s : SSet.{u}) ▷ Δ[1] ≫ h
  refine ⟨((fibreIhomIso K p s).hom ▷ Δ[1]) ≫ curry G, ⟨?_, fun v => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, ← MonoidalClosed.curry_natural_right, Edge.map_edge,
      ← yonedaEquiv_symm_comp]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
    simp [G, hp]
  · rw [← Category.assoc, lift_whiskerRight, const_comp]
    refine isCoCartesianEdge_ihom_map inferInstance _ fun l => ?_
    let v' := (fibreIhomIso K p s).hom.app _ v
    refine cast (congrArg (IsCoCartesianEdge p) ?_) (hco (((ihom.ev K).app _).app _ (l, v')))
    rw [← ev_app_component, ← lift_whiskerLeft, Category.assoc,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
    have e : lift (SSet.const l) (lift (SSet.const v') (𝟙 Δ[1])) ≫ (α_ K _ Δ[1]).inv =
        lift (SSet.const ((l, v') : (K ⊗ (ihom K).obj (fibre p s : SSet.{u}) : SSet.{u}) _⦋0⦌))
          (𝟙 Δ[1]) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by
        rw [Category.assoc, associator_inv_snd, lift_snd_assoc, lift_snd, lift_snd])
      rw [lift_fst, Category.assoc]
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp; rfl) (by simp; rfl)
    refine (congrArg SSet.yonedaEquiv ?_).symm
    dsimp only [G]
    rw [reassoc_of% e, lift_whiskerRight_assoc]
    exact congrArg (fun z => lift z (𝟙 Δ[1]) ≫ h) (const_comp _ _)
  · rw [← Category.assoc, ι₀_comp, Category.assoc]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq]
    have e : K ◁ (ι₀ : (ihom K).obj (fibre p s : SSet.{u}) ⟶ _) ≫ (α_ K _ Δ[1]).inv = ι₀ :=
      CartesianMonoidalCategory.hom_ext _ _ (by cat_disch) (by cat_disch)
    dsimp only [G]
    rw [reassoc_of% e, ι₀_comp_assoc, h₀, ← Category.assoc, ← MonoidalClosed.uncurry_eq]
    simp [fibreIhomIso]
  · rw [← Category.assoc, ι₁_comp, Category.assoc]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
    have e : K ◁ (ι₁ : (ihom K).obj (fibre p s : SSet.{u}) ⟶ _) ≫ (α_ K _ Δ[1]).inv = ι₁ :=
      CartesianMonoidalCategory.hom_ext _ _ (by cat_disch) (by cat_disch)
    dsimp only [G]
    rw [reassoc_of% e, ι₁_comp_assoc, h₁, Category.assoc, Category.assoc, fibreIhomIso_inv_ι,
      ← (ihom K).map_comp, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_eq,
      ihom.ev_naturality]

end InfinityCat
