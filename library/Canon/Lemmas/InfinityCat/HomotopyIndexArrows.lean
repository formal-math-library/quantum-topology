import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy

/-!
# Arrows of a fibre in the homotopy category

For a map to the nerve of a category, the arrows over an identity in the homotopy category are those
of the fibre.  A functor associated with an edge comes with cocartesian arrows to its values, so an
arrow of the fibre has a given composite with a cocartesian arrow over the edge just if its value
under the functor is a certain arrow.

## Main results

* `InfinityCat.existsUnique_fibre_map`: arrows over an identity.
* `InfinityCat.IsAssociatedFunctor.exists_forall_map_iff`: composites with a cocartesian arrow.
* `InfinityCat.isEquivalence_prod'_mapHo`: products on homotopy categories.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo homotopyHo mapHo_comp)
open InfinityCat.MapEdge (component)

namespace InfinityCat

variable {D : Type u} [Category.{v} D] {X : SSet.{max u v}} {p : X ⟶ nerve D}
  {s s' : (nerve D) _⦋0⦌}

/-- An object over a vertex of the base is a vertex of the fibre. -/
theorem exists_fibre_object {z : ((truncation 2).obj X).HomotopyCategory}
    (hz : (indexFunctor p).obj z = nerveEquiv s) :
    ∃ k : ((truncation 2).obj (fibre p s : SSet.{max u v})).HomotopyCategory,
      (mapHo (fibre p s).ι).obj k = z := by
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective z
  exact ⟨HomotopyCategory.mk ⟨x, (vertex_mem_fibre_iff p _ x).2 (nerveEquiv.injective hz)⟩, rfl⟩

/-- Arrows over an identity are arrows of the fibre. -/
theorem existsUnique_fibre_map [Quasicategory X] [InnerFibration p]
    {k l : ((truncation 2).obj (fibre p s : SSet.{max u v})).HomotopyCategory}
    (g : (mapHo (fibre p s).ι).obj k ⟶ (mapHo (fibre p s).ι).obj l)
    (hg : (indexFunctor p).IsHomLift (𝟙 (nerveEquiv s)) g) :
    ∃! h : k ⟶ l, (mapHo (fibre p s).ι).map h = g := by
  have := isEquivalence_fibreToFiber p s
  let g' : (fibreToFiber p s).obj k ⟶ (fibreToFiber p s).obj l := ⟨g, hg⟩
  refine ⟨(fibreToFiber p s).preimage g', congrArg Functor.Fiber.fiberInclusion.map
    ((fibreToFiber p s).map_preimage g'), fun h hh => ?_⟩
  refine (fibreToFiber p s).map_injective (Functor.Fiber.hom_ext ?_)
  rw [Functor.map_preimage]
  exact hh

/-- A functor associated with an edge comes with cocartesian arrows to its values. -/
theorem IsAssociatedFunctor.exists_toValue [Quasicategory X] {e : Edge s s'}
    {F : (fibre p s : SSet.{max u v}) ⟶ fibre p s'} (hF : IsAssociatedFunctor p e F)
    {t : nerveEquiv s ⟶ nerveEquiv s'} (ht : e.edge = ComposableArrows.mk₁ t) :
    ∃ τ : mapHo (fibre p s).ι ⟶ mapHo F ⋙ mapHo (fibre p s').ι,
      ∀ k, (indexFunctor p).IsStronglyCocartesian t (τ.app k) := by
  obtain ⟨H, ⟨hH, hHc⟩, H₀, H₁⟩ := hF
  let τ : mapHo (fibre p s).ι ⟶ mapHo F ⋙ mapHo (fibre p s').ι :=
    homotopyHo H H₀ H₁ ≫ eqToHom (mapHo_comp F _)
  have hτ : ∀ k, τ.app (HomotopyCategory.mk k) =
      HomotopyCategory.homMk (component H H₀ H₁ k).toTruncated := fun k =>
    (congrArg (_ ≫ ·) (eqToHom_app _ _)).trans (Category.comp_id _)
  have hov : ∀ k : (fibre p s : SSet.{max u v}) _⦋0⦌,
      p.app _ (component H H₀ H₁ k).edge = e.edge := fun k =>
    (SSet.yonedaEquiv_comp _ _).symm.trans
      (by rw [Category.assoc, hH]; exact component_snd_yonedaEquiv_symm _ k)
  refine ⟨τ, fun k => ?_⟩
  obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective k
  rw [hτ]
  exact IsCoCartesianEdge.isStronglyCocartesian_homMk (e := component H H₀ H₁ k) (hHc k) t
    ((hov k).trans ht)

/-- Arrows of a fibre with a given composite with a cocartesian arrow are those with a given value
under an associated functor. -/
theorem IsAssociatedFunctor.exists_forall_map_iff [Quasicategory X] [InnerFibration p]
    {e : Edge s s'} {F : (fibre p s : SSet.{max u v}) ⟶ fibre p s'} (hF : IsAssociatedFunctor p e F)
    {t : nerveEquiv s ⟶ nerveEquiv s'} (ht : e.edge = ComposableArrows.mk₁ t)
    {k l : ((truncation 2).obj (fibre p s : SSet.{max u v})).HomotopyCategory}
    {v : ((truncation 2).obj X).HomotopyCategory} {a : (mapHo (fibre p s).ι).obj l ⟶ v}
    (ha : (indexFunctor p).IsStronglyCocartesian t a)
    {b : (mapHo (fibre p s).ι).obj k ⟶ v} (hb : (indexFunctor p).IsHomLift t b) :
    ∃ c : (mapHo F).obj k ⟶ (mapHo F).obj l,
      ∀ g : k ⟶ l, (mapHo (fibre p s).ι).map g ≫ a = b ↔ (mapHo F).map g = c := by
  obtain ⟨τ, hτ⟩ := hF.exists_toValue ht
  have hk := hτ k
  have hl := hτ l
  let P := indexFunctor p
  let o := nerveEquiv s'
  let j := Functor.IsStronglyCocartesian.map P t (τ.app l) (g := 𝟙 o) (Category.comp_id t).symm a
  let j' := Functor.IsStronglyCocartesian.map P t a (g := 𝟙 o) (Category.comp_id t).symm (τ.app l)
  have hj : j' ≫ j = 𝟙 v := by
    have := IsHomLift.id (IsHomLift.codomain_eq P t a)
    exact Functor.IsStronglyCocartesian.ext P t a (𝟙 o) (by simp [j, j'])
  have hj' : j ≫ j' = 𝟙 _ := by
    have := IsHomLift.id (IsHomLift.codomain_eq P t (τ.app l))
    exact Functor.IsStronglyCocartesian.ext P t (τ.app l) (𝟙 o) (by simp [j, j'])
  let b' := Functor.IsStronglyCocartesian.map P t (τ.app k) (g := 𝟙 o) (Category.comp_id t).symm b
  obtain ⟨c, hc, hc'⟩ := existsUnique_fibre_map (p := p) (k := (mapHo F).obj k)
    (l := (mapHo F).obj l) (b' ≫ j') inferInstance
  have hn : ∀ g : k ⟶ l, (mapHo (fibre p s).ι).map g ≫ a =
      τ.app k ≫ (mapHo (fibre p s').ι).map ((mapHo F).map g) ≫ j := fun g => by
    rw [← Functor.IsStronglyCocartesian.fac P t (τ.app l) (Category.comp_id t).symm a]
    exact τ.naturality_assoc g j
  have hb' : τ.app k ≫ b' = b :=
    Functor.IsStronglyCocartesian.fac P t (τ.app k) (Category.comp_id t).symm b
  refine ⟨c, fun g => ⟨fun h => hc' _ ?_, fun h => ?_⟩⟩
  · have hg : P.IsHomLift (𝟙 o) ((mapHo (fibre p s').ι).map ((mapHo F).map g)) :=
      ((fibreToFiber p s').map ((mapHo F).map g)).2
    have : (mapHo (fibre p s').ι).map ((mapHo F).map g) ≫ j = b' :=
      Functor.IsStronglyCocartesian.ext P t (τ.app k) (𝟙 o) ((hn g).symm.trans (h.trans hb'.symm))
    exact ((congrArg (· ≫ j') this).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hj').trans (Category.comp_id _)))).symm
  · rw [hn, h, hc, Category.assoc, hj, Category.comp_id, hb']

/-- A pair of maps that exhibits a product does so on homotopy categories. -/
theorem isEquivalence_prod'_mapHo {K X Y : SSet.{w}} {f : K ⟶ X} {g : K ⟶ Y}
    (h : IsEquivalence (lift f g)) : ((mapHo f).prod' (mapHo g)).IsEquivalence := by
  have hρ : (mapHo (lift f g)).IsEquivalence := isEquivalence_hoFunctor_map h
  have : ((mapHo (fst X Y)).prod' (mapHo (snd X Y))).IsEquivalence :=
    (HomotopyCategory.BinaryProduct.equivalence ((truncation 2).obj X)
      ((truncation 2).obj Y)).isEquivalence_functor
  have e : (mapHo f).prod' (mapHo g) =
      mapHo (lift f g) ⋙ (mapHo (fst X Y)).prod' (mapHo (snd X Y)) := by
    conv_lhs => rw [← lift_fst f g, ← lift_snd f g, mapHo_comp, mapHo_comp]
    rfl
  rw [e]
  infer_instance

end InfinityCat
