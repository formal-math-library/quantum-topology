import Canon.Lemmas.HigherCat.RigidifiedHoPullback
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.LocalFibrewiseInvertible
import Canon.Lemmas.InfinityCat.PathFibreProduct.FibreHoPullback

/-!
# Rigidified maps of fibre products by paths on a fibre

Let a map `φ` of fibre products by paths lie along a homotopy `H` and a homotopy `L` of vertical
paths over maps `a`, `b` and `c`, and let `m` be `φ` rigidified along a map `π`. Over a vertex the
fibres are homotopy fibre products of the fibres, so `m` is a weak equivalence there as soon as
`a`, `b` and `c` are weak equivalences on the loops at a point to whose component everything
rigidified maps.

## Main definitions and results

* `InfinityCat.toFibrePaths`: vertical paths over a vertex as paths in the fibre.
* `InfinityCat.pathFibreProduct.isWeakEquivalence_overFibreMap_rigidified`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open SSet HigherCat

noncomputable section

namespace InfinityCat

variable {B : SSet.{u}} {W V V' X U T : Over B} {s : B _⦋0⦌}

/-- A family of vertical paths over a vertex, as a family of paths in the fibre. -/
def toFibrePaths {K : SSet.{u}} (v : K ⟶ VerticalPath V'.hom)
    (h : v ≫ VerticalPath.source V'.hom ≫ V'.hom = SSet.const s) :
    K ⟶ pathSpace (pullback V'.hom (SSet.const (X := Δ[0]) s)) :=
  curry (pullback.lift ((β_ _ _).hom ≫ v ▷ Δ[1] ≫ VerticalPath.ev V'.hom)
    (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, Category.assoc, VerticalPath.ev_comp, whiskerRight_fst_assoc,
        ← VerticalPath.source_comp, h,
        SSet.comp_const, SSet.comp_const, SSet.comp_const]))

/-- The image of a family of paths in the total space. -/
theorem uncurry_toFibrePaths {K : SSet.{u}} (v : K ⟶ VerticalPath V'.hom)
    (h : v ≫ VerticalPath.source V'.hom ≫ V'.hom = SSet.const s) :
    uncurry (toFibrePaths v h) ≫ pullback.fst _ _ =
      (β_ _ _).hom ≫ v ▷ Δ[1] ≫ VerticalPath.ev V'.hom := by
  rw [toFibrePaths, uncurry_curry, pullback.lift_fst]

/-- The ends of a family of vertical paths. -/
theorem toFibrePaths_ev {K : SSet.{u}} (v : K ⟶ VerticalPath V'.hom)
    (h : v ≫ VerticalPath.source V'.hom ≫ V'.hom = SSet.const s) :
    (toFibrePaths v h ≫ pathSpace.ev _ 0) ≫ pullback.fst _ _ = v ≫ VerticalPath.source V'.hom ∧
      (toFibrePaths v h ≫ pathSpace.ev _ 1) ≫ pullback.fst _ _ =
        v ≫ VerticalPath.target V'.hom := by
  rw [pathSpace.comp_ev, pathSpace.comp_ev, Category.assoc, Category.assoc, uncurry_toFibrePaths,
    VerticalPath.comp_source, VerticalPath.comp_target]
  constructor <;>
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ rfl rfl))

namespace pathFibreProduct

/-- The map of fibres lies over the map. -/
@[reassoc]
theorem overFibreMap_comp_fst (f : W ⟶ X) :
    overFibreMap f s ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f.left :=
  pullback.lift_fst _ _ _

/-- The comparison of the fibre to the homotopy fibre product of the maps of fibres. -/
abbrev toFibreMaps (f : X ⟶ V) (g : U ⟶ V) (s : B _⦋0⦌) :
    pullback (pathFibreProduct f g).hom (SSet.const (X := Δ[0]) s) ⟶
      hoPullback (overFibreMap f s) (overFibreMap g s) :=
  toFibreHoPullback f g s

/-- The comparison to the homotopy fibre product keeps the projections and takes the homotopy to
the path. -/
theorem toFibreMaps_components (f : X ⟶ V) (g : U ⟶ V) :
    toFibreMaps f g s ≫ hoPullback.fst (overFibreMap f s) (overFibreMap g s) =
        overFibreMap (fst f g) s ∧
      toFibreMaps f g s ≫ hoPullback.snd (overFibreMap f s) (overFibreMap g s) =
          overFibreMap (snd f g) s ∧
        toFibreMaps f g s ≫ hoPullback.path (overFibreMap f s) (overFibreMap g s) =
          curry (fibrePath f g s) :=
  ⟨hoPullback.mk_fst _ _ _ _ _, hoPullback.mk_snd _ _ _ _ _, hoPullback.mk_path _ _ _ _ _⟩

/-- The maps of fibres compose. -/
theorem overFibreMap_comp_eq {X' : Over B} (f : W ⟶ X) (g : X ⟶ X') :
    overFibreMap (f ≫ g) s = overFibreMap f s ≫ overFibreMap g s := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, overFibreMap_comp_fst, overFibreMap_comp_fst, overFibreMap_comp_fst_assoc]
  rfl

/-- **A base change of a map on fibres.** The map of fibre products by paths induced by `φ` is a
weak equivalence on a fibre as soon as the induced map of homotopy fibre products is one. -/
theorem isWeakEquivalence_overFibreMap_of_map {P P' : Over B} {p : P ⟶ W} {p' : P' ⟶ W}
    {π : T ⟶ W} {φ : P ⟶ P'} (hφ : φ ≫ p' = p)
    {m : pathFibreProduct p π ⟶ pathFibreProduct p' π} (hm₁ : m ≫ fst _ π = fst _ π ≫ φ)
    (hm₂ : m ≫ snd _ π = snd _ π)
    (hm₃ : (m.left ▷ Δ[1]) ≫ homotopy _ π = homotopy _ π)
    (h : HigherCat.IsWeakEquivalence (hoPullback.map (f := overFibreMap p s)
      (g := overFibreMap π s) (f' := overFibreMap p' s) (g' := overFibreMap π s) (overFibreMap φ s)
      (𝟙 _) (𝟙 _) (by rw [Category.comp_id, ← overFibreMap_comp_eq, hφ]) (by simp))) :
    HigherCat.IsWeakEquivalence (overFibreMap m s) := by
  obtain ⟨hn, hn', hn''⟩ := toFibreMaps_components (s := s) p π
  obtain ⟨hk, hk', hk''⟩ := toFibreMaps_components (s := s) p' π
  have hN : HigherCat.IsWeakEquivalence (toFibreMaps p π s) := isWeakEquivalence_of_isIso _
  have hN' : HigherCat.IsWeakEquivalence (toFibreMaps p' π s) :=
    isWeakEquivalence_of_isIso _
  refine hN'.of_comp_right ?_
  refine (congrArg HigherCat.IsWeakEquivalence (hoPullback.hom_ext ?_ ?_ ?_)).mp (hN.comp h)
  · rw [Category.assoc, hoPullback.map_fst, reassoc_of% hn, Category.assoc, hk,
      ← overFibreMap_comp_eq, ← overFibreMap_comp_eq, hm₁]
  · rw [Category.assoc, hoPullback.map_snd, reassoc_of% hn', Category.assoc, hk',
      ← overFibreMap_comp_eq, hm₂, Category.comp_id]
  · refine uncurry_injective (pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))
    rw [Category.assoc, hoPullback.map_path, CategoryTheory.Functor.map_id, Category.comp_id, hn'',
      Category.assoc, hk'']
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, Category.assoc, fibrePath, fibrePath,
      pullback.lift_fst, pullback.lift_fst,
      BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight_assoc,
      overFibreMap_comp_fst, comp_whiskerRight_assoc, hm₃]

/-- **A rigidified map on a fibre is a weak equivalence** when the maps along which it lies are
weak equivalences of loops at a point to whose component everything rigidified maps. -/
theorem isWeakEquivalence_overFibreMap_rigidified (hW : leftFibrations W.hom)
    (hV : leftFibrations V.hom) (hV' : leftFibrations V'.hom) (hX : leftFibrations X.hom)
    (hU : leftFibrations U.hom) (hT : leftFibrations T.hom) {z : W ⟶ V} {c : V ⟶ V'} {f : X ⟶ V'}
    {g : U ⟶ V'} {a : W ⟶ X} {b : W ⟶ U} (w : a ≫ f = b ≫ g) {e : X ⟶ W} {π : T ⟶ W}
    {φ : pathFibreProduct z z ⟶ pathFibreProduct f g} (hφ₁ : φ ≫ fst f g = fst z z ≫ a)
    (hφ₂ : φ ≫ snd f g = snd z z ≫ b) (hφ : φ ≫ fst f g ≫ e = fst z z)
    {H : W.left ⊗ Δ[1] ⟶ V'.left}
    {L : (pathFibreProduct z z).left ⊗ Δ[1] ⟶ VerticalPath V'.hom}
    (h₀ : ι₀ ≫ H = (z ≫ c).left) (h₁ : ι₁ ≫ H = (a ≫ f).left)
    (hH : H ≫ V'.hom = CartesianMonoidalCategory.fst _ _ ≫ W.hom)
    (hL₀ : L ≫ VerticalPath.source V'.hom = (fst z z).left ▷ Δ[1] ≫ H)
    (hL₁ : L ≫ VerticalPath.target V'.hom = (snd z z).left ▷ Δ[1] ≫ H)
    (hι₀ : (ι₀ ≫ L) ▷ Δ[1] ≫ VerticalPath.ev V'.hom = homotopy z z ≫ c.left)
    (hι₁ : (ι₁ ≫ L) ▷ Δ[1] ≫ VerticalPath.ev V'.hom = φ.left ▷ Δ[1] ≫ homotopy f g)
    {m : pathFibreProduct (fst z z) π ⟶ pathFibreProduct (fst f g ≫ e) π}
    (hm₁ : m ≫ fst _ π = fst _ π ≫ φ) (hm₂ : m ≫ snd _ π = snd _ π)
    (hm₃ : (m.left ▷ Δ[1]) ≫ homotopy _ π = homotopy _ π)
    (x : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) s))
    (hc : HigherCat.IsWeakEquivalence
      (pathsMap (overFibreMap c s) (x ≫ overFibreMap z s) (x ≫ overFibreMap z s)))
    (ha : HigherCat.IsWeakEquivalence (pathsMap (overFibreMap a s) x x))
    (hb : HigherCat.IsWeakEquivalence (pathsMap (overFibreMap b s) x x))
    (ht : ∀ v, (overFibreMap π s).app _ v ∈ component x)
    (hz : ∀ v, (overFibreMap z s).app _ v ∈ component (x ≫ overFibreMap z s) → v ∈ component x)
    (hfg : ∀ v, (overFibreMap (fst f g ≫ e) s).app _ v ∈ component x →
      (overFibreMap (fst f g) s).app _ v ∈ component (x ≫ overFibreMap a s) ∧
        (overFibreMap (snd f g) s).app _ v ∈ component (x ≫ overFibreMap b s)) :
    HigherCat.IsWeakEquivalence (overFibreMap m s) := by
  have := kanComplex_fibre_of_leftFibration hW s
  have := kanComplex_fibre_of_leftFibration hV s
  have := kanComplex_fibre_of_leftFibration hV' s
  have := kanComplex_fibre_of_leftFibration hX s
  have := kanComplex_fibre_of_leftFibration hU s
  have := kanComplex_fibre_of_leftFibration hT s
  have := kanComplex_fibre_of_leftFibration (leftFibrations_hom z z hW hW hV) s
  have := kanComplex_fibre_of_leftFibration (leftFibrations_hom f g hX hU hV') s
  let F : ∀ {Y Y' : Over B}, (Y ⟶ Y') → (pullback Y.hom (SSet.const (X := Δ[0]) s) ⟶
      pullback Y'.hom (SSet.const (X := Δ[0]) s)) := fun k ↦ overFibreMap k s
  let e₁ := asIso (toFibreMaps z z s)
  let e₂ := asIso (toFibreMaps f g s)
  let y : hoPullback (F z) (F z) ⟶ (pathFibreProduct z z).left := e₁.inv ≫ pullback.fst _ _
  have hyhom : y ≫ (pathFibreProduct z z).hom = SSet.const s := by
    rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
  obtain ⟨he₁, he₁', he₁''⟩ := toFibreMaps_components (s := s) z z
  obtain ⟨he₂, he₂', he₂''⟩ := toFibreMaps_components (s := s) f g
  have hi₁ : e₁.inv ≫ F (fst z z) = hoPullback.fst (F z) (F z) :=
    (Iso.inv_comp_eq _).2 he₁.symm
  have hi₂ : e₁.inv ≫ F (snd z z) = hoPullback.snd (F z) (F z) :=
    (Iso.inv_comp_eq _).2 he₁'.symm
  have hi₃ : e₁.inv ≫ curry (fibrePath z z s) = hoPullback.path (F z) (F z) :=
    (Iso.inv_comp_eq _).2 he₁''.symm
  have hy₁ : y ≫ (fst z z).left = hoPullback.fst (F z) (F z) ≫ pullback.fst _ _ := by
    rw [← hi₁, Category.assoc, Category.assoc, overFibreMap_comp_fst]
  have hy₂ : y ≫ (snd z z).left = hoPullback.snd (F z) (F z) ≫ pullback.fst _ _ := by
    rw [← hi₂, Category.assoc, Category.assoc, overFibreMap_comp_fst]
  let H' : pullback W.hom (SSet.const (X := Δ[0]) s) ⊗ Δ[1] ⟶
      pullback V'.hom (SSet.const (X := Δ[0]) s) :=
    pullback.lift (pullback.fst _ _ ▷ Δ[1] ≫ H) (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, hH, whiskerRight_fst_assoc, pullback.condition, SSet.comp_const,
        SSet.comp_const, SSet.comp_const])
  have hLs : (y ▷ Δ[1] ≫ L) ≫ VerticalPath.source V'.hom ≫ V'.hom = SSet.const s := by
    rw [Category.assoc, reassoc_of% hL₀, hH, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
      Over.w (fst z z), hyhom, SSet.comp_const]
  let L' := toFibrePaths _ hLs
  let φ' : hoPullback (F z) (F z) ⟶ hoPullback (F f) (F g) :=
    e₁.inv ≫ F φ ≫ toFibreMaps f g s
  have hend : ∀ (ι : hoPullback (F z) (F z) ⟶ hoPullback (F z) (F z) ⊗ Δ[1])
      (ι' : (pathFibreProduct z z).left ⟶ (pathFibreProduct z z).left ⊗ Δ[1])
      (_ : ι ≫ y ▷ Δ[1] = y ≫ ι'),
      uncurry (ι ≫ L') ≫ pullback.fst _ _ =
        (β_ _ _).hom ≫ y ▷ Δ[1] ≫ (ι' ≫ L) ▷ Δ[1] ≫ VerticalPath.ev V'.hom := fun ι ι' h ↦ by
    rw [uncurry_natural_left, Category.assoc, uncurry_toFibrePaths,
      BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight_assoc,
      reassoc_of% h, comp_whiskerRight_assoc]
  have hfg' : ∀ v, (hoPullback.fst (F f) (F g) ≫ F e).app _ v ∈ component x →
      (hoPullback.fst (F f) (F g)).app _ v ∈ component (x ≫ F a) ∧
        (hoPullback.snd (F f) (F g)).app _ v ∈ component (x ≫ F b) := fun v hv ↦ by
    have hj₁ : e₂.inv ≫ F (fst f g) = hoPullback.fst (F f) (F g) := (Iso.inv_comp_eq _).2 he₂.symm
    have hj₂ : e₂.inv ≫ F (snd f g) = hoPullback.snd (F f) (F g) :=
      (Iso.inv_comp_eq _).2 he₂'.symm
    have h := hfg (e₂.inv.app _ v)
    rw [overFibreMap_comp_eq] at h
    rw [← hj₁, Category.assoc] at hv
    rw [← hj₁, ← hj₂]
    exact h hv
  have key := HigherCat.isWeakEquivalence_rigidified (e := F e) (F π) x hc ha hb ht hz hfg'
    (H := H') (L := L') ?_ ?_ ?_ ?_ ?_ ?_ φ' ?_ ?_ ?_ ?_
  rotate_left
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, h₀]
    simp only [Category.assoc, overFibreMap_comp_fst, overFibreMap_comp_fst_assoc,
      Over.comp_left]
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, h₁]
    simp only [F, Category.assoc, overFibreMap_comp_fst, overFibreMap_comp_fst_assoc,
      Over.comp_left]
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, h₁, w]
    simp only [F, Category.assoc, overFibreMap_comp_fst, overFibreMap_comp_fst_assoc,
      Over.comp_left]
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [(toFibrePaths_ev _ hLs).1, Category.assoc, hL₀, ← comp_whiskerRight_assoc, hy₁,
      Category.assoc, pullback.lift_fst, comp_whiskerRight_assoc]
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [(toFibrePaths_ev _ hLs).2, Category.assoc, hL₁, ← comp_whiskerRight_assoc, hy₂,
      Category.assoc, pullback.lift_fst, comp_whiskerRight_assoc]
  · refine uncurry_injective (pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))
    rw [hend _ ι₀ (ι₀_comp (y : _ ⟶ _)).symm, hι₀, uncurry_natural_right, Category.assoc,
      overFibreMap_comp_fst, ← hi₃, uncurry_natural_left,
      uncurry_curry, fibrePath, Category.assoc, pullback.lift_fst_assoc, Category.assoc,
      Category.assoc, BraidedCategory.braiding_naturality_right_assoc,
      ← comp_whiskerRight_assoc]
  · refine uncurry_injective (pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))
    rw [hend _ ι₁ (ι₁_comp (y : _ ⟶ _)).symm, hι₁]
    have h : φ' ≫ hoPullback.path (F f) (F g) = e₁.inv ≫ F φ ≫ curry (fibrePath f g s) :=
      (Category.assoc _ _ _).trans (congrArg (e₁.inv ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (F φ ≫ ·) he₂'')))
    rw [h]
    simp only [Category.assoc, uncurry_natural_left, uncurry_curry, fibrePath,
      pullback.lift_fst]
    rw [BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc]
    refine congrArg ((β_ _ _).hom ≫ ·) ?_
    simp only [F, y, ← comp_whiskerRight_assoc, Category.assoc, overFibreMap_comp_fst]
  · rw [Category.assoc, Category.assoc, he₂, ← overFibreMap_comp_eq, hφ₁, overFibreMap_comp_eq,
      ← Category.assoc, hi₁]
  · rw [Category.assoc, Category.assoc, he₂', ← overFibreMap_comp_eq, hφ₂, overFibreMap_comp_eq,
      ← Category.assoc, hi₂]
  · rw [Category.assoc, Category.assoc, reassoc_of% he₂, ← overFibreMap_comp_eq,
      ← overFibreMap_comp_eq, hφ]
    exact hi₁.symm
  -- transfer to the fibres of the rigidified products
  refine isWeakEquivalence_overFibreMap_of_map hφ hm₁ hm₂ hm₃ ?_
  have := kanComplex_hoPullback (F z) (F z)
  have := kanComplex_hoPullback (F f) (F g)
  let E₁ : hoPullback (F (fst z z)) (F π) ⟶ hoPullback (hoPullback.fst (F z) (F z)) (F π) :=
    hoPullback.map e₁.hom (𝟙 _) (𝟙 _) ((Category.comp_id _).trans he₁.symm) (by simp)
  let E₂ : hoPullback (F (fst f g ≫ e)) (F π) ⟶
      hoPullback (hoPullback.fst (F f) (F g) ≫ F e) (F π) :=
    hoPullback.map e₂.hom (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans ((overFibreMap_comp_eq _ _).trans
        ((congrArg (· ≫ F e) he₂.symm).trans (Category.assoc _ _ _)))) (by simp)
  have hE₁ : HigherCat.IsWeakEquivalence E₁ :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (isWeakEquivalence_of_isIso _) (isWeakEquivalence_id _) (isWeakEquivalence_id _) _ _
  have hE₂ : HigherCat.IsWeakEquivalence E₂ :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (isWeakEquivalence_of_isIso _) (isWeakEquivalence_id _) (isWeakEquivalence_id _) _ _
  refine hE₂.of_comp_right ?_
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mp (hE₁.comp key)
  simp only [E₁, E₂, hoPullback.map_comp]
  congr 1
  exact e₁.hom_inv_id_assoc _

end pathFibreProduct

end InfinityCat

end
