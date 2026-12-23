import Canon.Lemmas.HigherCat.BaseChange
import Canon.Lemmas.HigherCat.InftyNCatPointHom
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.PathFibreProduct.MapOver

/-!
# Relative fibres of fibre products by paths

A point of the fibre of a fibre product by paths has two projections and a path between their
images. When the path factors through a simplicial set in which paths are determined by their
ends, the relative fibre at the point is the homotopy fibre product of the relative fibres at the
projections over the maps into the second factor parametrised by that simplicial set. In a Kan
complex every path factors through the contractible groupoid on two objects, so the relative
fibre is weakly equivalent to a homotopy fibre product over the relative fibre at one end.

## Main definitions and results

* `InfinityCat.relFibre.incl`: a relative fibre in the maps with value in a family of points.
* `InfinityCat.pathFibreProduct.relFibreHoPullback`: the comparison, an isomorphism natural in
  the diagram.
* `InfinityCat.pathFibreProduct.exists_relFibreHoPullback_of_constantPath`: constant paths.
* `InfinityCat.pathFibreProduct.exists_relFibreHoPullback_transport`: arbitrary points.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  HomotopicalAlgebra
open SSet HigherCat
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.relFibre

variable {B K A : SSet.{u}} {p : K ⟶ B} {b : B _⦋0⦌} {v : K _⦋0⦌} (hv : p.app _ v = b) (F : Over B)
  (z : A ⟶ pullback F.hom (SSet.const (X := Δ[0]) b)) (a : Δ[0] ⟶ A)

/-- The relative fibre at a value of a family of points, in all maps with value in the family. -/
def incl : relFibre hv F (a ≫ z) ⟶ pullback (mapOver.evalTo F.hom hv) z :=
  pullback.map _ _ _ _ (𝟙 _) a (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Category.comp_id _)

/-- The underlying map of the inclusion. -/
@[reassoc (attr := simp)]
theorem incl_fst : incl hv F z a ≫ pullback.fst _ _ = pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

/-- The inclusion lies over the value in the family. -/
@[reassoc (attr := simp)]
theorem incl_snd : incl hv F z a ≫ pullback.snd _ _ = pullback.snd _ _ ≫ a :=
  pullback.lift_snd _ _ _

variable {F}

/-- The maps with value in a Kan family of points of a left fibration form a Kan complex. -/
theorem kanComplex_pullback (hF : SSet.leftFibrations F.hom) [SSet.KanComplex A] :
    SSet.KanComplex (pullback (mapOver.evalTo F.hom hv) z) := by
  have := mapOver.fibration_evalTo hF hv
  have : Fibration (pullback.snd (mapOver.evalTo F.hom hv) z) :=
    HigherCat.fibration_of_isPullback (IsPullback.of_hasPullback (mapOver.evalTo F.hom hv) z)
  exact (HomotopicalAlgebra.isFibrant_iff _).2 (by
    rw [Limits.terminal.hom_ext (terminal.from _)
      (pullback.snd (mapOver.evalTo F.hom hv) z ≫ terminal.from A)]
    infer_instance)

/-- Along a weakly contractible Kan family the inclusion is a weak equivalence. -/
theorem isWeakEquivalence_incl (hF : SSet.leftFibrations F.hom) [SSet.KanComplex A]
    (hA : HigherCat.IsWeakEquivalence (toUnit A)) :
    HigherCat.IsWeakEquivalence (incl hv F z a) := by
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  have := hF.kanComplex_mapOver p
  have := InfinityCat.kanComplex_fibre_of_leftFibration hF b
  have := mapOver.fibration_evalTo hF hv
  refine Export.isWeakEquivalence_pullback_map (HigherCat.isWeakEquivalence_id _)
    (HigherCat.IsWeakEquivalence.of_comp_right hA ?_) (HigherCat.isWeakEquivalence_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)
  rw [toUnit_unique (a ≫ toUnit A) (toUnit _)]
  exact HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero

end InfinityCat.relFibre

namespace InfinityCat.pathFibreProduct

variable {B S S' : SSet.{u}} {X U V : Over B} {f : X ⟶ V} {g : U ⟶ V} {p : S ⟶ B} {b : B _⦋0⦌}
  {v : S _⦋0⦌} (hv : p.app _ v = b)
  {x : Δ[0] ⟶ pullback (pathFibreProduct f g).hom (SSet.const (X := Δ[0]) b)}
  {x₁ : Δ[0] ⟶ pullback X.hom (SSet.const (X := Δ[0]) b)}
  {x₂ : Δ[0] ⟶ pullback U.hom (SSet.const (X := Δ[0]) b)}
  {A : SSet.{u}} {z : A ⟶ pullback V.hom (SSet.const (X := Δ[0]) b)} {i : Δ[1] ⊗ Δ[0] ⟶ A}
  (hx₁ : x ≫ overFibreMap (fst f g) b = x₁) (hx₂ : x ≫ overFibreMap (snd f g) b = x₂)
  (hx : (Δ[1] ◁ x) ≫ fibrePath f g b = i ≫ z)

include hx₁ hx₂ hx in
/-- The images of the projections are the ends of the path. -/
theorem ends_of_path :
    x₁ ≫ overFibreMap f b = (pathSpace.incl Δ[0] 0 ≫ i) ≫ z ∧
      x₂ ≫ overFibreMap g b = (pathSpace.incl Δ[0] 1 ≫ i) ≫ z := by
  have hn : ∀ k, pathSpace.incl Δ[0] k ≫ (Δ[1] ◁ x) = x ≫ pathSpace.incl _ k := fun k ↦ by
    ext : 1 <;> simp [pathSpace.incl, SSet.comp_const]
  constructor
  · rw [Category.assoc, ← hx, reassoc_of% (hn 0), (incl_fibrePath f g b).1, ← hx₁]
    simp
  · rw [Category.assoc, ← hx, reassoc_of% (hn 1), (incl_fibrePath f g b).2, ← hx₂]
    simp

variable {l₁ : relFibre hv X x₁ ⟶ pullback (mapOver.evalTo V.hom hv) z}
  {l₂ : relFibre hv U x₂ ⟶ pullback (mapOver.evalTo V.hom hv) z}
  (hl₁ : l₁ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ mapOver.postcomp p f.left (Over.w f))
  (hl₂ : l₂ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ mapOver.postcomp p g.left (Over.w g))
  (he₁ : l₁ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pathSpace.incl Δ[0] 0 ≫ i)
  (he₂ : l₂ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pathSpace.incl Δ[0] 1 ≫ i)

/-- **The relative fibre of a fibre product by paths to the homotopy fibre product of the relative
fibres**, over the maps with value in a family containing the path of the point. -/
def relFibreHoPullback : relFibre hv (pathFibreProduct f g) x ⟶ hoPullback l₁ l₂ :=
  hoPullback.mk (relFibre.mapTo hv (fst f g) hx₁) (relFibre.mapTo hv (snd f g) hx₂)
    (curry (pullback.lift ((Δ[1] ◁ pullback.fst _ _) ≫ mapOverPath f g p)
      ((Δ[1] ◁ pullback.snd _ _) ≫ i) (by
        rw [Category.assoc, mapOverPath_evalTo, ← MonoidalCategory.whiskerLeft_comp_assoc,
          pullback.condition, MonoidalCategory.whiskerLeft_comp_assoc, hx, Category.assoc])))
    (by
      have hn : ∀ {K L : SSet.{u}} (m : K ⟶ L),
          pathSpace.incl K 0 ≫ (Δ[1] ◁ m) = m ≫ pathSpace.incl L 0 := fun m ↦ by
        ext : 1 <;> simp [pathSpace.incl, SSet.comp_const]
      rw [pathSpace.comp_ev, uncurry_curry]
      refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, pullback.lift_fst, hl₁, relFibre.mapTo_fst_assoc]
        rw [reassoc_of% hn, (incl_mapOverPath f g p).1]
      · simp only [Category.assoc, pullback.lift_snd, he₁]
        rw [reassoc_of% hn, ← Category.assoc]
        exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (by
      have hn : ∀ {K L : SSet.{u}} (m : K ⟶ L),
          pathSpace.incl K 1 ≫ (Δ[1] ◁ m) = m ≫ pathSpace.incl L 1 := fun m ↦ by
        ext : 1 <;> simp [pathSpace.incl, SSet.comp_const]
      rw [pathSpace.comp_ev, uncurry_curry]
      refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, pullback.lift_fst, hl₂, relFibre.mapTo_fst_assoc]
        rw [reassoc_of% hn, (incl_mapOverPath f g p).2]
      · simp only [Category.assoc, pullback.lift_snd, he₂]
        rw [reassoc_of% hn, ← Category.assoc]
        exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The first projection of the comparison of relative fibres. -/
@[reassoc (attr := simp)]
theorem relFibreHoPullback_fst :
    relFibreHoPullback hv hx₁ hx₂ hx hl₁ hl₂ he₁ he₂ ≫ hoPullback.fst _ _ =
      relFibre.mapTo hv (fst f g) hx₁ :=
  hoPullback.mk_fst ..

/-- The second projection of the comparison of relative fibres. -/
@[reassoc (attr := simp)]
theorem relFibreHoPullback_snd :
    relFibreHoPullback hv hx₁ hx₂ hx hl₁ hl₂ he₁ he₂ ≫ hoPullback.snd _ _ =
      relFibre.mapTo hv (snd f g) hx₂ :=
  hoPullback.mk_snd ..

/-- **When paths in the family are determined by their ends, the comparison of relative fibres is
an isomorphism.** -/
theorem isIso_relFibreHoPullback (hA : ∀ {K : SSet.{u}} (s t : Δ[1] ⊗ K ⟶ A),
      pathSpace.incl K 0 ≫ s = pathSpace.incl K 0 ≫ t →
        pathSpace.incl K 1 ≫ s = pathSpace.incl K 1 ≫ t → s = t) :
    IsIso (relFibreHoPullback hv hx₁ hx₂ hx hl₁ hl₂ he₁ he₂) := by
  let W := relFibre hv (pathFibreProduct f g) x
  let H := hoPullback l₁ l₂
  let Φ : W ⟶ H := relFibreHoPullback hv hx₁ hx₂ hx hl₁ hl₂ he₁ he₂
  let q : Δ[1] ⊗ H ⟶ pullback (mapOver.evalTo V.hom hv) z := uncurry (hoPullback.path l₁ l₂)
  have hq₀ : pathSpace.incl _ 0 ≫ q = hoPullback.fst l₁ l₂ ≫ l₁ :=
    (pathSpace.comp_ev _ _).symm.trans (hoPullback.condition₀ _ _).symm
  have hq₁ : pathSpace.incl _ 1 ≫ q = hoPullback.snd l₁ l₂ ≫ l₂ :=
    (pathSpace.comp_ev _ _).symm.trans (hoPullback.condition₁ _ _).symm
  have hq : q ≫ pullback.snd _ _ = (Δ[1] ◁ stdSimplex.isTerminalObj₀.from H) ≫ i := by
    have hn : ∀ k, pathSpace.incl H k ≫ (Δ[1] ◁ stdSimplex.isTerminalObj₀.from H) =
        stdSimplex.isTerminalObj₀.from H ≫ pathSpace.incl Δ[0] k := fun k ↦ by
      ext : 1
      · simp [pathSpace.incl, SSet.comp_const]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    apply hA
    · rw [reassoc_of% hq₀, he₁, reassoc_of% (hn 0), ← Category.assoc]
      exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [reassoc_of% hq₁, he₂, reassoc_of% (hn 1), ← Category.assoc]
      exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃⟩ := exists_of_mapOverPaths f g p
    (hoPullback.fst l₁ l₂ ≫ pullback.fst _ _) (hoPullback.snd l₁ l₂ ≫ pullback.fst _ _)
    (q ≫ pullback.fst _ _) (by rw [reassoc_of% hq₀, hl₁, Category.assoc])
    (by rw [reassoc_of% hq₁, hl₂, Category.assoc])
  have hψ : ψ ≫ mapOver.evalTo (pathFibreProduct f g).hom hv =
      stdSimplex.isTerminalObj₀.from _ ≫ x := by
    rw [← cancel_mono (toFibreHoPullback f g b), Category.assoc, Category.assoc]
    refine hoPullback.hom_ext ?_ ?_ (uncurry_injective ?_)
    · simp only [Category.assoc, toFibreHoPullback, hoPullback.mk_fst]
      rw [← mapOver.postcomp_evalTo _ (fst f g).left (Over.w _) hv, reassoc_of% hψ₁,
        pullback.condition, ← Category.assoc, show x ≫ pullbackFibreMap _ _ _ = x₁ from hx₁]
      exact congrArg (· ≫ x₁) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · simp only [Category.assoc, toFibreHoPullback, hoPullback.mk_snd]
      rw [← mapOver.postcomp_evalTo _ (snd f g).left (Over.w _) hv, reassoc_of% hψ₂,
        pullback.condition, ← Category.assoc, show x ≫ pullbackFibreMap _ _ _ = x₂ from hx₂]
      exact congrArg (· ≫ x₂) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · simp only [Category.assoc, toFibreHoPullback, hoPullback.mk_path, uncurry_natural_left,
        uncurry_curry]
      rw [← mapOverPath_evalTo, reassoc_of% hψ₃, pullback.condition, reassoc_of% hq, hx]
  let w : H ⟶ W := pullback.lift ψ (stdSimplex.isTerminalObj₀.from _) hψ
  have hw : w ≫ pullback.fst _ _ = ψ := pullback.lift_fst _ _ _
  have : Mono Φ := ⟨fun {Z} s t h ↦ by
    refine pullback.hom_ext ((cancel_mono (toMapOverHoPullback f g p)).1 ?_)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine hoPullback.hom_ext ?_ ?_ (uncurry_injective ?_)
    · simpa [Φ] using congrArg (fun φ ↦ φ ≫ hoPullback.fst _ _ ≫ pullback.fst _ _) h
    · simpa [Φ] using congrArg (fun φ ↦ φ ≫ hoPullback.snd _ _ ≫ pullback.fst _ _) h
    · have h' := congrArg (fun φ ↦ uncurry (φ ≫ hoPullback.path _ _) ≫ pullback.fst _ _) h
      simp only [Φ, relFibreHoPullback, Category.assoc, hoPullback.mk_path, uncurry_natural_left,
        uncurry_curry, pullback.lift_fst] at h'
      simpa [uncurry_natural_left] using h'⟩
  have hcomp : w ≫ Φ = 𝟙 _ := by
    refine hoPullback.hom_ext ?_ ?_ (uncurry_injective ?_)
    · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      simp [Φ, relFibre.mapTo_fst, reassoc_of% hw, hψ₁, H]
    · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      simp [Φ, relFibre.mapTo_fst, reassoc_of% hw, hψ₂, H]
    · simp only [Φ, relFibreHoPullback, Category.assoc, hoPullback.mk_path, uncurry_natural_left,
        uncurry_curry, Category.id_comp]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, ← MonoidalCategory.whiskerLeft_comp_assoc, hw, hψ₃]
      · rw [Category.assoc, pullback.lift_snd, ← MonoidalCategory.whiskerLeft_comp_assoc]
        refine Eq.trans ?_ hq.symm
        exact congrArg (fun m ↦ (Δ[1] ◁ m) ≫ i) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact ⟨w, (cancel_mono Φ).1 (by rw [Category.assoc, hcomp, Category.comp_id, Category.id_comp]),
    hcomp⟩

/-- The comparison of relative fibres commutes with restriction of diagrams. -/
theorem restrict_relFibreHoPullback {p' : S' ⟶ B} {v' : S' _⦋0⦌} (j : S' ⟶ S) (hj : j ≫ p = p')
    (hjv : j.app _ v' = v) (hv' : p'.app _ v' = b)
    {m₁ : relFibre hv' X x₁ ⟶ pullback (mapOver.evalTo V.hom hv') z}
    {m₂ : relFibre hv' U x₂ ⟶ pullback (mapOver.evalTo V.hom hv') z}
    (hm₁ : m₁ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ mapOver.postcomp p' f.left (Over.w f))
    (hm₂ : m₂ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ mapOver.postcomp p' g.left (Over.w g))
    (hn₁ : m₁ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pathSpace.incl Δ[0] 0 ≫ i)
    (hn₂ : m₂ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pathSpace.incl Δ[0] 1 ≫ i)
    (r : pullback (mapOver.evalTo V.hom hv) z ⟶ pullback (mapOver.evalTo V.hom hv') z)
    (hr : r ≫ pullback.fst _ _ = pullback.fst _ _ ≫ mapOver.precomp j hj V.hom)
    (hr' : r ≫ pullback.snd _ _ = pullback.snd _ _)
    (w₁ : l₁ ≫ r = relFibre.restrict hv x₁ j hj hjv hv' ≫ m₁)
    (w₂ : l₂ ≫ r = relFibre.restrict hv x₂ j hj hjv hv' ≫ m₂) :
    relFibre.restrict hv x j hj hjv hv' ≫ relFibreHoPullback hv' hx₁ hx₂ hx hm₁ hm₂ hn₁ hn₂ =
      relFibreHoPullback hv hx₁ hx₂ hx hl₁ hl₂ he₁ he₂ ≫
        hoPullback.map (relFibre.restrict hv x₁ j hj hjv hv')
          (relFibre.restrict hv x₂ j hj hjv hv') r w₁ w₂ := by
  refine hoPullback.hom_ext ?_ ?_ (uncurry_injective ?_)
  · simp [relFibre.mapTo_restrict]
  · simp [relFibre.mapTo_restrict]
  · simp only [relFibreHoPullback, Category.assoc, hoPullback.mk_path, hoPullback.map_path,
      hoPullback.mk_path_assoc, ← curry_natural_left, ← curry_natural_right, uncurry_curry]
    refine pullback.hom_ext ?_ ?_
    · have h := congrArg (fun φ ↦ uncurry (φ ≫ hoPullback.path _ _))
        (precomp_toMapOverHoPullback f g p j hj)
      simp only [Category.assoc, toMapOverHoPullback_path, hoPullback.map_path,
        toMapOverHoPullback_path_assoc, ← curry_natural_left, ← curry_natural_right,
        uncurry_curry] at h
      simp only [Category.assoc, pullback.lift_fst, hr, pullback.lift_fst_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, relFibre.restrict_fst,
        MonoidalCategory.whiskerLeft_comp_assoc, h]
    · simp only [Category.assoc, pullback.lift_snd, hr']
      rw [← MonoidalCategory.whiskerLeft_comp_assoc]
      exact congrArg (fun m ↦ (Δ[1] ◁ m) ≫ i) (stdSimplex.isTerminalObj₀.hom_ext _ _)

omit hx in
/-- **Over a point with constant path the relative fibre of a fibre product by paths is the
homotopy fibre product of the relative fibres.** -/
theorem exists_relFibreHoPullback_of_constantPath
    {y : Δ[0] ⟶ pullback V.hom (SSet.const (X := Δ[0]) b)}
    (hy₁ : x₁ ≫ overFibreMap f b = y) (hy₂ : x₂ ≫ overFibreMap g b = y)
    (hy : (Δ[1] ◁ x) ≫ fibrePath f g b = CartesianMonoidalCategory.snd _ _ ≫ y) :
    ∃ e : relFibre hv (pathFibreProduct f g) x ≅
        hoPullback (relFibre.mapTo hv f hy₁) (relFibre.mapTo hv g hy₂),
      e.hom ≫ hoPullback.fst _ _ = relFibre.mapTo hv (fst f g) hx₁ ∧
        e.hom ≫ hoPullback.snd _ _ = relFibre.mapTo hv (snd f g) hx₂ := by
  have he : ∀ {K : SSet.{u}} (s t : K ⟶ Δ[0]), s = t :=
    fun s t ↦ stdSimplex.isTerminalObj₀.hom_ext s t
  let Φ := relFibreHoPullback hv hx₁ hx₂ hy (relFibre.mapTo_fst hv f hy₁)
    (relFibre.mapTo_fst hv g hy₂) (he _ _) (he _ _)
  have : IsIso Φ := isIso_relFibreHoPullback hv hx₁ hx₂ hy (relFibre.mapTo_fst hv f hy₁)
    (relFibre.mapTo_fst hv g hy₂) (he _ _) (he _ _) fun s t _ _ ↦ he s t
  exact ⟨asIso Φ, by simp [Φ], by simp [Φ]⟩

omit hx in
/-- The path of a point of a fibre of a left fibration factors through the contractible groupoid
on two objects. -/
theorem exists_path_factor (hV : SSet.leftFibrations V.hom)
    (γ : Δ[1] ⊗ Δ[0] ⟶ pullback V.hom (SSet.const (X := Δ[0]) b)) :
    ∃ (i : Δ[1] ⊗ Δ[0] ⟶ nerve (Codiscrete (ULift.{u} Bool)))
      (z : nerve (Codiscrete (ULift.{u} Bool)) ⟶ pullback V.hom (SSet.const (X := Δ[0]) b)),
      γ = i ≫ z ∧ ∀ {K : SSet.{u}} (s t : Δ[1] ⊗ K ⟶ nerve (Codiscrete (ULift.{u} Bool))),
        pathSpace.incl K 0 ≫ s = pathSpace.incl K 0 ≫ t →
          pathSpace.incl K 1 ≫ s = pathSpace.incl K 1 ≫ t → s = t := by
  have := InfinityCat.kanComplex_fibre_of_leftFibration hV b
  let c : (Δ[1] : SSet.{u}) ⟶ nerve (Codiscrete (ULift.{u} Bool)) :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁
      (show (Codiscrete.mk (ULift.up false) : Codiscrete (ULift.{u} Bool)) ⟶
        Codiscrete.mk (ULift.up true) from ⟨⟩))
  obtain ⟨z, hz⟩ := exists_extension_nerve_codiscrete
    (CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ γ)
  refine ⟨CartesianMonoidalCategory.fst _ _ ≫ c, z, ?_, fun {K} s t h₀ h₁ ↦ ?_⟩
  · rw [Category.assoc, show c ≫ z = _ from hz, ← Category.assoc]
    refine ((congrArg (· ≫ γ) ?_).trans (Category.id_comp γ)).symm
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · refine SSet.hom_ext_nerve_codiscrete fun w ↦ ?_
    obtain ⟨e, k⟩ := w
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective e
    fin_cases i
    · exact congrArg (fun φ ↦ φ.app (Opposite.op ⦋0⦌) k) h₀
    · exact congrArg (fun φ ↦ φ.app (Opposite.op ⦋0⦌) k) h₁

omit hx in
/-- **The relative fibre of a fibre product by paths is weakly equivalent to a homotopy fibre
product over the relative fibre at one end of the path**, compatibly with the projections. -/
theorem exists_relFibreHoPullback_transport (hX : SSet.leftFibrations X.hom)
    (hU : SSet.leftFibrations U.hom) (hV : SSet.leftFibrations V.hom)
    {y₁ y₂ : Δ[0] ⟶ pullback V.hom (SSet.const (X := Δ[0]) b)}
    (hy₁ : x₁ ≫ overFibreMap f b = y₁) (hy₂ : x₂ ≫ overFibreMap g b = y₂) :
    ∃ τ : relFibre hv V y₁ ⟶ relFibre hv V y₂, HigherCat.IsWeakEquivalence τ ∧
      ∃ e : relFibre hv (pathFibreProduct f g) x ⟶
          hoPullback (relFibre.mapTo hv f hy₁ ≫ τ) (relFibre.mapTo hv g hy₂),
        HigherCat.IsWeakEquivalence e ∧
          e ≫ hoPullback.fst _ _ = relFibre.mapTo hv (fst f g) hx₁ ∧
            e ≫ hoPullback.snd _ _ = relFibre.mapTo hv (snd f g) hx₂ := by
  have := InfinityCat.kanComplex_fibre_of_leftFibration hV b
  obtain ⟨i, z, hi, hA⟩ := exists_path_factor hV ((Δ[1] ◁ x) ≫ fibrePath f g b)
  have hJ := HigherCat.isWeakEquivalence_toUnit_nerve_codiscrete (ULift.{u} Bool)
  have := HigherCat.kanComplex_nerve_codiscrete (ULift.{u} Bool)
  obtain ⟨e₁, e₂⟩ := ends_of_path hx₁ hx₂ hi
  obtain rfl := hy₁.symm.trans e₁
  obtain rfl := hy₂.symm.trans e₂
  have : Mono (pathSpace.incl Δ[0] 1 ≫ i) := stdSimplex.isTerminalObj₀.mono_from _
  let E₁ := relFibre.incl hv V z (pathSpace.incl Δ[0] 0 ≫ i)
  let E₂ := relFibre.incl hv V z (pathSpace.incl Δ[0] 1 ≫ i)
  have hE₁ : HigherCat.IsWeakEquivalence E₁ := relFibre.isWeakEquivalence_incl hv _ _ hV hJ
  have hE₂ : HigherCat.IsWeakEquivalence E₂ := relFibre.isWeakEquivalence_incl hv _ _ hV hJ
  have : Mono E₂ := ⟨fun s t h ↦ by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simpa [E₂] using congrArg (· ≫ pullback.fst _ _) h⟩
  have := relFibre.kanComplex hv ((pathSpace.incl Δ[0] 1 ≫ i) ≫ z) hV
  have := relFibre.kanComplex_pullback hv z hV
  have := relFibre.kanComplex hv x₁ hX
  have := relFibre.kanComplex hv x₂ hU
  obtain ⟨c, hc⟩ := (hE₂ _).2 (HomotopyClass.mk (𝟙 (relFibre hv V _)))
  obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective c
  obtain ⟨d⟩ := nonempty_homotopy_of_mk_eq (f := E₂ ≫ φ) hc
  obtain ⟨r, hr⟩ := SSet.exists_extension_of_homotopy E₂ d ⟨φ, rfl⟩
  have hr' : HigherCat.IsWeakEquivalence r := HigherCat.IsWeakEquivalence.of_comp_left hE₂
    (by rw [hr]; exact HigherCat.isWeakEquivalence_id _)
  refine ⟨E₁ ≫ r, hE₁.comp hr', ?_⟩
  let L₁ := relFibre.mapTo hv f e₁ ≫ E₁
  let L₂ := relFibre.mapTo hv g e₂ ≫ E₂
  have d₁ : L₁ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pathSpace.incl Δ[0] 0 ≫ i := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (relFibre.incl_snd ..)).trans ?_)
    rw [← Category.assoc (relFibre.mapTo _ _ _)]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have d₂ : L₂ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pathSpace.incl Δ[0] 1 ≫ i := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (relFibre.incl_snd ..)).trans ?_)
    rw [← Category.assoc (relFibre.mapTo _ _ _)]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let Φ := relFibreHoPullback hv hx₁ hx₂ hi (l₁ := L₁) (l₂ := L₂) (by simp [L₁, E₁])
    (by simp [L₂, E₂]) d₁ d₂
  have : IsIso Φ := isIso_relFibreHoPullback hv hx₁ hx₂ hi _ _ _ _ hA
  let M := hoPullback.map (f := L₁) (g := L₂) (f' := relFibre.mapTo hv f e₁ ≫ E₁ ≫ r)
    (g' := relFibre.mapTo hv g e₂) (𝟙 _) (𝟙 _) r (by simp [L₁]) (by simp [L₂, hr])
  refine ⟨Φ ≫ M, (HigherCat.isWeakEquivalence_of_isIso Φ).comp
    (isWeakEquivalence_hoPullback_map_base hr' _ _), ?_, ?_⟩
  · simp [M, Φ]
  · simp [M, Φ]

end InfinityCat.pathFibreProduct

end
