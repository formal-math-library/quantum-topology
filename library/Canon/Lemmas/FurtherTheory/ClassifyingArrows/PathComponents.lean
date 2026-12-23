import Canon.Lemmas.CobordismGeneral.Localisation.MappingSpaceHom
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.InfinityCat.ClassifyingEdgeValue
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.Quasicategory.EvalAtRestriction
import Canon.Lemmas.SSet.LoopSpacesDiscrete

/-!
# Arrows in one component of a classifying diagram are homotopic

If two arrows of the classifying diagram of a quasicategory with constant paths at their ends lie
in one path component of the space of arrows between these ends, then their edges have one class
in the homotopy category.

## Main results

* `InfinityCat.classifyingSegalSpace.homMk_eq_of_π₀_mk_point_eq`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open SSet.Truncated.HomotopyCategory (homMk homMk_id)

noncomputable section

namespace InfinityCat.classifyingSegalSpace

variable {T : SSet.{u}} [Quasicategory T]

omit [Quasicategory T] in
/-- The classes of parallel edges that are opposite sides of a commuting square agree when the
other two sides have the class of an identity. -/
theorem homMk_eq_of_square_of_homMk_eq_id {x y x' y' : T _⦋0⦌} {a : Edge x y} {r : Edge y y'}
    {l : Edge x x'} {a' : Edge x' y'}
    (hsq : homMk a.toTruncated ≫ homMk r.toTruncated = homMk l.toTruncated ≫ homMk a'.toTruncated)
    {e e' : Edge x y} (hx : x' = x) (hy : y' = y) (he : e.edge = a.edge)
    (he' : e'.edge = a'.edge)
    (hl : homMk (l.ofEq rfl hx).toTruncated = 𝟙 _) (hr : homMk (r.ofEq rfl hy).toTruncated = 𝟙 _) :
    homMk e.toTruncated = homMk e'.toTruncated := by
  subst hx hy
  obtain rfl : e = a := Edge.ext he
  obtain rfl : e' = a' := Edge.ext he'
  rwa [show homMk l.toTruncated = 𝟙 _ from hl, show homMk r.toTruncated = 𝟙 _ from hr,
    Category.comp_id, Category.id_comp] at hsq

omit [Quasicategory T] in
/-- The two ends of the space of arrows, read as objects of the infinity-category. -/
theorem endsEval_eq (j : Fin 2) :
    (classifyingSegalSpace.obj T).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op ≫
        (core ((ihom (Δ[0] : SSet.{u})).obj T)).ι ≫
          SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
      (core ((ihom (Δ[1] : SSet.{u})).obj T)).ι ≫ arrowEnd T j := by
  have h : arrowEnd T j = SSet.evalAt T ((SSet.stdSimplex.{u}.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) := by
    refine congrArg (SSet.evalAt T) (SSet.stdSimplex.ext _ _ fun l => ?_)
    fin_cases l
    rfl
  rw [h, ← SSet.pre_app_comp_evalAt]
  rfl

omit [Quasicategory T] in
/-- An edge of a homotopy fibre product over a point between vertices with constant paths
contracts the image of its first component. -/
theorem homMk_eq_id_of_hoPullback_edge {X Z : SSet.{u}} {f : X ⟶ Z} {g : Δ[0] ⟶ Z} (π : Z ⟶ T)
    {c : T _⦋0⦌} (hc : g ≫ π = SSet.const c) {u u' : Δ[0] ⟶ hoPullback f g}
    (hu : u ≫ hoPullback.path f g = g ≫ pathSpace.const Z)
    (hu' : u' ≫ hoPullback.path f g = g ≫ pathSpace.const Z)
    (w : Edge (SSet.yonedaEquiv u) (SSet.yonedaEquiv u')) (l : Edge c c)
    (hl : l.edge = π.app _ (f.app _ ((hoPullback.fst f g).app _ w.edge))) :
    homMk l.toTruncated = 𝟙 _ := by
  refine Eq.trans ?_ (homMk_id (V := (truncation 2).obj T) _)
  let fw : Δ[1] ⟶ hoPullback f g := SSet.yonedaEquiv.symm w.edge
  let Q := MonoidalClosed.uncurry (fw ≫ hoPullback.path f g) ≫ π
  have hQ : ∀ i : Fin 2, lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ Q =
      fw ≫ (hoPullback.path f g ≫ pathSpace.ev Z i) ≫ π := fun i => by
    simp only [Q, pathSpace.ev, MonoidalClosed.uncurry_eq, Category.assoc,
      lift_whiskerLeft_assoc, comp_lift_assoc, SSet.comp_const, Category.comp_id, Category.id_comp]
  have hend : ∀ (i : Fin 2) (v : Δ[0] ⟶ hoPullback f g),
      SSet.stdSimplex.δ i ≫ fw = v → v ≫ hoPullback.path f g = g ≫ pathSpace.const Z →
      lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫ Q = SSet.const c := by
    intro i v hv hp
    have hσ : (SSet.const (stdSimplex.obj₀Equiv.symm i.rev) : Δ[1] ⟶ (Δ[1] : SSet.{u})) =
        stdSimplex.isTerminalObj₀.from _ ≫ SSet.stdSimplex.δ i := by
      have hδ : (SSet.stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
          SSet.const (stdSimplex.obj₀Equiv.symm i.rev) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        refine SSet.stdSimplex.ext _ _ fun q => ?_
        fin_cases i <;> fin_cases q <;> rfl
      rw [hδ, SSet.comp_const]
    rw [hσ, show lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _ ≫ SSet.stdSimplex.δ i) =
      lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫ (Δ[1] ◁ SSet.stdSimplex.δ i) from by simp]
    simp only [Q, Category.assoc]
    rw [← MonoidalClosed.uncurry_natural_left_assoc, reassoc_of% hv, hp,
      MonoidalClosed.uncurry_natural_left, pathSpace.const, MonoidalClosed.uncurry_curry,
      Category.assoc, whiskerLeft_snd_assoc, lift_snd_assoc, hc, SSet.comp_const]
  refine CobordismGeneral.Localisation.homMk_eq_of_square ((β_ _ _).hom ≫ Q) l (Edge.id _)
    ?_ ?_ ?_ ?_
  · rw [lift_braiding_hom_assoc, hQ, ← hoPullback.condition₀, hl]
    simp only [fw, SSet.yonedaEquiv_symm_comp, Category.assoc, Equiv.apply_symm_apply,
      NatTrans.comp_app_apply]
  · rw [lift_braiding_hom_assoc, hQ, ← hoPullback.condition₁, Category.assoc, hc, SSet.comp_const,
      SSet.comp_const, Edge.id_edge]
    exact yonedaEquiv_const_one c
  · rw [lift_braiding_hom_assoc]
    exact hend 1 _ ((SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg SSet.yonedaEquiv.symm w.src_eq).trans (Equiv.symm_apply_apply _ _))) hu
  · rw [lift_braiding_hom_assoc]
    exact hend 0 _ ((SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg SSet.yonedaEquiv.symm w.tgt_eq).trans (Equiv.symm_apply_apply _ _))) hu'

/-- **Arrows in one component of the classifying diagram are homotopic.** -/
theorem homMk_eq_of_π₀_mk_point_eq
    {a b : ((classifyingSegalSpace.obj T).zeroSlice _⦋0⦌) _⦋0⦌}
    {g g' : ((classifyingSegalSpace.obj T).zeroSlice _⦋1⦌) _⦋0⦌}
    (hs : edgeSource (classifyingSegalSpace.obj T).zeroSlice g = a)
    (ht : edgeTarget (classifyingSegalSpace.obj T).zeroSlice g = b)
    (hs' : edgeSource (classifyingSegalSpace.obj T).zeroSlice g' = a)
    (ht' : edgeTarget (classifyingSegalSpace.obj T).zeroSlice g' = b)
    (h : SSet.π₀.mk (mapSpace.point _ g hs ht) = SSet.π₀.mk (mapSpace.point _ g' hs' ht'))
    {m n : T _⦋0⦌} {e e' : Edge m n}
    (he : e.edge = SSet.yonedaEquiv ((homVertexEquiv _ T).symm g.1))
    (he' : e'.edge = SSet.yonedaEquiv ((homVertexEquiv _ T).symm g'.1)) :
    homMk e.toTruncated = homMk e'.toTruncated := by
  let S := (classifyingSegalSpace.obj T).zeroSlice
  let ev₀ := (core ((ihom (Δ[0] : SSet.{u})).obj T)).ι ≫
    SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have k₁ : SSet.KanComplex (S _⦋1⦌) := kanComplex_core_of_innerHorns _
  have k₀ : SSet.KanComplex (S _⦋0⦌) := kanComplex_core_of_innerHorns _
  have := kanComplex_tensor (S _⦋0⦌) (S _⦋0⦌)
  have : SSet.KanComplex (mapSpace S a b) := kanComplex_hoPullback _ _
  obtain ⟨w⟩ := SSet.nonempty_edge_of_π₀_eq h
  let σ := w.map (hoPullback.fst _ _)
  have hg : ∀ (v : (S _⦋1⦌) _⦋0⦌) (hv : edgeSource S v = a) (hv' : edgeTarget S v = b),
      (hoPullback.fst _ _).app (op ⦋0⦌) (mapSpace.point S v hv hv') = v := fun v hv hv' => by
    unfold mapSpace.point
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const v))
  let σ' : Edge g g' := σ.ofEq (hg g hs ht) (hg g' hs' ht')
  let ε := σ'.map (core ((ihom (Δ[1] : SSet.{u})).obj T)).ι
  have hends : ∀ (j : Fin 2) (v : (S _⦋1⦌) _⦋0⦌),
      (arrowEnd T j).app _ v.1 =
        ev₀.app _ ((S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app _ v) := fun j v =>
    (congrArg (fun φ => φ.app (op ⦋0⦌) v) (endsEval_eq j)).symm
  obtain rfl : m = (arrowEnd T 0).app _ g.1 :=
    e.src_eq.symm.trans ((congrArg (T.δ 1) he).trans ((evalAt_edgeSource g).symm.trans
      (hends 0 g).symm))
  obtain rfl : n = (arrowEnd T 1).app _ g.1 :=
    e.tgt_eq.symm.trans ((congrArg (T.δ 0) he).trans ((evalAt_edgeTarget g).symm.trans
      (hends 1 g).symm))
  have hv : ∀ v : (S _⦋1⦌) _⦋0⦌,
      (arrowOf v.1).edge = SSet.yonedaEquiv ((homVertexEquiv _ T).symm v.1) := fun v =>
    (arrowOf_edge v.1).trans
      (congrArg SSet.yonedaEquiv (homVertexEquiv_symm_eq_lift_ev (A := Δ[1]) v.1).symm)
  have hx : (arrowEnd T 0).app _ g'.1 = (arrowEnd T 0).app (op ⦋0⦌) g.1 := by
    rw [hends, hends]
    exact congrArg (ev₀.app (op ⦋0⦌)) (hs'.trans hs.symm)
  have hy : (arrowEnd T 1).app _ g'.1 = (arrowEnd T 1).app (op ⦋0⦌) g.1 := by
    rw [hends, hends]
    exact congrArg (ev₀.app (op ⦋0⦌)) (ht'.trans ht.symm)
  have hpath : ∀ (v : (S _⦋1⦌) _⦋0⦌) (hv : edgeSource S v = a) (hv' : edgeTarget S v = b),
      hoPullback.lift (a := SSet.const v) (b := 𝟙 Δ[0]) (g := lift (SSet.const a) (SSet.const b))
          (f := lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
            (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
          (by subst hv hv'; ext : 1 <;> simp [SSet.const_comp]) ≫ hoPullback.path _ _ =
        lift (SSet.const a) (SSet.const b) ≫ pathSpace.const _ := fun v hv hv' => by
    subst hv hv'
    unfold hoPullback.lift hoPullback.path
    refine (Limits.pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).symm.trans ?_)
    congr 1
  have key : ∀ (j : Fin 2) (c) (pr : (S _⦋0⦌ ⊗ S _⦋0⦌) ⟶ S _⦋0⦌),
      lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫ pr =
        S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op →
      (lift (SSet.const a) (SSet.const b) : Δ[0] ⟶ S _⦋0⦌ ⊗ S _⦋0⦌) ≫ pr = SSet.const c →
      (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app _ g = c →
      ∀ (hh : (arrowEnd T j).app _ g'.1 = (arrowEnd T j).app (op ⦋0⦌) g.1),
        homMk ((ε.map (arrowEnd T j)).ofEq rfl hh).toTruncated = 𝟙 _ := by
    intro j c pr hpr hc hcg hh
    have hc' : (arrowEnd T j).app (op ⦋0⦌) g.1 = ev₀.app _ c := by rw [hends, hcg]
    revert hh
    generalize hl : ε.map (arrowEnd T j) = l
    intro hh
    have h₁ := homMk_eq_id_of_hoPullback_edge (pr ≫ ev₀) (c := ev₀.app _ c)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ev₀) hc).trans (SSet.const_comp _ _)))
      (hpath g hs ht) (hpath g' hs' ht') w
      ((l.ofEq rfl hh).ofEq hc' hc')
      ((congrArg Edge.edge hl.symm).trans ((congrArg (fun φ => φ.app (op ⦋1⦌) σ.edge)
        (endsEval_eq j)).symm.trans (congrArg (fun φ => (φ ≫ ev₀).app (op ⦋1⦌) σ.edge) hpr.symm)))
    clear hl
    revert h₁
    generalize ev₀.app (op ⦋0⦌) c = d at hc' ⊢
    subst hc'
    exact id
  refine homMk_eq_of_square_of_homMk_eq_id (homMk_arrowOf_square ε) hx hy
    (he.trans (hv g).symm) (he'.trans (hv g').symm)
    (key 0 a (fst _ _) (lift_fst _ _) (lift_fst _ _) hs hx)
    (key 1 b (snd _ _) (lift_snd _ _) (lift_snd _ _) ht hy)

end InfinityCat.classifyingSegalSpace

end
