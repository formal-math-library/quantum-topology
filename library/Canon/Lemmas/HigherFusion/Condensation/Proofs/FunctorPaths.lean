import Canon.HigherFusion.Condensation.Envelope.Proofs.SegalMonads
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Paths between functors

An edge between two functors in the space of functors is a functor into the paths of the target. If
the paths are constant at two objects, the functors induce the same map on the arrows between these.

## Main definitions and results

* `HigherFusion.Condensation.constantPaths`: the constant paths of a target.
* `HigherFusion.Condensation.exists_toPaths_of_edge`: edges of functors as paths.
* `HigherFusion.Condensation.postcomp_eq_of_paths`: functors that are joined by such paths.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge

noncomputable section

namespace HigherFusion.Condensation

section Paths

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}

/-- The constant paths in the levels of an n-uple simplicial space. -/
def constantPaths (Y : NUpleSimplicialSpace.{u} n) : Y ⟶ pathDiagram Y where
  app K := pathSpace.const (Y.obj K)
  naturality _ _ φ := (pathSpace.const_map (Y.map φ)).symm

/-- Both ends of the constant paths are the identity. -/
theorem constantPaths_ev (i : Fin 2) : constantPaths Y ≫ pathDiagram.ev Y i = 𝟙 Y :=
  NatTrans.ext (funext fun K => pathSpace.const_ev (Y.obj K) i)

/-- A homotopy of maps as a map into the paths of the target. -/
def toPaths (C : X ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ Y) : X ⟶ pathDiagram Y where
  app K := MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) (X.obj K)).hom ≫ C.app K)
  naturality K K' φ := by
    change X.map φ ≫ MonoidalClosed.curry _ =
      MonoidalClosed.curry _ ≫ (ihom (Δ[1] : SSet.{u})).map (Y.map φ)
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right,
      BraidedCategory.braiding_naturality_right_assoc, Category.assoc, ← C.naturality φ]
    rfl

/-- The map into the paths is natural in the source. -/
theorem comp_toPaths {D : NUpleSimplicialSpace.{u} n} (r : D ⟶ X)
    (C : X ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ Y) :
    r ≫ toPaths C = toPaths (Functor.whiskerRight r _ ≫ C) := by
  refine NatTrans.ext (funext fun K => ?_)
  change r.app K ≫ MonoidalClosed.curry _ = MonoidalClosed.curry _
  rw [← MonoidalClosed.curry_natural_left, BraidedCategory.braiding_naturality_right_assoc]
  rfl

/-- **Edges of functors.** An edge `c` between strict maps `f` and `f'` in the space of coherent
maps is a map into the paths of the replacement of the target; where `c` is degenerate the paths are
constant. -/
theorem exists_toPaths_of_edge {c : (coherentNat X Y) _⦋1⦌} {f f' : X ⟶ Y}
    (h₁ : (coherentNat X Y).δ 1 c = coherentNat.ofNatTrans f)
    (h₀ : (coherentNat X Y).δ 0 c = coherentNat.ofNatTrans f') :
    ∃ H : X ⟶ pathDiagram (Canon.InjectiveReplacement.obj Y),
      H ≫ pathDiagram.ev _ 0 = f ≫ Canon.InjectiveReplacement.unit Y ∧
      H ≫ pathDiagram.ev _ 1 = f' ≫ Canon.InjectiveReplacement.unit Y ∧
      ∀ {D : NUpleSimplicialSpace.{u} n} (r : D ⟶ X),
        (coherentNat.precomp r Y).app _ c =
          (coherentNat D Y).σ 0 (coherentNat.ofNatTrans (r ≫ f)) →
        r ≫ H = r ≫ f ≫ Canon.InjectiveReplacement.unit Y ≫ constantPaths _ := by
  let C : X ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ Canon.InjectiveReplacement.obj Y :=
    (coherentNatIso X Y).hom.app (op ⦋1⦌) c
  have hend : ∀ (i : Fin 2) (v : Fin 2) (g : X ⟶ Y), i = v.rev →
      (coherentNat X Y).δ i c = coherentNat.ofNatTrans g →
      toPaths C ≫ pathDiagram.ev _ v = g ≫ Canon.InjectiveReplacement.unit Y := by
    intro i v g hi hg
    have e : (Canon.mapSpace X (Canon.InjectiveReplacement.obj Y)).δ i C =
        Canon.mapSpace.ofHom (g ≫ Canon.InjectiveReplacement.unit Y) := by
      rw [← coherentNatIso_ofNatTrans, ← hg]
      exact (SSet.δ_naturality_apply (coherentNatIso X Y).hom i c).symm
    refine NatTrans.ext (funext fun K => ?_)
    have hv : SSet.stdSimplex.isTerminalObj₀.from (X.obj K) ≫ SSet.stdSimplex.δ i =
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) := by
      subst hi
      match v with
      | 0 => exact (congrArg _ SSet.stdSimplex.δ_one_eq_const).trans (SSet.comp_const _ _)
      | 1 => exact (congrArg _ SSet.stdSimplex.δ_zero_eq_const).trans (SSet.comp_const _ _)
    have e' := congrArg (fun φ => lift (𝟙 (X.obj K))
      (SSet.stdSimplex.isTerminalObj₀.from (X.obj K)) ≫ φ.app K) e
    refine (pathSpace.comp_ev _ v).trans (Eq.trans ?_ (e'.trans (lift_fst_assoc _ _ _)))
    rw [toPaths, MonoidalClosed.uncurry_curry]
    change _ = lift (𝟙 (X.obj K)) _ ≫ X.obj K ◁ SSet.stdSimplex.δ i ≫ C.app K
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ C.app K) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp [pathSpace.incl]
    · simp [pathSpace.incl, hv]
  refine ⟨toPaths C, hend 1 0 f rfl h₁, hend 0 1 f' rfl h₀, fun {D} r hr => ?_⟩
  have e : Functor.whiskerRight r _ ≫ C =
      (Canon.mapSpace D (Canon.InjectiveReplacement.obj Y)).σ 0
        (Canon.mapSpace.ofHom ((r ≫ f) ≫ Canon.InjectiveReplacement.unit Y)) := by
    rw [← coherentNatIso_ofNatTrans, ← SSet.σ_naturality_apply, ← hr]
    exact (congrArg (fun t => t.app (op ⦋1⦌) c) (precomp_coherentNatIso r Y)).symm
  rw [comp_toPaths, e]
  refine NatTrans.ext (funext fun K => MonoidalClosed.uncurry_injective ?_)
  have e' : MonoidalClosed.uncurry ((r ≫ f ≫ Canon.InjectiveReplacement.unit Y).app K ≫
      pathSpace.const _) = snd _ _ ≫ (r ≫ f ≫ Canon.InjectiveReplacement.unit Y).app K := by
    rw [pathSpace.const, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      whiskerLeft_snd]
  refine (MonoidalClosed.uncurry_curry _).trans (Eq.trans ?_ e'.symm)
  change (β_ _ _).hom ≫ D.obj K ◁ SSet.stdSimplex.σ 0 ≫ fst _ _ ≫ _ = _
  rw [whiskerLeft_fst_assoc, braiding_hom_fst_assoc, Category.assoc]

end Paths

variable {n : ℕ}

/-- The action of a composite on functors into arrows. -/
theorem mapπ₀_postcomp_comp {X Y Z : NUpleSimplicialSpace.{u} (n + 1)}
    {A : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) (g : Y ⟶ Z) {x y : X.Obj} {x' y' : Y.Obj}
    {x'' y'' : Z.Obj} (hx : objMap f x = x') (hy : objMap f y = y') (hx' : objMap g x' = x'')
    (hy' : objMap g y' = y'') (hx'' : objMap (f ≫ g) x = x'') (hy'' : objMap (f ≫ g) y = y'')
    (c : SSet.π₀ (coherentNat A (X.homSpace x y))) :
    SSet.mapπ₀ (coherentNat.postcomp A (homSpaceMapOfEq (f ≫ g) hx'' hy'')) c =
      SSet.mapπ₀ (coherentNat.postcomp A (homSpaceMapOfEq g hx' hy'))
        (SSet.mapπ₀ (coherentNat.postcomp A (homSpaceMapOfEq f hx hy)) c) := by
  rw [← SSet.mapπ₀_comp_apply, ← coherentNat.postcomp_comp,
    homSpaceMapOfEq_comp f g hx hy hx' hy' hx'' hy'']

/-- A levelwise equivalence induces a bijection on functors into arrows. -/
theorem bijective_postcomp_homSpaceMapOfEq {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    (A : NUpleSimplicialSpace.{u} n) {f : X ⟶ Y} (hf : ∀ M, IsWeakEquivalence (f.app M))
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (kY : ∀ M, SSet.KanComplex (Y.obj M)) {x y : X.Obj}
    {x' y' : Y.Obj} (hx : objMap f x = x') (hy : objMap f y = y') :
    Function.Bijective (SSet.mapπ₀ (coherentNat.postcomp A (homSpaceMapOfEq f hx hy))) :=
  (isWeakEquivalence_postcomp A (isWeakEquivalence_homSpaceMapOfEq_app f hx hy kX kY hf)
    (kanComplex_homSpace_obj kX x y) (kanComplex_homSpace_obj kY x' y')).bijective_mapπ₀

/-- **Two maps joined by paths that are constant at two objects** induce the same map on functors
into the arrows between them. -/
theorem postcomp_eq_of_paths {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    (kY : ∀ M, SSet.KanComplex (Y.obj M)) (H : X ⟶ pathDiagram Y) {f g : X ⟶ Y}
    (hf : H ≫ pathDiagram.ev Y 0 = f) (hg : H ≫ pathDiagram.ev Y 1 = g) {x x' : X.Obj}
    {y y' : Y.Obj} (hx : objMap H x = objMap (constantPaths Y) y)
    (hx' : objMap H x' = objMap (constantPaths Y) y') (h₀ : objMap f x = y) (h₁ : objMap f x' = y')
    (h₀' : objMap g x = y) (h₁' : objMap g x' = y') {A : NUpleSimplicialSpace.{u} n}
    (c : SSet.π₀ (coherentNat A (X.homSpace x x'))) :
    SSet.mapπ₀ (coherentNat.postcomp A (homSpaceMapOfEq f h₀ h₁)) c =
      SSet.mapπ₀ (coherentNat.postcomp A (homSpaceMapOfEq g h₀' h₁')) c := by
  have kP : ∀ M, SSet.KanComplex ((pathDiagram Y).obj M) := fun M =>
    @kanComplex_pathSpace _ (kY M)
  obtain ⟨d, hd⟩ := (bijective_postcomp_homSpaceMapOfEq A (f := constantPaths Y)
    (fun M => isWeakEquivalence_pathSpace_const _) kY kP (x := y) (y := y') rfl rfl).2
      (SSet.mapπ₀ (coherentNat.postcomp A (homSpaceMapOfEq H hx hx')) c)
  have key : ∀ (i : Fin 2) (t : X ⟶ Y) (ht : H ≫ pathDiagram.ev Y i = t) (h : objMap t x = y)
      (h' : objMap t x' = y'),
      SSet.mapπ₀ (coherentNat.postcomp A (homSpaceMapOfEq t h h')) c = d := by
    rintro i _ rfl h h'
    have i₀ : ∀ z, objMap (𝟙 Y) z = z := fun _ => rfl
    have e : ∀ z, objMap (pathDiagram.ev Y i) (objMap (constantPaths Y) z) = z := fun z =>
      congrArg (fun t => objMap t z) (constantPaths_ev i)
    rw [mapπ₀_postcomp_comp H _ hx hx' (e y) (e y'), ← hd,
      ← mapπ₀_postcomp_comp (constantPaths Y) _ rfl rfl (e y) (e y') (e y) (e y'),
      homSpaceMapOfEq_congr (constantPaths_ev i) (e y) (e y') (i₀ y) (i₀ y'),
      homSpaceMapOfEq_id, coherentNat.postcomp_id]
    exact SSet.mapπ₀_id_apply _
  exact (key 0 f hf h₀ h₁).trans (key 1 g hg h₀' h₁').symm

end HigherFusion.Condensation
