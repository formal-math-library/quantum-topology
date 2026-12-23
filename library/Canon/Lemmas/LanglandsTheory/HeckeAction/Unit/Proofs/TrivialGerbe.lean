import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.UpdateMaps
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.ChangedRoots
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.ModifiedChains

/-!
# The gerbe over chains on the curve and the chains with trivial modification

Changing the root at the start of trivial modifications gives a morphism from the gerbe of roots
of the line at the start.  It is full and faithful, its values have trivial modification, and every
chain with trivial modification receives a map from one of them.

See more: Gaitsgory's outline for GL(2), the unit of the spherical category.

## Main results

* `LanglandsTheory.bijective_map_updatedModified`
* `LanglandsTheory.exists_hom_updatedModified`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsSpectral

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

open Hecke ForgetChain

/-- With no acting colour there is one cut. -/
theorem subsingleton_globalCut {ρ : ModuleOperation.{u + 1}}
    (h : ModuleOperation.actingInputs ρ = ∅) : Subsingleton (GlobalCut ρ) :=
  ⟨fun c d => Subtype.ext (GlobalNode.ext ((Set.subset_empty_iff.1 (h ▸ c.1.inputs_subset)).trans
    (Set.subset_empty_iff.1 (h ▸ d.1.inputs_subset)).symm) (c.2.trans d.2.symm))⟩

/-- The colour acts at the last cut. -/
theorem endCut_inputs_ne_empty (n : ℕ) :
    (UnitLocus.endCut (UnitLocus.actingOperation.{u} n)).1.inputs ≠ ∅ :=
  Set.Nonempty.ne_empty ⟨(0 : Fin 1), rfl, rfl⟩

/-- Over one acting colour the cuts are the first and the last. -/
theorem eq_endCut_of_ne_start {n : ℕ} {D : GlobalCut (UnitLocus.actingOperation.{u} n)}
    (h : D ≠ GlobalCut.start _) : D = UnitLocus.endCut _ := by
  rcases Set.eq_empty_or_nonempty D.1.inputs with hi | ⟨a, ha⟩
  · exact absurd (Subtype.ext (GlobalNode.ext hi D.2)) h
  · exact Subtype.ext (GlobalNode.ext (Set.ext fun b => ⟨fun hb => D.1.inputs_subset hb,
      fun _ => Subsingleton.elim (α := Fin 1) a b ▸ ha⟩) D.2)

/-- The last cut lifted along an identification is the last. -/
theorem lift_endCut_eqToHom {ρ σ : ModuleOperation.{u + 1}} (e : ρ = σ) :
    (UnitLocus.endCut σ).lift (eqToHom e) = UnitLocus.endCut ρ := by
  subst e
  exact Subtype.ext (UnitLocus.endCut ρ).1.lift_id

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (L : StackLine (bunStack X (hopfGroup k H))) (n : ℕ)

/-- The morphism of the gerbe of roots of the line at the start. -/
abbrev updatedModified :=
  updatedFunctor (modifiedFunctor L n) (GlobalCut.start (UnitLocus.actingOperation.{u} n))

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The values have trivial modification. -/
theorem hasTrivialModification_updatedModified
    (P : SquareRootPoint (lineAtCut (modifiedFunctor L n)
      (GlobalCut.start (UnitLocus.actingOperation.{u} n)))) :
    UnitLocus.HasTrivialModification ((updatedModified L n).obj P).1.chain :=
  hasTrivialModification_changedGlobalChain (P.point).1.chain
    (idle_of_eq (toForgetOperation_eq P.point))

omit [Algebra.FiniteType k H] in
/-- **The morphism of the gerbe is full and faithful.** -/
theorem bijective_map_updatedModified
    {P Q : SquareRootPoint (lineAtCut (modifiedFunctor L n)
      (GlobalCut.start (UnitLocus.actingOperation.{u} n)))} :
    Function.Bijective ((updatedModified L n).map :
      (P ⟶ Q) → ((updatedModified L n).obj P ⟶ (updatedModified L n).obj Q)) := by
  refine bijective_map_updatedFunctor _ _ fun c u hu => ?_
  let a := P.point
  let b := Q.point
  let E := UnitLocus.endCut (UnitLocus.actingOperation.{u} n)
  have hE : E ≠ GlobalCut.start _ := fun e =>
    endCut_inputs_ne_empty n (congrArg (fun D : GlobalCut _ => D.1.inputs) e)
  have eA := idle_of_eq (toForgetOperation_eq a)
  have eB := idle_of_eq (toForgetOperation_eq b)
  have := subsingleton_globalCut eA
  have := subsingleton_globalCut eB
  let G : GlobalChain.Hom
      (changedGlobalChain a.1.chain (actionReading (toForgetOperation_eq a)))
      (changedGlobalChain b.1.chain (actionReading (toForgetOperation_eq b))) := c.1
  have hG : G.operation = eqToHom ((operation_modified a).trans (operation_modified b).symm) :=
    hom_operation c
  let o : a.1.chain.operation ⟶ b.1.chain.operation := eqToHom (a.2.trans b.2.symm)
  have hl : ∀ j, ModuleOperation.labelMap G.operation j = ModuleOperation.labelMap o j :=
    fun j => Fin.ext ((congrArg (fun f => (ModuleOperation.labelMap f j : ℕ)) hG).trans
      ((labelMap_eqToHom _ j).trans (labelMap_eqToHom (a.2.trans b.2.symm) j).symm))
  have hn := NodeReading.idle_lift eA eB o G.operation hl
  obtain ⟨g, ⟨hgo, hgc, hgr⟩, huniq⟩ := existsUnique_changedMap
    (A := a.1) (B := b.1) (rA := actionReading (toForgetOperation_eq a))
    (rB := actionReading (toForgetOperation_eq b))
    (GlobalNode.ext (Set.subset_empty_iff.1 (eB ▸ (wholeNode _).inputs_subset)).symm rfl)
    (fun c hc => ⟨(GlobalCut.start _).1, GlobalNode.ext
      (Set.subset_empty_iff.1 (eB ▸ c.inputs_subset)).symm hc.symm⟩)
    o G hl hn (cutAt_lift c E) (u E hE) (hu E hE)
  have congrOp : ∀ {f f'} (_ : f = f') (g : a.1.chain ⟶ b.1.chain) (hl hn hl' hn'),
      changedGlobalMap (rA := actionReading (toForgetOperation_eq a))
        (rB := actionReading (toForgetOperation_eq b)) g f hl hn =
      changedGlobalMap g f' hl' hn' := by
    rintro f _ rfl g hl hn hl' hn'
    rfl
  let φ : a ⟶ b := ⟨g, IsHomLift.of_fac' _ _ _ a.2 b.2 (hgo.trans (by simp; rfl))⟩
  have hφ : (forgetCurveRoots L _).map ((modifiedFunctor L n).map φ) = c :=
    Subtype.ext ((congrOp ((modifiedOperation_id a b).trans hG.symm) g.chain _ _ _ _).trans hgc)
  refine ⟨φ, ⟨hφ, fun D hD => ?_⟩, fun φ' hφ' => Subtype.ext (huniq φ'.1 ?_)⟩
  · obtain rfl := eq_endCut_of_ne_start hD
    exact SquareRootPoint.Hom.ext ((rootHom_point _ _).trans
      ((congrArg (cutFunctor _).map hφ).trans (hu _ hD).symm)) (eq_of_heq hgr)
  · refine ⟨hom_operation ((forgetCurveRoots L _).map φ'), ?_, ?_⟩
    · exact ((congrOp ((modifiedOperation_id a b).trans hG.symm) φ'.1.chain _ _ _ _).symm).trans
        (congrArg Subtype.val hφ'.1)
    · exact heq_of_eq (congrArg SquareRootPoint.Hom.root (hφ'.2 E hE))

omit [Algebra.FiniteType k H] in
/-- **Every chain with trivial modification receives a map from a value.** -/
theorem exists_hom_updatedModified
    (b : (rootedCurveFibre L (UnitLocus.actingOperation.{u} n)).obj)
    (hb : UnitLocus.HasTrivialModification b.1.chain) :
    ∃ P, Nonempty ((updatedModified L n).obj P ⟶ b) := by
  let ρ := UnitLocus.actingOperation.{u} n
  obtain ⟨⟨⟨op, alg, pts, T, R, R1, R2⟩, root, inv', sq, sqs⟩, hop⟩ := b
  change op = ρ at hop
  subst hop
  let b : (rootedCurveFibre L ρ).obj :=
    ⟨⟨⟨ρ, alg, pts, T, R, R1, R2⟩, root, inv', sq, sqs⟩, rfl⟩
  let D₀ := GlobalCut.start ρ
  let E := UnitLocus.endCut ρ
  let rp : NodeReading ρ (s := heckeObject n) (t := (HeckeActionOperad.moduleObject (n + 1)).points)
      (v := (HeckeActionOperad.moduleObject (n + 1)).scalars) (projectionMap n) :=
    NodeReading.allActed ρ (projectionMap n)
  let z : (rootedCurveFibre L (projectionOperation.{u} n)).obj := ⟨changedChain b.1 rp, rfl⟩
  let Z := (forgetCurveRoots L ρ).obj ((modifiedFunctor L n).obj z)
  let B := (forgetCurveRoots L ρ).obj b
  have hmk : ∀ {s t : HeckeActionOperad.{u + 1}} {h h' : s ⟶ t},
      (⟨s, t, h⟩ : ModuleOperation.{u + 1}) = ⟨s, t, h'⟩ → h = h' := by
    rintro s t h h' e
    cases e
    rfl
  have he : actionHom (toForgetOperation_eq z) = b.1.chain.operation.hom :=
    hmk (operation_modified z)
  have hagree : ∀ c : GlobalCut ρ, UnitLocus.CutsAgree b.1.chain (le_wholeNode c.1)
      (le_wholeNode E.1) E.2 := fun c => by
    by_cases h : c = D₀
    · subst h
      exact hb
    · obtain rfl := eq_endCut_of_ne_start h
      refine ⟨{ hom := (b.1.chain.restrict le_rfl).hom
                isPullback := GlobalChain.isPullback_of_eq ?_
                  (b.1.chain.restrict le_rfl).isPullback
                act_hom := (b.1.chain.restrict le_rfl).act_hom }, b.1.chain.restrict_trans _ _⟩
      exact graphsComplement.hom_ext ((GlobalNode.domainHom_ι pts _ _ _ _).trans
        (GlobalNode.domainHom_ι pts _ _ _ _).symm)
  obtain ⟨ψ, hψo, hψm, hψ⟩ := exists_hom_changed_allActed b.1
    (sA := heckeObject n) (tA := (HeckeActionOperad.moduleObject (n + 1)).points)
    (vA := (HeckeActionOperad.moduleObject (n + 1)).scalars) (projectionMap n)
    (actionReading (toForgetOperation_eq z)) he hagree
  let φ : Z ⟶ B := ⟨ψ, IsHomLift.of_fac' _ _ _ (operation_modified z) rfl
    (hψo.trans (by simp))⟩
  have : IsIso ((curveFibre X (hopfGroup k H) ρ).p.map φ) := by
    change IsIso ψ.map
    rw [hψm]
    exact ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩
  have := (curveFibre X (hopfGroup k H) ρ).isStronglyCocartesian φ
  have : IsIso φ := Functor.IsStronglyCocartesian.isIso_of_base_isIso
    (curveFibre X (hopfGroup k H) ρ).p ((curveFibre X (hopfGroup k H) ρ).p.map φ) φ
  obtain ⟨N, hN, sq₀, hs, m, hm⟩ := exists_squareRootPoint_push (ownRoots b D₀).point
    ((cutFunctor D₀).map (inv φ))
  let S : RootAt L ((bundleFunctor (modifiedFunctor L n) D₀).obj z) := ⟨N, hN, sq₀, hs⟩
  have v : ∀ D, D ≠ D₀ → ∃ v : (ownRoots b D).point ⟶
      (ownRoots ((modifiedFunctor L n).obj z) D).point,
        v.point = (cutFunctor D).map (inv φ) := fun D hD => by
    obtain rfl := eq_endCut_of_ne_start hD
    have hb' : cutAt B E = E := lift_endCut_eqToHom rfl
    have hz : cutAt Z E = UnitLocus.endCut Z.1.operation :=
      lift_endCut_eqToHom (operation_modified z)
    have hact : ∀ {s t : HeckeActionOperad.{u + 1}} {h h' : s ⟶ t}, h = h' →
        ModuleOperation.actingInputs (⟨s, t, h⟩ : ModuleOperation.{u + 1}) =
          ModuleOperation.actingInputs (⟨s, t, h'⟩ : ModuleOperation.{u + 1}) := by
      rintro s t h _ rfl
      rfl
    have hin : (cutAt Z E).1.inputs = ModuleOperation.actingInputs ρ :=
      (congrArg (fun D : GlobalCut Z.1.operation => D.1.inputs) hz).trans
        (hact he)
    obtain ⟨v, hv⟩ := hψ (cutAt Z E) (cutAt B E) hin hb'
      (congrArg Subtype.val (cutAt_lift φ E)).le
    refine ⟨v, ?_⟩
    have : IsIso ((cutFunctor E).map φ) := Functor.map_isIso (cutFunctor E).toFunctor φ
    refine (cancel_mono ((cutFunctor E).map φ)).1 (hv.trans
      (((cutFunctor E).map_comp (inv φ) φ).symm.trans ((congrArg (cutFunctor E).map
        (IsIso.inv_hom_id φ)).trans ((cutFunctor E).map_id B))).symm)
  choose v hv using v
  let P := lowerPoint (modifiedFunctor L n) D₀ z S
  have key : ∀ R : RootAt L ((bundleFunctor (modifiedFunctor L n) D₀).obj z), R = S →
      ∃ m' : (ownRoots b D₀).point ⟶ R.point, m'.point = (cutFunctor D₀).map (inv φ) := by
    rintro _ rfl
    exact ⟨m, hm⟩
  obtain ⟨m', hm'⟩ := key (newRoot (modifiedFunctor L n) D₀ P)
    (newRoot_lowerPoint (modifiedFunctor L n) D₀ z S)
  obtain ⟨χ, hχ⟩ := exists_hom_updatedFunctor (modifiedFunctor L n) D₀ b P (inv φ) m' hm' v hv
  have : IsIso ((rootedCurveFibre L ρ).p.map χ) := by
    change IsIso ((curveFibre X (hopfGroup k H) ρ).p.map ((forgetCurveRoots L ρ).map χ))
    rw [hχ]
    infer_instance
  have := (rootedCurveFibre L ρ).isStronglyCocartesian χ
  have : IsIso χ := Functor.IsStronglyCocartesian.isIso_of_base_isIso
    (rootedCurveFibre L ρ).p ((rootedCurveFibre L ρ).p.map χ) χ
  exact ⟨P, ⟨inv χ⟩⟩

end LanglandsTheory

end
