import Canon.LanglandsStatement.SatakeFunctor.RepresentationFamily
import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Canon.Lemmas.DerivedGeometry.DG.ZeroFamily
import Canon.Lemmas.DerivedGeometry.ZeroSheafNegated
import Canon.Lemmas.LanglandsStatement.GrassmannianValueFixtures

/-!
# The zero map to the half-twisted crystals

The zero modules over every chain of operators are sheaves on the local Hecke spaces, negated by
every loop, so sending every family of representations to zero is a map to the half-twisted
crystals over the operators.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat AlgebraicGeometry

namespace LanglandsStatement.ZeroSatakeFixtures

open GrassmannianValueFixtures

variable {k : Type u} [Field k] [CharZero k]

/-- Negation of a tuple of zero modules is the identity. -/
theorem negHom_zeroTupleAt (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (I : FinPtd.{u + 1}) :
    (zeroTupleAt R I).negHom = 𝟙 (show (moduleTuples k).Obj from zeroTupleAt R I) :=
  Subtype.ext (NatTrans.ext (funext fun _ => hom_zeroTupleAt_ext rfl rfl))

/-- Negation of a value of the zero section is the degenerate edge. -/
theorem negEdge_zeroTuples (b : (DGAlgebra k ⊗ NFin.{u + 1}) _⦋0⦌) :
    SemifreeTuple.negEdge (((zeroTuples k).app _ b).obj ⟨⟨0⟩⟩) =
      (moduleFamily k).σ 0 ((zeroTuples k).app _ b) := by
  rw [Prestack.moduleFamily_vertex_eq ((zeroTuples k).app _ b)]
  refine Eq.trans ?_ (NatTrans.naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj)
    (SimplexCategory.σ (0 : Fin 1)).op _)
  refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app _) ?_
  refine Eq.trans ?_ (nerve.σ₀_mk₀_eq _).symm
  exact congrArg ComposableArrows.mk₁ (negHom_zeroTupleAt _ _)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

variable (H X) in
/-- The zero sheaves on the local Hecke spaces, over every chain of operators. -/
def zeroHeckeSheaves : nerve FactorisationOperad.{u + 1} ⟶ localHeckeSheaves k H X :=
  zeroFamily (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X) (pullback.snd _ _)

variable (H X) in
/-- They lie over the operators. -/
theorem zeroHeckeSheaves_proj :
    zeroHeckeSheaves H X ≫ sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) = 𝟙 _ :=
  zeroFamily_proj _ _

/-- The zero sheaves are half-twisted. -/
theorem isHalfTwisted_zero (σ : ComposableArrows FactorisationOperad.{u + 1} 0) :
    IsHalfTwisted ((zeroHeckeSheaves H X).app (op ⦋0⦌) σ) := by
  intro e he he'
  let ω := pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X
  let b := partPoints.base ω (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) σ
  let P := partPoints ω σ
  obtain ⟨-, hR, -⟩ := he'
  have hb : b.app _ e = (DGAlgebra k ⊗ NFin.{u + 1}).σ 0 (b.app _ (P.δ 1 e)) := by
    refine Prod.ext ?_ ?_
    · refine hR.trans ?_
      refine congrArg ((DGAlgebra k).σ 0) ?_
      exact (NatTrans.naturality_apply (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω ≫
        pullback.snd _ _) (SimplexCategory.δ 1).op e).symm
    · refine (congrArg ((nerveMap (SubOperation.toFinPtd σ)).app _) he).trans ?_
      refine (NatTrans.naturality_apply (nerveMap (SubOperation.toFinPtd σ))
        (SimplexCategory.σ 0).op _).trans ?_
      refine congrArg ((NFin.{u + 1}).σ 0) (congrArg ((nerveMap _).app _) ?_)
      exact (NatTrans.naturality_apply (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω)
        (SimplexCategory.δ 1).op e).symm
  let v := (zeroTuples k).app _ (b.app _ (P.δ 1 e))
  have hm : (b ≫ zeroTuples k).app _ e = (moduleFamily k).σ 0 v :=
    (congrArg ((zeroTuples k).app _) hb).trans
      (NatTrans.naturality_apply (zeroTuples k) (SimplexCategory.σ 0).op _)
  refine ⟨(moduleFamily k).σ 0 ((moduleFamily k).σ 0 v), ?_, ?_, ?_, ?_⟩
  · refine (DerivedGeometry.Mod _).map _ ((DerivedGeometry.Mod _).map _ ?_)
    refine (vertex_mem_fibre_iff _ _ _).2 ?_
    exact congrArg Prod.fst (ConcreteCategory.congr_hom (NatTrans.congr_app (zeroTuples_proj k) _)
      (b.app _ (P.δ 1 e)))
  · refine (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans ?_
    exact (congrArg _ (SSet.δ_comp_σ_succ_apply 0 _)).trans hm.symm
  · exact (SSet.δ_comp_σ_succ_apply 0 _).trans (negEdge_zeroTuples _).symm
  · exact SSet.δ_comp_σ_self_apply 0 _

/-- Over a vertex the zero sheaf is the sheaf of the zero modules. -/
theorem zeroHeckeSheaves_vertex (σ : ComposableArrows FactorisationOperad.{u + 1} 0) :
    (zeroHeckeSheaves H X).app (op ⦋0⦌) σ = sectionObject H X (zeroModules k) σ := by
  refine CorrespondenceSimplex.ext _ _ _ rfl ((?_ : _ = _).trans (Category.id_comp _).symm)
  change partPoints.base _ _ σ ≫ zeroTuples k =
    pullback.snd _ _ ≫ pullback.snd _ _ ≫ (zeroModules k).map
  have h₂ : nerveMap (SubOperation.toFinPtd (π := FactorisationOperad.toFinPtd) σ) =
      (SSet.const (NFin.pt.{u + 1} 1) : _ ⟶ NFin.{u + 1}) := by
    rw [toFinPtd_vertex]
    rfl
  have hz : lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) ≫ zeroTuples k =
      (zeroModules k).map := by
    ext d S
    refine EnrichedFunctor.ext _ (fun i => rfl) fun i j => ?_
    refine (Category.comp_id _).trans ?_
    ext d' p
    refine Subtype.ext (Functor.functorHom_ext fun n θ => hom_zeroTupleAt_ext ?_ ?_)
    · rfl
    · rfl
  rw [partPoints.base, h₂, SSet.comp_const, ← hz, comp_lift_assoc, comp_lift_assoc,
    Category.comp_id, SSet.comp_const, SSet.comp_const]

variable (H X) in
/-- The map of families that sends everything to zero. -/
def zeroSatakeMap (BG : Prestack k) :
    representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (representationFamily.proj X BG ≫ zeroHeckeSheaves H X) (by
    rintro d _ ⟨x, rfl⟩ v
    change ((representationFamily.proj X BG ≫ zeroHeckeSheaves H X).app d ≫
      (localHeckeSheaves k H X).map v.op) x ∈ {y | IsHalfTwisted y}
    rw [← NatTrans.naturality]
    exact isHalfTwisted_zero _)

variable (H X) in
/-- It lies over the operators. -/
theorem zeroSatakeMap_proj (BG : Prestack k) :
    zeroSatakeMap H X BG ≫ automorphicFamily.proj k H X = representationFamily.proj X BG := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (SSet.Subcomplex.lift_ι _ _)).trans ?_
  rw [Category.assoc]
  exact (congrArg (_ ≫ ·) (zeroHeckeSheaves_proj H X)).trans (Category.comp_id _)

/-- Its values are the sheaves of the zero modules. -/
theorem zeroSatakeMap_vertex (BG : Prestack k) (F : (representationFamily X BG) _⦋0⦌) :
    (zeroSatakeMap H X BG ≫ (automorphicFamily k H X).ι).app _ F =
      sectionObject H X (zeroModules k) F.1 :=
  zeroHeckeSheaves_vertex _

end LanglandsStatement.ZeroSatakeFixtures

end
