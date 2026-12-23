import Canon.LanglandsStatement.SatakeFunctor.CrystalFamily
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.Filtered.LeftLifting
import Canon.Lemmas.LanglandsSpectral.HK.Family.PartTransport

/-!
# The prestack of points over an operation

When a space over operations and animated algebras is a left fibration, its points over a fixed
operation form a prestack, whose dg points are the space of the operation in the family of dg
points.  A map of operations lifts to a map of these prestacks with paths to it, constant in the
algebras, and so to transports of parts on dg points.

## Main definitions and results

* `LanglandsSpectral.operationPrestack`: the prestack.
* `LanglandsSpectral.operationDGPointsIso`: its dg points.
* `LanglandsSpectral.exists_operationPrestackMap`: the maps of operations lift.
* `LanglandsSpectral.exists_partTransport_operationPrestack`: transports of parts.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  (hW : SSet.leftFibrations (lift ω a))

/-- A left fibration lifts homotopies from their start. -/
theorem exists_lift_ι₀ {P X T : SSet.{u + 1}} {q : X ⟶ T} (hq : SSet.leftFibrations q)
    (g : P ⟶ X) (H : P ⊗ (Δ[1] : SSet.{u + 1}) ⟶ T) (h : g ≫ q = ι₀ ≫ H) :
    ∃ L : P ⊗ (Δ[1] : SSet.{u + 1}) ⟶ X, L ≫ q = H ∧ ι₀ ≫ L = g := by
  let i := (⊥ : P.Subcomplex).ι
  have empty : ∀ {Z U : SSet.{u + 1}} (v v' : ((⊥ : P.Subcomplex) : SSet.{u + 1}) ⊗ Z ⟶ U),
      v = v' := fun v v' => by ext d z; exact z.1.2.elim
  have hi : P ◁ (Λ[1, 0] : (Δ[1] : SSet.{u + 1}).Subcomplex).ι = fst _ _ ≫ ι₀ := by
    rw [InfinityCat.horn_one_zero_ι]
    exact InfinityCat.whiskerLeft_const_zero _ _
  obtain ⟨L, hL, -, hv⟩ := hq.exists_lift_unionProd i 0 H (i ▷ _ ≫ fst _ _ ≫ g) (fst _ _ ≫ g)
    (empty _ _) ((Category.assoc _ _ _).trans ((congrArg (fst _ _ ≫ ·) h).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ H) hi.symm)))) (empty _ _)
  refine ⟨L, hL, ?_⟩
  have e := congrArg (lift (𝟙 P) (SSet.const InfinityCat.hornZeroVertex) ≫ ·)
    ((congrArg (· ≫ L) hi.symm).trans hv)
  simp only [Category.assoc, lift_fst_assoc, Category.id_comp] at e
  exact e

/-- A section at a fixed point is the pullback of that point along the projection. -/
theorem isPullback_lift_const {N B : SSet.{u + 1}} (y : N _⦋0⦌) :
    IsPullback (lift (SSet.const y) (𝟙 B)) (stdSimplex.isTerminalObj₀.from B) (fst N B)
      (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ N) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk ?_ (fun s => s.fst ≫ snd _ _)
    (fun s => ?_) (fun s => stdSimplex.isTerminalObj₀.hom_ext _ _) fun s m hm _ => ?_)
  · exact (lift_fst _ _).trans (SSet.comp_const _ _).symm
  · apply CartesianMonoidalCategory.hom_ext
    · erw [Category.assoc, lift_fst, SSet.comp_const, s.condition, SSet.comp_const]
    · erw [Category.assoc, lift_snd, Category.comp_id]
  · erw [← hm, Category.assoc, lift_snd, Category.comp_id]

include hW in
/-- The points over one operation are a left fibration over the algebras. -/
theorem leftFibrations_operationPoints_base (ρ : Operation π) :
    SSet.leftFibrations (operationPoints.base ω a ρ) := by
  have sq : IsPullback (pullback.snd _ _ : operationPoints ω ρ ⟶ W) (operationPoints.base ω a ρ)
      (lift ω a) (lift (SSet.const (nerveEquiv.symm ρ : (nerve (Operation π)) _⦋0⦌))
        (𝟙 (animatedAlgebras k))) := by
    refine IsPullback.of_bot ?_ ?_ (isPullback_lift_const _)
    · rw [lift_fst, stdSimplex.isTerminalObj₀.hom_ext
        (operationPoints.base ω a ρ ≫ stdSimplex.isTerminalObj₀.from _) (pullback.fst _ _)]
      exact (IsPullback.of_hasPullback _ _).flip
    · apply CartesianMonoidalCategory.hom_ext
      · erw [Category.assoc, Category.assoc, lift_fst, lift_fst, ← pullback.condition,
          SSet.comp_const]
      · erw [Category.assoc, lift_snd]
  exact MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hW

variable (ω a) in
/-- The prestack of the points over an operation. -/
def operationPrestack (ρ : Operation π) : Prestack k :=
  ⟨Over.mk (operationPoints.base ω a ρ), leftFibrations_operationPoints_base hW ρ⟩

variable (ω a) in
/-- The point under a dg point over an operation. -/
def operationDGPointsForget (ρ : Operation π) :
    operationPoints (pullback.fst a (toAnimated k) ≫ ω) ρ ⟶ operationPoints ω ρ :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst a (toAnimated k))
    (pullback.condition.trans (Category.assoc _ _ _).symm)

/-- It is the point. -/
@[reassoc]
theorem operationDGPointsForget_snd (ρ : Operation π) :
    operationDGPointsForget ω a ρ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ pullback.fst a (toAnimated k) :=
  pullback.lift_snd _ _ _

/-- The dg points over an operation are the fibre product of its points and the dg algebras. -/
theorem isPullback_operationDGPointsForget (ρ : Operation π) :
    IsPullback (operationDGPointsForget ω a ρ)
      (operationPoints.base (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) ρ)
      (operationPoints.base ω a ρ) (toAnimated k) := by
  refine IsPullback.mk' ?_ (fun Z b c h₁ h₂ => ?_) fun Z b c w => ?_
  · rw [operationPoints.base, operationDGPointsForget_snd_assoc, pullback.condition,
      Category.assoc]
  · refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) (pullback.hom_ext ?_ ?_)
    · simpa [operationDGPointsForget_snd] using h₁ =≫ pullback.snd _ _
    · simpa using h₂
  · refine ⟨pullback.lift (stdSimplex.isTerminalObj₀.from Z)
      (pullback.lift (b ≫ pullback.snd _ _) c ((Category.assoc _ _ _).trans w)) ?_, ?_, ?_⟩
    · rw [pullback.lift_fst_assoc, Category.assoc, ← pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      rw [Category.assoc, operationDGPointsForget_snd]
      exact (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
    · exact (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)

/-- Its dg points, as the space of the operation in the family of dg points. -/
def operationDGPointsIso (ρ : Operation π) :
    ((Prestack.dgPoints (operationPrestack ω a hW ρ)) : SSet.{u + 1}) ≅
      operationPoints (pullback.fst a (toAnimated k) ≫ ω) ρ :=
  (Prestack.isPullback_dgPoints (operationPrestack ω a hW ρ)).isoIsPullback _ _
    (isPullback_operationDGPointsForget ρ)

/-- The point under a dg point of the prestack. -/
@[reassoc]
theorem operationDGPointsIso_hom_forget (ρ : Operation π) :
    (operationDGPointsIso hW ρ).hom ≫ operationDGPointsForget ω a ρ =
      (Prestack.dgPoints (operationPrestack ω a hW ρ)).ι ≫ fst _ _ :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- The identification keeps the dg algebras. -/
@[reassoc]
theorem operationDGPointsIso_hom_base (ρ : Operation π) :
    (operationDGPointsIso hW ρ).hom ≫
        operationPoints.base (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) ρ =
      Prestack.dgPoints.algebra (operationPrestack ω a hW ρ) :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

include hW in
/-- **A map of operations lifts** to a map of the prestacks of their points, with paths to it that
are constant in the algebras. -/
theorem exists_operationPrestackMap {ρ ρ' : Operation π} (f : ρ ⟶ ρ') :
    ∃ (h : operationPrestack ω a hW ρ ⟶ operationPrestack ω a hW ρ')
      (L : operationPoints ω ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ W),
      L ≫ ω = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ∧
        L ≫ a = fst _ _ ≫ operationPoints.base ω a ρ ∧ ι₀ ≫ L = pullback.snd _ _ ∧
          ι₁ ≫ L = Prestack.Hom.points h ≫ pullback.snd _ _ := by
  let P := operationPoints ω ρ
  let e : (Δ[1] : SSet.{u + 1}) ⟶ nerve (Operation π) :=
    SSet.yonedaEquiv.symm (nerve.edgeMk f).edge
  have he₀ : ∀ {Z : SSet.{u + 1}}, (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
      Z ⟶ Δ[1]) ≫ e = SSet.const (nerveEquiv.symm ρ) := by
    intro Z
    rw [SSet.const_comp, yonedaEquiv_symm_app_zero, (nerve.edgeMk f).src_eq]
  have he₁ : ∀ {Z : SSet.{u + 1}}, (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
      Z ⟶ Δ[1]) ≫ e = SSet.const (nerveEquiv.symm ρ') := by
    intro Z
    rw [SSet.const_comp, yonedaEquiv_symm_app_one, (nerve.edgeMk f).tgt_eq]
  let H : P ⊗ (Δ[1] : SSet.{u + 1}) ⟶ nerve (Operation π) ⊗ animatedAlgebras k :=
    lift (snd _ _ ≫ e) (fst _ _ ≫ operationPoints.base ω a ρ)
  obtain ⟨L, hL, h₀⟩ := exists_lift_ι₀ hW (pullback.snd _ ω : P ⟶ W) H (by
    apply CartesianMonoidalCategory.hom_ext
    · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_fst _ _))).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_fst _ _))).symm)
      rw [← pullback.condition, ι₀_snd_assoc, he₀]
      exact SSet.comp_const _ _
    · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_snd _ _))).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_snd _ _))).symm)
      rw [ι₀_fst_assoc])
  have hLω : L ≫ ω = snd _ _ ≫ e := (congrArg (L ≫ ·) (lift_fst ω a)).symm.trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) hL).trans (lift_fst _ _)))
  have hLa : L ≫ a = fst _ _ ≫ operationPoints.base ω a ρ :=
    (congrArg (L ≫ ·) (lift_snd ω a)).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) hL).trans (lift_snd _ _)))
  refine ⟨ObjectProperty.homMk (Over.homMk
    (pullback.lift (stdSimplex.isTerminalObj₀.from P) (ι₁ ≫ L) ?_) ?_), L, hLω, hLa, h₀, ?_⟩
  · erw [Category.assoc, hLω, ι₁_snd_assoc, he₁]
  · refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
    erw [Category.assoc, hLa, ι₁_fst_assoc]
    rfl
  · exact (pullback.lift_snd _ _ _).symm

/-- The maps of prestacks give transports of parts on dg points. -/
theorem exists_partTransport_operationPrestack {n : ℕ} {σ : ComposableArrows O n}
    {x y : SubOperation π σ} (f : x ⟶ y)
    (h : operationPrestack ω a hW ((SubOperation.toOperation σ).obj x) ⟶
      operationPrestack ω a hW ((SubOperation.toOperation σ).obj y))
    (L : operationPoints ω ((SubOperation.toOperation σ).obj x) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ W)
    (hω : L ≫ ω = snd _ _ ≫ partEdge f ≫ nerveMap (SubOperation.toOperation σ))
    (ha : L ≫ a = fst _ _ ≫ operationPoints.base ω a _) (h₀ : ι₀ ≫ L = pullback.snd _ _)
    (h₁ : ι₁ ≫ L = Prestack.Hom.points h ≫ pullback.snd _ _) :
    ∃ T : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) f,
      (operationDGPointsIso hW _).hom ≫ T.target =
        Prestack.dgPointsMap h ≫ (operationDGPointsIso hW _).hom := by
  have hd : Prestack.dgPointsMap h ≫ (Prestack.dgPoints _).ι ≫ fst _ _ =
      (Prestack.dgPoints _).ι ≫ fst _ _ ≫ Prestack.Hom.points h := by
    rw [Prestack.dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst]
  let I := operationDGPointsIso hW ((SubOperation.toOperation σ).obj x)
  let J := operationDGPointsIso hW ((SubOperation.toOperation σ).obj y)
  let F := operationDGPointsForget ω a ((SubOperation.toOperation σ).obj x)
  let path : partSpace (pullback.fst a (toAnimated k) ≫ ω) x ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      pullback a (toAnimated k) :=
    pullback.lift (F ▷ _ ≫ L) (fst _ _ ≫ partSpace.base _ (pullback.snd a (toAnimated k)) x) (by
      rw [Category.assoc, ha, whiskerRight_fst_assoc, Category.assoc]
      refine congrArg (fst _ _ ≫ ·) ?_
      exact (isPullback_operationDGPointsForget _).w)
  refine ⟨⟨I.inv ≫ Prestack.dgPointsMap h ≫ J.hom, path, ?_, pullback.lift_snd _ _ _, ?_, ?_⟩,
    Iso.hom_inv_id_assoc _ _⟩
  · erw [pullback.lift_fst_assoc, Category.assoc, hω, whiskerRight_snd_assoc]
  · apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst]
      refine (show ι₀ ≫ F ▷ _ ≫ L = F ≫ ι₀ ≫ L from rfl).trans ?_
      rw [h₀]
      exact operationDGPointsForget_snd _
    · erw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc]
  · apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst]
      refine (show ι₁ ≫ F ▷ _ ≫ L = F ≫ ι₁ ≫ L from rfl).trans ?_
      rw [h₁]
      simp only [Category.assoc, ← operationDGPointsForget_snd]
      refine (Iso.cancel_iso_hom_left I _ _).1 ?_
      rw [Iso.hom_inv_id_assoc]
      erw [operationDGPointsIso_hom_forget_assoc, operationDGPointsIso_hom_forget_assoc]
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd _ ω)
        ((Category.assoc _ _ _).trans hd.symm))).trans (Category.assoc _ _ _)
    · erw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc]
      refine (Iso.cancel_iso_hom_left I _ _).1 ?_
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      erw [operationDGPointsIso_hom_base hW, operationDGPointsIso_hom_base hW,
        Prestack.dgPointsMap_algebra]

end LanglandsSpectral
