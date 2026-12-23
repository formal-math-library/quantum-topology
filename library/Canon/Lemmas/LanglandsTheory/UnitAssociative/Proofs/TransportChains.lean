import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsPullback
import Canon.Lemmas.LanglandsTheory.Hecke.FibreSpaces
import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.Cylinder

/-!
# Transports of parts with known chains

Let a category be cofibred in groupoids over operations and algebras and let its chains give the
points over animated algebras.  Transport of objects gives transports of parts whose paths at a dg
point of a fibre have as chain the map to the chosen image of the object under the point.

## Main results

* `LanglandsTheory.exists_partTransport_transport_chains`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral
open LanglandsTheory.Hecke (fibreSpaceIso)

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {q : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), q.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (q ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (q ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))

/-- The point over an operation under a dg point of its fibre. -/
theorem fibreSpaceIso_hom_forget (ρ : Operation π) :
    (fibreSpaceIso hlift hfac hc hW ρ).hom ≫ operationDGPointsForget ω a ρ =
      (Prestack.dgPoints (operationFibre q hlift hfac ρ).deRham).ι ≫ fst _ _ ≫
        Prestack.Hom.points (operationFibreIso hlift hfac hc hW ρ).hom := by
  have h : Prestack.dgPointsMap (operationFibreIso hlift hfac hc hW ρ).hom ≫
      (Prestack.dgPoints _).ι ≫ fst _ _ =
        (Prestack.dgPoints _).ι ≫ fst _ _ ≫
          Prestack.Hom.points (operationFibreIso hlift hfac hc hW ρ).hom := by
    rw [Prestack.dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (operationDGPointsIso_hom_forget hW ρ)).trans h)

include hc hW in
/-- **Transports of parts with known chains**: the path at a dg point has as chain the map to the
chosen image. -/
theorem exists_partTransport_transport_chains {n : ℕ} {σ : ComposableArrows O n}
    {x y : SubOperation π σ} (f : x ⟶ y) :
    ∃ T : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) f,
      (fibreSpaceIso hlift hfac hc hW _).hom ≫ T.target =
          Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
              (operationTransport q hlift hfac ((SubOperation.toOperation σ).map f))) ≫
            (fibreSpaceIso hlift hfac hc hW _).hom ∧
      ∀ v : (Prestack.dgPoints
          (operationFibre q hlift hfac ((SubOperation.toOperation σ).obj x)).deRham :
            SSet.{u + 1}) _⦋0⦌,
        c.app _ ((pullback.fst a (toAnimated k)).app _ (T.path.app _
            ((partSpace (pullback.fst a (toAnimated k) ≫ ω) x).σ 0
                ((fibreSpaceIso hlift hfac hc hW _).hom.app _ v),
              SSet.yonedaEquiv (𝟙 Δ[1])))) =
          ComposableArrows.mk₁ (transportHom q hlift ((SubOperation.toOperation σ).map f)
            (ClassicalPrestack.classicalPointAt v)) := by
  obtain ⟨L, hω, ha, h₀, h₁, hLc⟩ := Hecke.exists_transportPath hlift hfac hc hW
    ((SubOperation.toOperation σ).map f)
  let i := fibreSpaceIso hlift hfac hc hW ((SubOperation.toOperation σ).obj x)
  let j := fibreSpaceIso hlift hfac hc hW ((SubOperation.toOperation σ).obj y)
  let F := operationDGPointsForget ω a ((SubOperation.toOperation σ).obj x)
  let φ := ClassicalPrestack.deRhamMap
    (operationTransport q hlift hfac ((SubOperation.toOperation σ).map f))
  let path : partSpace (pullback.fst a (toAnimated k) ≫ ω) x ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      pullback a (toAnimated k) :=
    pullback.lift (F ▷ _ ≫ L) (fst _ _ ≫ partSpace.base _ (pullback.snd a (toAnimated k)) x) (by
      rw [Category.assoc, ha, whiskerRight_fst_assoc, Category.assoc]
      exact congrArg (fst _ _ ≫ ·) (isPullback_operationDGPointsForget _).w)
  refine ⟨⟨i.inv ≫ Prestack.dgPointsMap φ ≫ j.hom, path, ?_, pullback.lift_snd _ _ _, ?_, ?_⟩,
    Iso.hom_inv_id_assoc i _, fun v => ?_⟩
  · erw [pullback.lift_fst_assoc, Category.assoc, hω,
      ← Hecke.partEdge_toOperation f, whiskerRight_snd_assoc]
  · refine pullback.hom_ext ?_ ?_
    · erw [Category.assoc, pullback.lift_fst]
      refine (show ι₀ ≫ F ▷ _ ≫ L = F ≫ ι₀ ≫ L from rfl).trans ?_
      rw [h₀]
      exact operationDGPointsForget_snd _
    · erw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc]
  · refine pullback.hom_ext ?_ ?_
    · erw [Category.assoc, pullback.lift_fst]
      refine (show ι₁ ≫ F ▷ _ ≫ L = F ≫ ι₁ ≫ L from rfl).trans ?_
      rw [h₁]
      have hd : Prestack.dgPointsMap φ ≫ (Prestack.dgPoints _).ι ≫ fst _ _ =
          (Prestack.dgPoints _).ι ≫ fst _ _ ≫ Prestack.Hom.points φ := by
        rw [Prestack.dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst]
      have hm : Prestack.Hom.points
            (operationFibreIso hlift hfac hc hW ((SubOperation.toOperation σ).obj x)).hom ≫
          Prestack.Hom.points (Hecke.transportPoints hlift hfac hc hW
            ((SubOperation.toOperation σ).map f)) =
          Prestack.Hom.points φ ≫ Prestack.Hom.points
            (operationFibreIso hlift hfac hc hW ((SubOperation.toOperation σ).obj y)).hom :=
        congrArg (fun m => Prestack.Hom.points m) (Iso.hom_inv_id_assoc _ _)
      have hsq : i.hom ≫ F ≫ Prestack.Hom.points (Hecke.transportPoints hlift hfac hc hW
          ((SubOperation.toOperation σ).map f)) =
          Prestack.dgPointsMap φ ≫ j.hom ≫ operationDGPointsForget ω a _ :=
        ((reassoc_of% fibreSpaceIso_hom_forget hlift hfac hc hW _) _).trans
          ((congrArg (fun m => (Prestack.dgPoints _).ι ≫ fst _ _ ≫ m) hm).trans
            (((reassoc_of% hd) _).symm.trans
              (congrArg (_ ≫ ·) (fibreSpaceIso_hom_forget hlift hfac hc hW _).symm)))
      refine (Iso.cancel_iso_hom_left i _ _).1 ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd _ ω)
        ((Category.assoc _ _ _).symm.trans hsq))).trans ?_
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      exact congrArg (fun m => Prestack.dgPointsMap φ ≫ j.hom ≫ m) (operationDGPointsForget_snd _)
    · erw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc]
      refine (Iso.cancel_iso_hom_left i _ _).1 ?_
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      erw [Hecke.fibreSpaceIso_hom_base, Hecke.fibreSpaceIso_hom_base,
        Prestack.dgPointsMap_algebra]
  · let e := operationFibreIso hlift hfac hc hW ((SubOperation.toOperation σ).obj x)
    let z := F.app _ (i.hom.app _ v)
    have hz : z = (Prestack.Hom.points e.hom).app _ ((fst _ _ :
        (operationFibre q hlift hfac ((SubOperation.toOperation σ).obj x)).deRham.points ⊗
          DGAlgebra k ⟶ _).app _ v.1) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (fibreSpaceIso_hom_forget hlift hfac hc hW _) (op ⦋0⦌)) v
    have hP : (pullback.fst a (toAnimated k)).app _ (path.app _
        ((partSpace (pullback.fst a (toAnimated k) ≫ ω) x).σ 0 (i.hom.app _ v),
          SSet.yonedaEquiv (𝟙 Δ[1]))) =
        L.app _ ((operationPoints ω _).σ 0 z, Hecke.verticalEdge) := by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
        path ≫ pullback.fst a (toAnimated k) = F ▷ _ ≫ L) (op ⦋1⦌)) _).trans ?_
      refine congrArg (L.app _) (Prod.ext (SSet.σ_naturality_apply F 0 _) ?_)
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
    refine (congrArg (c.app _) hP).trans
      (Hecke.transportPath_vertical hlift hfac hc hW _ hLc z ?_)
    refine (congrArg (fun t => (ClassicalPrestack.deRhamPoints _).app _
      ((Prestack.Hom.points e.inv).app _ t)) hz).trans ?_
    refine (congrArg ((ClassicalPrestack.deRhamPoints _).app _)
      (congrArg (fun m => (Prestack.Hom.points m).app (op ⦋0⦌) _) e.hom_inv_id)).trans ?_
    exact (nerveEquiv.symm_apply_apply _).symm

end LanglandsTheory

end
