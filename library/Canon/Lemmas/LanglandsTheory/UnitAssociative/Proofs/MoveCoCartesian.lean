import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.MoveTensor
import Canon.Lemmas.LanglandsSpectral.HK.Family.SplitParts

/-!
# Moves of the level that are coCartesian

The move of the level at a point over any algebra, followed by the restriction to the end, is the
coCartesian arrow to the value at the start, followed by the universal map of sheaves and by the
transport of the sheaf at the end.  The restriction is invertible and the transport is coCartesian,
so the move is coCartesian where the universal map is invertible.

## Main results

* `InfinityCat.IsCoCartesianEdge.of_comp_invertible`: cancelling an invertible edge on the right;
* `LanglandsTheory.isCoCartesianEdge_move_of_values`: the move.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry DerivedGeometry.Koszul LanglandsSpectral
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- An edge whose composite with an invertible edge is coCartesian is coCartesian. -/
theorem IsCoCartesianEdge.of_comp_invertible [Quasicategory X] [Quasicategory S]
    (hp : InnerFibration p) {a b c : X _⦋0⦌} {e : SSet.Edge a b} {r : SSet.Edge b c}
    {l : SSet.Edge a c} (h : SSet.Edge.CompStruct e r l) (hr : X.IsInvertibleEdge r.edge)
    (hl : IsCoCartesianEdge p l.edge) : IsCoCartesianEdge p e.edge := by
  have := (isInvertibleEdge_iff_isIso_homMk r).1 hr
  obtain ⟨r', hr'⟩ := TwoCells.exists_homMk_eq (inv (HomotopyCategory.homMk r.toTruncated))
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff l r' e).2 (by
    rw [hr', ← (TwoCells.nonempty_compStruct_iff e r l).1 ⟨h⟩, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id])
  have := IsCoCartesianEdge.long_of_triangle hp t.simplex (t.d₂.symm ▸ hl)
    (t.d₀.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hp r'
      ((isInvertibleEdge_iff_isIso_homMk r').2 (by rw [hr']; infer_instance)))
  rwa [t.d₁] at this

end InfinityCat

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}}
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
  {σ : ComposableArrows O 1} {r : Fin (π.obj (σ.obj 1)).card}
  (F : nerve O ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) = 𝟙 _)

include hc hW in
/-- **The move of an operator at a point of any algebra is coCartesian** if at the dg points over
it the universal map of sheaves is invertible. -/
theorem isCoCartesianEdge_move_of_values
    (hu : IsUniversalValue (isCorrespondenceSection_sectionAt F hF σ) (pushHom r) (𝟙 _))
    (b : (pullback a (toAnimated k)) _⦋0⦌)
    (hb : (pullback.fst a (toAnimated k) ≫ ω).app _ b =
      ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (startPart r)))
    (H : ∀ (m : (Prestack.QCoh (opFibre hlift hfac (startPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
      (n : (Prestack.QCoh (opFibre hlift hfac (endPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
      (d : SSet.Edge m ((Prestack.underlyingPullback
        (ClassicalPrestack.deRhamMap (opTransport hlift hfac r))).app _ n))
      (x : (Prestack.QCohTensor (opFibre hlift hfac (startPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
      (θ : SSet.Edge x m.1),
      x = (sectionsPullback (moduleFamilyProj k) (Hecke.fibreSpaceIso hlift hfac hc hW _).hom
          (Hecke.fibreSpaceIso_hom_base hlift hfac hc hW _)).app _
            (SSet.yonedaEquiv (partValue (startPart r)
              (isCorrespondenceSection_sectionAt F hF σ))) →
      IsCoCartesianEdge (Prestack.qcohProj _) θ.edge →
      (Prestack.qcohProj _).app _ θ.edge =
        ComposableArrows.mk₁ ((SubOperation.toFinPtd σ).map (pushHom r)) →
      (Prestack.sheafPullback (ClassicalPrestack.deRhamMap
        (opTransport hlift hfac r))).IsUniversalArrowTo
        (N := HomotopyCategory.mk n) (HomotopyCategory.homMk d.toTruncated) →
      ∀ {B : {R : CommDGAlgCat.{u} k // IsSemifree R}}
        (v : (Prestack.dgPoints (opFibre hlift hfac (startPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
        (hv : (Prestack.dgPoints.algebra _).app _ v = algebraVertex B),
        fibrePoint hlift hfac hc hW _ v = b →
          (moduleFamily k).IsInvertibleEdge (valueEdgeAt hv d).edge) :
    IsCoCartesianEdge (moduleFamilyProj k) ((sectionAt F hF σ).app _
      (moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r b hb).edge) := by
  let s := sectionAt F hF σ
  have hs := isCorrespondenceSection_sectionAt F hF σ
  obtain ⟨T, hT, hTc⟩ := exists_partTransport_transport_chains hlift @hfac hc hW (pushHom r)
  obtain ⟨v, hvb⟩ := exists_fibrePoint hlift @hfac hc hW _ b hb
  obtain ⟨B, hBv⟩ := exists_algebraVertex_eq ((Prestack.dgPoints.algebra
    (opFibre hlift hfac (startPart r)).deRham).app _ v)
  have hv : (Prestack.dgPoints.algebra _).app _ v = algebraVertex B := hBv.symm
  let z := (Hecke.fibreSpaceIso hlift hfac hc hW _).hom.app _ v
  obtain ⟨hwσ, hTa, hT₁, hw₀⟩ := transportPath_data T z rfl
  let y := (pullback.snd _ (pullback.fst a (toAnimated k) ≫ ω)).app _ (T.target.app _ z)
  let w := T.path.app _ (((partSpace _ (startPart r)).σ 0 z, SSet.yonedaEquiv (𝟙 Δ[1])) :
    (partSpace (pullback.fst a (toAnimated k) ≫ ω) (startPart r) ⊗ Δ[1]) _⦋1⦌)
  have hw₁ : (pullback a (toAnimated k)).δ 1 w = b := hT₁.trans hvb
  have hw : (pullback.snd a (toAnimated k)).app _ w = (DGAlgebra k).σ 0 (algebraVertex B) :=
    hTa.trans (congrArg _ ((algebra_fibrePoint hlift @hfac hc hW _ v).trans hv))
  have hy : (pullback.fst a (toAnimated k) ≫ ω).app _ y =
      ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (endPart r)) :=
    app_snd_partSpace (endPart r) (T.target.app _ z)
  obtain ⟨R, hR, hRw⟩ := exists_edge (endHom r) w
    (hwσ.trans (congrArg ComposableArrows.mk₁ toOperation_endHom.symm))
    (pointOf (raisedPart r) b hb) (pointOf (endPart r) y hy)
    (hw₁.trans (val_pointOf (raisedPart r) b hb).symm)
    (hw₀.trans (val_pointOf (endPart r) y hy).symm)
  obtain ⟨x, m, n, θ, d, g, hx, hn, hg, hθp, hθ, ⟨S⟩, hd⟩ :=
    exists_isUniversalArrowTo_valueEdge hlift @hfac hc hW hs r hu T hT
  obtain ⟨yb, hyy⟩ := exists_fibrePoint hlift @hfac hc hW _ y hy
  obtain ⟨e, -, -, Q, h, E, L, hh, hhw, hE, -, ⟨S₁⟩, ⟨S₂⟩⟩ :=
    exists_pointTriangles hlift @hfac hc hW T hT hTc hv hvb hyy hb hy hw R hRw
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensorObj (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have hp := innerFibration_moduleFamilyProj k
  have := hp
  have : Quasicategory (moduleFamily k : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (moduleFamilyProj k)
  let ev := coCartesianSectionsEval (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (opFibre hlift hfac (startPart r)).deRham ▷ NFin.{u + 1}) v
  -- the arrow to the end at the image of the point
  have hh' : IsCoCartesianEdge (moduleFamilyProj k) (h.map s).edge := by
    have hgh : (g.map ev).edge = (h.map s).edge :=
      (congrArg (ev.app _) hg).trans (evalEdge_valueEdge_eq hs T _
        (Hecke.fibreSpaceIso_hom_base hlift @hfac hc hW _) v h hh hhw)
    have hD := H m n d x θ hx hθ hθp hd v hv hvb
    rw [valueEdgeAt_eq_eval hv d] at hD
    refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k))
      (hgh.symm.trans (S.map ev).d₁.symm)).mpr ?_
    exact IsCoCartesianEdge.long_of_triangle hp (S.map ev).simplex
      ((S.map ev).d₂.symm ▸ isCoCartesianEdge_eval θ hθ v)
      ((S.map ev).d₀.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hp _ hD)
  have hL : IsCoCartesianEdge (moduleFamilyProj k) (L.map s).edge := by
    refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) (S₂.map s).d₁.symm).mpr ?_
    exact IsCoCartesianEdge.long_of_triangle hp (S₂.map s).simplex ((S₂.map s).d₂.symm ▸ hh')
      ((S₂.map s).d₀.symm ▸ hs.2 _ ((congrArg SubOperation.IsLevelEdge hE).mpr rfl))
  -- the restriction is invertible
  refine IsCoCartesianEdge.of_comp_invertible hp (S₁.map s) ?_ hL
  refine IsCoCartesianEdge.isInvertibleEdge_of_base hp (R.map s)
    (hs.2 _ ((congrArg SubOperation.IsLevelEdge hR).mpr rfl)) ?_
  obtain ⟨he, hmap⟩ := toFinPtd_map_of_eq (endHom r) (rfl : (raisedPart r).level = _)
    (rfl : (raisedPart r).last = _)
  have hdeg : ∀ {A A' : FinPtd.{u + 1}} (e' : A = A'),
      ComposableArrows.mk₁ (eqToHom e') = ComposableArrows.mk₁ (𝟙 A) := by
    rintro A _ rfl
    rfl
  have hσ : (nerveMap (SubOperation.toFinPtd σ)).app (op ⦋1⦌) (ComposableArrows.mk₁ (endHom r)) =
      NFin.{u + 1}.σ 0 (ComposableArrows.mk₀ ((SubOperation.toFinPtd σ).obj (raisedPart r))) := by
    refine Eq.trans (b := ComposableArrows.mk₁ ((SubOperation.toFinPtd σ).map (endHom r)))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm) ?_
    exact (congrArg ComposableArrows.mk₁ hmap).trans ((hdeg he).trans (nerve.σ₀_mk₀_eq _).symm)
  have hbase : (moduleFamilyProj k).app _ (R.map s).edge =
      (DGAlgebra k ⊗ NFin.{u + 1}).σ 0 ((algebraVertex B,
        ComposableArrows.mk₀ ((SubOperation.toFinPtd σ).obj (raisedPart r)))) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋1⦌)) R.edge).trans ?_
    exact Prod.ext ((congrArg _ hRw).trans hw) ((congrArg _ hR).trans hσ)
  have hdegenerate : ∀ {A : SSet.{u + 1}} (a : A _⦋0⦌), A.IsInvertibleEdge (A.σ 0 a) :=
    fun _ => ⟨(SSet.Edge.InvStruct.invStructId _).ofEq rfl⟩
  exact hbase ▸ hdegenerate _

end LanglandsTheory

end
