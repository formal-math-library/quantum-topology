import Canon.Lemmas.LanglandsTheory.UnitAssociative.HomologyTensorSquares
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.MoveValues

/-!
# Moves of the level that are tensor products on homology

The move of the level at a point of an operator, followed by the restriction to the end, is on
classes a tensor product on homology followed by the value of the universal map of sheaves and by
the transport of the sheaf at the end.  The restriction and the transport are bijective on classes,
so where the universal map is bijective on classes at the point the move is a tensor product on
homology.

## Main results

* `LanglandsTheory.isHomologyTensor_of_factor`: values that agree up to bijections;
* `LanglandsTheory.isHomologyTensor_move_of_values`: the move.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry DerivedGeometry.Koszul LanglandsSpectral
open SSet.Truncated (HomotopyCategory)

namespace LanglandsTheory

section Modules

variable {k : Type u} [CommRing k]

/-- **A map whose values go to those of a tensor product on homology followed by two maps with
one input is one**, if these and the map comparing the values are bijective on classes. -/
theorem isHomologyTensor_of_factor {A B D K C' : ModuleTuple.{u} k} {G : A ⟶ B} {R : B ⟶ C'}
    {l : Fin C'.index.card} {j : Fin B.index.card} (hR : fibre R.indexHom l = {j})
    {Θ : A ⟶ D} {p : Fin D.index.card} {f : D ⟶ K} {i : Fin K.index.card} {g : K ⟶ C'}
    (hf : fibre f.indexHom i = {p}) (hg : fibre g.indexHom l = {i})
    (hfib : fibre Θ.indexHom p = fibre G.indexHom j) (hΘ : IsHomologyTensor Θ p)
    (hρ : ∀ n, Function.Bijective (unaryClass R l hR n))
    (hfb : ∀ n, Function.Bijective (unaryClass f i hf n))
    (hgb : ∀ n, Function.Bijective (unaryClass g l hg n))
    (hval : ∀ {e : Fin A.index.card → ℤ} (ξ : ∀ c, (A.obj c).homology (e c)),
      (⟨_, unaryClass R l hR _ (classValue G j ξ)⟩ : Σ n, (C'.obj l).homology n) =
        ⟨_, unaryClass g l hg _ (unaryClass f i hf _ (classValue Θ p ξ))⟩) :
    IsHomologyTensor G j := by
  let ρ := fun n => unaryClass R l hR n
  let δ := fun n => (unaryClass g l hg n).comp (unaryClass f i hf n)
  have hδ : ∀ n, Function.Bijective (δ n) := fun n => (hgb n).comp (hfb n)
  let η := fun n => (AddEquiv.ofBijective (δ n) (hδ n)).trans
    (AddEquiv.ofBijective (ρ n) (hρ n)).symm
  have key : ∀ {e : Fin A.index.card → ℤ} (ξ : ∀ c, (A.obj c).homology (e c)),
      (⟨_, classValue G j ξ⟩ : Σ n, (B.obj j).homology n) = ⟨_, η _ (classValue Θ p ξ)⟩ := by
    intro e ξ
    refine Eq.trans ?_ (congrArg (fun s : Σ n, (C'.obj l).homology n =>
      (⟨s.1, (AddEquiv.ofBijective (ρ s.1) (hρ s.1)).symm s.2⟩ : Σ n, (B.obj j).homology n))
      (hval ξ))
    exact congrArg (Sigma.mk _)
      ((AddEquiv.ofBijective (ρ _) (hρ _)).symm_apply_apply (classValue G j ξ)).symm
  refine ⟨fun P hP n => ?_, fun φ => ?_⟩
  · have h : (P n).comap (η n).toAddMonoidHom = ⊤ :=
      hΘ.span (fun m => (P m).comap (η m).toAddMonoidHom) (fun e ξ =>
        (congrArg (fun s : Σ m, (B.obj j).homology m => s.2 ∈ P s.1) (key ξ)).mp (hP e ξ)) n
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨x, rfl⟩ := (η n).surjective y
    exact (SetLike.ext_iff.1 h x).2 trivial
  · obtain ⟨Φ, hΦ⟩ := hΘ.detect φ
    refine ⟨fun n => (Φ n).comp (η n).symm.toAddMonoidHom, fun e ξ => ?_⟩
    refine (congrArg (fun s : Σ m, (B.obj j).homology m => Φ s.1 ((η s.1).symm s.2))
      (key ξ)).trans ?_
    rw [← hfib, ← hΦ e ξ]
    exact congrArg (Φ _) ((η _).symm_apply_apply _)

/-- Being bijective on classes only depends on the edge. -/
theorem bijective_unaryClass_ofEq [Algebra ℚ k] {a b a' b' : (moduleFamily k) _⦋0⦌}
    (R : SSet.Edge a b) (R' : SSet.Edge a' b') (h : R'.edge = R.edge)
    (hR : ∀ {l j} (hj : fibre (levelEdgeMap R).indexHom l = {j}) (n : ℤ),
      Function.Bijective (unaryClass (levelEdgeMap R) l hj n))
    {l : Fin (vertexTuple b').index.card} {j : Fin (vertexTuple a').index.card}
    (hj : fibre (levelEdgeMap R').indexHom l = {j}) (n : ℤ) :
    Function.Bijective (unaryClass (levelEdgeMap R') l hj n) := by
  obtain rfl : a' = a := R'.src_eq.symm.trans ((congrArg _ h).trans R.src_eq)
  obtain rfl : b' = b := R'.tgt_eq.symm.trans ((congrArg _ h).trans R.tgt_eq)
  obtain rfl : R' = R := SSet.Edge.ext h
  exact hR hj n

end Modules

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
  {B : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (F : nerve O ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) = 𝟙 _)

include hc hW in
/-- **The move of an operator at a point is a tensor product on homology** if at the dg points
over it the universal map of sheaves is bijective on classes. -/
theorem isHomologyTensor_move_of_values
    (hu : IsUniversalValue (isCorrespondenceSection_sectionAt F hF σ) (pushHom r) (𝟙 _))
    (hr : ∃ i, positionMap π (σ.map (homOfLE (Fin.zero_le 1))) i = some r)
    (hB : IsFieldAlgebra B) (b y : (pullback a (toAnimated k)) _⦋0⦌)
    (w : (pullback a (toAnimated k)) _⦋1⦌)
    (hw : (pullback.snd a (toAnimated k)).app _ w = (DGAlgebra k).σ 0 (algebraVertex B))
    (hw₁ : (pullback a (toAnimated k)).δ 1 w = b) (hw₀ : (pullback a (toAnimated k)).δ 0 w = y)
    (hwσ : (pullback.fst a (toAnimated k) ≫ ω).app _ w =
      ComposableArrows.mk₁ ((SubOperation.toOperation σ).map (pushHom r)))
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
      ∀ (v : (Prestack.dgPoints (opFibre hlift hfac (startPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
        (hv : (Prestack.dgPoints.algebra _).app _ v = algebraVertex B),
        fibrePoint hlift hfac hc hW _ v = b →
      ∀ {p p₁} (hd : fibre (levelEdgeMap (valueEdgeAt hv d)).indexHom p₁ = {p}) (N : ℤ),
        Function.Bijective (unaryClass (levelEdgeMap (valueEdgeAt hv d)) p₁ hd N))
    (j : Fin _) :
    IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r b hb).map
      (sectionAt F hF σ))) j := by
  have hs := isCorrespondenceSection_sectionAt F hF σ
  have hy : (pullback.fst a (toAnimated k) ≫ ω).app _ y =
      ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (endPart r)) := by
    rw [← hw₀, SSet.δ_naturality_apply, hwσ]
    exact ComposableArrows.ext₀ rfl
  obtain ⟨R, hR, hRw⟩ := exists_edge (endHom r) w
    (hwσ.trans (congrArg ComposableArrows.mk₁ toOperation_endHom.symm))
    (pointOf (raisedPart r) b hb) (pointOf (endPart r) y hy)
    (hw₁.trans (val_pointOf (raisedPart r) b hb).symm)
    (hw₀.trans (val_pointOf (endPart r) y hy).symm)
  obtain ⟨T, hT, hTc⟩ := exists_partTransport_transport_chains hlift @hfac hc hW (pushHom r)
  obtain ⟨x, m, n, θ, d, g, hx, hn, hg, hθp, hθ, ⟨S⟩, hd⟩ :=
    exists_isUniversalArrowTo_valueEdge hlift @hfac hc hW hs r hu T hT
  obtain ⟨v, hvb⟩ := exists_fibrePoint hlift @hfac hc hW _ b hb
  obtain ⟨yb, hyy⟩ := exists_fibrePoint hlift @hfac hc hW _ y hy
  have hv := (algebra_fibrePoint hlift @hfac hc hW _ v).symm.trans
    ((congrArg _ (hvb.trans hw₁.symm)).trans (algebra_of_edge hw 1))
  have hyb := (algebra_fibrePoint hlift @hfac hc hW _ yb).symm.trans
    ((congrArg _ (hyy.trans hw₀.symm)).trans (algebra_of_edge hw 0))
  obtain ⟨-, hyn, ε, hεB, -, Te, hTe, Θ, -, hΘ, key⟩ := exists_moveFactor hlift @hfac hc hW hs
    T hT hTc hn hg hθ S hB hv hyb hvb hyy hb hy hw R hRw
  let R₁ : SSet.Edge ((sectionAt F hF σ).app _ (pointOf (raisedPart r) b hb).point)
      (valueVertexAt hyb n) :=
    SSet.Edge.mk (R.map (sectionAt F hF σ)).edge (R.map _).src_eq
      ((R.map (sectionAt F hF σ)).tgt_eq.trans hyn)
  obtain ⟨p⟩ := nonempty_position hv m
  obtain ⟨i⟩ := nonempty_position hv ((Prestack.underlyingPullback
    (ClassicalPrestack.deRhamMap (opTransport hlift @hfac r))).app _ n)
  obtain ⟨l⟩ := nonempty_position hyb n
  have hTi := fibre_levelEdgeMap_qcohFamily Te hTe i l
  have hDi := fibre_valueEdgeAt hv d p i
  have hl : fibre (levelEdgeMap R₁).indexHom l = {j} :=
    fibre_singleton_ofEq (R.map _) R₁ rfl (fun l j => fibre_restriction_eq hs hb hy R hR l j) l j
  obtain ⟨hfib, hval⟩ := key R₁ rfl hl hTi hDi
  obtain ⟨huniv, hne⟩ := fibre_move_eq_univ hs hb j
  have hβ : (pullback.snd a (toAnimated k)).app _
      ((pullback.snd (nerveMap (SubOperation.toOperation σ))
        (pullback.fst a (toAnimated k) ≫ ω)).app _ R.edge) =
        (DGAlgebra k).σ 0 ((pullback.snd a (toAnimated k)).app _
          (pointOf (raisedPart r) b hb).val) := by
    rw [hRw, hw]
    exact congrArg _ (((congrArg _ ((val_pointOf (raisedPart r) b hb).trans hw₁.symm)).trans
      (algebra_of_edge hw 1)).symm)
  have hR₁ := bijective_unaryClass_ofEq (R.map (sectionAt F hF σ)) R₁ rfl
    (fun hj N => bijective_unaryClass_of_isQuasiIsoAt _ hj
      (isQuasiIsoAt_of_levelEdge hs hR rfl hβ hj) N) hl
  have hDb := H m n d x θ hx hθ hθp hd v hv hvb hDi
  have hTb := fun N => bijective_unaryClass_of_transport ε hεB n Te hTe hTi N
  with_reducible
    exact isHomologyTensor_of_factor hl hDi hTi hfib (hΘ p ((hfib.trans huniv).symm ▸ hne hr))
      hR₁ hDb hTb hval

end LanglandsTheory

end
