import Canon.Lemmas.LanglandsSpectral.TORI.DetLineTorus
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.PositionParts
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.PositionSheaf
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Pieces
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusGroup

/-!
# The simple half-twisted crystals for a torus

The affine Grassmannian of a torus has one rational point for each cocharacter, open and closed up
to nilpotent functions.  So a half-twisted crystal that vanishes off the point of a cocharacter and
has rank one there is the simple perverse one of that cocharacter, and the delta crystal at the unit
for the cocharacter zero.  Every cocharacter has such a crystal, and each has one cocharacter alone.

## Main definitions and results

* `LanglandsStatement.IsLineAtPosition`: the crystals of rank one at the point of a cocharacter;
* `LanglandsStatement.exists_isSimpleOfWeightAt`: the simple half-twisted crystals of a torus;
* `LanglandsStatement.exists_isDeltaAtUnit`: the delta crystal at the unit;
* `LanglandsStatement.IsSimpleOfWeightAt.eq_of_injective`: the cocharacter is unique.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet DerivedGeometry ClassicalLanglands
  InfinityCat HopfAlgebra LanglandsTheory SatakeTheory
open DerivedGeometry.ClassicalPrestack (classicalPointAt deRhamMap dmodPullback)

namespace LanglandsStatement

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {x : testScheme (CommAlgCat.of k k) ⟶ X} {l : Λ →+ ℤ}

/-- For a torus every cocharacter is dominant. -/
theorem isDominant_of_injective (hT : Function.Injective P.torus) (l : Λ →+ ℤ) : P.IsDominant l :=
  fun _ hα => ((BorelTorus.roots_eq_empty_of_injective hT).le (P.positiveRoots_subset hα)).elim

/-- No two of them are related by dominance. -/
theorem dominanceLE_iff_of_injective (hT : Function.Injective P.torus) {μ : Λ →+ ℤ} :
    P.DominanceLE μ l ↔ μ = l := by
  rw [BorelTorus.DominanceLE, BorelTorus.positiveCoroots_eq_empty_of_injective hT,
    AddSubmonoid.closure_empty, AddSubmonoid.mem_bot, sub_eq_zero, eq_comm]

/-- So the Schubert varieties are the cells. -/
theorem orbitClosurePoints_eq_of_injective (hT : Function.Injective P.torus) :
    orbitClosurePoints P x l = orbitPoints P x l :=
  Set.ext fun _ => ⟨fun ⟨_, _, hμ, hA⟩ => (dominanceLE_iff_of_injective hT).1 hμ ▸ hA,
    fun hA => ⟨isDominant_of_injective hT l, l, (dominanceLE_iff_of_injective hT).2 rfl, hA⟩⟩

variable [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- A smooth chart lies in one part. -/
theorem exists_positionPart_of_chart (hH : IsReductive k H) (hT : Function.Injective P.torus)
    {d : ℕ} {v : (Prestack.dgPoints (grassmannianGerbeAt (H := H) x).deRham : SSet.{u + 1}) _⦋0⦌}
    (hv : IsSmoothQuasiFiniteChart _ d v) : ∃ b, positionPart P x l b (deRhamPointObject _ v) := by
  have := hv.1.isDomain
  have : IsDomain (deRhamPointObject _ v).obj.obj.point.chain.algebra :=
    (pointAlgebraEquiv _ v).symm.toMulEquiv.isDomain _
  obtain ⟨e, he, h⟩ :=
    exists_idempotents_positionPart (P := P) (l := l) hH hT (deRhamPointObject _ v)
  obtain ⟨i, hi⟩ := he.exists_eq_one
  exact h i _ (𝟙 _) hi

variable {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}

/-- **For a torus the simple crystal of a cocharacter** is that of no other one. -/
theorem IsSimpleOfWeightAt.eq_of_injective (hH : IsReductive k H)
    (hT : Function.Injective P.torus) {m : Λ →+ ℤ} (h : IsSimpleOfWeightAt P M hM x l)
    (h' : IsSimpleOfWeightAt P M hM x m) : m = l := by
  by_contra hne
  obtain ⟨-, -, hl, hn, -⟩ := h
  obtain ⟨-, -, hm, -⟩ := h'
  rw [orbitClosurePoints_eq_of_injective hT] at hl hm
  refine hn fun d v hv _ n => ?_
  obtain ⟨b, hb⟩ := exists_positionPart_of_chart (l := l) hH hT hv
  cases b with
  | false =>
    exact hl d v hv (fun c hc _ => ⟨fun φ => Bool.false_ne_true ((hb.eq_iff φ hc).1 rfl)⟩) n
  | true => exact hm d v hv (fun c hc _ => ⟨fun φ => hne ((hb.eq_iff φ hc).2 rfl)⟩) n

variable (F : FreeRuns.{u, u + 1} k H X)

variable (P x l) in
/-- The crystal vanishes off the position `l`, and its values at free roots there are the
algebra. -/
def IsLineAtPosition
    (N : (Prestack.QCoh (grassmannianGerbeAt (H := H) x).deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∀ (y : (Prestack.dgPoints (grassmannianGerbeAt (H := H) x).deRham : SSet.{u + 1}) _⦋0⦌)
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex R),
    (positionPart P x l false (deRhamPointObject _ y) →
        IsZeroVertex _ ((Prestack.pointValue hy).app _ N)) ∧
      ∀ C, (deRhamPointObject _ y).obj.obj.point = F.rootedOf C →
        positionPart P x l true (deRhamPointObject _ y) →
          Nonempty (stableUnit R ≅ (stableValue hy).obj (stableObj _ N))

variable {F} {N : (Prestack.QCoh (grassmannianGerbeAt (H := H) x).deRham : SSet.{u + 1}) _⦋0⦌}

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- It vanishes at the points of the other positions. -/
theorem IsLineAtPosition.isZeroVertex (h : IsLineAtPosition P x l F N)
    {v : (Prestack.dgPoints (grassmannianGerbeAt (H := H) x).deRham : SSet.{u + 1}) _⦋0⦌}
    (hv : positionPart P x l false (deRhamPointObject _ v)) :
    IsZeroVertex _ ((Prestack.underlyingEvaluation _ v).app _ N) := by
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((Prestack.dgPoints.algebra _).app _ v)
  exact (Prestack.underlyingEvaluation_iff_pointValue hR.symm fun T f =>
    IsZeroVertex T (f.app _ N)).2 ((h v R hR.symm).1 hv)

/-- It is supported in the cell. -/
theorem IsLineAtPosition.isSupportedIn (hH : IsReductive k H) (hT : Function.Injective P.torus)
    (h : IsLineAtPosition P x l F N) :
    IsSupportedIn _ N (pointsOver x (orbitPoints P x l)) := by
  intro d v hv hav n
  obtain ⟨b, hb⟩ := exists_positionPart_of_chart (l := l) hH hT hv
  cases b with
  | false =>
    unfold ValueVanishes
    rw [Prestack.sectionValue_eq_underlyingEvaluation]
    exact homologyVanishes_of_isZeroVertex (h.isZeroVertex hb) n
  | true =>
    have := hv.1.isDomain
    have := hv.1.smooth
    obtain ⟨c, hc, ⟨φ⟩⟩ := exists_rational_hom _ v
    exact ((hav c ((hb.of_hom φ).mem_orbitPoints hH hc) hc).false φ).elim

variable (F) in
/-- There is a dg point over the ground field with free roots at the point of a cocharacter. -/
theorem exists_groundPoint (hH : IsReductive k H) (hT : Function.Injective P.torus) :
    ∃ (w : (Prestack.dgPoints (positionGerbe P x l).deRham : SSet.{u + 1}) _⦋0⦌)
      (_ : (Prestack.dgPoints.algebra _).app _ w = algebraVertex (groundSemifree k))
      (C : ChainPoint.{u, u + 1} X (hopfGroup k H)),
      (classicalPointAt w).obj.obj.obj.point = F.rootedOf C := by
  let R := algebraVertex (groundSemifree k)
  let A := (toAnimated k).app (op ⦋0⦌) R
  let C := ((animatedAlgebras.reducedPiZero k).app _ A : ComposableArrows _ 0).left
  obtain ⟨b₀, hb₀⟩ := LanglandsTheory.Grassmannian.exists_mem_orbitPoints hH P x
    (isDominant_of_injective hT l)
  obtain ⟨⟨e₀⟩, h₀⟩ := hasPosition_iff_shape.1 (mem_pointsOver_orbitPoints.1 hb₀).2
  obtain ⟨b, φ, hφ⟩ := (grassmannianGerbeAt (H := H) x).exists_lift b₀
    (e₀.hom ≫ CommAlgCat.ofHom (Algebra.ofId k C))
  have hb : (grassmannianGerbeAt (H := H) x).p.obj b = C :=
    @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ φ hφ
  let b' : (grassmannianGerbeAt (H := H) x).obj :=
    ⟨⟨freePoint F b.obj.obj, LanglandsTheory.Grassmannian.hasBaseChanges_point hH _⟩, b.property⟩
  have hb' : positionPart P x l true b' := positionPart_of_hasPositionShape hT
    (hasPositionShape_of_chainHom (B := b.obj.obj) φ.hom.hom.hom.chain h₀)
  exact ⟨⟨(⟨(ComposableArrows.mk₀ ⟨b', hb'⟩, A), ComposableArrows.ext₀ hb⟩, R), rfl⟩, rfl, _, rfl⟩

/-- **A half-twisted crystal of rank one at the point of a cocharacter** is the simple one of that
cocharacter. -/
theorem IsLineAtPosition.isSimpleOfWeightAt (hH : IsReductive k H)
    (hT : Function.Injective P.torus) (ht : IsHalfTwisted M)
    (h : IsLineAtPosition P x l F (fibreRestriction M hM x)) : IsSimpleOfWeightAt P M hM x l := by
  have : Coalgebra.IsCocomm k H := LanglandsSpectral.isCocomm_of_injective hT
  have : IsCommMonObj (hopfGroup k H) := inferInstanceAs
    (IsCommMonObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  obtain ⟨w, hw, C, hC⟩ := exists_groundPoint (P := P) (x := x) (l := l) F hH hT
  let Y := grassmannianGerbeAt (H := H) x
  let N := fibreRestriction M hM x
  let ι := Y.restrictPointsι (positionPart P x l true) positionPart.of_hom
  let y := (Prestack.dgPointsMap (deRhamMap ι)).app _ w
  have hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex (groundSemifree k) := hw
  obtain ⟨i⟩ := (h y _ hy).2 C hC (classicalPointAt w).property
  have hk := nonempty_iso_of_ground hw
  have hsimple : IsSimplePerverse (positionGerbe P x l) ((dmodPullback ι).app _ N) :=
    isSimplePerverse_of_coversReduced (coversReduced_positionGerbe F hH hT hk hC) hk hw
      ⟨Iso.refl _⟩ (fun G => mem_perverseCoconnective_iff_of_rationalPoints hw
        (nonempty_iso_positionGerbe hH)) (i ≪≫ eqToIso (congrArg hoObj (pointValue_congr hy hw
          (sectionMap_underlyingPullback_app (deRhamMap ι) N w).symm)))
  refine ⟨isDominant_of_injective hT l, isSimplePerverse_of_pieces (P := positionPart P x l)
    (fun _ => positionPart.of_hom) (fun i j a h₁ h₂ hi hj => ?_) (fun a ha => ?_) hsimple
      fun j hj => ?_, ?_, fun hn => ?_, ht⟩
  · have : _root_.IsReduced a.obj.obj.point.chain.algebra := h₁
    have : Nontrivial a.obj.obj.point.chain.algebra := h₂
    exact eq_of_positionPart hH hT hi hj
  · have : _root_.IsReduced a.obj.obj.point.chain.algebra := ha
    obtain ⟨e, he, h⟩ := exists_idempotents_positionPart (P := P) (l := l) hH hT a
    exact ⟨2, e, he, fun i b φ _ => h i b φ⟩
  · obtain rfl : j = false := by simpa using hj
    exact (Prestack.isZeroVertex_underlyingPullback_iff _ N).2 fun v =>
      h.isZeroVertex (v := (Prestack.dgPointsMap (deRhamMap (Y.restrictPointsι _ _))).app _ v)
        (deRhamPointObject (Y.restrictPoints _ _) v).property
  · rw [orbitClosurePoints_eq_of_injective hT]
    exact h.isSupportedIn hH hT
  · rw [orbitClosurePoints_eq_of_injective hT, Set.sdiff_self] at hn
    exact (valueVanishes_iff_ne_zero hy i 0).1 (hn 0 y (isChart_ground _ hy)
      (fun c ⟨_, hc⟩ _ => hc.elim) 0) rfl

/-- **A crystal of rank one at the point of the cocharacter zero** is the delta crystal at the
unit. -/
theorem IsLineAtPosition.isDeltaAtUnit (hH : IsReductive k H) (hT : Function.Injective P.torus)
    (h : IsLineAtPosition P x 0 F (fibreRestriction M hM x)) : IsDeltaAtUnit P M hM x := by
  obtain ⟨w, hw, C, hC⟩ := exists_groundPoint (P := P) (x := x) (l := 0) F hH hT
  let ι := (grassmannianGerbeAt (H := H) x).restrictPointsι (positionPart P x 0 true)
    positionPart.of_hom
  let y := (Prestack.dgPointsMap (deRhamMap ι)).app _ w
  have hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex (groundSemifree k) := hw
  have hp : positionPart P x 0 true (deRhamPointObject _ y) := (classicalPointAt w).property
  have hk := nonempty_iso_of_ground hy
  have hb := hp.mem_orbitPoints hH hk
  obtain ⟨i⟩ := (h y _ hy).2 C hC hp
  refine ⟨_, hb, hk, fun d v hv hav => h.isSupportedIn hH hT d v hv fun c hc =>
    hav c (LanglandsTheory.Grassmannian.nonempty_iso_of_mem_orbitPoints_zero hH P hb hc),
      fun v hv ⟨j⟩ => ?_⟩
  obtain ⟨e⟩ := nonempty_edge_of_ground hy j.inv
  exact (valueIsLine_ground_iff e hy hv).2 (valueIsLine_of_unit_iso hy i.symm)

variable (l) in
/-- **For a torus some half-twisted sheaf** has rank one at the points of a cocharacter, over every
rational point of the curve. -/
theorem exists_isLineAtPosition (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H) (hT : Function.Injective P.torus) :
    ∃ (F : FreeRuns.{u, u + 1} k H X) (M : (localHeckeSheaves k H X) _⦋0⦌)
      (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))),
      IsHalfTwisted M ∧ ∀ x : testScheme (CommAlgCat.of k k) ⟶ X,
        IsLineAtPosition P x l F (fibreRestriction M hM x) := by
  have : Coalgebra.IsCocomm k H := LanglandsSpectral.isCocomm_of_injective hT
  obtain ⟨F⟩ := FreeRuns.nonempty_torus.{u, u + 1} hH X
  have hr (A : (reducedModification k H X).FullSubcategory) :
      _root_.IsReduced A.obj.chain.algebra := A.property.1
  choose e he using fun A : (reducedModification k H X).FullSubcategory =>
    exists_isPositionFunction P l hH hT A.obj.chain A.property.2
  obtain ⟨M, hM, ht, h⟩ := exists_halfTwisted_of_function F e fun {A B} f =>
    (he A).map_eq hH hT B.property.2 (he B) f.hom.chain
  refine ⟨F, M, hM, ht, fun x y R hy => ?_⟩
  obtain ⟨h₁, h₂⟩ := h x y R hy
  let A : (reducedModification k H X).FullSubcategory :=
    ⟨(deRhamPointObject _ y).obj.obj.point, reducedModification_deRhamPointObject y⟩
  have key {b : Bool} (hb : positionPart P x l b (deRhamPointObject _ y)) :
      e A = if b then 0 else 1 :=
    (he A).map_eq hH hT (C' := A.obj.chain) A.property.2 (isPositionFunction_of_positionPart hH hb)
      (ChainPoint.Hom.id _)
  exact ⟨fun hb => h₁ (by rw [key hb]; exact isUnit_one), fun C hC hb => h₂ C hC (key hb)⟩

variable (l) in
/-- **For a torus every cocharacter has its simple half-twisted crystal**, over every rational point
of the curve. -/
theorem exists_isSimpleOfWeightAt (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H) (hT : Function.Injective P.torus) :
    ∃ (M : (localHeckeSheaves k H X) _⦋0⦌)
      (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))),
      ∀ x : testScheme (CommAlgCat.of k k) ⟶ X, IsSimpleOfWeightAt P M hM x l :=
  have ⟨_, M, hM, ht, h⟩ := exists_isLineAtPosition l X hH hT
  ⟨M, hM, fun x => (h x).isSimpleOfWeightAt hH hT ht⟩

/-- **For a torus some sheaf on the local Hecke spaces** gives at every rational point of the curve
the delta crystal at the unit. -/
theorem exists_isDeltaAtUnit (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (hH : IsReductive k H) (hT : Function.Injective P.torus) :
    ∃ (M : (localHeckeSheaves k H X) _⦋0⦌)
      (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))),
      ∀ x : testScheme (CommAlgCat.of k k) ⟶ X, IsDeltaAtUnit P M hM x :=
  have ⟨_, M, hM, _, h⟩ := exists_isLineAtPosition 0 X hH hT
  ⟨M, hM, fun x => (h x).isDeltaAtUnit hH hT⟩

end LanglandsStatement

end
