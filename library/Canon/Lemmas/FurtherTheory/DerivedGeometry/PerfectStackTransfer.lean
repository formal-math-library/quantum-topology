import Canon.DerivedGeometry.PerfectStack
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointablePoints
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSquares
import Canon.Lemmas.DerivedGeometry.IndProper.PointwiseEquivalences
import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.DerivedGeometry.PerfectExamples.ZeroStack
import Canon.Lemmas.DerivedGeometry.PerfectStacks.DualisableSheaves
import Canon.Lemmas.DerivedGeometry.PiZeroZero
import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Canon.Lemmas.DerivedGeometry.SmoothPointsAux
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.ConeRestriction
import Canon.Lemmas.InfinityCat.ContractibleCompactlyGenerated
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.Operators.DualisableEquivalence
import Canon.Lemmas.InfinityCat.PathReplacementEquivalence

/-!
# Perfect stacks along equivalences

A prestack equivalent to a perfect stack is a perfect stack: affine diagonals, compact generation
and compact objects pass along equivalences, and so do dualisable and perfect sheaves, pullback
being symmetric monoidal.  The empty stack, whose points are the zero algebras, is a perfect
stack, and a prestack with two separate points over one algebra is not.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 3.

## Main results

* `FurtherTheory.isPerfectStack_iff_of_isEquivalence`: invariance.
* `FurtherTheory.isPerfectStack_zeroLocus`: the empty stack.
* `FurtherTheory.not_isPerfectStack_fibreProduct_twoPoints`: a product that is no perfect stack.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat DerivedGeometry DerivedGeometry.Prestack
open scoped Cardinal

noncomputable section

namespace FurtherTheory

section Affine

variable {W X Y B : SSet.{u}}

/-- An equivalence of infinity-categories is an affine morphism. -/
theorem isAffineMorphism_equivalence {j : X ⟶ Y} (hj : IsEquivalence j) :
    IsAffineMorphism j := by
  obtain ⟨hX, hY, g, -, hg⟩ := id hj
  refine isAffineMorphism_iff_forall_underObjects.2 fun y ↦ ?_
  obtain ⟨i, hi, hiy⟩ := exists_slice_vertex y
  have hτ : leftFibrations (altSlice.forget (SSet.const y : Δ[0] ⟶ Y)) :=
    altSlice.leftFibrations_forget _
  obtain ⟨-, j', -, hj'⟩ := (SSet.leftFibrations.isCoCartesianFibration hτ)
    |>.exists_isEquivalence_lift_of_isPullback (IsPullback.of_hasPullback _ j) hj hg.symm
  rw [← hiy, ← exists_isStronglyInitial_pullback_iff hτ hi]
  exact ⟨_, hj'.isStronglyInitial_app hi⟩

/-- A map is affine when its composite with an equivalence out of its target is. -/
theorem isAffineMorphism_of_comp_equivalence [Quasicategory W] [Quasicategory Y] {f : X ⟶ W}
    {E : W ⟶ Y} (h : IsAffineMorphism (f ≫ E)) (hE : InfinityCat.IsEquivalence E) :
    IsAffineMorphism f := by
  refine isAffineMorphism_iff_forall_underObjects.2 fun w => ?_
  obtain ⟨i, hi, hiw⟩ := exists_slice_vertex (E.app _ w)
  let τ := altSlice.forget (SSet.const (E.app _ w) : Δ[0] ⟶ Y)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have hc : (SSet.const i : Δ[0] ⟶ altSlice (SSet.const (E.app _ w) : Δ[0] ⟶ Y)) ≫ τ =
      SSet.const w ≫ E := by
    rw [SSet.const_comp, SSet.const_comp, hiw]
  let l : (pullback τ E : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (pullback.lift _ _ hc)
  have hl : IsStronglyInitial l := by
    obtain ⟨-, -, G, -, hG⟩ := id hE
    refine ((SSet.leftFibrations.isCoCartesianFibration hτ).exists_isEquivalence_lift_of_isPullback
      (IsPullback.of_hasPullback τ E) hE hG.symm).1.isStronglyInitial_of_app ?_
    rwa [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hlw : (pullback.snd τ E).app _ l = w := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]
  rw [← hlw, ← exists_isStronglyInitial_pullback_iff
    (MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) _ E hτ) hl]
  exact (exists_isStronglyInitial_iff_of_iso (pullbackLeftPullbackSndIso _ E f)).2
    (h.exists_isStronglyInitial_pullback hτ hi)

/-- A left fibration equivalent over the base to one with affine diagonal has affine diagonal. -/
theorem hasAffineDiagonal_of_equivalence [Quasicategory B] {p : W ⟶ B} {q : Y ⟶ B}
    (hp : leftFibrations p) (hq : leftFibrations q) {e : W ⟶ Y} (he : e ≫ q = p)
    (h : InfinityCat.IsEquivalence e) (hY : HasAffineDiagonal q) : HasAffineDiagonal p := by
  have := quasicategory_of_leftFibrations hq
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hp)
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hq)
  refine (hasAffineDiagonal_iff hp).2 ?_
  have hE := isEquivalence_pullback_map (π := p) (π' := q) (p := p) (p' := q) hq hp he h he h
  refine isAffineMorphism_of_comp_equivalence ?_ hE
  rw [show pullback.diagonal p ≫ pullback.map p p q q e e (𝟙 B) (by simp [he]) (by simp [he]) =
    e ≫ pullback.diagonal q by
      refine pullback.hom_ext ?_ ?_ <;>
        simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
          pullback.diagonal_snd, pullback.diagonal_fst_assoc, pullback.diagonal_snd_assoc,
          Category.comp_id]]
  exact (isAffineMorphism_equivalence h).comp ((hasAffineDiagonal_iff hq).1 hY)

/-- A monomorphic left fibration has affine diagonal. -/
theorem hasAffineDiagonal_mono [Quasicategory B] {q : Y ⟶ B} [Mono q] (hq : leftFibrations q) :
    HasAffineDiagonal q := by
  refine (hasAffineDiagonal_iff hq).2 (isAffineMorphism_equivalence ?_)
  have := quasicategory_of_leftFibrations hq
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hq)
  exact isEquivalence_of_isIso_map (pullback.diagonal q)

/-- The edge carried by a point of the fibre product with a vertex `y` starts at `y`. -/
theorem pointFibreProduct_edge_source (f : X ⟶ Y) (y : Y _⦋0⦌)
    (p : (pointFibreProduct f y : SSet.{u}) _⦋0⦌) :
    Y.δ 1 (pointFibreProduct.edge p) = y := by
  have h := congrFun (congrArg (fun r : (Δ[0] ⊗ Δ[0] : SSet.{u}) ⟶ Y ↦
    (r.app (op ⦋0⦌) : _ → _)) p.1.2.2.1)
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
  refine Eq.trans (δ_one_yonedaEquiv _) (Eq.trans ?_ (h.trans (const_app_zero y _)))
  exact congrArg (p.1.2.1.1.app _) (Prod.ext (Prod.ext
    (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))
    (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))) rfl)

/-- The edge carried by a point `x` of the fibre product with a vertex ends at its image. -/
theorem pointFibreProduct_edge_target (f : X ⟶ Y) (y : Y _⦋0⦌)
    (p : (pointFibreProduct f y : SSet.{u}) _⦋0⦌) :
    Y.δ 0 (pointFibreProduct.edge p) = f.app _ p.1.1 := by
  have h := congrFun (congrArg (fun r : (Δ[0] ⊗ Δ[0] : SSet.{u}) ⟶ Y ↦
    (r.app (op ⦋0⦌) : _ → _)) p.1.2.2.2)
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
  refine Eq.trans (δ_zero_yonedaEquiv _) (Eq.trans ?_ (h.trans ?_))
  · exact congrArg (p.1.2.1.1.app _) (Prod.ext (Prod.ext
      (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))
      (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))) rfl)
  · exact ((congrArg (fun r : (Δ[0] : SSet.{u}) ⟶ Y ↦ r.app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)) (InfinityCat.altSlice.snd_eq_const p.1.2)).trans
        (const_app_zero _ _)).trans p.2.symm

/-- With an affine diagonal, two points over one object of the base have maps to a common
point. -/
theorem exists_common_target {q : Y ⟶ B} (hq : HasAffineDiagonal q) (a b : Y _⦋0⦌)
    (hab : q.app _ a = q.app _ b) :
    ∃ z : Y _⦋0⦌, Nonempty (Edge a z) ∧ Nonempty (Edge b z) := by
  obtain ⟨c, -⟩ := hq ⟨(a, b), hab⟩
  have hs := pointFibreProduct_edge_source (diagonal q) ⟨(a, b), hab⟩ c
  have ht := pointFibreProduct_edge_target (diagonal q) ⟨(a, b), hab⟩ c
  exact ⟨c.1.1,
    ⟨Edge.mk (pointFibreProduct.edge c).1.1 (congrArg (fun p ↦ p.1.1) hs)
      (congrArg (fun p ↦ p.1.1) ht)⟩,
    ⟨Edge.mk (pointFibreProduct.edge c).1.2 (congrArg (fun p ↦ p.1.2) hs)
      (congrArg (fun p ↦ p.1.2) ht)⟩⟩

end Affine

variable {k : Type u} [CommRing k]

/-- A pointwise equivalence of prestacks is an equivalence on points. -/
theorem isEquivalence_of_pointwise {W Z : Prestack k} {a : W ⟶ Z}
    (ha : IsPointwiseEquivalence a) : InfinityCat.IsEquivalence (Hom.points a) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations W.property
  have := quasicategory_of_leftFibrations Z.property
  exact (InfinityCat.pathFibreProduct.isEquivalenceOver_of_rlp_monomorphisms_fst_id a.hom
    W.property Z.property ha.rlp_monomorphisms_proj).isEquivalence

/-- An equivalence on points has an inverse map of prestacks, again an equivalence. -/
theorem exists_inverse {W Z : Prestack k} (e : W ⟶ Z)
    (he : InfinityCat.IsEquivalence (Hom.points e)) :
    ∃ g : Z ⟶ W, InfinityCat.IsEquivalence (Hom.points g) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory W.obj.left := quasicategory_of_leftFibrations W.property
  have : Quasicategory Z.obj.left := quasicategory_of_leftFibrations Z.property
  obtain ⟨-, g, hg, h₁, h₂⟩ := he.isEquivalenceOver
    (SSet.leftFibrations.isCoCartesianFibration W.property)
    (SSet.leftFibrations.isCoCartesianFibration Z.property) (Over.w e.hom)
  exact ⟨ObjectProperty.homMk (Over.homMk g hg),
    ⟨inferInstance, inferInstance, Hom.points e, h₂.areNaturallyEquivalent.symm,
      h₁.areNaturallyEquivalent.symm⟩⟩

/-- The comparison of the two fibre products along a composite is an equivalence on points. -/
theorem isEquivalence_pasteFst {A V W X : Prestack k} (u : A ⟶ W) (g : W ⟶ V) (f : X ⟶ V) :
    InfinityCat.IsEquivalence (Hom.points (fibreProduct.pasteFst u g f)) := by
  obtain ⟨Q, p, q, s, hp, hq, hsp, hsq⟩ := InfinityCat.pathFibreProduct.exists_trivialSpan_right
    (fibreProduct.fst (u ≫ g) f).hom (fibreProduct.mapLeft (g := f) u rfl).hom
    (fibreProduct g f).property W.property (fibreProduct.leftFibrations_fst g f)
    (fibreProduct.isPullback_fst_mapLeft u g f)
    (congrArg InducedCategory.Hom.hom (fibreProduct.mapLeft_fst (g := f) u rfl).symm)
  have hQ : SSet.leftFibrations Q.hom := by
    rw [← Over.w p]
    exact leftHornInclusions.rlp.comp_mem _ _
      (fun _ _ i hi => hp i (by
        cases hi; exact MorphismProperty.monomorphisms.infer_property _))
      (fibreProduct (u ≫ g) f).property
  refine isEquivalence_of_pointwise ?_
  rw [show fibreProduct.pasteFst u g f =
      (ObjectProperty.homMk s : _ ⟶ (⟨Q, hQ⟩ : Prestack k)) ≫ ObjectProperty.homMk q from
    ObjectProperty.hom_ext _ hsq.symm]
  exact (Prestack.isPointwiseEquivalence_of_section
    (p := (ObjectProperty.homMk p : (⟨Q, hQ⟩ : Prestack k) ⟶ _))
    (ObjectProperty.hom_ext _ hsp) hp).comp (Prestack.isPointwiseEquivalence_of_rlp hq)

variable [Algebra ℚ k]

/-- A pullback of a perfect sheaf is perfect. -/
theorem isPerfectObject_pullback_map {X Y : Prestack k} (f : X ⟶ Y)
    (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (hx : IsPerfectObject Y x) :
    IsPerfectObject X ((underlyingPullback f).app _ x) := by
  intro z
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (pullback_evaluation_ι f z) (op ⦋0⦌)) x.1
  have hz := hx ((dgPointsMap f).app _ z)
  generalize (evaluation Y ((dgPointsMap f).app _ z) ≫ (DerivedGeometry.Mod _).ι).app _ x.1 = v
    at h hz
  rw [NatTrans.comp_app_apply] at h
  intro a
  have h' : (evaluation X z ≫ (DerivedGeometry.Mod _).ι).app _
      ((Prestack.pullback f).app _ x.1) = v := h
  revert a
  change ∀ a, ((tupleOf ((evaluation X z ≫ (DerivedGeometry.Mod _).ι).app _
    ((Prestack.pullback f).app _ x.1))).obj a).toDGModule.IsPerfect
  rw [h']
  exact hz

/-- A prestack equivalent to a perfect stack is a perfect stack. -/
theorem isPerfectStack_of_isEquivalence {W Z : Prestack k} (e : W ⟶ Z)
    (he : InfinityCat.IsEquivalence (Hom.points e)) (hZ : IsPerfectStack Z) :
    IsPerfectStack W := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := hq.1.1
  have := quasicategory_moduleFamily k
  obtain ⟨g, hg⟩ := exists_inverse e he
  let C (V : Prestack k) : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(QCohTensor V : SSet.{u + 1}), qcohProj V, isSymmetricMonoidal_qcohProj hq V⟩
  have hmap : ∀ {V V' : Prestack k} (f : V ⟶ V') {x : (QCoh V' : SSet.{u + 1}) _⦋0⦌},
      InfinityCat.IsDualisable (qcohProj V') x →
        InfinityCat.IsDualisable (qcohProj V) ((underlyingPullback f).app _ x) := by
    intro V V' f x hx
    have hf := isSymMonFunctor_pullback hq f
    have h := Operators.isDualisable_map (C := C V') (D := C V) hf hx
    have hu : InfinityCat.underlyingMap (pullback f) hf.1 = underlyingPullback f :=
      (cancel_mono (underlying (qcohProj V)).ι).1
        ((underlyingMap_ι _ _).trans (Subcomplex.lift_ι _ _).symm)
    rw [← hu]
    exact h
  have hge := isEquivalence_underlyingPullback_of_isEquivalence g hg
  have hee := isEquivalence_underlyingPullback_of_isEquivalence e he
  obtain ⟨hZ₀, hW₀, G, hFG, hGF⟩ := id hee
  have hG : InfinityCat.IsEquivalence G := ⟨hW₀, hZ₀, underlyingPullback e, hGF.symm, hFG.symm⟩
  have hcd : ∀ x : (QCoh W : SSet.{u + 1}) _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ x →
      InfinityCat.IsDualisable (qcohProj W) x := fun x hx => by
    obtain ⟨i⟩ := hGF.nonempty_iso_hoFunctor
    refine Operators.isDualisable_of_iso (C := C W) ?_
      (hmap e ((hZ.2.2.1 _).1 ((hG.isCardinalCompact_iff ℵ₀ x).2 hx)))
    exact (i.app (Truncated.HomotopyCategory.mk x)).symm
  have hdc : ∀ x : (QCoh W : SSet.{u + 1}) _⦋0⦌, InfinityCat.IsDualisable (qcohProj W) x →
      SSet.IsCardinalCompact.{u} ℵ₀ x := fun x hx =>
    (hge.isCardinalCompact_iff ℵ₀ x).1 ((hZ.2.2.1 _).2 (hmap g hx))
  refine ⟨hasAffineDiagonal_of_equivalence W.property Z.property (Hom.points_proj e) he hZ.1,
    ⟨hW₀, (hG.isPresentableRelativeTo_iff ℵ₀).2 hZ.2.1.2⟩, fun x => ⟨hcd x, hdc x⟩,
    fun x => ⟨isPerfectObject_of_isDualisable W, fun hx => hcd x ?_⟩⟩
  refine (hge.isCardinalCompact_iff ℵ₀ x).1 ((hZ.2.2.1 _).2 ((hZ.2.2.2 _).2 ?_))
  exact isPerfectObject_pullback_map g x hx

/-- **Perfect stacks are invariant under equivalences.** -/
theorem isPerfectStack_iff_of_isEquivalence {W Z : Prestack k} (e : W ⟶ Z)
    (he : InfinityCat.IsEquivalence (Hom.points e)) : IsPerfectStack W ↔ IsPerfectStack Z :=
  ⟨fun h => let ⟨g, hg⟩ := exists_inverse e he; isPerfectStack_of_isEquivalence g hg h,
    isPerfectStack_of_isEquivalence e he⟩

/-- The empty stack, whose points are the zero algebras, is a perfect stack. -/
theorem isPerfectStack_zeroLocus :
    IsPerfectStack (⟨zeroLocus k, leftFibrations_zeroLocus k⟩ : Prestack k) := by
  let Z : Prestack k := ⟨zeroLocus k, leftFibrations_zeroLocus k⟩
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have h := trivialFibrations_toUnit_qcoh_zeroLocus k
  obtain ⟨x, -⟩ := Operators.exists_unitObject
    (⟨(QCohTensor Z : SSet.{u + 1}), qcohProj Z,
      isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z⟩ :
      SymmetricMonoidalInfinityCategory.{u + 1})
  have hd : ∀ z : (QCoh Z : SSet.{u + 1}) _⦋0⦌, InfinityCat.IsDualisable (qcohProj Z) z :=
    InfinityCat.isDualisable_of_contractible ⟨_, qcohProj Z,
      isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z⟩ h
  exact ⟨hasAffineDiagonal_mono (leftFibrations_zeroLocus k),
    InfinityCat.isCompactlyGenerated_of_contractible h x,
    fun z => iff_of_true (InfinityCat.isCardinalCompact_of_contractible h le_rfl z) (hd z),
    fun z => iff_of_true (hd z) (isPerfectObject_of_isDualisable Z (hd z))⟩

omit [Algebra ℚ k] in
/-- The zero algebras form a contractible space: each is strongly initial among them. -/
theorem isStronglyInitial_zeroLocus (z : (zeroLocus k).left _⦋0⦌) :
    InfinityCat.IsStronglyInitial z := by
  intro n σ _
  let i := (InfinityCat.fullSubcomplex (animatedAlgebras k)
    {A | Subsingleton ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1))}).ι
  obtain ⟨τ, hτ⟩ := isStronglyFinal_of_subsingleton_piZero
    (vertex_mem_fullSubcomplex_iff_pred _ _ |>.1
      (σ.app _ (boundaryVertex n (Fin.last (n + 1)))).2) n (σ ≫ i) rfl
  refine ⟨Subcomplex.lift τ ?_, (cancel_mono i).1
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans hτ))⟩
  rintro d _ ⟨x, rfl⟩ v
  rw [← NatTrans.naturality_apply]
  have hv := (σ.app _ ⟨(Δ[n + 1] : SSet.{u + 1}).map v.op x,
    InfinityCat.ConeCylinder.vertex_mem_boundary n _⟩).2
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op ⦋0⦌))
    (⟨(Δ[n + 1] : SSet.{u + 1}).map v.op x, InfinityCat.ConeCylinder.vertex_mem_boundary n _⟩ :
      (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌)
  exact Eq.mpr (congrArg (fun t => t ∈ _) e) (vertex_mem_fullSubcomplex_iff_pred _ _ |>.1 hv)

/-- The affine of an algebra with a map to the empty stack is a perfect stack. -/
theorem isPerfectStack_spec_of_hom {A : (animatedAlgebras k) _⦋0⦌}
    (u : Spec A ⟶ (⟨zeroLocus k, leftFibrations_zeroLocus k⟩ : Prestack k)) :
    IsPerfectStack (Spec A) := by
  have := animatedAlgebras.quasicategory k
  exact (isPerfectStack_iff_of_isEquivalence u
    (SSet.leftFibrations.isEquivalence_of_isStronglyInitial (Spec A).property
      (leftFibrations_zeroLocus k) (Hom.points u) (Hom.points_proj u)
      (AffineOpenPoints.isStronglyInitial_identityPoint A) (isStronglyInitial_zeroLocus _))).2
    isPerfectStack_zeroLocus

/-- The product of two disjoint points with the empty stack is no perfect stack. -/
theorem not_isPerfectStack_fibreProduct_twoPoints :
    ¬ IsPerfectStack (fibreProduct (toPoint (Prestack.twoPoints k))
      (toPoint (⟨zeroLocus k, leftFibrations_zeroLocus k⟩ : Prestack k))) := by
  intro h
  let Z : Prestack k := ⟨zeroLocus k, leftFibrations_zeroLocus k⟩
  obtain ⟨A, hA⟩ := exists_subsingleton_piZero k
  let z : Z.points _⦋0⦌ := ⟨A, (vertex_mem_fullSubcomplex_iff_pred _ _).2 hA⟩
  let s (b : Bool) : Z ⟶ Prestack.twoPoints k :=
    ObjectProperty.homMk (Over.homMk (lift Z.proj
      (SSet.const (⟨b⟩ : ULift.{u + 1} Bool))) (lift_fst _ _))
  let a (b : Bool) : Z ⟶ fibreProduct (toPoint (Prestack.twoPoints k)) (toPoint Z) :=
    fibreProduct.lift (s b) (𝟙 Z) (ObjectProperty.hom_ext _
      (Over.OverMorphism.ext (lift_fst _ _)))
  let p (b : Bool) := (Hom.points (a b)).app (op ⦋0⦌) z
  obtain ⟨c, ⟨e₀⟩, ⟨e₁⟩⟩ := exists_common_target h.1 (p false) (p true)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj (a false)) _) z).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj (a true)) _) z).symm)
  let π := fibreProduct.fst (toPoint (Prestack.twoPoints k)) (toPoint Z)
  have hcomp : ∀ {U V : Prestack k} (f : Z ⟶ U) (g : U ⟶ V) (r : Z ⟶ V), f ≫ g = r →
      (Hom.points g).app _ ((Hom.points f).app _ z) = (Hom.points r).app (op ⦋0⦌) z := by
    rintro U V f g _ rfl
    rfl
  have hπ (b : Bool) : a b ≫ π = s b := fibreProduct.lift_fst _ _ _
  have key := (Prestack.twoPoints.label_eq_of_edge (e₀.map (Hom.points π))).trans
    (Prestack.twoPoints.label_eq_of_edge (e₁.map (Hom.points π))).symm
  rw [hcomp _ _ _ (hπ false), hcomp _ _ _ (hπ true)] at key
  exact Bool.false_ne_true (congrArg ULift.down key)

end FurtherTheory

end
