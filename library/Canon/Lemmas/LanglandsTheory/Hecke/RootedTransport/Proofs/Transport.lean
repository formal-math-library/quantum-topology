import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.AdjointableTransfer
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RootsFinite

/-!
# Transports of chains with roots are universally left adjointable

If the slices of transport of chains along a map of operations have universally left adjointable
de Rham maps, then so has transport of chains with roots: on slices it is that of chains preceded
by forgetting square roots of finitely many lines, which is finite on points with given roots.

## Main results

* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_sliceMap`;
* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_rootedTransport`.
-/

noncomputable section

universe u

open CategoryTheory SSet AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry InfinityCat
open scoped TensorProduct

namespace LanglandsTheory.Hecke

/-- Universal left adjointability passes to the slices of a morphism. -/
theorem isUniversallyLeftAdjointable_sliceMap {k : Type u} [CommRing k] [Algebra ℚ k]
    [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
    {W V : ClassicalPrestack k} (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory)
    (hF : Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap F)) (v : V.obj) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap (sliceMap F v)) := by
  let s := ClassicalPrestack.elementsProj V (coyoneda.obj (Opposite.op v))
  have hs := ClassicalPrestack.leftFibrations_pointsMap_elementsProj V
    (coyoneda.obj (Opposite.op v))
  have hsq : IsPullback
      (Prestack.Hom.points (ClassicalPrestack.deRhamMap (ClassicalPrestack.elementsProj W
        (F.toFunctor ⋙ coyoneda.obj (Opposite.op v)))))
      (Prestack.Hom.points (ClassicalPrestack.deRhamMap (sliceMap F v)))
      (Prestack.Hom.points (ClassicalPrestack.deRhamMap F))
      (Prestack.Hom.points (ClassicalPrestack.deRhamMap s)) :=
    ClassicalPrestack.isPullback_points_deRhamMap (isPullback_pointsMap_sliceMap F v).flip
      (deRhamMap_sliceMap_comp F v).symm
  refine (hF.baseChange (ClassicalPrestack.deRhamMap s)).of_square
    (isPointwiseEquivalence_lift_right (ClassicalPrestack.leftFibrations_points_deRhamMap s hs) hsq
      (deRhamMap_sliceMap_comp F v).symm)
    (Prestack.isPointwiseEquivalence_id _) ?_
  rw [Prestack.fibreProduct.lift_snd, Category.comp_id]

/-- A family of roots with its lines renamed. -/
def RootFamily.reindex {k : Type u} [CommRing k] {W X : ClassicalPrestack k}
    {Φ : W.toBasedCategory ⥤ᵇ X.toBasedCategory} {ι ι' : Type*} {L : ι → StackLine X}
    (P : RootFamily Φ L) (e : ι' → ι) : RootFamily Φ fun i => L (e i) where
  root i w := P.root (e i) w
  map i := P.map (e i)
  map_smul i := P.map_smul (e i)
  map_square i := P.map_square (e i)
  map_id i := P.map_id (e i)
  map_comp i := P.map_comp (e i)

/-- Finiteness at roots passes to renamed lines. -/
theorem RootFamily.isFiniteAt_reindex {k : Type u} [CommRing k] {W X : ClassicalPrestack k}
    {Φ : W.toBasedCategory ⥤ᵇ X.toBasedCategory} {ι ι' : Type*} {L : ι → StackLine X}
    {P : RootFamily Φ L} (e : ι' ≃ ι) {y : X.obj}
    (h : ∀ Q : ∀ i, RootAt (L i) y, P.IsFiniteAt y Q) (Q : ∀ i, RootAt (L (e i)) y) :
    (P.reindex e).IsFiniteAt y Q := by
  obtain ⟨Q', rfl⟩ : ∃ Q' : ∀ i, RootAt (L i) y, (fun i => Q' (e i)) = Q :=
    ⟨Equiv.piCongrLeft _ e Q, funext fun i => Equiv.piCongrLeft_apply_apply _ _ _ i⟩
  obtain ⟨w, g, ν, hν, hg, huniv⟩ := h Q'
  refine ⟨w, g, fun i => ν (e i), fun i => hν (e i), hg, fun w' hw' g' ν' hν' => ?_⟩
  obtain ⟨ν'', rfl⟩ : ∃ ν'' : ∀ i, (Q' i).point ⟶ (P.root i w').point, (fun i => ν'' (e i)) = ν' :=
    ⟨Equiv.piCongrLeft (fun i => (Q' i).point ⟶ (P.root i w').point) e ν',
      funext fun i => Equiv.piCongrLeft_apply_apply _ _ _ i⟩
  obtain ⟨χ, ⟨hχ, hroot⟩, hu⟩ := huniv w' hw' g' ν'' (e.surjective.forall.2 hν')
  exact ⟨χ, ⟨hχ, fun i => hroot (e i)⟩,
    fun χ' h' => hu χ' ⟨h'.1, e.surjective.forall.2 h'.2⟩⟩

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hinv : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
  (hmul : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ m : A.RunDet D₁ ⊗[A.algebra] A.RunDet D₂ →ₗ[A.algebra] A.RunDet D₃,
      Function.Bijective m ∧ ∀ x₁ x₂ x₃, A.IsRunComposite h x₁ x₂ x₃ ↔ x₃ = m (x₁ ⊗ₜ x₂))
  (hcomp : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {x₁ x₂ x₃ y₁ y₂ y₃},
    ChainPoint.IsRunPushed f h₁ x₁ y₁ → ChainPoint.IsRunPushed f h₂ x₂ y₂ →
      ChainPoint.IsRunPushed f h₃ x₃ y₃ → A.IsRunComposite h x₁ x₂ x₃ →
        B.IsRunComposite h' y₁ y₂ y₃)
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ)
  (hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g)
  {ρ σ : FactorisationOperation.{u + 1}} (f : ρ ⟶ σ)

omit [CharZero k] in
/-- The slice of the transport with roots is that of chains after forgetting roots, over the
points of the algebra. -/
theorem sliceMap_comp_sliceToPoints (v : RootedFibre k H X σ) :
    (sliceMap (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v).comp
        (sliceToPoints (V := operationFibre (RootedChainPoint.toBase k H X) hR hR' σ) v) =
      ((sliceForget hR hR' hC hC' f v).comp
        (sliceMap (operationTransport (chainBase k H X) hC hC' f) (forgetObj v))).comp
          (sliceToPoints (V := operationFibre (chainBase k H X) hC hC' σ) (forgetObj v)) := by
  refine ClassicalPrestack.ext_of_valueAt fun z => ?_
  refine (ClassicalPrestack.valueAt_comp _ _ z).trans
    (Eq.trans ?_ (ClassicalPrestack.valueAt_comp _ _ z).symm)
  refine (congrArg _ (valueAt_sliceToPoints
      (V := operationFibre (RootedChainPoint.toBase k H X) hR hR' σ) v _)).trans
    (Eq.trans ?_ (congrArg _ (valueAt_sliceToPoints
      (V := operationFibre (chainBase k H X) hC hC' σ) (forgetObj v) _)).symm)
  have hiso := (exists_forgetTransportIso hR hC hC' f z.1).choose_spec.2
  have e : ∀ {A B C D : CommAlgCat.{u} k} (m : A ⟶ B) (i : B ⟶ C) {p : B = D} {q : C = D}
      {r : B = C}, i = eqToHom r → m ≫ eqToHom p = (m ≫ i) ≫ eqToHom q := by
    intro A B C D m i p q r hi
    subst p r hi
    simp
  change (ChainPoint.Hom.map (RootedChainPoint.Hom.chain z.2.1) ≫ eqToHom _ :
      v.1.chain.algebra ⟶ _) =
    (ChainPoint.Hom.map (RootedChainPoint.Hom.chain z.2.1) ≫
      ChainPoint.Hom.map (forgetTransportIso hR hC hC' f z.1).hom.1) ≫ eqToHom _
  exact e (r := (transportObj_snd (RootedChainPoint.toBase k H X) hR f z.1).symm.trans
    (transportObj_snd (chainBase k H X) hC f (forgetObj z.1))) _ _ (congrArg Prod.snd hiso)

include hinv hpush hmul hcomp in
/-- **Transport of chains with roots is universally left adjointable** when the slices of that of
chains are and points descend: of chains with roots over the target, and of those slices. -/
theorem isUniversallyLeftAdjointable_rootedTransport
    (hσ : ∀ x : RootedFibre k H X σ, IsReduced x.1.chain.algebra →
      ∃ v : RootedFibre k H X σ, Nonempty (v ⟶ x) ∧
        Algebra.FiniteType k v.1.chain.algebra ∧ IsReduced v.1.chain.algebra)
    (hS : ∀ v : RootedFibre k H X σ, Algebra.FiniteType k v.1.chain.algebra →
      IsReduced v.1.chain.algebra →
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
        (sliceMap (operationTransport (chainBase k H X) hC hC' f) (forgetObj v))))
    (hP : ∀ v : RootedFibre k H X σ, Algebra.FiniteType k v.1.chain.algebra →
      IsReduced v.1.chain.algebra →
      ∀ x : (sliceTotal (operationTransport (chainBase k H X) hC hC' f) (forgetObj v)).obj,
        IsReduced x.1.1.algebra →
        ∃ y : (sliceTotal (operationTransport (chainBase k H X) hC hC' f) (forgetObj v)).obj,
          Nonempty (y ⟶ x) ∧ Algebra.FiniteType k y.1.1.algebra ∧ IsReduced y.1.1.algebra) :
    Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap
        (operationTransport (RootedChainPoint.toBase k H X) hR hR' f)) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  refine isUniversallyLeftAdjointable_deRhamMap_of_slices _ fun x hx => ?_
  obtain ⟨v, hvx, hv, hv'⟩ := hσ x hx
  refine ⟨v, hvx, ?_⟩
  have := finite_rootSet ρ
  let e : Fin (Nat.card (RootSet ρ)) ≃ RootSet ρ := (Finite.equivFin _).symm
  have hΦ : Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (sliceForget hR hR' hC hC' f v)) :=
    isUniversallyLeftAdjointable_deRhamMap_of_rootFamily
      ((sliceRoots hinv hpush hR hR' hC hC' f v).reindex e)
      (fun y hy => hP v hv hv' y hy) fun y _ _ =>
        RootFamily.isFiniteAt_reindex e
          (isFiniteAt_sliceRoots hinv hpush hR hR' hC hC' f hmul hcomp v y)
  have hq := isUniversallyLeftAdjointable_of_isPointwiseEquivalence
    (isPointwiseEquivalence_deRhamMap_sliceToPoints
      (V := operationFibre (chainBase k H X) hC hC' σ) (forgetObj v))
  have H₁ := Prestack.IsUniversallyLeftAdjointable.comp
    (fun _ _ => hΦ.isLeftAdjointableAt_field _) (hS v hv hv')
  have H₂ := Prestack.IsUniversallyLeftAdjointable.comp
    (fun _ _ => H₁.isLeftAdjointableAt_field _) hq
  refine H₂.of_square (Prestack.isPointwiseEquivalence_id _)
    (isPointwiseEquivalence_deRhamMap_sliceToPoints
      (V := operationFibre (RootedChainPoint.toBase k H X) hR hR' σ) v) ?_
  rw [Category.id_comp, ← deRhamMap_comp, ← deRhamMap_comp]
  exact ((congrArg ClassicalPrestack.deRhamMap
    (sliceMap_comp_sliceToPoints hR hR' hC hC' f v)).symm.trans (deRhamMap_comp _ _))

end LanglandsTheory.Hecke
