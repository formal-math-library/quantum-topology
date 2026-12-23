import Canon.DerivedGeometry.ClosedSupport
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.SliceTriangle
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.DiscreteTargets
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Etale.TensorPrime

/-!
# Joint surjectivity over an affine

A family of points of an affine prestack `Spec A` is a family of maps `A → B i` of animated
algebras.  It is jointly surjective exactly when the spectra of the rings `π₀ (B i)` cover that of
`π₀ A`.

## Main results

* `FurtherNotions.isJointlySurjective_iff_of_isStronglyInitial`: a prestack with an initial point.
* `FurtherNotions.isJointlySurjective_spec_iff`: the affine prestack `Spec A`.
* `FurtherNotions.isJointlySurjective_edgePoint_iff`: for a family of maps out of `A`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry TensorProduct
open SatakeTheory.RankOne.DerivedGeometry

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k]

/-- Restriction of primes along a composite. -/
theorem comap_comap_hom {A B C : CommAlgCat.{u} k} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C}
    (w : f ≫ g = h) (q : PrimeSpectrum C) :
    PrimeSpectrum.comap f.hom.toRingHom (PrimeSpectrum.comap g.hom.toRingHom q) =
      PrimeSpectrum.comap h.hom.toRingHom q := by
  subst w
  rfl

/-- Primes of two algebras over one prime of a third come from one prime of a common algebra. -/
theorem exists_common_prime {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : R ⟶ T)
    (P : PrimeSpectrum S) (Q : PrimeSpectrum T)
    (h : PrimeSpectrum.comap f.hom.toRingHom P = PrimeSpectrum.comap g.hom.toRingHom Q) :
    ∃ (C : CommAlgCat.{u} k) (a : S ⟶ C) (b : T ⟶ C), f ≫ a = g ≫ b ∧
      P ∈ Set.range (PrimeSpectrum.comap a.hom.toRingHom) := by
  let := f.hom.toRingHom.toAlgebra
  let := g.hom.toRingHom.toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun x => (f.hom.commutes x).symm
  have : IsScalarTower k R T := .of_algebraMap_eq fun x => (g.hom.commutes x).symm
  obtain ⟨q, hq, -⟩ := WebsterWilliamson.exists_primeSpectrum_tensorProduct P Q h
  refine ⟨CommAlgCat.of k (S ⊗[R] T), CommAlgCat.ofHom Algebra.TensorProduct.includeLeft,
    CommAlgCat.ofHom (Algebra.TensorProduct.includeRight.restrictScalars k), ?_, q, hq⟩
  ext x
  exact (Algebra.TensorProduct.tmul_one_eq_one_tmul x)

variable {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}

/-- **Joint surjectivity over an initial point.** -/
theorem isJointlySurjective_iff_of_isStronglyInitial (hp : leftFibrations p) {a : P _⦋0⦌}
    (ha : IsStronglyInitial a) {ι : Type (u + 1)} {u : ι → P _⦋0⦌} (e : ∀ i, Edge a (u i)) :
    IsJointlySurjective (animatedAlgebras.piZero k) p u ↔
      ⋃ i, Set.range (PrimeSpectrum.comap
        (pointMap (animatedAlgebras.piZero k) p (e i)).hom.toRingHom) = Set.univ := by
  refine ⟨fun h => Set.eq_univ_of_forall fun r => ?_, fun h y r => ?_⟩
  · obtain ⟨i, z, f, g, q, rfl⟩ := h a r
    obtain ⟨t⟩ := ha.nonempty_compStruct (e i) g f
    exact Set.mem_iUnion.2 ⟨i, _, comap_comap_hom (AffineOpenPoints.pointMap_comp _ p t) q⟩
  · obtain ⟨c⟩ := ha.nonempty_edge y
    obtain ⟨i, q, hq⟩ := Set.mem_iUnion.1 (h ▸ Set.mem_univ (PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) p c).hom.toRingHom r))
    obtain ⟨C, a', b', hab, q', rfl⟩ := exists_common_prime _ _ r q hq.symm
    obtain ⟨z, hz, f, hf⟩ := exists_edge_discretePoint hp y a'
    obtain ⟨d⟩ := ha.nonempty_edge z
    obtain ⟨t⟩ := ha.nonempty_compStruct c f d
    obtain ⟨g, -⟩ := exists_edge_pointMap_eq hp ha
      (Set.mem_of_eq_of_mem hz (ofAlgebraFunctor_mem_discreteAnimatedObjects k _)) (e i) d
      (b' ≫ (DiscretePoint.ringIso ⟨z, C, hz⟩).inv) (by
        rw [← AffineOpenPoints.pointMap_comp _ p t, ← reassoc_of% hab, ← hf, Category.assoc,
          Iso.hom_inv_id, Category.comp_id])
    exact ⟨i, z, f, g, _, comap_comap_hom hf q'⟩

/-- The map of rings of a degenerate edge is an isomorphism. -/
theorem isIso_pointMap_of_edge_eq_id {x y : P _⦋0⦌} (e : Edge x y) (h : e.edge = (Edge.id x).edge) :
    IsIso (pointMap (animatedAlgebras.piZero k) p e) := by
  obtain rfl : x = y := (Edge.id x).tgt_eq.symm.trans ((congrArg (P.δ 0) h).symm.trans e.tgt_eq)
  obtain rfl : e = Edge.id x := Edge.ext h
  rw [pointMap, Edge.map_id]
  exact (congrArg IsIso (nerve.homEquiv_id _)).mpr inferInstance

/-- An edge between two points under an object is compatible with their maps from its ring. -/
theorem pointMap_slicePointEdge_comp {X : SSet.{u + 1}} (π : X ⟶ nerve (CommAlgCat.{u} k))
    {a : X _⦋0⦌} {v v' : (altSlice (SSet.const a : Δ[0] ⟶ X)) _⦋0⦌} (s : Edge v v') :
    pointMap π (𝟙 X) (slicePointEdge v) ≫ pointMap π (altSlice.forget (SSet.const a)) s =
      pointMap π (𝟙 X) (slicePointEdge v') :=
  homEquiv_map_slicePointEdge π s

/-- Whether the spectra of some algebras cover that of an algebra does not change along an
isomorphism. -/
theorem iUnion_range_comap_eq_univ_iff {ι : Type*} {R S : CommAlgCat.{u} k}
    {T : ι → CommAlgCat.{u} k} {m : R ⟶ S} (hm : IsIso m) {f : ∀ i, S ⟶ T i} {g : ∀ i, R ⟶ T i}
    (h : ∀ i, m ≫ f i = g i) :
    ⋃ i, Set.range (PrimeSpectrum.comap (f i).hom.toRingHom) = Set.univ ↔
      ⋃ i, Set.range (PrimeSpectrum.comap (g i).hom.toRingHom) = Set.univ := by
  have hb : Function.Bijective (PrimeSpectrum.comap m.hom.toRingHom) :=
    (PrimeSpectrum.comapEquiv (CommAlgCat.algEquivOfIso (asIso m)).toRingEquiv).symm.bijective
  have h' i : Set.range (PrimeSpectrum.comap (g i).hom.toRingHom) =
      PrimeSpectrum.comap m.hom.toRingHom ''
        Set.range (PrimeSpectrum.comap (f i).hom.toRingHom) := by
    rw [← Set.range_comp, ← h i]
    rfl
  rw [Set.iUnion_congr h', ← Set.image_iUnion, ← Set.image_univ_of_surjective hb.2,
    hb.1.image_injective.eq_iff]

/-- **Maps `A → B i` of animated algebras are a jointly surjective family of points of `Spec A`
exactly when the spectra of the rings `π₀ (B i)` cover that of `π₀ A`.** -/
theorem isJointlySurjective_spec_iff {A : (animatedAlgebras k) _⦋0⦌} {ι : Type (u + 1)}
    (u : ι → (Prestack.Spec A).points _⦋0⦌) :
    IsJointlySurjective (animatedAlgebras.piZero k) (Prestack.Spec A).proj u ↔
      ⋃ i, Set.range (PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) (𝟙 _)
        (slicePointEdge (u i))).hom.toRingHom) = Set.univ := by
  have ha := AffineOpenPoints.isStronglyInitial_identityPoint A
  let e i := (ha.nonempty_edge (u i)).some
  have hm := isIso_pointMap_of_edge_eq_id (p := 𝟙 (animatedAlgebras k))
    (slicePointEdge (Prestack.Spec.identityPoint A)) (SSet.yonedaEquiv_const_one A)
  exact (isJointlySurjective_iff_of_isStronglyInitial (Prestack.Spec A).property ha e).trans
    (iUnion_range_comap_eq_univ_iff hm
      fun i => pointMap_slicePointEdge_comp (animatedAlgebras.piZero k) (e i))

/-- Edges of animated algebras with the same simplex see the same primes. -/
theorem range_comap_pointMap_eq {a b b' : P _⦋0⦌} (e : Edge a b) (e' : Edge a b')
    (h : e.edge = e'.edge) :
    Set.range (PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) p e).hom.toRingHom) =
      Set.range (PrimeSpectrum.comap
        (pointMap (animatedAlgebras.piZero k) p e').hom.toRingHom) := by
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg (P.δ 0) h).trans e'.tgt_eq)
  rw [Edge.ext h]

/-- The same for a family of maps, each as a point of `Spec A`. -/
theorem isJointlySurjective_edgePoint_iff {A : (animatedAlgebras k) _⦋0⦌} {ι : Type (u + 1)}
    {B : ι → (animatedAlgebras k) _⦋0⦌} (e : ∀ i, Edge A (B i)) :
    IsJointlySurjective (animatedAlgebras.piZero k) (Prestack.Spec A).proj
        (fun i => Prestack.Spec.edgePoint (e i)) ↔
      ⋃ i, Set.range (PrimeSpectrum.comap
        (pointMap (animatedAlgebras.piZero k) (𝟙 _) (e i)).hom.toRingHom) = Set.univ := by
  rw [isJointlySurjective_spec_iff]
  exact Iff.of_eq (congrArg (· = Set.univ) (Set.iUnion_congr fun i =>
    range_comap_pointMap_eq (p := 𝟙 _) _ (e i) (SSet.yonedaEquiv_symm_app_id (e i).edge)))

end FurtherNotions
