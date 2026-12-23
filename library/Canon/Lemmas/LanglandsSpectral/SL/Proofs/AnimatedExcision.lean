import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.EtaleLift.ToAnimatedPiZero
import Canon.Lemmas.DerivedGeometry.MappingPrestack.DescentTransfer
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.NilpotentExcision

/-!
# Excision over animated algebras

Over animated algebras, as over dg algebras, restriction of maps into an affine to the union of
two parts of an affine cut out by elements with nilpotent product is a trivial fibration: the
affine is pulled back along the equivalence of dg algebras with animated algebras, which keeps the
rings and the parts.

## Main results

* `LanglandsSpectral.restricts_ι_of_isNilpotent_mul_animated`: the excision.
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization DerivedGeometry
open SSet (leftFibrations)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- A natural identification of the algebras of two bases passes to what lies over both. -/
theorem exists_natural_pointRing_iso {B B' S : SSet.{u + 1}} {F : B' ⟶ B}
    (π : B ⟶ nerve (CommAlgCat.{u} k)) (π' : B' ⟶ nerve (CommAlgCat.{u} k))
    (θ : ∀ x, pointRing π' (𝟙 B') x ≅ pointRing π (𝟙 B) (F.app _ x))
    (hθ : ∀ {x y : B' _⦋0⦌} (e : SSet.Edge x y),
      nerve.homEquiv (e.map π') ≫ (θ y).hom = (θ x).hom ≫ nerve.homEquiv (e.map (F ≫ π)))
    (v : S ⟶ B') {g : S ⟶ B} (w : v ≫ F = g) :
    ∃ φ : ∀ x, pointRing π' v x ≅ pointRing π g x, ∀ {x y : S _⦋0⦌} (e : SSet.Edge x y),
      pointMap π' v e ≫ (φ y).hom = (φ x).hom ≫ pointMap π g e := by
  subst w
  exact ⟨fun x => θ (v.app _ x), fun e => hθ (e.map v)⟩

variable [Algebra ℚ k]

/-- **Excision over animated algebras**, when restriction to a part cut out by one element is
affine over dg algebras. -/
theorem restricts_ι_of_isNilpotent_mul_animated
    (hD : ∀ (K : SSet.{u + 1}) (v : K ⟶ (DGAlgebra k : SSet.{u + 1})), leftFibrations v →
      ∀ x : K _⦋0⦌, IsStronglyInitial x → ∀ (a : pointRing (dgAlgebraPiZero k) v x)
      (P : Set (K _⦋0⦌)), (∀ y z, SSet.Edge y z → y ∈ P → z ∈ P) →
      (∀ (y : K _⦋0⦌) (e : SSet.Edge x y),
        y ∈ P ↔ IsNilpotent ((pointMap (dgAlgebraPiZero k) v e).hom a)) →
      ∀ W : Over K, leftFibrations W.hom → (∃ w : W.left _⦋0⦌, IsStronglyInitial w) →
        IsAffineMorphism (precomp (partInclusion (fullSubcomplex K P)) W).left)
    (S : SSet.{u + 1}) (q : S ⟶ animatedAlgebras k) (hq : leftFibrations q) (x : S _⦋0⦌)
    (hx : IsStronglyInitial x) (a b : pointRing (animatedAlgebras.piZero k) q x)
    (hab : IsNilpotent (a * b)) (P Q : Set (S _⦋0⦌))
    (hP : ∀ y z, SSet.Edge y z → y ∈ P → z ∈ P) (hQ : ∀ y z, SSet.Edge y z → y ∈ Q → z ∈ Q)
    (hPa : ∀ (y : S _⦋0⦌) (e : SSet.Edge x y),
      y ∈ P ↔ IsNilpotent ((pointMap (animatedAlgebras.piZero k) q e).hom a))
    (hQb : ∀ (y : S _⦋0⦌) (e : SSet.Edge x y),
      y ∈ Q ↔ IsNilpotent ((pointMap (animatedAlgebras.piZero k) q e).hom b))
    (W : Over S) (hW : leftFibrations W.hom) (hw : ∃ w : W.left _⦋0⦌, IsStronglyInitial w) :
    Restricts (partInclusion (fullSubcomplex S (P ∪ Q))) W := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have := hq.innerFibration
  have : SSet.Quasicategory S := SSet.quasicategory_of_innerFibration q
  have hT := isEquivalence_toAnimated k
  obtain ⟨-, -, G, -, hG⟩ := id hT
  have hfst := ((isCoCartesianFibration_of_leftFibrations hq
    ).exists_isEquivalence_lift_of_isPullback
      (IsPullback.of_hasPullback q (toAnimated k)) hT hG.symm).1
  let S' := pullback q (toAnimated k)
  let fst' : S' ⟶ S := pullback.fst q (toAnimated k)
  let v : S' ⟶ (DGAlgebra k : SSet.{u + 1}) := pullback.snd q (toAnimated k)
  have hv : leftFibrations v := MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _) hq
  obtain ⟨x', hx'⟩ := exists_isStronglyInitial_pullback_of_isEquivalence hT hq hx
  obtain ⟨φ, hφ⟩ := exists_natural_pointRing_iso (animatedAlgebras.piZero k) (dgAlgebraPiZero k)
    toAnimatedPiZeroIso (fun e => naturalOnEdges_toAnimatedPiZeroIso e)
    v (g := fst' ≫ q) pullback.condition.symm
  obtain ⟨ε⟩ := hx.nonempty_edge (fst'.app _ x')
  let m : pointRing (animatedAlgebras.piZero k) q x ⟶ pointRing (dgAlgebraPiZero k) v x' :=
    pointMap (animatedAlgebras.piZero k) q ε ≫ (φ x').inv
  have cut : ∀ (c : pointRing (animatedAlgebras.piZero k) q x) (R : Set (S _⦋0⦌)),
      (∀ (y : S _⦋0⦌) (e : SSet.Edge x y),
        y ∈ R ↔ IsNilpotent ((pointMap (animatedAlgebras.piZero k) q e).hom c)) →
      ∀ (y : S' _⦋0⦌) (e : SSet.Edge x' y),
        y ∈ fst'.app _ ⁻¹' R ↔ IsNilpotent ((pointMap (dgAlgebraPiZero k) v e).hom (m.hom c)) := by
    intro c R hR y e
    obtain ⟨d⟩ := hx.nonempty_edge (fst'.app _ y)
    have h : m ≫ pointMap (dgAlgebraPiZero k) v e =
        pointMap (animatedAlgebras.piZero k) q d ≫ (φ y).inv := by
      have h₁ : (φ x').inv ≫ pointMap (dgAlgebraPiZero k) v e =
          pointMap (animatedAlgebras.piZero k) (fst' ≫ q) e ≫ (φ y).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact hφ e
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (φ y).inv)
          (pointMap_comp_of_isStronglyInitial (animatedAlgebras.piZero k) q hx ε (e.map fst') d))))
    refine (hR _ d).trans (Iff.trans ?_
      (Iff.of_eq (congrArg (fun g => IsNilpotent (g.hom c)) h)).symm)
    exact (IsNilpotent.map_iff
      ((ConcreteCategory.isIso_iff_bijective (φ y).inv).1 inferInstance).1).symm
  have key := restricts_ι_of_isNilpotent_mul_pointRing hv hx' (m.hom a) (m.hom b)
    (by rw [← map_mul]; exact hab.map m.hom)
    (fun y z e => hP _ _ (e.map fst')) (fun y z e => hQ _ _ (e.map fst'))
    (cut a P hPa) (cut b Q hQb)
    (hD S' v hv x' hx' _ _ (fun y z e => hP _ _ (e.map fst')) (cut a P hPa))
    (hD S' v hv x' hx' _ _ (fun y z e => hQ _ _ (e.map fst')) (cut b Q hQb))
    (Over.mk (pullback.snd W.hom fst'))
    (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ hW) (by
      obtain ⟨w, hw⟩ := hw
      exact exists_isStronglyInitial_pullback_of_isEquivalence hfst hW hw)
  have h₁ := (restricts_over_pullback_iff _).1 key
  have h₂ : Restricts (subι (fst' ≫ 𝟙 S) (fullSubcomplex S' (fst'.app _ ⁻¹' (P ∪ Q)))) W :=
    Restricts.of_arrowIso (Arrow.isoMk (Over.isoMk (Iso.refl _) (by simp [fst']))
      (Over.isoMk (Iso.refl _) (by simp [fst'])) (by ext1; simp [fst'])) h₁
  exact Restricts.of_arrowIso (Arrow.isoMk (Over.isoMk (Iso.refl _) (by simp))
    (Over.isoMk (Iso.refl _) (by simp)) (by ext1; simp))
    (restricts_of_isEquivalence hW hfst (𝟙 S)
      (fun {c d} e h => h.imp (hP c d e) (hQ c d e)) h₂)

end LanglandsSpectral

end
