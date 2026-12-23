import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCover
import Canon.Lemmas.LanglandsTheory.HalfTwist.ClopenElements
import Canon.Lemmas.LanglandsTheory.HalfTwist.RootedPoints
import Mathlib.CategoryTheory.SingleObj

/-!
# Constant signs generate the gerbe of square roots

For a trivialised line the points of the prestack with constant signs as further morphisms map to
the gerbe of square roots by the section and `-1`.  At every point with a root of the trivialisation
two roots differ by a sign on clopen parts, and such points exist étale locally, so D-modules on
the gerbe are those on the points with signs.

## Main definitions and results

* `LanglandsTheory.signedPoints X`, `LanglandsTheory.signedToGerbe e`.
* `LanglandsTheory.isEquivalence_pullback_signedToGerbe`: D-modules descend along it.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open InfinityCat.MarkedPair (Descends baseAt)
open LanglandsSpectral (TrivialisingRoot hasTrivialisingRoot hasTrivialisingRoot_of_hom rootedGerbe
  trivialisingRoots oneRoot smul_trivialisingVector_injective exists_smul_eq_of_trivialisingRoot
  hom_ext_of_trivialisingRoot square_smul_trivialisingRoot)

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- The points of a prestack with a sign as a further datum of each morphism. -/
def signedPoints : ClassicalPrestack k where
  toBasedCategory :=
    BasedCategory.ofFunctor (CategoryTheory.Prod.fst X.obj (SingleObj (ULift.{u} ℤˣ)) ⋙ X.p)
  exists_lift a S f := by
    obtain ⟨b, φ, hφ⟩ := X.exists_lift a.1 (f : X.p.obj a.1 ⟶ S)
    exact ⟨(b, a.2), (φ, 𝟙 a.2), IsHomLift.of_fac' (CategoryTheory.Prod.fst _ _ ⋙ X.p) f _ rfl
      (@IsHomLift.codomain_eq _ _ _ _ X.p _ _ _ _ _ φ hφ)
      (@IsHomLift.fac' _ _ _ _ X.p _ _ _ _ _ φ hφ)⟩
  isStronglyCocartesian {a b} φ :=
    isStronglyCocartesian_of_unique (CategoryTheory.Prod.fst _ _ ⋙ X.p) φ fun {c} g φ' h => by
      obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ := X.existsUnique_factor φ.1 φ'.1 g h.symm
      refine ⟨(χ, inv φ.2 ≫ φ'.2), ⟨hχ, Prod.ext hc (IsIso.hom_inv_id_assoc _ _)⟩, fun χ' hχ' => ?_⟩
      exact Prod.ext (hu χ'.1 ⟨hχ'.1, congrArg Prod.fst hχ'.2⟩)
        ((IsIso.eq_inv_comp _).2 (congrArg Prod.snd hχ'.2))

variable {X} {L : StackLine X}

/-- The automorphism of a point of the gerbe of a sign. -/
def signAut (P : SquareRootPoint L) (σ : ℤˣ) : P ⟶ P :=
  if σ = 1 then 𝟙 P else (gerbeNeg L).hom.app P

/-- It is the identity under the gerbe. -/
theorem signAut_point (P : SquareRootPoint L) (σ : ℤˣ) : (signAut P σ).point = 𝟙 P.point := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rfl

/-- It multiplies the root by the sign. -/
theorem signAut_root (P : SquareRootPoint L) (σ : ℤˣ) (x : P.root) :
    (signAut P σ).root x = (σ : ℤ) • x := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact (one_smul ℤ x).symm
  · exact (neg_one_zsmul x).symm

/-- It commutes with every morphism. -/
theorem signAut_naturality {P Q : SquareRootPoint L} (m : P ⟶ Q) (σ : ℤˣ) :
    signAut P σ ≫ m = m ≫ signAut Q σ := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact (Category.id_comp m).trans (Category.comp_id m).symm
  · exact ((gerbeNeg L).hom.naturality m).symm

/-- Signs compose by multiplication. -/
theorem signAut_mul (P : SquareRootPoint L) (σ τ : ℤˣ) :
    signAut P σ ≫ signAut P τ = signAut P (τ * σ) :=
  SquareRootPoint.Hom.ext (by
    show (signAut P σ).point ≫ (signAut P τ).point = _
    rw [signAut_point, signAut_point, signAut_point, Category.comp_id]) (AddMonoidHom.ext fun x => by
    show (signAut P τ).root ((signAut P σ).root x) = _
    rw [signAut_root, signAut_root, signAut_root, smul_smul, Units.val_mul])

/-- Morphisms followed by signs compose to the composite followed by the product. -/
theorem comp_signAut {P Q R : SquareRootPoint L} (m : P ⟶ Q) (n : Q ⟶ R) (σ τ : ℤˣ) :
    (m ≫ n) ≫ signAut R (τ * σ) = (m ≫ signAut Q σ) ≫ n ≫ signAut R τ := by
  rw [← signAut_mul, Category.assoc, Category.assoc, ← Category.assoc (signAut Q σ),
    signAut_naturality n σ, Category.assoc]

variable (e : StackLine.Iso (StackLine.trivial X) L)

/-- Roots of the trivialisation that agree up to sign. -/
def signSetoid (P : SquareRootPoint L) : Setoid (TrivialisingRoot e P) where
  r v w := v.1 = w.1 ∨ v.1 = -w.1
  iseqv :=
    ⟨fun _ => Or.inl rfl,
      fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr (by rw [h, neg_neg]),
      fun h h' => h.elim
        (fun h => h'.elim (fun h' => Or.inl (h.trans h')) fun h' => Or.inr (h.trans h'))
        fun h => h'.elim (fun h' => Or.inr (by rw [h, h'])) fun h' =>
          Or.inl (by rw [h, h', neg_neg])⟩

/-- The roots of the trivialisation up to sign, on the points that have one. -/
def rootClasses : (rootedGerbe e).obj ⥤ Type u where
  obj P := Quotient (signSetoid e P.obj)
  map m := TypeCat.ofHom <| Quotient.map ((trivialisingRoots e).map m.hom) fun _ _ h =>
    h.elim (fun h => Or.inl (congrArg m.hom.root h))
      fun h => Or.inr ((congrArg m.hom.root h).trans (m.hom.root.map_neg _))
  map_id _ := ConcreteCategory.hom_ext _ _ <| Quotient.ind fun _ => rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ <| Quotient.ind fun _ => rfl

/-- A morphism of points with a sign, as a morphism of unit roots. -/
def signedHom {a b : X.obj} (φ : a ⟶ b) (σ : ℤˣ) : sqrtSectionPoint e a ⟶ sqrtSectionPoint e b :=
  (sqrtSection e).map φ ≫ signAut (sqrtSectionPoint e b) σ

/-- It lies over the morphism. -/
theorem signedHom_point {a b : X.obj} (φ : a ⟶ b) (σ : ℤˣ) : (signedHom e φ σ).point = φ :=
  (congrArg (φ ≫ ·) (signAut_point _ σ)).trans (Category.comp_id φ)

/-- It takes one to the sign. -/
theorem signedHom_root_one {a b : X.obj} (φ : a ⟶ b) (σ : ℤˣ) :
    @Eq (X.p.obj b) ((signedHom e φ σ).root (1 : X.p.obj a)) ((σ : ℤ) : X.p.obj b) := by
  refine (signAut_root (sqrtSectionPoint e b) σ _).trans ?_
  show (σ : ℤ) • ((X.p.map φ).hom (1 : X.p.obj a) : X.p.obj b) = _
  rw [map_one, zsmul_one]

/-- Composites multiply signs. -/
theorem signedHom_comp {a b c : X.obj} (φ : a ⟶ b) (ψ : b ⟶ c) (σ τ : ℤˣ) :
    signedHom e (φ ≫ ψ) (τ * σ) = signedHom e φ σ ≫ signedHom e ψ τ :=
  (congrArg (· ≫ signAut (sqrtSectionPoint e c) _) ((sqrtSection e).toFunctor.map_comp φ ψ)).trans
    (comp_signAut ((sqrtSection e).map φ) ((sqrtSection e).map ψ) σ τ)

/-- The sign one over the identity is the identity. -/
theorem signedHom_id (a : X.obj) : signedHom e (𝟙 a) 1 = 𝟙 (sqrtSectionPoint e a) :=
  (congrArg (fun f => f ≫ signAut (sqrtSectionPoint e a) 1)
    ((sqrtSection e).toFunctor.map_id a)).trans (Category.id_comp _)

/-- The sign of a morphism of points with signs. -/
abbrev signOfHom {a b : (signedPoints X).obj} (f : a ⟶ b) : ℤˣ :=
  ULift.down.{u} (f.2 : ULift.{u} ℤˣ)

/-- The points with signs, with the class of the unit root. -/
def signedToClasses :
    (signedPoints X).toBasedCategory ⥤ᵇ
      (elementsPrestack (rootedGerbe e) (rootClasses e)).toBasedCategory where
  toFunctor :=
    { obj a := ⟨⟨sqrtSectionPoint e a.1, ⟨oneRoot e a.1⟩⟩, Quotient.mk _ (oneRoot e a.1)⟩
      map {a b} f := CategoryOfElements.homMk _ _
        ((hasTrivialisingRoot e).homMk (signedHom e f.1 (signOfHom f)))
        (Quotient.sound ((Int.units_eq_one_or (signOfHom f)).elim
          (fun h => Or.inl ((signedHom_root_one e f.1 _).trans (by rw [h]; exact Int.cast_one)))
          fun h => Or.inr ((signedHom_root_one e f.1 _).trans (by
            rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
            rfl))))
      map_id a := CategoryOfElements.ext _ _ _
        ((hasTrivialisingRoot e).hom_ext (signedHom_id e a.1))
      map_comp {a b c} f g := CategoryOfElements.ext _ _ _
        ((hasTrivialisingRoot e).hom_ext (signedHom_comp e f.1 g.1 _ _)) }
  w := CategoryTheory.Functor.hext (fun _ => rfl) fun a b f =>
    heq_of_eq (congrArg X.p.map (signedHom_point e f.1 _))

/-- The points with signs, as points of the gerbe. -/
def signedToGerbe :
    (signedPoints X).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory :=
  ((signedToClasses e).comp (elementsProj _ _)).comp
    (restrictPointsι _ _ (hasTrivialisingRoot_of_hom e))

/-- Into a non-zero algebra morphisms of points with signs are those of the classes. -/
theorem bijective_map_signedToClasses [Algebra ℚ k] (a b : (signedPoints X).obj)
    (hb : Nontrivial (X.p.obj b.1)) :
    Function.Bijective ((signedToClasses e).map :
      (a ⟶ b) → ((signedToClasses e).obj a ⟶ (signedToClasses e).obj b)) := by
  have h2 : (1 : X.p.obj b.1) ≠ -1 := fun h => by
    have hu : IsUnit (2 : X.p.obj b.1) := by
      have := ((isUnit_iff_ne_zero.2 (two_ne_zero (α := ℚ))).map (algebraMap ℚ k)).map
        (algebraMap k (X.p.obj b.1))
      simpa only [map_ofNat] using this
    exact hu.ne_zero (by linear_combination h)
  have hone : ∀ f : a ⟶ b, @Eq (X.p.obj b.1)
      (((signedToClasses e).map f).1.hom.root (1 : X.p.obj a.1))
      ((signOfHom f : ℤ) : X.p.obj b.1) := fun f => signedHom_root_one e f.1 _
  have hpt : ∀ f : a ⟶ b, ((signedToClasses e).map f).1.hom.point = f.1 := fun f =>
    signedHom_point e f.1 _
  refine ⟨fun f g h => ?_, fun m => ?_⟩
  · have hσ : (((signOfHom f : ℤˣ) : ℤ) : X.p.obj b.1) =
        (((signOfHom g : ℤˣ) : ℤ) : X.p.obj b.1) :=
      (hone f).symm.trans ((congrArg (fun n => n.1.hom.root (1 : X.p.obj a.1)) h).trans (hone g))
    refine Prod.ext ((hpt f).symm.trans ((congrArg (fun n => n.1.hom.point) h).trans (hpt g)))
      (ULift.ext _ _ ?_)
    show signOfHom f = signOfHom g
    rcases Int.units_eq_one_or (signOfHom f) with hf | hf <;>
      rcases Int.units_eq_one_or (signOfHom g) with hg | hg <;>
      rw [hf, hg] at hσ ⊢
    · exact absurd (by simpa using hσ) h2
    · exact absurd (by simpa using hσ.symm) h2
  · obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ,
        @Eq (X.p.obj b.1) (m.1.hom.root (1 : X.p.obj a.1)) ((σ : ℤ) : X.p.obj b.1) :=
      (Quotient.exact m.2).elim (fun h => ⟨1, h.trans (Int.cast_one (R := X.p.obj b.1)).symm⟩)
        fun h => ⟨-1, h.trans (by
          show -(1 : X.p.obj b.1) = (((-1 : ℤˣ) : ℤ) : X.p.obj b.1)
          simp)⟩
    refine ⟨(m.1.hom.point, ULift.up σ), CategoryOfElements.ext _ _ _
      ((hasTrivialisingRoot e).hom_ext (hom_ext_of_trivialisingRoot e (oneRoot e a.1) (hpt _) ?_))⟩
    exact (hone _).trans hσ.symm

variable [Algebra ℚ k]

/-- Two roots of the trivialisation agree up to sign on clopen parts. -/
theorem exists_idempotents_rootClasses (P : (rootedGerbe e).obj) (v w : (rootClasses e).obj P) :
    ∃ (n : ℕ) (r : Fin n → X.p.obj P.obj.point), CompleteOrthogonalIdempotents r ∧
      ∀ (i : Fin n) (Q : (rootedGerbe e).obj) (φ : P ⟶ Q),
        (X.p.map φ.hom.point).hom (r i) = 1 →
          (rootClasses e).map φ v = (rootClasses e).map φ w := by
  induction v using Quotient.ind with | _ v => ?_
  induction w using Quotient.ind with | _ w => ?_
  obtain ⟨s, hs⟩ := exists_smul_eq_of_trivialisingRoot e v w.1
  have hss : s * s = 1 := smul_trivialisingVector_injective e (by
    change (s * s) • trivialisingVector e P.obj.point = (1 : X.p.obj P.obj.point) • _
    rw [← square_smul_trivialisingRoot e v, hs, w.2, one_smul])
  let R := X.p.obj P.obj.point
  let c : R := algebraMap k R (algebraMap ℚ k 2⁻¹)
  have hc : c * 2 = 1 := by
    rw [show (2 : R) = algebraMap k R (algebraMap ℚ k 2) by simp only [map_ofNat],
      ← map_mul, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, map_one]
  let f : R := c * (1 + s)
  have hf : IsIdempotentElem f := by
    change c * (1 + s) * (c * (1 + s)) = c * (1 + s)
    linear_combination (c * c) * hss + c * (1 + s) * hc
  refine ⟨2, ![f, 1 - f], ⟨⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩, fun l Q φ hl => ?_⟩
  · fin_cases i
    · exact hf
    · exact hf.one_sub
  · fin_cases i <;> fin_cases j <;> first | (exact absurd rfl hij) | skip
    · exact hf.mul_one_sub_self
    · exact hf.one_sub_mul_self
  · exact (Fin.sum_univ_two _).trans (add_sub_cancel _ _)
  let g : R →+* X.p.obj Q.obj.point := (X.p.map φ.hom.point).hom.toRingHom
  have hgc : g c * 2 = 1 := by rw [← map_ofNat g 2, ← map_mul, hc, map_one]
  have hw : φ.hom.root w.1 = g s • φ.hom.root v.1 := by
    rw [← hs, φ.hom.root_smul]
    rfl
  refine Quotient.sound ?_
  fin_cases l
  · refine Or.inl (hw.trans ?_).symm
    have h1 : g (c * (1 + s)) = 1 := hl
    rw [map_mul, map_add, map_one] at h1
    rw [show g s = 1 by linear_combination 2 * h1 + (-(1 + g s)) * hgc]
    exact one_smul _ _
  · refine Or.inr ?_
    have h1 : g (1 - c * (1 + s)) = 1 := hl
    rw [map_sub, map_mul, map_add, map_one] at h1
    refine (neg_neg _).symm.trans (congrArg Neg.neg (hw.trans ?_).symm)
    rw [show g s = -1 by
      linear_combination (-2 : X.p.obj Q.obj.point) * h1 + (-(1 + g s)) * hgc]
    exact neg_one_smul _ _

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}
  (e : StackLine.Iso (StackLine.trivial X) L)

omit [CharZero k] in
/-- The base of sections over the dg points. -/
theorem baseAt_algebra_whiskerRight (W : Prestack k) :
    baseAt (Prestack.dgPoints.algebra W ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
      Prestack.dgPoints.algebra W ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) := by
  rw [MarkedPair.baseAt, lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id,
    comp_const]

/-- Sections descend to the points with a root. -/
theorem descends_restrictPointsι :
    Descends (moduleFamilyProj k) (Prestack.dgPoints.algebra (squareRootGerbe L).deRham ≫
        lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
      (Prestack.dgPointsMap (deRhamMap (restrictPointsι (squareRootGerbe L) _
        (hasTrivialisingRoot_of_hom e)))) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let di := Prestack.dgPointsMap (deRhamMap (restrictPointsι (squareRootGerbe L) _
    (hasTrivialisingRoot_of_hom e)))
  have : Mono di := mono_dgPointsMap_restrictPointsι _ (hasTrivialisingRoot_of_hom e)
  have hrange : Subcomplex.range di = InfinityCat.fullSubcomplex _
      {y | hasTrivialisingRoot e (classicalPointAt y)} :=
    range_dgPointsMap_restrictPointsι _ (hasTrivialisingRoot_of_hom e)
  rw [show Prestack.dgPointsMap (deRhamMap (restrictPointsι (squareRootGerbe L) _
      (hasTrivialisingRoot_of_hom e))) = (Subcomplex.toRange di ≫
        (Subcomplex.eqToIso hrange).hom) ≫ (InfinityCat.fullSubcomplex _ _).ι from rfl,
    ← baseAt_algebra_whiskerRight]
  exact (RootedPoints.descends_rootedPoints e).comp (MarkedPair.descends_of_isIso hq.1 _)

/-- Sections descend to the points with signs from the classes. -/
theorem descends_signedToClasses :
    Descends (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (elementsPrestack (rootedGerbe e) (rootClasses e)).deRham ≫
        lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
      (Prestack.dgPointsMap (deRhamMap (signedToClasses e))) :=
  descends_dgPointsMap_deRhamMap_of_clopen (signedToClasses e)
    (fun a b _ hb => bijective_map_signedToClasses e a b hb) fun _ _ =>
      ⟨1, fun _ => 1, CompleteOrthogonalIdempotents.unique_iff.2 rfl, fun _ b _ _ _ => by
        obtain ⟨⟨P, hP'⟩, c⟩ := b
        induction c using Quotient.ind with | _ v => ?_
        obtain ⟨f, -, hf⟩ := exists_hom_sqrtSection e P v.1 v.2
        exact ⟨(P.point, SingleObj.star _), ⟨CategoryOfElements.homMk _ _
          ((hasTrivialisingRoot e).homMk f)
          (Quotient.sound (Or.inl ((hf _).trans (one_smul _ _))))⟩⟩⟩

/-- Sections descend to the classes from the points with a root. -/
theorem descends_rootClasses :
    Descends (moduleFamilyProj k) (Prestack.dgPoints.algebra (rootedGerbe e).deRham ≫
        lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
      (Prestack.dgPointsMap (deRhamMap (elementsProj (rootedGerbe e) (rootClasses e)))) :=
  descends_elementsProj_of_clopen (rootClasses e) (fun P _ => P.property.map (Quotient.mk _))
    fun P _ v w => by
      obtain ⟨n, r, hr, h⟩ := exists_idempotents_rootClasses e P v w
      exact ⟨n, r, hr, fun i Q φ _ hi => h i Q φ hi⟩

omit [CharZero k] in
/-- The dg points of a composite of three morphisms. -/
theorem dgPointsMap_deRhamMap_comp {A B C D : ClassicalPrestack k}
    (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) (G : B.toBasedCategory ⥤ᵇ C.toBasedCategory)
    (H : C.toBasedCategory ⥤ᵇ D.toBasedCategory) :
    Prestack.dgPointsMap (deRhamMap ((F.comp G).comp H)) =
      (Prestack.dgPointsMap (deRhamMap F) ≫ Prestack.dgPointsMap (deRhamMap G)) ≫
        Prestack.dgPointsMap (deRhamMap H) := by
  rw [← Prestack.dgPointsMap_comp, ← Prestack.dgPointsMap_comp]
  rfl

/-- **D-modules on the gerbe of square roots are those on the points with signs.** -/
theorem isEquivalence_pullback_signedToGerbe :
    InfinityCat.IsEquivalence
      (Prestack.underlyingPullback (deRhamMap (signedToGerbe e))) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  refine (MarkedPair.Descends.iff_isEquivalence hq.1 (baseAt_algebra_whiskerRight _)
    ((baseAt_algebra_whiskerRight _).trans ?_) (Prestack.whiskerLeft_underlyingPullback_family _)).2
    (?_ : Descends (moduleFamilyProj k) _ (Prestack.dgPointsMap (deRhamMap (signedToGerbe e))))
  · rw [← Category.assoc (Prestack.dgPointsMap _), Prestack.dgPointsMap_algebra]
  rw [signedToGerbe, dgPointsMap_deRhamMap_comp]
  refine (descends_restrictPointsι e).comp ?_
  rw [← Category.assoc (Prestack.dgPointsMap _), Prestack.dgPointsMap_algebra]
  refine (descends_rootClasses e).comp ?_
  rw [← Category.assoc (Prestack.dgPointsMap _), Prestack.dgPointsMap_algebra]
  exact descends_signedToClasses e

end LanglandsTheory
