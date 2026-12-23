import Canon.DerivedGeometry.AffineLinePrestack
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasUntwisted

/-!
# The twist on an affine atlas

The pullback of the exponential crystal along a function, pulled back along a map of prestacks,
is its pullback along the composite, and a map from an affine scheme to the line is an element of
the algebra.  If the pullback of the crystal along `t ↦ -t` is its inverse, the inverse of the
twist by `χ` is the pullback along `-χ`, so the untwisted sheaf is a shift of this pullback.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.lineNegation k`: negation of the affine line;
* `DerivedGeometry.ClassicalPrestack.exists_eq_coord`: functions on affine schemes;
* `LanglandsStatement.nonempty_iso_inverse_twist`: the inverse twist on an atlas;
* `LanglandsStatement.isShift_untwist_twist`: the untwisted sheaf on an atlas.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  AlgebraicGeometry

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k]

variable (k) in
/-- Negation of the affine line. -/
def lineNegation : (affineLine k).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory :=
  ofFunctorMap
    { app := fun A => ↾fun x : A => -x
      naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun x => (map_neg f.hom x).symm }

/-- The morphism of algebras of an equality of points. -/
private theorem val_eqToHom {F : CommAlgCat.{u} k ⥤ Type u} {x y : F.Elements} (h : x = y) :
    (eqToHom h).val = eqToHom (congrArg Sigma.fst h) := by
  subst h
  rfl

/-- A map between prestacks in sets is that of a transformation. -/
theorem exists_eq_ofFunctorMap {F F' : CommAlgCat.{u} k ⥤ Type u}
    (G : (ofFunctor F).toBasedCategory ⥤ᵇ (ofFunctor F').toBasedCategory) :
    ∃ α : F ⟶ F', ∀ a : (ofFunctor F).obj, G.obj a = (ofFunctorMap α).obj a := by
  have key : ∀ (S : CommAlgCat.{u} k) (x : F.obj S), ∃! y : F'.obj S, G.obj ⟨S, x⟩ = ⟨S, y⟩ := by
    intro S x
    obtain ⟨S', y, hy⟩ : ∃ S' y, G.obj ⟨S, x⟩ = (⟨S', y⟩ : F'.Elements) := ⟨_, _, rfl⟩
    obtain rfl : S' = S := (congrArg Sigma.fst hy).symm.trans (G.w_obj ⟨S, x⟩)
    exact ⟨y, hy, fun y' hy' => eq_of_heq (Sigma.mk.inj (hy'.symm.trans hy)).2⟩
  choose α hα hu using key
  refine ⟨{ app := fun S => ↾(α S)
            naturality := fun S T f => ConcreteCategory.hom_ext _ _ fun x => ?_ }, fun a => hα _ _⟩
  let a : F.Elements := ⟨S, x⟩
  let b : F.Elements := ⟨T, F.map f x⟩
  let a' : F'.Elements := ⟨S, α S x⟩
  let b' : F'.Elements := ⟨T, α T (F.map f x)⟩
  let φ : a ⟶ b := CategoryOfElements.homMk a b f rfl
  let ψ : a' ⟶ b' := eqToHom (hα S x).symm ≫ G.map φ ≫ eqToHom (hα T (F.map f x))
  have hψ : ψ.val = f := by
    have hw : (G.map φ).val = eqToHom (G.w_obj _) ≫ f ≫ eqToHom (G.w_obj _).symm :=
      Functor.congr_hom G.w φ
    show (eqToHom (hα S x).symm : a' ⟶ G.obj a).val ≫ (G.map φ).val ≫
      (eqToHom (hα T (F.map f x)) : G.obj b ⟶ b').val = f
    refine (congrArg₂ (fun p q => p ≫ (G.map φ).val ≫ q) (val_eqToHom _) (val_eqToHom _)).trans ?_
    rw [hw]
    have key : ∀ {A B A' B' : CommAlgCat.{u} k} (g : A ⟶ B) (p : A = A') (q : A' = A)
        (r : B = B') (t : B' = B), eqToHom p ≫ (eqToHom q ≫ g ≫ eqToHom r) ≫ eqToHom t = g := by
      rintro A B _ _ g rfl q rfl t
      simp
    exact key f _ _ _ _
  exact (congrArg (fun g => F'.map g (α S x)) hψ.symm).trans ψ.2 |>.symm

/-- **A map from an affine scheme to the line is an element of its algebra.** -/
theorem exists_eq_coord {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {Y : Over (Spec (CommRingCat.of k))}
    (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ Y)
    (G : (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj Y)).toBasedCategory ⥤ᵇ
      (affineLine k).toBasedCategory) :
    ∃ f : R, ∀ (S : CommAlgCat.{u} k) (φ : CommAlgCat.of k R ⟶ S),
      G.obj ⟨S, (algSpec (CommRingCat.of k)).map φ.op ≫ p⟩ = affineLine.point k S (φ.hom f) := by
  obtain ⟨α, hα⟩ := exists_eq_ofFunctorMap G
  refine ⟨α.app (CommAlgCat.of k R) p, fun S φ => (hα _).trans ?_⟩
  exact congrArg (Sigma.mk S) (ConcreteCategory.congr_hom (α.naturality φ) p)

end DerivedGeometry.ClassicalPrestack

namespace LanglandsStatement

open DerivedGeometry DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **The twist pulled back** along a map is the twist by the composite. -/
theorem pullback_twist {N Y : ClassicalPrestack k}
    (χ : N.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory)
    (h : Y.toBasedCategory ⥤ᵇ N.toBasedCategory)
    (e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.underlyingPullback (deRhamMap h)).app _
        ((Prestack.underlyingPullback (deRhamMap χ)).app _ e) =
      (Prestack.underlyingPullback (deRhamMap (BasedFunctor.comp h χ))).app _ e := by
  refine Eq.symm ?_
  rw [← NatTrans.comp_app_apply, ← Prestack.underlyingPullback_comp]
  rfl

/-- Sheaves inverse to one sheaf are isomorphic. -/
theorem IsTensorWith.vertexIso_of_inverse [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {Z : Prestack k}
    {x x' x'' : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (h : IsTensorWith x' (SSet.const x : Δ[0] ⟶ Prestack.QCoh Z)
      (SSet.const (Prestack.structureSheaf Z)))
    (h' : IsTensorWith x'' (SSet.const x : Δ[0] ⟶ Prestack.QCoh Z)
      (SSet.const (Prestack.structureSheaf Z))) :
    (Prestack.QCoh Z : SSet.{u + 1}).VertexIso x' x'' := by
  have hZ := Prestack.isSymmetricMonoidal_qcohProj hq Z
  have := hZ.isCoCartesianFibration.1
  have : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  have : Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point
  have he := Prestack.isUnitVertex_structureSheaf (k := k) Z
  obtain ⟨U, hU⟩ := exists_isTensorWith hZ x'
    (SSet.const (Prestack.structureSheaf Z) : Δ[0] ⟶ Prestack.QCoh Z)
  obtain ⟨z, rfl⟩ := exists_eq_const U
  have h₁ := (hU.comm hZ).unit hZ he
  have h₂ := IsTensorWith.areNaturallyEquivalent_cancel hZ he h (h'.comm hZ) hU
  have key := vertexIso_app_of_areNaturallyEquivalent (h₁.symm.trans h₂)
    (stdSimplex.obj₀Equiv.symm 0)
  rwa [const_app_zero, const_app_zero] at key

section Inverse

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
  {e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  (hneg : IsTensorWith ((Prestack.underlyingPullback (deRhamMap (lineNegation k))).app _ e)
    (SSet.const e : Δ[0] ⟶ Prestack.QCoh (affineLine k).deRham)
    (SSet.const (Prestack.structureSheaf (affineLine k).deRham)))

include hq hneg in
/-- The twist by a function has the twist by its negative as an inverse. -/
theorem isTensorWith_twist_neg {Z : Prestack k} (c : Z ⟶ (affineLine k).deRham) :
    IsTensorWith ((Prestack.underlyingPullback (c ≫ deRhamMap (lineNegation k))).app _ e)
      (SSet.const ((Prestack.underlyingPullback c).app _ e) : Δ[0] ⟶ Prestack.QCoh Z)
      (SSet.const (Prestack.structureSheaf Z)) := by
  have hO : (Prestack.underlyingPullback c).app _
      (Prestack.structureSheaf (affineLine k).deRham) = Prestack.structureSheaf Z :=
    Subtype.ext (Prestack.pullback_structureSheaf c)
  have h := hneg.pullback hq c
  rw [const_comp, const_comp, hO, ← NatTrans.comp_app_apply,
    ← Prestack.underlyingPullback_comp] at h
  exact h

variable {N Y : ClassicalPrestack k} {χ : N.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
  {x' : (Prestack.QCoh N.deRham : SSet.{u + 1}) _⦋0⦌}
  (hx : IsTensorWith x'
    (SSet.const ((Prestack.underlyingPullback (deRhamMap χ)).app _ e) :
      Δ[0] ⟶ Prestack.QCoh N.deRham) (SSet.const (Prestack.structureSheaf N.deRham)))
  (h : Y.toBasedCategory ⥤ᵇ N.toBasedCategory)

include hq hneg hx in
/-- **The inverse twist on an atlas** is the twist by the negative of the function. -/
theorem nonempty_iso_inverse_twist :
    (Prestack.QCoh Y.deRham : SSet.{u + 1}).VertexIso
      ((Prestack.underlyingPullback (deRhamMap h)).app _ x')
      ((Prestack.underlyingPullback
        (deRhamMap (BasedFunctor.comp (BasedFunctor.comp h χ) (lineNegation k)))).app _ e) := by
  have hO : (Prestack.underlyingPullback (deRhamMap h)).app _
      (Prestack.structureSheaf N.deRham) = Prestack.structureSheaf Y.deRham :=
    Subtype.ext (Prestack.pullback_structureSheaf (deRhamMap h))
  have h₁ := hx.pullback hq (deRhamMap h)
  rw [const_comp, const_comp, hO, pullback_twist] at h₁
  have h₂ := isTensorWith_twist_neg hq hneg (deRhamMap (BasedFunctor.comp h χ))
  have hc : deRhamMap (BasedFunctor.comp (BasedFunctor.comp h χ) (lineNegation k)) =
      deRhamMap (BasedFunctor.comp h χ) ≫ deRhamMap (lineNegation k) := rfl
  rw [← hc] at h₂
  exact h₁.vertexIso_of_inverse hq h₂

end Inverse

/-- **The untwisted sheaf on an atlas** is a shift of the twist by the negative of the function. -/
theorem isShift_untwist_twist {k : Type u} [Field k] [CharZero k] {N Y : ClassicalPrestack k}
    {χ : N.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
    (h : Y.toBasedCategory ⥤ᵇ N.toBasedCategory)
    {e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (hneg : IsTensorWith ((Prestack.underlyingPullback (deRhamMap (lineNegation k))).app _ e)
      (SSet.const e : Δ[0] ⟶ Prestack.QCoh (affineLine k).deRham)
      (SSet.const (Prestack.structureSheaf (affineLine k).deRham)))
    {x' : (Prestack.QCoh N.deRham : SSet.{u + 1}) _⦋0⦌}
    (hx : IsTensorWith x'
      (SSet.const ((Prestack.underlyingPullback (deRhamMap χ)).app _ e) :
        Δ[0] ⟶ Prestack.QCoh N.deRham) (SSet.const (Prestack.structureSheaf N.deRham)))
    {n : ℤ} {w : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌}
    (hw : IsShift (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) n
      (Prestack.structureSheaf (Prestack.point k)) w)
    {y : (Prestack.QCoh N.deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : IsTensorWith x'
      (SSet.const ((Prestack.underlyingPullback (Prestack.toPoint N.deRham)).app _ w) :
        Δ[0] ⟶ Prestack.QCoh N.deRham) (SSet.const y)) :
    IsShift (Prestack.QCoh Y.deRham : SSet.{u + 1}) n
      ((Prestack.underlyingPullback
        (deRhamMap (BasedFunctor.comp (BasedFunctor.comp h χ) (lineNegation k)))).app _ e)
      ((Prestack.underlyingPullback (deRhamMap h)).app _ y) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFamily_moduleFamilyProj k
  have hSY := Prestack.isStableCategory_qcoh Y.deRham
  have := (Prestack.isStableCategory_qcoh N.deRham).quasicategory
  have := hSY.quasicategory
  have hp := Prestack.preservesSmallColimits_underlyingPullback_field (deRhamMap h)
  refine IsShift.of_iso hSY (nonempty_iso_inverse_twist hM hneg hx h).some (Iso.refl _)
    ((isShift_of_isTensorWith hw hy hx).map fun a b => ?_)
  exact isSuspension_map ((preservesSmallColimits_iff _).1 hp _ fun m => by
      have : Finite ((Λ[2, 0] : SSet.{u + 1}).obj m) := Subtype.finite
      exact Countable.toSmall _)
    fun v hv => isZeroVertex_app_of_preservesSmallColimits hp hSY.exists_zero hv

end LanglandsStatement

end
