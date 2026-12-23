import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.ClassicalLanglands.CurveBridge.LineClass
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleFrame
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.Mukai.SeesawProduct
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass

/-!
# Line classes and divisor classes of a curve

On a smooth projective curve over an algebraically closed field the classes of line bundles are
the classes of divisors; a class is trivial away from a closed point exactly when its divisor
class is a multiple of that of the point.

## Main results

* `LanglandsSpectral.RankOne.exists_divisorClassEquiv`
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite AlgebraicSet Module
open ClassicalLanglands ClassicalLanglands.CurveBridge
open AlgebraicGeometry.Scheme.Modules (IsGenerator)

noncomputable section

namespace LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f]

omit [IsAlgClosed k] [IsSmoothProjectiveCurve f] [AlgebraicGeometry.IsIntegral X] in
/-- Invertible modules have frames of one section. -/
theorem hasLineFrames_of_isInvertible {M : X.Modules} (hM : M.IsInvertible) :
    HasLineFrames M := fun x => by
  obtain ⟨U, hx, e, he⟩ := hM.exists_isGenerator x
  exact ⟨U, hx, e, Scheme.Modules.isGenerator_iff_isFrame.1 he⟩

/-- The complement of a closed point. -/
abbrev punctured (y : closedPoints X) : X.Opens :=
  ⟨{y.1}ᶜ, (mem_closedPoints_iff.1 y.2).isOpen_compl⟩

/-- A line bundle trivial away from a closed point has a rational section with divisor supported
at the point. -/
theorem exists_isDivisorOf_single {M : X.Modules} (hM : HasLineFrames M) (y : closedPoints X)
    (θ : (Scheme.Modules.pullback (punctured y).ι).obj M ≅
      SheafOfModules.unit (punctured y).toScheme.ringCatSheaf)
    (hne : Nonempty (punctured y)) :
    letI := functionFieldAlgebra f
    ∃ (v : GenericFibre M) (n : ℤ), v ≠ 0 ∧
      IsDivisorOf f M v (Finsupp.single (toPlace f y) n) := by
  classical
  let _ := functionFieldAlgebra f
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_isGenerator_of_pullback_iso_unit (punctured y).ι θ
  obtain ⟨U, hU, s, hs⟩ : ∃ U, U = punctured y ∧ ∃ s : Γ(M, U), IsGenerator M s :=
    ⟨_, Scheme.Opens.opensRange_ι _, s, hs⟩
  have : Nonempty U := hU ▸ hne
  have ht := Scheme.Modules.isGenerator_iff_isFrame.1 hs
  have hv : toFibre M U s ≠ 0 := ht.linearIndependent_toFibre.ne_zero 0
  obtain ⟨D, hD⟩ := exists_isDivisorOf f hM hv
  have hD0 : D = Finsupp.single (toPlace f y) (D (toPlace f y)) := by
    refine Finsupp.ext fun P => ?_
    obtain ⟨z, rfl⟩ := toPlace_surjective f P
    by_cases hz : z = y
    · rw [hz, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne fun h => hz (toPlace_injective f h),
        ← hD.ord_eq ht z (by
          rw [hU]
          exact fun h => hz (Subtype.ext h)) one_ne_zero (one_smul _ _).symm, CurveField.ord_one]
  exact ⟨_, _, hv, hD0 ▸ hD⟩

/-- The sheaf of a divisor supported at a point is trivial away from it. -/
theorem nonempty_pullback_divisorFamily_single (y : closedPoints X) (n : ℤ) :
    letI := functionFieldAlgebra f
    Nonempty ((Scheme.Modules.pullback (punctured y).ι).obj
      (divisorFamily f (Finsupp.single (toPlace f y) n)).sheaf ≅
        SheafOfModules.unit (punctured y).toScheme.ringCatSheaf) := by
  classical
  let _ := functionFieldAlgebra f
  let D : Place k X.functionField →₀ ℤ := Finsupp.single (toPlace f y) n
  have hord : ∀ z : closedPoints X, z.1 ∈ punctured y →
      CurveField.ord (toPlace f z) (1 : X.functionField) = -D (toPlace f z) := fun z hz => by
    rw [CurveField.ord_one, show D (toPlace f z) = 0 from Finsupp.single_eq_of_ne
      fun h => hz (congrArg Subtype.val (toPlace_injective f h)), neg_zero]
  have hc : ∀ z : closedPoints X, z.1 ∈ punctured y →
      (1 : X.functionField) ∈ CurveField.divisorLattice D (toPlace f z) := fun z hz => by
    rw [CurveField.divisorLattice, CurveField.mem_ordGE]
    exact Or.inr (hord z hz).ge
  have ht := isFrame_divisorSection f D one_ne_zero hord hc
  have hinv := Scheme.Modules.isInvertible_of_frames fun x => by
    obtain ⟨U, hx, t, ht⟩ := (exists_isDivisorOf_divisorFamily f D).1 x
    exact ⟨U, hx, t, ht⟩
  have := hinv.isQuasicoherent
  have hg := Scheme.Modules.isGenerator_iff_isFrame.2 (ht.pullback (punctured y).ι)
  have htop : (⊤ : (punctured y).toScheme.Opens) ≤ (punctured y).ι ⁻¹ᵁ punctured y :=
    fun x _ => x.2
  exact ⟨(hg.res htop).exists_iso_unit.choose⟩

/-- Rational sections of isomorphic line bundles have divisors of one class. -/
theorem mk_eq_mk_of_iso {M N : X.Modules} (hN : HasLineFrames N)
    (φ : M ≅ N) {v : GenericFibre M} {w : GenericFibre N}
    {A B : letI := functionFieldAlgebra f; Place k X.functionField →₀ ℤ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hA : IsDivisorOf f M v A) (hB : IsDivisorOf f N w B) :
    letI := functionFieldAlgebra f
    haveI := isCurveField f
    (A : CurveField.DivisorClass k X.functionField) = B := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  obtain ⟨g, hg⟩ := exists_smul_eq_of_finrank_eq_one hN.finrank_eq_one
    ((fibreEquiv φ).map_ne_zero_iff.2 hv) w
  have hg0 : g ≠ 0 := fun h ↦ hw (by rw [← hg, h, zero_smul])
  have h := (hA.map φ).smul hN ((fibreEquiv φ).map_ne_zero_iff.2 hv) hg0
  rw [hg] at h
  rw [hB.eq hN hw h, QuotientAddGroup.eq]
  exact ⟨g, hg0, by abel⟩

/-- **Line classes are divisor classes**, and those trivial away from a point are the multiples
of that of the point. -/
theorem exists_divisorClassEquiv :
    letI := functionFieldAlgebra f
    haveI := isCurveField f
    ∃ e : Additive X.LineClass ≃+ CurveField.DivisorClass k X.functionField,
      ∀ (y : closedPoints X), Nonempty (punctured y) → ∀ a : X.LineClass,
        Scheme.LineClass.pullback (punctured y).ι a = 1 ↔
          e (Additive.ofMul a) ∈ AddSubgroup.zmultiples
            ((Finsupp.single (toPlace f y) (1 : ℤ) : Place k X.functionField →₀ ℤ) :
              CurveField.DivisorClass k X.functionField) := by
  classical
  let _ := functionFieldAlgebra f
  have := isCurveField f
  have hex : ∀ a : X.LineClass, ∃ d : CurveField.DivisorClass k X.functionField,
      ∀ M hM (v : GenericFibre M) D, Scheme.LineClass.mk M hM = a → v ≠ 0 →
        IsDivisorOf f M v D → (D : CurveField.DivisorClass k X.functionField) = d := fun a => by
    obtain ⟨M, hM, rfl⟩ := Scheme.LineClass.mk_surjective a
    have hM' := hasLineFrames_of_isInvertible hM
    have := Module.nontrivial_of_finrank_pos (R := X.functionField) (M := GenericFibre M)
      (by rw [hM'.finrank_eq_one]; exact one_pos)
    obtain ⟨v, hv⟩ := exists_ne (0 : GenericFibre M)
    obtain ⟨D, hD⟩ := exists_isDivisorOf f hM' hv
    exact ⟨D, fun N hN w E he hw hE => mk_eq_mk_of_iso f hM'
      (Scheme.LineClass.mk_eq_mk_iff.1 he).some hw hv hE hD⟩
  choose d hd using hex
  have hsheaf : ∀ D : Place k X.functionField →₀ ℤ,
      ∃ hM : (divisorFamily f D).sheaf.IsInvertible, d (Scheme.LineClass.mk _ hM) = D := fun D => by
    obtain ⟨hF, v, hv, hD⟩ := exists_isDivisorOf_divisorFamily f D
    have hM := Scheme.Modules.isInvertible_of_frames fun x => by
      obtain ⟨U, hx, t, ht⟩ := hF x
      exact ⟨U, hx, t, ht⟩
    exact ⟨hM, (hd _ _ hM v D rfl hv hD).symm⟩
  have hrep : ∀ a : X.LineClass, ∃ M hM, ∃ (v : GenericFibre M) (D : Place k X.functionField →₀ ℤ),
      Scheme.LineClass.mk M hM = a ∧ v ≠ 0 ∧ IsDivisorOf f M v D := fun a => by
    obtain ⟨M, hM, rfl⟩ := Scheme.LineClass.mk_surjective a
    have hM' := hasLineFrames_of_isInvertible hM
    have := Module.nontrivial_of_finrank_pos (R := X.functionField) (M := GenericFibre M)
      (by rw [hM'.finrank_eq_one]; exact one_pos)
    obtain ⟨v, hv⟩ := exists_ne (0 : GenericFibre M)
    obtain ⟨D, hD⟩ := exists_isDivisorOf f hM' hv
    exact ⟨M, hM, v, D, rfl, hv, hD⟩
  have hmul : ∀ a b, d (a * b) = d a + d b := fun a b => by
    obtain ⟨M, hM, v, D, rfl, hv, hD⟩ := hrep a
    obtain ⟨N, hN, w, E, rfl, hw, hE⟩ := hrep b
    obtain ⟨z, hz, hzD⟩ := exists_isDivisorOf_tensorObj (hasLineFrames_of_isInvertible hM)
      (hasLineFrames_of_isInvertible hN) hv hw hD hE
    rw [← hd _ _ hM v D rfl hv hD, ← hd _ _ hN w E rfl hw hE, ← QuotientAddGroup.mk_add]
    exact (hd _ _ (hM.tensorObj hN) z _ (Scheme.LineClass.mk_mul_mk hM hN).symm hz hzD).symm
  have hinj : Function.Injective d := fun a b hab => by
    obtain ⟨M, hM, v, D, rfl, hv, hD⟩ := hrep a
    obtain ⟨N, hN, w, E, rfl, hw, hE⟩ := hrep b
    rw [← hd _ _ hM v D rfl hv hD, ← hd _ _ hN w E rfl hw hE] at hab
    obtain ⟨g, hg, hgA⟩ : -D + E ∈ CurveField.principalDivisors k X.functionField :=
      QuotientAddGroup.eq.1 hab
    have h := hD.smul (hasLineFrames_of_isInvertible hM) hv hg
    rw [hgA, neg_add_cancel_comm] at h
    exact Scheme.LineClass.mk_eq_mk_iff.2 (nonempty_iso_of_isDivisorOf
      (hasLineFrames_of_isInvertible hM) (hasLineFrames_of_isInvertible hN)
      (smul_ne_zero hg hv) hw h hE)
  have hsurj : Function.Surjective d := fun c => by
    obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨_, h⟩ := hsheaf D
    exact ⟨_, h⟩
  refine ⟨{ Additive.toMul.trans (Equiv.ofBijective d ⟨hinj, hsurj⟩) with
    map_add' := fun a b => hmul a.toMul b.toMul }, fun y hne a => ⟨fun ha => ?_, ?_⟩⟩
  · obtain ⟨M, hM, rfl⟩ := Scheme.LineClass.mk_surjective a
    rw [Scheme.LineClass.pullback_mk, Scheme.LineClass.mk_eq_one_iff] at ha
    obtain ⟨v, n, hv, hD⟩ :=
      exists_isDivisorOf_single f (hasLineFrames_of_isInvertible hM) y ha.some hne
    refine ⟨n, ?_⟩
    change n • _ = d (Scheme.LineClass.mk M hM)
    rw [← hd _ _ hM v _ rfl hv hD, ← QuotientAddGroup.mk_zsmul, Finsupp.smul_single_one]
  · rintro ⟨n, hn⟩
    change n • _ = d a at hn
    rw [← QuotientAddGroup.mk_zsmul, Finsupp.smul_single_one] at hn
    obtain ⟨hM, h⟩ := hsheaf (Finsupp.single (toPlace f y) n)
    rw [← hinj (h.trans hn), Scheme.LineClass.pullback_mk, Scheme.LineClass.mk_eq_one_iff]
    exact nonempty_pullback_divisorFamily_single f y n

end LanglandsSpectral.RankOne

end
