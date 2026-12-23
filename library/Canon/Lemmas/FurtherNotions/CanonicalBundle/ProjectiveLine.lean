import Canon.Lemmas.ClassicalLanglands.CurveBridge.Degree
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Omega
import Canon.Lemmas.LanglandsStatement.Whittaker.LineFrames
import Canon.Lemmas.SatakeTheory.CohomologyNotions.ProjectiveLineTwist
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# The canonical bundle of the projective line

On the two charts of the projective line the differentials of the coordinates are frames of the
canonical bundle. On the overlap the coordinates are inverse to each other, so the frames change by
minus the square of a coordinate, and the canonical bundle is `𝒪(-2)`.

## Main results

* `FurtherNotions.isTrivializingSection_canonicalDifferential`: the differential of the coordinate of a
  line is a frame.
* `FurtherNotions.res_canonicalDifferential`: the rule `dy = -y² dx` where `x y = 1`.
* `FurtherNotions.nonempty_canonicalBundle_projectiveLine_iso`: the canonical bundle is `𝒪(-2)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Module Opposite Polynomial
  TopologicalSpace
open AlgebraicGeometry.Scheme (canonicalBundle canonicalDifferential)
open ClassicalLanglands.CurveBridge LanglandsStatement SatakeTheory

namespace FurtherNotions

/-- The differentials of a ring isomorphic to the polynomials in one variable have the differential
of the coordinate as a basis. -/
theorem exists_basis_differentials {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
    (e : k[X] ≃ₐ[k] B) :
    ∃ b : Basis Unit B Ω[B⁄k], b () = KaehlerDifferential.D k B (e X) := by
  let _ : Algebra k[X] B := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k k[X] B := .of_algebraMap_eq fun c ↦ (e.commutes c).symm
  let e' : k[X] ≃ₐ[k[X]] B := { e with commutes' := fun _ ↦ rfl }
  have : Algebra.FormallyEtale k[X] B := .of_equiv e'
  let b : Basis Unit k[X] Ω[k[X]⁄k] :=
    (Basis.singleton Unit k[X]).map (KaehlerDifferential.polynomialEquiv k).symm
  refine ⟨(b.baseChange B).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] B), ?_⟩
  rw [Basis.map_apply, Basis.baseChange_apply, Basis.map_apply, Basis.singleton_apply,
    KaehlerDifferential.polynomialEquiv_symm, one_smul,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  rfl

section Curve

variable {k : Type u} [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 f]

/-- On an affine open whose functions are the polynomials in a coordinate, the differential of the
coordinate is a frame of the canonical bundle. -/
theorem isTrivializingSection_canonicalDifferential {U : Y.Opens} (hU : IsAffineOpen U)
    (e : letI := (constants f U).toAlgebra; k[X] ≃ₐ[k] Γ(Y, U)) :
    (canonicalBundle f).IsTrivializingSection (canonicalDifferential f U
      (letI := (constants f U).toAlgebra; e X)) := by
  let _ := (constants f U).toAlgebra
  obtain ⟨b, hb⟩ := exists_basis_differentials e
  have h := isFrame_toOmega f hU (b.reindex (Equiv.ofUnique Unit (Fin 1)))
  rw [canonicalDifferential_eq]
  refine IsFrame.isTrivializingSection_single ?_
  convert h using 2
  simp only [Basis.coe_reindex, Function.comp_apply]
  exact congrArg _ hb.symm

/-- For functions with `a b = 1` one has `db = -b² da`. -/
theorem canonicalDifferential_eq_neg_sq_smul {U : Y.Opens} {a b : Γ(Y, U)} (h : a * b = 1) :
    canonicalDifferential f U b = -(b ^ 2 • canonicalDifferential f U a) := by
  have h0 : canonicalDifferential f U (a * b) = 0 := by
    rw [h]
    exact f.relativeDifferentialsSheafDerivation.d_one _
  have h1 : canonicalDifferential f U (a * b) =
      a • canonicalDifferential f U b + b • canonicalDifferential f U a :=
    f.relativeDifferentialsSheafDerivation.d_mul a b
  have h2 := congrArg (b • ·) (h1.symm.trans h0)
  simp only [smul_add, smul_zero, ← mul_smul, ← sq] at h2
  rw [mul_comm b a, h, one_smul] at h2
  exact eq_neg_of_add_eq_zero_left h2

/-- Where functions `a` and `b` on two opens satisfy `a b = 1` one has `db = -b² da`. -/
theorem res_canonicalDifferential {U V W : Y.Opens} (hU : W ≤ U) (hV : W ≤ V) {a : Γ(Y, U)}
    {b : Γ(Y, V)} (h : resRing hU a * resRing hV b = 1) :
    sectionRes (canonicalBundle f) hV (canonicalDifferential f V b) =
      -(resRing hV b ^ 2 • sectionRes (canonicalBundle f) hU (canonicalDifferential f U a)) := by
  have hd : ∀ {U : Y.Opens} (h : W ≤ U) (a : Γ(Y, U)), canonicalDifferential f W (resRing h a) =
      sectionRes (canonicalBundle f) h (canonicalDifferential f U a) := fun h a ↦
    f.relativeDifferentialsSheafDerivation.d_map (homOfLE h).op a
  rw [← hd, ← hd]
  exact canonicalDifferential_eq_neg_sq_smul f h

variable {f}

/-- The opposite of a frame of one member is a frame. -/
theorem isTrivializingSection_neg {M : Y.Modules} {U : Y.Opens} {t : Γ(M, U)}
    (ht : M.IsTrivializingSection t) : M.IsTrivializingSection (-t) := fun W h ↦ by
  convert (ht W h).comp (Equiv.neg _).bijective using 1
  funext a
  rw [map_neg, smul_neg, Function.comp_apply, Equiv.neg_apply, neg_smul]

/-- A curve with two charts on which the differentials of the coordinates are frames has canonical
bundle `𝒪(-2)`. -/
theorem nonempty_canonicalBundle_iso_of_charts (D : ProjectiveChartData f) {i j : D.index}
    (hij : ∀ l, l = i ∨ l = j)
    (hi : (canonicalBundle f).IsTrivializingSection (canonicalDifferential f _ (D.ratio i j)))
    (hj : (canonicalBundle f).IsTrivializingSection (canonicalDifferential f _ (D.ratio j i))) :
    Nonempty (canonicalBundle f ≅ dual (D.twist 2)) := by
  have hr (i j : D.index) : resRing (inf_le_left : D.chart i ⊓ D.chart j ≤ _) (D.ratio i j) *
      resRing (inf_le_right : D.chart i ⊓ D.chart j ≤ _) (D.ratio j i) = 1 :=
    (D.ratio_mul i j i).trans (by rw [D.ratio_self, map_one])
  obtain ⟨t, ht, hu⟩ := exists_dual_frames (M := D.twist 2) (U := D.chart) (e := D.twistGenerator 2)
    (u := fun i j ↦ (Units.mkOfMulEqOne _ _ (hr i j)) ^ 2)
    (fun i _ h ↦ D.bijective_smul_twistGenerator 2 h) fun i j ↦ by
      refine (D.res_twistGenerator 2 inf_le_left inf_le_right).trans ?_
      rw [map_pow]
      rfl
  let U : Bool → Y.Opens | false => D.chart i | true => D.chart j
  let e : ∀ b, Γ(canonicalBundle f, U b)
    | false => canonicalDifferential f _ (D.ratio i j)
    | true => -canonicalDifferential f _ (D.ratio j i)
  let g : ∀ b, Γ(dual (D.twist 2), U b) | false => t i | true => t j
  have hU : ∀ x : Y, ∃ b, x ∈ U b := fun x ↦ by
    obtain ⟨l, hl⟩ := Opens.mem_iSup.1 (D.iSup_chart.ge (show x ∈ (⊤ : Y.Opens) from trivial))
    obtain rfl | rfl := hij l
    exacts [⟨false, hl⟩, ⟨true, hl⟩]
  have hinv (i j : D.index) :
      (((Units.mkOfMulEqOne _ _ (hr i j) ^ 2)⁻¹ : Γ(Y, D.chart i ⊓ D.chart j)ˣ) :
        Γ(Y, D.chart i ⊓ D.chart j)) = resRing inf_le_right (D.ratio j i) ^ 2 := by
    rw [← inv_pow]
    rfl
  simp only [hinv] at hu
  obtain ⟨φ, -⟩ := exists_iso_of_trivializingSections hU (e := e) (f := g)
    (fun | false => hi | true => isTrivializingSection_neg hj) (fun | false => ht i | true => ht j)
    fun
      | false, false => ⟨1, by rw [one_smul], by rw [one_smul]⟩
      | true, true => ⟨1, by rw [one_smul], by rw [one_smul]⟩
      | false, true => ⟨_, by
          change sectionRes _ _ (-_) = _ • sectionRes _ _ _
          rw [map_neg, res_canonicalDifferential f _ _ (hr i j), neg_neg], hu i j⟩
      | true, false => ⟨_, by
          change sectionRes _ _ _ = _ • sectionRes _ _ (-_)
          rw [map_neg, res_canonicalDifferential f _ _ (hr j i), smul_neg], hu j i⟩
  exact ⟨φ⟩

end Curve

/-- **The canonical bundle of the projective line is `𝒪(-2)`.** -/
theorem nonempty_canonicalBundle_projectiveLine_iso (k : Type u) [Field k] :
    Nonempty (canonicalBundle (projectiveLine k).hom ≅
      dual ((projectiveSpaceChartData 1 k).twist 2)) := by
  have h (i : Fin 2) : (canonicalBundle (projectiveLine k).hom).IsTrivializingSection
      (canonicalDifferential (projectiveLine k).hom _ (coordinateRatio 1 k i (i + 1))) :=
    (congrArg (fun a ↦ (canonicalBundle (projectiveLine k).hom).IsTrivializingSection
      (canonicalDifferential (projectiveLine k).hom _ a)) (chartFunctions_X k i)).mp
        (isTrivializingSection_canonicalDifferential (projectiveLine k).hom
          ((projectiveLineCharts k).isAffineOpen_chart i) (chartFunctions k i))
  exact nonempty_canonicalBundle_iso_of_charts (projectiveLineCharts k) (i := (0 : Fin 2))
    (j := (1 : Fin 2)) (by decide : ∀ l : Fin 2, l = 0 ∨ l = 1) (h 0) (h 1)

end FurtherNotions

end
