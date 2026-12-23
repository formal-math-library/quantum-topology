/-
The bigraded homology of a diagram of a knot is not zero.
-/
import Canon.Lemmas.FloerApplications.Signs.SquareZero
import Canon.Lemmas.FloerAnalysis.MINUS.PointedGenericPath
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.FurtherNotions.KnotFloer.CyclesModBoundaries
import Canon.Lemmas.FurtherNotions.KnotFloer.FilteredCounts
import Canon.Lemmas.FurtherNotions.KnotFloer.HatGroup
import Canon.Lemmas.FurtherNotions.KnotFloer.ModTwo
import Canon.Lemmas.FurtherNotions.SuturedPaths.BrokenPairs
import Canon.Lemmas.FurtherNotions.SuturedPaths.DiscSigns
import Canon.Lemmas.FurtherNotions.SuturedPaths.SignedDiscs

/-!
# The bigraded homology of a diagram is not zero

Let a diagram with two basepoints have a free hat group over the integers, and let the homology of
the disks that avoid the first basepoint be not zero modulo two.  These disks do not raise the
Alexander grading, and those that keep it are the disks that avoid both basepoints.  So over every
nontrivial ring the homology of the latter is not zero in some bidegree.

## Main results

* `FurtherNotions.KnotFloer.grading_of_hatCount_ne_zero`: the gradings along a disk.
* `FurtherNotions.KnotFloer.count_eq_hatCount`: the disks that avoid both basepoints.
* `FurtherNotions.KnotFloer.exists_path_nontrivial_piece`: some bigraded part is not zero.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FarFloer FarFloer.Based

noncomputable section

namespace FurtherNotions.KnotFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  (hd : 0 < D.genus + 1 - 1)

/-- The signed number of the disks that avoid the basepoint. -/
abbrev hatCount (or : D.Orientations) (J : D.StructurePath) (x y : D.Generator) : ℤ :=
  SuturedPaths.orbitCount (D := hatDiagram D hd) or (fun _ _ _ => 1) J x y

variable (hD : D.IsAdmissible) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  (or : D.Orientations) {J : D.StructurePath} (hJ : (hatData D hd).IsPath J)
  (hr : (hatDiagram D hd).IsHatRegular p J)

include hD hp hp' hJ hr

/-- It is the signed count of the classes off the basepoint. -/
theorem hatCount_eq_signedCount (x y : D.Generator) : hatCount hd or J x y =
    CoherentOrientation.signedCount or J x y
      (SuturedPaths.Avoids (D := hatDiagram D hd) (x := x) (y := y) 1) :=
  (finsum_congr fun _ => one_mul _).trans (Signs.signedCount_eq_finsum or
    (SuturedPaths.finite_hatOrbit (hatData D hd) hp hp' (isAdmissible_hatDiagram D hd hD) hJ hr x
      y)).symm

/-- The square of the counts is zero. -/
theorem sum_hatCount_mul_hatCount [Fintype D.Generator] (x v : D.Generator) :
    ∑ y, hatCount hd or J x y * hatCount hd or J y v = 0 :=
  have := SuturedPaths.finite_hatOrbit (hatData D hd) hp hp' (isAdmissible_hatDiagram D hd hD) hJ hr
  Signs.sum_finsum_mul_finsum_eq_zero _ _
    (fun _ (s : SuturedPaths.HatOrbit (D := hatDiagram D hd) J x _) t => juxtapose s.1.1 t.1.1)
    fun χ => (finsum_congr fun _ => congrArg₂ _ (one_mul _) (one_mul _)).trans
      (SuturedPaths.finsum_hatOrbitPairs_eq_zero (hatData D hd) (fun _ h => h) or hp hp' hJ hr x v
        χ)

omit hD [Fact (1 ≤ p)] hp hp' hr in
/-- **Positivity**: a counted disk lowers the Maslov grading by one and does not raise the Alexander
grading. -/
theorem grading_of_hatCount_ne_zero {z : D.Surface}
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {M A : D.Generator → ℤ}
    (hMA : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint z M A) {x y : D.Generator} (h : hatCount hd or J x y ≠ 0) :
    M x = M y + 1 ∧ A y ≤ A x := by
  obtain ⟨t⟩ : Nonempty (SuturedPaths.HatOrbit (D := hatDiagram D hd) J x y) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact h (finsum_of_isEmpty _)
  obtain ⟨⟨φ, hw, hμ⟩, O, u, hu, -⟩ := t
  obtain ⟨J₀, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := D.exists_isNearlySymmetric
  obtain ⟨g, hg, hg0⟩ := exists_nonneg_isDomain
    (fun k => (isCompact_range ((hatDiagram D hd).isCurveFamily_lower.continuous k)).isClosed)
    (fun k => (isCompact_range ((hatDiagram D hd).isCurveFamily_upper.continuous k)).isClosed)
    D.meetsEveryRegion hV hBV hJ.2.1 hu
  have h1 := hMA.1 x y φ 1 0 hμ ((hw 0 0).2 rfl)
  have h2 := hMA.2 x y φ 0 (g z) ((hw 0 0).2 rfl) ((hg z hz _).2 rfl)
  have h3 := hg0 z hz
  constructor <;> omega

open Classical in
/-- **The disks that avoid both basepoints** are those that keep the Alexander grading. -/
theorem count_eq_hatCount {z : D.Surface} (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    {M A : D.Generator → ℤ} (hMA : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint z M A) (x y : D.Generator) :
    IsHatHomology.count SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint z J
      (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) x y =
        if A x = A y then hatCount hd or J x y else 0 := by
  have h1 : IsHatHomology.count SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint z J (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) x y =
        CoherentOrientation.signedCount or J x y fun φ =>
          AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ D.lower)
              (range ∘ D.upper) D.basepoint φ 0 ∧
            AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ D.lower)
              (range ∘ D.upper) z φ 0 :=
    finsum_congr fun φ => @finsum_eq_if _ _ _ (Classical.propDecidable _) _
  have h2 : ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y, SuturedPaths.Avoids (D := hatDiagram D hd) (x := x) (y := y) 1 φ →
        ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) z φ n
          ↔ n = A x - A y := fun φ hφ n => by
    obtain ⟨g, hg⟩ := exists_isDomain φ
    have h := hMA.2 x y φ 0 (g z) ((hφ.1 0 0).2 rfl) ((hg z hz _).2 rfl)
    exact (hg z hz n).trans (by rw [h, sub_zero])
  rw [h1]
  split_ifs with h
  · rw [hatCount_eq_signedCount hd hD hp hp' or hJ hr]
    refine congrArg _ (funext fun φ => propext ⟨fun h' => (isCounted_iff_avoids hd φ).1 h'.1,
      fun h' => ?_⟩)
    have h3 := (isCounted_iff_avoids hd φ).2 h'
    exact ⟨h3, h3.1, fun n => (h2 φ h' n).trans (by rw [h, sub_self])⟩
  · refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h' => h ?_
    have h3 := (h2 φ ((isCounted_iff_avoids hd φ).1 h'.1) 0).1 ((h'.2.2 0).2 rfl)
    omega

/-- **Modulo two** the counts are those of the hat differential. -/
theorem hatDifferential_eq_countMap :
    IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint J = countMap (ZMod 2) (hatCount hd or J) := by
  refine congrArg (Finsupp.linearCombination (ZMod 2)) (funext fun x => finsum_congr fun y =>
    congrArg (Finsupp.single y) ?_)
  have hfin := SuturedPaths.finite_hatOrbit (hatData D hd) hp hp' (isAdmissible_hatDiagram D hd hD)
    hJ hr x y
  refine Eq.trans ?_ (congrArg Int.cast (hatCount_eq_signedCount hd hD hp hp' or hJ hr x y).symm)
  refine (intCast_signedCount (a := range ∘ D.lower) (b := range ∘ D.upper) or J (x := x) (y := y)
    (fun φ => ⟨fun h => ⟨h.2, (h.1 0 0).2 rfl⟩, fun h => ⟨fun _ n => ?_, h.1⟩⟩)
    (fun φ h O hO => SuturedPaths.diskSign_eq_one_or (hatData D hd) hp hp' (fun _ h => h) or hJ h.2
      (fun u hu => SuturedPaths.isRegularDisc_of_isMaslovIndex (hatData D hd) hJ hr h.1 h.2
        one_ne_zero hu) hO)
    ((finite_range fun t : SuturedPaths.HatOrbit (D := hatDiagram D hd) J x y => t.1.1).subset
      fun φ ⟨h, O, hO⟩ => ⟨⟨⟨φ, h⟩, ⟨O, hO⟩⟩, rfl⟩)).symm
  obtain ⟨g, hg⟩ := exists_isDomain φ
  have hw := hg D.basepoint ((hatDiagram D hd).w_notMem 0)
  exact (hw n).trans (by rw [← (hw 0).1 h.2])

/-- **Some bigraded part is not zero** when the hat group over the integers is free and the homology
of the disks that avoid the basepoint is not zero modulo two. -/
theorem exists_nontrivial_piece_of_isPath (hf : Module.Free ℤ (D.integralHomology or J .hat univ))
    {z : D.Surface} (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    {M A : D.Generator → ℤ} (hMA : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint z M A)
    (h2 : ∃ v, IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint J v = 0 ∧
      v ∉ LinearMap.range (IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) D.basepoint J)) (R : Type) [CommRing R] [Nontrivial R] :
    ∃ e i, Nontrivial (IsHatHomology.piece (IsHatHomology.differential SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint z J
      (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) R) M A e i) := by
  classical
  have : Finite D.Generator := (hatDiagram D hd).finite_generator
  have := Fintype.ofFinite D.Generator
  obtain ⟨e⟩ := nonempty_integralHomology_hat_equiv hd or (J := J)
    (SuturedPaths.finite_hatOrbit (hatData D hd) hp hp' (isAdmissible_hatDiagram D hd hD) hJ hr)
    (Equiv.Set.univ D.Generator)
  have hf' : Module.Free ℤ (CyclesModBoundaries (countMap ℤ (hatCount hd or J))) :=
    Module.Free.of_equiv e.toIntLinearEquiv
  rw [hatDifferential_eq_countMap hd hD hp hp' or hJ hr] at h2
  have hg := fun x y => grading_of_hatCount_ne_zero hd or hJ hz hMA (x := x) (y := y)
  obtain ⟨m, s, h⟩ := exists_nontrivial_piece (fun x y h => (hg x y h).1)
    (fun x y h => (hg x y h).2)
    (countMap_countMap_int (sum_hatCount_mul_hatCount hd hD hp hp' or hJ hr)) hf' h2 R
  refine ⟨m, s, ?_⟩
  have : IsHatHomology.differential SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint z J
      (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) R = countMap R fun x y =>
        if A x = A y then hatCount hd or J x y else 0 :=
    congrArg (Finsupp.linearCombination R) (funext fun x => finsum_congr fun y =>
      congrArg (fun n : ℤ => Finsupp.single y (n : R)) (count_eq_hatCount hd hD hp hp' or hJ hr hz
        hMA x y))
  rw [this]
  exact h

omit hd hD [Fact (1 ≤ p)] hp hp' hJ hr in
/-- Without circles no class of disks has index one. -/
theorem not_hasClassMaslovIndex {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {m : ℕ} (hm : m = 0) {a b : Fin m → Set S}
    {u v : SymmetricProductSpace S m} (φ : WhitneyClass (torus a) (torus b) u v) :
    ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 := by
  subst hm
  have := SphereDiagram.subsingleton_symmetricProduct S
  exact fun h => one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).1 h)

omit hd hD [Fact (1 ≤ p)] hp hp' hJ hr in
/-- Without classes of index one the differential is zero. -/
theorem differential_eq_zero_of_index {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {m : ℕ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin m → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {q : (Fin m → S) → X} {a b : Fin m → Set S} {w z : S}
    {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {ε : ∀ x y : ↥(torus.model q a ∩ torus.model q b),
      WhitneyClass (torus.model q a) (torus.model q b) (x : X) y →
        Set C(Metric.closedBall (0 : ℂ) 1, X) → ℤ} {R : Type*} [CommRing R]
    (h : ∀ (x y : ↥(torus.model q a ∩ torus.model q b))
      (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) y),
      ¬ HasClassMaslovIndex q a b φ 1) :
    IsHatHomology.differential q a b w z J ε R = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  refine (Finsupp.linearCombination_single R 1 x).trans ((one_smul R _).trans
    (finsum_eq_zero_of_forall_eq_zero fun y => ?_))
  have hc : IsHatHomology.count q a b w z J ε x y = 0 := finsum_eq_zero_of_forall_eq_zero fun φ =>
    (@finsum_eq_if _ _ _ (Classical.propDecidable _) _).trans
      (if_neg fun h' => h x y φ ((h'.1.1 1).2 rfl))
  rw [hc, Int.cast_zero, Finsupp.single_zero]

omit hd hD [Fact (1 ≤ p)] hp hp' hJ hr in
/-- The second basepoint of a diagram of a knot lies off the circles. -/
theorem mem_offCurves_of_isKnotDiagram {z : D.Surface} {K : Knot.Link (𝓡 3) Y 1}
    (h : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K) :
    z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  have hmem : ∀ {c : Fin (D.genus + 1 - 1) → Circle → D.Surface},
      z ∈ curveUnion (range ∘ c) → D.inclusion z ∈ Manifold3.circleSet fun i => D.inclusion ∘ c i :=
    fun hc => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hc
      exact mem_iUnion.2 ⟨i, t, rfl⟩
  exact fun hz => (h.isPointed.2.basepoint_mem 0).2 (hz.imp hmem hmem)

omit hd [Fact (1 ≤ p)] hp hp' hJ hr in
/-- **The bigraded homology of a diagram is not zero** at some path with a given generic property,
over every nontrivial ring, if the hat group over the integers is free and the homology of the disks
that avoid the basepoint is not zero modulo two. -/
theorem exists_path_nontrivial_piece {Q : D.StructurePath → Prop} (hQ : D.HoldsForGenericPath Q)
    {z : D.Surface} (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (R : Type) [CommRing R]
    [Nontrivial R] : ∃ J, Q J ∧ (Module.Free ℤ (D.integralHomology or J .hat univ) →
      (∃ v, IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) D.basepoint J v = 0 ∧
        v ∉ LinearMap.range (IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) D.basepoint J)) →
      ∀ M A, IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) D.basepoint z M A →
        ∃ e i, Nontrivial (IsHatHomology.piece (IsHatHomology.differential SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) D.basepoint z J
          (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) R) M A e i)) := by
  by_cases hd : 0 < D.genus + 1 - 1
  · have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    have hp : (2 : ℝ≥0∞) < 3 := by norm_num
    have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
    obtain ⟨J, hQJ, hr, hJ⟩ := AnalyticBridge.exists_of_holdsForGenericPath
      (AnalyticBridge.holdsForGenericPath_and_data hd hQ
        (NearlySymmetricData.HoldsForGenericPath.and_isPath
          (SuturedPaths.holdsForGenericPath_isHatRegular (hatData D hd) hp hp')))
    exact ⟨J, hQJ, fun hf h2 M A hMA =>
      exists_nontrivial_piece_of_isPath hd hD hp hp' or hJ hr hf hz hMA h2 R⟩
  obtain ⟨J, hQJ⟩ := AnalyticBridge.exists_of_holdsForGenericPath hQ
  refine ⟨J, hQJ, fun _ ⟨v, _, hv⟩ M A _ => ?_⟩
  obtain ⟨x, -⟩ := Finsupp.ne_iff.1 (show v ≠ 0 from fun h => hv (h ▸ zero_mem _))
  have h0 : IsHatHomology.differential SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint z J
      (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) R = 0 :=
    differential_eq_zero_of_index fun _ _ φ => not_hasClassMaslovIndex (by omega) φ
  refine ⟨M x, A x, ?_⟩
  rw [h0]
  obtain ⟨e⟩ := nonempty_cyclesModBoundaries_equiv (R := R) (d := 0)
    (S := {y | M y = M x ∧ A y = A x}) (B := {y | M y = M x + 1 ∧ A y = A x})
    (fun _ _ => rfl) fun _ _ => rfl
  have : Nonempty {y | M y = M x ∧ A y = A x} := ⟨⟨x, rfl, rfl⟩⟩
  exact e.toEquiv.nontrivial

end FurtherNotions.KnotFloer
