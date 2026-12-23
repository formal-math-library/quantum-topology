/-
Canonical systems of orientations from one line.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Proofs.OfDegree.Transport
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.RealisedPlus
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.TurnCoordinates
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.Unroll

/-!
# Canonical systems of orientations from one line

A canonical system is one whose totally twisted homology is `ℤ[U, U⁻¹]`.  So a system is canonical
when its signed discs have one line over the Laurent polynomials, on which the variables act
trivially.

## Main result

* `FloerTheory.TwistedInfinity.isCanonicalOrientation_of_hasOneLine`
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration Manifold3
open FarFloer.Signs (restrictPaths)
open FloerAnalysis.FlavourLevels (IsImageSet)
open FloerTheory.AbsoluteGrading (IsTorsionAt)
open FloerTheory.TorsionNonvanishing
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **A system with a trivial line is canonical**: the signed discs between the generators of a
structure have one line over the Laurent polynomials in coordinates of the periodic domains, on
which the variables act trivially. -/
theorem isCanonicalOrientation_of_hasOneLine {D : AnalyticDiagram o} (hd : 0 < D.genus + 1 - 1)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (hs : D.IsAdmissibleFor .infinity s)
    {y : D.Generator} (hy : y ∈ D.spinGenerators s) {w : D.Surface}
    (hw : w ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hyw : IsTorsionAt ((pointed D hd).atPoint rfl hw) y) {b : ℕ} {p q : Fin b → D.Surface}
    (hp : ∀ i, p i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hq : ∀ i, q i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hpq : ArePeriodicCoordinates (circleSet D.lower) (circleSet D.upper) p q)
    {os : TamedSystem (pointed D hd)} (hT : {J | (data D hd).IsPath J} ⊆
      {J | FloerAnalysis.Orientation.IsTamedPath (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) J}) {χ : Laurent b →+* ℤ}
    (hχ : ∀ i, χ (laurentUnit i : (Laurent b)ˣ) = 1)
    (h : D.HoldsForGenericPath fun J => ∀ [Fintype (D.spinGenerators s)], HasOneLine χ
      (signedTwistedMatrix os J (Fin.append p q) (laurentTurns b) (D.spinGenerators s))) :
    D.IsCanonicalOrientation (restrictPaths os hT) s := by
  classical
  have hz : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (pointed D hd).w_notMem (0 : Fin 1)
  have ht (x : D.Generator) (hx : x ∈ D.spinGenerators s) (ψ : Cls D.lower D.upper x x) (μ : ℤ)
      (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ) :
      μ = 2 * classMultiplicity ψ w := by
    have := isTorsionAt_of_mem_part hyw ((mem_part_iff rfl).2
      ((SpinClass.mem_spinGenerators_iff_joined D hy).1 hx)) _
        ⟨ψ, μ, fun _ => classMultiplicity ψ w, hμ,
          fun _ => (isDomain_classMultiplicity ψ _ hw _).2 rfl, rfl⟩
    simp only [maslovDifference, Finset.univ_unique, Finset.sum_singleton] at this
    omega
  refine ⟨hs, ⟨y, hy⟩, AnalyticDiagram.holdsForGenericPath_mono
    (AnalyticDiagram.holdsForGenericPath_and h
      (AnalyticBridge.holdsForGenericPath_isRegular D hd)) fun J ⟨hJ, hr⟩ x hx => ?_⟩
  obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  have : CompactSpace D.Surface := (pointed D hd).isOfType.compactSpace
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Fintype (D.spinGenerators s) := Fintype.ofFinite _
  refine hasLaurentHomology_of_hasOneLine ha hb hab hz hw (restrictPaths os hT)
    (fun x hx y => SpinClass.mem_spinGenerators_iff_joined D hx)
    (fun x hx y hy => finite_disc_of_isAdmissibleFor hr hs hx hy) (fun x y t r hr' => ?_) hx
    (ht x hx) hp hq (hpq.areCoordinatesAt (D := pointed D hd) hp hq x) hχ ?_
  · obtain ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ := t
    exact GLUA.isClassMultiplicity_nonneg (data D hd).toNearlySymmetricData hr.1 hu hr'
      ((isDomain_classMultiplicity φ _ hr' _).2 rfl)
  · refine (congrArg (HasOneLine χ) (Matrix.ext fun y x => finsum_congr fun t => ?_)).mpr hJ
    exact congrArg (fun n : ℤ => (n : Laurent b) * _) (FarFloer.Signs.diskSign_eq_of_sign_eq
      (o := os) (o' := restrictPaths os hT) (hT hr.1) hr.1 (fun _ _ _ _ => rfl) _)

section Diffeomorphism

variable {P : PointedDiagram} (hk : P.k = 1) {D : AnalyticDiagram o} (hd : 0 < D.genus + 1 - 1)
  (e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (he : IsOrientationPreservingOn e univ)
  (hl : range (fun i => range (e ∘ P.lower i)) = range (range ∘ D.lower))
  (hu : range (fun i => range (e ∘ P.upper i)) = range (range ∘ D.upper)) {x : P.Generator}
  {y : D.Generator} {r : Fin P.d → P.Surface} {hdd : D.genus + 1 - 1 = P.d}
  (hxr : x.1 = SymmetricProductSpace.mk r)
  (hyr : y.1 = SymmetricProductSpace.mk fun i => e (r (Fin.cast hdd i)))

omit [CompactSpace Y] in
include hl hu in
/-- Points off the circles. -/
theorem mem_offCurves_iff (p : P.Surface) : e p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) ↔
    p ∈ offCurves (range ∘ P.lower) (range ∘ P.upper) := by
  show e p ∉ circleSet D.lower ∪ circleSet D.upper ↔ p ∉ circleSet P.lower ∪ circleSet P.upper
  rw [Transport.circleSet_eq_image hl, Transport.circleSet_eq_image hu, ← image_union]
  exact not_congr e.injective.mem_set_image

include hk he hl hu hxr hyr

/-- The generators of a structure are the image of a part, whatever the basepoints. -/
theorem isImageSet_spinGenerators {s : Manifold.VectorFieldClass (𝓡 3) Y}
    (hy : y ∈ D.spinGenerators s) :
    IsImageSet (D' := pointed D hd) e (part P x) (D.spinGenerators s) := by
  have hq : e.symm D.basepoint ∈ offCurves (range ∘ P.lower) (range ∘ P.upper) := by
    rw [← mem_offCurves_iff e hl hu, e.apply_symm_apply]
    exact (pointed D hd).w_notMem (0 : Fin 1)
  have : Nonempty (Fin P.k) := ⟨⟨0, by omega⟩⟩
  have := isImageSet_part (P := P.atPoint hk hq) (E := D) (hd := hd) hk e
    ⟨he, hl, hu, by
      show e '' range (fun _ => e.symm D.basepoint) = range fun _ : Fin 1 => D.basepoint
      rw [range_const, range_const, image_singleton, e.apply_symm_apply]⟩ hxr hyr hy
  have hpart : part (P.atPoint hk hq) x = part P x := Set.ext fun y =>
    (mem_part_iff (D := P.atPoint hk hq) hk).trans (mem_part_iff (D := P) hk).symm
  rwa [hpart] at this

omit [CompactSpace Y] in
/-- The image of a generator with torsion has torsion at the image of the basepoint. -/
theorem exists_isTorsionAt_atPoint (hx : IsTorsionAt P x) :
    ∃ (w : D.Surface) (hw : w ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)),
      IsTorsionAt ((pointed D hd).atPoint rfl hw) y := by
  have hw : e (P.w ⟨0, by omega⟩) ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (mem_offCurves_iff e hl hu _).2 (P.w_notMem _)
  refine ⟨_, hw, fun m hm => hx m
    ((AbsoluteGrading.hasDegreeDifference_iff_of_isPointedDiffeomorphism
      (D' := (pointed D hd).atPoint rfl hw) (e := e)
      ⟨he, hl, hu, ?_⟩ hdd hxr hyr hxr hyr m).1 hm)⟩
  have hPw : P.w = fun _ => P.w ⟨0, by omega⟩ := funext fun i => congrArg P.w (Fin.ext (by omega))
  show e '' range P.w = range fun _ : Fin 1 => e (P.w ⟨0, by omega⟩)
  have : Nonempty (Fin P.k) := ⟨⟨0, by omega⟩⟩
  rw [hPw, range_const, range_const, image_singleton]

end Diffeomorphism

end FloerTheory.TwistedInfinity
