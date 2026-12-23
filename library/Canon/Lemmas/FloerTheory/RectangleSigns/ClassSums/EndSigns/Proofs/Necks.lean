/-
Lemmas only: the clause of the frame laws at the lower neck.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.DiagramSpace
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.NearlySymmetric
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.EndSigns.RotatedValue
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.FrameOrientations
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.FramedTurns
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.RotatedSettled
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.SettledRep
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedSections
import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.Plumbing
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePieceSection

/-!
# The lower neck in the frame laws

At the lower neck of a plumbed family the second triangle is read rotated twice in the turned
frames.  Its representative in a chart family of nondegenerate pieces lies over the class, solves
the linearised equation and is framed by the empty border, so its sign is that of the triangle up
to a unit of the first corner and the sign of the turn.

## Main results

* `FloerTheory.RectangleSigns.exists_lowerPieceValue`: the value of the two pieces.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Metric Filter MeasureTheory SingularInstanton HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation hiding frameStructure
open FloerAnalysis.Punctured (PuncturedPiece PuncturedSections rep)
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (TriangleOrientation triangleSections triangleStrip
  IsOverTriangle frameStructure IsTriangleLinearization triangleOperator triangleTargets
  triangleForms)
open FloerTheory.SignedRectangles (IsPlumbing)

noncomputable section

namespace FloerTheory.RectangleSigns

/-- **The zero of a nondegenerate piece without normalisation** is small and the derivative of the
equation there is bijective. -/
theorem bijective_fderiv_of_isNondegenerate {d : ℕ} {X : Type*} [MetricSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Q : PuncturedPiece (CR.realSubspace d) isSpaced_zero p (Fin 0 → ℝ)}
    (hQ : Q.IsNondegenerate)
    (ha : ∀ q w, Q.coeff.a q w =
      triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
    (hb : ∀ q w, Q.coeff.b q w = Punctured.scaledZero {(0 : ℝ)}
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)) :
    (∀ q, ‖rep Q.sol q‖ ≤ Q.coeff.radius / 2) ∧
      Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ K) Q.sol) := by
  have hr0 := Q.coeff.radius_pos
  have hstored : ∀ ξ : PuncturedSections d isSpaced_zero p,
      ∀ᵐ z ∂puncturedMeasure {(0 : ℝ)}, Q.jets.val ξ z = rep ξ z ∧
        Q.jets.ds ξ z = ((ξ : Lp (TR.Jet d) p (puncturedMeasure {(0 : ℝ)})) z).2.1 ∧
        Q.jets.dt ξ z = ((ξ : Lp (TR.Jet d) p (puncturedMeasure {(0 : ℝ)})) z).2.2 :=
    fun ξ => by
    filter_upwards [Q.isStoredJets ξ, Punctured.rep_ae_eq ξ] with z h₁ h₂
    exact ⟨h₁.1.trans h₂, h₁.2⟩
  refine ⟨Punctured.norm_rep_le_of_ae_norm_le Q.sol (by positivity) ?_, ?_⟩
  · filter_upwards [Q.ae_norm_sol_le, Q.isStoredJets Q.sol] with z h₁ h₂
    rw [← h₂.1]
    exact h₁
  have hd : HasFDerivAt (triangleEquation (p := p) Φ K) (Q.coeff.deriv Q.jets Q.inBall) Q.sol := by
    refine Punctured.hasFDerivAt_puncturedMap_slice hstored ha hb Q.inBall
      (m := Q.coeff.radius / 2) (by positivity) ?_
    filter_upwards [Q.ae_norm_sol_le] with z hz
    linarith
  obtain ⟨e, he⟩ := hQ
  rw [hd.fderiv]
  refine ⟨fun ξ η hξη => e.injective ?_, fun f => ?_⟩
  · rw [he, he]
    exact Prod.ext hξη (Subsingleton.elim _ _)
  · obtain ⟨ξ, hξ⟩ := e.surjective (f, 0)
    exact ⟨ξ, congrArg Prod.fst ((he ξ).symm.trans hξ)⟩

variable [Fact ((1 : ℝ≥0∞) ≤ 4)] {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
  {i j l o : Fin N} {J : Fin N → Fin N → D.PathOn}
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (hij : i < j) (hjl : j < l) (hlo : l < o) {K₁ K₂ K₃ K₄ : D.FamilyOn}
  {P : ∀ {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o}, D.RectClass x y z v → Prop}
  {ς : ℝ → ℝ} {T a b : ℝ} {Jr : RectangleFields D.Surface D.d}
  (hPl : IsPlumbing Δ 4 i j l o J K₁ K₂ K₃ K₄ P ς T a b Jr)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {e : SymmetricProductSpace D.Surface D.d → E}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {x : D.Generator i j} {w : D.Generator j o} {v : D.Generator i o}
  {ψ₄ : D.TriClass x w v}
  {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

omit [FiniteDimensional ℝ E] in
include hJ hij hjl hlo hPl he hF in
/-- **The representative of the turned piece** lies over the class rotated twice, is a solution of
the linearised equation with limits of the structure and a Fredholm scaling path, and is framed by
the empty border. -/
theorem turnedPiece_facts (hU : U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₄ ψ₄)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (hc : IsTriangleChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve o))
      (torus (range ∘ D.curve i)) w.1 v.1 x.1 Φ Ψ V W ρ R)
    {Q : PuncturedPiece (CR.realSubspace D.d) isSpaced_zero 4 (Fin 0 → ℝ)}
    (hQ : Q.IsNondegenerate) (hrad : Q.coeff.radius = ρ / 2)
    (ha : ∀ q z, Q.coeff.a q z = triangleLead Φ
      (fun _ : EuclideanSpace ℝ (Fin 0) => rotateFamily (rotateFamily K₄)) q (0, z))
    (hb : ∀ q z, Q.coeff.b q z = Punctured.scaledZero {(0 : ℝ)} (triangleZero Φ
      fun _ : EuclideanSpace ℝ (Fin 0) => rotateFamily (rotateFamily K₄)) q (0, z))
    (hsol : ∀ q ∈ FloerAnalysis.triangleStrip,
      stripForm (turnedUpperTriangle U) q = Φ (q, rep Q.sol q)) :
    let r := triangleRep Φ (rotateFamily (rotateFamily K₄)) (rep Q.sol)
    IsTriangleFredholmFamily
        (triangleScalingOperator r (rotateFamily (rotateFamily K₄))) (Icc 0 1) ∧
      IsOverTriangle r (rotateFamily (rotateFamily K₄)) (rotateClass (rotateClass ψ₄)) ∧
      HasStructureEnds (frameStructure r (rotateFamily (rotateFamily K₄))) ∧
      (∀ p ∈ triangleStrip,
        r.map p = diskExtension (turnedUpperTriangle U) (HeegaardFloer.stripPoint p)) ∧
      IsTriangleLinearization r (rotateFamily (rotateFamily K₄)) ∧
      (noBorder D.d).IsFraming (triangleOperator r (rotateFamily (rotateFamily K₄)))
        (triangleSections D.d) (triangleTargets D.d) (triangleForms D.d) := by
  intro r
  have hjo := hjl.trans hlo
  have hio := hij.trans hjo
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hsm : ∀ a k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => D.curve a k (Circle.exp t) :=
    fun a k => (D.curve_isSmoothEmbedding a k).contMDiff.comp contMDiff_circleExp
  have hsq : ∀ z ∈ puncturedTriangle, ∀ q t, K₄ z q (K₄ z q t) = -t := fun z hz =>
    (hPl.fourth.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  have hK := (isTamedTriangleFamily_of_isTriangleFamily (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve o) (hsm i) (hsm j) (hsm o)
    hPl.fourth).settled.rotateFamily_twice
  have hmem := turnedUpper_mem_triangleModuli hsq hU
  obtain ⟨hWu, hcls, hball, heq⟩ := id hmem
  obtain ⟨hUsm, hUx, hUy, hUv⟩ :=
    Δ.triangle_regularity hij.ne hjo.ne hio.ne (hJ i j) (hJ j o) (hJ i o) hPl.fourth hU
  obtain ⟨hle, hbij⟩ := bijective_fderiv_of_isNondegenerate hQ ha hb
  have hρ := hc.radius_pos
  have hle' : ∀ q, ‖rep Q.sol q‖ ≤ ρ / 4 := fun q => (hle q).trans_eq (by rw [hrad]; ring)
  have hsec : IsTriangleSection Φ ρ (rep Q.sol) (turnedUpperTriangle U) :=
    ⟨⟨ρ / 4, by linarith, fun q _ => hle' q⟩, hsol⟩
  have hξ : ∃ c < ρ, ∀ q, ‖rep Q.sol q‖ ≤ c := ⟨ρ / 4, by linarith, hle'⟩
  have hgood := rep_mem_triangleSections_turnedUpper hc hUsm hUx hUy hUv hsec
  have hsm' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension (turnedUpperTriangle U))
      puncturedTriangle := contMDiffOn_rotateTriangle (contMDiffOn_rotateTriangle hUsm)
  have h0 : triangleEquation (p := 4) Φ (rotateFamily (rotateFamily K₄)) Q.sol = 0 :=
    puncturedMap_eq_zero_of_section hc
      (J := fun _ : EuclideanSpace ℝ (Fin 0) => rotateFamily (rotateFamily K₄))
      (fun z hz => rotateFamily_rotateFamily_sq hsq z (ball_subset_puncturedTriangle hz))
      hsm' heq hsec
  obtain ⟨R', hab⟩ := Δ.exists_isPuncturedCoeff_rotateFamily_two
    (P := EuclideanSpace ℝ (Fin 0)) (F := fun _ => ⟨K₄, hPl.fourth⟩) hij.ne hjo.ne hc isOpen_univ
    fun x₀ => (contDiffOn_coefficients_family hPl.fourth.1 x₀).comp contDiff_snd.contDiffOn
      fun _ hq => hq.2
  have hr : IsOverTriangle r (rotateFamily (rotateFamily K₄)) (rotateClass (rotateClass ψ₄)) :=
    hcls ▸ hK.isOverTriangle_of_section hp hp' hc hab w.2 ⟨v.2.2, v.2.1⟩ ⟨x.2.2, x.2.1⟩ hWu hsec
      hgood (show ρ / 4 < ρ by linarith) fun q _ => hle' q
  have hF' : F.turned.acd.ExtendsLocally := hF.turned.2.1
  refine ⟨hK.isTriangleFredholmFamily_scaling hF' hr, hr, hK.hasStructureEnds hr,
    fun q hq => ?_, isTriangleLinearization_settledRep hp hp' hc hab
      (isSmoothTriangleFamily_rotateFamily (isSmoothTriangleFamily_rotateFamily hPl.fourth.1))
      (rotateFamily_rotateFamily_sq hsq) hgood hξ h0,
    (hK.isFraming_noBorder hp hp' hc hab w.2 ⟨v.2.2, v.2.1⟩ ⟨x.2.2, x.2.1⟩ hWu hsec hF' hgood hξ
      hbij).1⟩
  rw [Orientation.stripPoint_eq_stripMap]
  exact (map_triangleRep q).trans (hsol q hq).symm

variable {s : (Fin D.d → ℝ) → (Fin D.d → ℝ) → SignFunction D.d}
  {sgn : (Fin D.d → ℝ) → (Fin D.d → ℝ) → (Fin D.d → ℝ) → SignFunction D.d}
  {sgnR : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  {Pij Pjl Plo Pjo Pjo' Pio : Set D.PathOn}
  {oij : CoherentOrientation Pij (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {ojl : CoherentOrientation Pjl (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {olo : CoherentOrientation Plo (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))}
  {ojo : CoherentOrientation Pjo (torus (range ∘ D.curve j)) (torus (range ∘ D.curve o))}
  {ojo' : CoherentOrientation Pjo' (torus (range ∘ D.curve j)) (torus (range ∘ D.curve o))}
  {oio : CoherentOrientation Pio (torus (range ∘ D.curve i)) (torus (range ∘ D.curve o))}
  {Kbcd Kabd : Set D.FamilyOn}
  {G₃ : Set ↥(torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l))}
  {G₄ : Set ↥(torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j))}

omit [FiniteDimensional ℝ E] in
include hJ hij hjl hlo hPl he hF in
/-- **The value at the lower neck** of the two pieces. -/
theorem exists_lowerPieceValue
    (hsys : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgnR φ))
    (hneck : ∀ (a b m c e : Fin D.d → ℝ), IsGeneric a → IsGeneric b → IsGeneric m → IsGeneric c →
      IsGeneric e → IsNeckSign a b m c e (sgn a b m) (sgn m c e)
        (fun T => sgnR ![a, b, c, e] (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1)
    (ht : IsTriangleSignSystem s sgn) (hs : IsSignSystem s) (hins : IsNormalised s)
    (hfirst : ∀ (a' a b c e : Fin D.d → ℝ), IsGeneric a' → IsGeneric a → IsGeneric b →
      IsGeneric c → IsGeneric e → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign (-1) hH ![a, b, c, e]
        ![a', b, c, e] a' a (s a' a) (sgnR ![a, b, c, e] H hH) (sgnR ![a', b, c, e] H hH)
        ((-1) ^ ((endParity a + endParity b + endParity c + endParity e) *
          (endParity a' + endParity a)).val))
    (hlast : ∀ (a b c e e' : Fin D.d → ℝ), IsGeneric a → IsGeneric b → IsGeneric c →
      IsGeneric e → IsGeneric e' → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign 1 hH ![a, b, c, e]
        ![a, b, c, e'] e e' (s e e') (sgnR ![a, b, c, e] H hH) (sgnR ![a, b, c, e'] H hH) 1)
    (o₃ : TriangleOrientation ojl olo ojo (J j l) (J l o) (J j o) Kbcd G₃)
    (o₄ : TriangleOrientation oij ojo' oio (J i j) (J j o) (J i o) Kabd G₄) (hk₄ : K₄ ∈ Kabd)
    (θ : D.Generator j l) (θ' : D.Generator l o) :
    ∃ μ : D.Generator i j → ℤ, (∀ x, μ x = 1 ∨ μ x = -1) ∧
      ∀ (x : D.Generator i j) (w : D.Generator j o) (v : D.Generator i o)
        (ψ₃ : D.TriClass θ θ' w) (ψ₄ : D.TriClass x w v),
        (∀ q g, o₄.sign ψ₄ K₄ q g =
          triangleOrientationSign sgn F.abd x.1 w.1 v.1 K₄ q g) →
        ∀ (u₃ U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
          U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₄ ψ₄ →
        ∀ {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d} {Ψ₁ Ψ₂}
          {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W₁ W₂} {ρ R : ℝ}
          {Q : Bool → PuncturedPiece (CR.realSubspace D.d) isSpaced_zero 4 (Fin 0 → ℝ)},
          IsNeckPieces (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
            (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i)) θ.1 θ'.1 w.1 v.1 x.1 K₃
            (rotateFamily (rotateFamily K₄)) u₃ (turnedUpperTriangle U) Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂
            ρ R Q →
          ∀ (n σ : ℤ), σ = 1 ∨ σ = -1 →
            IsTurnModelSign n (F.angles x.1 θ.1 θ'.1 v.1 n)
              (sgnR (F.angles x.1 θ.1 θ'.1 v.1 n))
              (sgnR (F.turned.angles θ.1 θ'.1 v.1 x.1 n)) σ →
            o₃.triangleSign K₃ ψ₃ u₃ * triangleOrientationSign sgn F.turned.acd w.1 v.1 x.1
                (rotateFamily (rotateFamily K₄))
                (triangleRep Φ₂ (rotateFamily (rotateFamily K₄)) (rep (Q true).sol))
                (noBorder D.d) =
              -σ * (μ x * (o₃.triangleSign K₃ ψ₃ u₃ * o₄.triangleSign K₄ ψ₄ U)) := by
  have hjo := hjl.trans hlo
  have hsm : ∀ a k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => D.curve a k (Circle.exp t) :=
    fun a k => (D.curve_isSmoothEmbedding a k).contMDiff.comp contMDiff_circleExp
  have hK₃ := isTamedTriangleFamily_of_isTriangleFamily (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (D.isCurveFamily_curve o) (hsm j) (hsm l) (hsm o) hPl.third
  have hK₄ := isTamedTriangleFamily_of_isTriangleFamily (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve o) (hsm i) (hsm j) (hsm o) hPl.fourth
  obtain ⟨μ, hμ, hval⟩ := exists_lowerNeckValue hsys hneck ht hs hins hfirst hlast hF hK₃ hK₄
    (fun z hz => (hPl.fourth.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩) o₃ o₄ hk₄ θ θ'
  refine ⟨μ, hμ, fun x w v ψ₃ ψ₄ ho₄ u₃ U hU {Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R Q} hQ n σ hσ hn => ?_⟩
  obtain ⟨hSc, hr, hA, hmap, hlin, hb⟩ := turnedPiece_facts hJ hij hjl hlo hPl he hF hU
    hQ.joined.snd (hQ.nondegenerate true) (hQ.radius_eq true) hQ.lead_snd hQ.zero_snd hQ.sol_snd
  exact hval x w v ψ₃ ψ₄ ho₄ u₃ U hU _ hSc hr hA hmap hlin hb n σ hσ hn

end FloerTheory.RectangleSigns

end
