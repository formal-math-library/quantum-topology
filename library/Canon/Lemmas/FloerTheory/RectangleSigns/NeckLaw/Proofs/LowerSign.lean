/-
Lemmas only: the sign of the slices at the glued zeros at the lower neck of a plumbed family.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.EndSigns.Proofs.Necks
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.FromCuts
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.NearValue
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.SettledCut
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.Proofs.CutPieces
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.Proofs.RigidPieces

/-!
# The lower neck law

In a regular plumbed family read in the turned coordinates the bijective slices at the glued zeros
of two rigid triangles at the lower neck have, in the orientation transported in the turned frames,
the sign of the first triangle times that of the second rotated twice (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 8.16, with
signs).

## Main results

* `FloerTheory.RectangleSigns.hasNeckSign_lower`: the law.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Metric Filter MeasureTheory SingularInstanton HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation hiding frameStructure
open FloerAnalysis.Punctured (PuncturedPiece PuncturedSections rep)
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (TriangleOrientation triangleSections)
open FloerTheory.SignedRectangles (IsPlumbing)

noncomputable section

namespace FloerTheory.RectangleSigns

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
  {x : D.Generator i j} {θ : D.Generator j l} {θ' : D.Generator l o} {w : D.Generator j o}
  {v : D.Generator i o}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve j) (D.curve l) (D.curve o) (D.curve i) (turnedFamily Jr) θ.1 θ'.1
    v.1 x.1 M)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {s : (Fin D.d → ℝ) → (Fin D.d → ℝ) → SignFunction D.d}
  {sgn : (Fin D.d → ℝ) → (Fin D.d → ℝ) → (Fin D.d → ℝ) → SignFunction D.d}
  {sgnR : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  {Pjl Plo Pjo : Set D.PathOn}
  {ojl : CoherentOrientation Pjl (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {olo : CoherentOrientation Plo (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))}
  {ojo : CoherentOrientation Pjo (torus (range ∘ D.curve j)) (torus (range ∘ D.curve o))}
  {Kbcd : Set D.FamilyOn} {G₃ : Set ↥(torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l))}
  (o₃ : TriangleOrientation ojl olo ojo (J j l) (J l o) (J j o) Kbcd G₃)
  {ψ₃ : D.TriClass θ θ' w} {ψ₄ : D.TriClass x w v}
  {u₃ U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

include hJ hij hjl hlo hPl he hS hF in
/-- **The law at the lower neck.**  At the glued zeros of two rigid triangles the sign of the
bijective slice in the turned coordinates is the sign of the first triangle times the sign of the
empty border at the second rotated twice. -/
theorem hasNeckSign_lower (hs : IsSignSystem s) (hins : IsNormalised s)
    (hsgn : IsTriangleSignSystem s sgn)
    (hsR : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgnR φ))
    (hone : ∀ (a b m c e : Fin D.d → ℝ), IsGeneric a → IsGeneric b → IsGeneric m → IsGeneric c →
      IsGeneric e → IsNeckSign a b m c e (sgn a b m) (sgn m c e)
        (fun S => sgnR ![a, b, c, e] (2 * (S : ℝ)) (neckHeight_le S)) fun _ => 1)
    (hk₃ : K₃ ∈ Kbcd)
    (ho₃ : ∀ r f, o₃.sign ψ₃ K₃ r f = triangleOrientationSign sgn F.bcd θ.1 θ'.1 w.1 K₃ r f)
    (hu₃ : u₃ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₃ ψ₃)
    (hU : U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₄ ψ₄)
    {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ₁ Ψ₂ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W₁ W₂ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R R₀ B : ℝ}
    {Q : Bool → PuncturedPiece (CR.realSubspace D.d) isSpaced_zero 4 (Fin 0 → ℝ)}
    (hQ : IsNeckPieces (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i)) θ.1 θ'.1 w.1 v.1 x.1 K₃
      (rotateFamily (rotateFamily K₄)) u₃ (turnedUpperTriangle U) Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R Q)
    (hR₀ : R + 1 ≤ R₀)
    (hco : HasNeckCoefficients Q Φ₁ Φ₂ (fun S ζ => turnedFamily Jr (2 * S, ζ)) R₀ B) :
    HasNeckSign (D.curve j) (D.curve l) (D.curve o) (D.curve i) (turnedFamily Jr) M
      (rectangleOrientation (turnedFamily Jr) F.turned sgnR θ.1 θ'.1 v.1 x.1) Φ₁ Φ₂ Ψ₁ Ψ₂
      (fun S ζ => turnedFamily Jr (2 * S, ζ)) (ρ / 2) Q
      (o₃.triangleSign K₃ ψ₃ u₃ * triangleOrientationSign sgn F.turned.acd w.1 v.1 x.1
        (rotateFamily (rotateFamily K₄))
        (triangleRep Φ₂ (rotateFamily (rotateFamily K₄)) (rep (Q true).sol)) (noBorder D.d)) := by
  have hjo := hjl.trans hlo
  have hio := hij.trans hjo
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hP := isNearlySymmetricPathFor_turnedPaths
    (P := ![J i j, J j l, J l o, J i o]) fun c => by fin_cases c <;> exact hJ _ _
  have hF' := hF.turned
  have hφ : ∀ k, IsGenericEnds (F.turned.angles θ.1 θ'.1 v.1 x.1 k) :=
    F.turned.isGenericEnds_angles θ.2 θ'.2 ⟨v.2.2, v.2.1⟩ ⟨x.2.2, x.2.1⟩
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hsm : ∀ a k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => D.curve a k (Circle.exp t) :=
    fun a k => (D.curve_isSmoothEmbedding a k).contMDiff.comp contMDiff_circleExp
  have hK₃ := isTamedTriangleFamily_of_isTriangleFamily (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (D.isCurveFamily_curve o) (hsm j) (hsm l) (hsm o) hPl.third
  have hK₄ := isTamedTriangleFamily_of_isTriangleFamily (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve o) (hsm i) (hsm j) (hsm o) hPl.fourth
  have hK := hK₄.settled.rotateFamily_twice
  have hS₃ := isTriangleSetting_family Δ hjl.ne hlo.ne (hJ j l) (hJ l o) (hJ j o) hPl.third he
    (x := θ) (y := θ') (v := w)
  have hρ0 := hQ.joined.fst.radius_pos
  have hρ2 : ρ / 2 < ρ := half_lt_self hρ0
  have hρ4 : ρ / 4 < ρ := by linarith
  -- the first piece
  have hQ₃ : IsRigidPiece o₃ K₃ ψ₃ u₃ Φ₁ ρ (ρ / 2) (Q false) :=
    isRigidPiece_of_nondegenerate o₃ hp hp' hk₃ hS₃ hQ.joined.fst hu₃ (hQ.nondegenerate false)
      (hQ.radius_eq false) hρ2 hQ.lead_fst hQ.zero_fst hQ.sol_fst fun ξ hξ =>
      (isTriangleSpace_triangleModuli Δ hjl.ne hlo.ne hjo.ne hp hp' (hJ j l) (hJ l o) (hJ j o)
        hPl.third he ψ₃).good _ _ _ _ _ _ hQ.joined.fst ⟨u₃, hu₃⟩ ξ hξ
  obtain ⟨hW₃, hψ₃, -⟩ := id hu₃
  -- the second piece
  have hc := hQ.joined.snd
  have hWu : IsWhitneyTriangle (torus (range ∘ D.curve j)) (torus (range ∘ D.curve o))
      (torus (range ∘ D.curve i)) w.1 v.1 x.1 (turnedUpperTriangle U) :=
    (turnedUpper_mem_triangleModuli
      (fun z hz => (hPl.fourth.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩) hU).choose
  obtain ⟨hUsm, hUx, hUy, hUv⟩ :=
    Δ.triangle_regularity hij.ne hjo.ne hio.ne (hJ i j) (hJ j o) (hJ i o) hPl.fourth hU
  obtain ⟨hle, hbij⟩ :=
    bijective_fderiv_of_isNondegenerate (hQ.nondegenerate true) hQ.lead_snd hQ.zero_snd
  have hle' : ∀ q, ‖rep (Q true).sol q‖ ≤ ρ / 4 :=
    fun q => (hle q).trans_eq (by rw [hQ.radius_eq]; ring)
  have hsec : IsTriangleSection Φ₂ ρ (rep (Q true).sol) (turnedUpperTriangle U) :=
    ⟨⟨ρ / 4, hρ4, fun q _ => hle' q⟩, hQ.sol_snd⟩
  have hgood := rep_mem_triangleSections_turnedUpper hc hUsm hUx hUy hUv hsec
  obtain ⟨R', hab⟩ := Δ.exists_isPuncturedCoeff_rotateFamily_two
    (P := EuclideanSpace ℝ (Fin 0)) (F := fun _ => ⟨K₄, hPl.fourth⟩) hij.ne hjo.ne hc isOpen_univ
    fun x₀ => (contDiffOn_coefficients_family hPl.fourth.1 x₀).comp contDiff_snd.contDiffOn
      fun _ hq => hq.2
  refine hasNeckSign_of_cuts Δ hjl.ne hlo.ne hio.ne' hij.ne' hP hPl.family.moved.turned hS hF'
    (fun k => hsR _ (hφ k)) hφ hQ hR₀ hco (TJ := 0) (fun _ _ _ _ => rfl) fun ε hε => ?_
  obtain ⟨m, hm, hcuts⟩ := eventually_exists_cut Q hε
  obtain ⟨N₁, hN₁⟩ :=
    exists_cut_triangle_piece o₃ hk₃ hp hp' hS₃ hQ.joined.fst hρ2 hW₃ hψ₃ hQ₃ hm
  obtain ⟨N₂, hN₂⟩ := hK.exists_cut (F := F.turned.acd)
    (isRotatedFamily_rotateFamily_rotateFamily K₄) hK₄ hF'.2.1 hs hins hsgn hp hp' hc hab w.2
    ⟨v.2.2, v.2.1⟩ ⟨x.2.2, x.2.1⟩ hWu hsec hgood hρ4 hle' hbij hm
  set N₀ : ℝ := max (max N₁ N₂) (max 1 (R + 1))
  have hN : 1 ≤ N₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hRN : R < N₀ := (lt_add_one R).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨η₁, hη₁, hle₁, hz₁, hd₁, -, -, hr₁, hb₁, hs₁⟩ :=
    hN₁ N₀ ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨η₂, hη₂, hle₂, hz₂, hd₂, hr₂, hb₂, hs₂⟩ :=
    hN₂ N₀ ((le_max_right _ _).trans (le_max_left _ _))
  have hle₀ : ∀ q, ‖rep η₁ q‖ ≤ ρ / 2 / 2 ∧ ‖rep η₂ q‖ ≤ ρ / 2 / 2 :=
    fun q => ⟨hle₁ q, (hle₂ q).trans_eq (by ring)⟩
  have hzero : ∀ q : ℝ × ℝ, (N₀ ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N₀) →
      rep η₁ q = 0 ∧ rep η₂ q = 0 := fun q hq => ⟨hz₁ q hq, hz₂ q hq⟩
  obtain ⟨k₁, k₂, G₁, G₂, S, hRS, hG₁, hG₂, hfS, hGS, hsame⟩ :=
    exists_gauged_pieces (F := F.turned) hQ.joined hsgn hF' hK₃.settled hK
      (hS₃.coeff _ _ _ _ _ _ hQ.joined.fst).choose_spec hab hr₁ hr₂ hN hRN
      fun q _ hq => hzero q hq
  have hcut := hcuts η₁ η₂ N₀ (ρ / 2 / 2) ρ hN (by linarith) hη₁ hη₂ hle₀ hzero hd₁ hd₂
  have hmain := eventually_rectangleOrientation_glue_near Δ hP hPl.family.moved.turned hS hF'
    hQ.joined (sgnR := sgnR) hsgn.isModelSign hsR hφ hone hK₃.settled hK hQ.radius_eq hρ2
    hQ.lead_fst hQ.zero_fst hQ.lead_snd hQ.zero_snd hco (TJ := 0) (fun _ _ _ _ => rfl)
    hr₁ hr₂ hG₁ hG₂
    (fun p => ⟨(hle₀ p).1.trans_lt (by linarith), (hle₀ p).2.trans_lt (by linarith)⟩)
    ⟨hη₁.1.2.1, hη₂.1.2.1⟩
    (fun p _ hp => by
      rcases p with ⟨s, t⟩
      rcases hp with rfl | rfl
      exacts [⟨(hη₁.2 t).1, (hη₂.2 t).1⟩, ⟨(hη₁.2 t).2, (hη₂.2 t).2⟩])
    hN hRN (fun p _ hp => hzero p hp) hfS hGS hRS
    (hcut.mono fun S' hS' hL hh => (hS' hL hh).elim fun _ h =>
      h.elim fun ζ' h' => ⟨ζ', h'.2.2.2, h'.2.2.1⟩)
    hb₁ hb₂
  filter_upwards [hmain, hcut] with S' hS' hcut hL hh
  obtain ⟨ζ, ζ', hζ', hd, hdec, hrep⟩ := hcut hL hh
  refine ⟨ζ, ζ', hζ', hd, hdec, fun hfr => (hS' hh ζ' hrep hdec hfr).trans ?_⟩
  rw [hsame _ hb₂, hs₂, ← hs₁, ho₃]
  rfl

end FloerTheory.RectangleSigns

end
