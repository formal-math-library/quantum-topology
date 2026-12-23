/-
Lemmas only: the sign of the slices at the glued zeros above the neck of a plumbed family.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.DiagramSpace
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.NearlySymmetric
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.FromCuts
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.NearValue
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.Proofs.CutPieces
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.Proofs.RigidPieces
import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.Plumbing

/-!
# The upper neck law

In a regular plumbed family the bijective slices at the glued zeros of two rigid triangles above
the neck have, in the orientation transported in the frames of the quadruple, the product of the
signs of the two triangles (Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, Theorem 8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.hasNeckSign_upper`: the law.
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
  {x : D.Generator i j} {y : D.Generator j l} {w : D.Generator i l} {z : D.Generator l o}
  {v : D.Generator i o}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x.1 y.1 z.1 v.1 M)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {s : (Fin D.d → ℝ) → (Fin D.d → ℝ) → SignFunction D.d}
  {sgn : (Fin D.d → ℝ) → (Fin D.d → ℝ) → (Fin D.d → ℝ) → SignFunction D.d}
  {sgnR : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  {Pab Pbc Pac Pcd Pad : Set D.PathOn}
  {oab : CoherentOrientation Pab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation Pbc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac oac' : CoherentOrientation Pac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {ocd : CoherentOrientation Pcd (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))}
  {oad : CoherentOrientation Pad (torus (range ∘ D.curve i)) (torus (range ∘ D.curve o))}
  {Kabc Kacd : Set D.FamilyOn}
  {H₁ : Set ↥(torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j))}
  {H₂ : Set ↥(torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve l))}
  (o₁ : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) Kabc H₁)
  (o₂ : TriangleOrientation oac' ocd oad (J i l) (J l o) (J i o) Kacd H₂)
  {ψ₁ : D.TriClass x y w} {ψ₂ : D.TriClass w z v}
  {u₁ u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

include hJ hij hjl hlo hPl he hS hF in
/-- **The law at the upper neck.**  At the glued zeros of two rigid triangles the sign of the
bijective slice is the product of the signs of the triangles. -/
theorem hasNeckSign_upper (hsgn : IsTriangleSignSystem s sgn)
    (hsR : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgnR φ))
    (hone : ∀ (a b m c e : Fin D.d → ℝ), IsGeneric a → IsGeneric b → IsGeneric m → IsGeneric c →
      IsGeneric e → IsNeckSign a b m c e (sgn a b m) (sgn m c e)
        (fun S => sgnR ![a, b, c, e] (2 * (S : ℝ)) (neckHeight_le S)) fun _ => 1)
    (hk₁ : K₁ ∈ Kabc) (hk₂ : K₂ ∈ Kacd)
    (ho₁ : ∀ r f, o₁.sign ψ₁ K₁ r f = triangleOrientationSign sgn F.abc x.1 y.1 w.1 K₁ r f)
    (ho₂ : ∀ r f, o₂.sign ψ₂ K₂ r f = triangleOrientationSign sgn F.acd w.1 z.1 v.1 K₂ r f)
    (hu₁ : u₁ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₁ ψ₁)
    (hu₂ : u₂ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₂ ψ₂)
    {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ₁ Ψ₂ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W₁ W₂ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    {Q : Bool → PuncturedPiece (CR.realSubspace D.d) isSpaced_zero 4 (Fin 0 → ℝ)}
    (hQ : IsNeckPieces (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x.1 y.1 w.1 z.1 v.1 K₁ K₂ u₁ u₂
      Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R Q)
    (hplumb : IsPlumbable R puncturedTriangle puncturedTriangle K₁ K₂ (J i l)) :
    HasNeckSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr M
      (rectangleOrientation Jr F sgnR x.1 y.1 z.1 v.1) Φ₁ Φ₂ Ψ₁ Ψ₂
      (fun S => rectangleFamily S K₁ K₂) (ρ / 2) Q
      (o₁.triangleSign K₁ ψ₁ u₁ * o₂.triangleSign K₂ ψ₂ u₂) := by
  have hil := hij.trans hjl
  have hio := hil.trans hlo
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] c) := fun c => by fin_cases c <;> exact hJ _ _
  have hφ : ∀ k, IsGenericEnds (F.angles x.1 y.1 z.1 v.1 k) :=
    F.isGenericEnds_angles x.2 y.2 z.2 v.2
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hsm : ∀ a k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => D.curve a k (Circle.exp t) :=
    fun a k => (D.curve_isSmoothEmbedding a k).contMDiff.comp contMDiff_circleExp
  have htamed : ∀ {a b c : Fin N} {A B C' : D.PathOn} {K : D.FamilyOn},
      IsTriangleFamily (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c) Δ.marked
        Δ.nearDiagonal Δ.metric A B C' T K →
      IsTamedTriangleFamily (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
        (torus (range ∘ D.curve c)) K := fun {a b c} _ _ _ _ hK =>
    isTamedTriangleFamily_of_isTriangleFamily (D.isCurveFamily_curve a) (D.isCurveFamily_curve b)
      (D.isCurveFamily_curve c) (hsm a) (hsm b) (hsm c) hK
  have hS₁ := isTriangleSetting_family Δ hij.ne hjl.ne (hJ i j) (hJ j l) (hJ i l) hPl.first he
    (x := x) (y := y) (v := w)
  have hS₂ := isTriangleSetting_family Δ hil.ne hlo.ne (hJ i l) (hJ l o) (hJ i o) hPl.second he
    (x := w) (y := z) (v := v)
  have hρ0 := hQ.joined.fst.radius_pos
  have hρ2 : ρ / 2 < ρ := half_lt_self hρ0
  have hQ₁ : IsRigidPiece o₁ K₁ ψ₁ u₁ Φ₁ ρ (ρ / 2) (Q false) :=
    isRigidPiece_of_nondegenerate o₁ hp hp' hk₁ hS₁ hQ.joined.fst hu₁ (hQ.nondegenerate false)
      (hQ.radius_eq false) hρ2 hQ.lead_fst hQ.zero_fst hQ.sol_fst fun ξ hξ =>
      (isTriangleSpace_triangleModuli Δ hij.ne hjl.ne hil.ne hp hp' (hJ i j) (hJ j l) (hJ i l)
        hPl.first he ψ₁).good _ _ _ _ _ _ hQ.joined.fst ⟨u₁, hu₁⟩ ξ hξ
  have hQ₂ : IsRigidPiece o₂ K₂ ψ₂ u₂ Φ₂ ρ (ρ / 2) (Q true) :=
    isRigidPiece_of_nondegenerate o₂ hp hp' hk₂ hS₂ hQ.joined.snd hu₂ (hQ.nondegenerate true)
      (hQ.radius_eq true) hρ2 hQ.lead_snd hQ.zero_snd hQ.sol_snd fun ξ hξ =>
      (isTriangleSpace_triangleModuli Δ hil.ne hlo.ne hio.ne hp hp' (hJ i l) (hJ l o) (hJ i o)
        hPl.second he ψ₂).good _ _ _ _ _ _ hQ.joined.snd ⟨u₂, hu₂⟩ ξ hξ
  have hR := hQ.joined.fst.time_nonneg
  have hlarge : ∀ S > max (b / 2) R, ∀ p, (2 * S, p) ∈ rectangleDomain →
      Jr (2 * S, p) = rectangleFamily S K₁ K₂ p := fun S hS p hp => by
    simpa using (hPl.large (2 * S) (by linarith [le_max_left (b / 2) R])).2 p hp
  refine hasNeckSign_of_cuts Δ hij.ne hjl.ne hlo.ne hio.ne hP hPl.family.moved hS hF
    (fun k => hsR _ (hφ k)) hφ hQ le_rfl (hQ.hasNeckCoefficients hplumb) hlarge fun ε hε => ?_
  obtain ⟨m, hm, hcuts⟩ := eventually_exists_cut Q hε
  obtain ⟨η₁, η₂, N₀, S, k₁, k₂, G₁, G₂, hN, hRN, hRS, ⟨hη₁, hη₂⟩, hle, hzero, hd₁, hd₂, hr₁, hr₂,
      hG₁, hG₂, hfS, hGS, hb₁, hb₂, hval⟩ :=
    exists_cut_pieces o₁ o₂ (F := F) hQ.joined hp hp' hsgn hF hk₁ hk₂ (htamed hPl.first)
      (htamed hPl.second) hS₁ hS₂ ho₁ ho₂ hu₁ hu₂ hQ₁ hQ₂ hρ2 hm
  have hmain := eventually_rectangleOrientation_glue_near Δ hP hPl.family.moved hS hF hQ.joined
    (sgnR := sgnR) hsgn.isModelSign hsR hφ hone (htamed hPl.first).settled
    (htamed hPl.second).settled hQ.radius_eq hρ2 hQ.lead_fst hQ.zero_fst hQ.lead_snd hQ.zero_snd
    (hQ.hasNeckCoefficients hplumb) hlarge hr₁ hr₂ hG₁ hG₂
    (fun p => ⟨(hle p).1.trans_lt (by linarith), (hle p).2.trans_lt (by linarith)⟩)
    ⟨hη₁.1.2.1, hη₂.1.2.1⟩
    (fun p _ hp => by
      rcases p with ⟨s, t⟩
      rcases hp with rfl | rfl
      exacts [⟨(hη₁.2 t).1, (hη₂.2 t).1⟩, ⟨(hη₁.2 t).2, (hη₂.2 t).2⟩])
    hN hRN (fun p _ hp => hzero p hp) hfS hGS hRS
    ((hcuts η₁ η₂ N₀ (ρ / 2 / 2) ρ hN (by linarith) hη₁ hη₂ hle hzero hd₁ hd₂).mono
      fun S' hS' hL hh => let ⟨_, ζ', _, _, hd, hrep⟩ := hS' hL hh; ⟨ζ', hrep, hd⟩) hb₁ hb₂
  filter_upwards [hmain, hcuts η₁ η₂ N₀ (ρ / 2 / 2) ρ hN (by linarith) hη₁ hη₂ hle hzero hd₁ hd₂]
    with S' hS' hcut hL hh
  obtain ⟨ζ, ζ', hζ', hd, hdec, hrep⟩ := hcut hL hh
  exact ⟨ζ, ζ', hζ', hd, hdec, fun hfr => (hS' hh ζ' hrep hdec hfr).trans hval⟩

end FloerTheory.RectangleSigns

end
