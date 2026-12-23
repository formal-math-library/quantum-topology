import Canon.Lemmas.FloerTheory.InfinityPrime.Proofs.QuadrupleSystems
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.EndSigns.OuterParity
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.FramedTurns
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Proofs.AtTops
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DiscSignHalfTurn
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.RegularDouble
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.Proofs.LastSign
import Canon.Lemmas.HeegaardFloer.PointModel

/-!
# The laws at the ends of high rectangles for a normalised system

A rigid rectangle above the height a fifth and a disc of index one at its first or last vertex
border the spliced rectangles with the product of their signs, and the half turn of the disc
changes its sign by a unit of its two ends (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, proof of Theorem 8.16, with signs).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.exists_levels_of_high`,
  `levels_classShift_of_low`: the shifts.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.exists_halfTurnUnit`: the half turn.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.hasVertexSign_firstEnd`,
  `hasVertexSign_lastEnd`: **the laws**.
-/

open scoped Manifold ContDiff ENNReal Topology

open Set Function HeegaardFloer FloerAnalysis

open FloerAnalysis.Orientation (IsSignSystem)

open FloerTheory.SignedRectangles FloerTheory.RectangleSigns

open FarFloer.Signs (SignFunction IsNormalised isTamedPath_of_isPath)

open HeegaardFloer (CoherentOrientation)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityPrime

open _root_.FloerTheory _root_.FloerTheory.InfinityPrime

section Levels

open FarFloer.Signs (levelSum)

variable [Fact (1 ≤ (4 : ℝ≥0∞))] {D : MultiDiagram 4} (Δ : MultiAnalyticData D)
  {i j l o : Fin 4}
  {F : RectangleSigns.FramedQuadruple (d := D.d) (torus (range ∘ D.curve i))
    (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))}

omit [Fact (1 ≤ (4 : ℝ≥0∞))] in
/-- The shift of index zero is exact at levels of the parity of the dimension. -/
theorem levels_classShift_zero {x y z v : SymmetricProductSpace D.Surface D.d}
    (h : Even (levelSum F.acd.ac v - levelSum F.abc.ab x - levelSum F.abc.bc y -
      levelSum F.acd.bc z)) :
    levelSum F.acd.ac v - levelSum F.abc.ab x - levelSum F.abc.bc y - levelSum F.acd.bc z +
      2 * F.classShift x y z v 0 = 2 * D.d := by
  rw [Int.even_iff] at h
  unfold RectangleSigns.FramedQuadruple.classShift
  unfold FarFloer.Signs.levelSum at *
  omega

/-- **The levels of a high rectangle** make its index with some shift. -/
theorem exists_levels_of_high (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P c))
    {ς : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    {T₀ T₁ : Set (SymmetricProductSpace D.Surface D.d)}
    (he : IsStripTarget (E := Fin D.d → ℂ) T₀ T₁ e) (hF : F.ExtendsLocally)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {R : D.RectClass x y z v} {μ : ℤ}
    (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ)
    {q : ℝ × C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hq : q ∈ rectangleModuli J R) (h5 : 1 / 5 < q.1) :
    ∃ m : ℤ, levelSum F.acd.ac v.1 - levelSum F.abc.ab x.1 - levelSum F.abc.bc y.1 -
      levelSum F.acd.bc z.1 + 2 * m = μ + 2 * D.d := by
  have hS := isRectangleSpace_high Δ hij hjl hlo hio hP hJ he R
  obtain ⟨Φ, Ψ, ξ, hr⟩ := exists_reading_ownHeight Δ hij hjl hlo hio hP hJ
    (hS.smooth q ⟨hq, h5⟩) h5.le rfl
  obtain ⟨V, W', ρ, R', hc, hb, hξ⟩ :=
    hS.isDecayingSection Δ hij hjl hlo hio hP hJ ⟨hq, h5⟩ hr (by simpa using h5.le)
  obtain ⟨r, hρ, hle⟩ := hξ.norm_le
  obtain ⟨K₁, κ, hκ, hd⟩ := hξ.decay
  obtain ⟨m, G, hG⟩ := exists_rectangleGauge hF hc hρ hle hξ.smooth
    (fun p _ he m => Punctured.rep_mem_edge ξ he m) hκ hd
  exact ⟨m, (hG.isGaugedReading Δ hP hJ hc hξ hF hb (by simpa using h5.le)).shift_of_class Δ
    hij hjl hlo hio hP hJ hF hS x.2 y.2 z.2 v.2 hμ ⟨hq, h5⟩ hq hr⟩

/-- **The levels of a rigid rectangle below a fifth**: the shift of index minus one is exact. -/
theorem levels_classShift_of_low (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P c))
    {ς : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    {T₀ T₁ : Set (SymmetricProductSpace D.Surface D.d)}
    (he : IsStripTarget (E := Fin D.d → ℂ) T₀ T₁ e) (hF : F.ExtendsLocally)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {R : D.RectClass x y z v}
    (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1))
    {q : ℝ × C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hq : q ∈ rectangleModuli J R) (h5 : q.1 ≤ 1 / 5) :
    levelSum F.acd.ac v.1 - levelSum F.abc.ab x.1 - levelSum F.abc.bc y.1 -
      levelSum F.acd.bc z.1 + 2 * F.classShift x.1 y.1 z.1 v.1 (-1) = -1 + 2 * D.d := by
  obtain ⟨m, h⟩ := exists_levels_of_high Δ hjl hlo hio.symm hij.symm
    (isNearlySymmetricPathFor_turnedPaths hP) hJ.turned he hF.turned
    (x := y) (y := z) (z := ⟨v.1, v.2.2, v.2.1⟩) (v := ⟨x.1, x.2.2, x.2.1⟩)
    (hμ.turnClass (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve o) (D.pair i j hij).crosses (D.pair i o hio).crosses)
    (turnPair_mem hq) (fifth_lt_dualHeight hq.1 h5)
  have e : ∀ {a : Fin D.d → ℝ}, Orientation.IsGeneric a →
      ∑ r, ⌊-a r / Real.pi⌋ = -∑ r, ⌊a r / Real.pi⌋ - D.d := fun ha => by
    simp [floor_neg_div_pi fun n => ha _ n, Finset.sum_sub_distrib]
  change ∑ r, ⌊-F.abc.ab.angle x.1 r / Real.pi⌋ - ∑ r, ⌊F.abc.bc.angle y.1 r / Real.pi⌋ -
    ∑ r, ⌊F.acd.bc.angle z.1 r / Real.pi⌋ - ∑ r, ⌊-F.acd.ac.angle v.1 r / Real.pi⌋ + _ = _ at h
  rw [e (F.abc.ab.isGeneric x.1 x.2), e (F.acd.ac.isGeneric v.1 v.2)] at h
  unfold RectangleSigns.FramedQuadruple.classShift FarFloer.Signs.levelSum
  omega

end Levels

section HalfTurn

variable {D : MultiDiagram 4} (Δ : MultiAnalyticData D) {a b : Fin 4} (hab : a ≠ b)

/-- One sign for each two corners carries the signs of the discs to those of the half turned. -/
theorem exists_halfTurnUnit {s : (Fin D.d → ℝ) → (Fin D.d → ℝ) → SignFunction D.d}
    (hs : IsSignSystem s) (hins : IsNormalised s)
    {G : Orientation.FramedTori (d := D.d) (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))}
    (hG : G.ExtendsLocally) (hR : (reversedTori G).ExtendsLocally) (x y : D.Generator a b) :
    ∃ c : ℤ, IsUnit c ∧ ∀ P : D.PathOn, (Δ.pairData a b hab).IsPath P →
      (Δ.pairData b a hab.symm).IsPath (fun r => P (1 - r)) →
      ∀ (φ : D.DiscClass x y) O,
        (pathSystem Δ hs hins hab.symm hR).diskSign (x := ⟨y.1, y.2.2, y.2.1⟩)
            (y := ⟨x.1, x.2.2, x.2.1⟩) (fun r => P (1 - r)) (Duality.classEquiv φ)
            (Duality.halfTurn '' O) =
          c * (pathSystem Δ hs hins hab hG).diskSign (x := x) (y := y) P φ O := by
  have : NeZero D.d := ⟨D.d_pos.ne'⟩
  obtain ⟨c, hc, h⟩ := FloerTheory.RectangleSigns.exists_diskSign_halfTurn hs hins hG hR
    (P := {J : D.PathOn | (Δ.pairData a b hab).IsPath J})
    (P' := {J : D.PathOn | (Δ.pairData b a hab.symm).IsPath J})
    (fun _ hJ => isTamedPath_of_isPath hJ) (fun _ hJ => isTamedPath_of_isPath hJ)
    (fun J hJ => isNearlySymmetricPathFor_turnedPaths (P := fun _ => J) (fun _ => hJ) 3) x y
  exact ⟨c, Int.isUnit_iff.2 hc, fun P hP hP' φ O => h P hP hP' φ O⟩

end HalfTurn

section EndLaws

variable [Fact (1 ≤ (4 : ℝ≥0∞))] {D : MultiDiagram 4} (Δ : MultiAnalyticData D)
  {i j l o : Fin 4}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {ς : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  {W : Type*} [NormedAddCommGroup W]
  {e : SymmetricProductSpace D.Surface D.d → W} (hemb : Topology.IsEmbedding e)
  {F : RectangleSigns.FramedQuadruple (d := D.d) (torus (range ∘ D.curve i))
    (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))}
  {sgnR : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  {s : (Fin D.d → ℝ) → (Fin D.d → ℝ) → SignFunction D.d}

/-- Regular discs of a class half turned are the regular discs of the turned class. -/
theorem isRegularDisc_reversed {a b : Fin 4} {K : D.PathOn}
    {x y : D.Generator a b} {φ : D.DiscClass x y}
    (h : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.curve a))
        (torus (range ∘ D.curve b)) x.1 y.1 φ,
      TR.IsRegularDisc 4 K (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) x.1 y.1 u)
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (fun r => K (1 - r)) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) y.1 x.1 (Duality.classEquiv φ)) :
    TR.IsRegularDisc 4 (fun r => K (1 - r)) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) y.1 x.1 u := by
  have hu' := Duality.halfTurn_mem_moduliSpace 𝓘(ℝ, Fin D.d → ℂ) hu
  rw [FarFloer.Signs.classEquiv_classEquiv, show Duality.reversePath 𝓘(ℝ, Fin D.d → ℂ)
    (fun r => K (1 - r)) = K from funext fun r => congrArg K (sub_sub_cancel 1 r)] at hu'
  have := FloerAnalysis.StripTurn.isRegularDisc_halfTurn (h _ hu')
  rw [Duality.halfTurn_halfTurn] at this
  exact this

omit [Fact (1 ≤ (4 : ℝ≥0∞))] in
/-- The translates of a disc of an orbit are in its moduli. -/
theorem mem_moduliSpace_of_mem_orbit {a b : Fin 4} {K : D.PathOn} {x y : D.Generator a b}
    {φ : D.DiscClass x y}
    {O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) x.1 y.1 φ)
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hu : u ∈ O) :
    u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
      x.1 y.1 φ := by
  obtain ⟨v, hv, rfl⟩ := hO
  obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq hu
  exact translate_mem_moduliSpace hv τ

/-- **The law at the first end** of a high rigid rectangle: the sign of the rectangle times that
of the orbit of the disc. -/
theorem hasVertexSign_firstEnd (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P c))
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J)
    {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    {e' : SymmetricProductSpace D.Surface D.d → W'}
    {T₀ T₁ : Set (SymmetricProductSpace D.Surface D.d)}
    (he : IsStripTarget (E := Fin D.d → ℂ) T₀ T₁ e') (hF : F.ExtendsLocally)
    (hsys : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgnR φ))
    (hfirst : ∀ (a' a b c e : Fin D.d → ℝ), Orientation.IsGeneric a' → Orientation.IsGeneric a →
      Orientation.IsGeneric b → Orientation.IsGeneric c → Orientation.IsGeneric e →
      ∀ H (hH : 1 / 5 ≤ H), IsVertexSign (-1) hH ![a, b, c, e] ![a', b, c, e] a' a
        (s a' a) (sgnR ![a, b, c, e] H hH) (sgnR ![a', b, c, e] H hH)
        ((-1) ^ ((FarFloer.Signs.endParity a + FarFloer.Signs.endParity b +
          FarFloer.Signs.endParity c + FarFloer.Signs.endParity e) *
          (FarFloer.Signs.endParity a' + FarFloer.Signs.endParity a)).val))
    (hrot : ∀ (φ : Fin 4 → Fin D.d → ℝ) (n : ℤ), IsGenericEnds φ → ∀ (H : ℝ) (hH : 1 / 5 ≤ H)
      (B : ℝ × ℝ → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) (b : RectangleBorder D.d hH),
      IsRectanglePotential H φ B → IsRectangleFraming b (rectangleModelMap hH B) →
        sgnR (rotatedEnds n φ) H hH (rotatedTerm n B)
            (gaugeBorder hH (isInvertibleGauge_rotationField H D.d n) b) = sgnR φ H hH B b)
    (hs : IsSignSystem s) (hins : IsNormalised s)
    {G : Orientation.FramedTori (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
    (hG : G.ExtendsLocally) (hGF : G = F.abc.ab)
    (hK : (Δ.pairData i j hij).IsPath (P 0))
    {w x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {φ : D.DiscClass w x} (hμ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1)
    {O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (P 0) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) w.1 x.1 φ)
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hu : u ∈ O)
    (hreg : ∀ u' ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 0) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) w.1 x.1 φ,
      TR.IsRegularDisc 4 (P 0) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) w.1 x.1 u')
    {R₀ : D.RectClass x y z v}
    (hR₀ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R₀ (-1))
    {q : ℝ × C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hq : q ∈ rectangleModuli J R₀) (hq5 : 1 / 5 < q.1) (R : D.RectClass w y z v) :
    HasVertexSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) true x.1 y.1 z.1 v.1 w.1 q u J
      (P 0) hemb (rectangleModuli J R) (rectangleOrientation J F sgnR w.1 y.1 z.1 v.1)
      (rigidRectangleSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) J
          (rectangleOrientation J F sgnR x.1 y.1 z.1 v.1) q *
        (pathSystem Δ hs hins hij hG).diskSign (x := w) (y := x) (P 0) φ O) := by
  have : NeZero D.d := ⟨D.d_pos.ne'⟩
  subst hGF
  have hmem := mem_moduliSpace_of_mem_orbit hO hu
  have hcoef := Δ.hasRectangleCoefficients hij hjl hlo P ς
  have hM : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J w.1 y.1 z.1 v.1
      (rectangleModuli J R) :=
    isRectangleSpace_of_moved hcoef hJ (fun _ hq => isSmoothRectangle_of_mem hq)
      (Δ.hasNearbyRectangleSections_const hij hjl hlo hio hP he (by norm_num) (by norm_num) hJ
        hcoef _)
  have hS₀ := isRectangleSpace_high Δ hij hjl hlo hio hP hJ he R₀
  obtain ⟨m, hlev⟩ := exists_levels_of_high Δ hij hjl hlo hio hP hJ he hF hR₀ hq hq5
  have hrigid : FarFloer.Signs.endParity (F.abc.ab.angle x.1) +
      FarFloer.Signs.endParity (F.abc.bc.angle y.1) +
      FarFloer.Signs.endParity (F.acd.bc.angle z.1) +
      FarFloer.Signs.endParity (F.acd.ac.angle v.1) = 1 :=
    sum_endParity_of_index (k := m) (by unfold FarFloer.Signs.levelSum at hlev; omega)
  obtain ⟨-, hW, -, hhol⟩ := id hmem
  have hdisk : (pathSystem Δ hs hins hij hG).diskSign (x := w) (y := x) (P 0) φ O ≠ 0 := by
    rcases FarFloer.Signs.diskSign_eq_one_or_of_isRegularDisc (Δ.pairData i j hij) (p := 4)
      (by norm_num) (by norm_num) (fun _ h => h) (pathSystem Δ hs hins hij hG) hK hμ
      hreg hO with h | h <;>
      exact fun e => (by decide : ¬ (0 : ℤ) = 1 ∧ ¬ (0 : ℤ) = -1).elim fun h₁ h₂ => by
        first
          | exact h₁ (e.symm.trans h)
          | exact h₂ (e.symm.trans h)
  obtain ⟨ε, -, -, u', -, r', b', hr', -, -, hm0, hn1, hb', -⟩ : ∃ ε,
      (pathSystem Δ hs hins hij hG).HasDiskSign (x := w) (y := x) (P 0) φ O ε := by
    by_contra hne
    exact hdisk (by simp [CoherentOrientation.diskSign, not_exists.1 hne])
  have hpar := endParity_add_of_disc (F := F.abc.ab)
    (isTamedPath_of_isPath (A := Δ.pairData i j hij) hK) hG hr'.1 hb' (by simp [hm0, hn1])
  refine (hasVertexSign_first Δ hij hjl hlo hio hP hJ hemb y.2 z.2 v.2 hM hS₀
    (fun _ hq => hq.2.le) ⟨hq, hq5⟩ hq5 hF hs hins hsys (fun φ hφ m => hrot φ m hφ)
    (isVertexSign_first_of_parity F x.2 y.2 z.2 v.2 w.2 hfirst) hμ hmem (hreg _ hmem) hO hu
    rfl rfl).congr hemb ?_
  rw [hrigid, hpar]
  show (-1 : ℤ) ^ ((1 : ZMod 2) * 1).val * (_ * -_) = _
  rw [mul_one, show ((1 : ZMod 2)).val = 1 from rfl]
  ring_nf
  rfl

/-- **The law at the last end** of a high rigid rectangle: the sign of the rectangle times that
of the orbit of the disc. -/
theorem hasVertexSign_lastEnd (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P c))
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J)
    {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    {e' : SymmetricProductSpace D.Surface D.d → W'}
    {T₀ T₁ : Set (SymmetricProductSpace D.Surface D.d)}
    (he : IsStripTarget (E := Fin D.d → ℂ) T₀ T₁ e') (hF : F.ExtendsLocally)
    (hsys : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgnR φ))
    (hlast : ∀ (a b c e e' : Fin D.d → ℝ), Orientation.IsGeneric a → Orientation.IsGeneric b →
      Orientation.IsGeneric c → Orientation.IsGeneric e → Orientation.IsGeneric e' →
      ∀ H (hH : 1 / 5 ≤ H), IsVertexSign 1 hH ![a, b, c, e] ![a, b, c, e'] e e'
        (s e e') (sgnR ![a, b, c, e] H hH) (sgnR ![a, b, c, e'] H hH) 1)
    (hs : IsSignSystem s) (hins : IsNormalised s)
    {G : Orientation.FramedTori (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve o))}
    (hG : G.ExtendsLocally) (hGF : G = F.acd.ac)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v w : D.Generator i o}
    {φ : D.DiscClass v w} (hμ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve o) φ 1)
    {O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (P 3) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve o)) v.1 w.1 φ)
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hu : u ∈ O)
    (hreg : ∀ u' ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 3) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve o)) v.1 w.1 φ,
      TR.IsRegularDisc 4 (P 3) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve o)) v.1 w.1 u')
    {R₀ : D.RectClass x y z v}
    {q : ℝ × C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hq : q ∈ rectangleModuli J R₀) (hq5 : 1 / 5 < q.1) (R : D.RectClass x y z w) :
    HasVertexSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) false x.1 y.1 z.1 v.1 w.1 q u J
      (P 3) hemb (rectangleModuli J R) (rectangleOrientation J F sgnR x.1 y.1 z.1 w.1)
      (rigidRectangleSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) J
          (rectangleOrientation J F sgnR x.1 y.1 z.1 v.1) q *
        (pathSystem Δ hs hins hio hG).diskSign (x := v) (y := w) (P 3) φ O) := by
  subst hGF
  have hmem := mem_moduliSpace_of_mem_orbit hO hu
  have hcoef := Δ.hasRectangleCoefficients hij hjl hlo P ς
  have hM : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x.1 y.1 z.1 w.1
      (rectangleModuli J R) :=
    isRectangleSpace_of_moved hcoef hJ (fun _ hq => isSmoothRectangle_of_mem hq)
      (Δ.hasNearbyRectangleSections_const hij hjl hlo hio hP he (by norm_num) (by norm_num) hJ
        hcoef _)
  refine (hasVertexSign_last Δ hij hjl hlo hio hP hJ hemb x.2 y.2 z.2 hM
    (isRectangleSpace_high Δ hij hjl hlo hio hP hJ he R₀) (fun _ hq => hq.2.le) ⟨hq, hq5⟩ hq5
    hF hs hins hsys (κ := 1) (fun k m H hH => hlast _ _ _ _ _ (F.abc.ab.isGeneric x.1 x.2)
      (F.abc.bc.isGeneric y.1 y.2) (F.acd.bc.isGeneric z.1 z.2)
      (Orientation.isGeneric_shiftEnd k (F.acd.ac.isGeneric v.1 v.2))
      (Orientation.isGeneric_shiftEnd m (F.acd.ac.isGeneric w.1 w.2)) H hH)
    hμ hmem (hreg _ hmem) hO hu rfl rfl).congr hemb ?_
  exact one_mul _

end EndLaws

end FurtherProofs.DInvariant.FloerTheory.InfinityPrime

end
