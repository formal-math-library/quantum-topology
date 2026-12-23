/-
The ends of the rectangles of index zero with a bound at the marked points.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Proofs.FinitelyMany
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Proofs.Thresholds
import Canon.Lemmas.FloerAnalysis.Flavours.Truncated
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelCounts
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.SURG.Plus.RectangleEnds

/-!
# The ends of the rectangles of bounded domain

Let a family over rectangles be plumbed at large and at small heights from four regular families
over triangles, and let its rectangles that wind at most `β` times about each marked point have
bounded energy, be regular in index at most zero and regular in all frames in index minus one.
Then a class of index `0` that winds so has the ends of all configurations of rigid triangles,
rectangles and discs that splice to it (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Theorem 8.16).

## Main results

* `Associativity.hasEndsOver_of_windsUpTo`: the ends.
-/

open Complex Set Metric Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal NNReal Real

noncomputable section

namespace FurtherTheory.FloerNaturality.Associativity

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Jr : RectangleFields D.Surface D.d}

/-- The discs of index one of a regular path are regular. -/
theorem isRegularDisc_of_index_one {a b : Fin N} (hab : a ≠ b) {P : D.PathOn}
    (hP : Δ.IsRegularPath p a b hab P) {r s : D.Generator a b} {φ : D.DiscClass r s}
    (hφ : IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) r.1 s.1 φ) :
    TR.IsRegularDisc p P (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) r.1 s.1 u := by
  have hne := D.exists_ne_of_index_one hab hφ hu
  obtain ⟨-, hW, -, hhol⟩ := id hu
  exact hP.regular hP.path r s u ⟨hW, hhol⟩ hne

/-- **The ends of a bounded class of index zero.** -/
theorem hasEndsOver_of_windsUpTo (hij : i < j) (hjl : j < l) (hlo : l < o) (hp : 2 < p)
    (hp' : p ≠ ⊤) [Subsingleton (Fin D.k)] (m : Fin D.k) {J : Fin N → Fin N → D.PathOn}
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hpath : ∀ a b (h : a < b), Δ.IsRegularPath p a b h.ne (J a b))
    {σ : ℝ → ℝ} (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ Jr)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {K₁ K₂ K₃ K₄ : D.FamilyOn} {T lo TJ : ℝ}
    (hK₁ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K₁)
    (hK₂ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J i l) (J l o) (J i o) T K₂)
    (hK₃ : IsTriangleFamily (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J j l) (J l o) (J j o) T K₃)
    (hK₄ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j o) (J i o) T K₄)
    (hlo0 : 0 < lo)
    (hlarge : ∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain →
      Jr (2 * S, z) = rectangleFamily S K₁ K₂ z)
    (hsmall : ∀ h, 0 < h → h ≤ lo → ∀ z, (h, z) ∈ rectangleDomain →
      Jr (h, z) = flippedFamily h K₃ K₄ z)
    (hreg₁ : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p K₁)
    (hreg₂ : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) p K₂)
    (hreg₃ : HasRegularTriangles (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) p K₃)
    (hreg₄ : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) p K₄)
    {β : ℕ} (hreg : HasRegularRectanglesWithin Δ p i j l o Jr β)
    (hframes : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (R : D.RectClass x y z v), WindsUpTo Δ β R →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) →
      ∀ q ∈ rectangleModuli Jr R,
        IsRegularInFrames (D.curve i) (D.curve j) (D.curve l) (D.curve o) p Jr q)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e) {E : ℝ≥0}
    (hE : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (R : D.RectClass x y z v), WindsUpTo Δ β R →
      ∀ a ∈ rectangleModuli Jr R, energy G (ball 0 1) (diskExtension a.2) ≤ E)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {k : D.RectClass x y z v}
    (hkμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k 0)
    (hkβ : WindsUpTo Δ β k) :
    D.HasEndsOver (he i j hij.ne).isClosedEmbedding.isEmbedding (D.indexSelection' i j l o) J Jr
      K₁ K₂ K₃ K₄ k := by
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  have hpos : ∀ a b, a < b → D.HasPositiveIndex a b (J a b) := fun a b h =>
    (hpath a b h).hasPositiveIndex hp hp'
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hemb := (he i j hij.ne).isClosedEmbedding.isEmbedding
  have hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] m) := fun m => by fin_cases m <;> exact hJ _ _
  have hfred : ∀ a b c, a < b → b < c → HasTriangleFredholm (range ∘ D.curve a)
      (range ∘ D.curve b) (range ∘ D.curve c) Δ.marked Δ.nearDiagonal Δ.metric (J a b) (J b c)
      (J a c) T p := fun a b c hab hbc => Δ.hasTriangleFredholm hab.ne hbc.ne (hab.trans hbc).ne
    (hJ a b) (hJ b c) (hJ a c) hp hp' T
  have hindex : ∀ a b c, a < b → b < c → HasTriangleFredholmIndex (range ∘ D.curve a)
      (range ∘ D.curve b) (range ∘ D.curve c) Δ.marked Δ.nearDiagonal Δ.metric (J a b) (J b c)
      (J a c) T p := fun a b c hab hbc => Δ.hasTriangleFredholmIndex hab.ne hbc.ne
    (hab.trans hbc).ne (hJ a b) (hJ b c) (hJ a c) hp hp' T
  have hcoef := Δ.hasRectangleCoefficients hij.ne hjl.ne hlo.ne ![J i j, J j l, J l o, J i o]
    ![fun _ => 0, fun _ => 0, σ, fun _ => 0]
  have hcoef' := Δ.hasRectangleCoefficients hjl.ne hlo.ne hio.ne'
    (turnedPaths ![J i j, J j l, J l o, J i o])
    (turnedShifts ![fun _ => 0, fun _ => 0, σ, fun _ => 0])
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseRectangles i j l o
  have hsec := Δ.hasNearbyRectangleSections_const hij.ne hjl.ne hlo.ne hio.ne hP (he i j hij.ne) hp
    hp' hJr.moved hcoef (p := p) (rectangleModuli Jr k)
  have hsec' := Δ.hasNearbyRectangleSections_const hjl.ne hlo.ne hio.ne' hij.ne'
    (isNearlySymmetricPathFor_turnedPaths hP) (he i j hij.ne) hp hp' hJr.moved.turned hcoef'
    (p := p) (rectangleModuli (turnedFamily Jr) (turnClass k))
  have off : ∀ {q : D.Surface}, q ∉ (⋃ e, familySet D.curve e) → ∀ e c,
      q ∉ (range ∘ D.curve e) c := fun hq e c => D.notMem_circle hq e c
  refine
    { chart := exists_family_curveChart hp hp' hJr.moved hcoef hcoef' hNc hNo hNd hsec hsec'
        (Δ.hasBandRectangles hij.ne hlo.ne hio.ne hp hp' hcoef hJr.moved)
        (Δ.hasBandRectangles hjl.ne hio.ne' hij.ne' hp hp' hcoef' hJr.moved.turned)
        (hreg x y z v k hkβ 0 le_rfl hkμ) hkμ
        (hkμ.turnClass (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
          (D.isCurveFamily_curve o) (D.pair i j hij.ne).crosses (D.pair i o hio.ne).crosses)
      first := fun x' φ R hφ hR hs u hu q hq => ?_
      second := fun y' φ R hφ hR hs u hu q hq => ?_
      third := fun z' φ R hφ hR hs u hu q hq => ?_
      last := fun v' φ R hφ hR hs u hu q hq => ?_
      upper := fun w ψ ψ' h h' hs U hU U' hU' => Δ.isGluedEnd_neckEndSet hij.ne hjl.ne hil.ne
        hlo.ne hio.ne (hJ i j) (hJ j l) (hJ i l) (hJ l o) (hJ i o) (F₁ := ⟨K₁, hK₁⟩)
        (F₂ := ⟨K₂, hK₂⟩) hp hp' (Δ.hasTriangleCoefficients hij.ne hjl.ne _ _ _ T)
        (Δ.hasTriangleCoefficients hil.ne hlo.ne _ _ _ T) (hfred i j l hij hjl)
        (hfred i l o hil hlo) (hindex i j l hij hjl) (hindex i l o hil hlo) hP hJr hlarge h
        h' hs hU hU' (hreg₁ _ _ _ _ _ hU) (hreg₂ _ _ _ _ _ hU') hemb
      lower := fun w ψ ψ' h h' hs U hU U' hU' => Δ.isGluedEnd_lowerNeckEndSet hij.ne hjl.ne hjo.ne
        hlo.ne hio.ne (hJ i j) (hJ j l) (hJ j o) (hJ l o) (hJ i o) (F₃ := ⟨K₃, hK₃⟩)
        (F₄ := ⟨K₄, hK₄⟩) hp hp' (Δ.hasTriangleCoefficients hjl.ne hlo.ne _ _ _ T)
        (Δ.hasTriangleCoefficients hij.ne hjo.ne _ _ _ T) (hfred j l o hjl hlo)
        (hfred i j o hij hjo) (hindex j l o hjl hlo) (hindex i j o hij hjo) hP hJr hlo0
        (fun h h0 hh => hsmall h h0 hh.le) h h' hs hU hU' (hreg₃ _ _ _ _ _ hU)
        (hreg₄ _ _ _ _ _ hU') hemb
      breaking := fun w => ?_ }
  · have hb := WindsUpTo.of_splice Δ hij.ne (hJ i j)
      (fun t ht n r => hasRectangleWinding_spliceRectangleFirst (off ht i) (off ht j) (off ht l)
        (off ht o)) hu (hs.symm ▸ hkβ)
    subst hs
    exact Δ.isGluedEnd_first hemb hij.ne hjl.ne hlo.ne hio.ne hP hJr.moved hp hp' hil.ne hjo.ne
      (hframes _ _ _ _ R hb hR q hq) hR hq hφ hu
      (isRegularDisc_of_index_one Δ _ (hpath i j hij) hφ hu)
  · have hb := WindsUpTo.of_splice Δ hjl.ne (hJ j l)
      (fun t ht n r => hasRectangleWinding_spliceRectangleSecond (off ht i) (off ht j) (off ht l)
        (off ht o)) hu (hs.symm ▸ hkβ)
    subst hs
    exact Δ.isGluedEnd_second hemb hij.ne hjl.ne hlo.ne hio.ne hP hJr.moved hp hp' hil.ne hjo.ne
      (hframes _ _ _ _ R hb hR q hq) hR hq hφ hu
      (isRegularDisc_of_index_one Δ _ (hpath j l hjl) hφ hu)
  · have hb := WindsUpTo.of_splice Δ hlo.ne (hJ l o)
      (fun t ht n r => hasRectangleWinding_spliceRectangleThird (off ht i) (off ht j) (off ht l)
        (off ht o)) hu (hs.symm ▸ hkβ)
    subst hs
    exact Δ.isGluedEnd_third hemb hij.ne hjl.ne hlo.ne hio.ne hP hJr.moved hp hp' hil.ne hjo.ne
      (hframes _ _ _ _ R hb hR q hq) hR hq hφ hu
      (isRegularDisc_of_index_one Δ _ (hpath l o hlo) hφ hu)
  · have hb := WindsUpTo.of_splice Δ hio.ne (hJ i o)
      (fun t ht n r hn hr => add_comm n r ▸ hasRectangleWinding_spliceRectangleLast (off ht i)
        (off ht j) (off ht l) (off ht o) hr hn) hu (hs.symm ▸ hkβ)
    subst hs
    exact Δ.isGluedEnd_last hemb hij.ne hjl.ne hlo.ne hio.ne hP hJr.moved hp hp' hil.ne hjo.ne
      (hframes _ _ _ _ R hb hR q hq) hR hq hφ hu
      (isRegularDisc_of_index_one Δ _ (hpath i o hio) hφ hu)
  have hidx : ∀ n : ℕ, ∃ μ ≤ 0, Polygon.IsRectangleClassIndex (D.curve i) (D.curve j)
      (D.curve l) (D.curve o) ((fun _ : ℕ => k) n) μ := fun _ => ⟨0, le_rfl, hkμ⟩
  have hseq : ∀ t : ℕ → ℕ, D.IsSequenceUpTo Jr β x y z v fun n => (w (t n)).1 := fun t =>
    isSequenceUpTo_of_windsUpTo Δ (fun _ => hkβ) hidx fun n => (w (t n)).2
  have hlow : ∀ (a b c : Fin N) (hab : a < b) (hbc : b < c) {K : D.FamilyOn},
      IsTriangleFamily (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c) Δ.marked
        Δ.nearDiagonal Δ.metric (J a b) (J b c) (J a c) T K →
      HasRegularTriangles (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c) p K →
      ∀ (r : D.Generator a b) (s : D.Generator b c) (m : D.Generator a c) (c' : D.TriClass r s m),
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c').Nonempty → D.IndexAtLeast c' 0 :=
    fun a b c hab hbc K hK hR _ _ _ => indexAtLeast_of_regular Δ hp hp' hJ hab hbc hK hR
  have hEw := fun n => hE x y z v k hkβ _ (w n).2
  obtain ⟨s, hs, hlim | ⟨h₀, hh₀, hlim⟩⟩ :=
    exists_subseq_tendsto_atTop_or_nhds fun n => (height_pos_of_mem (w n)).le
  · obtain ⟨-, t, ht, hend⟩ := Δ.exists_subseq_rectangle_neck_end_of_index hK₁ hK₂ hlarge hJ
      hpos G he hij hjl hlo (hlow i j l hij hjl hK₁ hreg₁) (hlow i l o hil hlo hK₂ hreg₂) le_rfl
      hkμ (w ∘ s) hlim (fun n => hEw (s n)) fun n₀ hn₀ =>
        Δ.hasSmallRectangleSquares_of_growingUpTo m hij hjl hlo hJ hpos
          (hlow i j l hij hjl hK₁ hreg₁) (hlow i l o hil hlo hK₂ hreg₂) G he hK₁ hK₂ hlarge
          (hseq fun n => s (n + n₀)) (hlim.comp (tendsto_add_atTop_nat n₀)) hn₀
          fun n => hEw (s (n + n₀))
    exact Or.inr ⟨s ∘ t, hs.comp ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hend))))⟩
  rcases hh₀.eq_or_lt with rfl | hh₀
  · obtain ⟨-, t, ht, hend⟩ := Δ.exists_subseq_rectangle_lower_end_of_index hK₃ hK₄ hsmall hJ
      hpos G he hij hjl hlo hlo0 (hlow j l o hjl hlo hK₃ hreg₃) (hlow i j o hij hjo hK₄ hreg₄)
      le_rfl hkμ (w ∘ s) hlim (fun n => hEw (s n)) fun n₀ hn₀ =>
        Δ.hasSmallFlippedSquares_of_vanishingUpTo m hij hjl hlo hJ hpos
          (hlow j l o hjl hlo hK₃ hreg₃) (hlow i j o hij hjo hK₄ hreg₄) G he hK₃ hK₄ hsmall
          (hseq fun n => s (n + n₀)) (hlim.comp (tendsto_add_atTop_nat n₀))
          (fun n => (hn₀ n).symm) fun n => hEw (s (n + n₀))
    exact Or.inr ⟨s ∘ t, hs.comp ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hend))))⟩
  obtain ⟨t, ht, ⟨q, hq⟩ | ⟨-, hend⟩⟩ := exists_subseq_tendsto_or_end Δ hij hjl hlo hJr hJ hpos
    (fun _ _ _ _ _ hc hne ν hν => neg_one_le_rectangleIndex hij.ne hio.ne hreg hc hne hν)
    le_rfl hkμ hkβ G he (w ∘ s) hlim hh₀ (fun n => hEw (s n))
    (hasSmallRectangleSquares_of_regular Δ hij hjl hlo hJr hJ G he hpos hreg m hlim hh₀
      (fun n => (w (s n)).2) (fun _ => hkβ) hidx fun n => hEw (s n))
  · exact Or.inl ⟨q, s ∘ t, hs.comp ht, hq⟩
  refine Or.inr ⟨s ∘ t, hs.comp ht, ?_⟩
  rcases hend with h | h | h | h
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
    Or.inr (Or.inr (Or.inr (Or.inl h)))]

end FurtherTheory.FloerNaturality.Associativity
