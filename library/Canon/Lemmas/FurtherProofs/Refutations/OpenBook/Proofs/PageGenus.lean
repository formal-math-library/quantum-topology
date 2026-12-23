/-
Lemmas only: a homogeneous image under the first of two triangle maps of a frame.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.HatSums
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.LabelledData
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.LabelledDegrees
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.NonzeroImages
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.RelatedImages

/-!
# The modulus of a homogeneous image

In the quadruple of a frame for the surgery triangle let the middle and the longitude family make
with the lower circles diagrams of homology spheres, and let the loops of the lower and the meridian
circles have index `2 n + w j`, for their multiplicity `n` at the basepoint and their jump `j`
across the meridian.  If the map to the middle family has a homogeneous image modulo an integer and
the map to the longitude family has a product that is not zero, then this integer divides `w`.

## Main results

* `FurtherProofs.OpenBook.exists_class_of_count_ne_zero`: the class of a count of discs.
* `FurtherProofs.OpenBook.dvd_of_hasHomogeneousTriple`: the statement above.
-/

open scoped Manifold ContDiff ENNReal
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Weighted FloerAnalysis.Degeneration
open FurtherProofs.ContactClass FurtherProofs.FloerNaturality FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs)
open FloerAnalysis.FlavourLevels (IsClassClosed)

noncomputable section

namespace FurtherProofs.OpenBook

/-- A count of discs that is not zero has a class of index one with its multiplicity. -/
theorem exists_class_of_count_ne_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {α β : Fin d → Circle → S} {w : S}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {x y : Gen α β} {n : ℤ} (hne : DiscLevels.count α β w J x y n ≠ 0) :
    ∃ φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1,
      IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 ∧
        IsClassMultiplicity (range ∘ α) (range ∘ β) w φ n := by
  simp only [DiscLevels.count, levelCount] at hne
  split_ifs at hne with hn
  · exact absurd rfl hne
  obtain ⟨φ, hμ, ⟨-, hk⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hne
  exact ⟨φ, hμ, (hk n).2 rfl⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {t : ℕ}
  {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {b : Fin (t + 1) → Circle → S}
  {i₀ : Fin (t + 1)} (e : Fin t ≃ {i // i ≠ i₀})
  (he : ∀ i, range (graphCircle (F.band i) 0) = range (b (e i)))
  (hm : range (graphCircle F.meridianChart 0) = range (b i₀)) {Q K : Set S}
  {circ : S → Fin (t + 1)} {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ}
  {q : S → ZMod 4 → S} (hs : F.IsSmall Q K circ lo hi ch q hε hε')
  (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)

include e he hm in
/-- **The modulus of a homogeneous image** in the quadruple of a frame divides the factor of the
jump in the index of loops. -/
theorem dvd_of_hasHomogeneousTriple [Fact (1 ≤ (3 : ℝ≥0∞))] (hε16 : ε < 1 / 16)
    (hεr : ε ≤ F.radius / 2) (hb : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b k))
    {P : S → ℤ} (hP : IsPeriodicDomain univ (circleSet F.lower) (circleSet b) {F.base} P)
    (hne : ∃ p ∉ circleSet F.lower ∪ circleSet b, P p ≠ 0)
    (hdet : ∀ l : Fin 4, l ≠ 0 → l ≠ 1 → IsUnit (Matrix.of fun i j =>
      algebraicIntersection (F.lower i) (F.families hε hε' l j)).det)
    (hadm : (F.quadruple hs hS hc).IsAdmissible) {G : Set (Gen F.lower F.meridianSystem)}
    (hG : IsClassClosed ((F.quadruple hs hS hc).pair 0 1 (by decide)) G) {w : ℤ}
    (hw : ∀ x ∈ G, HasLoopIndex F.lower b F.base i₀ w x.1) {n : ℕ}
    (hn : HasHomogeneousTriple (F.quadruple hs hS hc) (0 : Fin 1) 0 1 2 n G)
    (hN : HasNonzeroProduct (F.quadruple hs hS hc) 0 1 3 G) : (n : ℤ) ∣ w := by
  classical
  by_contra hdvd
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hdvd (dvd_zero _)
  obtain ⟨h01, h12, h02, Δ, P₀, R₀, φ, hP₀, hR₀, hφ, himg⟩ := hn
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have : CompactSpace S := hS.compactSpace
  obtain ⟨J, L, Jr, hJ, hL, hrec, hθ₁, hθ₃, c₁, c₂, hprod⟩ :=
    exists_labelledData hs hε16 hεr hS hc hadm Δ
  have hJ' := fun i j hij => (hJ i j hij).toIsRegularPath
  have hf := (F.quadruple hs hS hc).isCurveFamily_curve
  have f₀ : IsCurveFamily F.lower := hf 0
  have f₁ : IsCurveFamily F.meridianSystem := hf 1
  have f₂ : IsCurveFamily (F.middleSystem hε hε') := hf 2
  have f₃ : IsCurveFamily (F.longitudeSystem ε) := hf 3
  have hfin := fun {i j : Fin 4} (hij : i ≠ j) =>
    ((F.quadruple hs hS hc).pair i j hij).finite_generator
  have : Finite (Gen F.lower F.meridianSystem) := hfin h01
  have : Finite (Gen F.lower (F.middleSystem hε hε')) := hfin h02
  have : Finite (Gen F.lower (F.longitudeSystem ε)) := hfin h03
  have : Finite (Gen F.meridianSystem (F.middleSystem hε hε')) := hfin h12
  have : Finite (Gen F.meridianSystem (F.longitudeSystem ε)) := hfin h13
  have : Finite (Gen (F.middleSystem hε hε') (F.longitudeSystem ε)) :=
    hfin (show (2 : Fin 4) ≠ 3 by decide)
  have := Fintype.ofFinite (Gen F.lower F.meridianSystem)
  have := Fintype.ofFinite (Gen F.lower (F.middleSystem hε hε'))
  have := Fintype.ofFinite (Gen F.lower (F.longitudeSystem ε))
  have := Fintype.ofFinite (Gen F.meridianSystem (F.middleSystem hε hε'))
  have := Fintype.ofFinite (Gen F.meridianSystem (F.longitudeSystem ε))
  have := Fintype.ofFinite (Gen (F.middleSystem hε hε') (F.longitudeSystem ε))
  -- the two maps for these data
  have hφ₁ := isUpperMap_rightProduct (D := F.quadruple hs hS hc) (m := (0 : Fin 1)) (f := .hat)
    (S₁ := G) (S₃ := (univ : Set ((F.quadruple hs hS hc).Generator 0 2))) h01 h12
    (hL 0 1 2 (by decide) (by decide)).1 hθ₁ (hJ' 1 2 (by decide))
  have hφ₃ := isUpperMap_rightProduct (D := F.quadruple hs hS hc) (m := (0 : Fin 1)) (f := .hat)
    (S₁ := G) (S₃ := (univ : Set ((F.quadruple hs hS hc).Generator 0 3))) h01 h13
    (hL 0 1 3 (by decide) (by decide)).1 hθ₃ (hJ' 1 3 (by decide))
  obtain ⟨x, v, hx, hv, hr⟩ := himg.of_isUpperMap rfl hadm hG hP₀ hR₀ (hJ' 0 1 (by decide))
    (hJ' 0 2 (by decide)) hφ hφ₁
  refine hx.apply_notMem_range (hjl := h13) (hil := h03) rfl hadm
    (hasSubordinatePosition_longitudeSystem F hε (by linarith)) hG hN (hJ' 0 1 (by decide))
    (hJ' 0 3 (by decide)) hφ₃ ?_
  -- the degrees
  have hX : ∀ p : Gen F.lower F.meridianSystem, hatPart G x p ≠ 0 →
      p.1 ∈ {y | ∃ p : Gen F.lower F.meridianSystem, p.1 = y ∧ hatPart G x p ≠ 0} := fun p hp =>
    ⟨p, rfl, hp⟩
  obtain ⟨r, m, k, hrw, hmk, hdeg⟩ := exists_labelledDegrees hs hS hc e he hm hb hP hne hdet hw0
    (X := {y | ∃ p : Gen F.lower F.meridianSystem, p.1 = y ∧ hatPart G x p ≠ 0}) (by
      rintro _ ⟨p, rfl, hp⟩
      refine ⟨p.2, hw p ?_⟩
      by_contra h
      exact hp (hatPart_of_notMem h)) (by
      rintro _ ⟨p, rfl, hp⟩ _ ⟨p', rfl, hp'⟩
      obtain ⟨φ, k, l, hμ, hl⟩ := hx.homogeneous.exists_class rfl (0 : Fin 1) hp hp'
      exact ⟨φ, l, (show 2 * l + ((0 : ℕ) : ℤ) * k = 2 * l by simp) ▸ hμ, hl⟩)
  obtain ⟨M, hM, hT⟩ := hdeg 2 (by decide) (by decide)
  obtain ⟨M', hM', hT'⟩ := hdeg 3 (by decide) (by decide)
  have hst {A : Type} {p : A} : p ∈ (Finsupp.single p (1 : ZMod 2)).support := by simp
  obtain ⟨a, ha⟩ := hT (hs.topFirst hS hc) (by
    obtain ⟨-, M, e, -, h, -⟩ := hθ₁
    exact (h _ hst).1)
  obtain ⟨a', ha'⟩ := hT' ⟨F.topThird, F.topThird_mem ε⟩ (by
    obtain ⟨-, M, e, -, h, -⟩ := hθ₃
    exact (h _ hst).1)
  obtain ⟨κ, hκ⟩ : ∃ κ : ZMod n, ∀ p, hatPart univ v p ≠ 0 → (M p.1 : ZMod n) = κ := by
    by_cases h : ∃ p, hatPart univ v p ≠ 0
    · obtain ⟨p₀, h₀⟩ := h
      refine ⟨(M p₀.1 : ZMod n), fun p hp => ?_⟩
      obtain ⟨φ, k, l, hμ, hl⟩ := hv.exists_class rfl (0 : Fin 1) hp h₀
      have := hM _ _ φ _ _ hμ hl
      rw [show M p.1 = M p₀.1 + n * k by linarith]
      simp
    · exact ⟨0, fun p hp => absurd ⟨p, hp⟩ h⟩
  -- the product with two labels
  obtain ⟨Z, hZ, hZ', hw₁, hw₂⟩ := exists_isPreconnected_last F hε hε' hs.lt_half hs.le_radius
  obtain ⟨u, hu⟩ := (mem_range_levelMap_hat (G := Gen F.lower (F.middleSystem hε hε'))
    (DiscLevels.count F.lower (F.middleSystem hε hε') F.base (J 0 2)) _).1 hr
  obtain ⟨u', hu'⟩ := vecMul_mem_range_of_ends (w := labelPoints F ε) f₀ f₁ f₂ f₃
    (hs.crosses 0 1 (by decide)) (hs.crosses 1 2 (by decide)) (hs.crosses 2 3 (by decide))
    (hs.crosses 0 2 (by decide)) (hs.crosses 1 3 (by decide)) (hs.crosses 0 3 (by decide))
    (hL 0 1 2 (by decide) (by decide)).2 (hL 0 2 3 (by decide) (by decide)).2
    (hL 0 1 3 (by decide) (by decide)).2 hrec c₁ c₂ hprod hZ hZ' hw₁ hw₂
    (M := fun p => M p.1) (M' := fun p => M' p.1) (N := n) (v := fun p => hatPart G x p)
    (m := fun p => m p.1) (k := fun p => k p.1) (a := a) (b := a') (e := r) (e' := r) (κ := κ)
    (t := fun p => hatPart univ v p) (u := u)
    (fun x y h => by
      obtain ⟨φ, h1, h0⟩ := exists_class_of_count_ne_zero h
      have := hM _ _ φ _ _ h1 h0
      omega)
    (fun x y h => by
      obtain ⟨φ, h1, h0⟩ := exists_class_of_count_ne_zero h
      have := hM' _ _ φ _ _ h1 h0
      omega)
    (@sum_hatPart_mul_discs _ (F.quadruple hs hS hc) 0 1 h01 G ‹_› (0 : Fin 1) hG _ _ hx.cycle)
    (fun x y φ i j hx h1 h0 hi hj => hmk _ (hX x hx) _ φ i j h1 h0 hi hj)
    (fun h => hdvd (hrw.elim (fun h' => h' ▸ h) fun h' => dvd_neg.1 (h' ▸ h))) (Or.inl rfl)
    (fun x p ψ i j hx h0 hb hi hj => ha _ (hX x hx) _ p.2 ψ i j h0 hb hi hj)
    (fun x p ψ i j hx h0 hb hi hj => ha' _ (hX x hx) _ p.2 ψ i j h0 hb hi hj) hκ fun p => by
      refine (congrArg (· - hatPart univ v p) ?_).trans
        ((DFunLike.congr_fun (map_sub (hatPart univ) _ v) p).symm.trans (hu p))
      refine ((hatPart_levelMap (G := Gen F.lower F.meridianSystem)
        (G' := Gen F.lower (F.middleSystem hε hε')) _ x p).trans ?_).symm
      exact Finset.sum_congr rfl fun q _ => congrArg (hatPart G x q * ·)
        (cornerSum_single_zero _ _ _ _ _)
  refine (mem_range_levelMap_hat (G := Gen F.lower (F.longitudeSystem ε))
    (DiscLevels.count F.lower (F.longitudeSystem ε) F.base (J 0 3)) _).2 ⟨u', fun p => ?_⟩
  refine (hatPart_levelMap (G := Gen F.lower F.meridianSystem)
    (G' := Gen F.lower (F.longitudeSystem ε)) _ x p).trans (Eq.trans ?_ (hu' p))
  exact Finset.sum_congr rfl fun q _ => congrArg (hatPart G x q * ·)
    (cornerSum_single_zero _ _ _ _ _)

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
