/-
The rectangles near a pair of triangles as zeros of the glued equation, and their signed end.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Ends
import Canon.Lemmas.FloerAnalysis.TRI.NearZeros
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckEnd

/-!
# The signed end of two pieces

Near a pair of regular rigid triangles a rectangle of large height is a zero of the glued equation
that is close to the spliced section in norm and at which the linearisation at fixed height is
bijective.  So the pair forms an end directed by a sign as soon as, at such zeros, that sign times
a coordinate grows with the height: the direction is a statement about the linearisations at the
glued sections alone (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, §8.4.3, with signs).

## Main definitions

* `FloerTheory.RectangleSigns.IsDirectedNeck`: the direction at the glued zeros.

## Main results

* `FloerTheory.RectangleSigns.exists_glued_section_of_mem_neckEndSet`: the zero at a rectangle.
* `FloerTheory.RectangleSigns.isSignedEnd_neckEndSet_of_pieces`: the signed end.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter Topology MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Punctured
open FloerTheory.SignedRectangles (IsSignedEnd isSignedEnd_of_modulus_gluing)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The sign `σ` times a coordinate of `C` grows with the length `L` at the members that are read,
at a long neck, by zeros of the glued equation close to the spliced section with bijective
linearisation at fixed length. -/
def IsDirectedNeck {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    {A : Type*} [TopologicalSpace A] (C : Set (Set A × (A → ℝ)))
    (ev : A → C(closedBall (0 : ℂ) 1, X)) (L : A → ℝ)
    (Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X) (K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : ℝ)
    (Q : Bool → PuncturedPiece (CR.realSubspace d) isSpaced_zero p (Fin 0 → ℝ)) (σ : ℤ) : Prop :=
  ∃ δ > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T)
    (ξ : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p) (a : A),
    L a = 2 * T → (∀ q, ‖rep ξ q‖ ≤ r) → gluedEquation Φ₁ Φ₂ (K T) T ξ = 0 →
    ‖ξ - gluedSection Q hN‖ ≤ δ →
    (∀ q ∈ puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T),
      glueTop T Φ₁ Φ₂ (q, rep ξ q) = stripForm (ev a) q) →
    Function.Bijective ((fderiv ℝ (puncturedMap
        (triangleLead (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K T)
        (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K T)) (0, ξ)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
        (PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p))) →
    ∃ c ∈ C, a ∈ c.1 ∧ ∃ V ∈ 𝓝 a, ∀ b ∈ V, ∀ b' ∈ V,
      L b < L b' → (σ : ℝ) * c.2 b < σ * c.2 b'

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {ς : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {TJ : ℝ}
  {x₁ y₁ w y₂ v : SymmetricProductSpace D.Surface D.d}
  {F₁ F₂ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {u₁ u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ₁ Ψ₂ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W₁ W₂ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R R₀ B : ℝ}
  {Q : Bool → PuncturedPiece (CR.realSubspace D.d) isSpaced_zero p (Fin 0 → ℝ)}
  {k : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x₁ y₁ y₂ v}

/-- **The zero at a rectangle near two pieces.**  At large height such a rectangle is read by a
zero of the glued equation close to the spliced section in norm, with bijective linearisation at
fixed height. -/
theorem exists_glued_section_of_mem_neckEndSet (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (hio : i ≠ o) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J)
    (hJT : ∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain → J (2 * S, z) = K S z)
    (h : IsNeckPieces (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x₁ y₁ w y₂ v F₁ F₂ u₁ u₂
      Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R Q)
    (hR₀ : R + 1 ≤ R₀) (hB : HasNeckCoefficients Q Φ₁ Φ₂ K R₀ B)
    (hmid : u₂ (vertexPoint 2) = u₁ (vertexPoint 0))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e) {δ : ℝ} (hδ : 0 < δ)
    (T₀ : ℝ) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
    ∃ ε > 0, ∀ a ∈ neckEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) u₁ u₂ ε,
      ∃ T > T₀, ∃ (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T)
        (ξ : PuncturedSections D.d (hN.isSpaced fun _ => isSpaced_zero) p),
        a.1.1 = 2 * T ∧ (∀ q, ‖rep ξ q‖ ≤ ρ / 2) ∧ gluedEquation Φ₁ Φ₂ (K T) T ξ = 0 ∧
        ‖ξ - gluedSection Q hN‖ ≤ δ ∧
        (∀ q ∈ puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T),
          glueTop T Φ₁ Φ₂ (q, rep ξ q) = stripForm a.1.2 q) ∧
        Function.Bijective ((fderiv ℝ (puncturedMap
            (triangleLead (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K T)
            (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K T))
              (0, ξ)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
            (PuncturedSections D.d (hN.isSpaced fun _ => isSpaced_zero) p))) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
  obtain ⟨n, e', he'⟩ := Δ.exists_isStripTarget
  have hρ : ρ / 2 < ρ := half_lt_self h.joined.fst.radius_pos
  obtain ⟨m, hm, hbij⟩ := h.exists_bijective hp hp' hR₀ hB
  obtain ⟨m', hm', hclose⟩ := exists_norm_sub_gluedSection_le h.radius_eq hp hp'
    (IsJoinedPair.isJoinedPieces h.radius_eq h.zero_fst hp hp' (h.zero_top hR₀)) h.nondegenerate hB
  obtain ⟨Tb, hTb⟩ := eventually_atTop.1 ((hbij.and (hclose δ hδ)).and
    (eventually_isLongNeck fun _ : Bool => ({0} : Finset ℝ)))
  have hsec := h.joined.exists_section_of_rectangle_member (p := p) (r := ρ / 2) hρ hJT
    (he' j i hij.symm) hp' (k := k) fun a => Δ.rectangle_moved_bounds hij hjl hlo hio
      hJ a.2.1 a.2.2.1 hP a.2.2.2.1 (he' j i hij.symm).contMDiff
  obtain ⟨εS, hεS, Ts, hTs⟩ := h.joined.exists_section_of_spliced hρ h.radius_eq h.sol_fst
    h.sol_snd hp hp' (lt_min hm hm') hsec
  have hL₂ := hasLimits_stripPointIn u₂
  rw [hmid] at hL₂
  obtain ⟨ε₀, hε₀, hspl⟩ := exists_isSplicedAt_of_isNearSplit (hasLimits_stripPointIn u₁) hL₂
    (u₁.continuous.comp GLUB.continuous_stripPointIn)
    (u₂.continuous.comp GLUB.continuous_stripPointIn) hεS
  obtain ⟨εT, hεT, hlarge⟩ := exists_forall_lt_of_mem_neckEndSet
    (ev := fun a : ↥(rectangleModuli J k) => a.1.2) (ℓ := fun a => a.1.1) (U₁ := u₁) (U₂ := u₂)
    (2 * max (max Tb Ts) T₀)
  refine ⟨min ε₀ εT, lt_min hε₀ hεT, fun a ha => ?_⟩
  have hbig := hlarge a (ha.mono (lt_min hε₀ hεT) (min_le_right _ _))
  simp only [mul_max_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2), max_lt_iff] at hbig
  obtain ⟨⟨hb₁, hb₂⟩, hb₃⟩ := hbig
  obtain ⟨⟨hbij', hclose'⟩, hN⟩ := hTb (a.1.1 / 2) (by linarith)
  have hL : a.1.1 = 2 * (a.1.1 / 2) := by ring
  obtain ⟨ξ, hξr, hξ0, hξm, hξu⟩ := hTs (a.1.1 / 2) (by linarith) hN a hL
    (hspl _ _ (ha.mono (lt_min hε₀ hεT) (min_le_left _ _)))
  exact ⟨a.1.1 / 2, by linarith, hN, ξ, hL, hξr, hξ0,
    hclose' hN ξ hξr hξ0 fun q => (hξm q).trans (min_le_right _ _), hξu,
    hbij' hN ξ hξr hξ0 fun q => (hξm q).trans (min_le_left _ _)⟩

/-- **Two pieces form a signed end at large heights** when the sign times a coordinate grows with
the height at the glued zeros.

Route: the inputs of the unsigned end, and the zero at each rectangle near the pieces. -/
theorem isSignedEnd_neckEndSet_of_pieces (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J)
    (hJT : ∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain → J (2 * S, z) = K S z)
    (h : IsNeckPieces (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x₁ y₁ w y₂ v F₁ F₂ u₁ u₂
      Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R Q)
    (hR₀ : R + 1 ≤ R₀) (hB : HasNeckCoefficients Q Φ₁ Φ₂ K R₀ B)
    (hsmooth : ∀ᶠ S in atTop, HasSmoothGluedCoefficients S ρ Φ₁ Φ₂ (K S))
    (hw₁ : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x₁ y₁ w u₁)
    (hw₂ : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) w y₂ v u₂)
    (hk : k = spliceFirstPair (Quot.mk _ ⟨u₁, hw₁⟩) (Quot.mk _ ⟨u₂, hw₂⟩))
    {C : Set (Set ↥(rectangleModuli J k) × (↥(rectangleModuli J k) → ℝ))} {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1)
    (hdir : IsDirectedNeck C (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1)
      Φ₁ Φ₂ K (ρ / 2) Q σ)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
    IsSignedEnd C (neckEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) u₁ u₂)
      σ := by
  have hsq : ∀ L > (0 : ℝ), ∀ z ∈ ball (0 : ℂ) 1,
      ∀ (q : SymmetricProductSpace D.Surface D.d) (ζ : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q),
      J (L, z) q (J (L, z) q ζ) = -ζ := fun L hL z hz =>
    (hJ.nearlySymmetric (L, z) ⟨hL, ball_subset_closedBall hz,
      disjoint_left.1 (disjoint_ball_rectangleCorners L) hz⟩).1.1 0 ⟨le_rfl, zero_le_one⟩
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps_four i j l o
  obtain ⟨n, e', he'⟩ := Δ.exists_isStripTarget
  have hρ : ρ / 2 < ρ := half_lt_self h.joined.fst.radius_pos
  have hrect := h.joined.exists_rectangle_member_of_glued_zero hρ hJT hNc hNo hNd hp hp' hw₁ hw₂
    hk hsq (fun L hL u hu hsm heq => Δ.isHolomorphicRectangle_of_moved hij hlo hio hJ hL
      hu hsm heq) h.radius_eq hB hsmooth
  have hsec := h.joined.exists_section_of_rectangle_member (p := p) (r := ρ / 2) hρ hJT
    (he' j i hij.symm) hp' (k := k) fun a => Δ.rectangle_moved_bounds hij hjl hlo hio
      hJ a.2.1 a.2.2.1 hP a.2.2.2.1 (he' j i hij.symm).contMDiff
  have hmid : u₂ (vertexPoint 2) = u₁ (vertexPoint 0) :=
    (hw₂.1 _ (by simp [vertexPoint])).trans (hw₁.2.2.1 _ (by simp [vertexPoint])).symm
  have hL₂ := hasLimits_stripPointIn u₂
  rw [hmid] at hL₂
  refine isSignedEnd_of_modulus_gluing continuous_subtype_val.snd continuous_subtype_val.fst
    (hasLimits_stripPointIn u₁) hL₂ (u₁.continuous.comp GLUB.continuous_stripPointIn)
    (u₂.continuous.comp GLUB.continuous_stripPointIn) ?_ ?_ hσ ?_
  · exact h.joined.exists_spliced_rectangle hρ h.radius_eq h.sol_fst h.sol_snd
      hw₁.apply_stripPointIn_zero hw₂.apply_stripPointIn_zero
      apply_stripPointIn_zero_of_mem apply_stripPointIn_height_of_mem hp hp'
      (h.exists_zeros hp hp' hR₀ hB) hrect
  · exact h.joined.exists_forall_eq_of_spliced_rectangle hρ h.radius_eq h.sol_fst h.sol_snd
      apply_stripPointIn_zero_of_mem apply_stripPointIn_height_of_mem hp hp'
      (h.exists_zeros hp hp' hR₀ hB) (fun a a' => rectangleModuli_ext) hsec
  · obtain ⟨δ, hδ, T₀, hT₀⟩ := hdir
    obtain ⟨ε, hε, hzero⟩ :=
      exists_glued_section_of_mem_neckEndSet Δ hij hjl hlo hio hp hp' hP hJ hJT h hR₀ hB hmid he
        hδ T₀ (k := k)
    refine ⟨ε, hε, fun a ha => ?_⟩
    obtain ⟨T, hT, hN, ξ, hL, hξr, hξ0, hξd, hξu, hbij⟩ := hzero a ha
    exact hT₀ T hT hN ξ a hL hξr hξ0 hξd hξu hbij

end FloerTheory.RectangleSigns

end
