/-
The factor between the spinors of two fields does not turn off the lower circles.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.SegmentSquares
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.LogPaths

/-!
# The factor along paths off the circles

Let two fields be the fields of the two diagrams on their zones and have spinors over the lower
side, the second the projection of the first on the common part.  Along a path of the surface off
the middle parts of the bands, between points outside the compact part, the factor from the second
spinor to the projection of the first does not turn: over the two strips below the path, the
bottom swept by the holonomy and the top swept by the segment, the normal coordinate of a vector
changes by twice the change of the factor.

## Main results

* `FarFloer.Sutured.SideData.pathLogChange_factor_eq_zero`: the factor does not turn.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Function Topology PoleDegree EulerVect
open FloerAnalysis.SpinClass (snap isSpinor_snap continuousOn_snap snap_eq_self normal normal_mul
  normal_ne_zero continuous_normal)

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ}

namespace SideData

variable (P : SideData D D')

/-- A positive combination along the segment is positive. -/
theorem segment_pos {A B τ : ℝ} (hA : 0 < A) (hB : 0 < B) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 < (1 - τ) * A + τ * B := by
  rcases hτ.1.eq_or_lt with h0 | h0
  · rw [← h0]; simpa using hA
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hτ.2]) hA.le) (mul_pos h0 hB)

include P in
/-- On the low level the segment of the fields increases the height. -/
theorem height_deriv_segment_level {q : M} (hq : D.height q = P.c) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q
      ((1 - τ) • D.field q + τ • D'.field q)) := by
  have h := P.side.flow
  have h' := P.side'.flow
  have hq' := P.height_eq_c_iff.2 hq
  have hv : P.v q ≠ 0 := P.side.field_ne_zero_of_exists_time P.neg_one_lt P.c_lt
    (hq.trans_le P.c_neg.le) ⟨0, by rw [h.map_zero, hq]⟩
  have hv' : P.v' q ≠ 0 := P.side'.field_ne_zero_of_exists_time P.neg_one_lt P.c_lt'
    (hq'.trans_le P.c_neg.le) ⟨0, by rw [h'.map_zero, hq']⟩
  have h2 := h'.mfderiv_pos q hv'
  have hev : D'.height =ᶠ[𝓝 q] D.height := ((h.contMDiff_height.continuous.tendsto _).eventually
    (eventually_lt_nhds (hq.trans_lt P.lt_b))).mono fun x hx => P.height_eq hx.le
  rw [hev.mfderiv_eq] at h2
  rw [← P.eq_field _ hq.ge (hq.trans_le P.c_neg.le), ← P.eq_field' _ hq.ge (hq.trans_le P.c_neg.le),
    map_add, map_smul, map_smul]
  exact segment_pos (h.mfderiv_pos q hv) h2 hτ

include P in
/-- On the surface the segment of the fields increases the height. -/
theorem height_deriv_segment_surface (z : D.Surface) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (D.inclusion z)
      ((1 - τ) • D.field (D.inclusion z) + τ • D'.field (D.inclusion z))) := by
  obtain ⟨hi, h0⟩ := inclusion_mem D z
  rw [← P.eq_field _ (h0.ge.trans' P.c_neg.le) h0.le, map_add, map_smul, map_smul]
  exact segment_pos (P.side.flow.mfderiv_pos _ (P.side.field_ne_zero_of_eq_zero h0))
    (P.height_deriv_pos' z) hτ

variable {w : D.Surface}

/-- The strip below a point off the middle parts of the bands lies in the first zone. -/
theorem stripMap_mem_zone (hw : D.inclusion w ∉ P.nearCircles) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    stripMap D.height P.Θ τ (levelPoint D.height P.Θ P.c (D.inclusion w)) ∈ P.zone ∧
      P.c ≤ D.height (stripMap D.height P.Θ τ (levelPoint D.height P.Θ P.c (D.inclusion w))) ∧
      D.height (stripMap D.height P.Θ τ (levelPoint D.height P.Θ P.c (D.inclusion w))) ≤ 0 ∧
      (w ∉ interior P.core →
        stripMap D.height P.Θ τ (levelPoint D.height P.Θ P.c (D.inclusion w)) ∈ P.farZone) := by
  have h := P.side.flow
  obtain ⟨hl, hlc⟩ := P.levelPoint_mem_level (P.notMem_circle hw)
  obtain ⟨h1, -, h3, -⟩ := P.stripMap_spec (P.notMem_circle hw)
  generalize levelPoint D.height P.Θ P.c (D.inclusion w) = l at hlc h1 h3 ⊢
  obtain ⟨hlo, hup⟩ := height_stripMap_mem h (P.side.field_ne_zero_of_exists_time P.neg_one_lt
    P.c_lt
    (hlc.trans_le P.c_neg.le) ⟨0, by rw [h.map_zero, hlc]⟩) (hlc.trans_le P.c_neg.le) h1 hτ
  have e1 : P.Θ ((1 - τ) * levelTime D.height P.Θ 0 l) (stripMap D.height P.Θ τ l) =
      D.inclusion w := by
    rw [← h3, stripMap, stripMap, ← h.map_add]
    congr 1
    ring
  refine ⟨⟨hup, Or.inr (Or.inr ⟨_, by rw [e1]; exact (inclusion_mem D w).2,
    by rw [e1]; exact hw⟩)⟩, hlc.symm.trans_le hlo, hup, fun hc => ?_⟩
  exact ⟨hup, Or.inr (Or.inr ⟨_, by rw [e1]; exact (inclusion_mem D w).2,
    by rw [e1]; exact fun hh => hc (P.preimage_nearCore.subset hh)⟩)⟩

/-- So does the second strip in the second zone. -/
theorem stripMap_mem_zone' (hw : D.inclusion w ∉ P.nearCircles) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    stripMap D'.height P.Θ' τ (levelPoint D'.height P.Θ' P.c (D.inclusion w)) ∈ P.zone' ∧
      P.c ≤ D.height (stripMap D'.height P.Θ' τ (levelPoint D'.height P.Θ' P.c (D.inclusion w))) ∧
      D.height (stripMap D'.height P.Θ' τ (levelPoint D'.height P.Θ' P.c (D.inclusion w))) ≤ 0 := by
  have h' := P.side'.flow
  obtain ⟨hl, hlc, -⟩ :=
    P.side'.levelPoint_low P.neg_one_lt P.c_neg.le P.c_lt' (P.notMem_circle hw)
  obtain ⟨-, h2, -, h4⟩ := P.stripMap_spec (P.notMem_circle hw)
  generalize levelPoint D'.height P.Θ' P.c (D.inclusion w) = l at hlc h2 h4 ⊢
  obtain ⟨hlo, hup⟩ := height_stripMap_mem h' (P.side'.field_ne_zero_of_exists_time P.neg_one_lt
    P.c_lt' (hlc.trans_le P.c_neg.le) ⟨0, by rw [h'.map_zero, hlc]⟩) (hlc.trans_le P.c_neg.le) h2 hτ
  have e1 : P.Θ' ((1 - τ) * levelTime D'.height P.Θ' 0 l) (stripMap D'.height P.Θ' τ l) =
      D.inclusion w := by
    rw [← h4, stripMap, stripMap, ← h'.map_add]
    congr 1
    ring
  refine ⟨⟨hup, Or.inr (Or.inr ⟨_, by rw [e1]; exact (P.side'.range_eq.subset (mem_range_self w)).2,
    by rw [e1]; exact hw⟩)⟩, ?_, (P.height_nonpos _).1 hup⟩
  by_contra hlt
  rw [hlc] at hlo
  linarith [P.height_eq (q := stripMap D'.height P.Θ' τ l) (by linarith [P.lt_b])]

/-- The point of the surface off the middle parts of the bands is in both zones. -/
theorem inclusion_mem_zones (hw : D.inclusion w ∉ P.nearCircles) :
    D.inclusion w ∈ P.zone ∧ D.inclusion w ∈ P.zone' := by
  obtain ⟨-, -, h3, h4⟩ := P.stripMap_spec (P.notMem_circle hw)
  exact ⟨h3 ▸ (P.stripMap_mem_zone hw (right_mem_Icc.2 zero_le_one)).1,
    h4 ▸ (P.stripMap_mem_zone' hw (right_mem_Icc.2 zero_le_one)).1⟩

variable {e : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q}
  (he : ∀ i, Continuous fun q => (⟨q, e q i⟩ : TangentBundle (𝓡∂ 3) M))
  (hpos : ∀ q, D.height q ≤ 0 → IsPositiveFrame o q (e q))
  {u u' : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  (hu : Continuous fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M))
  (hu' : Continuous fun q => (⟨q, u' q⟩ : TangentBundle (𝓡∂ 3) M))
  (huz : ∀ q ∈ P.zone, u q = D.field q) (hu'z : ∀ q ∈ P.zone', u' q = D'.field q)
  {s t : M → ℂ × ℂ} (hs : ContinuousOn s {q | D.height q ≤ 0})
  (ht : ContinuousOn t {q | D.height q ≤ 0})
  (hsp : ∀ q, D.height q ≤ 0 → IsSpinor (frameCoordinates (e q) (u q)) (s q) ∧ s q ≠ 0)
  (htp : ∀ q, D.height q ≤ 0 → IsSpinor (frameCoordinates (e q) (u' q)) (t q) ∧ t q ≠ 0)
  (hsnap : ∀ q ∈ P.farZone, t q = snap (frameCoordinates (e q) (u' q)) (s q))

include he hpos hu hu' huz hu'z hs ht hsp htp hsnap in
/-- **No turning off the circles.**  Along a path of the surface that avoids the middle parts of
the bands and joins points outside the compact part, the factor from the second spinor to the
projection of the first has no change of logarithm. -/
theorem pathLogChange_factor_eq_zero {x y : D.Surface} (hx : x ∉ P.core) (hy : y ∉ P.core)
    (δ : Path x y) (hδ : ∀ a, D.inclusion (δ a) ∉ P.nearCircles) :
    Complex.pathLogChange (fun z => spinorFactor (t (D.inclusion z))
      (snap (frameCoordinates (e (D.inclusion z)) (u' (D.inclusion z))) (s (D.inclusion z)))) δ
      = 0 := by
  have h := P.side.flow
  have h' := P.side'.flow
  have hvc : ∀ q, D.height q = P.c → P.v q ≠ 0 := fun q hq =>
    P.side.field_ne_zero_of_exists_time P.neg_one_lt P.c_lt (hq.trans_le P.c_neg.le)
      ⟨0, by rw [h.map_zero, hq]⟩
  obtain ⟨_, _, hj, hjinj, hjpos, hjr⟩ :=
    exists_levelSurface (o := o) (c := P.c) h.contMDiff_height h.contMDiff_field
      fun q _ hq => h.mfderiv_pos q (hvc q hq)
  obtain ⟨ψ, F, K, hoff, X₁, X₂, lam, hF, hK, hFK, hFe, hKe, hpath, hsm, hcross, hX₁, hX₂, hind,
    hlam, hlam0, hdψ⟩ := P.exists_turning hj hjpos hjr
  have : IsManifold 𝓘(ℝ, ℂ) ∞ P.level := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : IsManifold 𝓘(ℝ, ℂ) 1 P.level := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let j : P.level → M := Subtype.val
  let j' : P.level → M := fun l => j (ψ l)
  have hFo : IsOpen Fᶜ := hF.isClosed.isOpen_compl
  -- every point off the feet is below a point of the surface
  have hwit : ∀ l ∉ F, ∃ w, (∀ i, w ∉ range (D.lower i)) ∧
      j l = levelPoint D.height P.Θ P.c (D.inclusion w) ∧
      j' l = levelPoint D'.height P.Θ' P.c (D.inclusion w) := fun l hl => by
    have hr : ∃ τ, D.height (P.Θ τ l) = 0 := by_contra fun hno => by
      obtain ⟨l', hl', he'⟩ := hFe.symm.subset ⟨l.2.1, l.2.2, hno⟩
      exact hl (Subtype.ext he' ▸ hl')
    obtain ⟨w, hw, -, hwl⟩ :=
      P.side.exists_crossing P.neg_one_lt P.c_neg.le P.c_lt l.2.1 l.2.2 hr
    exact ⟨w, hw, hwl.symm, hcross w hw l hwl.symm⟩
  have hcr : ∀ l ∉ F, (∃ τ, D.height (P.Θ τ (j l)) = 0) ∧
      (∃ τ, D'.height (P.Θ' τ (j' l)) = 0) ∧
      stripMap D.height P.Θ 1 (j l) = stripMap D'.height P.Θ' 1 (j' l) ∧
      D.height (stripMap D.height P.Θ 1 (j l)) = 0 := fun l hl => by
    obtain ⟨w, hw, e1, e2⟩ := hwit l hl
    obtain ⟨h1, h2, h3, h4⟩ := P.stripMap_spec hw
    rw [e1, e2]
    exact ⟨h1, h2, h3.trans h4.symm, (congrArg D.height h3).trans (inclusion_mem D w).2⟩
  have hjψ : ∀ l ∈ Fᶜ, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ j' l := fun l hl =>
    hj.contMDiffAt.comp l (hsm.contMDiffAt (hFo.mem_nhds hl))
  -- the path on the level
  let z : I → P.level := fun a => ⟨_, P.levelPoint_mem_level (P.notMem_circle (hδ a))⟩
  have hz : Continuous z := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun a =>
    (P.continuousAt_levelPoint (P.notMem_circle (hδ a))).comp δ.continuous.continuousAt) _
  have hzF : ∀ a, z a ∈ Fᶜ := fun a ha => by
    obtain ⟨-, -, hno⟩ := hFe.subset ⟨z a, ha, rfl⟩
    exact hno (P.side.levelPoint_low P.neg_one_lt P.c_neg.le P.c_lt (P.notMem_circle (hδ a))).2.2.1
  have hzψ : ∀ a, j' (z a) = levelPoint D'.height P.Θ' P.c (D.inclusion (δ a)) := fun a =>
    hcross _ (P.notMem_circle (hδ a)) (z a) rfl
  have hδend : ∀ i, i = (0 : I) ∨ i = 1 → δ i ∉ P.core := by
    rintro i (rfl | rfl)
    · rw [δ.source]; exact hx
    · rw [δ.target]; exact hy
  have hzK : ∀ i, i = (0 : I) ∨ i = 1 → z i ∉ K := fun i hi hmem =>
    (hKe _).1 hmem _ (hδend i hi) rfl
  let zp : Path (z 0) (z 1) := ⟨⟨z, hz⟩, rfl, rfl⟩
  obtain ⟨Hh⟩ := (hpath (hzK 0 (.inl rfl)) (hzK 1 (.inr rfl)) zp hzF).symm
  let l : I × I → P.level := fun p => Hh (p.2, p.1)
  have hl : Continuous l := Hh.continuous.comp (continuous_snd.prodMk continuous_fst)
  have hl0 : ∀ a, l (a, 0) = z a := fun a => Hh.apply_zero a
  have hl1 : ∀ a, l (a, 1) = ψ (z a) := fun a => Hh.apply_one a
  have hlside : ∀ i, i = (0 : I) ∨ i = 1 → ∀ b, l (i, b) = z i := by
    rintro i (rfl | rfl) b
    · exact Hh.source b
    · exact Hh.target b
  -- the two strips
  let W : I → TangentBundle 𝓘(ℝ, ℂ) P.level := fun a => ⟨z a, X₁ (z a)⟩
  have hcomb0 : ∀ (l : P.level) (c : ℂ), c ≠ 0 →
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) j l (c.re • X₁ l + c.im • X₂ l) ≠ 0 := fun l c hc h0 => by
    obtain ⟨h1, h2⟩ := hind l c.re c.im (hjinj l (h0.trans (map_zero _).symm))
    exact hc (Complex.ext h1 h2)
  have hψX : ∀ a, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) j' (z a) (X₁ (z a)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) j (ψ (z a))
        ((Complex.exp (lam (z a))).re • X₁ (ψ (z a)) +
          (Complex.exp (lam (z a))).im • X₂ (ψ (z a))) := fun a => by
    rw [← hdψ _ (hzF a)]
    exact mfderiv_comp_apply (g := j) (f := ψ) (z a) ((hj _).mdifferentiableAt (by simp))
      ((hsm.contMDiffAt (hFo.mem_nhds (hzF a))).mdifferentiableAt (by simp)) _
  have hX₁0 : ∀ a, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) j (W a).1 (W a).2 ≠ 0 := fun a h0 =>
    hcomb0 (z a) 1 one_ne_zero (by simpa [W] using h0)
  obtain ⟨hT₀, hN₀, hN₀0⟩ := normal_strip he hpos hs hsp h hFo (fun l _ => hj.contMDiffAt)
    (fun l => ⟨hvc _ l.2.2, l.2.2, l.2.1⟩) (fun l hl => (hcr l hl).1) (W := W) (hX₁.comp hz) hzF
    hX₁0 (fun p => (P.stripMap_mem_zone (hδ p.1) p.2.2).2.2.1) fun p => by
      obtain ⟨hm, hlo, hup, -⟩ := P.stripMap_mem_zone (hδ p.1) p.2.2
      exact (huz _ hm).trans (P.eq_field _ hlo hup).symm
  have hlev' : ∀ l : P.level, P.v' (j' l) ≠ 0 ∧ D'.height (j' l) = P.c ∧
      j' l ∈ (𝓡∂ 3).interior M := fun l => by
    have hc : D'.height (j' l) = P.c := P.height_eq_c_iff.2 (ψ l).2.2
    exact ⟨P.side'.field_ne_zero_of_exists_time P.neg_one_lt P.c_lt' (hc.trans_le P.c_neg.le)
      ⟨0, by rw [h'.map_zero, hc]⟩, hc, (ψ l).2.1⟩
  obtain ⟨hT₁, hN₁, hN₁0⟩ := normal_strip (k := j') (u := u') he hpos ht htp h' hFo hjψ hlev'
    (fun l hl => (hcr l hl).2.1) (W := W) (hX₁.comp hz) hzF
    (fun a => (hψX a).trans_ne (hcomb0 _ _ (Complex.exp_ne_zero _)))
    (fun p => by
      show D.height (stripMap _ _ _ (j' (z p.1))) ≤ 0
      rw [hzψ]
      exact (P.stripMap_mem_zone' (hδ p.1) p.2.2).2.2)
    fun p => by
      show u' (stripMap _ _ _ (j' (z p.1))) = _
      have key : ∀ q, q = levelPoint D'.height P.Θ' P.c (D.inclusion (δ p.1)) →
          u' (stripMap D'.height P.Θ' p.2 q) = P.v' (stripMap D'.height P.Θ' p.2 q) := by
        rintro q rfl
        obtain ⟨hm, hlo, hup⟩ := P.stripMap_mem_zone' (hδ p.1) p.2.2
        exact (hu'z _ hm).trans (P.eq_field' _ hlo hup).symm
      exact key _ (hzψ _)
  -- the bottom
  let V₁ : I × I → TangentBundle (𝓡∂ 3) M := fun p =>
    tangentMap 𝓘(ℝ, ℂ) (𝓡∂ 3) j ⟨l p, X₁ (l p)⟩
  let V₂ : I × I → TangentBundle (𝓡∂ 3) M := fun p =>
    tangentMap 𝓘(ℝ, ℂ) (𝓡∂ 3) j ⟨l p, X₂ (l p)⟩
  let c : I × I → ℂ := fun p => Complex.exp ((p.2 : ℝ) * lam (z p.1))
  let Yb : I × I → ℝ × ℂ := fun p =>
    (c p).re • coordsOf e (V₁ p) + (c p).im • coordsOf e (V₂ p)
  have hlow_b : ∀ p, D.height (j (l p)) ≤ 0 := fun p => (l p).2.2.trans_le P.c_neg.le
  have hYb : Continuous Yb := by
    have hc : Continuous c :=
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
        ((hlam.comp_continuous hz hzF).comp continuous_fst)).cexp
    have hV : ∀ {X : ∀ l : P.level, TangentSpace 𝓘(ℝ, ℂ) l},
        Continuous (fun l => (⟨l, X l⟩ : TangentBundle 𝓘(ℝ, ℂ) P.level)) →
        Continuous fun p => coordsOf e (tangentMap 𝓘(ℝ, ℂ) (𝓡∂ 3) j ⟨l p, X (l p)⟩) := fun hX =>
      (continuousOn_coordsOf he hpos).comp_continuous
        (((hj.of_le (by simp)).continuous_tangentMap le_rfl).comp (hX.comp hl)) hlow_b
    exact ((Complex.continuous_re.comp hc).smul (hV hX₁)).add
      ((Complex.continuous_im.comp hc).smul (hV hX₂))
  have hubot : ∀ l : P.level, j l ∈ P.farZone ∧ u (j l) = D.field (j l) ∧
      u' (j l) = D'.field (j l) := fun l => by
    have hfz : j l ∈ P.farZone := ⟨l.2.2.trans_le P.c_neg.le, Or.inl l.2.2.le⟩
    exact ⟨hfz, huz _ (P.farZone_subset hfz), hu'z _ (P.farZone_subset' hfz)⟩
  obtain ⟨hNb, hNb0⟩ := normal_segment he hpos hs hsp hu hu'
    (V := fun p => ⟨j (l p),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) j (l p) ((c p).re • X₁ (l p) + (c p).im • X₂ (l p))⟩)
    (φ := fun p => j (l p)) (fun p => rfl) (Y := Yb) (fun p => by
      simp only [Yb, V₁, V₂, coordsOf, tangentMap, map_add, map_smul]
      rfl)
    hYb (continuous_subtype_val.comp hl) hlow_b (fun p τ hτ => by
      rw [(hubot _).2.1, (hubot _).2.2]
      exact P.height_deriv_segment_level (l p).2.2 hτ)
    (fun p => by
      have h := mfderiv_comp (l p) ((P.side.flow.contMDiff_height _).mdifferentiableAt (by simp))
        ((hj (l p)).mdifferentiableAt (by simp))
      rw [show D.height ∘ j = fun _ => P.c from funext fun y => y.2.2, mfderiv_const] at h
      exact (DFunLike.congr_fun h _).symm)
    fun p => hcomb0 _ _ (Complex.exp_ne_zero _)
  -- the top
  let T₀ : I × I → TangentBundle (𝓡∂ 3) M := fun p => stripVector D.height P.Θ j p.2 (W p.1)
  let T₁ : I × I → TangentBundle (𝓡∂ 3) M := fun p => stripVector D'.height P.Θ' j' p.2 (W p.1)
  let qt : I → M := fun a => D.inclusion (δ a)
  have hqt : ∀ a, (T₀ (a, 1)).1 = qt a := fun a => (P.stripMap_spec (P.notMem_circle (hδ a))).2.2.1
  have hqlow : ∀ a, D.height (qt a) ≤ 0 := fun a => (inclusion_mem D (δ a)).2.le
  have hutop : ∀ a, u (qt a) = D.field (qt a) ∧ u' (qt a) = D'.field (qt a) := fun a =>
    ⟨huz _ (P.inclusion_mem_zones (hδ a)).1, hu'z _ (P.inclusion_mem_zones (hδ a)).2⟩
  have hqtc : Continuous qt := D.isEmbedding.continuous.comp δ.continuous
  obtain ⟨hNt, hNt0⟩ := normal_segment he hpos hs hsp hu hu'
    (V := fun p => T₀ (p.1, 1)) (φ := fun p => qt p.1) (fun p => hqt p.1)
    (Y := fun p => coordsOf e (T₀ (p.1, 1))) (fun p => rfl)
    ((continuousOn_coordsOf he hpos).comp_continuous
      (hT₀.comp (continuous_fst.prodMk continuous_const)) fun p =>
        (congrArg D.height (hqt p.1)).trans_le (hqlow p.1))
    (hqtc.comp continuous_fst) (fun p => hqlow p.1) (fun p τ hτ => by
      rw [(hutop p.1).1, (hutop p.1).2]
      exact P.height_deriv_segment_surface _ hτ)
    (fun p => by
      have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3)
          (fun y => stripMap D.height P.Θ ((1 : I) : ℝ) (j y)) (z p.1) :=
        ((contMDiffAt_stripMap h hj.contMDiffAt (z p.1).2.1 (hvc _ (z p.1).2.2)
          (hcr _ (hzF p.1)).1 _).comp (z p.1) (f := fun y : P.level => (((1 : I) : ℝ), y))
            (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
      have h := mfderiv_comp (z p.1)
        ((P.side.flow.contMDiff_height _).mdifferentiableAt (by simp)) hd
      have hev : D.height ∘ (fun y => stripMap D.height P.Θ ((1 : I) : ℝ) (j y)) =ᶠ[𝓝 (z p.1)]
          fun _ => (0 : ℝ) :=
        (hFo.eventually_mem (hzF p.1)).mono fun y hy => (hcr y hy).2.2.2
      rw [hev.mfderiv_eq, mfderiv_const] at h
      exact (DFunLike.congr_fun h _).symm)
    fun p => by
      have hne := mfderiv_stripMap_ne_smul h (hj.contMDiffAt (x := z p.1))
        (Eventually.of_forall fun y => ⟨hvc _ y.2.2, y.2.2⟩) (z p.1).2.1 (hcr _ (hzF p.1)).1
        (hX₁0 p.1) ((1 : I) : ℝ) 0
      rw [zero_smul] at hne
      exact hne
  -- the factor
  let f : I → ℂ := fun a => spinorFactor (t (qt a))
    (snap (frameCoordinates (e (qt a)) (u' (qt a))) (s (qt a)))
  have hu'0 : ∀ a, u' (qt a) ≠ 0 := fun a h0 => by
    have hp := P.height_deriv_segment_surface (δ a) (τ := 1) (by simp)
    rw [sub_self, zero_smul, zero_add, one_smul, ← (hutop a).2, h0, map_zero] at hp
    exact lt_irrefl _ hp
  have hn'0 : ∀ a, frameCoordinates (e (qt a)) (u' (qt a)) ≠ 0 := fun a =>
    D.lowerCoordinates_ne_zero hpos (hqlow a) (hu'0 a)
  have hfa : ∀ a, snap (frameCoordinates (e (qt a)) (u' (qt a))) (s (qt a)) =
      (f a * (t (qt a)).1, f a * (t (qt a)).2) := fun a =>
    eq_spinorFactor (hn'0 a) (htp _ (hqlow a)).1 (htp _ (hqlow a)).2 (isSpinor_snap _ _)
  have hfc : Continuous f := continuousOn_univ.1 <| continuousOn_spinorFactor
    (ht.comp_continuous hqtc hqlow).continuousOn
    (continuousOn_snap ((D.continuousOn_lowerCoordinates he hpos hu').comp_continuous hqtc
      hqlow).continuousOn (hs.comp_continuous hqtc hqlow).continuousOn fun a _ => hn'0 a)
    fun a _ => (htp _ (hqlow a)).2
  have hf0 : ∀ a, f a ≠ 0 := fun a h0 => by
    have hsg : ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • u (qt a) + τ • u' (qt a) ≠ 0 := fun τ hτ h00 => by
      have hp := P.height_deriv_segment_surface (δ a) hτ
      rw [← (hutop a).1, ← (hutop a).2, h00, map_zero] at hp
      exact lt_irrefl _ hp
    refine (isSpinor_segmentSpinor hpos hsp (hqlow a) hsg (ρ := 1) (by simp)).2 ?_
    rw [segmentSpinor, sub_self, zero_smul, zero_add, one_smul, hfa a, h0, zero_mul, zero_mul]
    rfl
  -- the sides
  have hends : ∀ i, i = (0 : I) ∨ i = 1 → ∀ b : I, T₁ (i, b) = T₀ (i, b) ∧
      t (T₀ (i, b)).1 = s (T₀ (i, b)).1 ∧ u' (T₀ (i, b)).1 = u (T₀ (i, b)).1 := fun i hi b => by
    have hev : (fun y => stripMap D'.height P.Θ' b (j' y)) =ᶠ[𝓝 (z i)]
        fun y => stripMap D.height P.Θ b (j y) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (hzK i hi)] with y hy
      obtain ⟨w, hw, hwy⟩ : ∃ w ∉ P.core, levelPoint D.height P.Θ P.c (D.inclusion w) = j y := by
        simpa [not_forall] using mt (hKe y).2 hy
      show stripMap _ _ _ (j (ψ y)) = stripMap _ _ _ (j y)
      rw [show ψ y = y from hoff hy, ← hwy]
      exact (P.stripMap_eq_outside (fun hh => hw (interior_subset hh)) b.2).1
    have hout : δ i ∉ interior P.core := fun hh => hδend i hi (interior_subset hh)
    obtain ⟨-, hfield⟩ := P.stripMap_eq_outside hout b.2
    obtain ⟨hm, hlo, hup, hfar⟩ := P.stripMap_mem_zone (hδ i) b.2
    have huu : u' (T₀ (i, b)).1 = u (T₀ (i, b)).1 :=
      (hu'z _ (P.farZone_subset' (hfar hout))).trans (hfield.trans (huz _ hm).symm)
    have hu0 : u (T₀ (i, b)).1 ≠ 0 := by
      show u (stripMap _ _ _ (levelPoint _ _ _ (D.inclusion (δ i)))) ≠ 0
      rw [huz _ hm, ← P.eq_field _ hlo hup]
      exact h.field_flow_ne_zero (hvc _ (z i).2.2) _
    refine ⟨tangentMap_congr hev, ?_, huu⟩
    refine (hsnap _ (hfar hout)).trans ?_
    show snap (frameCoordinates (e (T₀ (i, b)).1) (u' (T₀ (i, b)).1)) _ = _
    rw [huu]
    exact snap_eq_self (D.lowerCoordinates_ne_zero hpos hup hu0) (hsp _ hup).1
  have hu0bot : ∀ a, u (j (z a)) ≠ 0 := fun a => by
    rw [(hubot _).2.1, ← P.eq_field _ (z a).2.2.ge (hlow_b (a, 0) |>.trans' (by rw [hl0]))]
    exact hvc _ (z a).2.2
  have hu0top : ∀ a, u (qt a) ≠ 0 := fun a => by
    rw [(hutop a).1, ← P.eq_field _ ((inclusion_mem D _).2.ge.trans' P.c_neg.le) (hqlow a)]
    exact P.side.field_ne_zero_of_eq_zero (inclusion_mem D _).2
  have hV : ∀ p m, l p = m → V₁ p = tangentMap 𝓘(ℝ, ℂ) (𝓡∂ 3) j ⟨m, X₁ m⟩ ∧
      V₂ p = tangentMap 𝓘(ℝ, ℂ) (𝓡∂ 3) j ⟨m, X₂ m⟩ := by
    rintro p m rfl
    exact ⟨rfl, rfl⟩
  -- assemble
  refine logChange_eq_zero_of_squares hN₀ hN₁ hNb hNt hN₀0 hN₁0 hNb0 hNt0 hfc hf0 (fun a => ?_)
    (fun a => ?_) (fun a => ?_) (fun a => ?_) fun i hi b => ⟨?_, ?_, ?_⟩
  · have hT : T₀ (a, 0) = tangentMap 𝓘(ℝ, ℂ) (𝓡∂ 3) j (W a) := tangentMap_congr
      (Eventually.of_forall fun y => by simp [stripMap, h.map_zero])
    show normal _ (Yb (a, 0)) = normal (s (T₀ (a, 0)).1) (coordsOf e (T₀ (a, 0)))
    rw [hT]
    simp only [Yb, c, (hV _ _ (hl0 a)).1, (hV _ _ (hl0 a)).2, hl0, Set.Icc.coe_zero,
      Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, Complex.one_re, Complex.one_im, one_smul, zero_smul, add_zero]
    rw [segmentSpinor_self hpos hsp ((z a).2.2.trans_le P.c_neg.le) (hu0bot a) (Or.inr rfl)]
    rfl
  · have hT : T₁ (a, 0) = tangentMap 𝓘(ℝ, ℂ) (𝓡∂ 3) j' (W a) := tangentMap_congr
      (Eventually.of_forall fun y => by simp [stripMap, h'.map_zero])
    show normal _ (Yb (a, 1)) = normal (t (T₁ (a, 0)).1) (coordsOf e (T₁ (a, 0)))
    rw [hT]
    simp only [Yb, c, (hV _ _ (hl1 a)).1, (hV _ _ (hl1 a)).2, hl1, Set.Icc.coe_one,
      Complex.ofReal_one, one_mul]
    show _ = normal (t (j (ψ (z a)))) (frameCoordinates (e (j (ψ (z a))))
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) j' (z a) (X₁ (z a))))
    rw [hψX a, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
      hsnap _ (hubot (ψ (z a))).1, segmentSpinor, sub_self, zero_smul, zero_add, one_smul]
    rfl
  · show normal (segmentSpinor e u u' s ((0 : I) : ℝ) (qt a)) _ =
      normal (s (T₀ (a, 1)).1) (coordsOf e (T₀ (a, 1)))
    rw [Set.Icc.coe_zero, segmentSpinor_self hpos hsp (hqlow a) (hu0top a) (Or.inr rfl), hqt]
  · have hT : T₁ (a, 1) = T₀ (a, 1) := tangentMap_congr
      ((hFo.eventually_mem (hzF a)).mono fun y hy => (hcr y hy).2.2.1.symm)
    show normal (segmentSpinor e u u' s ((1 : I) : ℝ) (qt a)) _ =
      _ * normal (t (T₁ (a, 1)).1) (coordsOf e (T₁ (a, 1)))
    rw [hT, hqt, segmentSpinor, Set.Icc.coe_one, sub_self, zero_smul, zero_add, one_smul, hfa a,
      normal_mul]
  · obtain ⟨hT, hts, -⟩ := hends i hi b
    show normal (s (T₀ (i, b)).1) (coordsOf e (T₀ (i, b))) =
      normal (t (T₁ (i, b)).1) (coordsOf e (T₁ (i, b)))
    rw [hT, hts]
  · have huu : u' (j (z i)) = u (j (z i)) := by
      have hh := (hends i hi 0).2.2
      have hp0 : (T₀ (i, 0)).1 = j (z i) := by simp [T₀, W, stripVector, stripMap, h.map_zero]
      rwa [hp0] at hh
    show normal (segmentSpinor e u u' s (b : ℝ) (j (l (i, b)))) (Yb (i, b)) =
      normal (segmentSpinor e u u' s ((0 : I) : ℝ) (j (l (i, 0)))) (Yb (i, 0))
    simp only [Yb, c, (hV _ _ (hlside i hi _)).1, (hV _ _ (hlside i hi _)).2, hlside i hi,
      hlam0 _ (hzK i hi), mul_zero]
    rw [segmentSpinor_self hpos hsp ((z i).2.2.trans_le P.c_neg.le) (hu0bot i) (Or.inl huu),
      segmentSpinor_self hpos hsp ((z i).2.2.trans_le P.c_neg.le) (hu0bot i) (Or.inl huu)]
  · have huu : u' (qt i) = u (qt i) := by
      have hh := (hends i hi 1).2.2
      rwa [hqt] at hh
    show normal (segmentSpinor e u u' s (b : ℝ) (qt i)) _ =
      normal (segmentSpinor e u u' s ((0 : I) : ℝ) (qt i)) _
    rw [Set.Icc.coe_zero, segmentSpinor_self hpos hsp (hqlow i) (hu0top i) (Or.inl huu),
      segmentSpinor_self hpos hsp (hqlow i) (hu0top i) (Or.inl huu)]

end SideData

end FarFloer.Sutured

end
