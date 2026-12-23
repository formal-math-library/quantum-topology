/-
The orientation of rectangles is transported along paths of readings.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.FramedPath
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FamilyTransport

/-!
# Transport of the orientation

Every reading of a rectangle of a space has a gauge.  Near a parameter the sections of a path of
readings stay below the radius of one common frame, so a border has one value while it frames,
and from node to node of a subdivision the value changes by the relative signs, so in all by the
transported sign.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleSpace.exists_gaugedReading`: readings have gauges.
* `FloerTheory.RectangleSigns.IsRectangleSpace.rectangleOrientation_laws`: the signs of framings.
* `FloerTheory.RectangleSigns.IsRectangleSpace.rectangleOrientation_transport`: the transport.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- A value of borders that changes at each parameter by the relative signs and is constant where
a border frames changes along a path by the transported sign. -/
theorem value_eq_mul_transport {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : ℝ → W →L[ℝ] E} {val : ℝ → Border W E → ℤ}
    (hrel : ∀ t ∈ Icc (0 : ℝ) 1, ∀ f g : Border W E, f.IsFraming (D t) ⊤ ⊤ (boundedForms W) →
      g.IsFraming (D t) ⊤ ⊤ (boundedForms W) →
      val t g = val t f * relSign (D t) ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E)
        (boundedForms W) f g)
    (hconst : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → ∀ f : Border W E,
      (∀ t ∈ Icc a b, f.IsFraming (D t) ⊤ ⊤ (boundedForms W)) → val b f = val a f)
    {f g : Border W E} {σ : ℤ} (hf : f.IsFraming (D 0) ⊤ ⊤ (boundedForms W))
    (hg : g.IsFraming (D 1) ⊤ ⊤ (boundedForms W)) (hσ : IsBanachTransport D f g σ) :
    val 1 g = σ * val 0 f := by
  obtain ⟨-, N, r, b, r0, r1, hm, hfr, -, rfl⟩ := hσ
  have hr := mem_Icc_of_subdivision r0 r1 hm
  have hle : ∀ n : Fin (N + 1), r n.castSucc ≤ r n.succ := fun n =>
    hm.monotone Fin.castSucc_lt_succ.le
  have hseg : ∀ n, val (r n.succ) (b n) = val (r n.castSucc) (b n) := fun n =>
    hconst _ _ (hr _).1 (hle n) (hr _).2 _ (hfr n)
  have hstep : ∀ n : Fin N, val (r n.succ.castSucc) (b n.succ) =
      val (r n.castSucc.castSucc) (b n.castSucc) *
        relSign (D (r n.succ.castSucc)) ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E)
          (boundedForms W) (b n.castSucc) (b n.succ) := fun n => by
    rw [← hseg n.castSucc, Fin.succ_castSucc]
    refine hrel _ (hr _) _ _ ?_ (hfr n.succ _ (left_mem_Icc.2 (hle _)))
    have := hfr n.castSucc _ (right_mem_Icc.2 (hle _))
    rwa [Fin.succ_castSucc] at this
  have hlast := hseg (Fin.last N)
  have h0 : (b 0).IsFraming (D 0) ⊤ ⊤ (boundedForms W) := by
    have := hfr 0 _ (left_mem_Icc.2 (hle 0))
    rwa [Fin.castSucc_zero, r0] at this
  have h1 : (b (Fin.last N)).IsFraming (D 1) ⊤ ⊤ (boundedForms W) := by
    have := hfr (Fin.last N) _ (right_mem_Icc.2 (hle _))
    rwa [Fin.succ_last, r1] at this
  rw [Fin.succ_last, r1] at hlast
  rw [hrel 1 (right_mem_Icc.2 zero_le_one) _ _ h1 hg, hlast,
    eq_mul_prod_of_step (P := fun n => val (r n.castSucc) (b n)) hstep]
  simp only [Fin.castSucc_zero, r0]
  rw [hrel 0 (left_mem_Icc.2 zero_le_one) _ _ hf h0]
  ring

/-- Near a parameter the straight paths to it keep a continuous family of sections close. -/
theorem eventually_exists_segment {d : ℕ} {h : ℝ} {hh : 1 / 5 ≤ h} {ξ : ℝ → RectangleW d hh}
    {a b τ₀ r₀ r' : ℝ} (hξ : ContinuousOn ξ (Icc a b)) (hτ₀ : τ₀ ∈ Icc a b) (hr : r₀ < r')
    (hle : ∀ p, ‖Punctured.rep (ξ τ₀) p‖ ≤ r₀) :
    ∀ᶠ τ in 𝓝[Icc a b] τ₀, ∃ c : ℝ → ℝ, Continuous c ∧ c 0 = τ₀ ∧ c 1 = τ ∧
      ∀ s, c s ∈ Icc a b ∧ ∀ p, ‖Punctured.rep (ξ (c s)) p‖ ≤ r' := by
  obtain ⟨C, hC, hC'⟩ := exists_norm_jet_fst_le (d := d) hh
  have hdiff : Tendsto (fun τ => C * ‖ξ τ - ξ τ₀‖) (𝓝[Icc a b] τ₀) (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (hξ τ₀ hτ₀)).const_mul C
  obtain ⟨e, he, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (hdiff.eventually_le_const (sub_pos.2 hr))
  refine Metric.mem_nhdsWithin_iff.2 ⟨e, he, fun τ hτ => ?_⟩
  refine ⟨fun s => τ₀ + (projIcc 0 1 zero_le_one s : ℝ) * (τ - τ₀), continuous_const.add
    ((continuous_subtype_val.comp continuous_projIcc).mul continuous_const), by simp, by simp,
    fun s => ?_⟩
  have hs := (projIcc 0 1 zero_le_one s).2
  have hmem := (convex_Icc a b).add_smul_sub_mem hτ₀ hτ.2 hs
  refine ⟨hmem, fun p => ?_⟩
  have hd : τ₀ + (projIcc 0 1 zero_le_one s : ℝ) * (τ - τ₀) ∈ ball τ₀ e := by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1]
    exact ((mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)).trans_eq (one_mul _)).trans_lt
      (Real.dist_eq τ τ₀ ▸ mem_ball.1 hτ.1)
  set t := τ₀ + (projIcc 0 1 zero_le_one s : ℝ) * (τ - τ₀)
  have h1 : ‖Punctured.rep (ξ t) p - Punctured.rep (ξ τ₀) p‖ ≤ C * ‖ξ t - ξ τ₀‖ := by
    refine le_trans (le_of_eq ?_) ((hC' (ξ t - ξ τ₀)).1 p)
    rw [map_sub, Pi.sub_apply]
  have h2 : C * ‖ξ t - ξ τ₀‖ ≤ r' - r₀ := hball ⟨hd, hmem⟩
  show ‖Punctured.rep (ξ t) p‖ ≤ r'
  linarith [norm_le_norm_add_norm_sub' (Punctured.rep (ξ t) p) (Punctured.rep (ξ τ₀) p), hle p]

section Multi

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v M)
  (hM : ∀ q ∈ M, 1 / 5 ≤ q.1)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)

include Δ hij hjl hlo hio hP hJ hS hM hF in
/-- **Every reading of a rectangle of a space has a gauge.** -/
theorem IsRectangleSpace.exists_gaugedReading
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hq : q ∈ M) {h : ℝ}
    {hh : 1 / 5 ≤ h} {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ} {δ : ℝ}
    {ξ : RectangleW D.d hh}
    (hr : IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o) J q hh Φ Ψ δ ξ) :
    ∃ (V : Set ((ℝ × ℝ) × (Fin D.d → ℂ)))
      (W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)) (ρ R : ℝ) (k : ℤ)
      (G : ℝ × ℝ → RealLinearMaps D.d),
      IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V W ρ R ∧
      IsDecayingSection hh ρ ξ ∧ IsGaugedReading F x y z v hh Φ δ ξ k G := by
  have hH : 1 / 5 ≤ h + δ := by
    obtain ⟨_, _, _, _, _, _, _, _, -, -, hq', -⟩ := hr
    exact hq' ▸ hM q hq
  obtain ⟨V, W, ρ, R, hc, hδ, hξ⟩ :=
    hS.isDecayingSection Δ hij hjl hlo hio hP hJ hq hr hH
  obtain ⟨r, hrρ, hle⟩ := hξ.norm_le
  obtain ⟨K, κ, hκ, hd⟩ := hξ.decay
  obtain ⟨k, G, hG⟩ := exists_rectangleGauge hF hc hrρ hle hξ.smooth
    (fun p _ he m => Punctured.rep_mem_edge ξ he m) hκ hd
  exact ⟨V, W, ρ, R, k, _, hc, hξ, hG.isGaugedReading Δ hP hJ hc hξ hF hδ hH⟩

variable {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  (hsgn : ∀ k, IsRectangleSignSystem (F.angles x y z v k) (sgn (F.angles x y z v k)))
  (hφ : ∀ k, IsGenericEnds (F.angles x y z v k))
  {h : ℝ} {hh : 1 / 5 ≤ h} {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}

include Δ hij hjl hlo hio hP hJ hS hM hF hsgn hφ in
/-- **The orientation signs framings** and changes by relative signs. -/
theorem IsRectangleSpace.rectangleOrientation_laws
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hq : q ∈ M) {δ : ℝ}
    {ξ : RectangleW D.d hh}
    (hr : IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o) J q hh Φ Ψ δ ξ)
    {f g : RectangleBorder D.d hh} (hf : IsRectangleFraming f (sliceLinearization J hh Φ δ ξ)) :
    (rectangleOrientation J F sgn x y z v h hh Φ δ ξ f = 1 ∨
      rectangleOrientation J F sgn x y z v h hh Φ δ ξ f = -1) ∧
    (IsRectangleFraming g (sliceLinearization J hh Φ δ ξ) →
      rectangleOrientation J F sgn x y z v h hh Φ δ ξ g =
        rectangleOrientation J F sgn x y z v h hh Φ δ ξ f *
          relSign (sliceLinearization J hh Φ δ ξ)
            ((⊤ : Submodule ℝ (RectangleW D.d hh)) : Set (RectangleW D.d hh))
            (⊤ : Submodule ℝ (RectangleE D.d h)) (boundedForms (RectangleW D.d hh)) f g) := by
  obtain ⟨V, W, ρ, R, k, G, hc, hξ, hG⟩ :=
    hS.exists_gaugedReading Δ hij hjl hlo hio hP hJ hM hF hq hr
  have he := fun b hb => hG.rectangleOrientation_eq Δ hP hJ hS hF hc hξ hsgn hφ (b := b) hb
  rw [he f hf]
  refine ⟨hG.eq_one_or Δ hP hJ hS hc hξ (hsgn k) (hφ k) hF hf, fun hg => ?_⟩
  rw [he g hg]
  exact hG.mul_relSign Δ hP hJ hS hc hξ (hsgn k) (hφ k) hF hf hg

variable {δ : ℝ → ℝ} {ξ : ℝ → RectangleW D.d hh}
  {q : ℝ → ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hr : ∀ τ ∈ Icc (0 : ℝ) 1, q τ ∈ M ∧
    IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o) J (q τ) hh Φ Ψ (δ τ) (ξ τ))
  (hδc : ContinuousOn δ (Icc 0 1)) (hξc : ContinuousOn ξ (Icc 0 1))
  (hDc : ContinuousOn (fun τ => sliceLinearization J hh Φ (δ τ) (ξ τ)) (Icc 0 1))

include Δ hP hJ hS hF hsgn hφ in
/-- A common frame gives one value along a short path. -/
theorem IsCommonFrame.rectangleOrientation_eq {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R r r' : ℝ} {k : ℤ}
    {Q : (ℝ × ℝ) × (Fin D.d → ℂ) → RealLinearMaps D.d}
    (hc : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V W ρ R)
    (hQ : IsCommonFrame F h Φ x y z v k r Q) (hr'r : r' < r) (hrρ : r < ρ)
    {δ₁ : ℝ → ℝ} {ξ₁ : ℝ → RectangleW D.d hh}
    (hset : ∀ τ, |δ₁ τ| < bandRadius h ∧ 1 / 5 ≤ h + δ₁ τ ∧ IsDecayingSection hh ρ (ξ₁ τ) ∧
      ∀ p, ‖Punctured.rep (ξ₁ τ) p‖ ≤ r')
    (hδ₁ : Continuous δ₁) (hξ₁ : Continuous ξ₁)
    (hD₁ : Continuous fun τ => sliceLinearization J hh Φ (δ₁ τ) (ξ₁ τ))
    {f : RectangleBorder D.d hh}
    (hf : ∀ τ, IsRectangleFraming f (sliceLinearization J hh Φ (δ₁ τ) (ξ₁ τ))) :
    rectangleOrientation J F sgn x y z v h hh Φ (δ₁ 1) (ξ₁ 1) f =
      rectangleOrientation J F sgn x y z v h hh Φ (δ₁ 0) (ξ₁ 0) f := by
  have hG := hQ.isGaugedReading Δ hP hJ hF hc hr'r hset
  rw [(hG 1).rectangleOrientation_eq Δ hP hJ hS hF hc (hset 1).2.2.1 hsgn hφ (hf 1),
    (hG 0).rectangleOrientation_eq Δ hP hJ hS hF hc (hset 0).2.2.1 hsgn hφ (hf 0)]
  exact hQ.gaugedBandSign_eq Δ hP hJ hS hF hc hr'r hrρ hset hsgn hφ hδ₁ hξ₁ hD₁
    (fun τ _ => hf τ) (hG 0) (hG 1)

include Δ hij hjl hlo hio hP hJ hS hM hF hsgn hφ hr hδc hξc hDc in
/-- **Near a parameter a border has one value while it frames.** -/
theorem IsRectangleSpace.eventually_rectangleOrientation_eq {a b τ₀ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hτ₀ : τ₀ ∈ Icc a b) {f : RectangleBorder D.d hh}
    (hf : ∀ τ ∈ Icc a b, IsRectangleFraming f (sliceLinearization J hh Φ (δ τ) (ξ τ))) :
    ∀ᶠ τ in 𝓝[Icc a b] τ₀, rectangleOrientation J F sgn x y z v h hh Φ (δ τ) (ξ τ) f =
      rectangleOrientation J F sgn x y z v h hh Φ (δ τ₀) (ξ τ₀) f := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  obtain ⟨hq₀, hr₀⟩ := hr τ₀ (hsub hτ₀)
  obtain ⟨V, W, ρ, R, k₀, G₀, hc, hξ₀, -⟩ :=
    hS.exists_gaugedReading Δ hij hjl hlo hio hP hJ hM hF hq₀ hr₀
  obtain ⟨r₀, hr₀ρ, hle₀⟩ := hξ₀.norm_le
  obtain ⟨r, hr₀r, hrρ⟩ := exists_between (max_lt hr₀ρ hc.radius_pos)
  obtain ⟨r', hr₀r', hr'r⟩ := exists_between hr₀r
  obtain ⟨k, Q, hQ⟩ := exists_commonFrame hF hh hc ((le_max_right _ _).trans_lt hr₀r) hrρ
  filter_upwards [eventually_exists_segment (hξc.mono hsub) hτ₀
    ((le_max_left _ _).trans_lt hr₀r') hle₀] with τ hτ
  obtain ⟨c, hcc, hc0, hc1, hmem⟩ := hτ
  have hm : ∀ s, c s ∈ Icc (0 : ℝ) 1 := fun s => hsub (hmem s).1
  have hset : ∀ s, |δ (c s)| < bandRadius h ∧ 1 / 5 ≤ h + δ (c s) ∧
      IsDecayingSection hh ρ (ξ (c s)) ∧ ∀ p, ‖Punctured.rep (ξ (c s)) p‖ ≤ r' := fun s => by
    obtain ⟨hq, hrs⟩ := hr _ (hm s)
    obtain ⟨V', W', ρ', R', k', G', -, hξ', hG'⟩ :=
      hS.exists_gaugedReading Δ hij hjl hlo hio hP hJ hM hF hq hrs
    exact ⟨hG'.abs_lt, hG'.le_height, ⟨hξ'.smooth, ⟨r', hr'r.trans hrρ, (hmem s).2⟩, hξ'.decay⟩,
      (hmem s).2⟩
  have key := hQ.rectangleOrientation_eq Δ hP hJ hS hF hsgn hφ hc hr'r hrρ hset
    (δ₁ := fun s => δ (c s)) (ξ₁ := fun s => ξ (c s)) (hδc.comp_continuous hcc hm)
    (hξc.comp_continuous hcc hm) (hDc.comp_continuous hcc hm) fun s => hf _ (hmem s).1
  simpa only [hc0, hc1] using key

include Δ hij hjl hlo hio hP hJ hS hM hF hsgn hφ hr hδc hξc hDc in
/-- **The orientation is transported along paths of readings.** -/
theorem IsRectangleSpace.rectangleOrientation_transport {f g : RectangleBorder D.d hh} {s : ℤ}
    (hf : IsRectangleFraming f (sliceLinearization J hh Φ (δ 0) (ξ 0)))
    (hg : IsRectangleFraming g (sliceLinearization J hh Φ (δ 1) (ξ 1)))
    (hs : TransportSign (fun τ => ⇑(sliceLinearization J hh Φ (δ τ) (ξ τ)))
      ((⊤ : Submodule ℝ (RectangleW D.d hh)) : Set (RectangleW D.d hh))
      (⊤ : Submodule ℝ (RectangleE D.d h)) (boundedForms (RectangleW D.d hh)) f g s) :
    rectangleOrientation J F sgn x y z v h hh Φ (δ 1) (ξ 1) g =
      s * rectangleOrientation J F sgn x y z v h hh Φ (δ 0) (ξ 0) f := by
  refine value_eq_mul_transport (D := fun τ => sliceLinearization J hh Φ (δ τ) (ξ τ))
    (val := fun τ b => rectangleOrientation J F sgn x y z v h hh Φ
    (δ τ) (ξ τ) b) (fun t ht f₁ g₁ hf₁ hg₁ => ?_) (fun a b ha hab hb f₁ hf₁ => ?_) hf hg hs
  · obtain ⟨hq, hrt⟩ := hr t ht
    exact (hS.rectangleOrientation_laws Δ hij hjl hlo hio hP hJ hM hF hsgn hφ hq hrt hf₁).2 hg₁
  · refine isPreconnected_Icc.constant (f := fun τ => rectangleOrientation J F sgn x y z v h hh Φ
      (δ τ) (ξ τ) f₁) (fun τ₀ hτ₀ => ?_) (right_mem_Icc.2 hab) (left_mem_Icc.2 hab)
    exact continuousWithinAt_const.congr_of_eventuallyEq
      (hS.eventually_rectangleOrientation_eq Δ hij hjl hlo hio hP hJ hM hF hsgn hφ hr hδc hξc hDc
        ha hb hτ₀ hf₁) rfl

end Multi

end FloerTheory.RectangleSigns

end
