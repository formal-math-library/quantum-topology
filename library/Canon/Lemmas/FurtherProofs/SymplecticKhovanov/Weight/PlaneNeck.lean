/-
Sections over a neck with a flow that turns the planes.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.CutOffPlanes
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckPoints
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PushedPlanes

/-!
# Necks with a flow that turns the planes

On a neck the fibres are pushed by a flow that turns the planes far out.  To have data of a neck
this flow is cut off.  If the time of the push is small, then the sections over the half disc do not
see the cut-off: their coordinates in the planes are bounded by the values on the arc.  So in the
coordinates of the neck they are solutions for the flow itself.

## Main results

* `SymplecticKhovanov.exists_isTermSolution_of_cutOffNeck`: the bounds and the solution over the
  half disc.
* `SymplecticKhovanov.IsTurningFlow.exists_neckData`: **sections over a neck**.
-/

open Set EmbeddedKahler FloerAnalysis Filter Function HeegaardFloer SeidelSmith
open scoped ContDiff Manifold Topology

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {M : Type}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- The flow does not leave a large box in the planes. -/
theorem IsPlaneFlow.norm_snd_lt {κ : M × (Fin N → ℂ) → PlaneSpace E N} {C : Set M} {S : Set ℂ}
    {R R' : ℝ} {l : ℝ → ℝ} {F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)}
    (hF : IsPlaneFlow (d := d) κ C S R l F) (hR : R ≤ R') (t : ℝ) {p : M × (Fin N → ℂ)} {k : Fin N}
    (hp : ‖p.2 k‖ < R') : ‖(F t p).2 k‖ < R' := by
  by_contra! h
  have h1 := hF.snd_eq_exp (-t) (F t p) k (hR.trans h)
  rw [← hF.add, neg_add_cancel, hF.zero, ← Complex.ofReal_neg] at h1
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at hp
  exact hp.not_ge h

variable [Nonempty M] {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : M → X}

/-- A first bound of the planes over a half disc, with the flow cut off. -/
theorem norm_plane_le_of_cutOffNeck (hj : Manifold.IsChartExtension (Fin d → ℂ) j)
    {κ : M × (Fin N → ℂ) → PlaneSpace E N} {B : Set (M × (Fin N → ℂ))} {a r ρ R : ℝ}
    {D : NeckData (d + N) (M × (Fin N → ℂ))} (hD : D.IsTamed κ B) (ha : 0 < a) (hr : 0 < r)
    (hr' : r ≤ 1 / 16) (hρ : ρ < 1) (hR : 0 ≤ R) {b : Bool}
    (hDR : ∀ t, CoversPlanes {ζ | R < ‖ζ‖} (D.fibres a r b t))
    (hY : ∀ p k, R < ‖p.2 k‖ → ((joinEquiv d N).symm (D.velocity p)).2 k = 0)
    {V : Bool → Set (M × (Fin N → ℂ))} {e : ℂ} (he : e ≠ 0)
    (hV : ∀ p ∈ V b, ∀ k, R < ‖p.2 k‖ → (e * p.2 k ^ 2).im = 0) {O : Set (ℝ × ℝ)}
    {w : ℝ × ℝ → X × (Fin N → ℂ)}
    (hw : IsTermSolution (Prod.map j id '' V false) (Prod.map j id '' V true)
      (fun z => (isChartExtension_prodMap hj).extendPath (D.fibres a r b
        (bend (rightCorner, stripForm planeBigon z))) z.1) (extend (Prod.map j id) D.velocity 0)
      (fun z => D.time a r b (z.1 + z.2 * Complex.I)) O w)
    (hO : ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ ρ → edgePoint b (Complex.equivRealProdCLM z) ∈ O)
    (harc : ∀ z : ℂ, 0 ≤ z.re → ‖z‖ = ρ →
      ∀ k, ‖(w (edgePoint b (Complex.equivRealProdCLM z))).2 k‖ ≤ R) {z : ℂ} (hz : 0 ≤ z.re)
    (hzρ : ‖z‖ ≤ ρ) (k : Fin N) : ‖(w (edgePoint b (Complex.equivRealProdCLM z))).2 k‖ ≤ R := by
  have hj' : Manifold.IsChartExtension (Fin (d + N) → ℂ)
    (Prod.map j (id : (Fin N → ℂ) → Fin N → ℂ)) := isChartExtension_prodMap hj
  refine (hD.comp_edgePoint hj' ha hr hr' (T := fun b => Prod.map j id '' V b) hw).norm_plane_le hρ
    hR hO (fun q hq hqR => ?_) (fun p hp => ?_) he ?_ (fun z hz hzρ => harc z hz hzρ k) hz hzρ
  · exact (hDR _).extendPath hj _ (edgePoint_mem_Icc b ⟨Ioo_subset_Icc_self hq.2.1, mem_univ _⟩).1
      _ k hqR
  · by_cases hp' : ∃ p', Prod.map j id p' = p
    · obtain ⟨p', rfl⟩ := hp'
      refine (congrArg (fun u => ((joinEquiv d N).symm u).2 k)
        (hj'.isOpenEmbedding.injective.extend_apply _ _ _)).trans ?_
      exact hY p' k hp
    · refine (congrArg (fun u => ((joinEquiv d N).symm u).2 k) (extend_apply' _ _ _ hp')).trans ?_
      simp
  · rintro _ ⟨p, hp, rfl⟩ hpR
    exact hV p hp k hpR

/-- **Sections over a half disc.**  Let the flow `F` and its velocity `Y` be cut off where the
planes are larger than `R'`, and let `w` be the part in the fibre of a section over the half disc,
with a pole at `q`.  Then the planes are bounded by the values on the arc, up to a factor, and `w`
gives a solution for the flow without cut-off. -/
theorem exists_isTermSolution_of_cutOffNeck (hj : Manifold.IsChartExtension (Fin d → ℂ) j)
    (ι : M → E) : ∃ c : ℝ,
    ∀ {κ : M × (Fin N → ℂ) → PlaneSpace E N} {C : Set M} {S : Set ℂ} {R₀ : ℝ} {l : ℝ → ℝ}
      {F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)} (_ : IsPlaneFlow (d := d) κ C S R₀ l F)
      {Y : M × (Fin N → ℂ) → Fin (d + N) → ℂ} (_ : ∀ t p,
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d + N) → ℂ) (fun t => F t p) t (1 : ℝ) = Y (F t p))
      {K : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))} {ψ : M × (Fin N → ℂ) → ℝ}
      {σ R R' : ℝ} {B : Set (M × (Fin N → ℂ))} (_ : (cutOffNeck F ψ Y K σ).IsTamed κ B),
    0 ≤ σ → R₀ ≤ R → 0 ≤ R → R ≤ R' → ContDiff ℝ ∞ l → (∀ x, l x ∈ Icc 0 1) →
    CoversPlanes {ζ | R < ‖ζ‖} K →
    (∀ a r b t, CoversPlanes {ζ | R' < ‖ζ‖} ((cutOffNeck F ψ Y K σ).fibres a r b t)) →
    (∀ p k, R' < ‖p.2 k‖ →
      ((joinEquiv d N).symm ((cutOffNeck F ψ Y K σ).velocity p)).2 k = 0) →
    (∀ p, ‖ι p.1‖ ≤ 15 * R → (∀ k, ‖p.2 k‖ ≤ R') → ψ p = 1) →
    ∀ {V : Bool → Set (M × (Fin N → ℂ))} {b : Bool} {e : ℂ}, e ≠ 0 →
      (∀ p ∈ V b, ∀ k, R < ‖p.2 k‖ → (e * p.2 k ^ 2).im = 0) →
    ∀ {a r ρ : ℝ}, 0 < a → 0 < r → r ≤ ρ → ρ ≤ 1 / 16 →
    ∀ {O : Set (ℝ × ℝ)} {w : ℝ × ℝ → X × (Fin N → ℂ)} {q : ℝ × ℝ},
      IsTermSolution (Prod.map j id '' V false) (Prod.map j id '' V true)
        (fun z => (isChartExtension_prodMap hj).extendPath ((cutOffNeck F ψ Y K σ).fibres a r b
          (bend (rightCorner, stripForm planeBigon z))) z.1)
        (extend (Prod.map j id) (cutOffNeck F ψ Y K σ).velocity 0)
        (fun z => (cutOffNeck F ψ Y K σ).time a r b (z.1 + z.2 * Complex.I)) O w →
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ‖edgeCoordinate b (z.1 + z.2 * Complex.I)‖ ≤ ρ → z ∈ O) → q.1 ∈ Icc (0 : ℝ) (3 / 5) →
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ), z ≠ q →
        ∃ m, j m = (w (neckPoint b ρ z)).1 ∧ min 1 (dist z q) * ‖ι m‖ ≤ R) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ‖(w (neckPoint b ρ (t, 0))).2 k‖ ≤ R) →
    ∃ (U : Set (ℝ × ℝ)) (v : ℝ × ℝ → M × (Fin N → ℂ)), IsTermSolution (V b) (V !b)
        (fun z => carriedFamily F (fun _ => pushTime σ a r z) (fun _ => K) 0 (pushAngle a r z)) Y
        (pushTime σ a r) U v ∧ (∀ z x, Prod.map j id x = w (edgePoint b z) → v z = x) ∧
      ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ), y ≠ q → ρ • neckMap y ∈ U ∧
        Prod.map j id (v (ρ • neckMap y)) = w (neckPoint b ρ y) ∧
        ∀ k, ‖(v (ρ • neckMap y)).2 k‖ ≤ R * Real.exp (c * (σ * ρ / r)) := by
  obtain ⟨c, hc⟩ := exists_norm_plane_le_of_push (d := d) (N := N) (E := E) (M := M)
  refine ⟨c, ?_⟩
  intro κ C S R₀ l F hF Y hY K ψ σ R R' B hD hσ hR₀ hR hR' hl hl' hK hDR hYR hψ V b e he hV a r ρ ha
    hr hrρ hρ O w q hw hO hq hwM hwR
  have hρ0 : 0 < ρ := hr.trans_le hrρ
  have hr' : r ≤ 1 / 16 := hrρ.trans hρ
  have hj' : Manifold.IsChartExtension (Fin (d + N) → ℂ)
    (Prod.map j (id : (Fin N → ℂ) → Fin N → ℂ)) := isChartExtension_prodMap hj
  -- the pole
  let z₀ : ℂ := Complex.equivRealProdCLM.symm (ρ • neckMap q)
  have hz₀ : ρ • neckMap q = Complex.equivRealProdCLM z₀ :=
    (Complex.equivRealProdCLM.apply_symm_apply _).symm
  have hq₀ := im_lt_of_neckMap hρ0 hz₀ ⟨hq.1, by linarith [hq.2]⟩
  -- the half disc
  have hre (z : ℂ) : ((Complex.equivRealProdCLM z).1 + (Complex.equivRealProdCLM z).2 * Complex.I :
      ℂ) = z := Complex.re_add_im z
  have hstrip : ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ ρ →
      Complex.equivRealProdCLM z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun z hz hzρ =>
    ⟨⟨hz, (Complex.re_le_norm z).trans (by linarith)⟩, mem_univ _⟩
  have hhalf : ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ ρ → edgePoint b (Complex.equivRealProdCLM z) ∈ O :=
    fun z hz hzρ => hO _ (edgePoint_mem_Icc b (hstrip z hz hzρ)) (by
      rwa [edgeCoordinate_edgePoint, hre])
  have harc : ∀ z : ℂ, 0 ≤ z.re → ‖z‖ = ρ →
      ∀ k, ‖(w (edgePoint b (Complex.equivRealProdCLM z))).2 k‖ ≤ R := fun z hz hzρ k => by
    obtain ⟨⟨t, x⟩, ht, hy, hyρ⟩ := exists_neckMap_eq hρ0 hz (norm_pos_iff.1 (hzρ ▸ hρ0))
    obtain rfl : x = 0 := by
      have h1 : Real.exp (-(Real.pi * x)) = 1 :=
        mul_left_cancel₀ hρ0.ne' (by rw [hyρ, hzρ, mul_one])
      simpa [Real.pi_ne_zero] using h1
    rw [← hy, ← neckPoint_eq]
    exact hwR t ht k
  have hrange : ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ ρ → z ≠ z₀ → z ≠ 0 → ∃ y m, y.1 ∈ Icc (0 : ℝ) 1 ∧
      ρ • neckMap y = Complex.equivRealProdCLM z ∧
      j m = (w (edgePoint b (Complex.equivRealProdCLM z))).1 ∧ min 1 (dist y q) * ‖ι m‖ ≤ R :=
    fun z hz hzρ hzz₀ hz0 => by
      obtain ⟨y, hy, hyz, hyρ⟩ := exists_neckMap_eq hρ0 hz hz0
      have h1 : 0 ≤ y.2 := by
        have h2 : Real.exp (-(Real.pi * y.2)) ≤ 1 := le_of_mul_le_mul_left
          (by rwa [hyρ, mul_one]) hρ0
        rw [Real.exp_le_one_iff] at h2
        nlinarith [Real.pi_pos]
      obtain ⟨m, hm, hmR⟩ := hwM y ⟨hy, h1⟩ (by
        rintro rfl
        exact hzz₀ (Complex.equivRealProdCLM.injective (hyz.symm.trans hz₀)))
      exact ⟨y, m, hy, hyz, by rw [hm, neckPoint_eq, hyz], hmR⟩
  -- the cut-off is not seen
  have hplane := fun z hz hzρ => norm_plane_le_of_cutOffNeck (R := R') (z := z) hj hD ha hr hr'
    (by linarith) (hR.trans hR') (hDR a r b) hYR he (fun p hp k hk => hV p hp k (hR'.trans_lt hk))
    hw hhalf (fun z hz hzρ k => (harc z hz hzρ k).trans hR') hz hzρ
  have hψw : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ x : M × (Fin N → ℂ),
      Prod.map j id x = w (edgePoint b z) →
        neckPush a r (z.1 + z.2 * Complex.I) = 0 ∨ ψ x = 1 := by
    intro z hz x hx
    obtain ⟨ζ, rfl⟩ := Complex.equivRealProdCLM.surjective z
    rw [hre ζ]
    refine or_iff_not_imp_left.2 fun h => ?_
    have h1 : ‖ζ‖ ≤ ρ := (not_le.1 fun h' => h (neckPush_of_ge (b := false) hr h')).le.trans hrρ
    obtain ⟨y, m, hy, hyζ, hm, hmR⟩ := hrange ζ hz.1.1 h1
      (fun h' => h (neckPush_of_le (h' ▸ hq₀.le))) fun h' => h (neckPush_of_le (by simp [h']))
    have h2 : 2 / 3 ≤ y.1 := not_lt.1 fun h' =>
      h (neckPush_of_le (im_lt_of_neckMap hρ0 hyζ ⟨hy.1, h'⟩).le)
    have h3 : x.1 = m := hj.isOpenEmbedding.injective ((congrArg Prod.fst hx).trans hm.symm)
    refine hψ x ?_ fun k => ?_
    · rw [h3]
      have h4 : 1 / 15 ≤ min 1 (dist y q) := le_min (by norm_num) (by
        have h5 : dist y.1 q.1 ≤ dist y q := le_max_left _ _
        rw [Real.dist_eq] at h5
        linarith [le_abs_self (y.1 - q.1), hq.2])
      nlinarith [norm_nonneg (ι m)]
    · rw [show x.2 = (w (edgePoint b (Complex.equivRealProdCLM ζ))).2 from congrArg Prod.snd hx]
      exact hplane ζ hz.1.1 h1 k
  obtain ⟨U, v, hv, hvw, hU⟩ := hw.exists_of_cutOffNeck hj' hD ha hr hr' hψw
  have hw' := hD.comp_edgePoint hj' ha hr hr' (T := fun b => Prod.map j id '' V b) hw
  have hedge : ∀ z : ℂ, z.re = 0 → ‖z‖ ≤ ρ →
      w (edgePoint b (Complex.equivRealProdCLM z)) ∈ Prod.map j id '' V b := fun z hz hzρ => by
    have h1 : Complex.equivRealProdCLM z = (0, z.im) := Prod.ext hz rfl
    have h2 := hhalf z hz.ge hzρ
    rw [h1] at h2 ⊢
    exact hw'.edge_zero _ h2
  have hmem : ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ ρ → z ≠ z₀ → Complex.equivRealProdCLM z ∈ U ∧
      Prod.map j id (v (Complex.equivRealProdCLM z)) =
        w (edgePoint b (Complex.equivRealProdCLM z)) := fun z hz hzρ hzz₀ => by
    obtain ⟨x, hx⟩ : ∃ x, Prod.map j id x = w (edgePoint b (Complex.equivRealProdCLM z)) := by
      by_cases h0 : z = 0
      · obtain ⟨x, -, hx⟩ := hedge z (by simp [h0]) hzρ
        exact ⟨x, hx⟩
      · obtain ⟨y, m, -, -, hm, -⟩ := hrange z hz hzρ hzz₀ h0
        exact ⟨(m, (w (edgePoint b (Complex.equivRealProdCLM z))).2), Prod.ext hm rfl⟩
    exact ⟨hU _ (hstrip z hz hzρ) (hhalf z hz hzρ) ⟨x, hx⟩, by rw [hvw _ x hx, hx]⟩
  -- the bound of the planes
  have hbound : ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ ρ → ∀ k,
      ‖(w (edgePoint b (Complex.equivRealProdCLM z))).2 k‖ ≤ R * Real.exp (c * (σ * ρ / r)) :=
    fun z hz hzρ k => by
      refine hc hF hY hK ha hr hσ hR₀ hR (by linarith : ρ < 1) hl hl' he hv (k := k) (p := z₀)
        (ζ := fun z => (w (edgePoint b (Complex.equivRealProdCLM z))).2 k)
        (hw'.contDiffOn_plane fun z hz => ⟨hhalf z hz.1 hz.2, hstrip z hz.1 hz.2⟩)
        (fun z hz hzρ hzz₀ => ?_) ?_ (fun z hz hzρ hzR => ?_)
        (fun z hz hzρ => harc z hz hzρ k) z hz hzρ
      · obtain ⟨h2, h3⟩ := hmem z hz hzρ hzz₀
        exact ⟨h2, congrFun (congrArg Prod.snd h3) k⟩
      · have h3 : ContinuousAt (fun z : ℂ => ‖z‖ - 2 * z.im) z₀ := by fun_prop
        filter_upwards [h3.eventually_const_lt (sub_pos.2 hq₀)] with z hz
        exact neckPush_of_le (sub_pos.1 hz).le
      · obtain ⟨x, hx, hxw⟩ := hedge z hz hzρ.le
        rw [← hxw] at hzR ⊢
        exact hV x hx k hzR
  refine ⟨U, v, hv, hvw, fun y hy hyq => ?_⟩
  obtain ⟨z, hz, hzρ, hzy⟩ := exists_eq_neckMap hρ0 hy.1 hy.2
  obtain ⟨h1, h2⟩ := hmem z hz hzρ fun h =>
    hyq (eq_of_neckMap_eq hρ0 hy.1 ⟨hq.1, by linarith [hq.2]⟩ (by rw [← hzy, hz₀, h]))
  rw [neckPoint_eq, ← hzy]
  refine ⟨h1, h2, fun k => ?_⟩
  rw [show (v (Complex.equivRealProdCLM z)).2 =
    (w (edgePoint b (Complex.equivRealProdCLM z))).2 from congrArg Prod.snd h2]
  exact hbound z hz hzρ k

variable [FiniteDimensional ℂ E] {ι : M → E} {s R : ℝ} {C C' : Set M} {S : Set ℂ}
  {F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)}

/-- **Sections over a neck.**  The data `D` of the neck depend on the time `σ` of the push and on
the structures `K`; the bounds do not.  Let `w` be the part in the fibre of a section over the half
disc of radius `ρ` about the point `b` of the edges, and `q` its pole in the coordinates of the
neck.  In these coordinates `w` is a solution on the neck for the flow without cut-off. -/
theorem IsTurningFlow.exists_neckData (hι : IsKahlerEmbedding (d := d) ι) (hs : 0 < s)
    (hF : IsTurningFlow (d := d) (planesEmbedding s N ι) C S R F) (hC : IsClosed C) (hS : IsOpen S)
    {Φ : ℝ × PlaneSpace E N → PlaneSpace E N} (hΦ : ContDiff ℝ ∞ Φ)
    (hFΦ : ∀ t p, planesEmbedding s N ι (F t p) = Φ (t, planesEmbedding s N ι p))
    {Y : M × (Fin N → ℂ) → Fin (d + N) → ℂ}
    (hY : ∀ t p, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d + N) → ℂ) (fun t => F t p) t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Y (F t p))))
    {B₀ : Set (M × (Fin N → ℂ))} (hB₀ : IsCompact B₀)
    (hB₀' : ∀ p ∈ B₀, p.1 ∈ C' ∧ ∀ k, ‖p.2 k‖ < R ∧ p.2 k ∉ S) (hCC' : C ⊆ C')
    (hj : Manifold.IsChartExtension (Fin d → ℂ) j) {V : Bool → Set (M × (Fin N → ℂ))} {e : Bool → ℂ}
    (he : ∀ b, e b ≠ 0) (hV : ∀ b, ∀ p ∈ V b, ∀ k, R ≤ ‖p.2 k‖ → (e b * p.2 k ^ 2).im = 0)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (R₀ : ℝ) :
    ∃ (B : Set (M × (Fin N → ℂ))) (c R' : ℝ), IsCompact B ∧ 0 < c ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, ∀ K, IsTamedStructure (planesEmbedding s N ι) B₀ K →
        (∀ t ∈ Icc (0 : ℝ) (2 / 3), K t = complexStructurePath (d := d + N) _ t) →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ (p : M × (Fin N → ℂ)) (u : Fin (d + N) → ℂ),
          ‖derivAt (planesEmbedding s N ι) p (K t p u)‖ ≤
            c₀ * ‖derivAt (planesEmbedding s N ι) p u‖ ∧
          ‖derivAt (planesEmbedding s N ι) p u‖ ^ 2 ≤
            c₀ * symplecticForm (derivAt (planesEmbedding s N ι) p u)
              (derivAt (planesEmbedding s N ι) p (K t p u))) →
      ∃ D : NeckData (d + N) (M × (Fin N → ℂ)), D.IsTamed (planesEmbedding s N ι) B ∧
        (∀ t, ∀ x ∈ Icc (0 : ℝ) (2 / 3), D.family t x = complexStructurePath (d := d + N) _ x) ∧
        (∀ a r b t, CoversPlanes (S ∪ {ζ | R' < ‖ζ‖}) (D.fibres a r b t) ∧
          ∀ x ∈ Icc (0 : ℝ) 1, ∀ p, p.1 ∉ C' → ∀ u : Fin (d + N) → ℂ,
            ((joinEquiv d N).symm (D.fibres a r b t x p u)).1 =
              Complex.I • ((joinEquiv d N).symm u).1) ∧
        (∀ p, (p.1 ∉ C' → ((joinEquiv d N).symm (D.velocity p)).1 = 0) ∧
          ∀ k, p.2 k ∈ S ∪ {ζ | R' < ‖ζ‖} → ((joinEquiv d N).symm (D.velocity p)).2 k = 0) ∧
        ∀ (b : Bool) {a r ρ T : ℝ}, 0 < a → 0 < r → r ≤ ρ → ρ ≤ 1 / 16 → ρ * σ ≤ r / c →
          a < ρ * Real.exp (-(Real.pi * T)) →
        ∀ {O : Set (ℝ × ℝ)} {w : ℝ × ℝ → X × (Fin N → ℂ)} {q : ℝ × ℝ},
          IsTermSolution (Prod.map j id '' V false) (Prod.map j id '' V true)
            (fun z => (isChartExtension_prodMap hj).extendPath (D.fibres a r b
              (bend (rightCorner, stripForm planeBigon z))) z.1)
            (extend (Prod.map j id) D.velocity 0) (fun z => D.time a r b (z.1 + z.2 * Complex.I))
            O w →
          (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
            ‖edgeCoordinate b (z.1 + z.2 * Complex.I)‖ ≤ ρ → z ∈ O) → q.1 ∈ Icc (0 : ℝ) (3 / 5) →
          (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ), z ≠ q →
            ∃ m, j m = (w (neckPoint b ρ z)).1 ∧ min 1 (dist z q) * ‖ι m‖ ≤ R₀) →
          (∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ‖(w (neckPoint b ρ (t, 0))).2 k‖ ≤ R₀) →
          ∃ v : ℝ × ℝ → M × (Fin N → ℂ),
            (∀ z p, Prod.map j id p = w (neckPoint b ρ z) → v z = p) ∧
            IsNeckSolution (V b) K (planesEmbedding s N ι) Y F pushPart c σ R'
              (Real.log (2 * ρ / r) / Real.pi) T q v := by
  set κ := planesEmbedding s N ι
  have hκ : IsKahlerEmbedding (d := d + N) κ := isKahlerEmbedding_planesEmbedding hs hι
  have hκc : Topology.IsClosedEmbedding κ := ⟨hκ.1.isEmbedding, hκ.2.1⟩
  have : ProperSpace (PlaneSpace E N) := FiniteDimensional.proper ℂ _
  have hYd {F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)} {Y : M × (Fin N → ℂ) → Fin (d + N) → ℂ}
      (hY : ∀ t p, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d + N) → ℂ) (fun t => F t p) t
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (Y (F t p)))) (t : ℝ) (p : M × (Fin N → ℂ)) :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d + N) → ℂ) (fun t => F t p) t (1 : ℝ) = Y (F t p) := by
    rw [(hY t p).mfderiv]
    exact one_smul ℝ _
  -- the constants
  obtain ⟨c₁, hc₁⟩ := exists_isTermSolution_of_cutOffNeck (N := N) hj ι
  set R₁ := max (max R R₀) 0
  set R₂ := R₁ * Real.exp 1
  have hR₁ : 0 ≤ R₁ := le_max_right _ _
  have hR₁₂ : R₁ ≤ R₂ := le_mul_of_one_le_right hR₁ (Real.one_le_exp zero_le_one)
  have hRR₁ : R ≤ R₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hR₀R₁ : R₀ ≤ R₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hRR₂ : R ≤ R₂ + 1 := by linarith
  -- the flow is cut off
  obtain ⟨l, F₁, hl, hl01, -, hl0, hF₁, hFF₁⟩ := hF.exists_cutOff (R₂ + 1) hRR₂
  obtain ⟨Y₁, hY₁, hF₁Y₁⟩ := hF₁.exists_velocity
  have hl2 : ∀ r, R₂ + 2 < |r| → l r = 0 := fun r hr => hl0 r (by linarith)
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ p, ‖κ p‖ ≤ L * max ‖ι p.1‖ ‖p.2‖ := by
    let A : (E × (Fin N → ℂ)) →L[ℝ] PlaneSpace E N := planesEquiv N E hs.ne'
    exact ⟨‖A‖, norm_nonneg A, fun p => A.le_opNorm (ι p.1, p.2)⟩
  let f : ContDiffBump (0 : PlaneSpace E N) :=
    ⟨L * max (15 * R₁) (R₂ + 2) + 1, L * max (15 * R₁) (R₂ + 2) + 2, by positivity, by linarith⟩
  let ψ (p : M × (Fin N → ℂ)) : ℝ := f (κ p)
  have hψ : ∀ p : M × (Fin N → ℂ), ‖ι p.1‖ ≤ 15 * R₁ → (∀ k, ‖p.2 k‖ ≤ R₂ + 2) → ψ p = 1 :=
    fun p hp hp' => f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ((hL p).trans
      ((mul_le_mul_of_nonneg_left (max_le_max hp ((pi_norm_le_iff_of_nonneg (by linarith)).2 hp'))
        hL0).trans (lt_add_one _).le)))
  set B₁ := κ ⁻¹' Metric.closedBall 0 f.rOut
  have hψB₁ : ∀ p ∉ B₁, ψ p = 0 := fun p hp => f.zero_of_le_dist
    (not_le.1 fun h => hp (Metric.mem_closedBall.2 h)).le
  -- the data
  obtain ⟨c, hc, hcc, hc₂⟩ := exists_isNeckSolution hκ.1.contMDiff hF.toIsSymplecticFlow hΦ hFΦ
    (hYd hY) (c₀ := max c₀ (max c₁ 0)) ((le_max_right _ _).trans (le_max_right _ _))
    (max (L * max R₀ R₂) (R₂ + 2))
  refine ⟨B₀ ∪ B₁, c, max (L * max R₀ R₂) (R₂ + 2), hB₀.union (hκc.isCompact_preimage
    (isCompact_closedBall _ _)), hc, fun σ hσ K hK hK0 hKc => ?_⟩
  have hD : (cutOffNeck F₁ ψ Y₁ K σ).IsTamed κ (B₀ ∪ B₁) := hK.isTamed_cutOffNeck
    (hK0 0 ⟨le_rfl, by norm_num⟩) hF₁.toIsSymplecticFlow (f.contDiff.contMDiff.comp hκ.1.contMDiff)
    hψB₁ hY₁
  have hDf := hF₁.fibres_cutOffNeck (ψ := ψ) (Y := Y₁) (σ := σ) hC hS
    (by linarith : R ≤ R₂ + 2) hl2 hCC' hK.eq_complexStructure hB₀'
  have hDv (p : M × (Fin N → ℂ)) :
      (p.1 ∉ C' → ((joinEquiv d N).symm ((cutOffNeck F₁ ψ Y₁ K σ).velocity p)).1 = 0) ∧
        ∀ k, p.2 k ∈ S ∪ {ζ | R₂ + 2 < ‖ζ‖} →
          ((joinEquiv d N).symm ((cutOffNeck F₁ ψ Y₁ K σ).velocity p)).2 k = 0 := by
    have h1 := hF₁.velocity_eq_zero (by linarith : R ≤ R₂ + 2) hl2 hF₁Y₁ p
    have h2 := map_smul (joinEquiv d N).symm (ψ p) (Y₁ p)
    exact ⟨fun hp => (congrArg Prod.fst h2).trans
        (smul_eq_zero_of_right (ψ p) (h1.1 fun h => hp (hCC' h))),
      fun k hk => (congrArg (fun u => u.2 k) h2).trans (smul_eq_zero_of_right (ψ p) (h1.2 k hk))⟩
  have hSS : S ∪ {ζ | max (L * max R₀ R₂) (R₂ + 2) < ‖ζ‖} ⊆ S ∪ {ζ | R₂ + 2 < ‖ζ‖} :=
    union_subset_union_right _ fun ζ (hζ : _ < ‖ζ‖) =>
      (le_max_right _ _).trans_lt (b := max (L * max R₀ R₂) (R₂ + 2)) hζ
  refine ⟨cutOffNeck F₁ ψ Y₁ K σ, hD, fun t x hx => hK0 _ ⟨mul_nonneg
    (Real.smoothTransition.nonneg _) hx.1, (mul_le_of_le_one_left hx.1
      (Real.smoothTransition.le_one _)).trans hx.2⟩, fun a r b t => ⟨fun x hx p k hk u =>
    (hDf a r b t).1 x hx p k (hSS hk) u, (hDf a r b t).2⟩, fun p => ⟨(hDv p).1, fun k hk =>
      (hDv p).2 k (hSS hk)⟩, ?_⟩
  -- the solution over the half disc
  intro b a r ρ T ha hr hrρ hρ hρσ haT O w q hw hO hq hwM hwR
  have hρ0 : 0 < ρ := hr.trans_le hrρ
  obtain ⟨U, v, hv, hvw, hneck⟩ := hc₁ hF₁ (hYd hF₁Y₁) hD hσ.1 hRR₁ hR₁ (by linarith : R₁ ≤ R₂ + 2)
    hl hl01 (fun t ht p k hk u => by
      rw [hK.eq_complexStructure t ht p fun h => ((hB₀' p h).2 k).1.not_ge (hRR₁.trans hk.le)]
      exact congrFun (congrArg Prod.snd (joinEquiv_symm_smul Complex.I u)) k)
    (fun a r b t x hx p k hk u => (hDf a r b t).1 x hx p k (.inr hk) u)
    (fun p k hk => (hDv p).2 k (.inr hk)) hψ (he b)
    (fun p hp k hk => hV b p hp k (hRR₁.trans hk.le)) ha hr hrρ hρ hw hO hq
    (fun z hz hzq => (hwM z hz hzq).imp fun m hm => ⟨hm.1, hm.2.trans hR₀R₁⟩)
    fun t ht k => (hwR t ht k).trans hR₀R₁
  have hexp : R₁ * Real.exp (c₁ * (σ * ρ / r)) ≤ R₂ := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hR₁
    have h2 : 0 ≤ σ * ρ / r := div_nonneg (mul_nonneg hσ.1 hρ0.le) hr.le
    refine (mul_le_mul_of_nonneg_right (((le_max_left _ _).trans (le_max_right _ _)).trans hcc)
      h2).trans ?_
    rw [mul_comm ρ, le_div_iff₀ hc] at hρσ
    rw [mul_div_assoc', div_le_one hr]
    linarith
  -- it does not see the cut-off of the flow
  let W : Set (M × (Fin N → ℂ)) := {p | ∀ k, ‖p.2 k‖ < R₂ + 1}
  have hW : IsOpen W := by
    simp only [W, ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const
  obtain ⟨U', hU'o, hU'⟩ := continuousOn_iff'.1 hv.contMDiffOn.continuousOn W hW
  have hvW : ∀ z ∈ U ∩ U' ∩ Icc (0 : ℝ) 1 ×ˢ univ, v z ∈ W := fun z hz =>
    (hU'.ge ⟨hz.1.2, hz.1.1, hz.2⟩).1
  have hFF₁' : ∀ t, EqOn (F₁ t) (F t) W := fun t p hp => hFF₁ t p.1 p.2 fun k => (hp k).le
  have hYY₁ : ∀ p ∈ W, Y p = Y₁ p := fun p hp => by
    have h1 (G : ℝ → M × (Fin N → ℂ)) (hG : G = fun t => F t p) :
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d + N) → ℂ) G 0 (1 : ℝ) = Y p := by
      subst hG
      exact (hYd hY 0 p).trans (congrArg Y (hF.zero p))
    exact (h1 _ (funext fun t => hFF₁' t hp)).symm.trans
      ((hYd hF₁Y₁ 0 p).trans (congrArg Y₁ (hF₁.zero p)))
  have hv' : IsTermSolution (V b) (V !b) (fun z => carriedFamily F (fun _ => pushTime σ a r z)
      (fun _ => K) 0 (pushAngle a r z)) Y (pushTime σ a r) (U ∩ U') v := by
    refine (hv.mono (hv.isOpen.inter hU'o) fun z hz => hz.1.1).congr (fun _ _ => rfl)
      (fun z hz => ?_) fun z hz =>
        .inr (hYY₁ _ (hvW z ⟨hz.1, Ioo_subset_Icc_self hz.2.1, mem_univ _⟩))
    have h1 := hvW z ⟨hz.1, Ioo_subset_Icc_self hz.2.1, mem_univ _⟩
    exact (carriedFamily_eq_of_eqOn hW hFF₁' (fun _ => K) 0 _ h1
      fun k => hF.norm_snd_lt hRR₂ _ (h1 k)).symm
  -- the coordinates of the neck
  refine ⟨fun z => v (ρ • neckMap z), fun z p hp => hvw _ _ (by rw [← neckPoint_eq]; exact hp),
    hc₂ hσ (fun t ht x u => ⟨hK.isAlmostComplexPath.1 t ht x u, (hKc t ht x u).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)), norm_sq_le_mul_symplecticForm
        hc₀ (le_max_left _ _) (hKc t ht x u).2⟩) ha hr hrρ (by linarith) haT hv' hq.2
    (fun z hz hzq => ?_) fun z hz => ?_⟩
  · obtain ⟨h1, -, h2⟩ := hneck z ⟨hz.1, hz.2.1⟩ hzq
    obtain ⟨ζ, hζ, hζρ, hζz⟩ := exists_eq_neckMap hρ0 hz.1 hz.2.1
    refine ⟨h1, (hU'.le ⟨fun k => ((h2 k).trans hexp).trans_lt (lt_add_one _), h1, ?_⟩).1⟩
    rw [← hζz]
    exact ⟨⟨hζ, (Complex.re_le_norm ζ).trans (by linarith)⟩, mem_univ _⟩
  rcases eq_or_ne z q with rfl | hzq
  · rw [dist_self, min_eq_right zero_le_one, zero_mul]
    exact (by linarith : 0 ≤ R₂ + 2).trans (le_max_right _ _)
  obtain ⟨-, h1, h2⟩ := hneck z ⟨hz.1, hz.2.1⟩ hzq
  obtain ⟨m, hm, hmR⟩ := hwM z ⟨hz.1, hz.2.1⟩ hzq
  have h3 : (v (ρ • neckMap z)).1 = m :=
    hj.isOpenEmbedding.injective ((congrArg Prod.fst h1).trans hm.symm)
  have h4 : 0 ≤ min 1 (dist z q) := le_min zero_le_one dist_nonneg
  refine le_max_of_le_left ?_
  calc _ ≤ min 1 (dist z q) * (L * max ‖ι m‖ R₂) := by
        gcongr
        exact (hL _).trans (mul_le_mul_of_nonneg_left (max_le_max (by rw [h3])
          ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun k => (h2 k).trans hexp)) hL0)
    _ = L * (min 1 (dist z q) * max ‖ι m‖ R₂) := by ring
    _ ≤ _ := by
        rw [mul_max_of_nonneg _ _ h4]
        gcongr
        exact mul_le_of_le_one_left (by linarith) (min_le_left _ _)

end SymplecticKhovanov
