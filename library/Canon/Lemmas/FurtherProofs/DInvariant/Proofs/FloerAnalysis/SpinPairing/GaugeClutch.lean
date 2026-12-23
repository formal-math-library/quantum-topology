import Canon.Lemmas.FloerAnalysis.SpinPairing.GaugeForm
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.LocalDegree

/-!
# The degree from two normal frames

Let the direction of a field have unit normals `b₁` on an open set `U₁` and `b₂` on `U₂`, and let
`b₁` be `b₂` turned by an angle `t` near every point of an open set `W` of the overlap.  For a
cut-off `ρ` the form `ρ A₁ + (1 - ρ) A₂` of the two connection forms is a primitive of the area
form up to `dρ ∧ dt`, so the degree with a map to the circle whose form lives where `ρ` is locally
`1` in `U₁`, `0` in `U₂`, or in `W` is the integral against `dρ ∧ dt`
(`FurtherProofs.DInvariant.HeegaardFloer.degree_eq_integral_of_clutch`).
-/

open scoped Manifold ContDiff Topology Real

open Set Manifold Matrix Module MeasureTheory SeibergWitten

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {e : Fin 3 → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The differential of a product of two real functions along the frame. -/
theorem frameDeriv_mul_real (i : Fin 3) {p q : M → ℝ} {x : M}
    (hp : MDifferentiableAt I 𝓘(ℝ) p x) (hq : MDifferentiableAt I 𝓘(ℝ) q x) :
    frameDeriv e i (fun y => p y * q y) x =
      p x * frameDeriv e i q x + frameDeriv e i p x * q x :=
  frameDeriv_fun_mul e i hp hq

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The exterior derivative of `ρ μ` in a frame is `dρ ∧ μ + ρ dμ`. -/
theorem frameCurl_mul (he : IsLocalFrameOn I E ∞ e univ) {ρ : M → ℝ} {μ : Fin 3 → M → ℝ} {x : M}
    (hρ : MDifferentiableAt I 𝓘(ℝ) ρ x) (hμ : ∀ l, MDifferentiableAt I 𝓘(ℝ) (μ l) x)
    (k : Fin 3) :
    Manifold.frameCurl he (fun l y => ρ y * μ l y) k x = ρ x * Manifold.frameCurl he μ k x
      + (frameDeriv e (k + 1) ρ x * μ (k + 2) x - frameDeriv e (k + 2) ρ x * μ (k + 1) x) := by
  unfold Manifold.frameCurl
  rw [frameDeriv_mul_real _ hρ (hμ _), frameDeriv_mul_real _ hρ (hμ _), mul_sub, mul_sub,
    Finset.mul_sum]
  simp only [mul_left_comm (ρ x)]
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- **The angle between two normal frames.**  If near `x` the field `b₁` is `b₂` turned by the
smooth angle `t`, the connection form of `b₁` is that of `b₂` less `dt`. -/
theorem normalConnection_eq_sub_of_eventually {n b₁ b₂ : M → Fin 3 → ℝ} {t : M → ℝ} {x : M}
    (hn : ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ n x) (hb : ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ b₂ x)
    (ht : ContMDiffAt I 𝓘(ℝ) ∞ t x)
    (hn1 : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ n y = 1) (hb1 : ∀ᶠ y in 𝓝 x, b₂ y ⬝ᵥ b₂ y = 1)
    (hnb : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ b₂ y = 0)
    (h : ∀ᶠ y in 𝓝 x, b₁ y = Real.cos (t y) • b₂ y + Real.sin (t y) • (n y ⨯₃ b₂ y))
    (l : Fin 3) :
    normalConnection e n b₁ l x = normalConnection e n b₂ l x - frameDeriv e l t x := by
  rw [(normalConnection_congr (e := e) (Filter.EventuallyEq.refl _ n) h l).self_of_nhds]
  exact normalConnection_rotate (hn.mdifferentiableAt (by simp))
    (hb.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp)) hn1 hb1 hnb l

section Degree

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The degree from two normal frames.**  The form of `θ` lives on the union of `V₁ ⊆ U₁`,
where `ρ = 1`, of `V₂ ⊆ U₂`, where `ρ = 0`, and of `W ⊆ U₁ ∩ U₂`, where `b₁` is `b₂` turned by
local angles `t` with `κ = dρ ∧ dt`; off `W` the smooth form `κ` vanishes on `V₁ ∪ V₂`. -/
theorem degree_eq_integral_of_clutch (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    (hu1 : ∀ x, direction he u x ⬝ᵥ direction he u x = 1)
    {b₁ b₂ : M → Fin 3 → ℝ} {U₁ U₂ : Set M} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hb₁ : ∀ x ∈ U₁, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ b₁ x)
    (hb₁1 : ∀ x ∈ U₁, b₁ x ⬝ᵥ b₁ x = 1) (hb₁n : ∀ x ∈ U₁, direction he u x ⬝ᵥ b₁ x = 0)
    (hb₂ : ∀ x ∈ U₂, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ b₂ x)
    (hb₂1 : ∀ x ∈ U₂, b₂ x ⬝ᵥ b₂ x = 1) (hb₂n : ∀ x ∈ U₂, direction he u x ⬝ᵥ b₂ x = 0)
    {V₁ V₂ W K : Set M} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hW : IsOpen W)
    (hV₁U : V₁ ⊆ U₁) (hV₂U : V₂ ⊆ U₂) (hWU : W ⊆ U₁ ∩ U₂)
    (hK : IsClosed K) (hKsub : K ⊆ V₁ ∪ V₂ ∪ W)
    (hoff : ∀ x ∉ K, ∀ l, angularForm I θ x (fun _ => e l x) = 0)
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρ₁ : ∀ x ∈ V₁, ρ x = 1) (hρ₂ : ∀ x ∈ V₂, ρ x = 0)
    {κ : Fin 3 → M → ℝ} (hκ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (κ k))
    (hκ0 : ∀ x ∈ V₁ ∪ V₂, x ∉ W → ∀ k, κ k x = 0)
    (hκW : ∀ x ∈ W, ∃ t : M → ℝ, (∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ t y) ∧
      (∀ᶠ y in 𝓝 x, b₁ y =
        Real.cos (t y) • b₂ y + Real.sin (t y) • (direction he u y ⨯₃ b₂ y)) ∧
      ∀ k, κ k x = frameDeriv e (k + 1) ρ x * frameDeriv e (k + 2) t x
        - frameDeriv e (k + 2) ρ x * frameDeriv e (k + 1) t x) :
    IsTuraevClass.degree o he θ u =
      (4 * π)⁻¹ * ∫ x, ∑ k, angularForm I θ x (fun _ => e k x) * κ k x ∂frameVolume e := by
  set n := direction he u with hndef
  set A₁ := normalConnection e n b₁
  set A₂ := normalConnection e n b₂
  set A : Fin 3 → M → ℝ := fun l y => ρ y * A₁ l y + (1 - ρ y) * A₂ l y with hAdef
  have hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n := contMDiff_direction he u hu hu0
  have hnev : ∀ x, ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ n y :=
    fun x => Filter.Eventually.of_forall fun y => hn y
  have hu1ev : ∀ x, ∀ᶠ y in 𝓝 x, n y ⬝ᵥ n y = 1 := fun x => Filter.Eventually.of_forall hu1
  have key : ∀ {b : M → Fin 3 → ℝ} {U : Set M}, IsOpen U →
      (∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ b x) → (∀ x ∈ U, b x ⬝ᵥ b x = 1) →
      (∀ x ∈ U, n x ⬝ᵥ b x = 0) → ∀ x ∈ U, ∀ k,
        (∀ l, ContMDiffAt I 𝓘(ℝ) ∞ (normalConnection e n b l) x) ∧
          Manifold.frameCurl he (normalConnection e n b) k x =
            areaComponent e n (k + 1) (k + 2) x :=
    fun hU hb hb1 hbn x hx k => frameCurl_normalConnection_of_eventually he (hnev x)
      (Filter.eventually_of_mem (hU.mem_nhds hx) hb) (hu1ev x)
      (Filter.eventually_of_mem (hU.mem_nhds hx) hb1)
      (Filter.eventually_of_mem (hU.mem_nhds hx) hbn) k
  have hA₁V : ∀ x ∈ V₁, ∀ l, A l =ᶠ[𝓝 x] A₁ l := fun x hx l => by
    filter_upwards [hV₁.mem_nhds hx] with y hy
    simp only [hAdef, hρ₁ y hy, one_mul, sub_self, zero_mul, add_zero]
  have hA₂V : ∀ x ∈ V₂, ∀ l, A l =ᶠ[𝓝 x] A₂ l := fun x hx l => by
    filter_upwards [hV₂.mem_nhds hx] with y hy
    simp only [hAdef, hρ₂ y hy, zero_mul, sub_zero, one_mul, zero_add]
  have hWA : ∀ x ∈ W, (∀ l, ContMDiffAt I 𝓘(ℝ) ∞ (A l) x) ∧
      ∀ k, areaComponent e n (k + 1) (k + 2) x = Manifold.frameCurl he A k x + κ k x := by
    intro x hx
    have hx₁ := (hWU hx).1
    have hx₂ := (hWU hx).2
    have h₁ := key hU₁ hb₁ hb₁1 hb₁n x hx₁
    have h₂ := key hU₂ hb₂ hb₂1 hb₂n x hx₂
    have hAs : ∀ l, ContMDiffAt I 𝓘(ℝ) ∞ (A l) x := fun l =>
      ((hρ x).mul ((h₁ 0).1 l)).add
        ((contMDiffAt_const.sub (hρ x)).mul ((h₂ 0).1 l))
    refine ⟨hAs, fun k => ?_⟩
    obtain ⟨t, ht, htb, htκ⟩ := hκW x hx
    obtain ⟨t', ht', htt⟩ := Manifold.exists_contMDiff_eventuallyEq ht
    have hev : ∀ l, A₁ l =ᶠ[𝓝 x] fun y => A₂ l y - frameDeriv e l t' y := by
      intro l
      filter_upwards [htb.eventually_nhds, htt.eventually_nhds, hW.mem_nhds hx] with y hy hyt hyW
      have hb' : ∀ᶠ z in 𝓝 y, b₁ z =
          Real.cos (t' z) • b₂ z + Real.sin (t' z) • (n z ⨯₃ b₂ z) := by
        filter_upwards [hy, hyt] with z hz hzt
        rw [hzt, hz]
      exact normalConnection_eq_sub_of_eventually (hn y) (hb₂ y (hWU hyW).2) (ht' y) (hu1ev y)
        (Filter.eventually_of_mem (hU₂.mem_nhds (hWU hyW).2) hb₂1)
        (Filter.eventually_of_mem (hU₂.mem_nhds (hWU hyW).2) hb₂n) hb' l
    set μ : Fin 3 → M → ℝ := fun l y => -frameDeriv e l t' y with hμdef
    have hμs : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (μ l) := fun l =>
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he l) ht').neg
    have hAev : ∀ l, A l =ᶠ[𝓝 x] fun y => A₂ l y + ρ y * μ l y := fun l => by
      filter_upwards [hev l] with y hy
      simp only [hAdef, hμdef, hy]
      ring
    have hρμ : ∀ l, MDifferentiableAt I 𝓘(ℝ) (fun y => ρ y * μ l y) x :=
      fun l => ((hρ x).mul (hμs l x)).mdifferentiableAt (by simp)
    have hsum : Manifold.frameCurl he A k x =
        Manifold.frameCurl he A₂ k x + Manifold.frameCurl he (fun l y => ρ y * μ l y) k x := by
      have h2 := Manifold.frameCurl_finsetSum he (Finset.univ : Finset (Fin 2))
        (μ := ![A₂, fun l y => ρ y * μ l y]) (x := x) (fun i _ l => by
          fin_cases i
          · exact ((h₂ 0).1 l).mdifferentiableAt (by simp)
          · exact hρμ l) k
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
      rw [Manifold.frameCurl_congr he hAev k, ← h2]
    have hcl : Manifold.frameCurl he μ k x = 0 := by
      have h0 := frameCurl_frameDeriv he (g := fun y => -t' y) ht'.neg k x
      rwa [show (fun l => frameDeriv e l fun y => -t' y) = μ from ?_] at h0
      funext l y
      simp only [hμdef, frameDeriv]
      rw [show (fun y => -t' y) = -t' from rfl, mfderiv_neg]
      rfl
    have hdt : ∀ l, frameDeriv e l t x = frameDeriv e l t' x := fun l =>
      (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e l x)) htt.mfderiv_eq).symm
    rw [hsum, (h₂ k).2, frameCurl_mul he ((hρ x).mdifferentiableAt (by simp))
      (fun l => (hμs l x).mdifferentiableAt (by simp)) k, hcl, htκ k, hdt, hdt]
    simp only [hμdef]
    ring
  refine degree_eq_integral_of_frameCurl o he ho hθ hθ1 hu hu0
    ((hV₁.union hV₂).union hW) hK hKsub hoff (A := A) (fun l x hx => ?_) hκ fun k x hx => ?_
  · by_cases hxW : x ∈ W
    · exact (hWA x hxW).1 l
    rcases hx with (hx | hx) | hx
    · exact ((key hU₁ hb₁ hb₁1 hb₁n x (hV₁U hx) 0).1 l).congr_of_eventuallyEq (hA₁V x hx l)
    · exact ((key hU₂ hb₂ hb₂1 hb₂n x (hV₂U hx) 0).1 l).congr_of_eventuallyEq (hA₂V x hx l)
    · exact absurd hx hxW
  · by_cases hxW : x ∈ W
    · exact (hWA x hxW).2 k
    rcases hx with (hx | hx) | hx
    · rw [hκ0 x (Or.inl hx) hxW k, add_zero, Manifold.frameCurl_congr he (hA₁V x hx) k]
      exact (key hU₁ hb₁ hb₁1 hb₁n x (hV₁U hx) k).2.symm
    · rw [hκ0 x (Or.inr hx) hxW k, add_zero, Manifold.frameCurl_congr he (hA₂V x hx) k]
      exact (key hU₂ hb₂ hb₂1 hb₂n x (hV₂U hx) k).2.symm
    · exact absurd hx hxW

end Degree

end FurtherProofs.DInvariant.HeegaardFloer
