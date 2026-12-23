/-
A signed end from a value that falls over short intervals of the length of the neck.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.Proofs.Direction
import Canon.Lemmas.FloerTheory.SignedRectangles.Ends

/-!
# Signed ends from evaluations along the neck

For each late length let a function on the space be given that is injective and continuous near
every member spliced over a short interval of lengths, directed there by a sign times a
coordinate, and lower at the far end of the interval than at the near one.  The centred members
form a path in the length, along which the function falls, so the sign times the coordinate grows
with the length and the configuration gives an end of that sign (Ozsváth and Szabó, *Holomorphic
disks and topological invariants for closed three-manifolds*, §8.4.3, with signs).

## Main results

* `FloerTheory.SignedRectangles.isSignedEnd_of_evaluations`: the signed end.
-/

open Set Filter Topology FloerAnalysis

noncomputable section

namespace FloerTheory.SignedRectangles

variable {S X A K : Type*} [MetricSpace X] [TopologicalSpace A] [TopologicalSpace K]
  [CompactSpace K] [TopologicalSpace S] [CompactSpace S] {π : S → ℝ → K} {ev : A → C(K, X)}
  {f₁ f₂ : S → ℝ → X} {x y z : X} {C : Set (Set A × (A → ℝ))} {σ : ℤ}

/-- **A signed end from evaluations.**  Where over late short intervals of lengths a value is
injective near the spliced members, falls with the sign times a coordinate there and is lower at
the far end, the neighbourhoods of the configuration form an end of that sign. -/
theorem isSignedEnd_of_evaluations (hev : Continuous ev) {τ : A → ℝ} (hτ : Continuous τ)
    {τ₀ : ℝ} (h₁ : GLUB.HasLimits f₁ x y) (h₂ : GLUB.HasLimits f₂ y z)
    (hlim : ∀ a, GLUB.HasLimits (fun s t => ev a (π s t)) x z) (hne₁ : ∃ s t, f₁ s t ≠ x)
    (hne₂ : ∃ s t, f₂ s t ≠ z) (hc₁ : Continuous fun p : S × ℝ => f₁ p.1 p.2)
    (hc₂ : Continuous fun p : S × ℝ => f₂ p.1 p.2)
    (hchart : ∀ a : A, ∃ e : OpenPartialHomeomorph A ℝ, a ∈ e.source) {Φ : A → ℝ → ℝ}
    (hΦ : GLUB.IsCentre (fun a s t => ev a (π s t)) f₁ f₂ (fun _ b => b) Φ)
    (hex : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ a, |τ a - τ₀| ≤ ε ∧
      GLUB.IsSplicedAt f₁ f₂ ε 0 T (fun s t => ev a (π s t)) ∧ Φ a T = 0)
    (huniq : ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ a a', |τ a - τ₀| ≤ ε → |τ a' - τ₀| ≤ ε →
      GLUB.IsSplicedAt f₁ f₂ ε 0 T (fun s t => ev a (π s t)) → Φ a T = 0 →
      GLUB.IsSplicedAt f₁ f₂ ε 0 T (fun s t => ev a' (π s t)) → Φ a' T = 0 → a = a')
    (hσ : σ = 1 ∨ σ = -1)
    (heval : ∃ ε > 0, ∃ δ > 0, ∃ T₀ : ℝ, ∀ L₀ > T₀, ∃ g : A → ℝ,
      (∀ a, |τ a - τ₀| ≤ ε → ∀ T ∈ Icc L₀ (L₀ + δ),
        GLUB.IsSplicedAt f₁ f₂ ε 0 T (fun s t => ev a (π s t)) →
        ∃ c ∈ C, a ∈ c.1 ∧ ∃ V ∈ 𝓝 a, ContinuousOn g V ∧ InjOn g V ∧
          ∀ b ∈ V, ∀ b' ∈ V, g b' < g b → (σ : ℝ) * c.2 b < σ * c.2 b') ∧
      ∀ a b, |τ a - τ₀| ≤ ε → |τ b - τ₀| ≤ ε →
        GLUB.IsSplicedAt f₁ f₂ ε 0 L₀ (fun s t => ev a (π s t)) →
        GLUB.IsSplicedAt f₁ f₂ ε 0 (L₀ + δ) (fun s t => ev b (π s t)) → g b < g a) :
    IsSignedEnd C (fun ε => {a | |τ a - τ₀| < ε ∧
      IsNearVertex f₁ f₂ ε fun s t => ev a (π s t)}) σ := by
  obtain ⟨L, e, he, hLc, heq, hnear⟩ := exists_centred_length hev h₁ h₂ hne₁ hne₂ hc₁ hc₂ hΦ
  obtain ⟨εU, hεU, TU, hU⟩ := id huniq
  obtain ⟨εd, hεd, δ, hδ, Td, hdata⟩ := heval
  have hεg : 0 < min εd εU := lt_min hεd hεU
  -- the open piece of the space on which the length is injective
  obtain ⟨ε₀, hε₀, hn₀⟩ := hnear (min εd εU) hεg TU
  set ε₁ : ℝ := min (min ε₀ e) (min εd εU) with hε₁d
  have hε₁ : 0 < ε₁ := lt_min (lt_min hε₀ he) hεg
  have hε₁e : ε₁ ≤ e := (min_le_left _ _).trans (min_le_right _ _)
  have hε₁g : ε₁ ≤ min εd εU := min_le_right _ _
  set N : Set A := {a | |τ a - τ₀| < ε₁ ∧
    IsNearVertex f₁ f₂ ε₁ fun s t => ev a (π s t)}
  have hN : IsOpen N := (isOpen_lt (hτ.sub continuous_const).abs continuous_const).inter
    (isOpen_isNearVertex hev π f₁ f₂ ε₁)
  have hn : ∀ a ∈ N, TU < L a ∧
      GLUB.IsSplicedAt f₁ f₂ (min εd εU) 0 (L a) (fun s t => ev a (π s t)) ∧ Φ a (L a) = 0 :=
    fun a ha => hn₀ a (ha.2.mono hε₁ ((min_le_left _ _).trans (min_le_left _ _)))
  have hτd : ∀ a ∈ N, |τ a - τ₀| ≤ εd := fun a ha =>
    ha.1.le.trans (hε₁g.trans (min_le_left _ _))
  have hLi : InjOn L N := fun a ha b hb hab => by
    obtain ⟨hT, hsa, h0a⟩ := hn a ha
    obtain ⟨-, hsb, h0b⟩ := hn b hb
    rw [← hab] at hsb h0b
    exact hU _ hT a b (ha.1.le.trans (hε₁g.trans (min_le_right _ _)))
      (hb.1.le.trans (hε₁g.trans (min_le_right _ _))) (hsa.mono hεg (min_le_right _ _)) h0a
      (hsb.mono hεg (min_le_right _ _)) h0b
  have hLc' : ContinuousOn L N := hLc.mono fun a ha => ha.2.mono hε₁ hε₁e
  obtain ⟨TE, hTE⟩ := hex (ε₁ / 2) (half_pos hε₁)
  have hsurj : ∀ T > TE, ∃ a ∈ N, L a = T := fun T hT => by
    obtain ⟨a, haτ, hsa, h0a⟩ := hTE T hT
    exact ⟨a, ⟨haτ.trans_lt (half_lt_self hε₁),
      isNearVertex_of_isSplicedAt hsa (half_pos hε₁) (half_lt_self hε₁)⟩,
      heq _ a T (half_pos hε₁) ((half_lt_self hε₁).trans_le hε₁e) hsa h0a⟩
  obtain ⟨εf, hεf, hf⟩ := hnear (min εd εU) hεg (max Td TE + δ)
  set ε : ℝ := min εf (ε₁ / 2)
  have hε : 0 < ε := lt_min hεf (half_pos hε₁)
  have hεε₁ : ε ≤ ε₁ := (min_le_right _ _).trans (half_le_self hε₁.le)
  have hεe : ε < e := ((min_le_right _ _).trans_lt (half_lt_self hε₁)).trans_le hε₁e
  refine isSignedEnd_of_vertex_gluing hev hτ h₁ h₂ hlim hne₁ hne₂ hc₁ hc₂ hΦ hex huniq hσ
    ⟨ε, hε, fun u huτ hu => ?_⟩
  have huN : u ∈ N := ⟨huτ.trans_le hεε₁, hu.mono hε hεε₁⟩
  obtain ⟨hLu, -, -⟩ := hf u (hu.mono hε (min_le_left _ _))
  set L₀ : ℝ := L u - δ / 2 with hL₀
  have hL₀d : Td < L₀ ∧ TE < L₀ := by
    constructor <;> linarith [le_max_left Td TE, le_max_right Td TE]
  obtain ⟨g, hall, hends⟩ := hdata L₀ hL₀d.1
  -- the centred members as a path
  have : Nonempty A := ⟨u⟩
  set γ : ℝ → A := Function.invFunOn L N
  have hin : ∀ T ∈ Icc L₀ (L₀ + δ), T ∈ L '' N := fun T hT => by
    obtain ⟨a, ha, hLa⟩ := hsurj T (hL₀d.2.trans_le hT.1)
    exact ⟨a, ha, hLa⟩
  have hγN : ∀ T ∈ Icc L₀ (L₀ + δ), γ T ∈ N ∧ L (γ T) = T := fun T hT =>
    ⟨Function.invFunOn_mem (hin T hT), Function.invFunOn_eq (hin T hT)⟩
  have hγc : ContinuousOn γ (Icc L₀ (L₀ + δ)) := (GLUB.continuousOn_invFunOn_line hchart
    (fun t => ⟨OpenPartialHomeomorph.refl ℝ, mem_univ t⟩) hN hLc' hLi).mono hin
  have hsplice : ∀ a ∈ N, GLUB.IsSplicedAt f₁ f₂ εd 0 (L a) (fun s t => ev a (π s t)) :=
    fun a ha => (hn a ha).2.1.mono hεg (min_le_left _ _)
  have hγs : ∀ T ∈ Icc L₀ (L₀ + δ),
      GLUB.IsSplicedAt f₁ f₂ εd 0 T (fun s t => ev (γ T) (π s t)) := fun T hT => by
    have h := hsplice _ (hγN T hT).1
    rwa [(hγN T hT).2] at h
  have hlocal : ∀ T ∈ Icc L₀ (L₀ + δ),
      ContinuousWithinAt (g ∘ γ) (Icc L₀ (L₀ + δ)) T ∧
      ∃ η > 0, InjOn (g ∘ γ) (Icc L₀ (L₀ + δ) ∩ Icc (T - η) (T + η)) := fun T hT => by
    obtain ⟨-, -, -, V, hV, hgc, hgi, -⟩ := hall (γ T) (hτd _ (hγN T hT).1) T hT (hγs T hT)
    refine ⟨(hgc.continuousAt hV).comp_continuousWithinAt (hγc T hT), ?_⟩
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hγc T hT hV)
    refine ⟨η / 2, half_pos hη, fun a ha b hb' hab => ?_⟩
    have hd : ∀ c ∈ Icc L₀ (L₀ + δ) ∩ Icc (T - η / 2) (T + η / 2), γ c ∈ V := fun c hc' =>
      hball ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith [hc'.2.1, hc'.2.2], hc'.1⟩
    rw [← (hγN a ha.1).2, ← (hγN b hb'.1).2, hgi (hd a ha) (hd b hb') hab]
  have hleft := left_mem_Icc.2 (show L₀ ≤ L₀ + δ by linarith)
  have hright := right_mem_Icc.2 (show L₀ ≤ L₀ + δ by linarith)
  have hanti : StrictAntiOn (g ∘ γ) (Icc L₀ (L₀ + δ)) :=
    FarFloer.Signs.strictAntiOn_of_locally_injOn (by linarith) (fun T hT => (hlocal T hT).1)
      (fun T hT => (hlocal T hT).2)
      (hends _ _ (hτd _ (hγN _ hleft).1) (hτd _ (hγN _ hright).1) (hγs _ hleft) (hγs _ hright))
  obtain ⟨c, hcC, huc, V, hV, -, -, hdir⟩ := hall u (hτd u huN) (L u)
    ⟨by linarith, by linarith⟩ (hsplice u huN)
  refine ⟨c, hcC, huc, V ∩ (N ∩ L ⁻¹' Ioo L₀ (L₀ + δ)), inter_mem hV (inter_mem
    (hN.mem_nhds huN) ((hLc'.continuousAt (hN.mem_nhds huN)).preimage_mem_nhds
      (Ioo_mem_nhds (by linarith) (by linarith)))),
    fun a ha b hb T T' hT hsa h0a hsb h0b => ?_⟩
  obtain ⟨haV, haN, haI⟩ := ha
  obtain ⟨hbV, hbN, hbI⟩ := hb
  have hlt : L a < L b := by
    rwa [heq _ a T hε hεe hsa h0a, heq _ b T' hε hεe hsb h0b]
  refine hdir a haV b hbV ?_
  have h := hanti (Ioo_subset_Icc_self haI) (Ioo_subset_Icc_self hbI) hlt
  simpa only [Function.comp_apply, γ, hLi.leftInvOn_invFunOn haN,
    hLi.leftInvOn_invFunOn hbN] using h

end FloerTheory.SignedRectangles

end
