/-
Ends of a one-manifold given one at a time, each with the direction in which it leaves.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.OrientedNecks
import Canon.Lemmas.FloerAnalysis.TRI.VertexEnds

/-!
# Signed ends of single configurations

In a space of polygons with a parameter and an orienting family of coordinates a configuration
gives an end that is directed by a sign: near it the sign times a coordinate grows with the length
of the neck.  Finitely many such ends with disjoint small neighbourhoods that account for all
sequences without limit have signs that add up to zero.  This is the oriented form of the parity
of the ends given one at a time, and the source of the signs in the associativity of triangle maps
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
§8.4.3).

## Main definitions

* `FloerTheory.SignedRectangles.IsSignedEnd`: the neighbourhoods of one end directed by a sign.

## Main results

* `FloerTheory.SignedRectangles.sum_sign_eq_zero_of_ends`: the signs add up to zero.
* `FloerTheory.SignedRectangles.isSignedEnd_of_vertex_gluing`,
  `FloerTheory.SignedRectangles.isSignedEnd_of_modulus_gluing`: the two kinds of ends.
-/

open Set Filter Topology FloerAnalysis

noncomputable section

namespace FloerTheory.SignedRectangles

/-- Neighbourhoods of one configuration in the space `M` that form an end directed by the sign `σ`
for the coordinates `C`: open, shrinking, away from each point when small, with a neck length that
is continuous, large very near the configuration and takes every large value exactly once near it,
such that `σ` times a coordinate grows with the length there. -/
structure IsSignedEnd {M : Type*} [TopologicalSpace M] (C : Set (Set M × (M → ℝ)))
    (N : ℝ → Set M) (σ : ℤ) : Prop where
  isOpen : ∀ ε, IsOpen (N ε)
  mono : ∀ {ε ε'}, 0 < ε → ε ≤ ε' → N ε ⊆ N ε'
  no_limit : ∀ p : M, ∃ ε > 0, ∀ᶠ u in 𝓝 p, u ∉ N ε
  sign : σ = 1 ∨ σ = -1
  exists_length : ∃ (L : M → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ ContinuousOn L (N ε₀) ∧
    (∀ T, ∃ ε > 0, ∀ u ∈ N ε, T < L u) ∧ (∀ ε > 0, ∃ T, ∀ g > T, ∃ u ∈ N ε, L u = g) ∧
    (∃ ε > 0, InjOn L (N ε)) ∧
    ∃ ε > 0, ∀ u ∈ N ε, ∃ c ∈ C, u ∈ c.1 ∧ ∃ V ∈ 𝓝 u, ∀ a ∈ V, ∀ b ∈ V,
      L a < L b → (σ : ℝ) * c.2 a < σ * c.2 b

section

variable {M : Type*} [TopologicalSpace M] {C : Set (Set M × (M → ℝ))}

/-- A signed end is an end. -/
theorem IsSignedEnd.isGluedEnd {N : ℝ → Set M} {σ : ℤ} (h : IsSignedEnd C N σ) : IsGluedEnd N := by
  obtain ⟨L, ε₀, hε₀, hcont, hlarge, hglue, hinj, -⟩ := h.exists_length
  exact ⟨h.isOpen, h.mono, h.no_limit, L, ε₀, hε₀, hcont, hlarge, hglue, hinj⟩

/-- **The signs of ends given one at a time add up to zero.** -/
theorem sum_sign_eq_zero_of_ends [T2Space M] [SecondCountableTopology M] {ι : Type*} [Finite ι]
    (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source)
    (hC : GLUB.IsOrientingFamily C) {N : ι → ℝ → Set M} {σ : ι → ℤ}
    (hN : ∀ i, IsSignedEnd C (N i) (σ i))
    (hdisj : ∀ i j, i ≠ j → ∃ ε > 0, Disjoint (N i ε) (N j ε))
    (hbreak : ∀ w : ℕ → M, (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (w ∘ k) atTop (𝓝 p)) ∨
      ∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop, w (k n) ∈ N i ε) :
    ∑ᶠ i, σ i = 0 := by
  choose L e he hcont hlarge hglue hinj hdir using fun i => (hN i).exists_length
  choose d hd hdis using hdisj
  obtain ⟨ε₀, ⟨hε₀, hle, hled⟩⟩ : ∃ ε, (0 < ε) ∧ (∀ i, ε ≤ e i) ∧
      ∀ i j (h : i ≠ j), ε ≤ d i j h :=
    (((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((eventually_all.2 fun i =>
        eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (he i))).and
        (eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun h =>
          eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hd i j h))))).exists :)
  refine FarFloer.Signs.sum_sign_eq_zero_of_gluedEnds (N := N) (L := L) (ε₀ := ε₀)
    ⟨hε₀, fun i => (hN i).isOpen, fun i _ _ => (hN i).mono, fun i j h => (hdis i j h).mono
      ((hN i).mono hε₀ (hled i j h)) ((hN j).mono hε₀ (hled i j h)),
      fun i => (hcont i).mono ((hN i).mono hε₀ (hle i)), hlarge, hglue, hinj,
      fun i => (hN i).no_limit, hbreak⟩ hM hC (fun i => (hN i).sign) hdir

end

variable {S X A K : Type*} [MetricSpace X] [TopologicalSpace A] [TopologicalSpace K]
  [CompactSpace K] [TopologicalSpace S] [CompactSpace S] {π : S → ℝ → K} {ev : A → C(K, X)}
  {f₁ f₂ : S → ℝ → X} {x y z : X} {C : Set (Set A × (A → ℝ))} {σ : ℤ}

/-- **A disc at a vertex at one value of the parameter gives a signed end**, when near it the sign
times a coordinate grows with the time at which a map is spliced with centred disc. -/
theorem isSignedEnd_of_vertex_gluing (hev : Continuous ev) {τ : A → ℝ} (hτ : Continuous τ)
    {τ₀ : ℝ} (h₁ : GLUB.HasLimits f₁ x y) (h₂ : GLUB.HasLimits f₂ y z)
    (hlim : ∀ a, GLUB.HasLimits (fun s t => ev a (π s t)) x z) (hne₁ : ∃ s t, f₁ s t ≠ x)
    (hne₂ : ∃ s t, f₂ s t ≠ z) (hc₁ : Continuous fun p : S × ℝ => f₁ p.1 p.2)
    (hc₂ : Continuous fun p : S × ℝ => f₂ p.1 p.2) {Φ : A → ℝ → ℝ}
    (hΦ : GLUB.IsCentre (fun a s t => ev a (π s t)) f₁ f₂ (fun _ b => b) Φ)
    (hex : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ a, |τ a - τ₀| ≤ ε ∧
      GLUB.IsSplicedAt f₁ f₂ ε 0 T (fun s t => ev a (π s t)) ∧ Φ a T = 0)
    (huniq : ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ a a', |τ a - τ₀| ≤ ε → |τ a' - τ₀| ≤ ε →
      GLUB.IsSplicedAt f₁ f₂ ε 0 T (fun s t => ev a (π s t)) → Φ a T = 0 →
      GLUB.IsSplicedAt f₁ f₂ ε 0 T (fun s t => ev a' (π s t)) → Φ a' T = 0 → a = a')
    (hσ : σ = 1 ∨ σ = -1)
    (hdir : ∃ ε > 0, ∀ u, |τ u - τ₀| < ε → IsNearVertex f₁ f₂ ε (fun s t => ev u (π s t)) →
      ∃ c ∈ C, u ∈ c.1 ∧ ∃ V ∈ 𝓝 u, ∀ a ∈ V, ∀ b ∈ V, ∀ T T', T < T' →
        GLUB.IsSplicedAt f₁ f₂ ε 0 T (fun s t => ev a (π s t)) → Φ a T = 0 →
        GLUB.IsSplicedAt f₁ f₂ ε 0 T' (fun s t => ev b (π s t)) → Φ b T' = 0 →
        (σ : ℝ) * c.2 a < σ * c.2 b) :
    IsSignedEnd C (fun ε => {a | |τ a - τ₀| < ε ∧
      IsNearVertex f₁ f₂ ε fun s t => ev a (π s t)}) σ := by
  have hG := isGluedEnd_of_vertex_gluing hev hτ h₁ h₂ hlim hne₁ hne₂ hc₁ hc₂ hΦ hex huniq
  obtain ⟨L, e, he, hcont, heq, hnear⟩ :=
    exists_centred_length hev h₁ h₂ hne₁ hne₂ hc₁ hc₂ hΦ
  refine ⟨hG.isOpen, hG.mono, hG.no_limit, hσ, L, e, he, hcont.mono fun a ha => ha.2,
    fun T => (hnear 1 one_pos T).imp fun ε h => ⟨h.1, fun a ha => (h.2 a ha.2).1⟩,
    fun ε hε => ?_, ?_, ?_⟩
  · obtain ⟨η, hη, hηε, hηe⟩ : ∃ η > 0, η < ε ∧ η < e :=
      ⟨min ε e / 2, half_pos (lt_min hε he), by linarith [min_le_left ε e, lt_min hε he],
        by linarith [min_le_right ε e, lt_min hε he]⟩
    obtain ⟨T₀, hT₀⟩ := hex η hη
    refine ⟨T₀, fun g hg => ?_⟩
    obtain ⟨a, haτ, ha, ha0⟩ := hT₀ g hg
    exact ⟨a, ⟨haτ.trans_lt hηε, isNearVertex_of_isSplicedAt ha hη hηε⟩,
      heq η a g hη hηe ha ha0⟩
  · obtain ⟨εU, hεU, TU, hU⟩ := huniq
    obtain ⟨ε, hε, h⟩ := hnear εU hεU TU
    refine ⟨min ε εU, lt_min hε hεU, fun a ha a' ha' hL => ?_⟩
    obtain ⟨hT, hs, h0⟩ := h a (ha.2.mono (lt_min hε hεU) (min_le_left _ _))
    obtain ⟨-, hs', h0'⟩ := h a' (ha'.2.mono (lt_min hε hεU) (min_le_left _ _))
    rw [← hL] at hs' h0'
    exact hU _ hT a a' (ha.1.le.trans (min_le_right _ _)) (ha'.1.le.trans (min_le_right _ _))
      hs h0 hs' h0'
  · obtain ⟨εd, hεd, hd⟩ := hdir
    obtain ⟨εc, hεc, hc⟩ := hnear εd hεd 0
    have hε := lt_min hεd hεc
    refine ⟨min εd εc, hε, fun u hu => ?_⟩
    obtain ⟨c, hcC, huc, V, hV, hlt⟩ :=
      hd u (hu.1.trans_le (min_le_left _ _)) (hu.2.mono hε (min_le_left _ _))
    refine ⟨c, hcC, huc, V ∩ _, inter_mem hV ((isOpen_isNearVertex hev π f₁ f₂ εc).mem_nhds
      (hu.2.mono hε (min_le_right _ _))), fun a ha b hb hab => ?_⟩
    exact hlt a ha.1 b hb.1 _ _ hab (hc a ha.2).2.1 (hc a ha.2).2.2 (hc b hb.2).2.1
      (hc b hb.2).2.2

/-- **A pair at a degeneration of the domain gives a signed end**, when near it the sign times a
coordinate grows with the modulus. -/
theorem isSignedEnd_of_modulus_gluing (hev : Continuous ev) {ℓ : A → ℝ} (hℓ : Continuous ℓ)
    (h₁ : GLUB.HasLimits f₁ x y) (h₂ : GLUB.HasLimits f₂ y z)
    (hc₁ : Continuous fun p : S × ℝ => f₁ p.1 p.2) (hc₂ : Continuous fun p : S × ℝ => f₂ p.1 p.2)
    (hex : ∀ ε > 0, ∃ T : ℝ, ∀ g > T, ∃ a,
      ℓ a = g ∧ GLUB.IsSplicedAt f₁ f₂ ε 0 g fun s t => ev a (π s t))
    (huniq : ∃ ε > 0, ∃ T : ℝ, ∀ a a', T < ℓ a → ℓ a = ℓ a' →
      GLUB.IsSplicedAt f₁ f₂ ε 0 (ℓ a) (fun s t => ev a (π s t)) →
      GLUB.IsSplicedAt f₁ f₂ ε 0 (ℓ a) (fun s t => ev a' (π s t)) → a = a')
    (hσ : σ = 1 ∨ σ = -1)
    (hdir : ∃ ε > 0, ∀ u, IsNearSplit f₁ f₂ ε (ℓ u) (fun s t => ev u (π s t)) →
      ∃ c ∈ C, u ∈ c.1 ∧ ∃ V ∈ 𝓝 u, ∀ a ∈ V, ∀ b ∈ V,
        ℓ a < ℓ b → (σ : ℝ) * c.2 a < σ * c.2 b) :
    IsSignedEnd C (fun ε => {a | IsNearSplit f₁ f₂ ε (ℓ a) fun s t => ev a (π s t)}) σ := by
  obtain ⟨hlarge, hglue, hinj, hno⟩ := exists_modulus_end hℓ h₁ h₂ hc₁ hc₂ hex huniq
  exact ⟨fun ε => isOpen_isNearSplit hev hℓ π f₁ f₂ ε, fun hε hle _ ha => ha.mono hε hle, hno,
    hσ, ℓ, 1, one_pos, hℓ.continuousOn, hlarge, hglue, hinj, hdir⟩

end FloerTheory.SignedRectangles

end
