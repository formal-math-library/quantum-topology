/-
Lemmas only: the phases of two pinned framings with readings have jumps.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.HandlebodyCut
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CircleTurnsPath
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.SideAngle

/-!
# The class of a change of the framing

Two loosely presented framings over the same Heegaard surface and circles, both with readings,
differ by a field of unit quaternions, up to a pinned path. The angles of its phases have integral
jumps along the circles.

## Main results

* `FurtherProofs.KuperbergFramed.exists_isBallCut_of_bounds`: cutting a side along its discs;
* `FurtherProofs.KuperbergFramed.exists_hasJumps`: the jumps.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling BorderedFloer.Gluing
open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology Quaternion ComplexConjugate Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {h : M → ℝ} {σ δ : ℝ} {g : ℕ} {α β γ : Fin g → Circle → M} {χ : VecThree → M}
  {F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {f : M → ℍ[ℝ]}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A side of a Heegaard diagram is cut into a ball along the discs of its circles. -/
theorem exists_isBallCut_of_bounds {H₁ H₂ : Set M} (Φ : H₁ ≃ₜ Manifold3.handlebody g)
    (hΦ : ∀ x : H₁, (x : M) ∈ H₂ ↔ (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hb : ∀ i, ∃ D : Metric.closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding D ∧ range D ⊆ H₁ ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, D z ∈ H₂ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = γ i u)
    (hk : IsConnected ((H₁ ∩ H₂) \ ⋃ i, range (γ i))) :
    ∃ (e : EuclideanSpace ℝ (Fin 3) → M)
      (d : Fin g × Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      IsBallCut H₁ (H₁ ∩ H₂) (fun i => range (γ i)) e d := by
  refine exists_isBallCut_of_discs inter_subset_left Φ
    (fun x => (and_iff_right x.2).trans (hΦ x)) (Equiv.refl _) (fun i => ?_) hd hk
  obtain ⟨D, hD, hDH, hDf, hDγ⟩ := hb i
  refine ⟨D, hD, hDH, fun z => (and_iff_right (hDH (mem_range_self z))).trans (hDf z), ?_⟩
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, (hDγ z ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ rfl).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩, u.norm_coe, hDγ _ u rfl⟩

omit [T2Space M] in
/-- The turns along a circle at the end of a path of loosely presented framings. -/
theorem exists_hasTurns_of_path
    {K : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hK : Continuous fun q : (unitInterval × M) × VecThree =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) (hKo : ∀ t, IsFraming o (K t))
    (hσ : σ = 1 ∨ σ = -1) (hδ : 0 < δ) (hp : ∀ t, IsSidePinned h σ γ χ δ (K t))
    (hp' : ∀ t, IsSidePinned h (-σ) β χ δ (K t)) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z)
    (hγ : ∀ j, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (γ j)) (hγ0 : ∀ j z, h (γ j z) = 0)
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) {j : Fin g} {n : ℤ}
    {Ω ψ : ℝ → ℝ} (h0 : HasTurns (K 0) h (γ j) σ n Ω ψ) :
    ∃ n Ω ψ, HasTurns (K 1) h (γ j) σ n Ω ψ := by
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => γ j (Circle.exp s) :=
    (hγ j).contMDiff.comp contMDiff_circleExp
  refine ⟨n, h0.of_path hσ hK hKo hh hc (hγ0 j) ((hγ j).comp_circleExp (by simp)).2.2.1
    hδ (fun t => ((hp t).zero j).2) (fun t => (hp t).leaves j) fun t τ hτ hz => ?_⟩
  · set p := γ j (Circle.exp τ) with hpdef
    have hne : ∀ k, γ k 1 ≠ p := fun k hk => by
      by_cases hkj : k = j
      · subst hkj
        exact circleExp_ne_one hτ.1.ne' (by rw [abs_of_pos hτ.1]; exact hτ.2)
          ((hγ k).isEmbedding.injective hk).symm
      · exact disjoint_left.1 (hd hkj) (mem_range_self 1) ⟨_, hk.symm⟩
    have h1 : frameGradient (K t) h p 0 ≠ 0 := fun h1 => gradVec_ne_zero (hreg p (hγ0 j _))
      (F := K t) (by
        ext i
        fin_cases i
        exacts [h1, hz.1, hz.2])
    have hball : ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 → p ∉ χ '' startBall ε := by
      rintro ε hε ⟨v, hv, h2⟩
      exact hoff v (norm_le_one_of_mem_startBall hε hv) j _ h2
    rcases lt_or_gt_of_ne (mul_ne_zero (show σ ≠ 0 by rcases hσ with rfl | rfl <;> norm_num) h1)
      with h2 | h2
    · rcases (hp' t).mem p (hγ0 j _) hz (by linarith) with ⟨k, hk⟩ | h3
      · have h3 := ((hp' 0).zero k).1
        rw [show β k 1 = p from hk] at h3
        refine (h0.isAngle_normal τ hτ).ne_zero ?_
        rw [← hpdef, h3.1, h3.2]
        rfl
      · exact hball (by rcases hσ with rfl | rfl <;> simp) h3
    · rcases (hp t).mem p (hγ0 j _) hz h2 with ⟨k, hk⟩ | h3
      exacts [hne k hk, hball hσ h3]

/-- A function with integral values and a limit is constant near the limit. -/
theorem exists_int_of_tendsto {X : Type*} {l : Filter X} {k : X → ℝ} {L : ℝ}
    (hk : Tendsto k l (𝓝 L)) (hi : ∀ᶠ p in l, ∃ m : ℤ, k p = m) :
    ∃ m : ℤ, ∀ᶠ p in l, k p = m := by
  refine ⟨round L, ?_⟩
  filter_upwards [hi, hk.eventually (Metric.ball_mem_nhds L (by norm_num : (0 : ℝ) < 1 / 4))]
    with p ⟨m, hm⟩ h1
  rw [Real.dist_eq, hm, abs_lt] at h1
  have h2 : round L = m := by
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> linarith
  rw [hm, h2]

/-- The phase at the opposite of the first unit vector vanishes. -/
theorem phase_eq_zero {m : VecThree} (hm : ‖m‖ = 1) (h0 : m 0 = -1) (q : ℍ[ℝ]) :
    phase q m = 0 := by
  have h1 := norm_sq_three m
  rw [hm, one_pow] at h1
  rw [← Complex.normSq_eq_zero, normSq_phase h1.symm, h0]
  ring

/-- Integral multiples of numbers which are `0` or `1` have an integral sum. -/
theorem exists_int_eq_sum {ι : Type*} [Fintype ι] (s : ι → ℤ) {a : ι → ℝ}
    (ha : ∀ i, a i = 0 ∨ a i = 1) : ∃ m : ℤ, ∑ i, s i * a i = m := by
  choose e he using fun i => (show ∃ e : ℤ, a i = e from
    (ha i).elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩)
  exact ⟨∑ i, s i * e i, by push_cast [he]; rfl⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A function which is continuous where a coordinate of a field differs from a number has a limit
at each of these points. -/
theorem tendsto_of_continuousOn {N : M → VecThree} {S : Set M} {θ : M → ℝ} {ε : ℝ} {b : M}
    (hN : ContinuousOn N S) (hθ : ContinuousOn θ {p | p ∈ S ∧ N p 0 ≠ ε}) (hb : b ∈ S)
    (hb0 : N b 0 ≠ ε) : Tendsto θ (𝓝[S \ {b}] b) (𝓝 (θ b)) := by
  refine (hθ b ⟨hb, hb0⟩).mono_left ((nhdsWithin_mono b sdiff_subset).trans
    (nhdsWithin_le_of_mem ?_))
  have h1 : ContinuousWithinAt (fun p => N p 0) S b := (EuclideanSpace.proj (𝕜 := ℝ)
    (0 : Fin 3)).continuous.continuousAt.comp_continuousWithinAt (hN b hb)
  filter_upwards [self_mem_nhdsWithin, h1.eventually_ne hb0] with p h2 h3 using ⟨h2, h3⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Near the base point of a circle the angles of the two phases differ by an integer and by a small
angle. -/
theorem exists_int_near {s r : Fin g → ℤ} {θ₁ θ₂ D : M → ℝ} {L : ℝ} {a b : Fin g → M → ℝ}
    {c : Circle → M} (hc : Continuous c) (hci : Function.Injective c) (hc0 : ∀ z, h (c z) = 0)
    (hθ : HasPhaseAngles F h f θ₁ θ₂ (fun p => ∑ i, s i * a i p) (fun p => ∑ j, r j * b j p))
    (hN : ∀ p, h p = 0 → gradVec F h p ≠ 0)
    (hab : ∀ i, ∀ᶠ p in 𝓝[{p | h p = 0}] c 1,
      (a i p = 0 ∨ a i p = 1) ∧ (b i p = 0 ∨ b i p = 1))
    (hL : Tendsto (fun p => θ₁ p - θ₂ p - D p) (𝓝[{p | h p = 0} \ {c 1}] (c 1)) (𝓝 L))
    (hD : ∀ᶠ p in 𝓝[{p | h p = 0} \ {c 1}] (c 1), IsAngle
      (phase (f p) (unitNormal F h p) * conj (phase (f p) (-unitNormal F h p))).re
      (phase (f p) (unitNormal F h p) * conj (phase (f p) (-unitNormal F h p))).im (D p))
    (hDc : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), |D (c (Circle.exp τ))| < 1 / 2) :
    ∃ l : ℤ, ∀ᶠ τ in 𝓝[≠] (0 : ℝ),
      θ₁ (c (Circle.exp τ)) - θ₂ (c (Circle.exp τ)) - l ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
  obtain ⟨l, hl⟩ := exists_int_of_tendsto hL (by
    filter_upwards [hD, self_mem_nhdsWithin,
      nhdsWithin_mono _ sdiff_subset (eventually_all.2 hab)] with p h1 h2 h3
    have h4 := mul_ne_zero_iff.1 (ne_zero_of_isAngle h1)
    have hn := norm_unitNormal (hN p h2.1)
    have h5 := hθ.isAngle_left p h2.1 fun h5 => h4.1 (phase_eq_zero hn h5 _)
    have h6 := hθ.isAngle_right p h2.1 fun h6 => h4.2 (by
      rw [phase_eq_zero (by rwa [norm_neg]) (by rw [PiLp.neg_apply, h6]), map_zero])
    obtain ⟨n, hn⟩ := exists_int_of_isAngle h1 (isAngle_sub h6 h5)
    obtain ⟨m, hm⟩ := exists_int_eq_sum s fun i => (h3 i).1
    obtain ⟨m', hm'⟩ := exists_int_eq_sum r fun i => (h3 i).2
    exact ⟨n - m + m', by push_cast; linarith⟩)
  refine ⟨l, ?_⟩
  have h1 : Tendsto (fun τ => c (Circle.exp τ)) (𝓝[≠] 0) (𝓝[{p | h p = 0} \ {c 1}] (c 1)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 := ((hc.comp Circle.exp.continuous).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
      rwa [Function.comp_apply, Circle.exp_zero] at h2
    · filter_upwards [eventually_circleExp_ne_one] with τ hτ using ⟨hc0 _, fun h2 => hτ (hci h2)⟩
  filter_upwards [h1.eventually hl, hDc] with τ h2 h3
  have h4 := abs_lt.1 h3
  rw [mem_Ioo]
  constructor <;> linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  {H L : C} [HopfObj H] {P : TypedIntegrals H L} {w w' : End (𝟙_ C)} {a b : Fin g → M → ℝ}
  {F' : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **The class of a change of the framing.** If two framings over the same surface and circles have
readings, and the second one is joined to a turn of the first by a pinned path, then the phases of
the turn have angles with integral jumps along the circles, which differ by small angles, up to
integers, at the base points. -/
theorem exists_hasJumps [CompactSpace M] (hF : IsLooseElement P o F h α β χ w)
    (hF' : IsLooseElement P o F' h α β χ w')
    (hα : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α i))
    (hβ : ∀ j, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (β j)) (hf : Continuous f)
    (hf1 : ∀ p, Quaternion.normSq (f p) = 1) (hfχ : ∀ p ∈ startSet χ, f p = 1)
    (hG : ∀ p v, G p v = F p (rotor (f p) v)) (hFG : IsPinnedHomotopic o h α β χ F' G)
    (hab : IsJumpSystem h α β χ a b) :
    ∃ s r l u, HasJumps F h α β χ a b f s r l u (Ioo (-1 / 2) (1 / 2)) := by
  obtain ⟨hFl, θl, ϑl, ψl, θu, ϑu, ψu, hc, -⟩ := hF
  obtain ⟨hFl', θl', ϑl', ψl', θu', ϑu', ψu', hc', -⟩ := hF'
  have hGl := hFG.isLooselyPresented hFl'
  have hh := hc.contMDiff
  have hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0 := fun p hp h0 => by
    obtain ⟨i, hi⟩ := hc.regular p hp
    refine hi ?_
    rw [frameGradient, h0]
    rfl
  have hS : {p : M | h p ≤ 0} ∩ {p | 0 ≤ h p} = {p | h p = 0} := by
    ext p
    exact ⟨fun h1 => le_antisymm h1.1 h1.2, fun h1 => ⟨h1.le, h1.ge⟩⟩
  have hD := hc.isHeegaardDiagram
  have hN : ∀ p, h p = 0 → gradVec F h p ≠ 0 := fun p hp => gradVec_ne_zero (hreg p hp)
  obtain ⟨hFo, hα0, hβ0, δ', hδ', hFα, hFβ⟩ := hFl.exists_isSidePinned
  have hNc := continuousOn_unitNormal hFo hh hN
  obtain ⟨δ, hδ, K, hK, rfl, rfl, hKp⟩ := hFG
  -- the two sides
  obtain ⟨Φ, hΦ⟩ := hD.isHeegaardSplitting.exists_homeomorph_fst
  obtain ⟨Φ', hΦ'⟩ := hD.isHeegaardSplitting.exists_homeomorph_snd
  obtain ⟨e, d, hcut⟩ := exists_isBallCut_of_bounds Φ hΦ hD.lower_disjoint hD.lower_bounds
    hD.lower_connected
  obtain ⟨e', d', hcut'⟩ := exists_isBallCut_of_bounds Φ' hΦ' hD.upper_disjoint hD.upper_bounds
    (by rw [inter_comm]; exact hD.upper_connected)
  rw [hS] at hcut
  rw [inter_comm, hS] at hcut'
  obtain ⟨s, θ₁, hθ₁, hθ₁a, hθ₁0, hθ₁D⟩ := exists_sideAngle hFl.lower hGl.lower (.inr rfl) hh hreg
    hFl.chart (fun v hv j z => (hFl.off v hv j z).1) hα hα0 hcut hf hf1 hfχ hG (fun i => by
      obtain ⟨ψ₀, -, h1, ⟨m, hm⟩, -⟩ := hc.lower i
      exact ⟨m, _, _, hasTurns_of_isCircleRotation h1 hm⟩) (fun i => by
      obtain ⟨ψ₀, -, h1, ⟨m, hm⟩, -⟩ := hc'.lower i
      exact exists_hasTurns_of_path hK (fun t => (hKp t).1) (.inr rfl) hδ (fun t => (hKp t).2.1)
        (fun t => by rw [neg_neg]; exact (hKp t).2.2) hh hreg (fun v hv j z => (hFl.off v hv j z).1)
        hα hα0 hD.lower_disjoint (hasTurns_of_isCircleRotation h1 hm)) hab.lower
    fun i p hp => (hab.start i p hp).1
  obtain ⟨r, θ₂, hθ₂, hθ₂a, hθ₂0, hθ₂D⟩ := exists_sideAngle hFl.upper hGl.upper (.inl rfl) hh hreg
    hFl.chart (fun v hv j z => (hFl.off v hv j z).2) hβ hβ0 hcut' hf hf1 hfχ hG (fun i => by
      obtain ⟨ψ₀, -, h1, ⟨m, hm⟩, -⟩ := hc.upper i
      exact ⟨m, _, _, hasTurns_of_isCircleRotation h1 hm⟩) (fun i => by
      obtain ⟨ψ₀, -, h1, ⟨m, hm⟩, -⟩ := hc'.upper i
      exact exists_hasTurns_of_path hK (fun t => (hKp t).1) (.inl rfl) hδ (fun t => (hKp t).2.2)
        (fun t => (hKp t).2.1) hh hreg (fun v hv j z => (hFl.off v hv j z).2)
        hβ hβ0 hD.upper_disjoint (hasTurns_of_isCircleRotation h1 hm)) hab.upper
    fun i p hp => (hab.start i p hp).2
  simp only [neg_neg, neg_smul, one_smul] at hθ₁a hθ₂a
  have hθ : HasPhaseAngles F h f θ₁ θ₂ (fun p => ∑ i, s i * a i p) (fun p => ∑ j, r j * b j p) :=
    ⟨hθ₁, hθ₂, hθ₁a, hθ₂a⟩
  have hl (i) : ∃ l : ℤ, ∀ᶠ τ in 𝓝[≠] (0 : ℝ), θ₁ (α i (Circle.exp τ)) -
      θ₂ (α i (Circle.exp τ)) - l ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
    obtain ⟨D, L, h1, h2, h3⟩ := hθ₁D i
    refine exists_int_near (hα i).isEmbedding.continuous (hα i).isEmbedding.injective (hα0 i) hθ hN
      (hab.base _ (.inl ⟨i, rfl⟩)) (L := L - θ₂ (α i 1)) ?_ h2 h3
    refine (h1.sub (tendsto_of_continuousOn hNc hθ₂ (hα0 i 1) ?_)).congr fun p => by ring
    rw [(unitNormal_eq_iff (.inr rfl)).2 (hFα.zero i)]
    norm_num
  have hu (j) : ∃ u : ℤ, ∀ᶠ τ in 𝓝[≠] (0 : ℝ), θ₁ (β j (Circle.exp τ)) -
      θ₂ (β j (Circle.exp τ)) - u ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
    obtain ⟨D, L, h1, h2, h3⟩ := hθ₂D j
    refine exists_int_near (hβ j).isEmbedding.continuous (hβ j).isEmbedding.injective (hβ0 j) hθ hN
      (hab.base _ (.inr ⟨j, rfl⟩)) (L := θ₁ (β j 1) - L) ?_ h2 h3
    refine ((tendsto_of_continuousOn hNc hθ₁ (hβ0 j 1) ?_).sub h1).congr fun p => by ring
    rw [(unitNormal_eq_iff (.inl rfl)).2 (hFβ.zero j)]
    norm_num
  choose l hl using hl
  choose u hu using hu
  exact ⟨s, r, l, u, θ₁, θ₂, hθ, fun p hp hp0 => ⟨hθ₁0 p hp hp0, hθ₂0 p hp hp0⟩, hl, hu⟩

end FurtherProofs.KuperbergFramed
