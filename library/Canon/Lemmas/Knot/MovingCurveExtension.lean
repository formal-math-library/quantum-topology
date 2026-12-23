/-
Smooth isotopy extension for a moving system of closed curves, with the time of the motion kept.
-/
import Canon.Lemmas.Knot.SmoothIsotopyExtension

/-!
# Isotopy extension relative to the ends of a motion

A system of closed curves of a finite-dimensional space that moves in time sweeps out a surface
in the space times the line.  A smooth deformation of such a motion, which does not change it
before some positive time and after some time less than `1`, is realised by diffeomorphisms of
the space times the line that keep every time and are the identity at the times outside `(0, 1)`.

The proof is that of `Knot.exists_diffeomorph_family_of_curveFamily`, with the fixed system of
curves replaced by a system that depends on a parameter.

## Main results

* `Knot.exists_contDiff_extension_moving`: a smooth family of functions on moving curves extends
  smoothly to the ambient space.
* `Knot.exists_diffeomorph_family_timePreserving`: isotopy extension relative to the ends of the
  motion.
-/

open Set Function Topology
open scoped ContDiff Manifold NNReal

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Finite ι] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]

omit [NormedSpace ℝ E] [NormedSpace ℝ P] [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
/-- The set of pairs (parameter, point of the curves at this parameter) of a continuously moving
finite system of periodic curves is closed. -/
theorem isClosed_moving_range {γ : P → ι → ℝ → E}
    (hγ : ∀ i, Continuous fun q : P × ℝ => γ q.1 i q.2)
    (hper : ∀ u i, Periodic (γ u i) (2 * Real.pi)) :
    IsClosed {z : P × E | ∃ i s, γ z.1 i s = z.2} := by
  let A : ι → Set (P × E) := fun i =>
    Prod.snd '' {y : Icc (0 : ℝ) (2 * Real.pi) × (P × E) | γ y.2.1 i y.1 = y.2.2}
  have hA : ∀ i, IsClosed (A i) := by
    intro i
    refine isClosedMap_snd_of_compactSpace _ (isClosed_eq ?_ (by fun_prop))
    exact (hγ i).comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))
  have heq : {z : P × E | ∃ i s, γ z.1 i s = z.2} = ⋃ i, A i := by
    ext z
    constructor
    · rintro ⟨i, s, hs⟩
      have hpi : 0 < 2 * Real.pi := by positivity
      obtain ⟨s', hs', hss'⟩ := (hper z.1 i).exists_mem_Ico hpi s 0
      refine mem_iUnion.2 ⟨i, (⟨s', hs'.1, sub_nonpos.1 (sub_le_iff_le_add.2 hs'.2.le)⟩, z), ?_,
          rfl⟩
      show γ z.1 i s' = z.2
      rw [← hss', hs]
    · intro hz
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz
      exact ⟨i, y.1, hy⟩
  rw [heq]
  exact isClosed_iUnion_of_finite hA

/-- **Local parameter of a moving system of closed curves.** Near every pair (parameter, point
of the curves at that parameter) a smooth real function recovers the parameter on the curve:
a nearby point lies on the curves of a nearby parameter on one component only, at the value of
the function modulo the period. -/
theorem exists_local_parameter_moving {γ : P → ι → ℝ → E}
    (hγ : ∀ i, ContDiff ℝ ∞ fun q : P × ℝ => γ q.1 i q.2)
    (hper : ∀ u i, Periodic (γ u i) (2 * Real.pi)) (hderiv : ∀ u i t, deriv (γ u i) t ≠ 0)
    (hinj : ∀ u i j s t, γ u i s = γ u j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (p₀ : P) (i₀ : ι) (s₀ : ℝ) :
    ∃ U : Set (P × E), IsOpen U ∧ (p₀, γ p₀ i₀ s₀) ∈ U ∧ ∃ θ : P × E → ℝ, ContDiffOn ℝ ∞ θ U ∧
      ∀ z ∈ U, ∀ i s, γ z.1 i s = z.2 → i = i₀ ∧ ∃ k : ℤ, θ z - s = k * (2 * Real.pi) := by
  classical
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let g : P × ℝ → P × E := fun q => (q.1, γ q.1 i₀ q.2)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk (hγ i₀)
  -- the derivative of `g` is injective
  have hgd : Injective (fderiv ℝ g (p₀, s₀)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, x⟩ hux
    have hd : HasFDerivAt (fun q : P × ℝ => γ q.1 i₀ q.2)
        (fderiv ℝ (fun q : P × ℝ => γ q.1 i₀ q.2) (p₀, s₀)) (p₀, s₀) :=
      ((hγ i₀).differentiable (by simp)).differentiableAt.hasFDerivAt
    have hgf : HasFDerivAt g ((ContinuousLinearMap.fst ℝ P ℝ).prod
        (fderiv ℝ (fun q : P × ℝ => γ q.1 i₀ q.2) (p₀, s₀))) (p₀, s₀) :=
      hasFDerivAt_fst.prodMk hd
    rw [hgf.fderiv] at hux
    obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ hux
    have hu : u = 0 := h1
    subst hu
    have h3 : HasDerivAt (γ p₀ i₀)
        (fderiv ℝ (fun q : P × ℝ => γ q.1 i₀ q.2) (p₀, s₀) (0, 1)) s₀ :=
      hd.comp_hasDerivAt (f := fun s : ℝ => (p₀, s)) s₀
        ((hasDerivAt_const s₀ p₀).prodMk (hasDerivAt_id' s₀))
    have h4 : ((0 : P), x) = x • ((0 : P), (1 : ℝ)) := by simp
    have h2' : fderiv ℝ (fun q : P × ℝ => γ q.1 i₀ q.2) (p₀, s₀) (0, x) = 0 := h2
    rw [h4, map_smul, ← h3.deriv] at h2'
    rw [(smul_eq_zero.1 h2').resolve_right (hderiv p₀ i₀ s₀)]
    rfl
  obtain ⟨q, hq, L, Θ, V, hVo, hsV, -, hΘ, -, hV⟩ :=
    Manifold.exists_straightening (n := ∞) (by simp) isOpen_univ (mem_univ (p₀, s₀))
      hg.contDiffOn hgd
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hVo (p₀, s₀) hsV
  -- the parameters away from `s₀`, and the pairs they reach
  let K : ι → Set ℝ := fun i =>
    Icc (s₀ - Real.pi) (s₀ + Real.pi) \ (if i = i₀ then Metric.ball s₀ ε else ∅)
  have hK : ∀ i, IsCompact (K i) := fun i => by
    refine isCompact_Icc.diff ?_
    split_ifs
    · exact Metric.isOpen_ball
    · exact isOpen_empty
  let A : Set (P × E) :=
    ⋃ i, (fun q : P × ℝ => (q.1, γ q.1 i q.2)) '' (Metric.closedBall p₀ ε ×ˢ K i)
  have hA : IsClosed A :=
    (isCompact_iUnion fun i => ((isCompact_closedBall p₀ ε).prod (hK i)).image
      (continuous_fst.prodMk (hγ i).continuous)).isClosed
  have hx₁ : (p₀, γ p₀ i₀ s₀) ∉ A := by
    simp only [A, mem_iUnion, mem_image, not_exists, not_and, Prod.mk.injEq]
    rintro i ⟨p, s⟩ ⟨-, hs⟩ rfl h
    obtain ⟨rfl, k, hk⟩ := hinj p i i₀ s s₀ h
    have hs1 : s ∈ Icc (s₀ - Real.pi) (s₀ + Real.pi) := hs.1
    have hs2 : s ∉ Metric.ball s₀ ε := by simpa [K] using hs.2
    have hk0 : k = 0 := by
      have h1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
        rw [← hk]; linarith [hs1.2]
      have h2 : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by
        rw [← hk]; linarith [hs1.1]
      have h3 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h1 (by positivity)
      have h4 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right h2 (by positivity)
      have h3' : k < 1 := by exact_mod_cast h3
      have h4' : -1 < k := by exact_mod_cast h4
      omega
    rw [hk0] at hk
    have hss : s = s₀ := by simpa [sub_eq_zero] using hk
    exact hs2 (by simp [hss, hε])
  refine ⟨Θ.source ∩ Aᶜ ∩ Prod.fst ⁻¹' Metric.ball p₀ ε,
    (Θ.open_source.inter hA.isOpen_compl).inter (Metric.isOpen_ball.preimage continuous_fst),
    ⟨⟨(hV _ hsV).1, hx₁⟩, Metric.mem_ball_self hε⟩, fun z => (L.symm (Θ z)).1.2, ?_, ?_⟩
  · exact (contDiff_snd.comp contDiff_fst).comp_contDiffOn
      (L.symm.contDiff.comp_contDiffOn
        (hΘ.mono (inter_subset_left.trans inter_subset_left)))
  · intro z hz i s hs
    set s' : ℝ := toIcoMod h2pi (s₀ - Real.pi) s with hs'
    have hs'mem : s' ∈ Ico (s₀ - Real.pi) (s₀ - Real.pi + 2 * Real.pi) :=
      toIcoMod_mem_Ico h2pi _ _
    have hs'eq : s' = s - toIcoDiv h2pi (s₀ - Real.pi) s • (2 * Real.pi) := rfl
    have hγs' : γ z.1 i s' = z.2 := by
      rw [hs'eq, (hper z.1 i).sub_zsmul_eq]
      exact hs
    have hnotK : s' ∉ K i := by
      intro hmem
      refine hz.1.2 (mem_iUnion.mpr ⟨i, (z.1, s'), ⟨Metric.ball_subset_closedBall hz.2, hmem⟩, ?_⟩)
      show (z.1, γ z.1 i s') = z
      rw [hγs']
    have hIcc : s' ∈ Icc (s₀ - Real.pi) (s₀ + Real.pi) :=
      ⟨hs'mem.1, by linarith [hs'mem.2]⟩
    have hi : i = i₀ := by
      by_contra hne
      exact hnotK ⟨hIcc, by simp [hne]⟩
    subst hi
    have hball : s' ∈ Metric.ball s₀ ε := by
      by_contra hnb
      exact hnotK ⟨hIcc, by simpa using hnb⟩
    have hmemV : (z.1, s') ∈ V := by
      refine hεV ?_
      rw [← ball_prod_same]
      exact ⟨hz.2, hball⟩
    have hgz : g (z.1, s') = z := by
      show (z.1, γ z.1 i s') = z
      rw [hγs']
    have hθ : (L.symm (Θ z)).1.2 = s' := by
      rw [← hgz, (hV _ hmemV).2]
      simp
    refine ⟨rfl, -toIcoDiv h2pi (s₀ - Real.pi) s, ?_⟩
    simp only [hθ, hs'eq, zsmul_eq_mul]
    push_cast
    ring

/-- **Smooth extension off a moving system of closed curves.** Every smooth family of periodic
functions on a smoothly moving system of closed curves is the restriction of one smooth map of
parameter and ambient point. -/
theorem exists_contDiff_extension_moving {γ : P → ι → ℝ → E}
    (hγ : ∀ i, ContDiff ℝ ∞ fun q : P × ℝ => γ q.1 i q.2)
    (hper : ∀ u i, Periodic (γ u i) (2 * Real.pi)) (hderiv : ∀ u i t, deriv (γ u i) t ≠ 0)
    (hinj : ∀ u i j s t, γ u i s = γ u j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Φ : P → ι → ℝ → V} (hΦ : ∀ i, ContDiff ℝ ∞ fun q : P × ℝ => Φ q.1 i q.2)
    (hΦper : ∀ u i, Periodic (Φ u i) (2 * Real.pi)) :
    ∃ G : P × E → V, ContDiff ℝ ∞ G ∧ ∀ u i s, G (u, γ u i s) = Φ u i s := by
  classical
  let t : P × E → Set V := fun z => {v | ∀ i s, γ z.1 i s = z.2 → v = Φ z.1 i s}
  have ht : ∀ z, Convex ℝ (t z) := by
    intro z v hv w hw a b _ _ hab i s hs
    rw [hv i s hs, hw i s hs, ← add_smul, hab, one_smul]
  have hC := isClosed_moving_range (fun i => (hγ i).continuous) hper
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (I := 𝓘(ℝ, P × E))
    (n := (⊤ : ℕ∞)) ht (by
    intro z
    by_cases hz : ∃ i s, γ z.1 i s = z.2
    · obtain ⟨i₀, s₀, h₀⟩ := hz
      obtain ⟨U, hUo, hU, θ, hθ, hθU⟩ :=
        exists_local_parameter_moving hγ hper hderiv hinj z.1 i₀ s₀
      refine ⟨U, ?_, fun w => Φ w.1 i₀ (θ w), ?_, ?_⟩
      · rw [h₀, Prod.mk.eta] at hU
        exact hUo.mem_nhds hU
      · rw [contMDiffOn_iff_contDiffOn]
        exact (hΦ i₀).comp_contDiffOn (contDiff_fst.contDiffOn.prodMk hθ)
      · intro w hw i s hs
        obtain ⟨rfl, k, hk⟩ := hθU w hw i s hs
        have h1 : θ w = s + k * (2 * Real.pi) := le_antisymm (sub_le_iff_le_add'.1 hk.le)
            (le_sub_iff_add_le'.1 hk.ge)
        change Φ w.1 i (θ w) = Φ w.1 i s
        rw [h1]
        exact (hΦper w.1 i).int_mul k s
    · refine ⟨{w | ∃ i s, γ w.1 i s = w.2}ᶜ, hC.isOpen_compl.mem_nhds hz, fun _ => 0,
        contMDiffOn_const, ?_⟩
      intro w hw i s hs
      exact absurd ⟨i, s, hs⟩ hw)
  exact ⟨g, contMDiff_iff_contDiff.mp g.contMDiff, fun u i s => hg (u, γ u i s) i s rfl⟩

/-- The cut-off of the times: it is `0` at the times outside `(0, 1)` and `1` at the times
between `δ` and `1 - δ`. -/
noncomputable def timeCutoff (δ t : ℝ) : ℝ :=
  Real.smoothTransition (t / δ) * Real.smoothTransition ((1 - t) / δ)

/-- **Isotopy extension relative to the ends of a motion.** Let `F r t` be systems of closed
curves, smooth in the two parameters `r` and `t` and the parameter of the curves, each with
nowhere vanishing velocity, injective modulo the period and pairwise disjoint, and suppose that
at the times `t` before `ε > 0` and after `1 - ε` they do not depend on `r`.  Then the motion at
the stage `a` is carried to the motion at the stage `b` by diffeomorphisms `ψ u` of `E × ℝ`,
smooth in `u`, starting at the identity, keeping every time and fixing every point of time
outside `(0, 1)`. -/
theorem exists_diffeomorph_family_timePreserving {F : ℝ → ℝ → ι → ℝ → E}
    (hF : ∀ i, ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => F q.1.1 q.1.2 i q.2)
    (hper : ∀ r t i, Periodic (F r t i) (2 * Real.pi)) (hderiv : ∀ r t i s, deriv (F r t i) s ≠ 0)
    (hinj : ∀ r t i j s s', F r t i s = F r t j s' → i = j ∧ ∃ k : ℤ, s - s' = k * (2 * Real.pi))
    {ε : ℝ} (hε : 0 < ε) (hend : ∀ r r' t, t < ε ∨ 1 - ε < t → F r t = F r' t) (a b : ℝ) :
    ∃ ψ : ℝ → (E × ℝ) ≃ₘ^∞⟮𝓘(ℝ, E × ℝ), 𝓘(ℝ, E × ℝ)⟯ (E × ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × (E × ℝ) => ψ p.1 p.2) ∧ (∀ x, ψ 0 x = x) ∧
      (∀ u x, (ψ u x).2 = x.2) ∧ (∀ u x, x.2 ≤ 0 ∨ 1 ≤ x.2 → ψ u x = x) ∧
      ∀ t i s, ψ 1 (F a t i s, t) = (F b t i s, t) := by
  classical
  let Rel : ℝ → ℝ → Prop := fun a b =>
    ∃ ψ : ℝ → (E × ℝ) ≃ₘ^∞⟮𝓘(ℝ, E × ℝ), 𝓘(ℝ, E × ℝ)⟯ (E × ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × (E × ℝ) => ψ p.1 p.2) ∧ (∀ x, ψ 0 x = x) ∧
      (∀ u x, (ψ u x).2 = x.2) ∧ (∀ u x, x.2 ≤ 0 ∨ 1 ≤ x.2 → ψ u x = x) ∧
      ∀ t i s, ψ 1 (F a t i s, t) = (F b t i s, t)
  have hrefl : ∀ a, Rel a a := fun a =>
    ⟨fun _ => Diffeomorph.refl 𝓘(ℝ, E × ℝ) (E × ℝ) ∞, contDiff_snd, fun _ => rfl,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have htrans : ∀ a b c, Rel a b → Rel b c → Rel a c := by
    rintro a b c ⟨ψ, hψ, hψ0, hψt, hψfix, hψ1⟩ ⟨ψ', hψ', hψ'0, hψ't, hψ'fix, hψ'1⟩
    refine ⟨fun u => (ψ u).trans (ψ' u), ?_, fun x => ?_, fun u x => ?_, fun u x hx => ?_,
      fun t i s => ?_⟩
    · change ContDiff ℝ ∞ fun p : ℝ × (E × ℝ) => ψ' p.1 (ψ p.1 p.2)
      exact hψ'.comp (contDiff_fst.prodMk hψ)
    · change ψ' 0 (ψ 0 x) = x
      rw [hψ0, hψ'0]
    · change (ψ' u (ψ u x)).2 = x.2
      rw [hψ't, hψt]
    · change ψ' u (ψ u x) = x
      rw [hψfix u x hx, hψ'fix u x hx]
    · change ψ' 1 (ψ 1 (F a t i s, t)) = (F c t i s, t)
      rw [hψ1, hψ'1]
  -- the local step: near every stage the motions are carried to each other
  have hloc : ∀ r₀, ∃ δ > 0, ∀ a b, |a - r₀| < δ → |b - r₀| < δ → Rel a b := by
    intro r₀
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    have hγ : ∀ i, ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => F r₀ q.1.2 i q.2 := fun i =>
      (hF i).comp (((contDiff_const (c := r₀)).prodMk
        (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd)
    obtain ⟨G, hG, hGF⟩ := exists_contDiff_extension_moving (γ := fun u : ℝ × ℝ => F r₀ u.2) hγ
      (fun u => hper r₀ u.2) (fun u => hderiv r₀ u.2) (fun u => hinj r₀ u.2)
      (Φ := fun u : ℝ × ℝ => F u.1 u.2) hF (fun u => hper u.1 u.2)
    -- a ball that holds the curves of the stage `r₀` at all the times of `[0, 1]`
    obtain ⟨R₀, hR₀⟩ := ((isCompact_iUnion fun i : ι =>
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).image
        (f := fun q : ℝ × ℝ => F r₀ q.1 i q.2)
        (((hF i).continuous).comp (f := fun q : ℝ × ℝ => ((r₀, q.1), q.2))
          (by fun_prop)))).isBounded.subset_closedBall (0 : E)
    set R : ℝ := max R₀ 1 with hRdef
    have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
    let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hRpos, lt_add_of_pos_right _ zero_lt_one⟩
    set η : ℝ := min ε (1 / 4) / 2 with hηdef
    have hη : 0 < η := by positivity
    have hηε : η < ε := by
      have := min_le_left ε (1 / 4)
      linarith
    have hη4 : η < 1 / 4 := by
      have := min_le_right ε (1 / 4)
      exact (div_lt_iff₀ zero_lt_two).2 (this.trans_lt (by norm_num))
    let H : ℝ × (E × ℝ) → E × ℝ := fun p =>
      ((timeCutoff η p.2.2 * χ p.2.1) •
        (G ((p.1, p.2.2), p.2.1) - G ((r₀, p.2.2), p.2.1)), 0)
    have hH : ContDiff ℝ ∞ H := by
      refine ContDiff.prodMk (ContDiff.smul ?_ ?_) contDiff_const
      · refine ContDiff.mul ?_ (χ.contDiff.comp (contDiff_fst.comp contDiff_snd))
        exact ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
          (Real.smoothTransition.contDiff.comp (by fun_prop)))
      · exact (hG.comp (by fun_prop)).sub (hG.comp (by fun_prop))
    have hH0 : ∀ x, H (r₀, x) = 0 := fun x => by simp [H]
    have hcut : ∀ t, t ≤ 0 ∨ 1 ≤ t → timeCutoff η t = 0 := by
      rintro t (ht | ht)
      · simp [timeCutoff, Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg ht hη.le)]
      · simp [timeCutoff, Real.smoothTransition.zero_of_nonpos (x := (1 - t) / η)
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hη.le)]
    have hHfix : ∀ u (x : E × ℝ), x.2 ≤ 0 ∨ 1 ≤ x.2 → H (u, x) = 0 := by
      intro u x hx
      simp [H, hcut x.2 hx]
    have hHK : ∀ u x, x ∉ Metric.closedBall (0 : E) (R + 1) ×ˢ Icc (0 : ℝ) 1 → H (u, x) = 0 := by
      intro u x hx
      by_cases hx1 : x.1 ∈ Metric.closedBall (0 : E) (R + 1)
      · have hx2 : ¬ x.2 ∈ Icc (0 : ℝ) 1 := fun h => hx ⟨hx1, h⟩
        rw [mem_Icc, not_and_or] at hx2
        exact hHfix u x (hx2.imp (fun h => (not_le.1 h).le) fun h => (not_le.1 h).le)
      · have h1 : χ x.1 = 0 :=
          χ.zero_of_le_dist (le_of_lt (not_le.mp fun h => hx1 (Metric.mem_closedBall.mpr h)))
        simp [H, h1]
    have hHγ : ∀ u t i s, H (u, (F r₀ t i s, t)) = (F u t i s - F r₀ t i s, 0) := by
      intro u t i s
      have h1 : G ((u, t), F r₀ t i s) = F u t i s := hGF (u, t) i s
      have h2 : G ((r₀, t), F r₀ t i s) = F r₀ t i s := hGF (r₀, t) i s
      simp only [H, h1, h2, Prod.mk.injEq, and_true]
      by_cases ht : η ≤ t ∧ t ≤ 1 - η
      · have hc : timeCutoff η t = 1 := by
          rw [timeCutoff, Real.smoothTransition.one_of_one_le ((one_le_div hη).2 ht.1),
            Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (le_sub_comm.1 ht.2)), one_mul]
        have hmem : F r₀ t i s ∈ Metric.closedBall (0 : E) R := by
          refine Metric.closedBall_subset_closedBall (le_max_left _ _) (hR₀ ?_)
          have hpi : 0 < 2 * Real.pi := by positivity
          obtain ⟨s', hs', hss'⟩ := (hper r₀ t i).exists_mem_Ico hpi s 0
          refine mem_iUnion.2 ⟨i, (t, s'), ⟨⟨by linarith, ht.2.trans (sub_le_self _ hη.le)⟩, hs'.1,
            sub_nonpos.1 (sub_le_iff_le_add.2 hs'.2.le)⟩, ?_⟩
          exact hss'.symm
        rw [hc, χ.one_of_mem_closedBall hmem, mul_one, one_smul]
      · have hend' : t < ε ∨ 1 - ε < t := by
          rw [not_and_or] at ht
          exact ht.imp (fun h => lt_trans (not_le.1 h) hηε) fun h => by
            linarith [not_le.1 h]
        rw [hend u r₀ t hend', sub_self, smul_zero]
    obtain ⟨δ, hδ, hLip⟩ := SmoothPerturbation.exists_forall_lipschitzWith hH
      ((isCompact_closedBall 0 (R + 1)).prod isCompact_Icc) hHK hH0 (c := 1 / 2) (by norm_num)
    have hc : (1 / 2 : ℝ≥0) < 1 := by norm_num
    have hsm : ∀ u, ContDiff ℝ ∞ fun x => H (u, x) := fun u =>
      hH.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨δ, hδ, fun a b ha hb => ?_⟩
    let τ : ℝ → ℝ := fun u => a + (b - a) * Real.smoothTransition u
    have hτ : ∀ u, |τ u - r₀| < δ := by
      intro u
      have h0 := Real.smoothTransition.nonneg u
      have h1 := Real.smoothTransition.le_one u
      rw [abs_lt] at ha hb ⊢
      simp only [τ]
      rcases le_total a b with hab | hab
      · have h2 := mul_nonneg (sub_nonneg.mpr hab) h0
        have h3 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h1)
        constructor <;> nlinarith
      · have h2 := mul_nonneg (sub_nonneg.mpr hab) h0
        have h3 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h1)
        constructor <;> nlinarith
    have hτsm : ContDiff ℝ ∞ τ :=
      contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
    let φ : ∀ u, |u - r₀| < δ → (E × ℝ) ≃ₘ^∞⟮𝓘(ℝ, E × ℝ), 𝓘(ℝ, E × ℝ)⟯ (E × ℝ) := fun u hu =>
      SmoothPerturbation.diffeomorph (fun x => H (u, x)) (hLip u hu) hc (hsm u)
    have hφ : ∀ u hu x, φ u hu x = x + H (u, x) := fun u hu x => rfl
    have hφt : ∀ u hu x, (φ u hu x).2 = x.2 := fun u hu x => by
      rw [hφ u hu]
      exact add_zero _
    have hsymt : ∀ x, ((φ a ha).symm x).2 = x.2 := fun x => by
      conv_rhs => rw [← (φ a ha).apply_symm_apply x]
      exact (hφt a ha _).symm
    have hsymfix : ∀ x : E × ℝ, x.2 ≤ 0 ∨ 1 ≤ x.2 → (φ a ha).symm x = x := by
      intro x hx
      have h1 : φ a ha x = x := by rw [hφ a ha, hHfix a x hx, add_zero]
      nth_rewrite 1 [← h1]
      exact (φ a ha).symm_apply_apply x
    refine ⟨fun u => (φ a ha).symm.trans (φ (τ u) (hτ u)), ?_, fun x => ?_, fun u x => ?_,
      fun u x hx => ?_, fun t i s => ?_⟩
    · have h1 : ContDiff ℝ ∞ (φ a ha).symm := contMDiff_iff_contDiff.mp (φ a ha).symm.contMDiff
      have h2 : ContDiff ℝ ∞ fun p : ℝ × (E × ℝ) => (τ p.1, (φ a ha).symm p.2) :=
        (hτsm.comp contDiff_fst).prodMk (h1.comp contDiff_snd)
      change ContDiff ℝ ∞ fun p : ℝ × (E × ℝ) =>
        (φ a ha).symm p.2 + H (τ p.1, (φ a ha).symm p.2)
      exact (h1.comp contDiff_snd).add (hH.comp h2)
    · have hτ0 : τ 0 = a := by simp [τ, Real.smoothTransition.zero]
      change (φ a ha).symm x + H (τ 0, (φ a ha).symm x) = x
      rw [hτ0, ← hφ a ha]
      exact (φ a ha).apply_symm_apply x
    · change (φ (τ u) (hτ u) ((φ a ha).symm x)).2 = x.2
      rw [hφt _ (hτ u), hsymt]
    · change φ (τ u) (hτ u) ((φ a ha).symm x) = x
      rw [hsymfix x hx, hφ _ (hτ u), hHfix _ x hx, add_zero]
    · have h1 : φ a ha (F r₀ t i s, t) = (F a t i s, t) := by
        rw [hφ a ha, hHγ]
        simp
      have hτ1 : τ 1 = b := by simp [τ, Real.smoothTransition.one]
      change φ (τ 1) (hτ 1) ((φ a ha).symm (F a t i s, t)) = (F b t i s, t)
      rw [← h1, (φ a ha).symm_apply_apply, hφ _ (hτ 1), hHγ, hτ1]
      simp
  have hclopen : IsClopen {b | Rel a b} := by
    constructor
    · rw [← closure_subset_iff_isClosed]
      intro b hb
      obtain ⟨δ, hδ, hl⟩ := hloc b
      obtain ⟨c, hc, hcb⟩ := Metric.mem_closure_iff.mp hb δ hδ
      refine htrans a c b hc (hl c b ?_ (by simpa using hδ))
      rw [← Real.dist_eq, dist_comm]
      exact hcb
    · rw [Metric.isOpen_iff]
      intro b hb
      obtain ⟨δ, hδ, hl⟩ := hloc b
      refine ⟨δ, hδ, fun c hc => htrans a b c hb (hl b c (by simpa using hδ) ?_)⟩
      rw [← Real.dist_eq]
      exact hc
  exact Set.eq_univ_iff_forall.mp (hclopen.eq_univ ⟨a, hrefl a⟩) b

end Knot
