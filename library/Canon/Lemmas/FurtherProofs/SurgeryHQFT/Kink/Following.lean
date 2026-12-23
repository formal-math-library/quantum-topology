/-
Isotopy extension that follows a moving family of curves at all times.
-/
import Canon.Lemmas.IsotopyExtension.ClosedCurves
import Canon.Lemmas.RibbonGraph.Cutoff
import Canon.Lemmas.Tangle.RigidCollar

/-!
# Following a moving family of curves

The isotopy extension with a cut-off is built so that its stages carry the curves at time `0` to
those at the intermediate times, along a change of time.  This is what invariants of normal fields
along the curves, which are continuous in the time, need.

## Main results

* `IsotopyExtension.exists_following_of_cutoff`: isotopy extension that follows the curves.
* `IsotopyExtension.exists_following_of_closedFamily`: the same for closed curves that stand
  still about a closed set.
* `IsotopyExtension.exists_reparam_fixing`: a change of parameters, with a closed set off the
  curves fixed.
-/

open Set Function
open scoped ContDiff NNReal Topology

noncomputable section

namespace IsotopyExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Isotopy extension that follows the curves.**  The stage `u` carries the curves at time `0`
to those at time `τ u`, and is the identity where `lam` vanishes. -/
theorem exists_following_of_cutoff {I : Type*} (D : I → Set ℝ)
    (c : I → ℝ → ℝ → E) (hc : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => c i p.1 p.2))
    (hcompact : ∀ s₀, IsCompact (⋃ i, c i s₀ '' D i))
    (hsep : ∀ s₀ i, ∀ t₁ ∈ D i, ∀ ε > 0, ∃ U ∈ 𝓝 (c i s₀ t₁), ∀ i', ∀ t' ∈ D i',
      c i' s₀ t' ∈ U → ∃ t, |t - t₁| < ε ∧ ∀ s, c i' s t' = c i s t)
    (hreg : ∀ s₀ i, ∀ t₁ ∈ D i, deriv (c i s₀) t₁ ≠ 0)
    {lam : E → ℝ} (hlam : ContDiff ℝ ∞ lam)
    (hfix : ∀ s₀ i, ∀ t ∈ D i, lam (c i s₀ t) ≠ 1 → ∀ s, c i s t = c i s₀ t) :
    ∃ (H : ℝ → E → E) (τ : ℝ → ℝ), IsAmbientIsotopyRel (∅ : Set E) H ∧
      (∀ u x, lam x = 0 → H u x = x) ∧ ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
      ∀ u i, ∀ t ∈ D i, H u (c i 0 t) = c i (τ u) t := by
  let Rel : ℝ → ℝ → Prop := fun s s' => ∃ (H : ℝ → E → E) (τ : ℝ → ℝ),
    IsAmbientIsotopyRel (∅ : Set E) H ∧ (∀ u x, lam x = 0 → H u x = x) ∧ ContDiff ℝ ∞ τ ∧
      τ 0 = s ∧ τ 1 = s' ∧ ∀ u i, ∀ t ∈ D i, H u (c i s t) = c i (τ u) t
  have hsymm : ∀ s s', Rel s s' → Rel s' s := by
    rintro s s' ⟨H, τ, hH, hZ, hτ, h0, h1, hHc⟩
    obtain ⟨⟨K, hK, hl, hr⟩, -⟩ := hH.2.2 1
    have hKZ : ∀ x, lam x = 0 → K x = x := fun x hx => by
      conv_lhs => rw [← hZ 1 x hx]
      exact hl x
    refine ⟨fun u x => H (1 - u) (K x), fun u => τ (1 - u), ⟨?_, fun x => ?_, fun u => ?_⟩,
      fun u x hx => ?_, hτ.comp (contDiff_const.sub contDiff_id), by simpa using h1,
      by simpa using h0, fun u i t ht => ?_⟩
    · exact hH.1.comp ((contDiff_const.sub contDiff_fst).prodMk (hK.comp contDiff_snd))
    · simp only [sub_zero]
      exact hr x
    · obtain ⟨⟨J, hJ, hJl, hJr⟩, -⟩ := hH.2.2 (1 - u)
      refine ⟨⟨H 1 ∘ J, (hH.1.comp (contDiff_prodMk_right 1)).comp hJ, fun x => ?_,
        fun x => ?_⟩, by simp, mapsTo_empty _ _, fun _ _ => notMem_empty _⟩
      · simp only [comp_apply]
        rw [hJl, hr]
      · simp only [comp_apply]
        rw [hl, hJr]
    · simp only [hKZ x hx, hZ _ x hx]
    · have e : K (c i s' t) = c i s t := by
        conv_lhs => rw [← h1, ← hHc 1 i t ht]
        exact hl _
      simp only [e, hHc _ i t ht]
  have htrans : ∀ s s' s'', Rel s s' → Rel s' s'' → Rel s s'' := by
    rintro s s' s'' ⟨H₁, τ₁, hH₁, hZ₁, hτ₁, a₁, b₁, h₁⟩ ⟨H₂, τ₂, hH₂, hZ₂, hτ₂, a₂, b₂, h₂⟩
    let p : ℝ → ℝ := fun u => Real.smoothTransition (2 * u)
    let q : ℝ → ℝ := fun u => Real.smoothTransition (2 * u - 1)
    have hp : ContDiff ℝ ∞ p :=
      Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
    have hq : ContDiff ℝ ∞ q :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    have p0 : p 0 = 0 := by simp [p]
    have p1 : p 1 = 1 := by simp [p, Real.smoothTransition.one_of_one_le]
    have q0 : q 0 = 0 := by simp [q, Real.smoothTransition.zero_of_nonpos]
    have q1 : q 1 = 1 := by norm_num [q, Real.smoothTransition.one]
    have hpq : ∀ u, p u = 1 ∨ q u = 0 := fun u => by
      rcases le_total (1 : ℝ) (2 * u) with h | h
      · exact Or.inl (Real.smoothTransition.one_of_one_le h)
      · exact Or.inr (Real.smoothTransition.zero_of_nonpos (by linarith))
    refine ⟨fun u x => H₂ (q u) (H₁ (p u) x), fun u => τ₁ (p u) + (τ₂ (q u) - s'),
      ⟨?_, fun x => ?_, fun u => ?_⟩, fun u x hx => ?_,
      (hτ₁.comp hp).add ((hτ₂.comp hq).sub contDiff_const), by simp [p0, q0, a₁, a₂],
      by simp [p1, q1, b₁, b₂], fun u i t ht => ?_⟩
    · exact hH₂.1.comp ((hq.comp contDiff_fst).prodMk
        (hH₁.1.comp ((hp.comp contDiff_fst).prodMk contDiff_snd)))
    · simp only [p0, q0, hH₁.2.1, hH₂.2.1]
    · obtain ⟨⟨J₁, hJ₁, l₁, r₁⟩, -⟩ := hH₁.2.2 (p u)
      obtain ⟨⟨J₂, hJ₂, l₂, r₂⟩, -⟩ := hH₂.2.2 (q u)
      refine ⟨⟨J₁ ∘ J₂, hJ₁.comp hJ₂, fun x => ?_, fun x => ?_⟩, by simp, mapsTo_empty _ _,
        fun _ _ => notMem_empty _⟩
      · simp only [comp_apply]
        rw [l₂, l₁]
      · simp only [comp_apply]
        rw [r₁, r₂]
    · simp only [hZ₁ _ x hx, hZ₂ _ x hx]
    · simp only [h₁ _ i t ht]
      rcases hpq u with h | h
      · rw [h, b₁, h₂ _ i t ht]
        congr 2
        ring
      · rw [h, hH₂.2.1, a₂, sub_self, add_zero]
  have hlocal : ∀ s₀, ∃ δ > 0, ∀ s', |s' - s₀| < δ → Rel s₀ s' := by
    intro s₀
    obtain ⟨g₀, hg₀, hg₀0, -, hg₀c, R, hR⟩ :=
      exists_displacement_field (∅ : Set E) D c s₀ hc (hcompact s₀) (hsep s₀)
        (fun i t₁ ht₁ => Or.inl ⟨hreg s₀ i t₁ ht₁, by simp⟩)
    let g : ℝ × E → E := fun p => lam p.2 • g₀ p
    have hg : ContDiff ℝ ∞ g := (hlam.comp contDiff_snd).smul hg₀
    have hg0 : ∀ x, g (s₀, x) = 0 := fun x => by simp only [g, hg₀0, smul_zero]
    have hgR : ∀ s x, R ≤ ‖x‖ → g (s, x) = 0 := fun s x hx => by
      simp only [g, hR s x hx, smul_zero]
    have hgc : ∀ s i, ∀ t ∈ D i, g (s, c i s₀ t) = c i s t - c i s₀ t := by
      intro s i t ht
      simp only [g, hg₀c s i t ht]
      by_cases h1 : lam (c i s₀ t) = 1
      · rw [h1, one_smul]
      · rw [hfix s₀ i t ht h1 s, sub_self, smul_zero]
    obtain ⟨δ, hδ, hsmall⟩ :=
      exists_forall_nnnorm_fderiv_le hg hg0 hgR (η := 1 / 2) (by norm_num)
    refine ⟨δ, hδ, fun s' hs' => ?_⟩
    let τ : ℝ → ℝ := fun u => s₀ + Real.smoothTransition u * (s' - s₀)
    have hτ : ContDiff ℝ ∞ τ :=
      contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
    have hτ0 : τ 0 = s₀ := by simp [τ]
    have hτδ : ∀ u, |τ u - s₀| < δ := fun u => by
      rw [show τ u - s₀ = Real.smoothTransition u * (s' - s₀) by simp [τ], abs_mul,
        abs_of_nonneg (Real.smoothTransition.nonneg u)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one u)).trans_lt hs'
    refine ⟨fun u x => x + g (τ u, x), τ, isAmbientIsotopyRel_id_add isClosed_empty hg hτ
      (fun x => by rw [hτ0]; exact hg0 x) (fun s x hx => by simp at hx)
      (fun u x => hsmall (τ u) (hτδ u) x), fun u x hx => by simp [g, hx], hτ, hτ0,
      by simp [τ], fun u i t ht => ?_⟩
    simp only
    rw [hgc _ i t ht]
    abel
  have hrefl : Rel 0 0 := ⟨_, fun _ => 0, IsAmbientIsotopyRel.refl ∅, fun _ _ _ => rfl,
    contDiff_const, rfl, rfl, fun _ _ _ _ => rfl⟩
  have hopen : IsOpen {s | Rel 0 s} := by
    rw [Metric.isOpen_iff]
    intro s₀ hs₀
    obtain ⟨δ, hδ, hloc⟩ := hlocal s₀
    exact ⟨δ, hδ, fun s' hs' => htrans 0 s₀ s' hs₀ (hloc s' (by simpa [Real.dist_eq] using hs'))⟩
  have hclosed : IsClosed {s | Rel 0 s} := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro s₀ hs₀
    obtain ⟨δ, hδ, hloc⟩ := hlocal s₀
    exact ⟨δ, hδ, fun s' hs' hcon =>
      hs₀ (htrans 0 s' s₀ hcon (hsymm s₀ s' (hloc s' (by simpa [Real.dist_eq] using hs'))))⟩
  have h1 : (1 : ℝ) ∈ {s | Rel 0 s} := by
    rw [IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hrefl⟩]
    exact mem_univ _
  exact h1

/-- **Following closed curves.**  Closed curves that stand still in an open set `U` are followed
by an isotopy that fixes a closed subset `K` of `U`. -/
theorem exists_following_of_closedFamily {ι : Type*} [Finite ι] {K U : Set E} (hK : IsClosed K)
    (hU : IsOpen U) (hKU : K ⊆ U) {g : ι → ℝ → ℝ → E}
    (hg : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => g i x.1 x.2)
    (hper : ∀ i u, Periodic (g i u) (2 * Real.pi))
    (hinj : ∀ u i j s t, g i u s = g j u t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hder : ∀ i u t, deriv (g i u) t ≠ 0)
    (hstill : ∀ i u t, g i u t ∈ U → ∀ s, g i s t = g i u t) :
    ∃ (ψ : ℝ → E → E) (τ : ℝ → ℝ), IsAmbientIsotopyRel ∅ ψ ∧ (∀ u, EqOn (ψ u) id K) ∧
      ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧ ∀ u i t, ψ u (g i 0 t) = g i (τ u) t := by
  have hc : ∀ i u, Continuous (g i u) := fun i u =>
    ((hg i).comp (contDiff_const.prodMk contDiff_id)).continuous
  obtain ⟨χ, hχ, -, hχK, hχU⟩ := _root_.exists_contDiff_one_nhds_of_subset_interior hK
    (t := U) (by rwa [hU.interior_eq])
  obtain ⟨ψ, τ, hψ, hψK, hτ, hτ0, hτ1, hψ1⟩ := exists_following_of_cutoff
    (fun _ : ι => univ) g hg
    (fun u => isCompact_iUnion fun i => by
      rw [image_univ]
      exact (hper i u).compact_of_continuous Real.two_pi_pos.ne' (hc i u))
    (fun u i t₁ _ ε hε => by
      obtain ⟨V, hV, h⟩ := exists_nhds_forall_eq_add_period Real.two_pi_pos
        (fun j => hc j u) (fun j => hper j u) (hinj u) i t₁ hε
      refine ⟨V, hV, fun j t' _ ht' => ?_⟩
      obtain ⟨rfl, k, hk⟩ := h j t' ht'
      exact ⟨t' - k * (2 * Real.pi), hk, fun u' => ((hper j u').sub_int_mul_eq k).symm⟩)
    (fun u i t _ => hder i u t) (contDiff_const.sub hχ) fun u i t _ h => hstill i u t (by
      by_contra hn
      exact h (by rw [hχU _ hn, sub_zero]))
  exact ⟨ψ, τ, hψ, fun u x hx => hψK u x (by rw [hχK.self_of_nhdsSet _ hx, sub_self]), hτ,
    hτ0, hτ1, fun u i t => hψ1 u i t (mem_univ t)⟩

/-- **A change of parameters, fixing a closed set.**  For increasing changes of parameters
`φ c` of closed curves that miss a closed set `C`, an isotopy that fixes `C` pointwise carries
`γ c (φ c t)` to `γ c t`. -/
theorem exists_reparam_fixing {ι : Type*} [Finite ι] {C : Set E} (hC : IsClosed C)
    {γ : ι → ℝ → E} (hγ : ∀ c, ContDiff ℝ ∞ (γ c)) (hper : ∀ c, Periodic (γ c) (2 * Real.pi))
    (hinj : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hder : ∀ c t, deriv (γ c) t ≠ 0) (hoff : ∀ c t, γ c t ∉ C) {φ : ι → ℝ → ℝ}
    (hφs : ∀ c, ContDiff ℝ ∞ (φ c)) (hφd : ∀ c t, 0 < deriv (φ c) t)
    (hφp : ∀ c t, φ c (t + 2 * Real.pi) = φ c t + 2 * Real.pi) :
    ∃ ψ : ℝ → E → E, IsAmbientIsotopyRel ∅ ψ ∧ (∀ x ∈ C, ψ 1 x = x) ∧
      ∀ c t, ψ 1 (γ c (φ c t)) = γ c t := by
  let st : ℝ → ℝ := Real.smoothTransition
  let ρ : ι → ℝ → ℝ → ℝ := fun c u t => st u * t + (1 - st u) * φ c t
  have hst : ContDiff ℝ ∞ fun x : ℝ × ℝ => st x.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hρ : ∀ c, ContDiff ℝ ∞ fun x : ℝ × ℝ => ρ c x.1 x.2 := fun c =>
    (hst.mul contDiff_snd).add ((contDiff_const.sub hst).mul ((hφs c).comp contDiff_snd))
  have hρd : ∀ c u t, HasDerivAt (ρ c u) (st u + (1 - st u) * deriv (φ c) t) t := fun c u t =>
    (((hasDerivAt_id' t).const_mul _).add
      ((((hφs c).differentiable (by simp)) t).hasDerivAt.const_mul _)).congr_deriv (by ring)
  have hpos : ∀ c u t, 0 < st u + (1 - st u) * deriv (φ c) t := fun c u t => by
    rcases (Real.smoothTransition.nonneg u).eq_or_lt with h | h
    · simp only [st, ← h]
      linarith [hφd c t]
    · nlinarith [hφd c t, Real.smoothTransition.le_one u]
  have hρp : ∀ c u, Periodic (fun t => ρ c u t - t) (2 * Real.pi) := fun c u t => by
    simp only [ρ, hφp]
    ring
  obtain ⟨ψ, τ, hψ, hψC, -, -, hτ1, hψ1⟩ := exists_following_of_closedFamily hC
    (U := (⋃ c, range (γ c))ᶜ)
    (isClosed_iUnion_of_finite fun c => ((hper c).compact_of_continuous Real.two_pi_pos.ne'
      (hγ c).continuous).isClosed).isOpen_compl
    (fun x hx h => by
      obtain ⟨c, t, rfl⟩ := mem_iUnion.1 h
      exact hoff c t hx)
    (g := fun c u t => γ c (ρ c u t)) (fun c => (hγ c).comp (hρ c))
    (fun c u t => by
      have e : ρ c u (t + 2 * Real.pi) = ρ c u t + 2 * Real.pi := by
        simp only [ρ, hφp]
        ring
      simp only [e, hper c _])
    (fun u i j s t e => by
      obtain ⟨rfl, k, hk⟩ := hinj i j _ _ e
      have h := (hρp i u).int_mul k t
      refine ⟨rfl, k, ?_⟩
      linarith [(strictMono_of_deriv_pos fun t => by
        rw [(hρd i u t).deriv]
        exact hpos i u t).injective
          (show ρ i u s = ρ i u (t + k * (2 * Real.pi)) by linarith)])
    (fun c u t => by
      have h := (((hγ c).differentiable (by simp)) (ρ c u t)).hasDerivAt.scomp t (hρd c u t)
      show deriv (γ c ∘ ρ c u) t ≠ 0
      rw [h.deriv]
      exact smul_ne_zero (hpos c u t).ne' (hder c _))
    fun c u t h => absurd (mem_iUnion_of_mem c (mem_range_self (ρ c u t))) h
  exact ⟨ψ, hψ, fun x hx => hψC 1 hx, fun c t => by
    simpa [hτ1, ρ, st] using hψ1 1 c t⟩

end IsotopyExtension

end
