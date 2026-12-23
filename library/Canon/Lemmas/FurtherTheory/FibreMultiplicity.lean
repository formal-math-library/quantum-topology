/-
The multiplicity of a fibre of a Seifert fibration.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Manifold3.SeifertFibred

/-!
# The multiplicity of a fibre

Two fibred solid tori around one fibre have the same multiplicity: a fibre near the core winds
around it as often as the multiplicity of either of them says.
-/

open Set Metric
open scoped Topology unitInterval

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- An element of the circle is determined by two of its powers with coprime exponents. -/
theorem eq_of_zpow_eq {p q : ℤ} (h : IsCoprime p q) {θ η : Circle} (hp : θ ^ p = η ^ p)
    (hq : θ ^ q = η ^ q) : θ = η := by
  obtain ⟨a, b, hab⟩ := h
  have h1 : ∀ ζ : Circle, ζ = (ζ ^ p) ^ a * (ζ ^ q) ^ b := fun ζ => by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm p, mul_comm q, hab, zpow_one]
  rw [h1 θ, h1 η, hp, hq]

/-- Fibred solid tori of the types `(p, α)` and `(p', α')` with one core have `α = α'`. -/
theorem multiplicity_unique {T T' : closedBall (0 : ℂ) 1 × Circle → M} {p p' : ℤ} {α α' : ℕ}
    (hT : Topology.IsClosedEmbedding T) (hT' : Topology.IsClosedEmbedding T')
    (hp : IsCoprime p (α : ℤ)) (hp' : IsCoprime p' (α' : ℤ))
    (hc : Setoid.comap T S.fibres = fibredSolidTorus p (α : ℤ))
    (hc' : Setoid.comap T' S.fibres = fibredSolidTorus p' (α' : ℤ))
    (hn : range T' ∈ 𝓝ˢ (T' '' {x | (x.1 : ℂ) = 0}))
    (hcore : T '' {x | (x.1 : ℂ) = 0} = T' '' {x | (x.1 : ℂ) = 0}) : α = α' := by
  have hcz : ∀ n : ℤ, Continuous fun θ : Circle => ((θ ^ n : Circle) : ℂ) := fun n =>
    continuous_subtype_val.comp (continuous_zpow (G := Circle) n)
  -- the fibres of the first torus over a radius, the core counted `α` times
  let G : unitInterval × Circle → closedBall (0 : ℂ) 1 × Circle := fun x =>
    (⟨((x.1 : ℝ) : ℂ) * (x.2 ^ p : Circle), by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg x.1.2.1]
      exact x.1.2.2⟩, x.2 ^ (α : ℤ))
  have hG : Continuous G := Continuous.prodMk (Continuous.subtype_mk
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      ((hcz p).comp continuous_snd)) _)
    ((continuous_zpow (α : ℤ)).comp continuous_snd)
  let γ : C(unitInterval × Circle, M) := ⟨fun x => T (G x), hT.continuous.comp hG⟩
  have hk : ∀ w : Circle, T (⟨0, mem_closedBall_self zero_le_one⟩, w) ∈
      T' '' {x | (x.1 : ℂ) = 0} := fun w => hcore ▸ ⟨_, rfl, rfl⟩
  have hγ0 : ∀ θ, γ (0, θ) = T (⟨0, mem_closedBall_self zero_le_one⟩, θ ^ (α : ℤ)) := fun θ => by
    simp [γ, G]
  have hev : ∀ θ : Circle, ∀ᶠ q : unitInterval × Circle in 𝓝 (0, θ),
      γ q ∈ interior (range T') := fun θ => by
    have hmem : γ (0, θ) ∈ interior (range T') :=
      subset_interior_iff_mem_nhdsSet.mpr hn (by rw [hγ0]; exact hk _)
    exact γ.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hmem)
  obtain ⟨ε, hε, hεmem⟩ := Metric.eventually_nhds_iff.mp
    (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : unitInterval))
      (P := fun r θ => γ (r, θ) ∈ interior (range T')) fun θ _ => hev θ)
  let δ : unitInterval := ⟨min (ε / 2) 1, by positivity, min_le_right _ _⟩
  have hδ : 0 < (δ : ℝ) := lt_min (half_pos hε) one_pos
  have hin : ∀ (t : unitInterval) (θ : Circle), γ (t * δ, θ) ∈ range T' := fun t θ =>
    interior_subset (hεmem (by
      have h1 : (δ : ℝ) ≤ ε / 2 := min_le_left _ _
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [Set.Icc.coe_mul, Set.Icc.coe_zero, sub_zero]
      rw [abs_of_nonneg (mul_nonneg t.2.1 hδ.le)]
      nlinarith [t.2.1, t.2.2]) θ (mem_univ θ))
  let e := hT'.isEmbedding.toHomeomorph
  have he : ∀ y : range T', T' (e.symm y) = y := fun y => by
    conv_rhs => rw [← e.apply_symm_apply y]
    rfl
  let g : C(range T', Circle) := ⟨fun y => (e.symm y).2, e.symm.continuous.snd⟩
  let H : C(unitInterval × Circle, Circle) :=
    g.comp ⟨fun x => ⟨γ (x.1 * δ, x.2), hin x.1 x.2⟩, by fun_prop⟩
  let h0 : C(Circle, Circle) := H.comp ⟨fun θ => ((0 : unitInterval), θ), by fun_prop⟩
  let h1 : C(Circle, Circle) := H.comp ⟨fun θ => ((1 : unitInterval), θ), by fun_prop⟩
  have hhom : h0.Homotopic h1 :=
    ⟨{ toContinuousMap := H, map_zero_left := fun θ => rfl, map_one_left := fun θ => rfl }⟩
  -- the core seen in the second torus
  have hkr : ∀ w, T (⟨0, mem_closedBall_self zero_le_one⟩, w) ∈ range T' := fun w =>
    image_subset_range _ _ (hk w)
  let k : C(Circle, Circle) :=
    g.comp ⟨fun w => ⟨T (⟨0, mem_closedBall_self zero_le_one⟩, w), hkr w⟩,
      (hT.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hk1 : ∀ w, ((e.symm ⟨_, hkr w⟩).1 : ℂ) = 0 := fun w => by
    obtain ⟨x, hx, hx'⟩ := hk w
    rw [show e.symm ⟨_, hkr w⟩ = x from hT'.injective ((he _).trans hx'.symm)]
    exact hx
  have hki : Function.Injective k := fun w w' h => by
    have h2 : e.symm ⟨_, hkr w⟩ = e.symm ⟨_, hkr w'⟩ :=
      Prod.ext (Subtype.ext ((hk1 w).trans (hk1 w').symm)) h
    exact congrArg Prod.snd (hT.injective (congrArg Subtype.val (e.symm.injective h2)))
  have hd0 : Circle.degree h0 = Circle.degree k * α := by
    rw [← Circle.degree_zpow (α : ℤ), ← Circle.degree_comp]
    congr 1
    refine ContinuousMap.ext fun θ => ?_
    show (e.symm _).2 = (e.symm _).2
    congr 2
    exact Subtype.ext ((congrArg (fun t => γ (t, θ)) (zero_mul δ)).trans (hγ0 θ))
  -- a nearby fibre seen in the second torus
  let x₀ := e.symm ⟨γ (1 * δ, 1), hin 1 1⟩
  have hx₀ : (x₀.1 : ℂ) ≠ 0 := fun h => by
    have h2 : γ (1 * δ, 1) ∈ T '' {x | (x.1 : ℂ) = 0} := hcore ▸ ⟨x₀, h, he _⟩
    obtain ⟨y, hy, hy'⟩ := h2
    have h3 : ((G (1 * δ, 1)).1 : ℂ) = 0 := hT.injective hy' ▸ hy
    simp only [G, one_mul, one_zpow, Circle.coe_one, mul_one] at h3
    exact hδ.ne' (Complex.ofReal_eq_zero.1 h3)
  let E : Circle → closedBall (0 : ℂ) 1 × Circle := fun η =>
    (⟨(η ^ p' : Circle) * (x₀.1 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.mp x₀.1.2⟩, η ^ (α' : ℤ) * x₀.2)
  have hE : Continuous E := Continuous.prodMk (Continuous.subtype_mk
    ((hcz p').mul continuous_const) _)
    ((continuous_zpow (α' : ℤ)).mul continuous_const)
  have hEi : Function.Injective E := fun η η' h => by
    refine eq_of_zpow_eq hp' (Circle.ext (mul_right_cancel₀ hx₀ ?_))
      (mul_right_cancel (congrArg Prod.snd h))
    exact congrArg (fun x => (x.1 : ℂ)) h
  have hmem : ∀ θ, e.symm ⟨γ (1 * δ, θ), hin 1 θ⟩ ∈ range E := fun θ => by
    have h2 : Setoid.comap T S.fibres (G (1 * δ, 1)) (G (1 * δ, θ)) := by
      rw [hc]
      exact ⟨θ, by simp [G, mul_comm], by simp [G]⟩
    have h3 : Setoid.comap T' S.fibres x₀ (e.symm ⟨γ (1 * δ, θ), hin 1 θ⟩) := by
      show S.fibres (T' _) (T' _)
      rw [he, he]
      exact h2
    rw [hc'] at h3
    obtain ⟨η, h4, h5⟩ := h3
    exact ⟨η, Prod.ext (Subtype.ext h4.symm) h5.symm⟩
  let eE := (hE.isClosedEmbedding hEi).isEmbedding.toHomeomorph
  let s : C(Circle, Circle) :=
    ⟨fun θ => eE.symm ⟨e.symm ⟨γ (1 * δ, θ), hin 1 θ⟩, hmem θ⟩, by fun_prop⟩
  have hs : ∀ θ, E (s θ) = e.symm ⟨γ (1 * δ, θ), hin 1 θ⟩ := fun θ => by
    have h2 := eE.apply_symm_apply ⟨e.symm ⟨γ (1 * δ, θ), hin 1 θ⟩, hmem θ⟩
    exact congrArg Subtype.val h2
  have hsi : Function.Injective s := fun θ θ' h => by
    have h2 : G (1 * δ, θ) = G (1 * δ, θ') := hT.injective (congrArg Subtype.val
      (e.symm.injective ((hs θ).symm.trans ((congrArg E h).trans (hs θ')))))
    refine eq_of_zpow_eq hp (Circle.ext ?_) (congrArg Prod.snd h2)
    have h3 : ((δ : ℝ) : ℂ) * (θ ^ p : Circle) = ((δ : ℝ) : ℂ) * (θ' ^ p : Circle) := by
      simpa [G] using congrArg (fun x => (x.1 : ℂ)) h2
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hδ.ne') h3
  have hd1 : Circle.degree h1 = α' * Circle.degree s := by
    have h2 := Circle.degree_zpow_mul_zpow s (ContinuousMap.const Circle x₀.2) α' 1
    rw [Circle.degree_const, mul_zero, add_zero] at h2
    rw [← h2]
    congr 1
    refine ContinuousMap.ext fun θ => ?_
    show (e.symm ⟨γ (1 * δ, θ), hin 1 θ⟩).2 = _
    rw [← hs θ]
    simp [E]
  have hd := (hd0.symm.trans (Circle.degree_eq_of_homotopic hhom)).trans hd1
  rcases Circle.degree_eq_one_or_neg_one_of_injective k hki with h2 | h2 <;>
    rcases Circle.degree_eq_one_or_neg_one_of_injective s hsi with h3 | h3 <;>
      rw [h2, h3] at hd <;> omega

end Manifold3.SeifertFibration
