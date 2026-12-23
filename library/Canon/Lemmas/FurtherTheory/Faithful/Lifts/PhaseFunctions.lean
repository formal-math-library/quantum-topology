/-
Lifts to prequantum circle bundles near reducible classes.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.ParallelMap

/-!
# Lifts near reducible classes

Near a reducible class the moduli space is a cone.  This enters only through the properties
`HasPhaseFunctions`: phases along the smooth curves of representations that come from a function
near every irreducible class come from one near every class.  So a map of the moduli space with
local lifts over the irreducible locus has local lifts near every class.

## Main definition

* `FurtherTheory.Faithful.HasPhaseFunctions`: these properties.

## Main results

* `FurtherTheory.Faithful.HasPhaseFunctions.exists_isParallelOn`: local lifts near every class.
* `FurtherTheory.Faithful.HasPhaseFunctions.exists_smul`: two of them differ by a constant.
-/

open FlatConnection Filter QuantumRep.SUn Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- What circle bundles see of the moduli space near its reducible classes.  It is locally
connected; phases along the smooth curves of representations come near every class from a function,
up to constant factors at the irreducible times, if they do so near every irreducible class; and a
continuous function that is constant along these curves at irreducible times is locally constant. -/
structure HasPhaseFunctions (g n : ℕ) (d : ZMod n) : Prop where
  locallyConnectedSpace : LocallyConnectedSpace (SpecialUnitaryModuli g n d)
  exists_function : ∀ (m₀ : SpecialUnitaryModuli g n d), ∀ O ∈ 𝓝 m₀,
    ∀ Ph : (ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)) → (ℝ → Circle) → Prop,
    (∀ γ, IsSmoothCurve γ → (∀ t, Quotient.mk'' (γ t) ∈ O) → ∃ e, Continuous e ∧ Ph γ e) →
    (∀ m ∈ O ∩ irreducibleModuli g n d, ∃ U ∈ 𝓝 m, ∃ G : SpecialUnitaryModuli g n d → Circle,
      ∀ γ e, Ph γ e → ∀ t, Quotient.mk'' (γ t) ∈ U →
        ∀ᶠ s in 𝓝 t, e s / G (Quotient.mk'' (γ s)) = e t / G (Quotient.mk'' (γ t))) →
    ∃ O' ∈ 𝓝 m₀, ∃ G : SpecialUnitaryModuli g n d → Circle, ContinuousOn G O' ∧
      ∀ γ e, Ph γ e → ∀ t,
        ContinuousAt (fun s => (Quotient.mk'' (γ s) : SpecialUnitaryModuli g n d)) t →
        Quotient.mk'' (γ t) ∈ O' ∩ irreducibleModuli g n d →
          ∀ᶠ s in 𝓝 t, e s / G (Quotient.mk'' (γ s)) = e t / G (Quotient.mk'' (γ t))
  eventually_eq : ∀ (m₀ : SpecialUnitaryModuli g n d), ∀ O ∈ 𝓝 m₀,
    ∀ F : SpecialUnitaryModuli g n d → Circle, ContinuousOn F O →
    (∀ γ, IsSmoothCurve γ → ∀ t, Quotient.mk'' (γ t) ∈ O ∩ irreducibleModuli g n d →
      ∀ᶠ s in 𝓝 t, F (Quotient.mk'' (γ s)) = F (Quotient.mk'' (γ t))) →
    ∀ᶠ m in 𝓝 m₀, F m = F m₀

variable {Q Q' : QuantumModuli g n d}
  {f : centralHolonomyVariety g _ (specialUnitaryCentre n d) →
    centralHolonomyVariety g _ (specialUnitaryCentre n d)}
  {φ : SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n d}
  (h : HasPhaseFunctions g n d) (hfs : ∀ γ, IsSmoothCurve γ → IsSmoothCurve fun t => f (γ t))
include h hfs

/-- **Local lifts near reducible classes.** -/
theorem HasPhaseFunctions.exists_isParallelOn (hφ : Continuous φ)
    (hf : ∀ ρ, φ (Quotient.mk'' ρ) = Quotient.mk'' (f ρ))
    (hloc : ∀ m ∈ irreducibleModuli g n d, ∃ (U : Set _) (Ψ : Q.Total → Q'.Total), U ∈ 𝓝 m ∧
      IsParallelOn Q Q' f φ U Ψ) (m₀ : SpecialUnitaryModuli g n d) :
    ∃ (O : Set _) (Ψ : Q.Total → Q'.Total), IsOpen O ∧ m₀ ∈ O ∧ IsParallelOn Q Q' f φ O Ψ := by
  obtain ⟨O₁, σ, hO₁, hm₁, hσ, hσπ⟩ := exists_continuousOn_section Q.proj_eq_iff Q.free
    Q.isQuotientMap_proj m₀
  obtain ⟨O₂, σ', hO₂, hm₂, hσ', hσπ'⟩ := exists_continuousOn_section Q'.proj_eq_iff Q'.free
    Q'.isQuotientMap_proj (φ m₀)
  let O := O₁ ∩ φ ⁻¹' O₂
  have hO : IsOpen O := hO₁.inter (hO₂.preimage hφ)
  have hπ := Q.isQuotientMap_proj.continuous
  have hπ' := Q'.isQuotientMap_proj.continuous
  let e : (ℝ → Q.Total) → (ℝ → Q'.Total) → ℝ → Circle := fun c c' t =>
    circlePhase (σ' (Q'.proj (c' t))) (c' t) / circlePhase (σ (Q.proj (c t))) (c t)
  let Ph : (ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)) → (ℝ → Circle) → Prop :=
    fun γ e' => ∃ c c', IsParallelLift Q γ c ∧ IsParallelLift Q' (fun t => f (γ t)) c' ∧
      e' = e c c'
  have h1 : ∀ γ, IsSmoothCurve γ → (∀ t, Quotient.mk'' (γ t) ∈ O) → ∃ e, Continuous e ∧ Ph γ e := by
    intro γ hγ hγO
    obtain ⟨c, hc⟩ := exists_isParallelLift Q hγ
    obtain ⟨c', hc'⟩ := exists_isParallelLift Q' (hfs γ hγ)
    have h1 : ∀ t, Q.proj (c t) ∈ O := fun t => hc.proj_eq t ▸ hγO t
    have h2 : ∀ t, Q'.proj (c' t) ∈ O₂ := fun t => by
      rw [hc'.proj_eq, ← hf, ← hc.proj_eq]
      exact (h1 t).2
    refine ⟨e c c', continuousOn_univ.1 (ContinuousOn.div' ?_ ?_), c, c', hc, hc', rfl⟩
    · exact ContinuousOn.circlePhase Q'.proj_eq_iff Q'.free
        (hσ'.comp (hπ'.comp hc'.continuous).continuousOn fun t _ => h2 t)
          hc'.continuous.continuousOn fun t _ => hσπ' _ (h2 t)
    · exact ContinuousOn.circlePhase Q.proj_eq_iff Q.free
        (hσ.comp (hπ.comp hc.continuous).continuousOn fun t _ => (h1 t).1)
          hc.continuous.continuousOn fun t _ => hσπ _ (h1 t).1
  have h2 : ∀ m ∈ O ∩ irreducibleModuli g n d, ∃ U ∈ 𝓝 m,
      ∃ G : SpecialUnitaryModuli g n d → Circle, ∀ γ e, Ph γ e → ∀ t, Quotient.mk'' (γ t) ∈ U →
        ∀ᶠ s in 𝓝 t, e s / G (Quotient.mk'' (γ s)) = e t / G (Quotient.mk'' (γ t)) := by
    intro m hm
    obtain ⟨U, Ψ, hU, hΨ⟩ := hloc m hm.2
    let U' := (interior U ∩ irreducibleModuli g n d) ∩ O
    have hU' : IsOpen U' := (isOpen_interior.inter isOpen_irreducibleModuli).inter hO
    have hΨπ : ∀ x ∈ U', Q'.proj (Ψ (σ x)) = φ x := fun x hx => by
      have h3 := hσπ x hx.2.1
      rw [hΨ.proj_eq _ (by rw [h3]; exact interior_subset hx.1.1), h3]
    refine ⟨U', hU'.mem_nhds ⟨⟨mem_interior_iff_mem_nhds.2 hU, hm.2⟩, hm.1⟩,
      fun x => circlePhase (σ' (φ x)) (Ψ (σ x)), ?_⟩
    rintro γ _ ⟨c, c', hc, hc', rfl⟩ t ht
    rw [← hc.proj_eq] at ht
    obtain ⟨k, hk⟩ := hΨ.parallel γ c c' hc hc' t ⟨interior_subset ht.1.1, ht.1.2⟩
    have key : ∀ᶠ s in 𝓝 t, e c c' s / circlePhase (σ' (φ (Q.proj (c s)))) (Ψ (σ (Q.proj (c s)))) =
        k⁻¹ := by
      filter_upwards [hk, (hπ.comp hc.continuous).continuousAt.eventually (hU'.mem_nhds ht)]
        with s hs hsU
      replace hsU : Q.proj (c s) ∈ U' := hsU
      have h3 : Q'.proj (c' s) = φ (Q.proj (c s)) := by rw [hc.proj_eq, hf, hc'.proj_eq]
      have h4 := circlePhase_smul ((Q.proj_eq_iff _ _).1 (hσπ _ hsU.2.1))
      have h5 := circlePhase_smul ((Q'.proj_eq_iff _ _).1 (hσπ' _
        (by rw [h3]; exact hsU.2.2)))
      have h6 := circlePhase_smul ((Q'.proj_eq_iff _ _).1
        ((hσπ' _ hsU.2.2).trans (hΨπ _ hsU).symm))
      have h7 := circle_eq_of_smul_eq Q'.free (p := σ' (φ (Q.proj (c s))))
        (c := circlePhase (σ (Q.proj (c s))) (c s) *
          circlePhase (σ' (φ (Q.proj (c s)))) (Ψ (σ (Q.proj (c s)))))
        (c' := k * circlePhase (σ' (Q'.proj (c' s))) (c' s)) (by
          rw [mul_smul, h6, ← hΨ.map_smul _ _ ((hσπ _ hsU.2.1).symm ▸ interior_subset hsU.1.1), h4,
            hs, mul_smul, ← h3, h5])
      show circlePhase (σ' (Q'.proj (c' s))) (c' s) / circlePhase (σ (Q.proj (c s))) (c s) /
        circlePhase (σ' (φ (Q.proj (c s)))) (Ψ (σ (Q.proj (c s)))) = k⁻¹
      rw [div_div, h7, div_mul_cancel_right]
    simp only [← hc.proj_eq]
    filter_upwards [key] with s hs
    rw [hs, key.self_of_nhds]
  obtain ⟨O', hO', G, hG, hGe⟩ := h.exists_function m₀ O (hO.mem_nhds ⟨hm₁, hm₂⟩) Ph h1 h2
  refine ⟨O ∩ interior O', ofPhase Q Q' φ σ σ' G, hO.inter isOpen_interior,
    ⟨⟨hm₁, hm₂⟩, mem_interior_iff_mem_nhds.2 hO'⟩, isParallelOn_ofPhase hφ hf
      (hO.inter isOpen_interior) (fun x hx => hx.1.2) (hσ.mono fun x hx => hx.1.1) hσ'
      (fun x hx => hσπ x hx.1.1) hσπ' (hG.mono fun x hx => interior_subset hx.2)
      fun γ c c' hc hc' t ht => ⟨e c c' t / G (Q.proj (c t)), ?_⟩⟩
  have h3 := hGe γ (e c c') ⟨c, c', hc, hc', rfl⟩ t
    ((hπ.comp hc.continuous).continuousAt.congr (Eventually.of_forall hc.proj_eq))
    (hc.proj_eq t ▸ ⟨interior_subset ht.1.2, ht.2⟩)
  filter_upwards [h3] with s hs
  rw [← hc.proj_eq, ← hc.proj_eq] at hs
  exact div_eq_iff_eq_mul.1 hs

/-- Two maps that preserve parallel transport over the same map of the moduli space differ by
locally constant rotations. -/
theorem HasPhaseFunctions.exists_smul {O O' : Set (SpecialUnitaryModuli g n d)}
    {Ψ Ψ' : Q.Total → Q'.Total} (hΨ : IsParallelOn Q Q' f φ O Ψ)
    (hΨ' : IsParallelOn Q Q' f φ O' Ψ')
    {m : SpecialUnitaryModuli g n d} (hO : O ∈ 𝓝 m) (hO' : O' ∈ 𝓝 m) :
    ∃ k : Circle, ∀ᶠ x in 𝓝 m, ∀ p, Q.proj p = x → Ψ p = k • Ψ' p := by
  obtain ⟨O₁, σ, hO₁, hm₁, hσ, hσπ⟩ := exists_continuousOn_section Q.proj_eq_iff Q.free
    Q.isQuotientMap_proj m
  let U := interior O ∩ interior O' ∩ O₁
  have hU : IsOpen U := (isOpen_interior.inter isOpen_interior).inter hO₁
  have hmU : m ∈ U := ⟨⟨mem_interior_iff_mem_nhds.2 hO, mem_interior_iff_mem_nhds.2 hO'⟩, hm₁⟩
  have hσO : ∀ x ∈ U, Q.proj (σ x) ∈ O := fun x hx => (hσπ x hx.2).symm ▸ interior_subset hx.1.1
  have hσO' : ∀ x ∈ U, Q.proj (σ x) ∈ O' := fun x hx => (hσπ x hx.2).symm ▸ interior_subset hx.1.2
  have hσσ : ∀ x ∈ U, Q'.proj (Ψ' (σ x)) = Q'.proj (Ψ (σ x)) := fun x hx => by
    rw [hΨ.proj_eq _ (hσO x hx), hΨ'.proj_eq _ (hσO' x hx)]
  have hπ := Q.isQuotientMap_proj.continuous
  have key := h.eventually_eq m U (hU.mem_nhds hmU) (fun x => circlePhase (Ψ' (σ x)) (Ψ (σ x)))
    (ContinuousOn.circlePhase Q'.proj_eq_iff Q'.free
      (hΨ'.continuousOn.comp (hσ.mono fun x hx => hx.2) hσO')
      (hΨ.continuousOn.comp (hσ.mono fun x hx => hx.2) hσO) hσσ) fun γ hγ t ht => by
    obtain ⟨c, hc⟩ := exists_isParallelLift Q hγ
    obtain ⟨c', hc'⟩ := exists_isParallelLift Q' (hfs γ hγ)
    rw [← hc.proj_eq] at ht
    obtain ⟨k, hk⟩ := hΨ.parallel γ c c' hc hc' t ⟨interior_subset ht.1.1.1, ht.2⟩
    obtain ⟨k', hk'⟩ := hΨ'.parallel γ c c' hc hc' t ⟨interior_subset ht.1.1.2, ht.2⟩
    have h1 : ∀ᶠ s in 𝓝 t, circlePhase (Ψ' (σ (Q.proj (c s)))) (Ψ (σ (Q.proj (c s)))) = k / k' := by
      filter_upwards [hk, hk', (hπ.comp hc.continuous).continuousAt.eventually (hU.mem_nhds ht.1)]
        with s hs hs' hsU
      replace hsU : Q.proj (c s) ∈ U := hsU
      have h2 := circlePhase_smul ((Q.proj_eq_iff _ _).1 (hσπ _ hsU.2))
      have h3 := circlePhase_smul ((Q'.proj_eq_iff _ _).1 (hσσ _ hsU))
      refine circle_eq_of_smul_eq Q'.free (p := Ψ' (σ (Q.proj (c s)))) ?_
      have h4 := hΨ.map_smul (circlePhase (σ (Q.proj (c s))) (c s)) _ (hσO _ hsU)
      have h5 := hΨ'.map_smul (circlePhase (σ (Q.proj (c s))) (c s)) _ (hσO' _ hsU)
      rw [h2] at h4 h5
      rw [h3, ← smul_left_cancel_iff (circlePhase (σ (Q.proj (c s))) (c s)), ← h4, hs,
        ← mul_smul, mul_comm, mul_smul, ← h5, hs', ← mul_smul, div_mul_cancel]
    simp only [← hc.proj_eq]
    filter_upwards [h1] with s hs
    rw [hs, h1.self_of_nhds]
  refine ⟨circlePhase (Ψ' (σ m)) (Ψ (σ m)), ?_⟩
  filter_upwards [key, hU.mem_nhds hmU] with x hx hxU p hp
  subst hp
  have h2 := circlePhase_smul ((Q.proj_eq_iff _ _).1 (hσπ _ hxU.2))
  have h3 := circlePhase_smul ((Q'.proj_eq_iff _ _).1 (hσσ _ hxU))
  rw [← hx, ← h2, hΨ.map_smul _ _ (hσO _ hxU), hΨ'.map_smul _ _ (hσO' _ hxU), h2, ← mul_smul,
    mul_comm, mul_smul, h3]

end FurtherTheory.Faithful
