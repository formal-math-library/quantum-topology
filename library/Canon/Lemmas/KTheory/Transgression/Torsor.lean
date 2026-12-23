/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.SimplexSection
import Canon.Lemmas.Topology.CompactHomotopyLift

/-!
# Orbit maps through which simplices lift

By the covering homotopy property, simplices lift along a map with local sections on whose fibres a
group acts simply transitively, with continuous differences.  The orbit map of a space with an
equivariant map to the total space of such a map is another one.

## Main results

* `Supplements.exists_comp_simplex_eq`: simplices lift along maps with local transports.
* `Supplements.isSimplexTorsor_of_localSections`: maps with local sections.
* `Supplements.IsSimplexTorsor.exists_lift_of_equivariantMap`: maps to the orbits lift.
* `Supplements.IsSimplexTorsor.of_equivariantMap`: orbit maps of spaces with equivariant maps.
-/

open Topology Filter Set

noncomputable section

namespace Supplements

/-- **Simplices lift along a surjective map with local transports.** -/
theorem exists_comp_simplex_eq {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
    (hp : Function.Surjective p) (htr : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ T : E → B → E,
      ContinuousOn (fun z : E × B => T z.1 z.2) {z | p z.1 ∈ U ∧ z.2 ∈ U} ∧
      (∀ q b', p q ∈ U → b' ∈ U → p (T q b') = b') ∧ ∀ q, p q ∈ U → T q (p q) = q) (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), B)) : ∃ τ, p.comp τ = σ := by
  have hc : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, (stdSimplex.vertex 0).2⟩
  obtain ⟨y, ⟨K⟩⟩ := id_nullhomotopic (stdSimplex ℝ (Fin (n + 1)))
  obtain ⟨e, he⟩ := hp (σ y)
  let h : C(stdSimplex ℝ (Fin (n + 1)) × unitInterval, B) :=
    ⟨fun z => σ (K (unitInterval.symm z.2, z.1)), by fun_prop⟩
  obtain ⟨H, -, hH⟩ := HandleCalculus.exists_lift_homotopy_of_compactSpace htr h
    (ContinuousMap.const _ e) fun z => by
      refine he.trans (congrArg σ ?_)
      refine Eq.trans ?_ (congrArg (fun r => K (r, z)) unitInterval.symm_zero.symm)
      exact (K.map_one_left z).symm
  refine ⟨⟨fun z => H (z, 1), by fun_prop⟩, ContinuousMap.ext fun z => (hH (z, 1)).trans ?_⟩
  refine congrArg σ (Eq.trans (congrArg (fun r => K (r, z)) unitInterval.symm_one) ?_)
  exact K.map_zero_left z

variable {F : Type*} [Group F] [TopologicalSpace F]

/-- **Simplices lift along a map with local sections** and continuous differences. -/
theorem isSimplexTorsor_of_localSections {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [MulAction F E] [ContinuousSMul F E] {p : C(E, B)} (hp : ∀ (g : F) (e : E), p (g • e) = p e)
    (hfree : ∀ (g : F) (e : E), g • e = e → g = 1)
    (hd : ∃ d : C({q : E × E // p q.1 = p q.2}, F), ∀ q, d q • q.1.1 = q.1.2)
    (hs : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ s : B → E, ContinuousOn s U ∧
      ∀ b' ∈ U, p (s b') = b') : IsSimplexTorsor F p := by
  refine ⟨hp, hfree, hd, fun n σ => ?_⟩
  classical
  obtain ⟨d, hd⟩ := hd
  let D : E → E → F := fun e e' => if h : p e = p e' then d ⟨(e, e'), h⟩ else 1
  have hD : ∀ e e', p e = p e' → D e e' • e = e' := fun e e' h => by
    have : D e e' = d ⟨(e, e'), h⟩ := dif_pos h
    rw [this]
    exact hd ⟨(e, e'), h⟩
  have hDc : ContinuousOn (fun z : E × E => D z.1 z.2) {z | p z.1 = p z.2} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine d.continuous.congr fun z => ?_
    have : D z.1.1 z.1.2 = d z := dif_pos z.2
    exact this.symm
  refine exists_comp_simplex_eq (fun b => ?_) (fun b => ?_) n σ
  · obtain ⟨U, -, hb, s, -, hps⟩ := hs b
    exact ⟨s b, hps b hb⟩
  obtain ⟨U, hU, hb, s, hs, hps⟩ := hs b
  refine ⟨U, hU, hb, fun q b' => D (s (p q)) q • s b', ?_, fun q b' hq hb' => ?_, fun q hq => ?_⟩
  · refine ContinuousOn.smul ?_ (hs.comp continuous_snd.continuousOn fun z hz => hz.2)
    refine hDc.comp (ContinuousOn.prodMk ?_ continuous_fst.continuousOn) fun z hz => hps _ hz.1
    exact hs.comp (p.continuous.comp continuous_fst).continuousOn fun z hz => hz.1
  · rw [hp, hps b' hb']
  · exact hD _ _ (hps _ hq)

/-- **Maps to the orbits lift** to a space with an equivariant map to the total space of a map along
which simplices lift, with given images there. -/
theorem IsSimplexTorsor.exists_lift_of_equivariantMap {E B E' B' Y : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [TopologicalSpace E'] [TopologicalSpace B'] [TopologicalSpace Y]
    [MulAction F E] [MulAction F E'] [ContinuousSMul F E] {p : C(E, B)} (hp : IsOpenQuotientMap p)
    (horb : ∀ e e', p e = p e' ↔ ∃ g : F, g • e = e') {p' : C(E', B')}
    (hp' : IsSimplexTorsor F p') (f : C(E, E')) (hf : ∀ (g : F) e, f (g • e) = g • f e)
    (σ : C(Y, B)) (t' : C(Y, E')) (h : ∀ y e, p e = σ y → p' (f e) = p' (t' y)) :
    ∃ t : C(Y, E), (∀ y, p (t y) = σ y) ∧ ∀ y, f (t y) = t' y := by
  obtain ⟨d, hd⟩ := hp'.exists_difference
  have huniq : ∀ {a b : F} {e : E'}, a • e = b • e → a = b := fun {a b e} hab =>
    (inv_mul_eq_one.1 (hp'.free (b⁻¹ * a) e (by rw [mul_smul, hab, inv_smul_smul]))).symm
  have hex : ∀ y, ∃ e, p e = σ y ∧ f e = t' y := fun y => by
    obtain ⟨e, he⟩ := hp.surjective (σ y)
    refine ⟨d ⟨(f e, t' y), h y e he⟩ • e, ?_, ?_⟩
    · rw [← he]
      exact ((horb _ _).2 ⟨_, rfl⟩).symm
    · rw [hf]
      exact hd ⟨(f e, t' y), h y e he⟩
  choose t ht htt using hex
  refine ⟨⟨t, continuous_iff_continuousAt.2 fun y₀ => ?_⟩, ht, htt⟩
  let Z := {z : E × Y // p z.1 = σ z.2}
  let m : Z → E := fun z => d ⟨(f z.1.1, t' z.1.2), h _ _ z.2⟩ • z.1.1
  have hm : Continuous m := by fun_prop
  have hmt : ∀ z : Z, m z = t z.1.2 := fun z => by
    obtain ⟨g, hg⟩ := (horb _ _).1 (z.2.trans (ht z.1.2).symm)
    refine Eq.trans (congrArg (· • z.1.1) (huniq (e := f z.1.1) ?_)) hg
    exact (hd ⟨(f z.1.1, t' z.1.2), h _ _ z.2⟩).trans
      ((htt _).symm.trans ((congrArg f hg).symm.trans (hf _ _)))
  let z₀ : Z := ⟨(t y₀, y₀), ht y₀⟩
  intro O hO
  have h₁ : m ⁻¹' O ∈ 𝓝 z₀ := hm.continuousAt (by rw [hmt z₀]; exact hO)
  rw [nhds_subtype_eq_comap, mem_comap] at h₁
  obtain ⟨W, hW, hWO⟩ := h₁
  obtain ⟨U, hU, N, hN, hUN⟩ := mem_nhds_prod_iff.1 hW
  have h₂ : p '' U ∈ 𝓝 (σ y₀) := by
    rw [← ht y₀]
    exact hp.isOpenMap.image_mem_nhds hU
  change ∀ᶠ y in 𝓝 y₀, t y ∈ O
  filter_upwards [hN, σ.continuous.continuousAt h₂] with y hyN hyU
  obtain ⟨u, hu, huy⟩ := hyU
  have h₃ : m ⟨(u, y), huy⟩ ∈ O := hWO (hUN ⟨hu, hyN⟩)
  rwa [hmt] at h₃

/-- **Orbit maps of spaces with an equivariant map** to the total space of a map along which
simplices lift. -/
theorem IsSimplexTorsor.of_equivariantMap {E B E' B' : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [TopologicalSpace E'] [TopologicalSpace B'] [MulAction F E]
    [MulAction F E'] [ContinuousSMul F E] {p : C(E, B)} (hp : IsOpenQuotientMap p)
    (horb : ∀ e e', p e = p e' ↔ ∃ g : F, g • e = e') {p' : C(E', B')}
    (hp' : IsSimplexTorsor F p') (f : C(E, E')) (hf : ∀ (g : F) e, f (g • e) = g • f e) :
    IsSimplexTorsor F p := by
  obtain ⟨d, hd⟩ := hp'.exists_difference
  have hff : ∀ {e e'}, p e = p e' → p' (f e) = p' (f e') := fun {e e'} h => by
    obtain ⟨g, rfl⟩ := (horb e e').1 h
    rw [hf, hp'.proj_smul]
  have huniq : ∀ {a b : F} {e : E'}, a • e = b • e → a = b := fun {a b e} hab =>
    (inv_mul_eq_one.1 (hp'.free (b⁻¹ * a) e (by rw [mul_smul, hab, inv_smul_smul]))).symm
  have hdiff : ∀ q : {q : E × E // p q.1 = p q.2},
      d ⟨(f q.1.1, f q.1.2), hff q.2⟩ • q.1.1 = q.1.2 := fun q => by
    obtain ⟨g, hg⟩ := (horb _ _).1 q.2
    have h := hd ⟨(f q.1.1, f q.1.2), hff q.2⟩
    refine Eq.trans (congrArg (· • q.1.1) (huniq (e := f q.1.1) ?_)) hg
    exact h.trans ((congrArg f hg).symm.trans (hf _ _))
  refine ⟨fun g e => ((horb _ _).2 ⟨g, rfl⟩).symm, fun g e h => hp'.free g (f e) ?_,
    ⟨⟨fun q => d ⟨(f q.1.1, f q.1.2), hff q.2⟩, by fun_prop⟩, hdiff⟩, fun n σ => ?_⟩
  · rw [← hf, h]
  -- lift to the other space and take the point with the given images
  let f' : C(B, B') := hp.isQuotientMap.lift (p'.comp f) fun _ _ h => hff h
  have hf' : ∀ e, f' (p e) = p' (f e) := fun e =>
    congrArg (fun k => k e) (hp.isQuotientMap.lift_comp (p'.comp f) fun _ _ h => hff h)
  obtain ⟨t', ht'⟩ := hp'.exists_lift n (f'.comp σ)
  obtain ⟨t, ht, -⟩ := hp'.exists_lift_of_equivariantMap hp horb f hf σ t' fun y e he => by
    rw [← hf', he]
    exact (congrArg (fun k => k y) ht').symm
  exact ⟨t, ContinuousMap.ext ht⟩

end Supplements
