/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ProductSections

/-!
# Maps of twistings given by equivariant sections of frames

Let `p` be a frame over a fixed point with `g • p = p π g`.  A continuous section `σ` of frames
over a map `x : W → X` with `g • σ w = σ (g • w) π g` gives a map of twistings from the constant
twisting of the fibre of `p` over `W` to the pull-back along `x`, and conversely such maps give
such sections.  So two sections are joined along any map of parameters.

## Main results

* `KTheory.CompactOperatorBundle.exists_isBundleMap_of_section`: the map of twistings.
* `KTheory.CompactOperatorBundle.exists_interpolate_section`: the section joining two sections.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X W H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

section transport

variable {σ : W → P} {x c : EquivariantMap G W X} {p : P}
  (hσc : Continuous σ) (hσ : ∀ w, τ.proj (σ w) = x.1 w) (hc : ∀ w, c.1 w = τ.proj p)

omit [ContinuousSMul G W] in
/-- The shift of the fibre of `p` to the fibres along a continuous section is continuous. -/
theorem continuous_of_section {F : τ.PullbackFrames c → P}
    (hF : ∀ q u, q.1.2 = τ.act p u → F q = τ.act (σ q.1.1) u)
    (hσc : Continuous σ) (hσ : ∀ w, τ.proj (σ w) = x.1 w) (hc : ∀ w, c.1 w = τ.proj p) :
    Continuous F := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  obtain ⟨U, hU, hx, φ, hφ₁, hφ₂⟩ := τ.exists_trivialization (x.1 q₀.1.1)
  obtain ⟨U₀, -, hx₀, φ₀, -, hφ₀₂⟩ := τ.exists_trivialization (τ.proj p)
  let O : Set (τ.PullbackFrames c) := {q | x.1 q.1.1 ∈ U}
  have hO : IsOpen O :=
    hU.preimage (x.1.continuous.comp (continuous_fst.comp continuous_subtype_val))
  refine ContinuousOn.continuousAt ?_ (hO.mem_nhds (x := q₀) hx)
  rw [continuousOn_iff_continuous_domRestrict]
  have hb : ∀ q : O, σ q.1.1.1 ∈ τ.proj ⁻¹' U := fun q => by
    rw [Set.mem_preimage, hσ]
    exact q.2
  have hd : ∀ q : O, q.1.1.2 ∈ τ.proj ⁻¹' U₀ := fun q => by
    rw [Set.mem_preimage, ← (q.1.2 : c.1 q.1.1.1 = τ.proj q.1.1.2), hc]
    exact hx₀
  let a : Frame H := (φ₀ ⟨p, hx₀⟩).2
  let b : O → Frame H := fun q => (φ ⟨σ q.1.1.1, hb q⟩).2
  let χ : O → Frame H := fun q => (φ₀ ⟨q.1.1.2, hd q⟩).2
  have hbc : Continuous b := continuous_snd.comp (φ.continuous.comp ((hσc.comp
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _))
  have hχc : Continuous χ := continuous_snd.comp (φ₀.continuous.comp
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
  have hu : ∀ q : O, ∃ u, q.1.1.2 = τ.act p u := fun q => by
    obtain ⟨u, hu⟩ := τ.exists_act_eq p q.1.1.2
      (((hc q.1.1.1).symm.trans (q.1.2 : c.1 q.1.1.1 = τ.proj q.1.1.2)))
    exact ⟨u, hu.symm⟩
  choose u hu using hu
  have hχ : ∀ q, χ q = a.act (u q) := fun q => by
    have hm : τ.act p (u q) ∈ τ.proj ⁻¹' U₀ := by rw [Set.mem_preimage, τ.proj_act]; exact hx₀
    exact (congrArg (fun r => (φ₀ r).2) (Subtype.ext (hu q) : (⟨q.1.1.2, hd q⟩ : τ.proj ⁻¹' U₀) =
      ⟨τ.act p (u q), hm⟩)).trans (hφ₀₂ ⟨p, hx₀⟩ (u q) hm)
  let ψ : O → Frame H := fun q => (b q).act (u q)
  have hψ : Continuous ψ := by
    refine Frame.continuous_iff_apply.2 fun K hK => ?_
    have hval : ∀ q, (ψ q).1 K = (χ q).1 (a.inverse ((b q).1 K)) := fun q => by
      rw [hχ q, Frame.act_apply, Frame.act_apply, Frame.apply_inverse]
    simp only [hval]
    exact Frame.continuous_apply_comp hχc
      (Frame.continuous_inverse_apply continuous_const ((Frame.continuous_apply hK).comp hbc)
        fun q => (b q).isCompactOperator hK)
      fun q => a.isCompactOperator_inverse ((b q).isCompactOperator hK)
  have hG : Continuous fun q : O => (φ.symm (⟨x.1 q.1.1.1, q.2⟩, ψ q)).1 :=
    continuous_subtype_val.comp (φ.symm.continuous.comp (((x.1.continuous.comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk
        _).prodMk hψ))
  refine hG.congr fun q => ?_
  have hm : τ.act (σ q.1.1.1) (u q) ∈ τ.proj ⁻¹' U := by
    rw [Set.mem_preimage, τ.proj_act]
    exact hb q
  refine Eq.trans ?_ (hF q.1 (u q) (hu q)).symm
  refine congrArg Subtype.val (φ.injective (a₂ := ⟨_, hm⟩) ?_)
  rw [φ.apply_symm_apply]
  exact Prod.ext (Subtype.ext ((hφ₁ ⟨_, hm⟩).trans
    ((τ.proj_act _ _).trans (hσ _))).symm) (hφ₂ ⟨_, hb q⟩ (u q) hm).symm

include hσc hσ hc in
/-- **An equivariant section of frames gives a map of twistings** from the constant twisting. -/
theorem exists_isBundleMap_of_section {π : G → unitary (H →L[ℂ] H)}
    (hp : ∀ g, g • p = τ.act p (π g)) (hσg : ∀ g w, g • σ w = τ.act (σ (g • w)) (π g)) :
    ∃ F : τ.PullbackFrames c → τ.PullbackFrames x,
      IsBundleMap (τ.pullback c) (τ.pullback x) id F ∧
      ∀ (q : τ.PullbackFrames c) (u : unitary (H →L[ℂ] H)), q.1.2 = τ.act p u →
        (F q).1 = (q.1.1, τ.act (σ q.1.1) u) := by
  have hu : ∀ q : τ.PullbackFrames c, ∃ u, τ.act p u = q.1.2 := fun q =>
    τ.exists_act_eq p q.1.2 ((hc q.1.1).symm.trans (q.2 : c.1 q.1.1 = τ.proj q.1.2))
  choose u hu using hu
  let F₀ : τ.PullbackFrames c → P := fun q => τ.act (σ q.1.1) (u q)
  have hF₀ : ∀ q v, q.1.2 = τ.act p v → F₀ q = τ.act (σ q.1.1) v := fun q v h => by
    obtain ⟨z, hz⟩ := (τ.act_eq_act_iff p _ v).1 ((hu q).trans h)
    exact (τ.act_eq_act_iff (σ q.1.1) _ v).2 ⟨z, hz⟩
  have hmem : ∀ q : τ.PullbackFrames c, (q.1.1, F₀ q) ∈ τ.pullbackSet x := fun q =>
    ((τ.proj_act _ _).trans (hσ _)).symm
  refine ⟨fun q => ⟨(q.1.1, F₀ q), hmem q⟩,
    ⟨((continuous_fst.comp continuous_subtype_val).prodMk
      (τ.continuous_of_section hF₀ hσc hσ hc)).subtype_mk _, fun _ => rfl, fun q v => ?_,
      fun g q => ?_⟩, fun q v h => Prod.ext rfl (hF₀ q v h)⟩
  · refine Subtype.ext (Prod.ext rfl ?_)
    change F₀ ((τ.pullback c).act q v) = τ.act (F₀ q) v
    rw [hF₀ ((τ.pullback c).act q v) (u q * v) (by
      change τ.act q.1.2 v = _
      rw [← τ.act_mul, hu q]), τ.act_mul]
    rfl
  · refine Subtype.ext (Prod.ext rfl ?_)
    change F₀ (g • q) = g • F₀ q
    rw [hF₀ (g • q) (π g * u q) (by
      change g • q.1.2 = _
      rw [← hu q, τ.smul_act, hp, τ.act_mul]), τ.smul_act, hσg, τ.act_mul]
    rfl

end transport

/-- **Two sections of frames over one map are joined along maps of the parameters.**  For
parameters `W'` over `W` through `pr` and a second map `m` there is a section over `x ∘ pr`: the
first section moved by the difference of the sections at the values of `m`. -/
theorem exists_interpolate_section {W' : Type*} [TopologicalSpace W'] [MulAction G W']
    {σ₀ σ₁ : W → P} {x c : EquivariantMap G W X} {p : P} {π : G → unitary (H →L[ℂ] H)}
    (hc : ∀ w, c.1 w = τ.proj p) (hp : ∀ g, g • p = τ.act p (π g))
    (hσ₀c : Continuous σ₀) (hσ₀ : ∀ w, τ.proj (σ₀ w) = x.1 w)
    (hσ₀g : ∀ g w, g • σ₀ w = τ.act (σ₀ (g • w)) (π g))
    (hσ₁c : Continuous σ₁) (hσ₁ : ∀ w, τ.proj (σ₁ w) = x.1 w)
    (hσ₁g : ∀ g w, g • σ₁ w = τ.act (σ₁ (g • w)) (π g))
    (pr m : EquivariantMap G W' W) :
    ∃ σ : W' → P, Continuous σ ∧ (∀ w', τ.proj (σ w') = x.1 (pr.1 w')) ∧
      (∀ g w', g • σ w' = τ.act (σ (g • w')) (π g)) ∧
      (∀ w', m.1 w' = pr.1 w' → σ w' = σ₁ (pr.1 w')) ∧
      ∀ w', σ₁ (m.1 w') = σ₀ (m.1 w') → σ w' = σ₀ (pr.1 w') := by
  obtain ⟨F, hb, hF⟩ := τ.exists_isBundleMap_of_section hσ₀c hσ₀ hc hp hσ₀g
  have ho := hb.isOpenEmbedding IsOpenEmbedding.id
  have hsurj : Function.Surjective F := fun r => by
    have hr : r ∈ Set.range F := by
      rw [hb.range_eq]
      exact ⟨(τ.pullback x).proj r, rfl⟩
    exact hr
  let e : τ.PullbackFrames c ≃ₜ τ.PullbackFrames x :=
    ho.toIsEmbedding.toHomeomorphOfSurjective hsurj
  have he : ∀ q, e q = F q := fun _ => rfl
  -- the difference of the sections at `v`, as a frame in the fibre of `p`
  let d : W → τ.PullbackFrames c := fun v => e.symm ⟨(v, σ₁ v), (hσ₁ v).symm⟩
  have hd : Continuous d :=
    e.symm.continuous.comp ((continuous_id.prodMk hσ₁c).subtype_mk _)
  have hdF : ∀ v, (F (d v)).1 = (v, σ₁ v) := fun v =>
    congrArg Subtype.val (e.apply_symm_apply _)
  have hd₁ : ∀ v, (d v).1.1 = v := fun v => by
    have h := congrArg Prod.fst (hdF v)
    have hproj := hb.proj_map (d v)
    exact hproj.symm.trans h
  have hfib : ∀ v, τ.proj (d v).1.2 = τ.proj p := fun v =>
    ((d v).2 : c.1 (d v).1.1 = τ.proj (d v).1.2).symm.trans (hc _)
  have hu : ∀ v, ∃ u, τ.act p u = (d v).1.2 := fun v => τ.exists_act_eq p _ (hfib v).symm
  choose u hu using hu
  let shift : W' → τ.PullbackFrames c := fun w' =>
    ⟨(pr.1 w', (d (m.1 w')).1.2), (hc _).trans (hfib _).symm⟩
  have hshift : Continuous shift := ((pr.1.continuous.prodMk
    ((continuous_snd.comp continuous_subtype_val).comp (hd.comp m.1.continuous))).subtype_mk _)
  have hval : ∀ w', (F (shift w')).1 = (pr.1 w', τ.act (σ₀ (pr.1 w')) (u (m.1 w'))) := fun w' =>
    hF _ _ (hu _).symm
  have hσ₁u : ∀ v, σ₁ v = τ.act (σ₀ v) (u v) := fun v => by
    have h := congrArg Prod.snd ((hdF v).symm.trans (hF _ _ (hu v).symm))
    simpa [hd₁] using h
  refine ⟨fun w' => (F (shift w')).1.2,
    (continuous_snd.comp continuous_subtype_val).comp (hb.continuous_map.comp hshift),
    fun w' => ?_, fun g w' => ?_, fun w' h => ?_, fun w' h => ?_⟩
  · simp only
    rw [hval, τ.proj_act, hσ₀]
  · simp only
    rw [hval, hval, τ.smul_act, hσ₀g, τ.act_mul, τ.act_mul, pr.2, m.2]
    refine (τ.act_eq_act_iff _ _ _).2 ?_
    have h := hσ₁g g (m.1 w')
    rw [hσ₁u, hσ₁u, τ.smul_act, hσ₀g, τ.act_mul, τ.act_mul] at h
    exact (τ.act_eq_act_iff _ _ _).1 h
  · simp only
    rw [hval, ← h, hσ₁u]
  · simp only
    rw [hval]
    have h1 := (hσ₁u (m.1 w')).symm.trans h
    obtain ⟨z, hz⟩ := (τ.act_eq_self_iff _ _).1 h1
    exact τ.act_eq_self_of_eq_smul_one _ _ z hz

end KTheory.CompactOperatorBundle
