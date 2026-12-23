/-
Loops that represent the simple closed curves on the cusp tori.
-/
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.KnotResurgence.ReversedLoop
import Canon.Lemmas.FurtherProofs.StokesIntegrality.TorusLoops
import Canon.Lemmas.SpineCalculus.CuspTorus
import Canon.Lemmas.Topology.AnnulusCore

/-!
# Peripheral curves are represented by loops

On a cusp torus of an ideal triangulation let a simple closed curve be given that is not
null-homotopic there.  In suitable coordinates it is the first factor of the torus, and some simple
normal curve runs once along this factor, in one of the two senses.  So a normal loop represents
the given curve.

## Main result

* `TuraevViro.GluedTetrahedra.exists_cuspLoop_represents`
-/

noncomputable section

open Set Topology Function
open SpineCalculus SpineCalculus.Peripheral FurtherProofs.StokesIntegrality
open scoped unitInterval

namespace TuraevViro.GluedTetrahedra

/-- The degree of a self-map of the circle, from a lift on the unit interval. -/
theorem degree_eq_of_unitInterval {f : C(Circle, Circle)} {a : C(I, ℝ)}
    (h : ∀ s : I, Circle.exp (a s) = f (Circle.exp (2 * Real.pi * s))) {n : ℤ}
    (hn : a 1 - a 0 = n * (2 * Real.pi)) : Circle.degree f = n := by
  obtain ⟨F, hF⟩ := Circle.exists_lift f
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun s : I => F (2 * Real.pi * s))
    (by fun_prop) a.continuous fun s => (hF _).trans (h s).symm
  refine Circle.degree_eq_of_lift F.continuous hF (t := 0) ?_
  have h1 := hm 1
  have h0 := hm 0
  simp only [Icc.coe_one, Icc.coe_zero, mul_one, mul_zero] at h1 h0
  rw [zero_add, h1, h0]
  linarith

/-- Maps to the torus whose coordinates have equal degrees are homotopic. -/
theorem homotopic_prodMk {w : C(Circle, Circle × Circle)} {f g : C(Circle, Circle)}
    (hf : Circle.degree (ContinuousMap.fst.comp w) = Circle.degree f)
    (hg : Circle.degree (ContinuousMap.snd.comp w) = Circle.degree g) :
    w.Homotopic (f.prodMk g) := by
  obtain ⟨F⟩ := Circle.homotopic_of_degree_eq hf
  obtain ⟨G⟩ := Circle.homotopic_of_degree_eq hg
  exact ⟨⟨⟨fun p => (F p, G p), by fun_prop⟩, fun z => by simp, fun z => by simp⟩⟩

universe u

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A curve that is freely homotopic on the cusp tori to a represented one is represented. -/
theorem CuspLoop.Represents.of_homotopicWith {L : T.CuspLoop} {μ μ' : C(Circle, M)}
    (h : L.Represents μ) (hμ : μ.HomotopicWith μ' fun l => ∀ θ, ∃ h, l θ ∈ T.cuspTorus h) :
    L.Represents μ' := by
  obtain ⟨x, γ, c, hγ, hc, h⟩ := h
  exact ⟨x, γ, c, hγ, hc, h.trans hμ⟩

/-- **Peripheral curves are represented by loops**: a simple closed curve on the cusp tori that is
not null-homotopic there is represented by a normal loop. -/
theorem exists_cuspLoop_represents (hT : T.IsTorusCusped) {μ : C(Circle, M)} (hμ : Injective μ)
    (hμT : ∀ θ, ∃ h, μ θ ∈ T.cuspTorus h)
    (hess : ¬∃ b, μ.HomotopicWith (ContinuousMap.const Circle b)
      fun l => ∀ θ, ∃ h, l θ ∈ T.cuspTorus h) : ∃ L : T.CuspLoop, L.Represents μ := by
  classical
  have := t2Space T
  let K : ∀ h, T.cuspTorus h ≃ₜ Circle × Circle := fun h =>
    (nonempty_homeomorph_cuspTorus hT h).some
  have hrange : ∀ (h : T.Cusp) (F : Circle × Circle ≃ₜ Circle × Circle),
      range (fun w => ((K h).symm (F w) : M)) = T.cuspTorus h := fun h F =>
    ((F.trans (K h).symm).surjective.range_comp Subtype.val).trans Subtype.range_coe
  have hclosed : ∀ h, IsClosed (T.cuspTorus h) := fun h => by
    rw [← hrange h (.refl _)]
    exact (isCompact_range (by fun_prop)).isClosed
  -- the curve lies on one torus
  obtain ⟨k, hk₁⟩ := hμT 1
  have hk : ∀ θ, μ θ ∈ T.cuspTorus k := range_subset_iff.1
    ((isPreconnected_range μ.continuous).subset_of_subset_iUnion_of_pairwise_disjoint hclosed
      (pairwise_disjoint_cuspTorus hT.1.1) (range_subset_iff.2 fun θ => mem_iUnion.2 (hμT θ))
      ⟨_, mem_range_self 1, hk₁⟩)
  -- coordinates in which it is the first factor
  let w : C(Circle, Circle × Circle) := ⟨fun θ => K k ⟨μ θ, hk θ⟩, by fun_prop⟩
  obtain ⟨F, hF⟩ := Jordan.exists_homeomorph_torus_meridian w.continuous
    (fun θ θ' h => hμ (congrArg Subtype.val ((K k).injective h))) (by
      rintro ⟨b, ⟨H⟩⟩
      refine hess ⟨(K k).symm b, ⟨⟨⟨⟨fun p => (K k).symm (H p), by fun_prop⟩, fun θ => ?_,
        fun θ => ?_⟩, fun t θ => ⟨k, ((K k).symm _).2⟩⟩⟩⟩
      · have h : H (0, θ) = K k ⟨μ θ, hk θ⟩ := H.apply_zero θ
        simp [h]
      · have h : H (1, θ) = b := H.apply_one θ
        simp [h])
  have hμF : ∀ θ, μ θ = (K k).symm (F (θ, 1)) := fun θ => by
    rw [hF]
    exact (congrArg Subtype.val ((K k).symm_apply_apply ⟨μ θ, hk θ⟩)).symm
  -- a simple normal curve along it
  let en := (Fintype.equivFin T.Cusp).symm
  let E : T.Cusp → Circle × Circle ≃ₜ Circle × Circle := update (fun _ => .refl _) k F
  let e : Fin (Fintype.card T.Cusp) → Circle × Circle → M := fun i w =>
    ((K (en i)).symm (E (en i) w) : M)
  have hr : ∀ i, range (e i) = T.cuspTorus (en i) := fun i => hrange _ _
  obtain ⟨L, x, γ, hγ, a, b, hab, hb, ha⟩ := exists_loop_along_fst hT (e := e)
    (fun i => IsEmbedding.subtypeVal.comp ((E (en i)).trans (K (en i)).symm).isEmbedding)
    (fun i j hij => by
      show Disjoint (range (e i)) (range (e j))
      rw [hr, hr]
      exact pairwise_disjoint_cuspTorus hT.1.1 (en.injective.ne hij)) (by
      simp only [hr, ← iUnion_cuspTorus hT.1.1]
      exact en.surjective.iUnion_comp T.cuspTorus) (en.symm k)
  have he : ∀ w, e (en.symm k) w = (K k).symm (F w) := fun w => by
    have h : ∀ h, h = k → ((K h).symm (E h w) : M) = (K k).symm (F w) := by
      rintro h rfl
      simp [E]
    exact h _ (en.apply_symm_apply k)
  obtain ⟨c, hc⟩ := Published3.exists_circlePath_eq (γ := γ.toContinuousMap)
    (γ.source.trans γ.target.symm)
  have hc : ∀ s : I, c (Circle.exp (2 * Real.pi * s)) = γ s := fun s =>
    congrArg (fun f : C(I, M) => f s) hc
  have hL := represents_of_isSimpleRealization hγ hc
  -- it is homotopic to the given curve, in one of the two directions
  have hck : ∀ θ, c θ ∈ T.cuspTorus k := fun θ => by
    obtain ⟨r, rfl⟩ := Circle.exp_surjective θ
    have hs := hc ⟨Int.fract (r / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    rw [(Circle.exp_eq_exp (y := r)).2 ⟨-⌊r / (2 * Real.pi)⌋, by
      show 2 * Real.pi * Int.fract (r / (2 * Real.pi)) = _
      rw [← Int.self_sub_floor, mul_sub, mul_div_cancel₀ _ Real.two_pi_pos.ne']
      push_cast
      ring⟩] at hs
    rw [hs, hab, he]
    exact ((K k).symm _).2
  let v : C(Circle, Circle × Circle) := ⟨fun θ => F.symm (K k ⟨c θ, hck θ⟩), by fun_prop⟩
  have hv : ∀ s : I, v (Circle.exp (2 * Real.pi * s)) = (Circle.exp (a s), Circle.exp (b s)) := by
    intro s
    have h : (⟨c _, hck (Circle.exp (2 * Real.pi * s))⟩ : T.cuspTorus k) = (K k).symm (F
        (Circle.exp (a s), Circle.exp (b s))) := Subtype.ext ((hc s).trans ((hab s).trans (he _)))
    show F.symm (K k _) = _
    rw [h, (K k).apply_symm_apply, F.symm_apply_apply]
  have hsnd : Circle.degree (ContinuousMap.snd.comp v) =
      Circle.degree (ContinuousMap.const Circle 1) := by
    rw [Circle.degree_const]
    exact degree_eq_of_unitInterval (a := b) (fun s => (congrArg Prod.snd (hv s)).symm) (by simp [hb])
  have hcurve : ∀ f : C(Circle, Circle), Circle.degree (ContinuousMap.fst.comp v) =
      Circle.degree f → L.Represents (μ.comp f) := fun f hf => by
    obtain ⟨H⟩ := homotopic_prodMk hf hsnd
    refine hL.of_homotopicWith ⟨⟨⟨⟨fun p => (K k).symm (F (H p)), by fun_prop⟩, fun θ => ?_,
      fun θ => ?_⟩, fun t θ => ⟨k, ((K k).symm _).2⟩⟩⟩
    · simp [v]
    · simp [hμF]
  rcases ha with ha | ha
  · exact ⟨L, hcurve (.id _) (by
      rw [Circle.degree_id]
      exact degree_eq_of_unitInterval (a := a) (fun s => (congrArg Prod.fst (hv s)).symm)
        (by simp [ha]))⟩
  · refine ⟨L.reverse, ?_⟩
    have h := (hcurve ⟨fun θ => θ⁻¹, continuous_inv⟩ (by
      have h := Circle.degree_zpow (-1)
      simp only [zpow_neg_one] at h
      rw [h]
      exact degree_eq_of_unitInterval (a := a) (fun s => (congrArg Prod.fst (hv s)).symm)
        (by simp [ha]))).reverse
    convert h
    ext θ
    simp

end TuraevViro.GluedTetrahedra

end
