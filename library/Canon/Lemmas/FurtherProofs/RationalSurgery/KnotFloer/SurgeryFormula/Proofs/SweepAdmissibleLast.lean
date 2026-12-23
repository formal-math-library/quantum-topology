/-
The quadruple of the last step of a sweep is admissible.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepLastValues
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepPurity
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.WaveQuadrupleVanish

/-!
# Admissibility of the last step of a sweep

Let a periodic domain of the lower circles, the second family, the pushed family and the cores
that is zero at `w` have no negative values, and `J`, `k`, `M` be its jumps along the three curves.
Right of all strands below the meridian its value is `q J`, at `z` it is `M` and inside the finger
it is `k + j J` for some `j ≤ q`.  The degrees of the three curves are `N`, one and one, so
`N J + k + M = 0`, and for `q < N` all three jumps are zero: the quadruple is admissible.

Ozsváth and Szabó, *Knot Floer homology and rational surgeries*, Section 4.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.isAdmissible_last`: the quadruple is admissible.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : WindingFrame S (t + 1)}

omit [Nonempty S] in
/-- **The core of the meridian has degree one.** -/
theorem degree_comp_core :
    Circle.degree (F.map.comp ⟨F.core F.μ, F.isCurveFamily_core.continuous F.μ⟩) = 1 := by
  obtain ⟨L, hL⟩ := exists_isCircleLift F.map (F.isCurveFamily_core.continuous F.μ)
  have h1 : L (0 + 2 * π) = L 0 + if F.μ = F.μ then 2 * π else 0 := F.degree_core F.μ L hL 0
  have h2 := IsCircleLift.add_two_pi (f := F.map)
    (c := ⟨F.core F.μ, F.isCurveFamily_core.continuous F.μ⟩) hL 0
  rw [if_pos rfl, h2, add_right_inj] at h1
  have h3 : ((Circle.degree (F.map.comp ⟨F.core F.μ, F.isCurveFamily_core.continuous F.μ⟩) : ℤ) :
      ℝ) = 1 := mul_right_cancel₀ Real.two_pi_pos.ne' (by rw [one_mul]; exact h1)
  exact_mod_cast h3

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ κ ν : ℝ} {γ δ : Circle → S} {i : ℤ}
  {Z : Set S} {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} {Λ : ℝ → ℝ} {ρ : ℝ}

omit [Nonempty S] in
/-- The pushed curve has degree one. -/
theorem IsFingerPush.degree_comp_pushed (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hq : 0 < q)
    (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hκ : 0 ≤ κ) (hν : 0 < ν) (hκν : κ + ν < 1 / 8)
    (c : C(Circle, S)) (hc : ⇑c = ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) :
    Circle.degree (F.map.comp c) = 1 := by
  obtain ⟨-, hgs, hgp⟩ := moveHeight_spec κ ν F.s₀
  have hlow : Continuous (graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) :=
    ((F.isBand F.μ).isSmoothEmbedding_graph hgs hgp fun s =>
      ((moveHeight_mem hκ hν.le hκν F.s₀ s).2.1).trans (by norm_num)).isEmbedding.continuous
  obtain ⟨H, hH, h0, h1⟩ := P.exists_pushed_homotopy hq hδ hδ1 hν (by linarith)
  rw [degree_comp_eq_of_homotopy hH (γ := ⟨_, hlow⟩) (γ' := c) (congrFun h0)
    (fun z => (congrFun h1 z).trans (congrFun hc.symm z)) F.map]
  exact (degree_comp_graphCircle (F.isBand F.μ) hgs.continuous hgp
    (γ := ⟨F.core F.μ, F.isCurveFamily_core.continuous F.μ⟩) rfl rfl F.map).trans degree_comp_core

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hGb : IsCurveBand T ι q Λ ρ G)
  (hκ : 0 ≤ κ) (hν : 0 < ν) (hκν : κ + ν < 1 / 16)
  (hfree : ∀ j, ∀ y ∈ Icc F.s₀ (F.s₀ + π), y ∉ F.level F.μ j)
  (hrad : ∀ r : ℝ, |r| ≤ 1 / 4 → F.band F.μ (F.s₀, r) ∈ Z)
  (hlev : ∀ j, ∀ s ∈ F.level F.μ j, ∀ θ ∈ Icc (-(1 / 4) : ℝ) 0, F.band F.μ (s, θ) ∈ Z)
  {d : ℕ} {cs : Fin d → Circle → S} {Q Kc C : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S}
  {z : Finset S} {p : S} {R : Set ℝ}
  (Pic : IsFarPicture F cs Q Kc C circ lo hi ch qf z p R)
  (Gap : IsFarGap T φT ι F σ (Kc ∪ C) R η) (hKC : Kc ∪ C ⊆ Z)
  (hquad : ∀ᶠ s in 𝓝[>] F.s₀, F.band F.μ (s, -(15 / 16)) ∈
    connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet cs)) p)

include D P hGb hκ hν hκν hfree hrad hlev Pic Gap hKC hquad

/-- **The last quadruple is admissible** read at `w`, if the degree of the second curve is above
`q`. -/
theorem isAdmissible_last
    (Wq : IsWaveQuadruple F ![(1 / 4, 0), lowWave, 0]
      ![δ, ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀), F.core F.μ])
    {Hδ : ℝ → ℝ} (hH : IsCircleLift F.map δ Hδ)
    (hdeg : ∀ y, Hδ (y + 2 * π) = Hδ y + ((n + q * m : ℤ) : ℝ) * (2 * π))
    (hqN : (q : ℤ) < n + q * m)
    (hw : ∀ j, F.wPoint ∉ circleSet (waveFamilies F ![(1 / 4, 0), lowWave, 0]
      ![δ, ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀), F.core F.μ] j)) :
    (Wq.diagram F.wPoint hw).IsAdmissible := by
  have := F.isOfType.compactSpace
  have := F.isOfType.t2Space
  have hq := D.second.strands.pos
  have hκν8 : κ + ν < 1 / 8 := by linarith
  set Cu := ⋃ j, circleSet (waveFamilies F ![(1 / 4, 0), lowWave, 0]
    ![δ, ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀), F.core F.μ] j) with hCu
  -- the radius of the longitude
  have hrl : ∀ {r : ℝ}, |r| ≤ 1 / 4 → F.band F.μ (F.s₀, r) ∉ circleSet F.lower ∧
      F.band F.μ (F.s₀, r) ∉ circleSet (fractionalFamily F δ) ∧
      F.band F.μ (F.s₀, r) ∉ circleSet (pushedFamily F κ ν e) := fun {r} hr =>
    ⟨fun h => D.segment_notMem hr (Or.inl (Or.inl h)),
      fun h => D.segment_notMem hr (Or.inr h),
      (P.radius_notMem_pushed hκ hν hκν8 hr (hrad r hr)).2⟩
  have hrC : ∀ {r : ℝ}, |r| ≤ 1 / 4 → r ≠ 0 → F.band F.μ (F.s₀, r) ∉ Cu := fun {r} hr hr0 => by
    obtain ⟨h1, h2, h3⟩ := hrl hr
    exact notMem_iUnion_last (fun h => h.elim (fun h => h.elim h1 h3)
      (F.band_notMem_core (j := F.μ) (p := (F.s₀, r)) (hr.trans_lt (by norm_num)) hr0)) h2
  refine Wq.isAdmissible_of_hasJump_zero Pic
    (D.disjoint_compact_last P hκ hν hκν8 Pic Gap hKC) hquad (θ := -(1 / 4)) (by norm_num)
    (hrC (by norm_num) (by norm_num)) fun f hf hpos => ?_
  have hfw : f F.wPoint = 0 := (hf 0).2.1 _ ⟨(0 : Fin 1), rfl⟩
  have hconst := Wq.apply_eq_of_mem_component hf
  choose A hA using Wq.exists_hasJump_curve hf
  have hsub : Cu ⊆ circleSet F.lower ∪ circleSet (pushedFamily F κ ν e) ∪ circleSet F.core ∪
      circleSet (fractionalFamily F δ) := fun x hx => by
    by_contra h
    exact notMem_iUnion_last (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h')) hx
  -- at the basepoints
  have hM : f F.zPoint = A 2 := by
    have h0 : F.core F.μ (Circle.exp F.s₀) = F.band F.μ (F.s₀, 0) := F.core_exp _ _
    obtain ⟨h1, h2, h3⟩ := hrl (show |(0 : ℝ)| ≤ 1 / 4 by norm_num)
    have hloc : ∀ᶠ y in 𝓝 (F.band F.μ (F.s₀, 0)), y ∈ Cu → y ∈ range (F.core F.μ) := by
      filter_upwards [eventually_mem_member F.isCurveFamily_core (k := F.μ)
        (((DomainBoundary.isClosed_curves F.isCurveFamily_lower).union
          (DomainBoundary.isClosed_curves (P.isCurveFamily_pushed hκ hν hκν8))).union
          (DomainBoundary.isClosed_curves D.second.isCurveFamily_family))
        ⟨Circle.exp F.s₀, h0⟩ (fun h => h.elim (fun h => h.elim h1 h3) h2)] with y hy hyC
      refine hy ?_
      rcases hsub hyC with ((h | h) | h) | h
      exacts [Or.inl (Or.inl (Or.inl h)), Or.inl (Or.inl (Or.inr h)), Or.inr h, Or.inl (Or.inr h)]
    have h := F.sub_eq_of_hasJump_core_segment Wq.isClosed_families hconst
      (hA 2 F.s₀ (by
        change F.core F.μ (Circle.exp F.s₀) ∉ _
        rw [h0]
        exact notMem_other_last 2 h1 (fun _ => h2) (fun _ => h3) fun e => absurd rfl e))
      hloc fun r hr hr0 => hrC hr hr0
    linarith
  have hrow0 : f (F.band F.μ (F.s₀, -(1 / 16))) = 0 := by
    rw [← hfw]
    have hsub' : (fun r => F.band F.μ (F.s₀, r)) '' Icc (-(1 / 4)) (-(1 / 16)) ⊆ Cuᶜ := by
      rintro _ ⟨r, hr, rfl⟩
      exact hrC (abs_le.2 ⟨hr.1, by linarith [hr.2]⟩) (by linarith [hr.2])
    exact hconst _ (hsub' ⟨-(1 / 4), ⟨le_rfl, by norm_num⟩, rfl⟩) _
      ((isPreconnected_Icc.image _ ((F.isBand F.μ).contMDiff.continuous.comp
        (by fun_prop)).continuousOn).subset_connectedComponentIn
          ⟨-(1 / 4), ⟨le_rfl, by norm_num⟩, rfl⟩ hsub' ⟨-(1 / 16), ⟨by norm_num, le_rfl⟩, rfl⟩)
  -- the row and the tip
  have hJ : ∀ y, δ (Circle.exp y) ∉
      circleSet F.lower ∪ circleSet (pushedFamily F κ ν e) ∪ circleSet F.core →
      HasJump f δ y (A 0) := fun y hy => hA 0 y (notMem_other_last 0
    (fun h => hy (Or.inl (Or.inl h))) (fun e => absurd rfl e) (fun _ h => hy (Or.inl (Or.inr h)))
    fun _ h => hy (Or.inr h))
  have hk : ∀ y, (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) (Circle.exp y) ∉
      circleSet F.lower ∪ circleSet F.core ∪ circleSet (fractionalFamily F δ) →
      HasJump f (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) y (A 1) := fun y hy =>
    hA 1 y (notMem_other_last 1 (fun h => hy (Or.inl (Or.inl h))) (fun _ h => hy (Or.inr h))
      (fun e => absurd rfl e) fun _ h => hy (Or.inl (Or.inr h)))
  have hright : 0 ≤ (q : ℤ) * A 0 := by
    obtain ⟨h1, h2⟩ := D.strand_mem_row (r := q) (by positivity) le_rfl
    have hv := D.row_value P hGb hκ hν hκν hfree Wq.isClosed_families hsub hconst hJ (r := q) le_rfl
    rw [hrow0, zero_add] at hv
    rw [← hv]
    refine hpos _ (notMem_iUnion_last (D.row_notMem P hκ hν hκν8 hfree ⟨h1, h2⟩
      ⟨by linarith, by norm_num⟩ (D.band_notMem_box hκ hν hκν8 hGb ⟨by norm_num, by norm_num⟩))
      fun h => ?_)
    obtain ⟨r, -, hr, he⟩ := D.exists_of_row_mem ⟨h1, h2⟩ (by norm_num) h
    have : (r : ℝ) + 1 ≤ q := by exact_mod_cast (show r + 1 ≤ (q : ℤ) by omega)
    nlinarith [D.width_pos]
  obtain ⟨r, hr, pi, po, hpi, hout, hin⟩ :=
    D.exists_tip_values P hGb hκ hν hκν hfree Wq.isClosed_families hsub hconst hJ hlev hk
  rw [hrow0, zero_add] at hout
  have hpi0 : 0 ≤ f pi := hpos pi hpi
  have hz0 : 0 ≤ A 2 := hM ▸ hpos _ (hrC (by norm_num) (by norm_num))
  -- the degrees
  obtain ⟨H₁, hH₁⟩ := exists_isCircleLift F.map (Wq.smooth 1).isEmbedding.continuous
  obtain ⟨H₂, hH₂⟩ := exists_isCircleLift F.map (Wq.smooth 2).isEmbedding.continuous
  have hd1 : ∀ y, H₁ (y + 2 * π) = H₁ y + ((1 : ℤ) : ℝ) * (2 * π) := fun y => by
    have h := IsCircleLift.add_two_pi (f := F.map)
      (c := ⟨_, (Wq.smooth 1).isEmbedding.continuous⟩) hH₁ y
    rwa [P.degree_comp_pushed hq D.second.frame.pos D.second.frame.le_one hκ hν hκν8
      ⟨_, (Wq.smooth 1).isEmbedding.continuous⟩ rfl] at h
  have hd2 : ∀ y, H₂ (y + 2 * π) = H₂ y + ((1 : ℤ) : ℝ) * (2 * π) := fun y => by
    have h := IsCircleLift.add_two_pi (f := F.map)
      (c := ⟨_, (Wq.smooth 2).isEmbedding.continuous⟩) hH₂ y
    have hcore : Circle.degree (F.map.comp ⟨_, (Wq.smooth 2).isEmbedding.continuous⟩) = 1 :=
      degree_comp_core
    rwa [hcore] at h
  have hsum := Wq.sum_jump_mul_degree hf hA (H := ![Hδ, H₁, H₂])
    (fun j => by fin_cases j; exacts [hH, hH₁, hH₂]) (n := ![n + q * m, 1, 1])
    (fun j y => by fin_cases j; exacts [hdeg y, hd1 y, hd2 y])
  simp only [Fin.sum_univ_three, Matrix.cons_val] at hsum
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
  have hA0 : 0 ≤ A 0 := nonneg_of_mul_nonneg_right hright hq0
  have hr1 : (r : ℤ) + 1 ≤ q := by omega
  have hN : 0 ≤ (n + q * m - (r + 1) - 1) * A 0 := mul_nonneg (by omega) hA0
  have hk0 : A 0 = 0 := by nlinarith
  rw [hk0, mul_zero] at hout
  rw [hk0, zero_mul] at hsum
  have hA2 : A 2 = 0 := by linarith
  have hA1 : A 1 = 0 := by linarith
  exact ⟨fun j y hy => by
    have h := hA j y hy
    have hj : A j = 0 := by fin_cases j <;> assumption
    rwa [hj] at h, hfw⟩

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
