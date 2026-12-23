/-
Attaching tubes to a closed manifold.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.FieldTheoryResults.RTDefect.SheetUnion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Attaching tubes

From a closed manifold `N` and disjoint balls `D (z, true)` and `D (z, false)`, two for every `z`,
comes the closed manifold in which the boundary spheres of the two balls with the same `z` are
joined by a tube.  The tube is a shell about the unit sphere: its outside is glued to a shell about
the first ball, its inside, after the inversion in the unit sphere, to one about the second.

## Main definitions

* `FurtherTheory.Disorientation.shell`: the shell.
* `FurtherTheory.Disorientation.outside`: what is left of `N`.

## Main result

* `FurtherTheory.Disorientation.exists_tubes`.
-/

open Set Function Topology Module Manifold Filter Metric TopologicalSpace FieldTheoryResults.RTDefect
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Disorientation

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (E) in
/-- The open shell between the spheres of radius `1 / 2` and `2`. -/
def shell : Opens E :=
  ⟨{x | 2⁻¹ < ‖x‖ ∧ ‖x‖ < 2}, (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)⟩

/-- The inversion turns the inside of the shell out. -/
def turn (x : E) : E := if 1 < ‖x‖ then x else EuclideanGeometry.inversion 0 1 x

theorem norm_inversion (x : E) : ‖EuclideanGeometry.inversion (0 : E) 1 x‖ = ‖x‖⁻¹ := by
  simpa using EuclideanGeometry.dist_inversion_center (0 : E) x 1

theorem one_lt_norm_turn {x : E} (hx : x ∈ shell E) (h : ‖x‖ ≠ 1) :
    1 < ‖turn x‖ ∧ ‖turn x‖ < 2 := by
  obtain ⟨h1, h2⟩ := hx
  have h0 : 0 < ‖x‖ := (by norm_num : (0 : ℝ) < 2⁻¹).trans h1
  rw [turn]
  split_ifs with h3
  · exact ⟨h3, h2⟩
  · rw [norm_inversion]
    refine ⟨(one_lt_inv₀ h0).2 (lt_of_le_of_ne (not_lt.1 h3) h), ?_⟩
    rw [← inv_inv (2 : ℝ)]
    exact (inv_lt_inv₀ h0 (by norm_num)).2 h1

theorem isLocalDiffeomorphAt_inversion {x : E} (hx : x ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (EuclideanGeometry.inversion (0 : E) 1) x :=
  have hne : MapsTo (EuclideanGeometry.inversion (0 : E) 1) {0}ᶜ {0}ᶜ := fun _ hy h =>
    hy ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 h)
  have hsm : ContDiffOn ℝ ∞ (EuclideanGeometry.inversion (0 : E) 1) {0}ᶜ := fun _ hy =>
    (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hy).contDiffWithinAt
  ⟨{ toFun := EuclideanGeometry.inversion 0 1
     invFun := EuclideanGeometry.inversion 0 1
     source := {0}ᶜ
     target := {0}ᶜ
     map_source' := fun _ h => hne h
     map_target' := fun _ h => hne h
     left_inv' := fun y _ => EuclideanGeometry.inversion_inversion 0 one_ne_zero y
     right_inv' := fun y _ => EuclideanGeometry.inversion_inversion 0 one_ne_zero y
     open_source := isOpen_compl_singleton
     open_target := isOpen_compl_singleton
     contMDiffOn_toFun := hsm.contMDiffOn
     contMDiffOn_invFun := hsm.contMDiffOn }, hx, fun _ _ => rfl⟩

/-- Off the unit sphere, `turn` is the identity or the inversion near every point. -/
theorem turn_eventuallyEq {x : E} (h : ‖x‖ ≠ 1) :
    (∀ᶠ y in 𝓝 x, decide (1 < ‖y‖) = decide (1 < ‖x‖)) ∧
      turn =ᶠ[𝓝 x] if 1 < ‖x‖ then id else EuclideanGeometry.inversion 0 1 := by
  have key : ∀ᶠ y in 𝓝 x, (1 < ‖y‖ ↔ 1 < ‖x‖) := by
    rcases h.lt_or_gt with h | h
    · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
      exact iff_of_false (lt_asymm hy) (lt_asymm h)
    · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
      exact iff_of_true hy h
  refine ⟨key.mono fun y hy => decide_eq_decide.2 hy, key.mono fun y hy => ?_⟩
  rw [turn]
  simp only [hy]
  split_ifs <;> rfl

theorem isLocalDiffeomorphAt_turn {x : E} (h0 : x ≠ 0) (h : ‖x‖ ≠ 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ turn x := by
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq ?_ (turn_eventuallyEq h).2.symm
  split_ifs
  · exact (Diffeomorph.refl 𝓘(ℝ, E) E ∞).isLocalDiffeomorph x
  · exact isLocalDiffeomorphAt_inversion h0

variable {N : Type} [TopologicalSpace N] {Z : Type} (D : Z × Bool → E → N)

variable [FiniteDimensional ℝ E] [T2Space N] [Finite Z]

/-- What is left of the manifold when the closed balls are taken out. -/
def outside (hD : ∀ k, Continuous (D k)) : Opens N :=
  ⟨(⋃ k, D k '' closedBall 0 1)ᶜ, by
    have : ProperSpace E := FiniteDimensional.proper_real E
    exact (isClosed_iUnion_of_finite fun k =>
      ((isCompact_closedBall 0 1).image (hD k)).isClosed).isOpen_compl⟩

attribute [local instance] sigmaChartedSpace

variable [ChartedSpace E N]

/-- **Attaching tubes.**  For disjoint balls `D k` in a closed manifold, the shells with index `z`
can be glued to what is left when the balls are taken out: the outside of a shell to a shell about
`D (z, true)`, and the inside, inverted, to one about `D (z, false)`.  The result is closed. -/
theorem exists_tubes [CompactSpace N] [Nontrivial E] [Nonempty Z]
    (hD : ∀ k, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (D k))
    (hi : InjOn (fun p : (Z × Bool) × E => D p.1 p.2) (univ ×ˢ ball 0 2)) :
    ∃ G : OpenGluing (Σ _ : Z, shell E) (outside D fun k => (hD k).contMDiff.continuous),
      (∀ a, a ∈ G.U ↔ ‖(a.2 : E)‖ ≠ 1) ∧
      (∀ a, ‖(a.2 : E)‖ ≠ 1 → (G.σ a : N) = D (a.1, decide (1 < ‖(a.2 : E)‖)) (turn a.2)) ∧
      G.IsSmooth 𝓘(ℝ, E) ∞ ∧ T2Space G.Space ∧ CompactSpace G.Space := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_real E
  let _ := isManifold_sigmaChartedSpace (fun _ : Z => shell E) 𝓘(ℝ, E) (n := ∞)
  have hc : ∀ k, Continuous (D k) := fun k => (hD k).contMDiff.continuous
  let W := outside D hc
  have hi' : ∀ {k l : Z × Bool} {x y : E}, ‖x‖ < 2 → ‖y‖ < 2 → D k x = D l y → k = l ∧ x = y :=
    fun {k l x y} hx hy h => Prod.ext_iff.1 (hi (x₁ := (k, x)) (x₂ := (l, y))
      ⟨mem_univ _, mem_ball_zero_iff.2 hx⟩ ⟨mem_univ _, mem_ball_zero_iff.2 hy⟩ h)
  have hW : ∀ k x, 1 < ‖x‖ → ‖x‖ < 2 → D k x ∈ W := fun k x h1 h2 h => by
    obtain ⟨l, y, hy, hxy⟩ := mem_iUnion.1 h
    rw [mem_closedBall_zero_iff] at hy
    obtain ⟨-, rfl⟩ := hi' (hy.trans_lt one_lt_two) h2 hxy
    exact h1.not_ge hy
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 3 / 2 := by
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    exact ⟨(3 / 2 * ‖e‖⁻¹) • e, by simp [norm_smul, he]⟩
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  let σ : (Σ _ : Z, shell E) → W := fun a =>
    if h : ‖(a.2 : E)‖ ≠ 1 then ⟨D (a.1, decide (1 < ‖(a.2 : E)‖)) (turn a.2),
      hW _ _ (one_lt_norm_turn a.2.2 h).1 (one_lt_norm_turn a.2.2 h).2⟩
    else ⟨D (z₀, true) e, hW _ _ (by rw [he]; norm_num) (by rw [he]; norm_num)⟩
  have hσ : ∀ a, ‖(a.2 : E)‖ ≠ 1 →
      (σ a : N) = D (a.1, decide (1 < ‖(a.2 : E)‖)) (turn a.2) := fun a ha => by
    simp only [σ, dif_pos ha]
  have hnorm : Continuous fun a : Σ _ : Z, shell E => ‖(a.2 : E)‖ :=
    continuous_sigma fun _ => continuous_norm.comp continuous_subtype_val
  let U : Opens (Σ _ : Z, shell E) := ⟨{a | ‖(a.2 : E)‖ ≠ 1}, isOpen_ne_fun hnorm continuous_const⟩
  have hinj : InjOn σ U := by
    rintro ⟨z, x⟩ hx ⟨w, y⟩ hy h
    have h1 := (hσ _ hx).symm.trans ((congrArg Subtype.val h).trans (hσ _ hy))
    obtain ⟨h2, h3⟩ := hi' (one_lt_norm_turn x.2 hx).2 (one_lt_norm_turn y.2 hy).2 h1
    obtain ⟨rfl, h4⟩ := Prod.ext_iff.1 h2
    replace h4 : 1 < ‖(x : E)‖ ↔ 1 < ‖(y : E)‖ := decide_eq_decide.1 h4
    rw [turn, turn] at h3
    simp only [h4] at h3
    refine congrArg (Sigma.mk z) (Subtype.ext ?_)
    split_ifs at h3
    · exact h3
    · exact EuclideanGeometry.inversion_injective (0 : E) one_ne_zero h3
  have hloc : ∀ a ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ σ a := by
    rintro ⟨z, x⟩ hx
    have hx0 : (x : E) ≠ 0 := fun h => by
      have := x.2.1
      rw [h, norm_zero] at this
      norm_num at this
    refine isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (isLocalDiffeomorph_subtype_val W _) (isLocalDiffeomorphAt_of_comp_right
        (isLocalDiffeomorph_sigmaMk (fun _ : Z => shell E) 𝓘(ℝ, E) z x)
        (isLocalDiffeomorphAt_congr_of_eventuallyEq
          (f := D (z, decide (1 < ‖(x : E)‖)) ∘ turn ∘ Subtype.val) ?_ ?_))
    · exact ((isLocalDiffeomorph_subtype_val (shell E) x).comp _ _
        (isLocalDiffeomorphAt_turn hx0 hx)).comp _ _ (hD _ _)
    · filter_upwards [continuous_subtype_val.continuousAt.eventually (turn_eventuallyEq hx).1,
        (isOpen_ne_fun (continuous_norm.comp continuous_subtype_val) continuous_const).mem_nhds
          (show ‖(x : E)‖ ≠ 1 from hx)] with y hy hy'
      exact (congrArg (fun b => D (z, b) (turn (y : E))) hy.symm).trans (hσ ⟨z, y⟩ hy').symm
  have : Nonempty (Σ _ : Z, shell E) := ⟨⟨z₀, e, by
    show 2⁻¹ < ‖e‖ ∧ ‖e‖ < 2
    rw [he]
    norm_num⟩⟩
  obtain ⟨G, hU, hV, hGσ, hG⟩ := OpenGluing.exists_of_isLocalDiffeomorphAt U σ hinj hloc
  -- every point of a shell about a ball is glued
  have hex : ∀ k x, 1 < ‖x‖ → ‖x‖ < 2 → ∃ a ∈ U, (σ a : N) = D k x ∧
      (‖(a.2 : E)‖ = ‖x‖ ∨ ‖(a.2 : E)‖ = ‖x‖⁻¹) := by
    rintro ⟨z, _ | _⟩ x h1 h2
    · have h3 : ‖x‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      have h4 : ‖EuclideanGeometry.inversion (0 : E) 1 x‖ = ‖x‖⁻¹ := norm_inversion x
      let a : Σ _ : Z, shell E := ⟨z, EuclideanGeometry.inversion 0 1 x, by
        show 2⁻¹ < ‖_‖ ∧ ‖_‖ < 2
        rw [h4]
        exact ⟨(inv_lt_inv₀ (by norm_num) (one_pos.trans h1)).2 h2, h3.trans one_lt_two⟩⟩
      have ha : ‖(a.2 : E)‖ ≠ 1 := by
        rw [show ‖(a.2 : E)‖ = ‖x‖⁻¹ from h4]
        exact h3.ne
      refine ⟨a, ha, (hσ a ha).trans ?_, .inr h4⟩
      have h5 : ¬ 1 < ‖(a.2 : E)‖ := by
        rw [show ‖(a.2 : E)‖ = ‖x‖⁻¹ from h4]
        exact h3.not_gt
      rw [turn, if_neg h5, decide_eq_false h5]
      exact congrArg (D (z, false)) (EuclideanGeometry.inversion_inversion 0 one_ne_zero x)
    · let a : Σ _ : Z, shell E := ⟨z, x, (by norm_num : (2 : ℝ)⁻¹ < 1).trans h1, h2⟩
      have h5 : 1 < ‖(a.2 : E)‖ := h1
      refine ⟨a, h5.ne', (hσ a h5.ne').trans ?_, .inl rfl⟩
      rw [turn, if_pos h5, decide_eq_true h5]
  have hcpt : ∀ r, IsCompact (⋃ k, D k '' closedBall 0 r) := fun r =>
    isCompact_iUnion fun k => (isCompact_closedBall 0 r).image (hc k)
  have hopen : ∀ r, IsOpen (⋃ k, D k '' ball 0 r) := fun r =>
    isOpen_iUnion fun k => (hD k).isLocalHomeomorph.isOpenMap _ isOpen_ball
  refine ⟨G, fun a => by rw [hU]; rfl, fun a ha => by rw [hGσ, hσ a ha], hG, ?_, ?_⟩
  · refine G.t2Space fun a y ha hy => ⟨{a | 2 / 3 < ‖(a.2 : E)‖ ∧ ‖(a.2 : E)‖ < 3 / 2},
      Subtype.val ⁻¹' (⋃ k, D k '' closedBall 0 (3 / 2))ᶜ,
      (isOpen_lt continuous_const hnorm).inter (isOpen_lt hnorm continuous_const),
      (hcpt _).isClosed.isOpen_compl.preimage continuous_subtype_val, ?_, ?_, ?_⟩
    · have h1 : ‖(a.2 : E)‖ = 1 := by
        rw [hU] at ha
        exact not_not.1 ha
      rw [mem_ofPred_eq, h1]
      norm_num
    · rintro h
      obtain ⟨k, x, hx, hxy⟩ := mem_iUnion.1 h
      rw [mem_closedBall_zero_iff] at hx
      have h1 : 1 < ‖x‖ := not_le.1 fun h1 => y.2 (mem_iUnion.2
        ⟨k, x, mem_closedBall_zero_iff.2 h1, hxy⟩)
      obtain ⟨b, hb, hbx, -⟩ := hex k x h1 (hx.trans_lt (by norm_num))
      refine hy (show y ∈ (G.V : Set W) from ?_)
      rw [hV]
      exact ⟨b, hb, Subtype.ext (hbx.trans hxy)⟩
    · rintro b ⟨h1, h2⟩ hb h
      rw [hU] at hb
      refine h (mem_iUnion.2 ⟨(b.1, decide (1 < ‖(b.2 : E)‖)), turn b.2, ?_, ?_⟩)
      · rw [mem_closedBall_zero_iff, turn]
        split_ifs
        · exact h2.le
        · rw [norm_inversion, inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
      · rw [hGσ, hσ b hb]
  · refine G.compactSpace (K₁ := {a | 2 / 3 ≤ ‖(a.2 : E)‖ ∧ ‖(a.2 : E)‖ ≤ 3 / 2})
      (K₂ := Subtype.val ⁻¹' (⋃ k, D k '' ball 0 (5 / 4))ᶜ) ?_ ?_ ?_ ?_
    · have h1 : IsCompact {x : shell E | 2 / 3 ≤ ‖(x : E)‖ ∧ ‖(x : E)‖ ≤ 3 / 2} := by
        refine (IsInducing.subtypeVal.isCompact_preimage_iff
          (K := {x : E | 2 / 3 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2}) ?_).2 ?_
        · rintro x ⟨h1, h2⟩
          exact ⟨⟨x, by linarith, by linarith⟩, rfl⟩
        · refine (isCompact_closedBall (0 : E) (3 / 2)).of_isClosed_subset
            ((isClosed_le continuous_const continuous_norm).inter
              (isClosed_le continuous_norm continuous_const)) fun x hx => ?_
          exact mem_closedBall_zero_iff.2 hx.2
      refine (isCompact_iUnion fun z : Z => h1.image
        (continuous_sigmaMk (σ := fun _ : Z => shell E) (i := z))).of_isClosed_subset
        ((isClosed_le continuous_const hnorm).inter (isClosed_le hnorm continuous_const)) ?_
      rintro ⟨z, x⟩ hx
      exact mem_iUnion.2 ⟨z, x, hx, rfl⟩
    · refine (IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 (hopen _).isClosed_compl.isCompact
      intro y hy
      refine ⟨⟨y, fun h => hy ?_⟩, rfl⟩
      obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨k, x, closedBall_subset_ball (by norm_num) hx, rfl⟩
    · intro a
      by_cases ha : 2 / 3 ≤ ‖(a.2 : E)‖ ∧ ‖(a.2 : E)‖ ≤ 3 / 2
      · exact .inl ha
      · have h1 : ‖(a.2 : E)‖ ≠ 1 := fun h => ha (by rw [h]; norm_num)
        refine .inr ⟨by rw [hU]; exact h1, fun h => ha ?_⟩
        obtain ⟨k, x, hx, hxy⟩ := mem_iUnion.1 h
        rw [mem_ball_zero_iff] at hx
        rw [hGσ, hσ a h1] at hxy
        obtain ⟨-, rfl⟩ := hi' (hx.trans (by norm_num)) (one_lt_norm_turn a.2.2 h1).2 hxy
        have h0 : 0 < ‖(a.2 : E)‖ := (by norm_num : (0 : ℝ) < 2⁻¹).trans a.2.2.1
        rw [turn] at hx
        split_ifs at hx with h2
        · constructor <;> linarith
        · rw [norm_inversion, inv_lt_comm₀ h0 (by norm_num)] at hx
          constructor <;> linarith
    · intro y
      by_cases hy : (y : N) ∈ ⋃ k, D k '' ball 0 (5 / 4)
      · obtain ⟨k, x, hx, hxy⟩ := mem_iUnion.1 hy
        rw [mem_ball_zero_iff] at hx
        have h1 : 1 < ‖x‖ := not_le.1 fun h1 => y.2 (mem_iUnion.2
          ⟨k, x, mem_closedBall_zero_iff.2 h1, hxy⟩)
        obtain ⟨b, hb, hbx, hn⟩ := hex k x h1 (hx.trans (by norm_num))
        obtain rfl : G.σ b = y := Subtype.ext ((congrArg _ (congrFun hGσ b)).trans (hbx.trans hxy))
        have hb' : b ∈ G.U := by rwa [hU]
        refine .inr ⟨G.σ_mem b hb', ?_⟩
        rw [G.τ_σ b hb', mem_ofPred_eq]
        rcases hn with hn | hn <;> rw [hn]
        · constructor <;> linarith
        · have h0 := one_pos.trans h1
          constructor
          · rw [le_inv_comm₀ (by norm_num) h0]
            linarith
          · rw [inv_le_comm₀ h0 (by norm_num)]
            linarith
      · exact .inl hy

end FurtherTheory.Disorientation
