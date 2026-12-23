/-
Trajectories of the perturbed Chern-Simons functional over some charts of a bifold atlas.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.CriticalPoints
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.DecayingSections

/-!
# Trajectories and the charts of an atlas

A path of connections is a trajectory of the perturbed Chern-Simons functional exactly if its
restriction to some charts which cover is.

## Main results

* `InstantonWeb.isFlowLine_part_iff`: restrictions of trajectories.
* `InstantonWeb.exists_isFlowLine_part`: all trajectories over some charts are restrictions.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis GaugeAnalysis.WebProductCylinder

noncomputable section

namespace InstantonWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {S U w : Set M} {A : BifoldAtlas 3 I M S}
  {ι : Type} {κ : ι → A.Index} {hκ : A.Covers κ} {hi : κ.Injective} {Q : BifoldBundle A}
  {α β : FrameOneForm A} {B : ℝ → FrameOneForm A} {L : SpinLift Q (U \ (S ∪ w))}
  {L' : SpinLift (Q.part hκ) (U \ (S ∪ w))}
  (hL : (L'.ofPart hi).IsCompatible L (U \ (S ∪ w)) fun _ _ => 1) (π : Perturbation A U w)
  (g : BifoldMetric A) (ho : A.IsOriented)

omit [IsManifold I ∞ M] [T2Space M] in
/-- A path of connections is smooth exactly if its difference to a connection is. -/
theorem isSmoothPath_sub_iff (hα : Q.IsConnection α) :
    IsSmoothPath univ (fun t => ((0 : FrameZeroForm A), B t - α)) ↔ ∀ i μ,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i) := by
  have h : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => α i p.2 μ) (univ ×ˢ A.domain i) :=
    fun i μ => (hα.1 i μ).comp contDiffOn_snd fun _ hp => hp.2
  exact ⟨fun hs i μ => (((hs i).2 μ).add (h i μ)).congr fun _ _ => (sub_add_cancel _ _).symm,
    fun hs i => ⟨contDiffOn_const, fun μ => (hs i μ).sub (h i μ)⟩⟩

include ho in
/-- The gradient equation holds for a smooth path of connections if it does over some charts. -/
theorem deriv_add_vectorField_eq_zero (hB : ∀ t, Q.IsConnection (B t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i))
    (hκ : A.Covers κ) {t : ℝ} (h : ∀ j μ, ∀ x ∈ A.domain (κ j),
      deriv (fun s => B s (κ j) x μ) t + vectorField g π L (B t) (κ j) x μ = 0)
    (i : A.Index) (μ : Fin 3) (x : Coord 3) (hx : x ∈ A.domain i) :
    deriv (fun s => B s i x μ) t + vectorField g π L (B t) i x μ = 0 := by
  have h1 := isOneForm_deriv (fun s => isOneForm_sub (hB s) (hB t))
    (fun i μ => ((isSmoothPath_sub_iff (hB t)).2 hs i).2 μ) t
  have h2 := isOneForm_add h1 (Supplements.isOneForm_vectorField g ho π L (hB t))
  have h3 : ∀ i, ∀ x ∈ A.domain i, ∀ μ, deriv (fun s => (B s - B t) i x μ) t +
      (A.domain i).indicator (vectorField g π L (B t) i) x μ =
        deriv (fun s => B s i x μ) t + vectorField g π L (B t) i x μ := fun i x hx μ => by
    rw [indicator_of_mem hx]
    exact congrArg (· + _) (deriv_sub_const _)
  rw [← h3 i x hx]
  exact congrFun (h2.eq_zero_of_part hκ fun j y hy _ =>
    funext fun ν => (h3 _ y hy ν).trans (h j ν y hy)) μ

include hL ho in
/-- **A path of connections is a trajectory exactly if its restriction is.** -/
theorem isFlowLine_part_iff (hB : ∀ t, Q.IsConnection (B t)) (hα : Q.IsConnection α)
    (hβ : Q.IsConnection β) : IsFlowLine (g.part hκ) (π.onAtlas (A.part hκ)) L' (α ∘ κ) (β ∘ κ)
      (fun t => B t ∘ κ) ↔ IsFlowLine g π L α β B := by
  have hu : ∀ {γ : FrameOneForm A}, Q.IsConnection γ → ∀ T : Set ℝ, _ := fun {γ} hγ T =>
    isExpSmall_partPath_iff (hκ := hκ) (T := T) (u := fun t => ((0 : FrameZeroForm A), B t - γ))
      fun t => ⟨(pairForms Q).zero_mem.1, isOneForm_sub (hB t) hγ⟩
  constructor
  · rintro ⟨-, hs, h, hl, hr⟩
    obtain ⟨hs', hl'⟩ := (hu hα _).1 ⟨(isSmoothPath_sub_iff (hα.part hκ)).2 hs, hl⟩
    have hs'' := (isSmoothPath_sub_iff hα).1 hs'
    have hr' := (hu hβ _).1 ⟨(isSmoothPath_sub_iff (hβ.part hκ)).2 hs, hr⟩
    refine ⟨hB, hs'', fun t => deriv_add_vectorField_eq_zero π g ho hB hs'' hκ
      fun j μ x hx => ?_, hl', hr'.2⟩
    have h1 := h t j μ x hx
    rwa [vectorField_part (hB t) hL π g] at h1
  · rintro ⟨-, hs, h, hl, hr⟩
    refine ⟨fun t => (hB t).part hκ, fun j => hs (κ j), fun t j μ x hx => ?_,
      ((hu hα _).2 ⟨(isSmoothPath_sub_iff hα).2 hs, hl⟩).2,
      ((hu hβ _).2 ⟨(isSmoothPath_sub_iff hβ).2 hs, hr⟩).2⟩
    rw [vectorField_part (hB t) hL π g]
    exact h t (κ j) μ x hx

include hL ho in
/-- **Every trajectory over some charts is a restriction.** -/
theorem exists_isFlowLine_part (hα : Q.IsConnection α) (hβ : Q.IsConnection β)
    {B' : ℝ → FrameOneForm (A.part hκ)} (h : IsFlowLine (g.part hκ) (π.onAtlas (A.part hκ)) L'
      (α ∘ κ) (β ∘ κ) B') :
    ∃ B : ℝ → FrameOneForm A, IsFlowLine g π L α β B ∧ (fun t => B t ∘ κ) = B' := by
  choose B hB hB' using fun t => exists_isConnection_part (h.1 t)
  have e : (fun t => B t ∘ κ) = B' := funext hB'
  exact ⟨B, (isFlowLine_part_iff hL π g ho hB hα hβ).1 (e ▸ h), e⟩

end InstantonWeb
