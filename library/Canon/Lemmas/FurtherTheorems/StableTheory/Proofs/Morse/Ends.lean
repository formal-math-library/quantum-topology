/-
The ends of a bordism as levels of a function.
-/
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Height
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.LevelMap

/-!
# The ends as levels

The level of a function near an end of a bordism, where the function is the collar coordinate, is
the end.

## Main results

* `FurtherTheorems.StableTheory.isLevel_of_collar`: the level.
* `FurtherTheorems.StableTheory.isLevel_inCollar`, `FurtherTheorems.StableTheory.isLevel_outCollar`: the
  two ends of a bordism.
-/

open Set Function Filter BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.StableTheory

variable {m : ℕ}

/-- The half line is parametrised positively. -/
theorem preservesAt_halfLineMk_add {a s : ℝ} (h : 0 < a + s) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun s => Manifold.halfLineMk (a + s)) s ∧
      Manifold.lineOrientation.PreservesAt halfLine (fun s => Manifold.halfLineMk (a + s)) s := by
  have h1 : HasDerivAt (fun s => a + s) 1 s := (hasDerivAt_id s).const_add a
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun s => Manifold.halfLineMk (a + s)) s :=
    MDifferentiableAt.comp (g := Manifold.halfLineMk) s
      (Manifold.hasMFDerivAt_halfLineMk h).mdifferentiableAt h1.differentiableAt.mdifferentiableAt
  refine ⟨h2, Manifold.Orientation.PreservesAt.of_comp_left (Manifold.preservesAt_halfLineCoord _)
    ((Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos h1 one_pos _).congr_of_eventuallyEq
      ?_) (Manifold.hasMFDerivAt_halfLineCoord _).mdifferentiableAt h2⟩
  filter_upwards [(continuous_const_add a).continuousAt.eventually (lt_mem_nhds h)] with t ht
  exact (Manifold.halfLineCoord_mk_of_nonneg (le_of_lt ht)).symm

/-- **A level in a collar.** -/
theorem isLevel_of_collar {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {g : X → ℝ} {L : ClosedOrientedManifold m}
    {c : EuclideanHalfSpace 1 × L.carrier → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hi : Injective c)
    (ho : (halfLine.prod L.orientation).Preserves o c) {a δ : ℝ} (ha : 0 < a) (haδ : a < δ)
    (hg : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < δ → g (c p) = p.1.1 0)
    (hex : ∀ x, g x < δ → ∃ p, p.1.1 0 = g x ∧ c p = x) :
    IsLevel o (fun x => g x - a) L (fun p => c (Manifold.halfLineMk (a + p.1), p.2))
      (min a (δ - a)) := by
  have hs : ∀ {s : ℝ}, |s| < min a (δ - a) → 0 < a + s ∧ a + s < δ := fun {s} hs => by
    have h1 := abs_lt.1 (hs.trans_le (min_le_left _ _))
    have h2 := abs_lt.1 (hs.trans_le (min_le_right _ _))
    constructor <;> linarith [h1.1, h2.2]
  have hcoord : ∀ {s : ℝ}, |s| < min a (δ - a) → (Manifold.halfLineMk (a + s)).1 0 = a + s :=
    fun h => Manifold.halfLineCoord_mk_of_nonneg (hs h).1.le
  have hj : ∀ p : ℝ × L.carrier, |p.1| < min a (δ - a) →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
        (fun p : ℝ × L.carrier => (Manifold.halfLineMk (a + p.1), p.2)) p := fun p hp =>
    Manifold.isLocalDiffeomorphAt_prod_halfLineMk_add (by linarith [(hs hp).1])
  refine ⟨lt_min ha (sub_pos.2 haδ), fun p hp => (hj p hp).comp _ _ (hc _), fun p hp q hq h => ?_,
    fun p hp => ?_, fun p hp => ?_, fun x hx => ?_⟩
  · have h1 := Prod.ext_iff.1 (hi h)
    refine Prod.ext ?_ h1.2
    have h2 := congrArg (fun t : EuclideanHalfSpace 1 => t.1 0) h1.1
    dsimp only at h2
    rw [hcoord hp, hcoord hq] at h2
    linarith
  · refine Manifold.Orientation.PreservesAt.comp (ho _) ?_
      ((hc _).contMDiffAt.mdifferentiableAt (by simp))
      ((hj p hp).contMDiffAt.mdifferentiableAt (by simp))
    obtain ⟨h1, h2⟩ := preservesAt_halfLineMk_add (hs hp).1
    exact h2.prodMap (Manifold.Orientation.preservesAt_id _ _) h1 mdifferentiableAt_id
  · show g (c _) - a = p.1
    rw [hg _ ((hcoord hp).trans_lt (hs hp).2), hcoord hp]
    ring
  · have h1 := hs hx
    obtain ⟨p, hp, rfl⟩ := hex x (by linarith [h1.2])
    refine ⟨(g (c p) - a, p.2), hx, congrArg c (Prod.ext ?_ rfl)⟩
    show Manifold.halfLineMk (a + (g (c p) - a)) = p.1
    rw [add_sub_cancel, ← hp]
    exact Manifold.halfLineMk_coord p.1

variable {M N : ClosedOrientedManifold m} {W : BordismB M N} {f : W.carrier → ℝ} {a δ : ℝ}

/-- The incoming end is a level. -/
theorem isLevel_inCollar (h : IsCollaredHeight W f δ) (ha : 0 < a) (haδ : a < δ) :
    IsLevel W.orientation (fun x => f x - a) M
      (fun p => W.inCollar (Manifold.halfLineMk (a + p.1), p.2)) (min a (δ - a)) :=
  isLevel_of_collar W.isLocalDiffeomorph_inCollar W.injective_inCollar W.preserves_inCollar ha haδ
    h.inCollar fun _ hx => h.exists_inCollar hx

/-- The outgoing end is a level. -/
theorem isLevel_outCollar (h : IsCollaredHeight W f δ) (ha : 0 < a) (haδ : a < δ) :
    IsLevel W.orientation (fun x => f x - (1 - a)) N
      (fun p => W.outCollar (Manifold.halfLineMk (a + -p.1), p.2)) (min a (δ - a)) := by
  have h1 := (isLevel_of_collar (o := -W.orientation) (g := fun x => 1 - f x)
    W.isLocalDiffeomorph_outCollar W.injective_outCollar W.reverses_outCollar ha haδ
    (fun p hp => by rw [h.outCollar p hp, sub_sub_cancel]) fun x hx =>
      h.exists_outCollar (by linarith)).neg
  rw [Manifold.Orientation.neg_neg] at h1
  convert h1 using 2
  ring

end FurtherTheorems.StableTheory
