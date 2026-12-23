/-
Perturbations on the ends of a cobordism.
-/
import Canon.InstantonFloer.Webs.Cobordism

/-!
# Perturbations after a collar

The perturbation on an end of a cobordism begins after a collar of the compact part.  It is given by
two smooth factors, which vanish near the collar, while from the distance one on the first is one
and the second vanishes.  Every such pair of factors comes from a perturbation after a collar.

## Main definitions

* `InstantonWeb.CollarPerturbation`: a perturbation after a collar.
* `InstantonWeb.CylinderCobordism.leftEnd`, `InstantonWeb.CylinderCobordism.rightEnd`: those of a
  cobordism.

## Main results

* `InstantonWeb.CollarPerturbation.contDiff`, `InstantonWeb.CollarPerturbation.collar`
* `InstantonWeb.CollarPerturbation.cutoff_ofFactors`
-/

open scoped Manifold ContDiff

noncomputable section

namespace InstantonWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}

/-- A perturbation on an end which begins after a collar. -/
structure CollarPerturbation (A : BifoldAtlas 3 I M S) (U w : Set M) where
  /-- The perturbation, from the end of the collar on. -/
  profile : EndPerturbation A U w
  /-- The length of the collar. -/
  start : ℝ
  /-- It is positive. -/
  pos : 0 < start

namespace CollarPerturbation

section

variable (η : CollarPerturbation A U w)

/-- The factor of the perturbation of the end, from the beginning of the collar on. -/
def cutoff (s : ℝ) : ℝ :=
  η.profile.cutoff (s - η.start)

/-- The factor of the auxiliary perturbation, from the beginning of the collar on. -/
def bump (s : ℝ) : ℝ :=
  η.profile.bump (s - η.start)

/-- The auxiliary perturbation. -/
abbrev auxiliary : Perturbation A U w :=
  η.profile.auxiliary

variable (g : BifoldMetric A) (π : Perturbation A U w) {P : BifoldBundle A}
  (L : SpinLift P (U \ (S ∪ w)))

/-- The perturbation term at the distance `s` from the beginning of the collar. -/
def term (s : ℝ) (B : FrameOneForm A) : FrameOneForm A :=
  η.cutoff s • π.gradient g L B + η.bump s • η.auxiliary.gradient g L B

/-- The derivative of the perturbation term in the direction `b`. -/
def termDeriv (s : ℝ) (B b : FrameOneForm A) : FrameOneForm A :=
  η.cutoff s • π.gradientDeriv g L B b + η.bump s • η.auxiliary.gradientDeriv g L B b

/-- The distance from which on only the perturbation of the end is left. -/
def reach : ℝ :=
  η.start + 1

/-- The factors are smooth. -/
theorem contDiff : ContDiff ℝ ∞ η.cutoff ∧ ContDiff ℝ ∞ η.bump :=
  have h : ContDiff ℝ ∞ fun s : ℝ => s - η.start := contDiff_id.sub contDiff_const
  ⟨η.profile.contDiff.1.comp h, η.profile.contDiff.2.comp h⟩

/-- Both factors vanish on the collar; beyond the distance one from it the first is one and the
second vanishes. -/
theorem collar : ∃ δ > 0, ∀ s,
    (s ≤ δ → η.cutoff s = 0 ∧ η.bump s = 0) ∧ (η.reach ≤ s → η.cutoff s = 1 ∧ η.bump s = 0) := by
  obtain ⟨ε, hε, h⟩ := η.profile.cutoff_near
  refine ⟨η.start, η.pos, fun s => ⟨fun hs => ⟨h _ (by linarith), η.profile.bump_near _ (by
    linarith)⟩, fun hs => η.profile.far _ ?_⟩⟩
  rw [reach] at hs
  linarith

end

/-- The perturbation with given factors. -/
def ofFactors (f β : ℝ → ℝ) (π : Perturbation A U w) (hc : ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ β)
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (h : ∀ s, (s ≤ r + δ → f s = 0 ∧ β s = 0) ∧ (r + 1 ≤ s → f s = 1 ∧ β s = 0)) :
    CollarPerturbation A U w :=
  have hc' : ContDiff ℝ ∞ fun s : ℝ => s + r := contDiff_id.add contDiff_const
  { profile :=
      { cutoff s := f (s + r)
        bump s := β (s + r)
        auxiliary := π
        contDiff := ⟨hc.1.comp hc', hc.2.comp hc'⟩
        cutoff_near := ⟨δ, hδ, fun s hs => ((h _).1 (by linarith)).1⟩
        bump_near s hs := ((h _).1 (by linarith)).2
        far s hs := (h _).2 (by linarith) }
    start := r
    pos := hr }

variable {f β : ℝ → ℝ} {π : Perturbation A U w} {hc : ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ β} {δ r : ℝ}
  {hδ : 0 < δ} {hr : 0 < r}
  {h : ∀ s, (s ≤ r + δ → f s = 0 ∧ β s = 0) ∧ (r + 1 ≤ s → f s = 1 ∧ β s = 0)}

theorem cutoff_ofFactors : (ofFactors f β π hc hδ hr h).cutoff = f :=
  funext fun s => congrArg f (sub_add_cancel s r)

theorem bump_ofFactors : (ofFactors f β π hc hδ hr h).bump = β :=
  funext fun s => congrArg β (sub_add_cancel s r)

end CollarPerturbation

namespace CylinderCobordism

variable {g : BifoldMetric A} {π : Perturbation A U w} {g' : BifoldMetric A'}
  {π' : Perturbation A' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism g π g' π' S₄ U₄ w₄)

/-- The perturbation on the left end, from the collar on. -/
def leftEnd : CollarPerturbation A U w :=
  ⟨X.leftPerturbation, X.leftCollar, X.collar_pos.1⟩

/-- The perturbation on the right end, from the collar on. -/
def rightEnd : CollarPerturbation A' U' w' :=
  ⟨X.rightPerturbation, X.rightCollar, X.collar_pos.2⟩

/-- A distance from which on only the perturbations of the ends are left. -/
def reach : ℝ :=
  max X.leftEnd.reach X.rightEnd.reach

/-- The factors on the left end. -/
theorem collar_leftEnd : ∃ δ > 0, ∀ s,
    (s ≤ δ → X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0) ∧
      (X.reach ≤ s → X.leftEnd.cutoff s = 1 ∧ X.leftEnd.bump s = 0) := by
  obtain ⟨δ, hδ, h⟩ := X.leftEnd.collar
  exact ⟨δ, hδ, fun s => ⟨(h s).1, fun hs => (h s).2 ((le_max_left _ _).trans hs)⟩⟩

/-- The factors on the right end. -/
theorem collar_rightEnd : ∃ δ > 0, ∀ s,
    (s ≤ δ → X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0) ∧
      (X.reach ≤ s → X.rightEnd.cutoff s = 1 ∧ X.rightEnd.bump s = 0) := by
  obtain ⟨δ, hδ, h⟩ := X.rightEnd.collar
  exact ⟨δ, hδ, fun s => ⟨(h s).1, fun hs => (h s).2 ((le_max_right _ _).trans hs)⟩⟩

end CylinderCobordism

end InstantonWeb
