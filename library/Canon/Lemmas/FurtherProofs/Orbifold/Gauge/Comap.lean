/-
Orbifolds and bundles are carried along homeomorphisms.
-/
import Canon.Lemmas.Gauge.KirkKlassen.FrameSign
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnPart
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedPoint
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic

/-!
# Orbifolds along homeomorphisms

A homeomorphism carries the structure of an orbifold from one space to another, with the same
manifold over both.  So metrics and bundles over the image are metrics and bundles over the given
orbifold.

## Main definitions

* `FurtherProofs.Orbifold.OrbifoldSpace.map`: the structure on the other space.
* `FurtherProofs.Orbifold.MetricFrame.comap`, `FurtherProofs.Orbifold.QuaternionBundle.comap`:
  metrics and bundles over the given orbifold.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.agreesAlong_comap`: the bundles agree.
-/

open scoped Manifold ContDiff Quaternion
open Set TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

private theorem surjective_mfderiv_comp {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace M'] [ChartedSpace H M'] (Φ : M ≃ₘ^∞⟮I, I⟯ M') {f : M' → ℂ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f (Φ x))
    (h : Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) f (Φ x))) :
    Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun y => f (Φ y)) x) := by
  have h1 := mfderiv_comp x hf (Φ.contMDiff.mdifferentiableAt (by simp))
  have h2 := (Φ.mfderivToContinuousLinearEquiv (by simp) x).surjective
  exact (congrArg (fun L : E →L[ℝ] ℂ => Function.Surjective L) h1).mpr (h.comp h2)

/-- Hopf maps are carried along diffeomorphisms. -/
theorem IsHopfMap.comp_diffeomorph {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace M'] [ChartedSpace H M'] {ψ : M' → ℂ × ℂ} (h : IsHopfMap I ψ)
    (Φ : M ≃ₘ^∞⟮I, I⟯ M') : IsHopfMap I (ψ ∘ Φ) where
  contMDiff := h.contMDiff.comp Φ.contMDiff
  ne_zero x := h.ne_zero _
  surjective_fst {x} hx := surjective_mfderiv_comp Φ
    ((contDiff_fst.contMDiff.comp h.contMDiff).mdifferentiable (by simp) _) (h.surjective_fst hx)
  surjective_snd {x} hx := surjective_mfderiv_comp Φ
    ((contDiff_snd.contMDiff.comp h.contMDiff).mdifferentiable (by simp) _) (h.surjective_snd hx)

variable [FiniteDimensional ℝ E] {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
  [OrbifoldSpace I X] {n : ℕ}

variable (I) in
/-- A homeomorphism carries the structure of an orbifold to another space. -/
abbrev OrbifoldSpace.map (g : X ≃ₜ X') : OrbifoldSpace I X' where
  Cover := Cover I X
  proj y := g (proj y)
  continuous_proj := g.continuous.comp continuous_proj
  isOpenMap_proj := g.isOpenMap.comp isOpenMap_proj
  Move := Move I X
  move := move
  contMDiffOn_move := contMDiffOn_move
  contMDiffOn_move_symm := contMDiffOn_move_symm
  proj_move m _ hy := congrArg g (proj_move m hy)
  regular := regular
  isOpen_regular := isOpen_regular
  move_mem_regular_iff := move_mem_regular_iff
  null_compl_regular := null_compl_regular
  exists_orbit y := by
    obtain ⟨W, hW, hy, s, h1, h2, h3⟩ := exists_orbit y
    exact ⟨W, hW, hy, s, h1, fun u hu v hv => h2 u hu ⟨hv.1, g.injective hv.2⟩, h3⟩
  lift x := lift (g.symm x)
  proj_lift x := by rw [proj_lift, g.apply_symm_apply]
  measurable_lift := by
    intro _ _
    borelize X
    exact measurable_lift.comp g.symm.continuous.measurable
  base := base
  measurableSet_base := measurableSet_base
  lift_mem_source y := by
    rw [g.symm_apply_apply]
    exact OrbifoldSpace.lift_mem_source y
  move_base y := by rw [g.symm_apply_apply, move_base]
  base_lift x := base_lift _

variable (g : X ≃ₜ X')

private theorem isMatched_map {m : Move I X} {y : Cover I X} (h : IsMatched m y) :
    letI := OrbifoldSpace.map I g; IsMatched (I := I) (X := X') m y :=
  ⟨h.1, h.2.imp id fun h' => ⟨h'.1.trans (congrArg lift (g.symm_apply_apply _).symm), h'.2⟩⟩

/-- A metric over the image of an orbifold is one over the orbifold. -/
def MetricFrame.comap (T : letI := OrbifoldSpace.map I g; MetricFrame I X' n) : MetricFrame I X n :=
  letI := OrbifoldSpace.map I g
  { cover := T.cover
    carry := T.carry
    mem_source_carry := T.mem_source_carry
    mfderiv_gauge := T.mfderiv_gauge
    turn_carry := fun h => T.turn_carry (isMatched_map g h) }

/-- Metrics which belong to an orientation. -/
theorem MetricFrame.isOver_comap {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
    [OrbifoldSpace I M] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'}
    (g : M ≃ₘ^∞⟮I, I⟯ M') (hg : o.Preserves o' g)
    (hp : ∀ y ∈ (regular : Set (Cover I M)), MDifferentiableAt I I proj y)
    {T : letI := OrbifoldSpace.map I g.toHomeomorph; MetricFrame I M' n}
    (h : letI := OrbifoldSpace.map I g.toHomeomorph; T.IsOver o') :
    (T.comap g.toHomeomorph).IsOver o := by
  let := OrbifoldSpace.map I g.toHomeomorph
  obtain ⟨rfl, h⟩ := h
  refine ⟨rfl, fun y hy => ?_⟩
  rw [← Manifold.frameSign_mfderiv_of_preservesAt (hg (proj y)) rfl, ← h y hy]
  refine congrArg _ (funext fun i => ?_)
  have h1 := mfderiv_comp y (g.contMDiff.mdifferentiableAt (by simp)) (hp y hy)
  exact (congrArg (fun L : E →L[ℝ] E => L (T.cover.frame i y)) h1).symm

namespace QuaternionBundle

variable {T : letI := OrbifoldSpace.map I g; MetricFrame I X' n}
  (F : letI := OrbifoldSpace.map I g; QuaternionBundle T)

/-- A bundle over the image of an orbifold is one over the orbifold. -/
def comap : QuaternionBundle (T.comap g) :=
  letI := OrbifoldSpace.map I g
  { cover := F.cover
    turn_carry := fun h => F.turn_carry (isMatched_map g h)
    form_carry := fun i h => F.form_carry i (isMatched_map g h)
    turn_mul := F.turn_mul
    form_mul := F.form_mul }

/-- Points with a twisted fibre. -/
theorem isTwistedAt_comap {x : X}
    (h : letI := OrbifoldSpace.map I g; F.toMetricBundle.IsTwistedAt (g x)) :
    (F.comap g).toMetricBundle.IsTwistedAt x := by
  obtain ⟨v, hv⟩ := h
  refine ⟨v, fun f hf hx => hv (f ∘ g.symm) ?_ ((congrArg f (g.symm_apply_apply x)).trans hx)⟩
  have h1 : f ∘ proj = (f ∘ g.symm) ∘ (fun y : Cover I X => g (proj y)) :=
    funext fun y => congrArg f (g.symm_apply_apply (proj y)).symm
  have h2 : (F.comap g).cover.IsSmoothAt (f ∘ proj) (lift x) := hf
  rw [h1, ← g.symm_apply_apply x] at h2
  exact h2

/-- Bundles of Hopf maps on open parts. -/
theorem isHopfBy_comap {O : Opens X} {O' : Opens X'} (hO : O = O'.comap ⟨g, g.continuous⟩)
    {ψ : O' → ℂ × ℂ} {U : O' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : letI := OrbifoldSpace.map I g; (F.onPart O').IsHopfBy ψ U) :
    ((F.comap g).onPart O).IsHopfBy (fun x => ψ ⟨g x, hO.le x.2⟩)
      fun x => U ⟨g x, hO.le x.2⟩ := by
  subst hO
  let := OrbifoldSpace.map I g
  refine ⟨fun x => h.map_mul _, fun x => ?_⟩
  obtain ⟨W, r, V, hW, hr, hV, hVU⟩ := h.exists_frame ⟨g x, x.2⟩
  have h2 : (lift (⟨g x, x.2⟩ : O') : Cover I O') =
      (lift x : Cover I (O'.comap ⟨g, g.continuous⟩)) :=
    Subtype.ext (congrArg (lift : X → Cover I X) (g.symm_apply_apply x.1))
  rw [h2] at hW hVU
  exact ⟨W, r, V, hW, ⟨hr.isOpen, hr.contMDiffOn, hr.sq_eq⟩, hV, hVU⟩

/-- **The bundles agree.** -/
theorem agreesAlong_comap : letI := OrbifoldSpace.map I g
    F.toMetricBundle.AgreesAlong (F.comap g).toMetricBundle g.symm.toOpenPartialHomeomorph := by
  let := OrbifoldSpace.map I g
  have h (x : X') : OrbifoldSpace.IsLift (I := I) (I' := I) g.symm.toOpenPartialHomeomorph x
      (.refl (Cover I X)) :=
    { contMDiffOn := contMDiffOn_id
      contMDiffOn_symm := contMDiffOn_id
      lift_mem_source := trivial
      apply_lift := rfl
      proj_mem_source := fun _ => trivial
      proj_apply := fun {y} _ => (g.symm_apply_apply (proj y)).symm
      mem_regular_iff := fun _ => Iff.rfl }
  refine ⟨fun x _ => ⟨_, h x, contMDiffOn_id, contMDiffOn_id, fun y _ => ⟨1, by simp, fun i => ?_⟩⟩,
    fun x _ => ⟨_, fun _ => .refl ℝ ℍ[ℝ], h x,
      fun _ _ _ _ hk hl => F.cover.contMDiffAt_change hk hl, fun _ _ => rfl⟩⟩
  show mfderiv I I id y (T.cover.frame i y) =
    ∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l • T.cover.frame l y
  rw [mfderiv_id]
  simp [Matrix.one_apply]

end QuaternionBundle

end FurtherProofs.Orbifold
