/-
Maps to the circle of closed manifolds presented without dots.
-/
import Canon.Lemmas.HandleCalculus.KirbyDiagram.CircleLift
import Canon.Lemmas.Kirby.Trace
import Canon.Manifold.Orientation.Sphere

/-!
# Manifolds presented without dots have no map to the circle of non-zero degree

A map to the circle of a manifold without boundary that is presented without dots lifts to the
line: on the ball and on each handle because they contract, and on the closing piece because it
deforms onto a set inside the boundary it shares with the handlebody.

* `Kirby.IsDottedPresentation.exists_lift_circle`: the lift.
* `HandleCalculus.not_isDottedPresentation_circle_prod_sphere`: so `S¹ × S³` is not presented
  without dots.
-/

open HandleCalculus Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A map to the circle of a closed ball about `0` lifts. -/
private theorem exists_lift_ball (f : C(closedBall (0 : E4) 1, Circle)) :
    ∃ Γ : C(closedBall (0 : E4) 1, ℝ), ∀ a, Circle.exp (Γ a) = f a := by
  obtain ⟨Γ, hΓ⟩ := exists_lift_discs (f.comp (ContinuousMap.fst (β := closedBall (0 : ℂ) 1)))
  exact ⟨Γ.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ ⟨0, by simp⟩)),
    fun a => hΓ (a, _)⟩

/-- A map to the circle of a hollow ball that lifts on its boundary lifts, with the same lift
there. -/
private theorem exists_lift_hollowBall {S : Set ℂ} {ε : ℝ} (hS : IsDotConfiguration S ε)
    (f : C(hollowBall S ε, Circle)) (l : C(hollowSphere S ε, ℝ))
    (hl : ∀ y, Circle.exp (l y) = f ⟨y.1, y.2.1⟩) :
    ∃ Γ : C(hollowBall S ε, ℝ), (∀ y, Circle.exp (Γ y) = f y) ∧
      ∀ y : hollowSphere S ε, Γ ⟨y.1, y.2.1⟩ = l y := by
  have hw : ∀ y : hollowBall S ε, secondCoord y.1 ∈ hollowDisc S ε := fun y =>
    ⟨(norm_secondCoord_le _).trans y.2.1, y.2.2⟩
  let σ : C(hollowBall S ε, hollowSphere S ε) :=
    ⟨fun y => ⟨overDisc (1, secondCoord y.1), overDisc_one_mem_hollowSphere (hw y)⟩,
      (continuous_overDisc.comp (continuous_const.prodMk
        (continuous_secondCoord.comp continuous_subtype_val))).subtype_mk _⟩
  have hK : ∀ q : unitInterval × hollowBall S ε,
      (q.1 : ℝ) • q.2.1 + (1 - q.1 : ℝ) • (σ q.2).1 ∈ hollowBall S ε := fun q => by
    refine ⟨?_, fun a ha => ?_⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg q.1.2.1,
        Real.norm_of_nonneg (by linarith [q.1.2.2])]
      have h1 := mul_le_mul_of_nonneg_left q.2.2.1 q.1.2.1
      have h2 := mul_le_mul_of_nonneg_left (σ q.2).2.1.1 (sub_nonneg.2 q.1.2.2)
      linarith
    · have : secondCoord ((q.1 : ℝ) • q.2.1 + (1 - q.1 : ℝ) • (σ q.2).1) = secondCoord q.2.1 := by
        apply Complex.ext <;> simp [secondCoord, σ, overDisc] <;> ring
      rw [this]
      exact q.2.2.2 a ha
  let K : C(unitInterval × hollowBall S ε, hollowBall S ε) :=
    ⟨fun q => ⟨_, hK q⟩, by fun_prop⟩
  obtain ⟨Γ, hΓ, hfix⟩ := exists_lift_of_contraction K f (fun y => Subtype.ext (by simp [K]))
    (l.comp σ) fun y => (hl _).trans (congrArg f (Subtype.ext (by simp [K])))
  refine ⟨Γ, hΓ, fun y => ?_⟩
  have : PreconnectedSpace (hollowSphere S ε) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_hollowSphere hS)
  have hone : (1 : ℂ) ∈ hollowDisc S ε := ⟨by simp, fun a ha => by
    have := norm_sub_norm_le (1 : ℂ) a
    rw [norm_one] at this
    linarith [hS.2.2.1 a ha]⟩
  let y₀ : hollowBall S ε := ⟨_, (overDisc_one_mem_hollowSphere hone).1⟩
  have hσ₀ : (σ y₀).1 = y₀.1 := rfl
  refine congr_fun (Circle.isCoveringMap_exp.eq_of_comp_eq
    (g₁ := fun y : hollowSphere S ε => Γ ⟨y.1, y.2.1⟩) (g₂ := l) (by fun_prop) l.continuous
    (funext fun y => (hΓ _).trans (hl y).symm) ⟨y₀.1, overDisc_one_mem_hollowSphere hone⟩ ?_) y
  refine (hfix y₀ fun s => Subtype.ext ?_).trans rfl
  show (s : ℝ) • y₀.1 + (1 - s : ℝ) • (σ y₀).1 = (0 : ℝ) • y₀.1 + (1 - 0 : ℝ) • (σ y₀).1
  rw [hσ₀, ← add_smul, ← add_smul]
  simp

namespace Trace

variable {m : ℕ}
  (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : E4) 1)

/-- A map to the circle of the trace of attaching maps lifts. -/
private theorem exists_lift (ht : ∀ i, Continuous (t i)) (f : C(Trace t, Circle)) :
    ∃ Γ : C(Trace t, ℝ), ∀ x, Circle.exp (Γ x) = f x := by
  obtain ⟨ΓB, hB⟩ := exists_lift_ball (f.comp ⟨ball t, continuous_ball t⟩)
  have hH : ∀ i, ∃ Γ : C(closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1, ℝ),
      (∀ q, Circle.exp (Γ q) = f (handle t i q)) ∧ ∀ a b,
        Γ (⟨(a : Circle), mem_closedBall_zero_iff.2 a.norm_coe.le⟩, b) =
          ΓB ⟨t i (a, b), sphere_subset_closedBall (t i (a, b)).2⟩ := fun i => by
    obtain ⟨Γ, hΓ⟩ := exists_lift_discs (f.comp ⟨handle t i, continuous_handle t i⟩)
    let att : Circle × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 :=
      fun p => (⟨p.1, mem_closedBall_zero_iff.2 p.1.norm_coe.le⟩, p.2)
    have hatt : Continuous att :=
      (((continuous_subtype_val.comp continuous_fst).subtype_mk _)).prodMk continuous_snd
    let p₀ : Circle × closedBall (0 : ℂ) 1 := (1, ⟨0, by simp⟩)
    let base : Circle × closedBall (0 : ℂ) 1 → ℝ := fun p =>
      ΓB ⟨t i p, sphere_subset_closedBall (t i p).2⟩
    have hbase : Continuous base :=
      ΓB.continuous.comp ((continuous_subtype_val.comp (ht i)).subtype_mk _)
    have hexp : ∀ p, Circle.exp (base p) = f (handle t i (att p)) := fun p =>
      (hB _).trans (congrArg f (ball_tube t i p.1 p.2))
    refine ⟨⟨fun q => Γ q + (base p₀ - Γ (att p₀)), by fun_prop⟩, fun q => ?_, fun a b => ?_⟩
    · show Circle.exp (Γ q + (base p₀ - Γ (att p₀))) = _
      have : Circle.exp (base p₀ - Γ (att p₀)) = 1 := by
        rw [Circle.exp_sub, hexp, hΓ]
        exact div_self' _
      rw [Circle.exp_add, hΓ, this, mul_one]
      rfl
    · have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : ℂ) 1).isPreconnected
      refine congr_fun (Circle.isCoveringMap_exp.eq_of_comp_eq
        (g₁ := fun p => Γ (att p) + (base p₀ - Γ (att p₀))) (g₂ := base) (by fun_prop) hbase
        (funext fun p => ?_) p₀ (by ring)) (a, b)
      show Circle.exp (Γ (att p) + (base p₀ - Γ (att p₀))) = Circle.exp (base p)
      rw [Circle.exp_add, Circle.exp_sub, hexp, hexp, hΓ, hΓ]
      simp
  choose ΓH hΓH hglue using hH
  let g : closedBall (0 : E4) 1 ⊕ Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 → ℝ :=
    Sum.elim ΓB fun q => ΓH q.1 q.2
  have hgc : Continuous g :=
    ΓB.continuous.sumElim (continuous_prod_of_discrete_left.2 fun i => (ΓH i).continuous)
  let G : Trace t → ℝ := Quot.lift g (by
    rintro _ _ ⟨i, a, b, rfl, rfl⟩
    exact (hglue i a b).symm)
  refine ⟨⟨G, (isQuotientMap_mk t).continuous_iff.2 hgc⟩, fun x => ?_⟩
  obtain ⟨p | ⟨i, q⟩, rfl⟩ := surjective_mk t x
  exacts [hB p, hΓH i q]

end Trace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I 1 W] {o : Manifold.Orientation I W}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : E4) 1) n} {d : Set (Fin n)}

/-- **A map to the circle of a manifold presented without dots lifts to the line.** -/
theorem IsDottedPresentation.exists_lift_circle (h : IsDottedPresentation L d W o) (hd : d = ∅)
    (p : C(W, Circle)) : ∃ Γ : C(W, ℝ), ∀ x, Circle.exp (Γ x) = p x := by
  subst hd
  obtain ⟨-, T, c, ε, m, f, -, -, -, -, φ, g, η, hφ, -, -, -, -, -, -, hW⟩ := h
  let t := fun j => attachingMap T (f j)
  have hmem : ∀ x : Trace t, x ∈ Trace.hollow t (c '' (∅ : Set (Fin n))) ε := fun _ q _ =>
    ⟨mem_closedBall_zero_iff.1 q.2, fun a ha => by simp at ha⟩
  obtain ⟨ΓT, hΓT⟩ := Trace.exists_lift t (fun j => continuous_attachingMap T (f j))
    ⟨fun x => p (φ ⟨x, hmem x⟩), p.continuous.comp (hφ.continuous.comp
      (continuous_id.subtype_mk hmem))⟩
  let eφ := hφ.isEmbedding.toHomeomorph
  let ΓX : C(range φ, ℝ) := ⟨fun w => ΓT (eφ.symm w).1, by fun_prop⟩
  have hΓX : ∀ w : range φ, Circle.exp (ΓX w) = p w := fun w => (hΓT _).trans
    (congrArg p (congrArg Subtype.val (eφ.apply_symm_apply w)))
  rcases hW with ⟨hun, -⟩ | ⟨-, S', ε', ψ, hS', hψ, hun, -, hin, -⟩
  · exact ⟨ΓX.comp ⟨fun w => ⟨w, hun.symm.subset trivial⟩, by fun_prop⟩, fun w => hΓX _⟩
  have hbd : ∀ y : hollowSphere S' ε', ψ ⟨y.1, y.2.1⟩ ∈ range φ := fun y =>
    (hin.symm.subset ⟨⟨y.1, y.2.1⟩, y.2, rfl⟩).1
  obtain ⟨ΓY, hΓY, hagree⟩ := exists_lift_hollowBall hS' (p.comp ⟨ψ, hψ.continuous⟩)
    ⟨fun y => ΓX ⟨_, hbd y⟩, ΓX.continuous.comp
      ((hψ.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)⟩
    fun y => hΓX _
  let eψ := hψ.isEmbedding.toHomeomorph
  classical
  let G : W → ℝ := fun w => if h : w ∈ range φ then ΓX ⟨w, h⟩ else
    if h' : w ∈ range ψ then ΓY (eψ.symm ⟨w, h'⟩) else 0
  have hGψ : ∀ (w : W) (h' : w ∈ range ψ), G w = ΓY (eψ.symm ⟨w, h'⟩) := fun w h' => by
    by_cases h : w ∈ range φ
    · obtain ⟨q, hq, rfl⟩ := hin.subset ⟨h, h'⟩
      rw [show eψ.symm ⟨ψ q, h'⟩ = q from eψ.symm_apply_apply q]
      exact (dif_pos h).trans (hagree ⟨q.1, hq⟩).symm
    · rw [show G w = _ from dif_neg h, dif_pos h']
  refine ⟨⟨G, ?_⟩, fun w => ?_⟩
  · rw [← continuousOn_univ, ← hun]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hφ.isClosed_range hψ.isClosed_range <;>
      rw [continuousOn_iff_continuous_domRestrict]
    · exact ΓX.continuous.congr fun w =>
        show ΓX w = G w.1 by simp only [G]; rw [dif_pos w.2]
    · exact (ΓY.continuous.comp eψ.symm.continuous).congr fun w => (hGψ w.1 w.2).symm
  · show Circle.exp (G w) = p w
    rcases hun.symm.subset (mem_univ w) with h | h
    · rw [show G w = _ from dif_pos h]
      exact hΓX _
    · rw [hGψ w h]
      exact (hΓY _).trans (congrArg p (congrArg Subtype.val (eψ.apply_symm_apply ⟨w, h⟩)))

end Kirby

namespace HandleCalculus

/-- The product `S¹ × S³` is not presented without dots: its projection to the circle does not
lift. -/
theorem not_isDottedPresentation_circle_prod_sphere {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {d : Set (Fin n)}
    (hd : d = ∅)
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 3))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ Kirby.IsDottedPresentation L d (Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o :=
  fun h => by
  obtain ⟨Γ, hΓ⟩ := h.exists_lift_circle hd ⟨Prod.fst, continuous_fst⟩
  refine Circle.not_exists_continuous_section_exp
    ⟨fun z => Γ (z, ⟨EuclideanSpace.single 0 1, by simp⟩), by fun_prop, fun z => hΓ _⟩

end HandleCalculus
