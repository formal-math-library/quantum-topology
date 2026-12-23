/-
Values of diagrams without input balls: motions and collars.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidDegree
import Canon.Lemmas.Lasagna.DiagramRenamed
import Canon.Lemmas.Lasagna.Twist.Shells.Collar
import Canon.Lemmas.Lasagna.TwoHandle.Neck.ChartBalls
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.BraidDots
import Canon.Lemmas.FurtherNotions.Models.Twist.Neck.Composite
import Canon.Lemmas.FurtherNotions.Models.Twist.Neck.InBall
import Canon.Lemmas.StatementNotions.CapCup.Map
import Canon.Models.StatementNotions.DotSlide.Straight

/-!
# Diagrams without input balls

Motions of the unit ball keep the value of a diagram without input balls.  If the surface is a braid
of the strands of a cable outside radius `1/2`, its value is that of the part inside, carried by the
map of the braid.

## Main results

* `FurtherNotions.exists_movedDiagram`: motions.
* `FurtherNotions.exists_innerPart`: the part inside radius `1/2`.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Filter
open Lasagna

noncomputable section

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

namespace FurtherNotions

variable {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N) {K : SphereLink}

/-- The class of a diagram without input balls. -/
abbrev ballFreeClass (V : Diagram (fun e : Empty => e.elim) K) : ⨁ q, A.space K q :=
  DirectSum.of (fun q => A.space K q) (V.surface.degree N fun e : Empty => e.elim)
    (A.evaluate V (fun e : Empty => e.elim) fun e => e.elim)

/-- **Motions of the unit ball** keep the classes of diagrams without input balls. -/
theorem exists_movedDiagram (V : Diagram (fun e : Empty => e.elim) K) {Θ : ℝ → E4 → E4}
    (hΘ : Manifold.IsSupportedFamily (Metric.ball 0 1) Θ) :
    ∃ V' : Diagram (fun e : Empty => e.elim) K, V'.surface.carrier = Θ 1 '' V.surface.carrier ∧
      V'.surface.frames =
        Prod.map (tangentMap (𝓡 4) (𝓡 4) (Θ 1)) (tangentMap (𝓡 4) (𝓡 4) (Θ 1)) '' V.surface.frames ∧
      V'.surface.normal = tangentMap (𝓡 4) (𝓡 4) (Θ 1) '' V.surface.normal ∧
      ballFreeClass A V' = ballFreeClass A V := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨-, -, -, C, hC, hCO, hid⟩ := id hΘ
  let f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 :=
    { toFun := Θ 1
      invFun := Θ' 1
      left_inv := fun x => (hinv 1 x).1
      right_inv := fun x => (hinv 1 x).2
      contMDiff_toFun := (hΘ.contDiff 1).contMDiff
      contMDiff_invFun := (hΘ'.contDiff 1).contMDiff }
  have hf : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f :=
    fun y => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hΘ.det_fderiv_pos 1 y)
  refine ⟨V.pushInside f hf ⟨C, hC, hCO, hid 1⟩, rfl, rfl, rfl, ?_⟩
  refine (A.of_evaluate_eq_of_isCarriedTo V (V.pushInside f hf ⟨C, hC, hCO, hid 1⟩) (f := f)
    (e := Equiv.refl _) (g := fun _ => Diffeomorph.refl _ _ ∞)
    ⟨rfl, rfl, rfl, fun b => b.elim, fun b => b.elim, fun b => b.elim, fun b => b.elim⟩ hf
    (DotSlide.image_eq_of_fixed f.bijective (hCO.trans ball_subset_closedBall) (hid 1))
    (fun p hp => hid 1 p fun h => ?_) fun b => b.elim).trans
    (by rw [koszulSign_refl, Units.val_one, one_smul])
  have := mem_ball_zero_iff.1 (hCO h)
  rw [mem_sphere_zero_iff_norm.1 hp] at this
  exact lt_irrefl _ this

/-- **Equal surfaces have equal classes**; the orientation need not be compared if the surface has
no closed components. -/
theorem ballFreeClass_eq {V V' : Diagram (fun e : Empty => e.elim) K}
    (hc : V.surface.carrier = V'.surface.carrier) (hn : V.surface.normal = V'.surface.normal)
    (h : ∀ x ∈ V.surface.carrier, ∃ C ⊆ V.surface.carrier, IsPreconnected C ∧ x ∈ C ∧
      ∃ q ∈ K.carrier, (q : E4) ∈ C) : ballFreeClass A V = ballFreeClass A V' := by
  refine (A.of_evaluate_eq_of_renamed V' V (Equiv.refl _) (fun e => e.elim)
    ⟨hc, Surface.frames_eq_of_carrier_eq hc fun x hx => ?_, hn⟩ (fun e => e.elim) (fun e => e.elim)
    fun e => e.elim).trans (by rw [koszulSign_refl, Units.val_one, one_smul])
  obtain ⟨C, hC, hCp, hxC, q, ⟨v, hv, rfl⟩, hqC⟩ := h x hx
  exact ⟨C, hC, hCp, hxC, _, hqC, StatementNotions.agreeAt_of_crosses_standard V.crosses_standard'
    V'.crosses_standard' hv⟩

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

attribute [local instance] optionOrder

/-- The vectors of the sphere moved to another radius. -/
theorem radialField_eq (ρ : ℝ) (v : TangentBundle (𝓡 3) (sphere (0 : E4) 1)) :
    radialField ρ v = ⟨ρ • (v.proj : E4), ρ • sphereVec v⟩ :=
  Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun
    (((hasFDerivAt_id (𝕜 := ℝ) (v.proj : E4)).const_smul ρ).hasMFDerivAt).mfderiv _))

/-- **The part inside radius `1/2`.** -/
theorem exists_innerPart {b : CableBraid k} (V : Diagram (fun e : Empty => e.elim) (cable T k))
    (hc : ∀ x : E4, 1 / 2 ≤ ‖x‖ → (x ∈ V.surface.carrier ↔ x ∈ strandCylinders T b.path))
    (hn : ∀ v : TangentBundle (𝓡 4) E4, 1 / 2 ≤ ‖v.proj‖ →
      (v ∈ V.surface.normal ↔ v ∈ strandCylinderField T b.path))
    (hf : ∀ v ∈ (cable T k).tangents,
      ((⟨(1 / 2 : ℝ) • (v.proj : E4), (v.proj : E4)⟩ : TangentBundle (𝓡 4) E4),
        (⟨(1 / 2 : ℝ) • (v.proj : E4), (1 / 2 : ℝ) • sphereVec v⟩ : TangentBundle (𝓡 4) E4)) ∈
        V.surface.frames) :
    ∃ V₁ : Diagram (fun e : Empty => e.elim) (cable T k),
      (∀ x : E4, x ∈ V₁.surface.carrier ↔ ‖x‖ ≤ 1 ∧ (1 / 2 : ℝ) • x ∈ V.surface.carrier) ∧
      (∀ v : TangentBundle (𝓡 4) E4, v ∈ V₁.surface.normal ↔ ‖v.proj‖ ≤ 1 ∧
        (⟨(1 / 2 : ℝ) • v.proj, (1 / 2 : ℝ) • v.2⟩ : TangentBundle (𝓡 4) E4) ∈ V.surface.normal) ∧
      ∀ E : Diagram (fun _ : Unit => cable T k) (cable T k), E.IsBraid T b →
        ballFreeClass A V = A.totalMap E (ballFreeClass A V₁) := by
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  let β := Ball.affine 0 (1 / 2) h2
  have hβ : ∀ x, β.toFun x = (1 / 2 : ℝ) • x := fun x => zero_add _
  have hβi : β.image = closedBall 0 (1 / 2) := Ball.image_affine _ _
  have hnorm : ∀ p : sphere (0 : E4) 1, ‖(1 / 2 : ℝ) • (p : E4)‖ = 1 / 2 := fun p => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg h2.le]
  have hends := b.isBraidPath.2.1
  have hcross : V.surface.Crosses β (cable T k) := by
    refine Surface.crosses_centred h2 (fun p => ?_) hf fun v hv => ?_
    · rw [hc _ (hnorm p).ge, mem_cable_carrier_iff]
      constructor
      · rintro ⟨a, t, ρ, hρ, e⟩
        obtain rfl : 1 / 2 = ρ := by
          rw [← hnorm p, e, norm_smul, norm_eq_of_mem_sphere, mul_one,
            Real.norm_of_nonneg (by linarith [hρ.1])]
        rw [(hends a).1] at e
        refine ⟨a, a.direction * t, Subtype.ext (smul_right_injective E4 h2.ne' ?_)⟩
        rw [strandCurve, ← mul_assoc, Shape.direction_mul_self, one_mul]
        exact e
      · rintro ⟨a, t, rfl⟩
        exact ⟨a, a.direction * t, 1 / 2, ⟨le_rfl, by norm_num⟩, by rw [(hends a).1]; rfl⟩
    · rw [← radialField_eq]
      refine (hn (radialField (1 / 2) v) (hnorm v.proj).ge).2 ?_
      obtain ⟨a, t, rfl⟩ := hv
      exact ⟨a, t, 1 / 2, ⟨le_rfl, by norm_num⟩, by rw [(hends a).1]⟩
  obtain ⟨V₁, V₂, hins, hnone, -, hc₂, -, hn₂, hc₁, -, hn₁⟩ := V.exists_insertion_of_crosses_outer β
    (cable T k) (by rw [hβi]; exact closedBall_subset_ball (by norm_num)) (fun e => e.elim) hcross
  obtain ⟨E₂, hE₂b, hE₂S, hE₂v⟩ := A.exists_renamed V₂ (L' := fun _ : Unit => cable T k)
    (Equiv.ofUnique Unit (Option Empty)) fun _ => rfl
  have hβo : β.toFun '' Metric.ball 0 1 = Metric.ball 0 (1 / 2) := by
    rw [← smul_unitBall_of_pos h2]
    exact image_congr fun y _ => hβ y
  have hout : ∀ x : E4, x ∉ Metric.ball (0 : E4) (1 / 2) ↔ 1 / 2 ≤ ‖x‖ := fun x => by
    rw [mem_ball_zero_iff, not_lt]
  have hle : ∀ (ρ : ℝ) (p : sphere (0 : E4) 1), ρ ∈ Icc (1 / 2 : ℝ) 1 → 1 / 2 ≤ ‖ρ • (p : E4)‖ :=
    fun ρ p hρ => by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [hρ.1])]
      exact hρ.1
  have hE₂ : E₂.IsBraid T b := by
    refine ⟨fun p _ => ?_, ?_, ?_⟩
    · rw [hE₂b]
      exact (congrArg (fun φ : Ball (Manifold.Orientation.euclidean 4) => φ.toFun p) hnone).trans
        (hβ p)
    · rw [hE₂S, hc₂, hβo]
      ext x
      rw [Set.mem_sdiff, hout]
      refine ⟨fun h => (hc x h.2).1 h.1, fun h => ?_⟩
      have hx : 1 / 2 ≤ ‖x‖ := by
        obtain ⟨a, t, ρ, hρ, rfl⟩ := h
        exact hle ρ _ hρ
      exact ⟨(hc x hx).2 h, hx⟩
    · rw [hE₂S, hn₂, hβo]
      ext v
      rw [mem_ofPred_eq, hout]
      refine ⟨fun h => (hn v h.2).1 h.1, fun h => ?_⟩
      have hx : 1 / 2 ≤ ‖v.proj‖ := by
        obtain ⟨a, t, ρ, hρ, rfl⟩ := h
        exact hle ρ _ hρ
      exact ⟨(hn v hx).2 h, hx⟩
  have hβt : ∀ v : TangentBundle (𝓡 4) E4, tangentMap (𝓡 4) (𝓡 4) β.toFun v =
      ⟨(1 / 2 : ℝ) • v.proj, (1 / 2 : ℝ) • v.2⟩ := fun v => by
    rw [tangentMap_euclidean_apply, show β.toFun = fun x => (1 / 2 : ℝ) • x from funext hβ,
      fderiv_fun_const_smul differentiableAt_fun_id, fderiv_fun_id]
    rfl
  refine ⟨V₁, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun v => ⟨fun hv => ?_, fun hv => ?_⟩,
    fun E hE => ?_⟩
  · exact ⟨mem_closedBall_zero_iff.1 (V₁.carrier_subset' hx),
      hβ x ▸ (hc₁.subset (mem_image_of_mem _ hx)).1⟩
  · obtain ⟨y, hy, e⟩ := hc₁.superset ⟨hx.2, ⟨x, mem_closedBall_zero_iff.2 hx.1, hβ x⟩⟩
    rw [hβ] at e
    exact smul_right_injective E4 h2.ne' e ▸ hy
  · refine ⟨mem_closedBall_zero_iff.1 (V₁.carrier_subset'
      (V₁.surface.proj_mem_carrier_of_mem_normal hv)), ?_⟩
    rw [← hβt]
    exact (hn₁.subset (mem_image_of_mem _ hv)).1
  · obtain ⟨w, hw, e⟩ := hn₁.superset ⟨hv.2, ⟨v.proj, mem_closedBall_zero_iff.2 hv.1, hβ _⟩⟩
    exact β.injOn_tangentMap_euclidean
      (V₁.carrier_subset' (V₁.surface.proj_mem_carrier_of_mem_normal hw))
      (mem_closedBall_zero_iff.2 hv.1) (e.trans (hβt v).symm) ▸ hw
  rw [Theory.totalMap_eq_of_sameBraidValue (Theory.sameBraidValue_refl b.isBraidPath) hE hE₂]
  refine (A.feed_value_outer V₁ V₂ V hins _ _).trans (DFunLike.congr_fun ?_ _)
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lof_eq_of, A.feed_of, A.totalMap_of]
  refine (hE₂v _ _ _ _ (fun _ => rfl) (fun _ => HEq.rfl) fun i j h => (lt_irrefl _ h).elim).symm

end FurtherNotions

end
