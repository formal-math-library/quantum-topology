/-
Framed lifts of the two sides of a crossing in standard form differ by a crossing change.
-/
import Canon.Lemmas.Lasagna.Twist.Reduction.Framed
import Canon.Lemmas.Lasagna.Twist.Reduction.Lifts

/-!
# Crossing changes of framed lifts

Let two links of space have the two pictures of a crossing change in a chart and agree outside
it.  A field along the first which is in the chart the constant framing of the picture is then a
field along the second, and the two framed links of the sphere differ by a crossing change.

## Main results

* `Lasagna.IsFramingField.of_crossingLifts`: the field along the second link.
* `Lasagna.isCrossingChange_of_crossingLifts`: the crossing change.
-/

open scoped Manifold ContDiff Real
open Set Filter Topology Diagram Lasagna.LevelSheet Lasagna.Winding

noncomputable section

namespace Lasagna

/-- The space `ℝ³`. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L L₀ L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {Q : Slice → EuclideanSpace ℝ (Fin 3)} {c : ℝ} {i j : Fin n} {s t ε : ℝ}
  {a b : EuclideanSpace ℝ (Fin 3)} {V : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The velocities of a link are periodic. -/
private theorem periodic_deriv (L : Knot.Link 𝓘(ℝ, E3) E3 n) (k : Fin n) :
    Function.Periodic (deriv (L k)) (2 * π) := fun x => by
  rw [← deriv_comp_add_const (L k) (2 * π) x]
  exact congrArg (deriv · x) (funext (L.periodic k))

/-- Parameters in the chart are parameters of the two windows. -/
private theorem exists_squash (h : IsCrossingLift L Q c i j s t ε a b) (hε : 0 < ε) {k : Fin n}
    {u : ℝ} (hu : L k u ∈ range Q) :
    ∃ (y : ℝ) (m : ℤ), (k = i ∧ u = s + squash ε y + m * (2 * π)) ∨
      (k = j ∧ u = t + squash ε y + m * (2 * π)) := by
  rcases h.inside k u hu with ⟨p, hp, hk, m, hm⟩ | ⟨p, hp, hk, m, hm⟩ <;>
    obtain ⟨y, rfl⟩ := exists_squash_eq hε hp
  · exact ⟨y, m, Or.inl ⟨hk, by linarith⟩⟩
  · exact ⟨y, m, Or.inr ⟨hk, by linarith⟩⟩

/-- The velocity of a curve which is read through `squash` in the chart. -/
private theorem squash_deriv (L : Knot.Link 𝓘(ℝ, E3) E3 n) (hQ : ContDiff ℝ ∞ Q) {γ : ℝ → Slice}
    (hγ : ContDiff ℝ ∞ γ) {k : Fin n} {s₀ : ℝ} (h : ∀ y, L k (s₀ + squash ε y) = Q (γ y))
    (y : ℝ) : (ε * (2 / π) * (1 / (1 + y ^ 2))) • deriv (L k) (s₀ + squash ε y) =
      fderiv ℝ Q (γ y) (deriv γ y) :=
  (((contDiff_link L k).differentiable (by simp) _).hasDerivAt.scomp y
      ((hasDerivAt_squash ε y).const_add s₀)).unique
    (((hQ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y
      (hγ.differentiable (by simp) y).hasDerivAt).congr_of_eventuallyEq (Eventually.of_forall h))

/-- A vector of space at a point of the chart as the image of a vector of the chart. -/
private theorem spaceVec_chart (hQ : ContDiff ℝ ∞ Q) (p w : Slice) :
    tangentMap 𝓘(ℝ, Slice) (𝓡 3) (Knot.stereoInv ∘ Q) (⟨p, w⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) =
      spaceVec (Q p) (fderiv ℝ Q p w) := by
  rw [tangentMap_comp_at _ (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
    (hQ.contMDiff.mdifferentiableAt (by simp))]
  refine congrArg (tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv) (Bundle.TotalSpace.ext rfl
    (heq_of_eq ?_))
  show mfderiv 𝓘(ℝ, Slice) 𝓘(ℝ, E3) Q p w = fderiv ℝ Q p w
  rw [mfderiv_eq_fderiv]
  rfl

private theorem contDiff_graphPoint (c : ℝ) : ContDiff ℝ ∞ (graphPoint c) :=
  ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.add (contDiff_const.mul contDiff_heightBump))).add
    (Complex.ofRealCLM.contDiff.mul contDiff_const)).prodMk contDiff_const

/-- **The field along the second link.** -/
theorem IsFramingField.of_crossingLifts (hV : IsFramingField L₀ V)
    (h₁ : IsCrossingLift L₁ Q c i j s t ε a b) (hε : 0 < ε)
    (hagree : ∀ k u, (L₀ k u ∈ range Q ↔ L₁ k u ∈ range Q) ∧
      (L₀ k u ∉ range Q → L₁ k =ᶠ[𝓝 u] L₀ k))
    (hi : ∀ p, |p| < ε → V i (s + p) = b) (hj : ∀ p, |p| < ε → V j (t + p) = a) :
    IsFramingField L₁ V := by
  refine ⟨hV.contDiff, hV.periodic, fun k u m => ?_⟩
  by_cases hu : L₁ k u ∈ range Q
  · obtain ⟨y, z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_squash h₁ hε hu <;>
      rw [(periodic_deriv L₁ k).int_mul z (_ + _), (hV.periodic k).int_mul z (_ + _)]
    · rw [hi _ (abs_squash_lt hε y)]
      exact h₁.graph_indep _ ((abs_squash_lt hε y).le.trans (by linarith)) m
    · rw [hj _ (abs_squash_lt hε y)]
      exact h₁.axis_indep _ ((abs_squash_lt hε y).le.trans (by linarith)) m
  · rw [((hagree k u).2 (mt (hagree k u).1.1 hu)).deriv_eq]
    exact hV.smul_deriv_ne k u m

/-- The picture of a framed lift. -/
private theorem hasCrossingPicture {K : SphereLink} (hK : IsFramedBy K L V)
    (hV : IsFramingField L V) (h : IsCrossingLift L Q c i j s t ε a b) (hε : 0 < ε)
    (hQ : ContDiff ℝ ∞ Q) (hi : ∀ p, |p| < ε → V i (s + p) = b)
    (hj : ∀ p, |p| < ε → V j (t + p) = a) :
    SphereLink.HasCrossingPicture K (Knot.stereoInv ∘ Q) c := by
  have hax : ContDiff ℝ ∞ fun y : ℝ => ((1 : ℂ), y) := contDiff_const.prodMk contDiff_id
  have hdax : ∀ y : ℝ, deriv (fun y : ℝ => ((1 : ℂ), y)) y = ((0 : ℂ), (1 : ℝ)) := fun y =>
    ((hasDerivAt_const y (1 : ℂ)).prodMk (hasDerivAt_id y)).deriv
  have hmem : ∀ {k u}, Knot.stereoInv (L k u) ∈ range (Knot.stereoInv ∘ Q) → L k u ∈ range Q :=
    fun {k u} hu => by
    obtain ⟨p, hp⟩ := hu
    exact ⟨p, Knot.stereoInv_injective hp⟩
  have hT := periodic_deriv L
  refine ⟨fun v hv => ⟨fun hvK => ?_, fun hvp => ?_⟩, fun v hv => ⟨fun hvK => ?_, fun hvp => ?_⟩⟩
  · rw [hK.tangents_eq] at hvK
    obtain ⟨k, u, l, hl, rfl⟩ := hvK
    obtain ⟨y, z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_squash h hε (hmem hv) <;>
      rw [(L.periodic k).int_mul z (_ + _), (hT k).int_mul z (_ + _)]
    · refine ⟨l / (ε * (2 / π) * (1 / (1 + y ^ 2))), div_pos hl (deriv_squash_pos hε y),
        Or.inr ⟨y, ?_⟩⟩
      rw [spaceVec_chart hQ, map_smul, ← squash_deriv L hQ (contDiff_graphPoint c) h.graph y,
        h.graph, smul_smul, div_mul_cancel₀ _ (deriv_squash_pos hε y).ne']
    · refine ⟨l / (ε * (2 / π) * (1 / (1 + y ^ 2))), div_pos hl (deriv_squash_pos hε y),
        Or.inl ⟨y, ?_⟩⟩
      have e := squash_deriv L hQ hax h.axis y
      rw [hdax] at e
      rw [spaceVec_chart hQ, show ((0 : ℂ), l / (ε * (2 / π) * (1 / (1 + y ^ 2)))) =
          (l / (ε * (2 / π) * (1 / (1 + y ^ 2)))) • ((0 : ℂ), (1 : ℝ)) by simp,
        map_smul, ← e, h.axis, smul_smul, div_mul_cancel₀ _ (deriv_squash_pos hε y).ne']
  · rw [hK.tangents_eq]
    obtain ⟨l, hl, ⟨y, rfl⟩ | ⟨y, rfl⟩⟩ := hvp
    · have e := squash_deriv L hQ hax h.axis y
      rw [hdax] at e
      refine ⟨j, t + squash ε y, l * (ε * (2 / π) * (1 / (1 + y ^ 2))),
        mul_pos hl (deriv_squash_pos hε y), ?_⟩
      rw [spaceVec_chart hQ, show ((0 : ℂ), l) = l • ((0 : ℂ), (1 : ℝ)) by simp, map_smul, ← e,
        h.axis, smul_smul]
    · refine ⟨i, s + squash ε y, l * (ε * (2 / π) * (1 / (1 + y ^ 2))),
        mul_pos hl (deriv_squash_pos hε y), ?_⟩
      rw [spaceVec_chart hQ, map_smul, ← squash_deriv L hQ (contDiff_graphPoint c) h.graph y,
        h.graph, smul_smul]
  · rw [hK.framing_eq] at hvK
    obtain ⟨k, u, rfl⟩ := hvK
    obtain ⟨y, z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_squash h hε (hmem hv) <;>
      rw [(L.periodic k).int_mul z (_ + _), (hV.periodic k).int_mul z (_ + _)]
    · refine Or.inr ⟨y, ?_⟩
      rw [spaceVec_chart hQ, h.graph_frame, hi _ (abs_squash_lt hε y), h.graph]
    · refine Or.inl ⟨y, ?_⟩
      rw [spaceVec_chart hQ, h.axis_frame, hj _ (abs_squash_lt hε y), h.axis]
  · rw [hK.framing_eq]
    rcases hvp with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨j, t + squash ε y, by
        rw [spaceVec_chart hQ, h.axis_frame, hj _ (abs_squash_lt hε y), h.axis]⟩
    · exact ⟨i, s + squash ε y, by
        rw [spaceVec_chart hQ, h.graph_frame, hi _ (abs_squash_lt hε y), h.graph]⟩

/-- **The crossing change.** -/
theorem isCrossingChange_of_crossingLifts {K₀ K₁ : SphereLink} (hK₀ : IsFramedBy K₀ L₀ V)
    (hK₁ : IsFramedBy K₁ L₁ V) (hV : IsFramingField L₀ V)
    (h₀ : IsCrossingLift L₀ Q 0 i j s t ε a b) (h₁ : IsCrossingLift L₁ Q (25 / 4) i j s t ε a b)
    (hε : 0 < ε) (hQ : ContDiff ℝ ∞ Q) (hinj : Function.Injective Q)
    (himm : ∀ p, Function.Injective (fderiv ℝ Q p))
    (hagree : ∀ k u, (L₀ k u ∈ range Q ↔ L₁ k u ∈ range Q) ∧
      (L₀ k u ∉ range Q → L₁ k =ᶠ[𝓝 u] L₀ k))
    (hi : ∀ p, |p| < ε → V i (s + p) = b) (hj : ∀ p, |p| < ε → V j (t + p) = a) :
    SphereLink.IsCrossingChange (Knot.stereoInv ∘ Q) K₀ K₁ := by
  refine ⟨Knot.contMDiff_stereoInv.comp hQ.contMDiff, Knot.stereoInv_injective.comp hinj,
    fun p => ?_, hasCrossingPicture hK₀ hV h₀ hε hQ hi hj,
    hasCrossingPicture hK₁ (hV.of_crossingLifts h₁ hε hagree hi hj) h₁ hε hQ hi hj,
    fun v hv => ?_⟩
  · rw [mfderiv_comp p (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
      (hQ.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (Knot.mfderiv_stereoInv_injective _).comp (himm p)
  · have hout : ∀ {x : E3}, v.proj = Knot.stereoInv x → x ∉ range Q := fun e ⟨p, hp⟩ =>
      hv ⟨p, by rw [Function.comp_apply, hp, ← e]⟩
    have heq : ∀ {k u}, L₀ k u ∉ range Q → L₁ k u = L₀ k u ∧ deriv (L₁ k) u = deriv (L₀ k) u :=
      fun {k u} hu => ⟨((hagree k u).2 hu).eq_of_nhds, ((hagree k u).2 hu).deriv_eq⟩
    rw [hK₀.tangents_eq, hK₁.tangents_eq, hK₀.framing_eq, hK₁.framing_eq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨k, u, l, hl, e⟩
      obtain ⟨e1, e2⟩ := heq (hout (congrArg Bundle.TotalSpace.proj e))
      exact ⟨k, u, l, hl, by rw [e1, e2]; exact e⟩
    · rintro ⟨k, u, l, hl, e⟩
      obtain ⟨e1, e2⟩ := heq (mt (hagree k u).1.1 (hout (congrArg Bundle.TotalSpace.proj e)))
      exact ⟨k, u, l, hl, by rw [← e1, ← e2]; exact e⟩
    · rintro ⟨k, u, e⟩
      exact ⟨k, u, by rw [(heq (hout (congrArg Bundle.TotalSpace.proj e))).1]; exact e⟩
    · rintro ⟨k, u, e⟩
      exact ⟨k, u, by
        rw [← (heq (mt (hagree k u).1.1 (hout (congrArg Bundle.TotalSpace.proj e)))).1]; exact e⟩

end Lasagna

end
