/-
Good circle tubes about contractible circles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.NullFrames

/-!
# Good circle tubes about contractible circles

A tube about a contractible circle of a closed four-manifold is good if the frames along it, the
normal coordinate vectors followed by the velocity, are not contractible among all frames, as for a
tube about an unknotted circle which extends to one about a disc.  If no turn bounds in the
manifold, exactly one of a tube and its twist is good.

## Main definitions

* `HandleCalculus.Wall.IsCircleTube.IsGoodNull`: the good tubes.

## Main results

* `HandleCalculus.Wall.IsCircleTube.isGoodNull_iff_of_forall`: goodness read by a class.
* `HandleCalculus.Wall.IsCircleTube.isGoodNull_twist_iff`: the twist changes goodness.
* `HandleCalculus.Wall.IsCircleTube.isGoodNull_comp_isotopy`: ambient isotopies keep it.
-/

open Set Function Filter Topology Canon
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z : ClosedFour} {T T' : CircleModel → Z.carrier} {B : Set Z.carrier}

/-- A circle tube is good if its core is contractible and the frames along it are not. -/
def IsCircleTube.IsGoodNull (hT : IsCircleTube Z T) : Prop :=
  hT.coreMap.Nullhomotopic ∧
    ¬((frameIncl Z.orientation univ).comp (hT.frameLoop fun _ => mem_univ _)).Nullhomotopic

/-- Goodness read by a class on the frames over a set about the core which is zero exactly on the
closed curves contractible among all frames. -/
theorem IsCircleTube.isGoodNull_iff_of_forall (hT : IsCircleTube Z T)
    (hn : hT.coreMap.Nullhomotopic) (hB : ∀ θ, T (0, θ) ∈ B)
    {w : singularHomology 1 ↥(framesOn Z.orientation B) →+ ZMod 2}
    (hw : ∀ γ, w (closedCurveClass γ) = 0 ↔ ((frameIncl Z.orientation B).comp γ).Nullhomotopic) :
    hT.IsGoodNull ↔ w (closedCurveClass (hT.frameLoop hB)) = 1 := by
  have h2 : ∀ a : ZMod 2, ¬a = 0 ↔ a = 1 := by decide
  rw [← h2, hw]
  exact and_iff_right hn

/-- Goodness is seen near the core. -/
theorem IsCircleTube.isGoodNull_congr (hT : IsCircleTube Z T) (hT' : IsCircleTube Z T') {ε : ℝ}
    (hε : 0 < ε) (h : ∀ p : CircleModel, ‖p.1‖ ≤ ε → T' p = T p) :
    hT'.IsGoodNull ↔ hT.IsGoodNull := by
  have hgerm : ∀ θ : Circle, T' =ᶠ[𝓝 (((0 : EuclideanSpace ℝ (Fin 3)), θ) : CircleModel)] T :=
    fun θ => by
    filter_upwards [(continuous_norm.comp continuous_fst).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show ‖((0 : EuclideanSpace ℝ (Fin 3)), θ).1‖ < ε by simpa))] with p hp
    exact h p (le_of_lt hp)
  have hc : hT'.coreMap = hT.coreMap := ContinuousMap.ext fun θ => (hgerm θ).eq_of_nhds
  rw [IsGoodNull, IsGoodNull, hc,
    hT.frameLoop_congr hT' (fun _ => mem_univ _) (fun _ => mem_univ _) hgerm]

/-- **Goodness is kept by ambient isotopies.** -/
theorem IsCircleTube.isGoodNull_comp_isotopy (hT : IsCircleTube Z T) {U : Set Z.carrier}
    {Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier} (hΦ : IsAmbientIsotopy Z U Φ) (t : ℝ) :
    (hT.comp_isotopy hΦ t).IsGoodNull ↔ hT.IsGoodNull := by
  have h1 : hT.coreMap.Homotopic (hT.comp_isotopy hΦ t).coreMap :=
    ⟨⟨⟨fun p => Φ (p.1 * t) (T (0, p.2)), hΦ.contMDiff.continuous.comp ((by fun_prop :
      Continuous fun p : unitInterval × Circle => (p.1 * t : ℝ)).prodMk
        (hT.coreMap.continuous.comp continuous_snd))⟩,
      fun θ => by simp [hΦ.zero]; rfl, fun θ => by simp; rfl⟩⟩
  let m := hΦ.moveFrames isOpen_univ (subset_univ U)
  have h2 : (hT.frameLoop (B := univ) fun _ => mem_univ _).Homotopic
      ((hT.comp_isotopy hΦ t).frameLoop fun _ => mem_univ _) :=
    ⟨⟨⟨fun p => m (p.1 * t, hT.frameLoop (fun _ => mem_univ _) p.2),
        m.continuous.comp (by fun_prop)⟩,
      fun θ => by
        show m (((0 : unitInterval) : ℝ) * t, _) = _
        rw [Icc.coe_zero, zero_mul, hΦ.moveFrames_zero],
      fun θ => by
        show m (((1 : unitInterval) : ℝ) * t, _) = _
        rw [Icc.coe_one, one_mul]
        exact hT.pushOn_frameLoop (hT.comp_isotopy hΦ t) isOpen_univ (Φ t).contMDiff
          (fun x _ => hΦ.preserves t x) (hΦ.mapsTo (subset_univ U) t) _ _ rfl θ⟩⟩
  have h3 : ∀ {X : Type} [TopologicalSpace X] {γ δ : C(Circle, X)}, γ.Homotopic δ →
      (δ.Nullhomotopic ↔ γ.Nullhomotopic) := fun h =>
    ⟨fun ⟨x, hx⟩ => ⟨x, h.trans hx⟩, fun ⟨x, hx⟩ => ⟨x, h.symm.trans hx⟩⟩
  exact and_congr (h3 h1) (not_congr (h3 ((ContinuousMap.Homotopic.refl _).comp h2)))

/-- Closed curves in a tube about a contractible circle are contractible. -/
theorem IsCircleTube.nullhomotopic_of_range (hT : IsCircleTube Z T) (hn : hT.coreMap.Nullhomotopic)
    (γ : C(Circle, ↥(range T))) :
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range T), Z.carrier)).comp γ).Nullhomotopic := by
  let e := hT.isOpenEmbedding.isEmbedding.toHomeomorph
  let c : C(Circle, CircleModel) := ⟨fun θ => e.symm (γ θ), by fun_prop⟩
  have hc : ∀ θ, T (c θ) = γ θ := fun θ => congrArg Subtype.val (e.apply_symm_apply (γ θ))
  obtain ⟨x, hx⟩ := (hn.comp_left (⟨fun θ => (c θ).2, by fun_prop⟩ : C(Circle, Circle)))
  refine ⟨x, .trans ⟨⟨⟨fun p => T ((1 - p.1 : ℝ) • (c p.2).1, (c p.2).2),
    hT.isOpenEmbedding.continuous.comp (by fun_prop)⟩, fun θ => ?_, fun θ => ?_⟩⟩ hx⟩
  · show T ((1 - ((0 : unitInterval) : ℝ)) • (c θ).1, (c θ).2) = _
    rw [Icc.coe_zero, sub_zero, one_smul]
    exact hc θ
  · show T ((1 - ((1 : unitInterval) : ℝ)) • (c θ).1, (c θ).2) = _
    rw [Icc.coe_one, sub_self, zero_smul]
    rfl

/-- **The twist changes goodness** if no turn bounds. -/
theorem IsCircleTube.isGoodNull_twist_iff [ConnectedSpace Z.carrier] {x : Z.carrier}
    (hx : ¬TurnBounds univ x) (hT : IsCircleTube Z T) (hn : hT.coreMap.Nullhomotopic) :
    hT.twist.IsGoodNull ↔ ¬hT.IsGoodNull := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : PathConnectedSpace ↥(range T) := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_range hT.isOpenEmbedding.continuous)
  obtain ⟨w, hw, hw0⟩ := exists_isTurnOdd_nullhomotopic (hT.nullhomotopic_of_range hn) hx
  have hB : ∀ θ, T (0, θ) ∈ range T := fun θ => mem_range_self _
  have hB' : ∀ θ, linearTube T axialTwist (0, θ) ∈ range T := fun θ => mem_range_self _
  have hn' : hT.twist.coreMap.Nullhomotopic := by
    convert hn using 1
    exact ContinuousMap.ext fun θ => congrArg (fun v => T (v, θ)) (map_zero (axialTwist θ))
  rw [hT.isGoodNull_iff_of_forall hn hB hw0, hT.twist.isGoodNull_iff_of_forall hn' hB' hw0,
    hw.apply_frameLoop_twist hT.isOpen_range hT hB hB']
  generalize w (closedCurveClass (hT.frameLoop hB)) = a
  revert a
  decide

end HandleCalculus.Wall
