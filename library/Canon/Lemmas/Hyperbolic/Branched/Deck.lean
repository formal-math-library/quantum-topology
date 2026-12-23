/-
Developing maps and deck transformations of a lifted covering.
-/
import Canon.Lemmas.Covering.Continuation
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.Branched.Completion

/-!
# Developing maps and deck transformations

A covering of the smooth part of a cone manifold by a simply connected space has a developing map,
unique up to an isometry of hyperbolic space.  A deck transformation preserves the lifted lengths,
so it acts on the completion by an isometry that the developing map turns into an isometry of
hyperbolic space.

## Main results

* `Hyperbolic.Branched.exists_dev`, `exists_isometry_dev_eq`.
* `Hyperbolic.Branched.LiftedSpace.deckIsometry`, `exists_holonomy`.
-/

open Set Metric Filter Topology
open UniformSpace (Completion)
open scoped ENNReal NNReal

noncomputable section

namespace Hyperbolic.Branched

variable {E Y : Type*} [TopologicalSpace E] [MetricSpace Y] {π : E → Y}

/-- A chart after the projection is open. -/
theorem isOpen_image_chart (h : IsLiftCover π) {y₀ : Y} {ε : ℝ} {f : Y → UpperHalfSpace}
    (hf : ∀ a ∈ ball y₀ ε, ∀ b ∈ ball y₀ ε, dist (f a) (f b) = dist a b)
    (himg : f '' ball y₀ ε = ball (f y₀) ε) {O : Set E} (hO : IsOpen O)
    (hsub : O ⊆ π ⁻¹' ball y₀ ε) : IsOpen ((fun q => f (π q)) '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨η, hη, hηO⟩ := Metric.mem_nhds_iff.1
    (show π '' O ∈ 𝓝 (π q) by
      rw [← h.isCoveringMapOn.isLocalHomeomorphOn.map_nhds_eq (x := q) (mem_range_self q)]
      exact image_mem_map (hO.mem_nhds hq))
  obtain ⟨η', hη', hball⟩ := Metric.isOpen_iff.1 (isOpen_ball (x := f y₀) (ε := ε)) (f (π q))
    (himg ▸ mem_image_of_mem f (hsub hq))
  refine Metric.mem_nhds_iff.2 ⟨min η η', lt_min hη hη', fun u hu => ?_⟩
  obtain ⟨a, ha, rfl⟩ := (himg ▸ hball (ball_subset_ball (min_le_right _ _) hu) :
    u ∈ f '' ball y₀ ε)
  rw [mem_ball, hf a ha _ (hsub hq)] at hu
  obtain ⟨q', hq', rfl⟩ := hηO (mem_ball.2 (hu.trans_le (min_le_left _ _)))
  exact ⟨q', hq', rfl⟩

/-- A map that preserves the distance downstairs near a point is near it a given chart followed by
an isometry. -/
theorem exists_germ (h : IsLiftCover π) {dev : E → UpperHalfSpace} {x : E} {W : Set E}
    (hW : W ∈ 𝓝 x) (hd : ∀ q ∈ W, ∀ q' ∈ W, dist (dev q) (dev q') = dist (π q) (π q'))
    {y₀ : Y} {ε : ℝ} {f : Y → UpperHalfSpace}
    (hf : ∀ a ∈ ball y₀ ε, ∀ b ∈ ball y₀ ε, dist (f a) (f b) = dist a b)
    (himg : f '' ball y₀ ε = ball (f y₀) ε) (hx : π x ∈ ball y₀ ε) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ y in 𝓝 x, dev y = g (f (π y)) := by
  obtain ⟨δ, hδ, U, hU, hxU, himgU, hinj, -, -⟩ := exists_sheet h x
  obtain ⟨O, hOW, hO, hxO⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hW (hU.mem_nhds hxU))
    (h.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hx)))
  have hopen := isOpen_image_chart h hf himg hO fun q hq => (hOW hq).2
  have : Nonempty E := ⟨x⟩
  choose! s hs hfs using fun (u : UpperHalfSpace) (hu : u ∈ (fun q => f (π q)) '' O) => hu
  obtain ⟨g, hg⟩ := UpperHalfSpace.exists_isometryEquiv_eqOn hopen ⟨_, mem_image_of_mem _ hxO⟩
    (φ := fun u => dev (s u)) fun a ha b hb => by
      show dist (dev (s a)) (dev (s b)) = _
      rw [hd _ (hOW (hs a ha)).1.1 _ (hOW (hs b hb)).1.1,
        ← hf _ (hOW (hs a ha)).2 _ (hOW (hs b hb)).2, show f (π (s a)) = a from hfs a ha,
        show f (π (s b)) = b from hfs b hb]
  refine ⟨g, ?_⟩
  filter_upwards [hO.mem_nhds hxO] with q hq
  have hu := mem_image_of_mem (fun q => f (π q)) hq
  rw [← hg _ hu]
  congr 1
  refine hinj (hOW hq).1.2 (hOW (hs _ hu)).1.2 ?_
  refine dist_eq_zero.1 ?_
  rw [← hf _ (hOW hq).2 _ (hOW (hs _ hu)).2, show f (π (s (f (π q)))) = f (π q) from hfs _ hu,
    dist_self]

/-- The chosen charts at the projections of the points. -/
theorem exists_charts (h : IsLiftCover π) : ∃ (r : E → ℝ) (f : E → Y → UpperHalfSpace),
    ∀ p, 0 < r p ∧ (∀ a ∈ ball (π p) (r p), ∀ b ∈ ball (π p) (r p),
      dist (f p a) (f p b) = dist a b) ∧ f p '' ball (π p) (r p) = ball (f p (π p)) (r p) := by
  choose r hr f hf himg using h.smooth
  exact ⟨r, f, fun p => ⟨hr p, hf p, himg p⟩⟩

/-- **Developing maps exist.** -/
theorem exists_dev (h : IsLiftCover π) [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] :
    ∃ dev : E → UpperHalfSpace, ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U,
      dist (dev q) (dev q') = dist (π q) (π q') := by
  obtain ⟨r, f, hc⟩ := exists_charts h
  let _ : MulAction (UpperHalfSpace ≃ᵢ UpperHalfSpace) UpperHalfSpace :=
    { smul := fun g p => g p
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  obtain ⟨dev, hdev⟩ := exists_forall_eventually_eq_smul (B := E) (Y := UpperHalfSpace)
    (G := UpperHalfSpace ≃ᵢ UpperHalfSpace) (ι := E) (U := fun p => π ⁻¹' ball (π p) (r p))
    (f := fun p q => f p (π q)) (fun p => isOpen_ball.preimage h.continuous)
    (fun p => ⟨p, mem_ball_self (hc p).1⟩)
    (fun p p' x hx => exists_germ h (dev := fun q => f p' (π q))
      ((isOpen_ball.preimage h.continuous).mem_nhds hx.2) (fun a ha b hb => (hc p').2.1 _ ha _ hb)
      (hc p).2.1 (hc p).2.2 hx.1)
    (fun p x hx g hg => by
      obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1
        (inter_mem hg ((isOpen_ball.preimage h.continuous).mem_nhds hx))
      refine eq_one_of_forall_mem_apply_eq_self
        (isOpen_image_chart h (hc p).2.1 (hc p).2.2 hOo fun q hq => (hO hq).2)
        ⟨_, mem_image_of_mem _ hxO⟩ ?_
      rintro _ ⟨q, hq, rfl⟩
      exact (hO hq).1)
  refine ⟨dev, fun p => ?_⟩
  obtain ⟨g, hg⟩ := hdev p p (mem_ball_self (hc p).1)
  refine ⟨_, inter_mem hg ((isOpen_ball.preimage h.continuous).mem_nhds
    (mem_ball_self (hc p).1)), fun q hq q' hq' => ?_⟩
  rw [show dev q = g (f p (π q)) from hq.1, show dev q' = g (f p (π q')) from hq'.1, g.dist_eq,
    (hc p).2.1 _ hq.2 _ hq'.2]

/-- **Uniqueness of developing maps.** -/
theorem exists_isometry_dev_eq (h : IsLiftCover π) {dev dev' : E → UpperHalfSpace}
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev q) (dev q') = dist (π q) (π q'))
    (hdev' : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev' q) (dev' q') = dist (π q) (π q')) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ x, dev' x = g (dev x) := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨x₀⟩⟩
  · exact ⟨1, fun x => isEmptyElim x⟩
  have : PathConnectedSpace E := ⟨⟨x₀⟩, h.joined⟩
  obtain ⟨r, f, hc⟩ := exists_charts h
  let _ : MulAction (UpperHalfSpace ≃ᵢ UpperHalfSpace) UpperHalfSpace :=
    { smul := fun g p => g p
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  refine exists_forall_eq_smul_of_eventually_eq_smul (U := fun p => π ⁻¹' ball (π p) (r p))
    (f := fun p q => f p (π q)) (fun p => ⟨p, mem_ball_self (hc p).1⟩) (fun p x hx g hg => ?_)
    (fun p x hx => ?_) (fun p x hx => ?_)
  · obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1
      (inter_mem hg ((isOpen_ball.preimage h.continuous).mem_nhds hx))
    refine eq_one_of_forall_mem_apply_eq_self
      (isOpen_image_chart h (hc p).2.1 (hc p).2.2 hOo fun q hq => (hO hq).2)
      ⟨_, mem_image_of_mem _ hxO⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    exact (hO hq).1
  · obtain ⟨W, hW, hd⟩ := hdev x
    exact exists_germ h hW hd (hc p).2.1 (hc p).2.2 hx
  · obtain ⟨W, hW, hd⟩ := hdev' x
    exact exists_germ h hW hd (hc p).2.1 (hc p).2.2 hx

namespace LiftedSpace

variable {h : IsLiftCover π}

/-- A deck transformation preserves the lifted distance. -/
theorem liftEDist_deck (γ : E ≃ₜ E) (hγ : ∀ p, π (γ p) = π p) (p q : E) :
    liftEDist π (γ p) (γ q) = liftEDist π p q := by
  have key : ∀ (γ : E ≃ₜ E), (∀ p, π (γ p) = π p) → ∀ p q,
      liftEDist π (γ p) (γ q) ≤ liftEDist π p q := fun γ hγ p q => le_iInf fun c => by
    refine iInf_le_of_le (c.map γ.continuous) (le_of_eq ?_)
    simp only [Path.map_coe, Function.comp_def, hγ]
  refine le_antisymm (key γ hγ p q) ?_
  have := key γ.symm (fun p => by rw [← hγ (γ.symm p), γ.apply_symm_apply]) (γ p) (γ q)
  rwa [γ.symm_apply_apply, γ.symm_apply_apply] at this

/-- A deck transformation as an isometry of the lifted space. -/
def deck (γ : E ≃ₜ E) (hγ : ∀ p, π (γ p) = π p) : LiftedSpace h ≃ᵢ LiftedSpace h where
  toEquiv := γ.toEquiv
  isometry_toFun p q := by
    rw [edist_eq, edist_eq]
    exact liftEDist_deck γ hγ p q

/-- The isometry of the completion of a deck transformation. -/
def deckIsometry (γ : E ≃ₜ E) (hγ : ∀ p, π (γ p) = π p) :
    Completion (LiftedSpace h) ≃ᵢ Completion (LiftedSpace h) where
  toFun := Completion.map (deck γ hγ)
  invFun := Completion.map (deck γ hγ).symm
  left_inv x := by
    rw [← Function.comp_apply (f := Completion.map (deck γ hγ).symm),
      Completion.map_comp (deck γ hγ).symm.isometry.uniformContinuous
        (deck γ hγ).isometry.uniformContinuous, IsometryEquiv.symm_comp_self, Completion.map_id,
      id]
  right_inv x := by
    rw [← Function.comp_apply (f := Completion.map (deck γ hγ)),
      Completion.map_comp (deck γ hγ).isometry.uniformContinuous
        (deck γ hγ).symm.isometry.uniformContinuous, IsometryEquiv.self_comp_symm,
      Completion.map_id, id]
  isometry_toFun := (deck γ hγ).isometry.completion_map

/-- The isometry of the completion extends the deck transformation. -/
theorem deckIsometry_coe (γ : E ≃ₜ E) (hγ : ∀ p, π (γ p) = π p) (p : LiftedSpace h) :
    deckIsometry γ hγ (p : Completion (LiftedSpace h)) =
      ((deck γ hγ p : LiftedSpace h) : Completion (LiftedSpace h)) :=
  Completion.map_coe (deck γ hγ).isometry.uniformContinuous p

/-- The projection is invariant. -/
theorem proj_deckIsometry [CompleteSpace Y] (γ : E ≃ₜ E) (hγ : ∀ p, π (γ p) = π p)
    (x : Completion (LiftedSpace h)) : proj (deckIsometry γ hγ x) = proj x :=
  Completion.ext' (lipschitz_proj_completion.continuous.comp (deckIsometry γ hγ).continuous)
    lipschitz_proj_completion.continuous (fun p => by
      simp only [Function.comp_apply, deckIsometry_coe, proj_coe]
      exact hγ p) x

/-- **The holonomy** of a deck transformation. -/
theorem exists_holonomy [CompleteSpace Y] {dev : E → UpperHalfSpace}
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev q) (dev q') = dist (π q) (π q'))
    (γ : E ≃ₜ E) (hγ : ∀ p, π (γ p) = π p) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ x : Completion (LiftedSpace h),
      extend dev (deckIsometry γ hγ x) = g (extend dev x) := by
  obtain ⟨g, hg⟩ := exists_isometry_dev_eq h hdev (dev' := fun p => dev (γ p)) fun p => by
    obtain ⟨U, hU, hd⟩ := hdev (γ p)
    exact ⟨γ ⁻¹' U, γ.continuous.continuousAt.preimage_mem_nhds hU,
      fun q hq q' hq' => by rw [hd _ hq _ hq', hγ, hγ]⟩
  have hc := (isDeveloping_extension (h := h) hdev).lipschitz.continuous
  refine ⟨g, Completion.ext' (hc.comp (deckIsometry γ hγ).continuous)
    (g.continuous.comp hc) fun p => ?_⟩
  simp only [deckIsometry_coe, extend_coe hdev]
  exact hg p

end LiftedSpace

end Hyperbolic.Branched
