/-
Two filled covers glued along their ends.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Pairing.Proofs.DedekindOfPair
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.CoverEnd
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.SmoothEndGluing

/-!
# Two fillings glued

A diffeomorphism of the cover surfaces of two twists which carries the roots of unity by an
automorphism glues the two filled covers, the action on the second twisted by the automorphism,
into a closed 4-manifold.  It has two fixed points, the new origins, with the weights `(1, -q)`
and `(1, -q')`, the second twisted and with the opposite orientation.

## Main definitions and results

* `Knot.CassonGordon.Collar.Matching`, `Knot.CassonGordon.Collar.Matching.Glued`.
* `Knot.CassonGordon.Collar.Matching.corners`,
  `Knot.CassonGordon.Collar.Matching.isCornerAction_corners`.
-/

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon

open FurtherProofs.RationalSurgery
open FurtherProofs.RationalSurgery.Knot.CassonGordon.SquareSurface
  (pairEquiv cornerRot coordOrientation)
open FurtherProofs.RationalSurgery.CassonGordon (Twist CornerData glueEnds IsCylinderEnd)

/-- The second entry of a pair is at most the length of its real coordinates. -/
theorem norm_snd_le_norm_pairEquiv (z : ℂ × ℂ) : ‖z.2‖ ≤ ‖pairEquiv z‖ := by
  rw [SquareSurface.pairEquiv_apply, LinearIsometryEquiv.norm_map]
  simpa using PiLp.norm_apply_le (!₂[z.1, z.2] : EuclideanSpace ℂ (Fin 2)) 1

namespace Collar

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {W : Type} [TopologicalSpace W] [T2Space W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W]
  (p : ℕ) [NeZero p] {β : Belt N} (col : Collar β W) (q q' : ℤ)

/-- The cover surface is not empty. -/
instance : Nonempty (β.Surface p q) :=
  ⟨(β.turning p q).inl (Classical.arbitrary _)⟩

/-- A diffeomorphism of two cover surfaces carrying the roots of unity by an automorphism. -/
structure Matching (β : Belt N) where
  /-- The map. -/
  homeo : β.Surface p q ≃ₜ β.Surface p q'
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ homeo
  /-- The automorphism. -/
  twist : Multiplicative (ZMod p) →* Multiplicative (ZMod p)
  /-- It is bijective. -/
  bijective : Bijective twist
  /-- The map carries the action. -/
  map_smul : ∀ g y, homeo (g • y) = twist g • homeo y

namespace Matching

variable {p q q'} (μ : Matching p q q' β)

/-- The second end. -/
def secondEnd (x : β.Surface p q × ℝ) : Twist μ.twist (col.Filled p q') :=
  col.coverEnd p q' (μ.homeo x.1, x.2)

omit [T2Space W] in
/-- The second end is a local diffeomorphism. -/
theorem isLocalDiffeomorph_secondEnd :
    IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ (μ.secondEnd col) := fun x =>
  IsLocalDiffeomorphAt.comp (𝓡 4) _ (g := col.coverEnd p q')
    ((μ.isLocalDiffeomorph x.1).prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph x.2))
    (col.isLocalDiffeomorph_coverEnd p q' _)

/-- The second end is an end. -/
theorem isCylinderEnd_secondEnd : IsCylinderEnd (μ.secondEnd col) := by
  have h := col.isCylinderEnd_coverEnd p q'
  have himage : ∀ S : Set ℝ,
      μ.secondEnd col '' (univ ×ˢ S) = col.coverEnd p q' '' (univ ×ˢ S) := fun S => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(μ.homeo x.1, x.2), ⟨mem_univ _, hx.2⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(μ.homeo.symm x.1, x.2), ⟨mem_univ _, hx.2⟩,
        congrArg (fun y => col.coverEnd p q' (y, x.2)) (μ.homeo.apply_symm_apply x.1)⟩
  exact ⟨h.isOpenEmbedding.comp (μ.homeo.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding,
    fun t => by rw [himage]; exact h.isClosed_tail t,
    fun t => by rw [himage]; exact h.isCompact_core t⟩

omit [T2Space W] in
/-- The second end is equivariant. -/
theorem smul_secondEnd (g : Multiplicative (ZMod p)) (x : β.Surface p q × ℝ) :
    g • μ.secondEnd col x = μ.secondEnd col (g • x.1, x.2) := by
  show μ.twist g • col.coverEnd p q' (μ.homeo x.1, x.2) =
    col.coverEnd p q' (μ.homeo (g • x.1), x.2)
  rw [μ.map_smul]
  exact col.smul_coverEnd p q' (μ.twist g) _

/-- The gluing of the two ends. -/
def gluing : OpenGluing (col.Filled p q) (Twist μ.twist (col.Filled p q')) :=
  glueEnds (col.isCylinderEnd_coverEnd p q).isOpenEmbedding
    (μ.isCylinderEnd_secondEnd col).isOpenEmbedding

/-- The gluing is smooth. -/
theorem isSmooth_gluing : (μ.gluing col).IsSmooth (𝓡 4) ∞ :=
  isSmooth_glueEnds (col.isLocalDiffeomorph_coverEnd p q) (μ.isLocalDiffeomorph_secondEnd col)

/-- **The glued manifold.** -/
@[reducible] def Glued : Type := (μ.gluing col).Space

/-- It is a manifold. -/
instance : IsManifold (𝓡 4) ∞ (μ.Glued col) := OpenGluing.isManifold (μ.isSmooth_gluing col)

/-- It is a manifold of class one. -/
instance : IsManifold (𝓡 4) 1 (μ.Glued col) := IsManifold.of_le (n := ∞) (by simp)

/-- It is Hausdorff. -/
instance : T2Space (μ.Glued col) :=
  CassonGordon.t2Space_glueEnds _ _ ((col.isCylinderEnd_coverEnd p q).isClosed_tail 0)
    ((μ.isCylinderEnd_secondEnd col).isClosed_tail 0)

/-- It is compact. -/
instance : CompactSpace (μ.Glued col) :=
  CassonGordon.compactSpace_glueEnds (col.isCylinderEnd_coverEnd p q)
    (μ.isCylinderEnd_secondEnd col)

/-- The gluing commutes with the roots of unity. -/
theorem isEquivariantGluing_gluing :
    CassonGordon.IsEquivariantGluing (Multiplicative (ZMod p)) (μ.gluing col) :=
  isEquivariantGluing_glueEnds (fun g x => col.smul_coverEnd p q g x) (μ.smul_secondEnd col)

/-- The roots of unity act on the glued manifold. -/
instance : MulAction (Multiplicative (ZMod p)) (μ.Glued col) :=
  CassonGordon.gluedAction (μ.isEquivariantGluing_gluing col)

/-- The action on the first filling. -/
theorem smul_gluing_inl (g : Multiplicative (ZMod p)) (x : col.Filled p q) :
    g • (μ.gluing col).inl x = (μ.gluing col).inl (g • x) := rfl

/-- The action on the second filling. -/
theorem smul_gluing_inr (g : Multiplicative (ZMod p)) (y : Twist μ.twist (col.Filled p q')) :
    g • (μ.gluing col).inr y = (μ.gluing col).inr (g • y) :=
  CassonGordon.gluedSMul_inr (μ.isEquivariantGluing_gluing col) g y

/-- The action is smooth. -/
theorem contMDiff_smul_glued (g : Multiplicative (ZMod p)) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : μ.Glued col → μ.Glued col) := by
  have hD := μ.isSmooth_gluing col
  refine OpenGluing.contMDiff_desc hD (f := fun x => (μ.gluing col).inl (g • x))
    (g := fun y => (μ.gluing col).inr (g • y))
    (fun x hx => (μ.gluing col).inl_eq_inr_iff.2
      ⟨(μ.isEquivariantGluing_gluing col).smul_mem g x hx,
        (μ.isEquivariantGluing_gluing col).σ_smul g x hx⟩) ?_ ?_
  · exact (OpenGluing.contMDiff_inl hD).comp (col.contMDiff_smul_filled p q g)
  · refine (OpenGluing.contMDiff_inr hD).comp ?_
    exact col.contMDiff_smul_filled p q' (μ.twist g)

/-- The action is continuous. -/
instance : ContinuousConstSMul (Multiplicative (ZMod p)) (μ.Glued col) :=
  ⟨fun g => (μ.contMDiff_smul_glued col g).continuous⟩

/-- The coordinates about the two origins. -/
def cornerMap : Bool → EuclideanSpace ℝ (Fin 4) → μ.Glued col
  | true => (μ.gluing col).inl ∘ (col.handle p q).inl
  | false => fun x => (μ.gluing col).inr ((col.handle p q').inl x)

/-- The coordinates are open embeddings. -/
theorem isOpenEmbedding_cornerMap : ∀ i, IsOpenEmbedding (μ.cornerMap col i)
  | true => (μ.gluing col).isOpenEmbedding_inl.comp (col.handle p q).isOpenEmbedding_inl
  | false => IsOpenEmbedding.comp (g := (μ.gluing col).inr)
      (μ.gluing col).isOpenEmbedding_inr (col.handle p q').isOpenEmbedding_inl

/-- The coordinates are local diffeomorphisms. -/
theorem isLocalDiffeomorph_cornerMap :
    ∀ i, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (μ.cornerMap col i)
  | true => fun x => (OpenGluing.isLocalDiffeomorphAt_inl (col.isSmooth_handle p q) x).comp _ _
      (OpenGluing.isLocalDiffeomorphAt_inl (μ.isSmooth_gluing col) _)
  | false => fun x => IsLocalDiffeomorphAt.comp (𝓡 4) _ (g := (μ.gluing col).inr)
      (OpenGluing.isLocalDiffeomorphAt_inl (col.isSmooth_handle p q') x)
      (OpenGluing.isLocalDiffeomorphAt_inr (μ.isSmooth_gluing col) _)

/-- The actions in the coordinates. -/
theorem smul_cornerMap : ∀ (i : Bool) (g : Multiplicative (ZMod p)) (x : EuclideanSpace ℝ (Fin 4)),
    g • μ.cornerMap col i x = μ.cornerMap col i
      (SquarePair.weights ((-q : ℤ) : ZMod p) ((-q' : ℤ) : ZMod p) μ.twist i g x)
  | true => fun _ _ => rfl
  | false => fun g x => by
      exact μ.smul_gluing_inr col g ((col.handle p q').inl x)

omit [T2Space N] [T2Space W] in
/-- The level near an origin is zero. -/
theorem level_inl_eq_zero (r : ℤ) {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ < 1) :
    col.level p r ((col.handle p r).inl x) = 0 := by
  obtain ⟨z, rfl⟩ := pairEquiv.surjective x
  have h : ‖z.2‖ ≤ 1 := ((norm_snd_le_norm_pairEquiv z).trans_lt hx).le
  rw [level_inl, pairEquiv.symm_apply_apply, handleLevel, excess_of_le_one h, zero_mul]

/-- The two unit balls about the origins are apart. -/
theorem disjoint_cornerBalls :
    Disjoint (μ.cornerMap col true '' ball 0 1) (μ.cornerMap col false '' ball 0 1) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, -, e⟩
  obtain ⟨⟨z, hz⟩, -⟩ := (μ.gluing col).inl_eq_inr_iff.1
    (e.symm : (μ.gluing col).inl ((col.handle p q).inl x) = _)
  have h := col.level_coverEnd p q z
  rw [hz, level_inl_eq_zero col q (mem_ball_zero_iff.1 hx)] at h
  exact (Real.exp_pos _).ne h

/-- The charts about the two origins. -/
def cornerChart (i : Bool) : OpenPartialHomeomorph (μ.Glued col) (EuclideanSpace ℝ (Fin 4)) :=
  (((μ.isOpenEmbedding_cornerMap col i).toOpenPartialHomeomorph _).restrOpen
    (ball 0 1) isOpen_ball).symm

/-- The domain of a chart. -/
theorem cornerChart_source (i : Bool) :
    (μ.cornerChart col i).source = μ.cornerMap col i '' ball 0 1 := by
  show (((μ.isOpenEmbedding_cornerMap col i).toOpenPartialHomeomorph _).restrOpen
    (ball 0 1) isOpen_ball).target = _
  rw [← OpenPartialHomeomorph.image_source_eq_target]
  simp [IsOpenEmbedding.toOpenPartialHomeomorph]

/-- The image of a chart. -/
theorem cornerChart_target (i : Bool) : (μ.cornerChart col i).target = ball 0 1 := by
  show (((μ.isOpenEmbedding_cornerMap col i).toOpenPartialHomeomorph _).restrOpen
    (ball 0 1) isOpen_ball).source = _
  simp [IsOpenEmbedding.toOpenPartialHomeomorph]

/-- A chart undoes the coordinates. -/
theorem cornerChart_cornerMap (i : Bool) (x : EuclideanSpace ℝ (Fin 4)) :
    μ.cornerChart col i (μ.cornerMap col i x) = x :=
  (μ.isOpenEmbedding_cornerMap col i).toOpenPartialHomeomorph_left_inv

/-- **The two marked points.** -/
def corners :
    CornerData (⊥ : Subgroup (Multiplicative (ZMod p))) (μ.Glued col) Bool where
  chart := μ.cornerChart col
  contMDiffOn_chart i := by
    rw [cornerChart_source]
    rintro _ ⟨x, -, rfl⟩
    exact (Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := μ.cornerMap col i)
      (μ.isLocalDiffeomorph_cornerMap col i x) (j' := id)
      ((Diffeomorph.refl (𝓡 4) _ ∞).isLocalDiffeomorph x)
      (Eventually.of_forall (μ.cornerChart_cornerMap col i))).contMDiffAt.contMDiffWithinAt
  contMDiffOn_symm i :=
    (μ.isLocalDiffeomorph_cornerMap col i).contMDiff.contMDiffOn
  rot := 1
  centre i := μ.cornerMap col i 0
  centre_mem i := by
    rw [cornerChart_source]
    exact ⟨0, mem_ball_self one_pos, rfl⟩
  chart_centre i := μ.cornerChart_cornerMap col i 0
  smul_mem h i x hx := by
    rw [Subsingleton.elim h 1, one_smul]
    exact hx
  chart_smul h i x hx := by
    rw [Subsingleton.elim h 1, one_smul]
    rfl
  disjoint := by
    intro i j hne
    show Disjoint (μ.cornerChart col i).source (μ.cornerChart col j).source
    rw [cornerChart_source, cornerChart_source]
    cases i <;> cases j
    exacts [absurd rfl hne, (μ.disjoint_cornerBalls col).symm, μ.disjoint_cornerBalls col,
      absurd rfl hne]
  radius := 1 / 2
  radius_pos := one_half_pos
  closedBall_subset i := by
    rw [cornerChart_target]
    exact closedBall_subset_ball (by norm_num)
  free h _ _ _ := Subsingleton.elim h 1

/-- **The roots of unity at the marked points.** -/
theorem isCornerAction_corners (hq : IsUnit ((q : ℤ) : ZMod p)) (hq' : IsUnit ((q' : ℤ) : ZMod p)) :
    (μ.corners col).IsCornerAction
      (SquarePair.weights ((-q : ℤ) : ZMod p) ((-q' : ℤ) : ZMod p) μ.twist) := by
  have hmem : ∀ (g : Multiplicative (ZMod p)) (i : Bool) (x : EuclideanSpace ℝ (Fin 4)),
      x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        SquarePair.weights ((-q : ℤ) : ZMod p) ((-q' : ℤ) : ZMod p) μ.twist i g x ∈ ball 0 1 := by
    intro g i x hx
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_ball_zero_iff.1 hx
  refine ⟨fun g i x hx => ?_, fun g i x hx => ?_, fun g x hx e => ?_⟩
  · change x ∈ (μ.cornerChart col i).source at hx
    show g • x ∈ (μ.cornerChart col i).source
    rw [cornerChart_source] at hx ⊢
    obtain ⟨v, hv, rfl⟩ := hx
    exact ⟨_, hmem g i v hv, (μ.smul_cornerMap col i g v).symm⟩
  · change x ∈ (μ.cornerChart col i).source at hx
    show μ.cornerChart col i (g • x) =
      SquarePair.weights ((-q : ℤ) : ZMod p) ((-q' : ℤ) : ZMod p) μ.twist i g
        (μ.cornerChart col i x)
    rw [cornerChart_source] at hx
    obtain ⟨v, -, rfl⟩ := hx
    rw [μ.smul_cornerMap col, cornerChart_cornerMap, cornerChart_cornerMap]
  · obtain ⟨y | y, rfl⟩ := (μ.gluing col).surjective_proj x
    · change g • (μ.gluing col).inl y = (μ.gluing col).inl y at e
      rw [μ.smul_gluing_inl col] at e
      exact col.eq_one_of_smul_eq_filled p q
        (fun h => hx ⟨true, (congrArg (μ.gluing col).inl h).symm⟩) hq
        ((μ.gluing col).inl_injective e)
    · change g • (μ.gluing col).inr y = (μ.gluing col).inr y at e
      rw [μ.smul_gluing_inr col] at e
      refine μ.bijective.1 ?_
      rw [map_one]
      exact col.eq_one_of_smul_eq_filled p q' (y := y)
        (fun h => hx ⟨false, (congrArg (μ.gluing col).inr h).symm⟩) hq'
        ((μ.gluing col).inr_injective e)

omit [T2Space W] in
/-- The twisted action keeps what the action keeps. -/
theorem preserves_twist_smul {o : Manifold.Orientation (𝓡 4) (col.Filled p q')}
    (ho : ∀ g : Multiplicative (ZMod p),
      o.Preserves o (g • · : col.Filled p q' → col.Filled p q')) (g : Multiplicative (ZMod p)) :
    (-(show Manifold.Orientation (𝓡 4) (Twist μ.twist (col.Filled p q')) from o)).Preserves
      (-(show Manifold.Orientation (𝓡 4) (Twist μ.twist (col.Filled p q')) from o))
      (g • · : Twist μ.twist (col.Filled p q') → Twist μ.twist (col.Filled p q')) :=
  Orientation.preserves_neg_neg_iff.2 (ho (μ.twist g))

/-- An orientation with the given restrictions to the two fillings is kept by the action. -/
theorem preserves_smul_glued {o₁ : Manifold.Orientation (𝓡 4) (col.Filled p q)}
    {o₂ : Manifold.Orientation (𝓡 4) (col.Filled p q')}
    {o : Manifold.Orientation (𝓡 4) (μ.Glued col)}
    (h₁ : o₁.Preserves o (μ.gluing col).inl)
    (h₂ : (-(show Manifold.Orientation (𝓡 4) (Twist μ.twist (col.Filled p q')) from o₂)).Preserves o
      (μ.gluing col).inr)
    (hg₁ : ∀ g : Multiplicative (ZMod p),
      o₁.Preserves o₁ (g • · : col.Filled p q → col.Filled p q))
    (hg₂ : ∀ g : Multiplicative (ZMod p),
      o₂.Preserves o₂ (g • · : col.Filled p q' → col.Filled p q'))
    (g : Multiplicative (ZMod p)) : o.Preserves o (g • · : μ.Glued col → μ.Glued col) := by
  have hD := μ.isSmooth_gluing col
  have hg := (μ.contMDiff_smul_glued col g).mdifferentiable (by simp)
  intro y
  obtain ⟨x | x, rfl⟩ := (μ.gluing col).surjective_proj y
  · have hi := (OpenGluing.contMDiff_inl hD).mdifferentiable (by simp)
    show o.PreservesAt o _ ((μ.gluing col).inl x)
    refine Orientation.PreservesAt.of_comp_right (h₁ x) ?_ (hg _) (hi x)
    exact Orientation.PreservesAt.comp (g := (μ.gluing col).inl)
      (f := fun z : col.Filled p q => g • z) (h₁ _) (hg₁ g x) (hi _)
      ((col.contMDiff_smul_filled p q g).mdifferentiable (by simp) x)
  · have hi := (OpenGluing.contMDiff_inr hD).mdifferentiable (by simp)
    show o.PreservesAt o _ ((μ.gluing col).inr x)
    refine Orientation.PreservesAt.of_comp_right (h₂ x) ?_ (hg _) (hi x)
    refine (Orientation.PreservesAt.comp (g := (μ.gluing col).inr)
      (f := fun z : Twist μ.twist (col.Filled p q') => g • z) (h₂ _)
      (μ.preserves_twist_smul col hg₂ g x) (hi _)
      ((col.contMDiff_smul_filled p q' (μ.twist g)).mdifferentiable (by simp) x)
      ).congr_of_eventuallyEq (Eventually.of_forall fun z => (μ.smul_gluing_inr col g z).symm)

/-- The orientation in a chart about an origin. -/
theorem preservesAt_cornerChart {o : Manifold.Orientation (𝓡 4) (μ.Glued col)} (i : Bool)
    {oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
    (h : (Orientation.ofModel (𝓡 4) oE).PreservesAt o (μ.cornerMap col i) 0) :
    o.PreservesAt (Orientation.ofModel (𝓡 4) oE) ((μ.corners col).chart i)
      ((μ.corners col).centre i) := by
  refine Orientation.PreservesAt.of_comp_right (j := μ.cornerMap col i) (w := 0) h ?_ ?_
    ((μ.isLocalDiffeomorph_cornerMap col i 0).contMDiffAt.mdifferentiableAt (by simp))
  · exact (Orientation.preservesAt_id _ _).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (μ.cornerChart_cornerMap col i z).symm)
  · exact (((μ.corners col).contMDiffOn_chart i).contMDiffAt
      (((μ.corners col).chart i).open_source.mem_nhds
        ((μ.corners col).centre_mem i))).mdifferentiableAt (by simp)

end Matching

end Collar

end FurtherProofs.RationalSurgery.Knot.CassonGordon
