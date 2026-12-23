/-
Families of surfaces with exchanged incoming and outgoing boundaries.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.CollarTurn
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Embeddings
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.FlatAnnuli
import Canon.Lemmas.StatementNotions.OpenModuli.HalfPlaneDiscs

/-!
# Exchange of incoming and outgoing boundaries

## Main definitions

* `FurtherNotions.CircleCapping.turnFamily`: a family of surfaces, read from its outgoing boundaries to
  its incoming ones.

## Main results

* `FurtherNotions.CircleCapping.isComposite_turn`
-/

open Set Filter Topology Function Manifold TopologicalSpace StatementNotions.OpenModuli
open ChainFactorization FurtherNotions
open FurtherNotions.OpenClosedModuli (collarCentre collarRadius_eq)
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

variable {L : Type u} {α β γ : OpenClosedBoundary L} {m n : ℕ}

/-- The boundaries `α` with exchanged D-branes. -/
abbrev turned (α : OpenClosedBoundary L) : OpenClosedBoundary L :=
  ⟨α.numClosed, α.numOpen, α.tgt, α.src⟩

/-- Every component has a free boundary or an outgoing closed boundary. -/
def IsTurnable (X : OpenClosedFamily α β n) : Prop :=
  ∀ b x, (connectedComponent x ∩ (𝓡∂ 2).boundary X.carrier).Nonempty ∨
    ∃ k z, X.outgoing (.inl k) b z ∈ connectedComponent x

/-- The half-turn exchanges the sides of an open boundary. -/
theorem turnCollar_apply_one_neg_iff {c o : ℕ} {k : Fin o} {z : collar (.inr k : Fin c ⊕ Fin o)}
    (hz : turnCollar z ∈ (𝓡∂ 2).boundary (collar (.inr k : Fin c ⊕ Fin o))) :
    (turnCollar z).1.1 1 < 0 ↔ ¬ z.1.1 1 < 0 := by
  have h1 : (turnCollar z).1.1 1 * -1 < 0 ↔ z.1.1 1 < 0 := by
    rw [coe_turnCollar]
    exact turnAnnulus_apply_one z
  have h2 : (turnCollar z).1.1 1 ≠ 0 := fun h => by
    have h2 : 1 < ‖(turnCollar z).1.1‖ := (turnCollar z).2.1
    rw [HalfDiscs.eq_realPoint hz, HalfDiscs.norm_realPoint, h, abs_zero] at h2
    linarith
  rw [← h1, not_lt, mul_neg_one, neg_nonneg, le_iff_lt_or_eq, or_iff_left h2]

/-- The half-turn exchanges the parts of a collar next to its ends. -/
theorem image_turnCollar {c o : ℕ} (k : Fin c ⊕ Fin o) :
    (turnCollar : collar k → collar k) '' {z | collarRadius k z < 2} =
      ({z | 4 < collarRadius k z} : Set (collar k)) := by
  rw [image_eq_preimage_of_inverse (g := turnCollar) turnCollar_turnCollar turnCollar_turnCollar]
  ext z
  have h1 : 1 < collarRadius k z.1 := z.2.1
  show collarRadius k (turnCollar z).1 < 2 ↔ 4 < collarRadius k z.1
  rw [collarRadius_turnCollar, div_lt_iff₀ (by linarith)]
  constructor <;> intro <;> linarith

/-- The surfaces `X` with exchanged incoming and outgoing boundaries. -/
def turnFamily (X : OpenClosedFamily α β n) (h : IsTurnable X) :
    OpenClosedFamily (turned β) (turned α) n where
  carrier := X.carrier
  J := X.J
  isComplexFamily := X.isComplexFamily
  incoming k b z := X.outgoing k b (turnCollar z)
  isCollar_incoming k := (X.isCollar_outgoing k).comp_turnCollar fun z hz => by
    have h1 : 1 < collarRadius k z.1 := z.2.1
    have h2 : collarRadius k z.1 < 2 := hz
    show 4 < collarRadius k (turnCollar z).1
    rw [collarRadius_turnCollar, lt_div_iff₀ (by linarith)]
    linarith
  tendsto_incoming k b := (X.tendsto_outgoing k b).comp tendsto_turnCollar'
  incoming_ne k k' h b z z' := X.outgoing_ne k k' h b _ _
  outgoing k b z := X.incoming k b (turnCollar z)
  isCollar_outgoing k := (X.isCollar_incoming k).comp_turnCollar fun z hz => by
    have h2 : 4 < collarRadius k z.1 := hz
    show collarRadius k (turnCollar z).1 < 2
    rw [collarRadius_turnCollar, div_lt_iff₀ (by linarith)]
    linarith
  tendsto_outgoing k b := (X.tendsto_incoming k b).comp tendsto_turnCollar
  outgoing_ne k k' h b z z' := X.incoming_ne k k' h b _ _
  radius_le_radius i j b z w h := by
    have h1 := X.radius_le_radius j i b _ _ h.symm
    rw [collarRadius_turnCollar, collarRadius_turnCollar] at h1
    have hz : 1 < collarRadius i z.1 := z.2.1
    have hw : 1 < collarRadius j w.1 := w.2.1
    rwa [div_le_div_iff_of_pos_left (by norm_num) (by linarith) (by linarith)] at h1
  isCompact_core b := by
    refine (congrArg (fun S : Set X.carrier => IsCompact Sᶜ) ?_).mpr (X.isCompact_core b)
    rw [union_comm]
    refine congrArg₂ (· ∪ ·) (iUnion_congr fun k => ?_) (iUnion_congr fun k => ?_)
    · rw [← image_turnCollar, image_image]
      simp only [turnCollar_turnCollar]
    · rw [← image_turnCollar, image_image]
  nonempty_boundary b x := (h b x).imp_right fun ⟨k, z, hz⟩ => ⟨k, turnCollar z, by
    rwa [turnCollar_turnCollar]⟩
  label := X.label
  isLocallyConstant_label := X.isLocallyConstant_label
  label_incoming k b z x hx := by
    rw [X.label_outgoing k b _ x hx, if_congr (turnCollar_apply_one_neg_iff
      (((X.isCollar_outgoing (.inr k)).1.mem_boundary_iff b).1 (hx ▸ x.2))) rfl rfl, ite_not]
  label_outgoing k b z x hx := by
    rw [X.label_incoming k b _ x hx, if_congr (turnCollar_apply_one_neg_iff
      (((X.isCollar_incoming (.inr k)).1.mem_boundary_iff b).1 (hx ▸ x.2))) rfl rfl, ite_not]

/-- Composites that are read backwards. -/
theorem isComposite_turn {X : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n}
    {Z : OpenClosedFamily α γ n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : OpenClosedFamily.IsComposite X Y Z i j)
    (hX : IsTurnable X) (hY : IsTurnable Y) (hZ : IsTurnable Z) :
    OpenClosedFamily.IsComposite (turnFamily Y hY) (turnFamily X hX) (turnFamily Z hZ) j i where
  left := h.right
  right := h.left
  mem_range b z := (h.mem_range b z).symm
  eq_iff b y x := by
    refine eq_comm.trans ((h.eq_iff b x y).trans (exists_congr fun k =>
      ⟨fun ⟨z, h1, h2⟩ => ⟨turnCollar z, ?_⟩, fun ⟨z, h1, h2⟩ => ⟨turnCollar z, h2, h1⟩⟩))
    show Y.incoming k b (turnCollar (turnCollar z)) = y ∧
      X.outgoing k b (turnCollar (turnCollar z)) = x
    rw [turnCollar_turnCollar]
    exact ⟨h2, h1⟩
  incoming k b z := h.outgoing k b (turnCollar z)
  outgoing k b z := h.incoming k b (turnCollar z)

/-- Long strips and annuli can be turned. -/
theorem IsLong.isTurnable {S : OpenClosedFamily α α n} (hS : IsLong S) : IsTurnable S := by
  refine fun b x => (S.nonempty_boundary b x).imp_right fun ⟨k, z, hz⟩ => ⟨k, ?_⟩
  have h0 : 0 ≤ (collarCentre (.inl k : Fin α.numClosed ⊕ Fin α.numOpen) + !₂[6, 0] : Plane) 0 := by
    show (0 : ℝ) ≤ 9 + 6
    norm_num
  have hr : collarRadius (.inl k : Fin α.numClosed ⊕ Fin α.numOpen) ⟨_, h0⟩ = 6 := by
    rw [collarRadius_eq, add_sub_cancel_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
  have hr' := collarRadius_contract (.inl k : Fin α.numClosed ⊕ Fin α.numOpen) ⟨_, h0⟩
  let w : collar (.inl k : Fin α.numClosed ⊕ Fin α.numOpen) := ⟨⟨_, h0⟩, by
    show 1 < collarRadius _ _ ∧ collarRadius _ _ < 8
    rw [hr]
    norm_num⟩
  let w' : collar (.inl k : Fin α.numClosed ⊕ Fin α.numOpen) := ⟨contract (.inl k) w.1, by
    show 1 < collarRadius _ _ ∧ collarRadius _ _ < 8
    rw [hr', hr]
    norm_num⟩
  refine ⟨w', (hS _ _ b w w').2 ⟨rfl, contract_eq_iff.1 rfl⟩ ▸ ?_⟩
  have hc : Continuous (S.incoming (.inl k) b) :=
    ((S.isCollar_incoming (.inl k)).1.isOpenEmbedding b).continuous
  rw [connectedComponent_eq hz]
  exact (isPreconnected_range hc).subset_connectedComponent (mem_range_self z) (mem_range_self w)

/-- Turned long strips and annuli are long. -/
theorem IsLong.turn {S : OpenClosedFamily α α n} (hS : IsLong S) (h : IsTurnable S) :
    IsLong (turnFamily S h) := by
  intro k k' b z w
  refine eq_comm.trans ((hS k' k b (turnCollar w) (turnCollar z)).trans ?_)
  rw [eq_comm]
  refine and_congr_right fun h => ?_
  subst h
  have h0 : ∀ z : collar k, toComplex (z.1.1 - collarCentre k) ≠ 0 := fun z => by
    have h1 : 1 < collarRadius k z.1 := z.2.1
    rw [collarRadius_eq, ← norm_toComplex] at h1
    exact norm_pos_iff.1 (one_pos.trans h1)
  have h1 := h0 z
  have h2 := h0 w
  have h3 : ∀ z : collar k, (turnCollar z).1.1 - collarCentre k =
      toComplex.symm (-8 / toComplex (z.1.1 - collarCentre k)) := fun z =>
    (congrArg (· - collarCentre k) (coe_turnPoint z.2.1)).trans (add_sub_cancel_left _ _)
  have h5 : ∀ v : Plane, toComplex ((5 : ℝ) • v) = 5 * toComplex v := fun v => by
    rw [map_smul, Complex.real_smul]
    norm_num
  rw [h3, h3, ← toComplex.injective.eq_iff, ← toComplex.injective.eq_iff, h5, h5,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  field_simp
  constructor <;> intro h <;> linear_combination -h

end FurtherNotions.CircleCapping

end
