/-
The lowest weight of a Hilbert representation of the affine Temperley-Lieb category: the rotation
acts on a line by a scalar of modulus one.
-/
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.Basic

/-!
# The lowest weight of a representation of the affine category

At the lowest weight `k ≥ 1` every diagram from `[k]` to itself acts as zero or as an integer power
of the rotation; whole turns need not act trivially. So in an irreducible representation the space
is a line, and the rotation is a scalar of modulus one.

## Main results

* `FurtherNotions.AffineHilbertRep.map_eq_zero_of_throughCount_ne`: a diagram that does not join all
  inner points to the outer circle acts as zero.
* `FurtherNotions.AffineHilbertRep.map_turn_apply`: the rotation by `2 j` points acts as `ω ^ j`.
* `FurtherNotions.AffineHilbertRep.IsIrreducible.exists_rotation_scalar`: the line and its scalar.
-/

universe u

open scoped InnerProductSpace
open AnnularTL AnnularTL.HilbertRep

namespace FurtherNotions.AffineHilbertRep

variable {δ : ℝ} {k : ℕ+}

/-- The rotation of the boundary `[k]` by `2 j` marked points. -/
def turn (k : ℕ+) (j : ℤ) : ShadedDiagram (.marked k) (.marked k) :=
  ⟨Diagram.rotation _ (2 * j), isShaded_rotation_even k j⟩

/-- A shaded diagram from `[k]` to itself all of whose curves join the two circles is a rotation by
an even number of points. -/
theorem exists_eq_turn (D : ShadedDiagram (.marked k) (.marked k))
    (h : D.1.throughCount = 2 * (k : ℕ)) : ∃ j : ℤ, D = turn k j := by
  obtain ⟨c, hc⟩ := D.1.exists_eq_rotation (Nat.mul_pos Nat.two_pos k.pos) h
  let o : Point (ShadedObj.marked k).size := (0, ⟨0, Nat.mul_pos Nat.two_pos k.pos⟩)
  have hg := D.2.1 o (o.shift c) (by rw [hc]; rfl)
  rw [Point.pos_shift, show o.pos = 0 by simp [o, Point.pos]] at hg
  simp [ShadedObj.gapShade] at hg
  refine ⟨c / 2, Subtype.ext (hc.trans (congrArg (Diagram.rotation _) ?_))⟩
  omega

variable (V : AffineHilbertRep.{u} δ)

/-- Rotations act by rotations that add up. -/
theorem map_turn_comp (i j : ℤ) :
    (V.map (turn k i)).comp (V.map (turn k j)) = V.map (turn k (i + j)) := by
  refine V.map_comp_map ?_ (Diagram.rotation_comp_rotation _ _).2
  show (Diagram.rotation _ _).comp (Diagram.rotation _ _) = Diagram.rotation _ _
  rw [(Diagram.rotation_comp_rotation _ _).1, mul_add]

/-- The rotation by nothing acts as the identity. -/
theorem map_turn_zero : V.map (turn k 0) = ContinuousLinearMap.id ℂ _ := by
  refine Eq.trans (congrArg V.map (Subtype.ext ?_)) (V.map_id (.marked k))
  show Diagram.rotation _ (2 * 0) = Diagram.id _
  rw [mul_zero, Diagram.rotation_zero]

/-- Where all smaller boundaries have zero spaces, a diagram that does not join all inner points to
the outer circle acts as zero. -/
theorem map_eq_zero_of_throughCount_ne {x y : ShadedObj}
    (hlow : ∀ z : ShadedObj, z.weight < x.weight → Subsingleton (V.space z))
    (D : ShadedDiagram x y) (h : D.1.throughCount ≠ x.size) : V.map D = 0 := by
  obtain ⟨z, hz, C, E, hEC, hc⟩ := ShadedDiagram.exists_factor D h
  have := hlow z (Nat.lt_of_mul_lt_mul_left hz)
  rw [← V.map_comp_map hEC hc, Subsingleton.elim (V.map C) 0, ContinuousLinearMap.comp_zero]

variable {V}

/-- The scalar by which the rotation acts on a nonzero space is not zero. -/
theorem rotation_scalar_ne_zero [Nontrivial (V.space (.marked k))] {ω : ℂ}
    (h : ∀ v, V.map (ShadedDiagram.rho k) v = ω • v) : ω ≠ 0 := by
  rintro rfl
  obtain ⟨v, hv⟩ := exists_ne (0 : V.space (.marked k))
  have h1 := congr($(V.map_turn_comp (k := k) (-1) 1) v)
  rw [neg_add_cancel, map_turn_zero, ContinuousLinearMap.comp_apply,
    show turn k 1 = ShadedDiagram.rho k from rfl, h, zero_smul, map_zero] at h1
  exact hv h1.symm

/-- If the rotation by two points acts as the scalar `ω` then that by `2 j` points acts as
`ω ^ j`. -/
theorem map_turn_apply {ω : ℂ} (h : ∀ v, V.map (ShadedDiagram.rho k) v = ω • v) (hω : ω ≠ 0)
    (j : ℤ) (v : V.space (.marked k)) : V.map (turn k j) v = ω ^ j • v := by
  have hone : ∀ v, V.map (turn k 1) v = ω • v := h
  induction j using Int.induction_on with
  | zero => rw [map_turn_zero, zpow_zero, one_smul]; rfl
  | succ j ih =>
    rw [add_comm, ← map_turn_comp, ContinuousLinearMap.comp_apply, hone, ih, smul_smul,
      zpow_one_add₀ hω]
  | pred j ih =>
    have h1 := congr($(V.map_turn_comp (k := k) 1 (-(j : ℤ) - 1)) v)
    rw [ContinuousLinearMap.comp_apply, hone, add_sub_cancel, ih] at h1
    refine smul_right_injective _ hω (h1.trans ?_)
    show _ = ω • ω ^ (-(j : ℤ) - 1) • v
    rw [smul_smul, ← zpow_one_add₀ hω, add_sub_cancel]

/-- The scalar by which the rotation acts on a nonzero space has modulus one. -/
theorem norm_rotation_scalar [Nontrivial (V.space (.marked k))] {ω : ℂ}
    (h : ∀ v, V.map (ShadedDiagram.rho k) v = ω • v) : ‖ω‖ = 1 := by
  have hω := rotation_scalar_ne_zero h
  obtain ⟨v, hv⟩ := exists_ne (0 : V.space (.marked k))
  have h1 := V.inner_map (turn k 1) v (V.map (turn k 1) v)
  have h2 : (⟨(turn k 1).1.adjoint, (turn k 1).2.adjoint⟩ : ShadedDiagram _ _) = turn k (-1) :=
    Subtype.ext (Diagram.ext (funext fun x => by rcases x with x | x <;> rfl) rfl)
  rw [h2, map_turn_apply h hω, map_turn_apply h hω, smul_smul, ← zpow_add₀ hω, neg_add_cancel,
    zpow_zero, one_smul, zpow_one, inner_smul_left, inner_smul_right, ← mul_assoc,
    inner_self_eq_norm_sq_to_K] at h1
  have h3 : starRingEnd ℂ ω * ω = 1 := by
    refine mul_right_cancel₀ (b := ((‖v‖ : ℂ)) ^ 2) ?_ (h1.trans (one_mul _).symm)
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv))
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq] at h3
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) two_ne_zero).1 h3

/-- **The lowest weight `k ≥ 1` of an irreducible representation:** the space at `[k]` is a line, on
which the rotation acts as a scalar. -/
theorem IsIrreducible.exists_rotation_scalar (hV : V.IsIrreducible)
    (hlow : ∀ z : ShadedObj, z.weight < k → Subsingleton (V.space z))
    [Nontrivial (V.space (.marked k))] :
    Module.finrank ℂ (V.space (.marked k)) = 1 ∧
      ∃ ω : ℂ, ∀ v, V.map (ShadedDiagram.rho k) v = ω • v := by
  have hop : ∀ f : ScaledDiagram (.marked k) (.marked k), V.act _ _ f = 0 ∨
      ∃ j, V.act _ _ f = f.1 • V.map (turn k j) := fun f => by
    by_cases h : f.2.1.throughCount = 2 * (k : ℕ)
    · obtain ⟨j, hj⟩ := exists_eq_turn f.2 h
      exact Or.inr ⟨j, by rw [act, hj]⟩
    · exact Or.inl (by
        rw [act, V.map_eq_zero_of_throughCount_ne (x := .marked k) hlow f.2 h, smul_zero])
  have hcomm : ∀ f g : ScaledDiagram (.marked k) (.marked k),
      Commute (V.act _ _ f) (V.act _ _ g) := fun f g => by
    rcases hop f with hf | ⟨i, hf⟩
    · rw [hf]; exact Commute.zero_left _
    rcases hop g with hg | ⟨j, hg⟩
    · rw [hg]; exact Commute.zero_right _
    rw [hf, hg]
    refine Commute.smul_left (Commute.smul_right ?_ _) _
    show (V.map (turn k i)).comp (V.map (turn k j)) = (V.map (turn k j)).comp (V.map (turn k i))
    rw [map_turn_comp, map_turn_comp, add_comm]
  refine ⟨StarFamily.finrank_eq_one_of_commute (H := ScaledDiagram) (V := V.space) (act := V.act)
    (scaledComp δ) V.act_scaledComp scaledId V.act_scaledId hV.closedIrreducible scaledAdjoint
    V.inner_act hcomm, ?_⟩
  obtain ⟨ω, hω⟩ := StarFamily.exists_eq_smul_id_of_commute (H := ScaledDiagram) (V := V.space)
    (act := V.act) (scaledComp δ) V.act_scaledComp scaledId V.act_scaledId hV.closedIrreducible
    scaledAdjoint V.inner_act hcomm (1, ShadedDiagram.rho k)
  exact ⟨ω, fun v => by simpa [act] using hω v⟩

end FurtherNotions.AffineHilbertRep
