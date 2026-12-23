/-
Quotients of space by the half turns round the axes.
-/
import Canon.Lemmas.FurtherProofs.WebHomology.TurnoverFourfold

/-!
# Quotients of space by half turns

The cone at a vertex of a three-orbifold is the quotient of space by the half turns round the three
axes.  If the fibres of a bundle of quaternion algebras over the cone are twisted at the singular
points off the vertex, then each half turn acts on some of them.  The same holds for the product of
the line and the cone.

## Main results

* `FurtherProofs.WebHomology.isFourfold_of_isFiniteQuotient`: the cone.
* `FurtherProofs.WebHomology.isFourfold_prod_of_isFiniteQuotient`: the product of the line and the
  cone.
-/

open scoped Manifold Topology
open Set

noncomputable section

namespace FurtherProofs.WebHomology

open TightWeb Orbifold Orbifold.OrbifoldSpace

/-- Pairs of signs act on space. -/
@[implicit_reducible]
def evenFlipAction : MulAction (ℤˣ × ℤˣ) Space where
  smul g := evenFlip g
  one_smul := evenFlip_one
  mul_smul := evenFlip_mul

/-- Half turns keep points of their axes. -/
private theorem exists_evenFlip_eq_self {g : ℤˣ × ℤˣ} (hg : g ≠ 1) : ∃ y ≠ 0, evenFlip g y = y := by
  obtain ⟨k, hk⟩ := Turnover.exists_halfTurn_eq hg
  refine ⟨EuclideanSpace.single k 1, by simp, (hk _).symm.trans (PiLp.ext fun i => ?_)⟩
  rw [Turnover.halfTurn_apply]
  split_ifs with hi
  · rfl
  · simp [hi]

variable {X : Type*} [TopologicalSpace X] {p : Space → X}
  (h : letI := evenFlipAction; IsFiniteQuotient (𝓡 3) (ℤˣ × ℤˣ) p)
include h

/-- The local groups off the vertex have order at most two. -/
private theorem isDoubleAt {y : Space} (hy : y ≠ 0) :
    letI := evenFlipAction
    letI := h.orbifoldSpace
    IsDoubleAt (X := X) (𝓡 3) (y : Cover (𝓡 3) X) := by
  let _ := evenFlipAction
  have := h.continuousConstSMul
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! h1
    exact hy (PiLp.ext h1)
  let s := Finset.univ.filter fun g : ℤˣ × ℤˣ => ![g.2, g.1, g.1 * g.2] i = 1
  have hs : s.card = 2 := by fin_cases i <;> decide
  obtain ⟨W, hW, hyW, -, h2⟩ := exists_isOpen_stabilizer (G := ℤˣ × ℤˣ) y
  refine ⟨W, hW.mem_nhds hyW, fun (u : Space) hu => ?_⟩
  have h3 : W ∩ p ⁻¹' {p u} ⊆ (· • u) '' (s : Set (ℤˣ × ℤˣ)) := by
    rintro z ⟨hz, hzu⟩
    obtain ⟨g, rfl⟩ := h.eq_iff.1 (mem_singleton_iff.1 hzu).symm
    have h4 : evenFlip g y = y := h2 g u hu hz
    have h5 := congrArg (fun z : Space => z i) ((evenFlip_apply g y).symm.trans h4)
    simp only [InstantonWeb.FlatModel.signAct_apply] at h5
    have h6 := (mul_right_cancel₀ hi (h5.trans (one_mul (y i)).symm)).trans Int.cast_one.symm
    exact ⟨g, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ g,
      Units.val_eq_one.1 (Int.cast_injective h6)⟩), rfl⟩
  exact (encard_le_encard h3).trans ((encard_image_le _ _).trans
    (by rw [encard_coe_eq_coe_finsetCard, hs]; rfl))

/-- Half turns keep points over the axes. -/
private theorem exists_move_lift_eq {g : ℤˣ × ℤˣ} (hg : g ≠ 1) :
    letI := evenFlipAction
    letI := h.orbifoldSpace
    ∃ y ≠ 0, evenFlip g y = y ∧ IsDoubleAt (𝓡 3) (lift (p y) : Cover (𝓡 3) X) ∧
      move (I := 𝓡 3) (X := X) g (lift (p y)) = lift (p y) := by
  let _ := evenFlipAction
  let _ := h.orbifoldSpace
  obtain ⟨y, hy, hgy⟩ := exists_evenFlip_eq_self hg
  obtain ⟨c, hc⟩ : ∃ c : ℤˣ × ℤˣ, c • y = (lift (p y) : Cover (𝓡 3) X) :=
    h.eq_iff.1 (proj_lift (I := 𝓡 3) (p y)).symm
  have h1 : g • c • y = c • y := (smul_comm g c y).trans (congrArg (c • ·) hgy)
  exact ⟨y, hy, hgy, hc ▸ isDoubleAt h fun e => hy ((evenFlip c).map_eq_zero_iff.1 e), hc ▸ h1⟩

/-- **Twisted bundles over the cone** at a vertex. -/
theorem isFourfold_of_isFiniteQuotient :
    letI := evenFlipAction
    letI := h.orbifoldSpace
    ∀ {T : MetricFrame (𝓡 3) X 3} {F : QuaternionBundle T}, (∀ g ≠ 1, ∀ y ≠ 0, evenFlip g y = y →
      F.toMetricBundle.IsTwistedAt (p y)) →
        F.IsFourfold (Finset.univ : Finset (ℤˣ × ℤˣ)) (1 : ℤˣ × ℤˣ) := by
  let _ := evenFlipAction
  let _ := h.orbifoldSpace
  intro T F hF
  refine ⟨h.isUniformized, rfl, Finset.mem_univ (α := ℤˣ × ℤˣ) 1, evenFlip_one,
    fun {g : ℤˣ × ℤˣ} hg' (hg : g ≠ 1) => ?_⟩
  obtain ⟨y, hy, hgy, hd, hgy'⟩ := exists_move_lift_eq h hg
  exact ⟨p y, exists_isTwistedFrame_of_move h.isUniformized (Finset.mem_univ (α := ℤˣ × ℤˣ))
    evenFlip_one hg hgy' hd (hF g hg y hy hgy)⟩

/-- **Twisted bundles over the product of the line and the cone** at a vertex. -/
theorem isFourfold_prod_of_isFiniteQuotient :
    letI := evenFlipAction
    letI := h.orbifoldSpace
    ∀ {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × X) 4} {F : QuaternionBundle T},
      (∀ g ≠ 1, ∀ y ≠ 0, evenFlip g y = y → F.toMetricBundle.IsTwistedAt (0, p y)) →
        F.IsFourfold (Finset.univ : Finset (ℤˣ × ℤˣ)) (1 : ℤˣ × ℤˣ) := by
  let _ := evenFlipAction
  let _ := h.orbifoldSpace
  intro T F hF
  have h0 : IsUniformized (univ : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × X)))
      (Finset.univ : Finset (ℤˣ × ℤˣ)) := by
    have h := h.isUniformized.prod isOpen_univ
    rwa [univ_prod_univ] at h
  have h1 (y : Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × X)) :
      move (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (X := ℝ × X) (1 : ℤˣ × ℤˣ) y = y :=
    Prod.ext rfl (evenFlip_one y.2)
  refine ⟨h0, rfl, Finset.mem_univ (α := ℤˣ × ℤˣ) 1, h1,
    fun {g : ℤˣ × ℤˣ} hg' (hg : g ≠ 1) => ?_⟩
  obtain ⟨y, hy, hgy, hd, hgy'⟩ := exists_move_lift_eq h hg
  exact ⟨(0, p y), exists_isTwistedFrame_of_move h0 (Finset.mem_univ (α := ℤˣ × ℤˣ)) h1 hg
    (Prod.ext rfl hgy') (hd.prod 0) (hF g hg y hy hgy)⟩

/-- The manifold over the cone is simply connected. -/
theorem simplyConnectedSpace_cover :
    letI := evenFlipAction
    letI := h.orbifoldSpace
    SimplyConnectedSpace (Cover (𝓡 3) X) :=
  inferInstanceAs (SimplyConnectedSpace Space)

/-- The manifold over the product of the line and the cone is simply connected. -/
theorem simplyConnectedSpace_cover_prod :
    letI := evenFlipAction
    letI := h.orbifoldSpace
    SimplyConnectedSpace (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × X)) :=
  SimplyConnectedSpace.prod (X := ℝ) (Y := Space)

end FurtherProofs.WebHomology
