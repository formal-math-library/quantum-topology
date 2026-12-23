/-
Reflected string links are inverses up to link homotopy.
-/
import Canon.Lemmas.LinkHomotopy.Monotone

/-!
# Inverses of link-homotopy classes of string links

The configuration of a string link turned upside down is the reflection of its configuration, and
stacking of string links is stacking of configurations.  So every link-homotopy class is
invertible.

## Main definitions and results

* `LinkHomotopy.reverse`: a string link turned upside down.
* `LinkHomotopy.isUnit_homotopyClass`: every link-homotopy class is invertible.
-/

open Set Function
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace LinkHomotopy

open DiscStringLink (openDisc centres)

variable {n : ℕ} {p : Fin n ↪ openDisc}

/-- The pair of families of functions of a string link turned upside down. -/
theorem isVerticalStringLink_reverse (γ : DiscStringLink p) :
    Clasper.IsVerticalStringLink 𝓘(ℝ, ℂ) (DiscStringLink.interiorPoints p)
      (fun i t => γ.strand i ((t - 1) / -1)) fun i t => 1 + -1 * γ.height i ((t - 1) / -1) := by
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  refine ⟨fun i => (γ.contMDiff_strand i).comp
    (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => (t - 1) / -1).contMDiff, fun i => ?_, ?_,
    fun i t => γ.strand_mem_interior i _, fun i t h0 h1 => ?_, fun i t => ?_,
    fun i j t t' hs hh => ?_⟩
  · have := γ.contDiff_height i
    fun_prop
  · obtain ⟨ε, hε, -, hcol⟩ := γ.exists_collar
    refine ⟨ε, hε, fun i t ht => ?_⟩
    obtain ⟨h1, h2⟩ := hcol i ((t - 1) / -1) (ht.symm.imp
      (fun h => by rw [div_neg, div_one]; linarith) fun h => by rw [div_neg, div_one]; linarith)
    refine ⟨h1, ?_⟩
    show 1 + -1 * γ.height i ((t - 1) / -1) = t
    rw [h2]
    ring
  · obtain ⟨k0, k1⟩ := γ.height_mem_Ioo i (show 0 < (t - 1) / -1 by rw [div_neg, div_one]; linarith)
      (show (t - 1) / -1 < 1 by rw [div_neg, div_one]; linarith)
    constructor <;> linarith
  · rcases γ.velocity_ne_zero i ((t - 1) / -1) with hv | hv
    · exact Or.inl (Clasper.VerticalStringLink.mfderiv_comp_affine_ne_zero (γ.contMDiff_strand i)
        hne hv)
    · exact Or.inr ((Clasper.VerticalStringLink.deriv_affine (γ.contDiff_height i) 1 hne t).trans_ne
        hv)
  · obtain ⟨hij, ht⟩ := γ.eq_of_eq hs (mul_left_cancel₀ hne (add_left_cancel hh))
    exact ⟨hij, sub_left_inj.1 ((div_left_inj' hne).1 ht)⟩

/-- A string link turned upside down: every strand is run backwards and reflected in the middle
level of the cylinder. -/
def reverse (γ : DiscStringLink p) : DiscStringLink p :=
  ⟨(_, _), isVerticalStringLink_reverse γ⟩

namespace Config

/-- The configuration of a string link turned upside down is the reflected configuration. -/
theorem ofDisc_reverse (γ : DiscStringLink p) : ofDisc (LinkHomotopy.reverse γ) =
    (ofDisc γ).reflect := by
  ext1 i t
  show (((γ.strand i ((t - 1) / -1) : openDisc) : ℂ), 1 + -1 * γ.height i ((t - 1) / -1)) =
    flip (γ.curve i (unitInterval.symm t))
  rw [show ((t : ℝ) - 1) / -1 = 1 - t by ring, unitInterval.coe_symm_eq]
  exact Prod.ext rfl (by simp [flip, DiscStringLink.curve]; ring)

/-- The configuration of a stack of string links is the stack of their configurations. -/
theorem ofDisc_stack (γ δ : DiscStringLink p) :
    ofDisc (γ.stack δ) = (ofDisc γ).stack (ofDisc δ) := by
  ext1 i t
  show (γ.stack δ).curve i t = _
  rw [DiscStringLink.curve_stack]
  rcases le_or_gt (t : ℝ) (1 / 2) with h | h
  · rw [if_pos h, stack_path_of_le _ _ i h (s := ⟨2 * t, by linarith [t.2.1], by linarith⟩) rfl]
    rfl
  · rw [if_neg (not_le.2 h), stack_path_of_lt _ _ i h
      (s := ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩) rfl]
    rfl

/-- The configuration of the trivial string link is the straight one. -/
theorem ofDisc_trivial (p : Fin n ↪ openDisc) :
    ofDisc (DiscStringLink.trivial p) = straight (centres p)
      (fun i => Metric.ball_subset_closedBall (p i).2) (Subtype.val_injective.comp p.injective) := by
  ext1 i t
  rfl

end Config

/-- A string link turned upside down is its inverse up to link homotopy, on either side. -/
theorem mk_mul_mk_reverse (γ : DiscStringLink p) :
    DiscStringLink.HomotopyClass.mk γ * DiscStringLink.HomotopyClass.mk (reverse γ) = 1 ∧
      DiscStringLink.HomotopyClass.mk (reverse γ) * DiscStringLink.HomotopyClass.mk γ = 1 := by
  have hp : ∀ i, centres p i ∈ Metric.ball (0 : ℂ) 1 := fun i => (p i).2
  have hinj : Injective (centres p) := Subtype.val_injective.comp p.injective
  simp only [DiscStringLink.HomotopyClass.mk_mul_mk, DiscStringLink.HomotopyClass.one_def,
    DiscStringLink.HomotopyClass.mk_eq_mk_iff, ← Config.homotopic_ofDisc_iff, Config.ofDisc_stack,
    Config.ofDisc_reverse, Config.ofDisc_trivial]
  refine ⟨Config.stack_reflect_homotopic_straight hp hinj _, ?_⟩
  simpa [Config.reflect_reflect] using
    Config.stack_reflect_homotopic_straight hp hinj (Config.ofDisc γ).reflect

/-- Every link-homotopy class of string links is invertible. -/
theorem isUnit_homotopyClass (a : DiscStringLink.HomotopyClass p) : IsUnit a := by
  obtain ⟨γ, rfl⟩ := a.exists_mk_eq
  exact ⟨⟨_, _, (mk_mul_mk_reverse γ).1, (mk_mul_mk_reverse γ).2⟩, rfl⟩

end LinkHomotopy
