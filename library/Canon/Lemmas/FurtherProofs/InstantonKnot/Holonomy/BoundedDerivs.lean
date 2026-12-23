/-
Functions with bounded derivatives between normed spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.DerivBound

/-!
# Functions with bounded derivatives

A function between normed spaces whose derivatives up to the order `n` exist and are bounded on the
whole space.  Such functions are closed under bounded bilinear operations and under compositions,
and their differences are estimated by the mean value inequality.

## Main definition

* `FurtherProofs.InstantonKnot.HasBoundedDerivs n f`.

## Main results

* `FurtherProofs.InstantonKnot.HasBoundedDerivs.bilinear`,
  `FurtherProofs.InstantonKnot.HasBoundedDerivs.succ`,
  `FurtherProofs.InstantonKnot.HasBoundedDerivs.comp_contDiff`: how to build such functions.
* `FurtherProofs.InstantonKnot.HasBoundedDerivs.exists_enorm_sub_le`,
  `FurtherProofs.InstantonKnot.HasBoundedDerivs.exists_enorm_secondDifference_le`: differences.
-/

open scoped ContDiff NNReal
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The derivatives of `f` up to the order `n` exist and are bounded. -/
def HasBoundedDerivs (n : ℕ) (f : X → Y) : Prop := ∃ C, IsDerivBound n f C

namespace HasBoundedDerivs

variable {n : ℕ} {f : X → Y} {g : X → Z}

theorem contDiff (hf : HasBoundedDerivs n f) : ContDiff ℝ n f := hf.elim fun _ h => h.contDiff

/-- Bounds for each order. -/
theorem of_forall (hf : ContDiff ℝ n f) (h : ∀ m ≤ n, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C) :
    HasBoundedDerivs n f := by
  choose! C hC using h
  exact ⟨∑ i ∈ Finset.range (n + 1), (C i).toNNReal, hf, fun {m} hm x =>
    (show ‖iteratedFDeriv ℝ m f x‖₊ ≤ (C m).toNNReal from (hC m hm x).trans
      (Real.le_coe_toNNReal _)).trans (Finset.single_le_sum (f := fun i => (C i).toNNReal)
        (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))⟩

theorem const (c : Y) : HasBoundedDerivs n fun _ : X => c := ⟨_, .const c⟩

theorem mono {m : ℕ} (hf : HasBoundedDerivs n f) (h : m ≤ n) : HasBoundedDerivs m f :=
  hf.imp fun _ hC => hC.of_le h

/-- A bounded bilinear operation. -/
theorem bilinear (B : Y →L[ℝ] Z →L[ℝ] W) : HasBoundedDerivs n f → HasBoundedDerivs n g →
    HasBoundedDerivs n fun x => B (f x) (g x) :=
  fun ⟨_, hf⟩ ⟨_, hg⟩ => ⟨_, .bilinear B hf hg⟩

/-- A bounded linear operation. -/
theorem clm (L : Y →L[ℝ] Z) : HasBoundedDerivs n f → HasBoundedDerivs n fun x => L (f x) :=
  fun ⟨_, hf⟩ => ⟨_, hf.clm L⟩

theorem neg : HasBoundedDerivs n f → HasBoundedDerivs n fun x => -f x := fun ⟨_, hf⟩ => ⟨_, hf.neg⟩

/-- A bounded function whose derivative has bounded derivatives. -/
theorem succ {f' : X → X →L[ℝ] Y} (h : ∀ x, HasFDerivAt f (f' x) x) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    HasBoundedDerivs n f' → HasBoundedDerivs (n + 1) f := fun ⟨_, hf'⟩ =>
  ⟨_, .succ h (fun x => (show ‖f x‖₊ ≤ C.toNNReal from (hC x).trans
    (Real.le_coe_toNNReal C)).trans le_self_add) (hf'.mono le_add_self)⟩

theorem add {g : X → Y} : HasBoundedDerivs n f → HasBoundedDerivs n g →
    HasBoundedDerivs n fun x => f x + g x := fun ⟨_, hf⟩ ⟨_, hg⟩ => ⟨_, hf.add hg⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → Y} (hf : ∀ i ∈ s, HasBoundedDerivs n (f i)) :
    HasBoundedDerivs n fun x => ∑ i ∈ s, f i x := by
  choose! C hC using hf
  exact ⟨_, .sum hC⟩

/-- Finitely many functions. -/
theorem pi {ι : Type*} [Fintype ι] {f : ι → X → Y} (hf : ∀ i, HasBoundedDerivs n (f i)) :
    HasBoundedDerivs n fun x i => f i x := by
  choose C hC using hf
  exact ⟨∑ i, C i, .pi fun i => (hC i).mono (Finset.single_le_sum (fun _ _ => zero_le)
    (Finset.mem_univ i))⟩

/-- The derivatives of a composition at a point. -/
theorem exists_enorm_iteratedFDeriv_comp_le {g : Y → Z} : HasBoundedDerivs n g → ∃ C : ℝ≥0,
    ∀ f : X → Y, ContDiff ℝ n f → ∀ (x : X) (D : ℝ≥0),
      (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ₑ ≤ D ^ i) →
        ‖iteratedFDeriv ℝ n (fun x => g (f x)) x‖ₑ ≤ C * D ^ n :=
  fun ⟨_, hg⟩ => ⟨_, fun _ hf _ _ => hg.enorm_iteratedFDeriv_comp_le hf⟩

/-- A function composed with a linear map. -/
theorem comp_clm {g : Y → Z} (hg : HasBoundedDerivs n g) (L : X →L[ℝ] Y) :
    HasBoundedDerivs n fun x => g (L x) := hg.elim fun _ hC => ⟨_, hC.comp_clm L⟩

/-- **A smooth function** of a function with bounded derivatives and values in a space of finite
dimension. -/
theorem comp_contDiff [FiniteDimensional ℝ Y] {g : Y → Z} (hg : ContDiff ℝ ∞ g) :
    HasBoundedDerivs n f → HasBoundedDerivs n fun x => g (f x) := fun ⟨D, hf⟩ => by
  have h (i : ℕ) : ∃ C, ∀ y ∈ Metric.closedBall (0 : Y) D, ‖iteratedFDeriv ℝ i g y‖ ≤ C :=
    (isCompact_closedBall (0 : Y) D).exists_bound_of_continuousOn
      (hg.continuous_iteratedFDeriv (mod_cast le_top)).continuousOn
  choose C hC using h
  exact ⟨_, .comp (C := ∑ i ∈ Finset.range (n + 1), (C i).toNNReal) (hg.of_le (mod_cast le_top))
    (fun m hm x => (show ‖iteratedFDeriv ℝ m g (f x)‖₊ ≤ (C m).toNNReal from
      (hC m _ (mem_closedBall_zero_iff.2 (hf.nnnorm_apply_le x))).trans
        (Real.le_coe_toNNReal _)).trans (Finset.single_le_sum (f := fun i => (C i).toNNReal)
          (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))) hf.contDiff
            (le_max_left 1 D)
    fun m _ hm x => (hf.nnnorm_le hm x).trans (le_max_right 1 D)⟩

/-- A smooth function of compact support. -/
theorem of_hasCompactSupport (hf : ContDiff ℝ ∞ f) (h : HasCompactSupport f) :
    HasBoundedDerivs n f :=
  .of_forall (hf.of_le (mod_cast le_top)) fun m _ => (hf.continuous_iteratedFDeriv
    (mod_cast le_top)).bounded_above_of_compact_support (h.iteratedFDeriv m)

theorem fderiv : HasBoundedDerivs (n + 1) f → HasBoundedDerivs n (fderiv ℝ f) :=
  fun ⟨_, hf⟩ => ⟨_, hf.fderiv⟩

/-- The values are bounded. -/
theorem exists_enorm_le : HasBoundedDerivs n f → ∃ C : ℝ≥0, ∀ x, ‖f x‖ₑ ≤ C :=
  fun ⟨_, hf⟩ => ⟨_, fun x => enorm_le_coe.2 (hf.nnnorm_apply_le x)⟩

/-- **Differences.** -/
theorem exists_enorm_sub_le : HasBoundedDerivs 1 f → ∃ C : ℝ≥0, ∀ x u,
    ‖f (x + u) - f x‖ₑ ≤ C * ‖u‖ₑ := fun ⟨_, hf⟩ => ⟨_, hf.enorm_sub_le⟩

/-- **Second differences.** -/
theorem exists_enorm_secondDifference_le : HasBoundedDerivs 2 f → ∃ C : ℝ≥0, ∀ x u v,
    ‖f (x + u + v) - f (x + u) - f (x + v) + f x‖ₑ ≤ C * ‖u‖ₑ * ‖v‖ₑ :=
  fun ⟨_, hf⟩ => ⟨_, hf.enorm_secondDifference_le⟩

end HasBoundedDerivs

end FurtherProofs.InstantonKnot
