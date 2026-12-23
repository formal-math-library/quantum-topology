/-
Families of functions whose derivatives have bounds in a growth class.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.BoundedDerivs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.Basic

/-!
# Families of functions with bounded derivatives

Operations on families of functions whose derivatives have bounds in a growth class, as for one
function whose derivatives are bounded.

## Main results

* `FurtherProofs.InstantonKnot.HasUniformDerivs.bilinear`,
  `FurtherProofs.InstantonKnot.HasUniformDerivs.sum`,
  `FurtherProofs.InstantonKnot.HasUniformDerivs.comp_contDiff`: operations.
* `FurtherProofs.InstantonKnot.HasUniformDerivs.exists_enorm_iteratedFDeriv_comp_le`: the
  derivatives of compositions.
-/

open scoped ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Λ : Type*} {D : Subalgebra ℝ≥0 (Λ → ℝ≥0)} {X Y Z W : Λ → Type*}
  [∀ α, NormedAddCommGroup (X α)] [∀ α, NormedSpace ℝ (X α)] [∀ α, NormedAddCommGroup (Y α)]
  [∀ α, NormedSpace ℝ (Y α)] [∀ α, NormedAddCommGroup (Z α)] [∀ α, NormedSpace ℝ (Z α)]
  [∀ α, NormedAddCommGroup (W α)] [∀ α, NormedSpace ℝ (W α)] {n : ℕ} {f : ∀ α, X α → Y α}

/-- Constants lie in each growth class. -/
theorem const_mem_growth (c : ℝ≥0) : (fun _ => c) ∈ D := D.algebraMap_mem c

/-- One function for all indices. -/
theorem HasBoundedDerivs.uniform {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} :
    HasBoundedDerivs n f → HasUniformDerivs D n fun _ => f :=
  fun ⟨C, hC⟩ => ⟨_, const_mem_growth C, fun _ => hC⟩

namespace HasUniformDerivs

theorem contDiff : HasUniformDerivs D n f → ∀ α, ContDiff ℝ n (f α) :=
  fun ⟨_, _, hf⟩ α => (hf α).contDiff

/-- Bounds for each order. -/
theorem of_forall (hf : ∀ α, ContDiff ℝ n (f α))
    (h : ∀ m, ∃ C ∈ D, ∀ α x, ‖iteratedFDeriv ℝ m (f α) x‖₊ ≤ C α) : HasUniformDerivs D n f := by
  choose C hC h using h
  refine ⟨∑ i ∈ Finset.range (n + 1), C i, D.sum_mem fun i _ => hC i, fun α => ⟨hf α,
    fun {m} hm x => (h m α x).trans ?_⟩⟩
  rw [Finset.sum_apply]
  exact Finset.single_le_sum (f := fun i => C i α) (fun _ _ => zero_le)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hm))

/-- The same functions for further indices. -/
theorem sigma (κ : Λ → Type*) : HasUniformDerivs D n f →
    HasUniformDerivs (growthSigma D κ) n fun i => f i.1 :=
  fun ⟨C, hC, hf⟩ => ⟨fun i => C i.1, ⟨C, hC, fun _ => le_rfl⟩, fun i => hf i.1⟩

theorem mono {m : ℕ} (h : m ≤ n) : HasUniformDerivs D n f → HasUniformDerivs D m f :=
  fun ⟨C, hC, hf⟩ => ⟨C, hC, fun α => (hf α).of_le h⟩

theorem const {c : ∀ α, Y α} : (∃ C ∈ D, ∀ α, ‖c α‖₊ ≤ C α) →
    HasUniformDerivs D n fun α (_ : X α) => c α :=
  fun ⟨C, hC, hc⟩ => ⟨C, hC, fun α => (IsDerivBound.const (c α)).mono (hc α)⟩

/-- Bounded bilinear operations. -/
theorem bilinear {B : ∀ α, Y α →L[ℝ] Z α →L[ℝ] W α} {g : ∀ α, X α → Z α} :
    (∃ C ∈ D, ∀ α, ‖B α‖₊ ≤ C α) → HasUniformDerivs D n f → HasUniformDerivs D n g →
      HasUniformDerivs D n fun α x => B α (f α x) (g α x) :=
  fun ⟨A, hA, hB⟩ ⟨C, hC, hf⟩ ⟨C', hC', hg⟩ =>
    ⟨A * ((fun _ => 2 ^ n) * (C * C')), D.mul_mem hA (D.mul_mem (const_mem_growth _)
      (D.mul_mem hC hC')), fun α => ((hf α).bilinear (B α) (hg α)).mono (mul_le_mul_left (hB α) _)⟩

/-- Bounded linear operations. -/
theorem clm {L : ∀ α, Y α →L[ℝ] Z α} : (∃ C ∈ D, ∀ α, ‖L α‖₊ ≤ C α) → HasUniformDerivs D n f →
    HasUniformDerivs D n fun α x => L α (f α x) :=
  fun ⟨A, hA, hL⟩ ⟨C, hC, hf⟩ => ⟨A * C, D.mul_mem hA hC, fun α =>
    ((hf α).clm (L α)).mono (mul_le_mul_left (hL α) _)⟩

theorem add {g : ∀ α, X α → Y α} : HasUniformDerivs D n f → HasUniformDerivs D n g →
    HasUniformDerivs D n fun α x => f α x + g α x :=
  fun ⟨C, hC, hf⟩ ⟨C', hC', hg⟩ => ⟨C + C', D.add_mem hC hC', fun α => (hf α).add (hg α)⟩

theorem neg : HasUniformDerivs D n f → HasUniformDerivs D n fun α x => -f α x :=
  fun ⟨C, hC, hf⟩ => ⟨C, hC, fun α => (hf α).neg⟩

section Fintype

variable {κ : Λ → Type*} [∀ α, Fintype (κ α)] {g : ∀ i : Σ α, κ α, X i.1 → Y i.1}

/-- Sums of finitely many functions over each index. -/
theorem sum (hκ : (fun α => (Fintype.card (κ α) : ℝ≥0)) ∈ D) :
    HasUniformDerivs (growthSigma D κ) n g → HasUniformDerivs D n fun α x => ∑ i, g ⟨α, i⟩ x :=
  fun ⟨_, ⟨C, hC, h⟩, hg⟩ => ⟨_, D.mul_mem hκ hC, fun α =>
    (IsDerivBound.sum fun i _ => (hg ⟨α, i⟩).mono (h ⟨α, i⟩)).mono (by simp)⟩

/-- Finitely many functions over each index. -/
theorem pi : HasUniformDerivs (growthSigma D κ) n g →
    HasUniformDerivs D n fun α x (i : κ α) => g ⟨α, i⟩ x :=
  fun ⟨_, ⟨C, hC, h⟩, hg⟩ => ⟨C, hC, fun α => IsDerivBound.pi (X := X α) (Y := Y α) (C := C α)
    (f := fun i : κ α => g ⟨α, i⟩) fun i => (hg ⟨α, i⟩).mono (h ⟨α, i⟩)⟩

end Fintype

/-- Bounded functions whose derivatives have bounded derivatives. -/
theorem succ {f' : ∀ α, X α → X α →L[ℝ] Y α} (h : ∀ α x, HasFDerivAt (f α) (f' α x) x) :
    (∃ C ∈ D, ∀ α x, ‖f α x‖₊ ≤ C α) → HasUniformDerivs D n f' → HasUniformDerivs D (n + 1) f :=
  fun ⟨C, hC, hf⟩ ⟨C', hC', hf'⟩ => ⟨C + C', D.add_mem hC hC', fun α =>
    .succ (h α) (fun x => (hf α x).trans le_self_add) ((hf' α).mono le_add_self)⟩

theorem fderiv : HasUniformDerivs D (n + 1) f → HasUniformDerivs D n fun α => fderiv ℝ (f α) :=
  fun ⟨C, hC, hf⟩ => ⟨C, hC, fun α => (hf α).fderiv⟩

/-- Compositions with linear maps. -/
theorem comp_clm {g : ∀ α, Y α → Z α} {L : ∀ α, X α →L[ℝ] Y α} : HasUniformDerivs D n g →
    (∃ C ∈ D, ∀ α, ‖L α‖₊ ≤ C α) → HasUniformDerivs D n fun α x => g α (L α x) :=
  fun ⟨C, hC, hg⟩ ⟨A, hA, hL⟩ => ⟨C * (1 + A) ^ n, D.mul_mem hC (D.pow_mem
    (D.add_mem D.one_mem hA) n), fun α => ((hg α).comp_clm (L α)).mono (mul_le_mul_right
      (pow_le_pow_left' (max_le le_self_add ((hL α).trans le_add_self)) n) _)⟩

/-- **Smooth functions** with bounds on the unit balls, of functions with values there. -/
theorem comp_contDiff {g : ∀ α, Y α → Z α} (hg : ∀ α, ContDiff ℝ ∞ (g α))
    (hgD : ∀ m, ∃ C ∈ D, ∀ α y, ‖y‖ ≤ 1 → ‖iteratedFDeriv ℝ m (g α) y‖₊ ≤ C α)
    (h1 : ∀ α x, ‖f α x‖ ≤ 1) :
    HasUniformDerivs D n f → HasUniformDerivs D n fun α x => g α (f α x) := fun ⟨C, hC, hf⟩ => by
  choose A hA hgA using hgD
  have h2 (m : ℕ) (hm : m ≤ n) (α : Λ) : A m α ≤ ∑ i ∈ Finset.range (n + 1), A i α :=
    Finset.single_le_sum (f := fun i => A i α) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
  refine ⟨(fun _ => (n.factorial : ℝ≥0)) * (∑ i ∈ Finset.range (n + 1), A i) * (1 + C) ^ n,
    D.mul_mem (D.mul_mem (const_mem_growth _) (D.sum_mem fun i _ => hA i))
      (D.pow_mem (D.add_mem D.one_mem hC) n), fun α => ?_⟩
  refine (IsDerivBound.comp (C := ∑ i ∈ Finset.range (n + 1), A i α) (D := 1 + C α)
    ((hg α).of_le (mod_cast le_top)) (fun m hm x => (hgA m α _ (h1 α x)).trans (h2 m hm α))
      (hf α).contDiff le_self_add fun m _ hm x => ((hf α).nnnorm_le hm x).trans le_add_self).mono ?_
  simp [Finset.sum_apply]

/-- The derivatives of a composition at a point. -/
theorem exists_enorm_iteratedFDeriv_comp_le : HasUniformDerivs D n f →
    ∃ C ∈ D, ∀ (α : Λ) (u : Z α → X α), ContDiff ℝ n u → ∀ (x : Z α) (R : ℝ≥0),
      (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i u x‖ₑ ≤ R ^ i) →
        ‖iteratedFDeriv ℝ n (fun x => f α (u x)) x‖ₑ ≤ C α * R ^ n :=
  fun ⟨C, hC, hf⟩ => ⟨(fun _ => (n.factorial : ℝ≥0)) * C, D.mul_mem (const_mem_growth _) hC,
    fun α _ hu _ _ => (hf α).enorm_iteratedFDeriv_comp_le hu⟩

theorem exists_enorm_le : HasUniformDerivs D n f → ∃ C ∈ D, ∀ α x, ‖f α x‖ₑ ≤ C α :=
  fun ⟨C, hC, hf⟩ => ⟨C, hC, fun α x => enorm_le_coe.2 ((hf α).nnnorm_apply_le x)⟩

/-- **Differences.** -/
theorem exists_enorm_sub_le : HasUniformDerivs D 1 f → ∃ C ∈ D, ∀ α x u,
    ‖f α (x + u) - f α x‖ₑ ≤ C α * ‖u‖ₑ :=
  fun ⟨C, hC, hf⟩ => ⟨C, hC, fun α => (hf α).enorm_sub_le⟩

/-- **Second differences.** -/
theorem exists_enorm_secondDifference_le : HasUniformDerivs D 2 f → ∃ C ∈ D, ∀ α x u v,
    ‖f α (x + u + v) - f α (x + u) - f α (x + v) + f α x‖ₑ ≤ C α * ‖u‖ₑ * ‖v‖ₑ :=
  fun ⟨C, hC, hf⟩ => ⟨C, hC, fun α => (hf α).enorm_secondDifference_le⟩

/-- The derivatives along lines. -/
theorem exists_enorm_line_le : HasUniformDerivs D n f → ∃ C ∈ D, ∀ α x u,
    ‖iteratedFDeriv ℝ n (f α) x fun _ => u‖ₑ ≤ C α * ‖u‖ₑ ^ n :=
  fun ⟨C, hC, hf⟩ => ⟨C, hC, fun α => (hf α).enorm_line_le⟩

/-- The derivatives along the lines of a family. -/
theorem exists_enorm_fderiv_line_le : HasUniformDerivs D (n + 2) f → ∃ C ∈ D,
    ∀ α (z u : Z α → X α) (x : Z α), DifferentiableAt ℝ z x → DifferentiableAt ℝ u x →
      ‖_root_.fderiv ℝ (fun x => iteratedFDeriv ℝ (n + 1) (f α) (z x) fun _ => u x) x‖ₑ ≤
        C α * ‖u x‖ₑ ^ n *
          (‖_root_.fderiv ℝ u x‖ₑ + ‖_root_.fderiv ℝ z x‖ₑ * ‖u x‖ₑ) :=
  fun ⟨C, hC, hf⟩ => ⟨C * fun _ => (n + 1 : ℝ≥0), D.mul_mem hC (const_mem_growth _),
    fun α _ _ _ => (hf α).enorm_fderiv_line_le⟩

end HasUniformDerivs

end FurtherProofs.InstantonKnot
