/-
Spaces of finite dimension are convenient vector spaces.
-/
import Canon.FieldTheory.ConvenientSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Convenient vector spaces of finite dimension

On a space of finite dimension any set of linear forms that separates the points gives a convenient
vector space, and linear and bilinear maps between such spaces are bounded.
-/

open Filter Topology

namespace FurtherNotions.ConvenientFinite

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set (V → ℝ)}

/-- The members of a set of linear functions, as linear forms. -/
theorem exists_linearMap (hl : ∀ φ ∈ P, ∀ (c : ℝ) a b, φ (c • a + b) = c * φ a + φ b) {φ : V → ℝ}
    (hφ : φ ∈ P) : ∃ f : V →ₗ[ℝ] ℝ, ⇑f = φ :=
  have h0 : φ 0 = 0 := by simpa using hl φ hφ 1 0 0
  ⟨IsLinearMap.mk' φ ⟨fun a b => by simpa using hl φ hφ 1 a b,
    fun c a => by simpa [h0] using hl φ hφ c a 0⟩, rfl⟩

variable [FiniteDimensional ℝ V]

/-- Linear forms that separate the points of a space of finite dimension span the dual. -/
theorem induction_on_forms (hs : ∀ a b, (∀ φ ∈ P, φ a = φ b) → a = b)
    (hl : ∀ φ ∈ P, ∀ (c : ℝ) a b, φ (c • a + b) = c * φ a + φ b) {motive : (V → ℝ) → Prop}
    (mem : ∀ φ ∈ P, motive φ) (zero : motive 0)
    (add : ∀ φ ψ, motive φ → motive ψ → motive (φ + ψ))
    (smul : ∀ (c : ℝ) φ, motive φ → motive (c • φ)) (f : V →ₗ[ℝ] ℝ) : motive f := by
  let S : Set (Module.Dual ℝ V) := {f | ⇑f ∈ P}
  have hS : Submodule.span ℝ S = ⊤ := by
    have hco : (Submodule.span ℝ S).dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun v hv => hs v 0 fun φ hφ => ?_
      obtain ⟨f, rfl⟩ := exists_linearMap hl hφ
      rw [Submodule.mem_dualCoannihilator] at hv
      rw [hv f (Submodule.subset_span hφ), map_zero]
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℝ S), hco,
      Submodule.dualAnnihilator_bot]
  have hf : f ∈ Submodule.span ℝ S := hS ▸ Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem f hf => exact mem f hf
  | zero => exact zero
  | add f g _ _ hf hg => exact add f g hf hg
  | smul c f _ hf => exact smul c f hf

/-- Sets bounded under separating linear forms are bounded under all. -/
theorem exists_forall_abs_le (hs : ∀ a b, (∀ φ ∈ P, φ a = φ b) → a = b)
    (hl : ∀ φ ∈ P, ∀ (c : ℝ) a b, φ (c • a + b) = c * φ a + φ b) {B : Set V}
    (hB : IsScalarlyBounded (fun φ : P => φ.1) B) (f : V →ₗ[ℝ] ℝ) : ∃ C, ∀ b ∈ B, |f b| ≤ C := by
  refine induction_on_forms hs hl (motive := fun f => ∃ C, ∀ b ∈ B, |f b| ≤ C)
    (fun φ hφ => hB ⟨φ, hφ⟩) ⟨0, fun b _ => by simp⟩ ?_ ?_ f
  · rintro φ ψ ⟨C, hC⟩ ⟨C', hC'⟩
    exact ⟨C + C', fun b hb => (abs_add_le _ _).trans (add_le_add (hC b hb) (hC' b hb))⟩
  · rintro c φ ⟨C, hC⟩
    refine ⟨|c| * C, fun b hb => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC b hb) (abs_nonneg c)

/-- **A space of finite dimension is convenient** for linear forms that separate its points. -/
theorem isConvenientOn (hs : ∀ a b, (∀ φ ∈ P, φ a = φ b) → a = b)
    (hl : ∀ φ ∈ P, ∀ (c : ℝ) a b, φ (c • a + b) = c * φ a + φ b) :
    IsConvenientOn (fun φ : P => φ.1) (Set.univ : Set V) where
  zero_mem := trivial
  add_mem _ _ _ _ := trivial
  smul_mem _ _ _ := trivial
  map_add φ a _ b _ := by
    obtain ⟨f, hf⟩ := exists_linearMap hl φ.2
    simp only [← hf, map_add]
  map_smul φ c a _ := by
    obtain ⟨f, hf⟩ := exists_linearMap hl φ.2
    simp only [← hf, map_smul, smul_eq_mul]
  eq_zero a _ h := hs a 0 fun φ hφ => by
    obtain ⟨f, rfl⟩ := exists_linearMap hl hφ
    rw [map_zero]
    exact h ⟨f, hφ⟩
  exists_tendsto x t B _ _ hB ht hx := by
    let b := Module.finBasis ℝ V
    have hlim : ∀ i, ∃ a, Tendsto (fun j => b.repr (x j) i) atTop (𝓝 a) := fun i => by
      obtain ⟨C, hC⟩ := exists_forall_abs_le hs hl hB (b.coord i)
      refine cauchySeq_tendsto_of_complete (cauchySeq_iff_tendsto_dist_atTop_0.2 ?_)
      refine squeeze_zero (g := fun p => |t p.1 p.2| * C) (fun _ => dist_nonneg) (fun p => ?_)
        (by simpa using ht.abs.mul_const C)
      obtain ⟨v, hv, e⟩ := hx p.1 p.2
      have e' := congrArg (b.coord i) e
      rw [map_sub, map_smul, smul_eq_mul] at e'
      rw [Real.dist_eq, ← b.coord_apply, ← b.coord_apply, e', abs_mul]
      exact mul_le_mul_of_nonneg_left (hC v hv) (abs_nonneg _)
    choose a ha using hlim
    refine ⟨∑ i, a i • b i, trivial, fun φ => ?_⟩
    obtain ⟨f, hf⟩ := exists_linearMap hl φ.2
    have hb : ∀ v, f v = ∑ i, b.repr v i * f (b i) := fun v =>
      (congrArg f (b.sum_repr v)).symm.trans (by simp only [map_sum, map_smul, smul_eq_mul])
    simp only [← hf]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, hb (x _)]
    exact tendsto_finsetSum _ fun i _ => (ha i).mul_const _

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {Q : Set (W → ℝ)}

/-- Linear maps from a space of finite dimension are bounded. -/
theorem isScalarlyBoundedMap (hs : ∀ a b, (∀ φ ∈ P, φ a = φ b) → a = b)
    (hl : ∀ φ ∈ P, ∀ (c : ℝ) a b, φ (c • a + b) = c * φ a + φ b)
    (hl' : ∀ φ ∈ Q, ∀ (c : ℝ) a b, φ (c • a + b) = c * φ a + φ b) (g : V →ₗ[ℝ] W) :
    IsScalarlyBoundedMap (fun φ : P => φ.1) (fun φ : Q => φ.1) Set.univ g := fun B _ hB φ => by
  obtain ⟨f, hf⟩ := exists_linearMap hl' φ.2
  obtain ⟨C, hC⟩ := exists_forall_abs_le hs hl hB (f.comp g)
  refine ⟨C, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  simp only [← hf]
  exact hC b hb

variable [FiniteDimensional ℝ W] {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {S : Set (Z → ℝ)}

/-- Bilinear maps from spaces of finite dimension are bounded. -/
theorem isScalarlyBounded_image2 (hs : ∀ a b, (∀ φ ∈ P, φ a = φ b) → a = b)
    (hl : ∀ φ ∈ P, ∀ (c : ℝ) a b, φ (c • a + b) = c * φ a + φ b)
    (hs' : ∀ a b, (∀ φ ∈ Q, φ a = φ b) → a = b)
    (hl' : ∀ φ ∈ Q, ∀ (c : ℝ) a b, φ (c • a + b) = c * φ a + φ b)
    (hl'' : ∀ φ ∈ S, ∀ (c : ℝ) a b, φ (c • a + b) = c * φ a + φ b) (g : V →ₗ[ℝ] W →ₗ[ℝ] Z)
    {A : Set V} {B : Set W} (hA : IsScalarlyBounded (fun φ : P => φ.1) A)
    (hB : IsScalarlyBounded (fun φ : Q => φ.1) B) :
    IsScalarlyBounded (fun φ : S => φ.1) (Set.image2 (fun a b => g a b) A B) := fun φ => by
  obtain ⟨f, hf⟩ := exists_linearMap hl'' φ.2
  let e := Module.finBasis ℝ V
  choose C hC using fun i => exists_forall_abs_le hs hl hA (e.coord i)
  choose D hD using fun i => exists_forall_abs_le hs' hl' hB (f.comp (g (e i)))
  refine ⟨∑ i, C i * D i, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have h : f (g a b) = ∑ i, e.coord i a * f (g (e i) b) :=
    (congrArg (fun v => f (g v b)) (e.sum_repr a)).symm.trans (by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        e.coord_apply])
  simp only [← hf, h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hC i a ha) (hD i b hb) (abs_nonneg _) ((abs_nonneg _).trans (hC i a ha))

end FurtherNotions.ConvenientFinite
