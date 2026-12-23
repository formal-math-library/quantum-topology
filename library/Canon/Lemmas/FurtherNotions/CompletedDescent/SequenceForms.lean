/-
Linear forms on the constant algebra of sequences.
-/
import Canon.Lemmas.FurtherNotions.CompletedDescent.ConstantForms
import Canon.Lemmas.FurtherNotions.ConvenientAllForms
import Canon.Lemmas.FurtherNotions.SequenceAlgebra

/-!
# Linear forms on the constant algebra of sequences

Sequences are a convenient vector space under their coordinates, and under the coordinates of the
sum of a sequence and a sequence that depends on it linearly, but not boundedly.  On the constant
algebra of sequences the coordinates on the whole space, and all linear forms on smaller open sets,
give convenient vector spaces with bounded products.

* `FurtherNotions.SequenceForms.isConvenientOn_proj`: sequences with their coordinates.
* `FurtherNotions.SequenceForms.isConvenientOn_wild`: sequences with other linear forms.
* `FurtherNotions.SequenceForms.forms`: the coordinates on the whole space, all forms on smaller ones.
* `FurtherNotions.SequenceForms.isConvenientOn`: the values are convenient vector spaces.
* `FurtherNotions.SequenceForms.isScalarlyBounded_mul`: the products are bounded.
-/

open Filter Set Topology TopologicalSpace
open FurtherNotions.PrefactorizationAlgebra FurtherNotions.SequenceAlgebra

noncomputable section

namespace FurtherNotions.SequenceForms

/-- Convenience depends only on the set of linear forms. -/
theorem isConvenientOn_congr {V ι κ : Type*} [AddCommGroup V] [Module ℝ V] {φ : ι → V → ℝ}
    {ψ : κ → V → ℝ} (h : range φ = range ψ) {S : Set V} (hφ : IsConvenientOn φ S) :
    IsConvenientOn ψ S := by
  have h1 (j : κ) : ∃ i, φ i = ψ j := h.ge ⟨j, rfl⟩
  have h2 (i : ι) : ∃ j, ψ j = φ i := h.le ⟨i, rfl⟩
  refine ⟨hφ.zero_mem, hφ.add_mem, hφ.smul_mem, fun j x hx y hy => ?_, fun j c x hx => ?_,
    fun x hx h0 => hφ.eq_zero x hx fun i => ?_, fun x t B hx hB hb ht hd => ?_⟩
  · obtain ⟨i, hi⟩ := h1 j
    rw [← hi]
    exact hφ.map_add i x hx y hy
  · obtain ⟨i, hi⟩ := h1 j
    rw [← hi]
    exact hφ.map_smul i c x hx
  · obtain ⟨j, hj⟩ := h2 i
    rw [← hj]
    exact h0 j
  · obtain ⟨a, ha, hl⟩ := hφ.exists_tendsto x t B hx hB (fun i => by
      obtain ⟨j, hj⟩ := h2 i
      exact hj ▸ hb j) ht hd
    refine ⟨a, ha, fun j => ?_⟩
    obtain ⟨i, hi⟩ := h1 j
    rw [← hi]
    exact hl i

/-- Sequences are a convenient vector space under their coordinates. -/
theorem isConvenientOn_proj : IsConvenientOn (fun (n : ℕ) (a : Seq) => a n) univ := by
  refine ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun x _ h => funext h, fun x t B _ _ hB ht hx => ?_⟩
  have hlim (n : ℕ) : CauchySeq fun j => x j n := by
    obtain ⟨C, hC⟩ := hB n
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (ε / (|C| + 1)) (by positivity)
    refine ⟨max N.1 N.2, fun j hj k hk => ?_⟩
    obtain ⟨b, hb, e⟩ := hx j k
    have htjk : |t j k| < ε / (|C| + 1) := by
      simpa [Real.dist_eq] using
        hN (j, k) ⟨(le_max_left _ _).trans hj, (le_max_right _ _).trans hk⟩
    have e' : x j n - x k n = t j k * b n := congrFun e n
    rw [Real.dist_eq, e', abs_mul]
    calc |t j k| * |b n| ≤ |t j k| * (|C| + 1) :=
          mul_le_mul_of_nonneg_left ((hC b hb).trans (by linarith [le_abs_self C]))
            (abs_nonneg _)
      _ < ε / (|C| + 1) * (|C| + 1) := mul_lt_mul_of_pos_right htjk (by positivity)
      _ = ε := div_mul_cancel₀ _ (by positivity)
  choose a ha using fun n => cauchySeq_tendsto_of_complete (hlim n)
  exact ⟨a, trivial, ha⟩

/-- Sequences are a convenient vector space under the coordinates of `a + wild a`, in which the
second summand is not bounded. -/
theorem isConvenientOn_wild : IsConvenientOn (fun (n : ℕ) (a : Seq) => (a + wild a) n) univ := by
  have hw (a : Seq) : wild (wild a) = 0 := by rw [wild_apply, total_wild, zero_smul]
  refine isConvenientOn_congr (subset_antisymm ?_ ?_) (isConvenientOn_proj.of_identification
    (e := fun a => a + wild a) (fun a b => ?_) (fun c a => ?_) (fun a b h => ?_)
    (range_eq_univ.2 fun a => ⟨a - wild a, ?_⟩) rfl)
  · rintro _ ⟨⟨_, n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨⟨_, n, rfl⟩, rfl⟩
  · rw [map_add, add_add_add_comm]
  · rw [map_smul, smul_add]
  · have h1 := congrArg wild h
    simp only [map_add, hw, add_zero] at h1
    simpa [h1] using h
  · rw [map_sub, hw, sub_zero, sub_add_cancel]

/-- The coordinates on the whole space, all linear forms on smaller open sets. -/
def forms (U : Opens ℕ) (p : ℤ) : Set (((ringData ℕ Seq).algebra.obj U).X p → ℝ) :=
  {φ | ∃ l : Seq →ₗ[ℝ] ℝ, (U = ⊤ → ∃ n, l = LinearMap.proj n) ∧
    φ = l.comp ((ringData ℕ Seq).S U p).subtype}

theorem forms_proj_subset (U : Opens ℕ) (p : ℤ) :
    ConstantRing.forms (fun (n : ℕ) (a : Seq) => a n) U p ⊆ forms U p := by
  rintro _ ⟨n, rfl⟩
  exact ⟨LinearMap.proj n, fun _ => ⟨n, rfl⟩, rfl⟩

theorem forms_top (p : ℤ) : forms ⊤ p = ConstantRing.forms (fun (n : ℕ) (a : Seq) => a n) ⊤ p := by
  refine subset_antisymm ?_ (forms_proj_subset ⊤ p)
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨n, rfl⟩ := hl rfl
  exact ⟨n, rfl⟩

theorem forms_of_ne {U : Opens ℕ} (hU : U ≠ ⊤) (p : ℤ) :
    forms U p = ConstantRing.forms (fun (l : Seq →ₗ[ℝ] ℝ) a => l a) U p := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨l, -, rfl⟩
    exact ⟨l, rfl⟩
  · rintro _ ⟨l, rfl⟩
    exact ⟨l, fun h => (hU h).elim, rfl⟩

/-- The values are convenient vector spaces. -/
theorem isConvenientOn (U : Opens ℕ) (p : ℤ) :
    letI := Module.compHom (((ringData ℕ Seq).algebra.obj U).X p) (algebraMap ℝ ℝ)
    IsConvenientOn (fun φ : forms U p => φ.1) univ := by
  obtain rfl | hU := eq_or_ne U ⊤
  · rw [forms_top]
    exact ConstantRing.isConvenientOn_forms isConvenientOn_proj ⊤ p
  · rw [forms_of_ne hU]
    exact ConstantRing.isConvenientOn_forms ConvenientAllForms.isConvenientOn_univ U p

/-- The products are bounded. -/
theorem isScalarlyBounded_mul {U V W : Opens ℕ} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V)
    {p q r : ℤ} (hr : p + q = r) (A : Set (((ringData ℕ Seq).algebra.obj U).X p))
    (B : Set (((ringData ℕ Seq).algebra.obj V).X q))
    (hA : IsScalarlyBounded (fun φ : forms U p => φ.1) A)
    (hB : IsScalarlyBounded (fun φ : forms V q => φ.1) B) :
    IsScalarlyBounded (fun φ : forms W r => φ.1)
      (image2 (fun a b => (ringData ℕ Seq).algebra.mul hU hV h hr a b) A B) := by
  have key {κ : Type} {φ : κ → Seq → ℝ} {Y : Opens ℕ} {s : ℤ}
      {E : Set (((ringData ℕ Seq).algebra.obj Y).X s)}
      (hE : IsScalarlyBounded (fun φ : forms Y s => φ.1) E)
      (hφ : ConstantRing.forms φ Y s ⊆ forms Y s) : 
      IsScalarlyBounded φ ((fun a => ConstantRing.single Seq Y s a ()) '' E) :=
    ConstantRing.isScalarlyBounded_forms.1 fun ψ => hE ⟨ψ.1, hφ ψ.2⟩
  obtain rfl | hW := eq_or_ne W ⊤
  · rw [forms_top, ConstantRing.isScalarlyBounded_mul_forms]
    intro n
    obtain ⟨C, hC⟩ := key hA (forms_proj_subset U p) n
    obtain ⟨D, hD⟩ := key hB (forms_proj_subset V q) n
    refine ⟨C * D, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (abs_mul _ _).trans_le
      (mul_le_mul (hC a ha) (hD b hb) (abs_nonneg _) ((abs_nonneg _).trans (hC a ha)))
  · rw [forms_of_ne hW, ConstantRing.isScalarlyBounded_mul_forms]
    exact ConvenientAllForms.isScalarlyBounded_image2 (LinearMap.mul ℝ Seq)
      (key hA (forms_of_ne (ne_top_of_le_ne_top hW hU) _).ge)
      (key hB (forms_of_ne (ne_top_of_le_ne_top hW hV) _).ge)

end FurtherNotions.SequenceForms
