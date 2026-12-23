/-
A countably generated module over a principal ideal domain with enough functionals is free.
-/
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Freeness of countably generated modules with a separating dual

Over a principal ideal domain `A`, a countably generated module whose dual separates its points
is free (`Module.Free.of_countable_span_of_separating_dual`): the saturations of the spans of the
first `n` generators are finitely generated, and the quotient of one by the one before is
torsion-free, so free.
-/

noncomputable section

open Submodule

namespace Submodule

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- The saturation of a submodule: the elements with a nonzero-divisor multiple in it. -/
def saturate (N : Submodule A M) : Submodule A M :=
  (torsion A (M ⧸ N)).comap N.mkQ

/-- An element lies in the saturation when some nonzero-divisor multiple of it lies in the
submodule. -/
theorem mem_saturate_iff {N : Submodule A M} {x : M} :
    x ∈ N.saturate ↔ ∃ a ∈ nonZeroDivisors A, a • x ∈ N := by
  simp only [saturate, mem_comap, mem_torsion_iff, Subtype.exists]
  simp [← Quotient.mk_smul, Submonoid.smul_def, Submodule.Quotient.mk_eq_zero]

/-- A submodule lies in its saturation. -/
theorem le_saturate (N : Submodule A M) : N ≤ N.saturate := fun _ hx =>
  mem_saturate_iff.mpr ⟨1, one_mem _, by simpa using hx⟩

/-- The saturation is monotone. -/
theorem saturate_mono {N N' : Submodule A M} (h : N ≤ N') : N.saturate ≤ N'.saturate :=
  fun _ hx => by
    obtain ⟨a, ha, hax⟩ := mem_saturate_iff.mp hx
    exact mem_saturate_iff.mpr ⟨a, ha, h hax⟩

/-- A saturation contains every element of which it contains a nonzero-divisor multiple. -/
theorem mem_saturate_of_smul_mem {N : Submodule A M} {a : A} (ha : a ∈ nonZeroDivisors A) {x : M}
    (hx : a • x ∈ N.saturate) : x ∈ N.saturate := by
  obtain ⟨b, hb, hbx⟩ := mem_saturate_iff.mp hx
  exact mem_saturate_iff.mpr ⟨b * a, mul_mem hb ha, by rwa [mul_smul]⟩

variable [IsDomain A]

/-- The quotient by a saturation is torsion-free. -/
theorem isTorsionFree_quotient_saturate (N : Submodule A M) :
    Module.IsTorsionFree A (M ⧸ N.saturate) := by
  rw [isTorsionFree_iff_torsion_eq_bot, eq_bot_iff]
  rintro z ⟨⟨a, ha⟩, haz⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [Submonoid.smul_def, ← Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at haz
  exact (Submodule.Quotient.mk_eq_zero _).mpr (mem_saturate_of_smul_mem ha haz)

variable [IsNoetherianRing A]

omit [IsDomain A] in
/-- If the dual separates points, the saturation of a finitely generated submodule is finitely
generated. -/
theorem fg_saturate (hsep : ∀ x : M, (∀ φ : Module.Dual A M, φ x = 0) → x = 0)
    {N : Submodule A M} (hN : N.FG) : N.saturate.FG := by
  classical
  obtain ⟨s, hs⟩ := hN
  let r : Module.Dual A M →ₗ[A] (s → A) := LinearMap.pi fun x => Module.Dual.eval A M x.1
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian (LinearMap.range r)
  have htr : ∀ w ∈ t, ∃ φ, r φ = w := fun w hw =>
    LinearMap.mem_range.mp (ht ▸ subset_span hw)
  choose g hg using htr
  let Ψ : M →ₗ[A] (t → A) := LinearMap.pi fun w => g w.1 w.2
  have hker : ∀ x ∈ N, Ψ x = 0 → x = 0 := by
    intro x hx hΨ
    refine hsep x fun φ => ?_
    obtain ⟨c, hc⟩ := mem_span_finset'.mp
      (show r φ ∈ span A (t : Set (s → A)) by rw [ht]; exact ⟨φ, rfl⟩)
    have hφ : ∀ y ∈ N, φ y = ∑ w : t, c w * g w.1 w.2 y := by
      intro y hy
      rw [← hs] at hy
      induction hy using span_induction with
      | mem z hz =>
        have h1 : r φ ⟨z, hz⟩ = (∑ w : t, c w • (w : s → A)) ⟨z, hz⟩ :=
          congrFun hc.symm _
        rw [Finset.sum_apply] at h1
        refine h1.trans (Finset.sum_congr rfl fun w _ => ?_)
        rw [Pi.smul_apply, smul_eq_mul, ← congrFun (hg w.1 w.2) ⟨z, hz⟩]
        rfl
      | zero => simp
      | add a b _ _ ha hb => simp [map_add, ha, hb, mul_add, Finset.sum_add_distrib]
      | smul a z _ hz =>
        simp only [map_smul, smul_eq_mul, hz, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
    rw [hφ x hx]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [show g w.1 w.2 x = 0 from congrFun hΨ w, mul_zero]
  have hinj : Function.Injective (Ψ.comp N.saturate.subtype) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, hx⟩ h0
    obtain ⟨a, ha, hax⟩ := mem_saturate_iff.mp hx
    have h1 : a • x = 0 := hker _ hax (by
      rw [map_smul, show Ψ x = 0 from h0, smul_zero])
    refine Subtype.ext (hsep x fun φ => ?_)
    have h2 := congrArg φ h1
    rw [map_smul, map_zero, smul_eq_mul] at h2
    exact (mem_nonZeroDivisors_iff.mp ha).1 _ h2
  exact Module.Finite.iff_fg.mp (Module.Finite.of_injective _ hinj)

end Submodule

namespace Module.Free

variable {A M : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [AddCommGroup M]
  [Module A M]

/-- A countably generated module over a principal ideal domain whose dual separates its points
is free. -/
theorem of_countable_span_of_separating_dual {s : Set M} (hs : s.Countable)
    (htop : span A s = ⊤) (hsep : ∀ x : M, (∀ φ : Module.Dual A M, φ x = 0) → x = 0) :
    Module.Free A M := by
  classical
  obtain ⟨x, hx⟩ := (hs.insert 0).exists_eq_range (Set.insert_nonempty _ _)
  let N : ℕ → Submodule A M := fun n => (span A (x '' Set.Iio n)).saturate
  have hfg : ∀ n, (N n).FG := fun n =>
    fg_saturate hsep (fg_span ((Set.finite_Iio n).image _))
  have hmono : ∀ n, N n ≤ N (n + 1) := fun n =>
    saturate_mono (span_mono (Set.image_mono (Set.Iio_subset_Iio n.le_succ)))
  have step : ∀ n (u : Set M), LinearIndepOn A id u → span A u = N n →
      ∃ u', u ⊆ u' ∧ LinearIndepOn A id u' ∧ span A u' = N (n + 1) := by
    intro n u hu hspan
    have := isTorsionFree_quotient_saturate (span A (x '' Set.Iio n))
    let Q : Submodule A (M ⧸ N n) := (N (n + 1)).map (N n).mkQ
    have : Module.Finite A Q := Module.Finite.iff_fg.mpr ((hfg (n + 1)).map _)
    let b := Module.Free.chooseBasis A Q
    have hlift : ∀ i, ∃ y ∈ N (n + 1), (N n).mkQ y = (b i : M ⧸ N n) := fun i => (b i).2
    choose y hy hyb using hlift
    have e : (N n).mkQ ∘ y = Q.subtype ∘ b := funext hyb
    have hli : LinearIndependent A ((N n).mkQ ∘ y) := by
      rw [e]
      exact b.linearIndependent.map' Q.subtype Q.ker_subtype
    have huN : u ⊆ N n := fun z hz => hspan ▸ subset_span hz
    refine ⟨u ∪ Set.range y, Set.subset_union_left,
      LinearIndepOn.union_id_of_quotient huN hu
        ((linearIndepOn_range_iff (Function.Injective.of_comp hli.injective) _).mpr hli),
      le_antisymm ?_ fun z hz => ?_⟩
    · rw [span_le]
      rintro z (hz | ⟨i, rfl⟩)
      · exact hmono n (huN hz)
      · exact hy i
    · have hzQ : (⟨(N n).mkQ z, mem_map_of_mem hz⟩ : Q) ∈ span A (Set.range b) := by
        rw [b.span_eq]; trivial
      have h1 : (N n).mkQ z ∈ (span A (Set.range y)).map (N n).mkQ := by
        rw [map_span, ← Set.range_comp]
        have h2 := mem_map_of_mem (f := Q.subtype) hzQ
        rw [map_span, ← Set.range_comp] at h2
        rw [e]
        exact h2
      obtain ⟨w, hw, hwz⟩ := h1
      have h3 : z - w ∈ N n := by
        rw [← Submodule.Quotient.mk_eq_zero, ← mkQ_apply, map_sub, hwz, sub_self]
      rw [span_union, ← sub_add_cancel z w]
      exact add_mem (mem_sup_left (hspan.symm ▸ h3)) (mem_sup_right hw)
  have base : ∃ u : Set M, LinearIndepOn A id u ∧ span A u = N 0 := by
    refine ⟨∅, linearIndepOn_empty _ _, ?_⟩
    rw [span_empty, eq_comm, eq_bot_iff]
    intro z hz
    obtain ⟨a, ha, haz⟩ := mem_saturate_iff.mp hz
    have hI : Set.Iio (0 : ℕ) = ∅ := by ext; simp
    rw [hI, Set.image_empty, span_empty, mem_bot] at haz
    refine (mem_bot A).mpr (hsep z fun φ => ?_)
    have h := congrArg φ haz
    rw [map_smul, map_zero, smul_eq_mul] at h
    exact (mem_nonZeroDivisors_iff.mp ha).1 _ h
  obtain ⟨u₀, hu₀⟩ := base
  choose next hnext_sub hnext using step
  let seq : ∀ n, {u : Set M // LinearIndepOn A id u ∧ span A u = N n} :=
    Nat.rec ⟨u₀, hu₀⟩ fun n u => ⟨next n u.1 u.2.1 u.2.2, hnext n u.1 u.2.1 u.2.2⟩
  have hseq : Monotone fun n => (seq n).1 :=
    monotone_nat_of_le_succ fun n => hnext_sub n _ _ _
  have hli : LinearIndepOn A id (⋃ n, (seq n).1) :=
    linearIndepOn_iUnion_of_directed hseq.directed_le fun n => (seq n).2.1
  refine Module.Free.of_basis (Module.Basis.mk hli ?_)
  rw [← htop, span_le]
  intro z hz
  obtain ⟨n, rfl⟩ : z ∈ Set.range x := hx ▸ Set.mem_insert_of_mem _ hz
  have h1 : x n ∈ N (n + 1) := le_saturate _ (subset_span ⟨n, Nat.lt_succ_self n, rfl⟩)
  rw [← (seq (n + 1)).2.2] at h1
  refine (span_mono ?_) h1
  intro w hw
  exact ⟨⟨w, Set.mem_iUnion.mpr ⟨n + 1, hw⟩⟩, rfl⟩

end Module.Free
