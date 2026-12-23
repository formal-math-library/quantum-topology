/-
Holes in a product as operators, and the trace over them.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Artinian.Module

/-!
# Excision as linear algebra

Let `Y` be a closed three-manifold and `S` a surface in it.  A hole `S × D²` in `ℝ × Y` makes the
homology of `S¹ × S` act on that of `Y`, and the operators of `S` may be put on either side.  If two
holes are joined by a neck, the map is the trace of the two actions.  On the common generalised
eigenspaces for a pair of eigenvalues which occurs in the homology of `S¹ × S` at most once, this
trace is a number other than zero.

## Main results

* `FurtherProofs.AdmissibleFloer.exists_sum_apply_eq_smul`: the trace is a number.
* `FurtherProofs.AdmissibleFloer.exists_topEquiv`: two maps whose composites are such traces are
  bijections between the eigenspaces.
-/

open Module

namespace FurtherProofs.AdmissibleFloer

variable {k A V : Type*} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V]

/-- If the operator `R` may be moved past the action `m`, then what it reaches at all orders after
subtraction of `r` kills its generalised eigenvectors for `r`. -/
theorem apply_eq_zero_of_mem_iInf_range {R : End k A} {R' : End k V} {m : A →ₗ[k] End k V}
    (h : ∀ a, m (R a) = m a * R') {r : k} {a : A}
    (ha : a ∈ ⨅ n, LinearMap.range ((R - r • (1 : End k A)) ^ n)) {v : V}
    (hv : v ∈ R'.maxGenEigenspace r) : m a v = 0 := by
  obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace _ _ _).1 hv
  obtain ⟨c, rfl⟩ := Submodule.mem_iInf _ |>.1 ha n
  have key (n : ℕ) : ∀ c, m (((R - r • (1 : End k A)) ^ n) c) =
      m c * (R' - r • (1 : End k V)) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro c
      have h1 : m ((R - r • (1 : End k A)) c) = m c * (R' - r • (1 : End k V)) := by
        rw [LinearMap.sub_apply, map_sub, h, LinearMap.smul_apply, End.one_apply, map_smul, mul_sub,
          mul_smul_comm, mul_one]
      rw [pow_succ, End.mul_apply, ih, h1, mul_assoc, ← pow_succ']
  rw [key, End.mul_apply, hn, map_zero]

variable [FiniteDimensional k A]

/-- A vector is the sum of a generalised eigenvector and of one that is reached at all orders. -/
theorem exists_add_mem_iInf_range (R : End k A) (r : k) (a : A) :
    ∃ t ∈ R.maxGenEigenspace r, ∃ b ∈ ⨅ n, LinearMap.range ((R - r • (1 : End k A)) ^ n),
      t + b = a := by
  have h := (LinearMap.isCompl_iSup_ker_pow_iInf_range_pow (R - r • (1 : End k A))).sup_eq_top
  have h1 : R.maxGenEigenspace r = ⨆ n : ℕ, LinearMap.ker ((R - r • (1 : End k A)) ^ n) := by
    rw [End.maxGenEigenspace, End.genEigenspace_top]
    simp only [End.genEigenspace_nat]
  rw [← h1] at h
  exact Submodule.mem_sup.1 (h ▸ Submodule.mem_top : a ∈ _)

/-- The same for two operators that commute. -/
theorem exists_add_of_commute {R P : End k A} (hRP : Commute R P) (r p : k) (a : A) :
    ∃ t ∈ R.maxGenEigenspace r ⊓ P.maxGenEigenspace p,
      ∃ b ∈ ⨅ n, LinearMap.range ((R - r • (1 : End k A)) ^ n),
      ∃ c ∈ ⨅ n, LinearMap.range ((P - p • (1 : End k A)) ^ n), t + c + b = a := by
  obtain ⟨s, hs, b, hb, rfl⟩ := exists_add_mem_iInf_range R r a
  have hP : Set.MapsTo P (R.maxGenEigenspace r) (R.maxGenEigenspace r) :=
    End.mapsTo_maxGenEigenspace_of_comm hRP r
  let Q : End k (R.maxGenEigenspace r) := P.restrict hP
  obtain ⟨t, ht, c, hc, h⟩ := exists_add_mem_iInf_range Q p ⟨s, hs⟩
  have key (n : ℕ) : ∀ x : R.maxGenEigenspace r,
      (((Q - p • (1 : End k (R.maxGenEigenspace r))) ^ n) x : A) =
        ((P - p • (1 : End k A)) ^ n) x := by
    induction n with
    | zero => exact fun x => rfl
    | succ n ih =>
      intro x
      rw [pow_succ, End.mul_apply, ih, pow_succ, End.mul_apply]
      rfl
  refine ⟨t, ⟨t.2, ?_⟩, b, hb, c, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace _ _ _).1 ht
    exact (End.mem_maxGenEigenspace _ _ _).2 ⟨n, by rw [← key, hn]; rfl⟩
  · refine Submodule.mem_iInf _ |>.2 fun n => ?_
    obtain ⟨x, hx⟩ := Submodule.mem_iInf _ |>.1 hc n
    exact ⟨x, by rw [← key, hx]⟩
  · rw [← Submodule.coe_add, h]

omit [FiniteDimensional k A] in
/-- A power of the dual of `R - r` is the dual of the power. -/
theorem dualMap_sub_pow_apply (R : End k A) (r : k) (n : ℕ) (φ : Dual k A) (a : A) :
    (((LinearMap.dualMap R : End k (Dual k A)) - r • (1 : End k (Dual k A))) ^ n) φ a =
      φ (((R - r • (1 : End k A)) ^ n) a) := by
  induction n generalizing φ a with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, End.mul_apply, ih, pow_succ', End.mul_apply]
    simp

/-- A functional that vanishes on a common generalised eigenspace is a sum of two that are reached at
all orders. -/
theorem exists_dual_add {R P : End k A} (hRP : Commute R P) {r p : k} {φ : Dual k A}
    (hφ : ∀ t ∈ R.maxGenEigenspace r ⊓ P.maxGenEigenspace p, φ t = 0) :
    ∃ b ∈ ⨅ n, LinearMap.range
        (((LinearMap.dualMap R : End k (Dual k A)) - r • (1 : End k (Dual k A))) ^ n),
      ∃ c ∈ ⨅ n, LinearMap.range
        (((LinearMap.dualMap P : End k (Dual k A)) - p • (1 : End k (Dual k A))) ^ n),
        c + b = φ := by
  have hd : Commute (LinearMap.dualMap R : End k (Dual k A)) (LinearMap.dualMap P) := by
    ext ψ a
    exact congrArg ψ (LinearMap.congr_fun hRP.eq.symm a)
  obtain ⟨t, ht, b, hb, c, hc, h⟩ := exists_add_of_commute hd r p φ
  have h0 : ∀ {Q : End k A} {q : k} {ψ : Dual k A} {s : A},
      (ψ ∈ ⨅ n, LinearMap.range
        (((LinearMap.dualMap Q : End k (Dual k A)) - q • (1 : End k (Dual k A))) ^ n)) →
      s ∈ Q.maxGenEigenspace q → ψ s = 0 := by
    intro Q q ψ s hψ hs
    obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace _ _ _).1 hs
    obtain ⟨χ, rfl⟩ := Submodule.mem_iInf _ |>.1 hψ n
    rw [dualMap_sub_pow_apply, hn, map_zero]
  have h1 : ∀ {Q : End k A} {q : k} {ψ : Dual k A} {s : A},
      ψ ∈ End.maxGenEigenspace (LinearMap.dualMap Q) q →
      (s ∈ ⨅ n, LinearMap.range ((Q - q • (1 : End k A)) ^ n)) → ψ s = 0 := by
    intro Q q ψ s hψ hs
    obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace _ _ _).1 hψ
    obtain ⟨x, rfl⟩ := Submodule.mem_iInf _ |>.1 hs n
    rw [← dualMap_sub_pow_apply, hn, LinearMap.zero_apply]
  have ht0 : t = 0 := by
    ext a
    obtain ⟨s, hs, b', hb', c', hc', rfl⟩ := exists_add_of_commute hRP r p a
    have hts : t s = 0 := by
      have h2 := LinearMap.congr_fun h s
      rw [LinearMap.add_apply, LinearMap.add_apply, h0 hb hs.1, h0 hc hs.2, hφ s hs, add_zero,
        add_zero] at h2
      exact h2
    rw [map_add, map_add, hts, h1 ht.1 hb', h1 ht.2 hc', LinearMap.zero_apply, add_zero, add_zero]
  exact ⟨b, hb, c, hc, by rw [← h, ht0, zero_add]⟩

/-- The trace of two actions, changed by an operator `θ`, is a number on the common eigenvectors. -/
theorem exists_sum_apply_eq_smul {R P θ : End k A} {r p : k}
    (hRP : Commute R P) (hA : finrank k ↥(R.maxGenEigenspace r ⊓ P.maxGenEigenspace p) ≤ 1)
    (hθ : Function.Injective θ) (hθR : Commute R θ) (hθP : Commute P θ) {R₁ P₁ R₂ P₂ : End k V}
    {m₁ : A →ₗ[k] End k V} (h₁R : ∀ a, m₁ (R a) = m₁ a * R₁) (h₁P : ∀ a, m₁ (P a) = m₁ a * P₁)
    (h₁R₂ : ∀ a, Commute R₂ (m₁ a)) (h₁P₂ : ∀ a, Commute P₂ (m₁ a))
    {m₂ : Dual k A →ₗ[k] End k V} (h₂R : ∀ φ, m₂ (φ ∘ₗ R) = m₂ φ * R₂)
    (h₂P : ∀ φ, m₂ (φ ∘ₗ P) = m₂ φ * P₂) {u₁ : A} (hu₁ : m₁ u₁ = 1) {u₂ : Dual k A}
    (hu₂ : m₂ u₂ = 1) {ι : Type*} [Fintype ι] (b : Basis ι k A) :
    ∃ c : k, c ≠ 0 ∧ ∀ v ∈ (R₁.maxGenEigenspace r ⊓ P₁.maxGenEigenspace p) ⊓
        (R₂.maxGenEigenspace r ⊓ P₂.maxGenEigenspace p),
      ∑ i, m₂ (b.coord i) (m₁ (θ (b i)) v) = c • v := by
  obtain ⟨⟨t, ht⟩, htop⟩ := finrank_le_one_iff.1 hA
  have hspan : ∀ s ∈ R.maxGenEigenspace r ⊓ P.maxGenEigenspace p, ∃ c : k, c • t = s := by
    intro s hs
    obtain ⟨c, hc⟩ := htop ⟨s, hs⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  -- the first action on the eigenvectors
  have hm₁ : ∀ a, ∃ c : k, ∀ v ∈ R₁.maxGenEigenspace r ⊓ P₁.maxGenEigenspace p,
      m₁ a v = c • m₁ t v := by
    intro a
    obtain ⟨s, hs, b', hb', c', hc', rfl⟩ := exists_add_of_commute hRP r p a
    obtain ⟨c, rfl⟩ := hspan s hs
    refine ⟨c, fun v hv => ?_⟩
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      apply_eq_zero_of_mem_iInf_range h₁R hb' hv.1, apply_eq_zero_of_mem_iInf_range h₁P hc' hv.2,
      add_zero, add_zero, map_smul, LinearMap.smul_apply]
  -- the second action on the eigenvectors
  have hm₂ : ∀ φ : Dual k A, φ t = 0 →
      ∀ v ∈ R₂.maxGenEigenspace r ⊓ P₂.maxGenEigenspace p, m₂ φ v = 0 := by
    intro φ hφ v hv
    obtain ⟨b', hb', c', hc', rfl⟩ := exists_dual_add hRP (φ := φ) fun s hs => by
      obtain ⟨c, rfl⟩ := hspan s hs
      rw [map_smul, hφ, smul_zero]
    rw [map_add, LinearMap.add_apply, apply_eq_zero_of_mem_iInf_range h₂R hb' hv.1,
      apply_eq_zero_of_mem_iInf_range h₂P hc' hv.2, add_zero]
  obtain ⟨c₁, hc₁⟩ := hm₁ u₁
  have h2 : ∀ φ : Dual k A, ∀ v ∈ R₂.maxGenEigenspace r ⊓ P₂.maxGenEigenspace p,
      u₂ t • m₂ φ v = φ t • v := by
    intro φ v hv
    have h3 := hm₂ (u₂ t • φ - φ t • u₂) (by simp [mul_comm]) v hv
    rw [map_sub, map_smul, map_smul, hu₂, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, End.one_apply] at h3
    exact sub_eq_zero.1 h3
  obtain ⟨τ, hτ⟩ := hspan (θ t) ⟨End.mapsTo_maxGenEigenspace_of_comm hθR r ht.1,
    End.mapsTo_maxGenEigenspace_of_comm hθP p ht.2⟩
  by_cases hzero : ∀ v ∈ (R₁.maxGenEigenspace r ⊓ P₁.maxGenEigenspace p) ⊓
        (R₂.maxGenEigenspace r ⊓ P₂.maxGenEigenspace p), v = 0
  · exact ⟨1, one_ne_zero, fun v hv => by simp [hzero v hv]⟩
  push Not at hzero
  obtain ⟨w, hw, hw0⟩ := hzero
  have hc1 : c₁ ≠ 0 := fun h => hw0 (by
    have h3 := hc₁ w hw.1
    rwa [hu₁, h, zero_smul, End.one_apply] at h3)
  have hu2 : u₂ t ≠ 0 := fun h => hw0 (by
    have h3 := hm₂ u₂ h w hw.2
    rwa [hu₂, End.one_apply] at h3)
  have ht0 : t ≠ 0 := fun h => hu2 (by rw [h, map_zero])
  have hτ0 : τ ≠ 0 := fun h => ht0 (hθ (by rw [← hτ, h, zero_smul, map_zero]))
  refine ⟨(u₂ t)⁻¹ * (τ * c₁⁻¹), mul_ne_zero (inv_ne_zero hu2) (mul_ne_zero hτ0 (inv_ne_zero hc1)),
    fun v hv => ?_⟩
  have hmem : ∀ a, m₁ a v ∈ R₂.maxGenEigenspace r ⊓ P₂.maxGenEigenspace p := fun a =>
    ⟨End.mapsTo_maxGenEigenspace_of_comm (h₁R₂ a) r hv.2.1,
      End.mapsTo_maxGenEigenspace_of_comm (h₁P₂ a) p hv.2.2⟩
  have h4 : u₂ t • ∑ i, m₂ (b.coord i) (m₁ (θ (b i)) v) = m₁ (θ t) v := by
    rw [Finset.smul_sum]
    conv_rhs => rw [← b.sum_repr t]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_congr rfl fun i _ => h2 _ _ (hmem _)
  have h5 : v = c₁ • m₁ t v := by
    rw [← hc₁ v hv.1, hu₁, End.one_apply]
  have h6 : m₁ t v = c₁⁻¹ • v := by
    rw [eq_inv_smul_iff₀ hc1, ← h5]
  rw [mul_smul, eq_inv_smul_iff₀ hu2, h4, ← hτ, map_smul, LinearMap.smul_apply, h6, mul_smul]

omit [FiniteDimensional k A] in
/-- Two maps between subspaces whose composites are numbers other than zero are bijections. -/
theorem exists_topEquiv {W : Submodule k V} {U : Submodule k A} {f : V →ₗ[k] A} {g : A →ₗ[k] V}
    (hf : ∀ v ∈ W, f v ∈ U) (hg : ∀ a ∈ U, g a ∈ W) {c c' : k} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hgf : ∀ v ∈ W, g (f v) = c • v) (hfg : ∀ a ∈ U, f (g a) = c' • a) :
    ∃ e : W ≃ₗ[k] U, ∀ v, (e v : A) = f v := by
  refine ⟨LinearEquiv.ofBijective (f.restrict hf) ⟨fun v w h => ?_, fun a => ?_⟩, fun v => rfl⟩
  · have h1 : c • (v : V) = c • (w : V) := by
      rw [← hgf v v.2, ← hgf w w.2]
      exact congrArg g (congrArg Subtype.val h)
    exact Subtype.ext (smul_right_injective V hc h1)
  · refine ⟨⟨g (c'⁻¹ • a), hg _ (U.smul_mem _ a.2)⟩, Subtype.ext ?_⟩
    show f (g (c'⁻¹ • (a : A))) = a
    rw [hfg _ (U.smul_mem _ a.2), smul_inv_smul₀ hc']

end FurtherProofs.AdmissibleFloer
