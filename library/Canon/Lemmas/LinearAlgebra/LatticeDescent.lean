/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LinearAlgebra.LatticeCharpoly
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Lattices over a domain inside vector spaces over a bigger field

Let `A` be a domain and `K` a field containing `A`; the fraction field `F` of `A` sits inside
`K`, and `K` may be strictly bigger.  An `A`-submodule `M` of `K ^ ι` that spans `K ^ ι` need not
come from a lattice in `F ^ ι`.  It does as soon as some invertible matrix `h` moves `M` into the
vectors whose coordinates are fractions of elements of `A`; we say that `M` descends.

## Main results

* `Matrix.trace_mem_range_of_lattice_of_descent`: if `A` is integrally closed and the finitely
  generated spanning submodule `M` descends, the trace of every matrix that maps `M` into itself
  lies in `A`.  (After conjugating with `h` the matrix has entries in `F` and preserves a lattice
  of `F ^ ι`, where `LinearMap.trace_mem_range_of_lattice` applies.)
* `Submodule.linearIndependent_of_pairing`: a criterion for families in `M` that are linearly
  independent over `A` to stay so over `K`: there are `K`-linear functionals with values in `A`
  on `M` and endomorphisms preserving `M` that together separate the points of `M`.
* `Submodule.exists_descent_matrix`: if families in `M` that are independent over `A` are
  independent over `K`, then `M` descends: the coordinates in a basis of `K ^ ι` taken from `M`
  are fractions.
-/

namespace Matrix

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **Traces on a lattice that descends.**  Let `A` be an integrally closed domain inside a field
`K` and let `M` be a finitely generated `A`-submodule of `K ^ ι` that spans it over `K`.  Suppose
an invertible matrix `h` sends every element of `M` to a vector all of whose coordinates are
quotients of elements of `A`.  Then the trace of a matrix that maps `M` into itself lies in `A`,
although `K` may be bigger than the fraction field of `A`. -/
theorem trace_mem_range_of_lattice_of_descent [IsIntegrallyClosed A]
    (hinj : Function.Injective (algebraMap A K)) (M : Submodule A (ι → K)) (hfg : M.FG)
    (hspan : Submodule.span K (M : Set (ι → K)) = ⊤) (h h' : Matrix ι ι K) (hh : h' * h = 1)
    (hdesc : ∀ m ∈ M, ∀ i, ∃ a b : A, b ≠ 0 ∧ h.mulVec m i = algebraMap A K a / algebraMap A K b)
    (T : Matrix ι ι K) (hT : ∀ m ∈ M, T.mulVec m ∈ M) : T.trace ∈ (algebraMap A K).range := by
  classical
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr hinj
  let _ : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
  have : IsScalarTower A (FractionRing A) K := FractionRing.isScalarTower_liftAlgebra A K
  have hh2 : h * h' = 1 := _root_.mul_eq_one_comm.mp hh
  -- the coordinatewise inclusion of `F ^ ι` into `K ^ ι`, `F` the fraction field of `A`
  let Φ : (ι → FractionRing A) →ₗ[FractionRing A] (ι → K) :=
    (Algebra.linearMap (FractionRing A) K).compLeft ι
  have hΦ : ∀ c i, Φ c i = algebraMap (FractionRing A) K (c i) := fun c i => rfl
  have hΦinj : Function.Injective Φ := by
    intro c c' hcc
    funext i
    exact (algebraMap (FractionRing A) K).injective (by rw [← hΦ, ← hΦ, hcc])
  -- the image of the lattice has coordinates in `F`
  have hrange : ∀ m ∈ M, ∃ c, Φ c = h.mulVec m := by
    intro m hm
    choose a b hb hab using hdesc m hm
    refine ⟨fun i => algebraMap A (FractionRing A) (a i) / algebraMap A (FractionRing A) (b i),
      funext fun i => ?_⟩
    rw [hΦ, hab i, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  let M' : Submodule A (ι → K) := M.map (h.mulVecLin.restrictScalars A)
  let M₀ : Submodule A (ι → FractionRing A) := M'.comap (Φ.restrictScalars A)
  have hM₀ : ∀ c, c ∈ M₀ ↔ ∃ m ∈ M, h.mulVec m = Φ c := fun c => Iff.rfl
  have hM₀fg : M₀.FG := by
    refine Submodule.fg_of_fg_map_injective (Φ.restrictScalars A) hΦinj ?_
    have : M₀.map (Φ.restrictScalars A) = M' := by
      refine Submodule.map_comap_eq_of_le ?_
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨c, hc⟩ := hrange m hm
      exact ⟨c, hc⟩
    rw [this]
    exact hfg.map _
  -- the lattice `M₀` spans `F ^ ι`
  have hM₀span : Submodule.span (FractionRing A) (M₀ : Set (ι → FractionRing A)) = ⊤ := by
    by_contra hne
    obtain ⟨l, hl0, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    apply hl0
    let L : (ι → K) →ₗ[K] K :=
      ∑ i, algebraMap (FractionRing A) K (l (Pi.single i 1)) • LinearMap.proj i
    have hL : ∀ c, L (Φ c) = algebraMap (FractionRing A) K (l c) := by
      intro c
      have h1 : l c = ∑ i, c i * l (Pi.single i 1) := by
        conv_lhs => rw [pi_eq_sum_univ' c]
        simp [map_sum]
      rw [h1, map_sum]
      simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, hΦ,
        smul_eq_mul, map_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hLM : ∀ m ∈ M, (L ∘ₗ h.mulVecLin) m = 0 := by
      intro m hm
      obtain ⟨c, hc⟩ := hrange m hm
      have hcM : c ∈ M₀ := (hM₀ c).mpr ⟨m, hm, hc.symm⟩
      have hlc : l c = 0 := hl (Submodule.subset_span hcM)
      rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, ← hc, hL, hlc, map_zero]
    have hLh : L ∘ₗ h.mulVecLin = 0 := by
      apply LinearMap.ext_on_range (v := fun x : M => (x : ι → K))
      · show Submodule.span K (Set.range (Subtype.val : M → ι → K)) = ⊤
        rw [Subtype.range_coe]; exact hspan
      · intro x
        rw [hLM x x.2, LinearMap.zero_apply]
    have hL0 : L = 0 := by
      refine LinearMap.ext fun x => ?_
      have := congrArg (fun f : (ι → K) →ₗ[K] K => f (h'.mulVec x)) hLh
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hh2,
        Matrix.one_mulVec, LinearMap.zero_apply] at this
      simpa using this
    have hli : ∀ i, l (Pi.single i 1) = 0 := by
      intro i
      have := hL (Pi.single i 1)
      rw [hL0, LinearMap.zero_apply] at this
      exact (algebraMap (FractionRing A) K).injective (this.symm.trans (map_zero _).symm)
    refine LinearMap.ext fun c => ?_
    have h1 : l c = ∑ i, c i * l (Pi.single i 1) := by
      conv_lhs => rw [pi_eq_sum_univ' c]
      simp [map_sum]
    rw [h1]
    simp [hli]
  -- the conjugate `h * T * h'` preserves the image of the lattice
  have hconj : ∀ m, (h * T * h').mulVec (h.mulVec m) = h.mulVec (T.mulVec m) := by
    intro m
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hh, Matrix.mul_one, Matrix.mulVec_mulVec]
  -- and maps vectors with coordinates in `F` to such vectors
  have hcoord : ∀ c, ∃ c', Φ c' = (h * T * h').mulVec (Φ c) := by
    have hle : Submodule.span (FractionRing A) (M₀ : Set (ι → FractionRing A)) ≤
        (LinearMap.range Φ).comap
          (((h * T * h').mulVecLin.restrictScalars (FractionRing A)) ∘ₗ Φ) := by
      rw [Submodule.span_le]
      intro c hc
      obtain ⟨m, hm, hmc⟩ := (hM₀ c).mp hc
      obtain ⟨c', hc'⟩ := hrange (T.mulVec m) (hT m hm)
      refine ⟨c', ?_⟩
      rw [hc', LinearMap.comp_apply, LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply,
        ← hmc, hconj]
    intro c
    have := hle (hM₀span ▸ Submodule.mem_top (x := c))
    exact this
  choose col hcol using fun j : ι => hcoord (Pi.single j 1)
  let T₀ : Matrix ι ι (FractionRing A) := Matrix.of fun i j => col j i
  have hT₀ : T₀.map (algebraMap (FractionRing A) K) = h * T * h' := by
    ext i j
    have h1 := congrFun (hcol j) i
    have h2 : Φ (Pi.single j 1) = Pi.single j 1 := by
      funext i'
      rw [hΦ]
      by_cases hij : i' = j
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
    rw [h2, Matrix.mulVec_single_one, hΦ] at h1
    simpa [T₀] using h1
  have hT₀M : ∀ c ∈ M₀, (Matrix.toLin' T₀) c ∈ M₀ := by
    intro c hc
    obtain ⟨m, hm, hmc⟩ := (hM₀ c).mp hc
    refine (hM₀ _).mpr ⟨T.mulVec m, hT m hm, ?_⟩
    rw [← hconj, hmc, ← hT₀]
    funext i
    rw [hΦ, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl
  obtain ⟨a, ha⟩ := LinearMap.trace_mem_range_of_lattice M₀ hM₀fg hM₀span (Matrix.toLin' T₀) hT₀M
  rw [Matrix.trace_toLin'_eq] at ha
  refine ⟨a, ?_⟩
  have h3 : T.trace = (h * T * h').trace := by
    rw [Matrix.trace_mul_cycle, hh, Matrix.one_mul]
  rw [h3, ← hT₀, IsScalarTower.algebraMap_apply A (FractionRing A) K, ha]
  simp [Matrix.trace, map_sum]

end Matrix

namespace Submodule

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]

/-- **Independence over the big field from a separating pairing.**  Let `M` be an `A`-submodule
of a `K`-vector space, `A` a domain inside the field `K`.  Suppose a family `φ` of `K`-linear
functionals takes values in `A` on `M`, a set `U` of `K`-linear endomorphisms maps `M` into
itself, and every nonzero `z` of `M` has `φ a (u z) ≠ 0` for some `a` and some `u` in `U`.  Then
a family of elements of `M` that is linearly independent over `A` is linearly independent over
`K`. -/
theorem linearIndependent_of_pairing (hinj : Function.Injective (algebraMap A K)) {V : Type*}
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V] (M : Submodule A V)
    {α : Type*} (φ : α → V →ₗ[K] K) (hφ : ∀ a, ∀ z ∈ M, φ a z ∈ (algebraMap A K).range)
    (U : Set (V →ₗ[K] V)) (hU : ∀ u ∈ U, ∀ z ∈ M, u z ∈ M)
    (hnd : ∀ z ∈ M, z ≠ 0 → ∃ a, ∃ u ∈ U, φ a (u z) ≠ 0) {J : Type*} (y : J → V)
    (hy : ∀ j, y j ∈ M) (hli : LinearIndependent A y) : LinearIndependent K y := by
  classical
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr hinj
  let _ : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
  have : IsScalarTower A (FractionRing A) K := FractionRing.isScalarTower_liftAlgebra A K
  rw [linearIndependent_iff']
  intro s g hg j hj
  -- it suffices to see that every functional over the fraction field kills `g j`
  rw [← Module.forall_dual_apply_eq_zero_iff (FractionRing A) (g j)]
  intro lam
  -- clear the denominators of the finitely many values `lam (g i)`
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) s
    (fun i => lam (g i))
  choose! n hn using hd
  have hz : ∑ i ∈ s, n i • y i ∈ M := M.sum_mem fun i _ => M.smul_mem _ (hy i)
  have hzero : ∑ i ∈ s, n i • y i = 0 := by
    by_contra hne
    obtain ⟨a, u, hu, hau⟩ := hnd _ hz hne
    apply hau
    choose m hm using fun i => hφ a (u (y i)) (hU u hu (y i) (hy i))
    have h1 : φ a (u (∑ i ∈ s, n i • y i)) = algebraMap A K (∑ i ∈ s, n i * m i) := by
      simp only [map_sum, LinearMap.map_smul_of_tower, ← hm, Algebra.smul_def, map_mul]
    have h2 : ∑ i ∈ s, g i * algebraMap A K (m i) = 0 := by
      have := congrArg (fun v => φ a (u v)) hg
      simpa only [map_sum, map_smul, smul_eq_mul, hm, map_zero] using this
    have h3 : ∑ i ∈ s, m i • lam (g i) = 0 := by
      have := congrArg lam h2
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, ← Algebra.smul_def, LinearMap.map_smul_of_tower]
    have h4 : algebraMap A (FractionRing A) (∑ i ∈ s, n i * m i) = 0 := by
      have := congrArg (fun x => (d : A) • x) h3
      simp only [Finset.smul_sum, smul_zero] at this
      rw [← this, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_mul, hn i hi, smul_comm, Algebra.smul_def (m i), mul_comm]
    rw [h1, (IsFractionRing.injective A (FractionRing A)) (h4.trans (map_zero _).symm), map_zero]
  have hn0 := linearIndependent_iff'.mp hli s n hzero j hj
  have := hn j hj
  rw [hn0, map_zero, Algebra.smul_def] at this
  rcases mul_eq_zero.mp this.symm with h | h
  · exact absurd ((IsFractionRing.injective A (FractionRing A)) (h.trans (map_zero _).symm))
      (nonZeroDivisors.ne_zero d.2)
  · exact h

omit [IsDomain A] in
/-- **A lattice whose independent families stay independent descends.**  Let `M` be an
`A`-submodule of `K ^ ι` spanning it over `K`, and suppose every finite family of elements of `M`
that is linearly independent over `A` is linearly independent over `K`.  Then there is an
invertible matrix `h` (with inverse `h'`) that sends every element of `M` to a vector whose
coordinates are quotients of elements of `A`: take for `h` the passage to the coordinates of a
basis of `K ^ ι` chosen inside `M`. -/
theorem exists_descent_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hinj : Function.Injective (algebraMap A K)) (M : Submodule A (ι → K))
    (hspan : Submodule.span K (M : Set (ι → K)) = ⊤)
    (hdesc : ∀ (r : ℕ) (y : Fin r → ι → K), (∀ j, y j ∈ M) → LinearIndependent A y →
      LinearIndependent K y) :
    ∃ h h' : Matrix ι ι K, h' * h = 1 ∧ h * h' = 1 ∧ ∀ m ∈ M, ∀ i, ∃ a b : A, b ≠ 0 ∧
      h.mulVec m i = algebraMap A K a / algebraMap A K b := by
  classical
  -- a basis of `ι → K` made of elements of `M`, indexed by `ι`
  obtain ⟨b, hbM, hbspan, hbli⟩ := exists_linearIndependent K (M : Set (ι → K))
  have hbtop : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → ι → K)) := by
    rw [Subtype.range_coe, hbspan, hspan]
  let bb0 : Module.Basis b K (ι → K) := Module.Basis.mk hbli hbtop
  let e : b ≃ ι := bb0.indexEquiv (Pi.basisFun K ι)
  let bb : Module.Basis ι K (ι → K) := bb0.reindex e
  have hbbM : ∀ i, bb i ∈ M := by
    intro i
    have : bb i = ((e.symm i : b) : ι → K) := by
      simp [bb, bb0]
    rw [this]
    exact hbM (e.symm i).2
  refine ⟨bb.toMatrix (Pi.basisFun K ι), (Pi.basisFun K ι).toMatrix bb, ?_, ?_, ?_⟩
  · exact Module.Basis.toMatrix_mul_toMatrix_flip _ _
  · exact Module.Basis.toMatrix_mul_toMatrix_flip _ _
  · intro m hm i
    have hrepr : (bb.toMatrix (Pi.basisFun K ι)).mulVec m i = bb.repr m i := by
      have h1 := Module.Basis.toMatrix_mulVec_repr (Pi.basisFun K ι) bb m
      have h2 : ((Pi.basisFun K ι).repr m : ι → K) = m := funext fun j => by simp
      rw [h2] at h1
      exact congrFun h1 i
    rw [hrepr]
    -- the basis together with `m` is a dependent family of elements of `M`
    let N := Fintype.card ι
    let eN : ι ≃ Fin N := Fintype.equivFin ι
    let y : Fin (N + 1) → ι → K := Fin.cons m fun l => bb (eN.symm l)
    have hyM : ∀ j, y j ∈ M := by
      intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · simpa [y] using hm
      · simpa [y] using hbbM (eN.symm l)
    have hnot : ¬ LinearIndependent K y := by
      intro hli
      have := hli.fintype_card_le_finrank
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
      omega
    have hnotA : ¬ LinearIndependent A y := fun hli => hnot (hdesc _ y hyM hli)
    obtain ⟨g, hg, hg0⟩ := Fintype.not_linearIndependent_iff.mp hnotA
    rw [Fin.sum_univ_succ] at hg
    simp only [y, Fin.cons_zero, Fin.cons_succ] at hg
    -- read the relation in the coordinates of the basis
    have key : ∀ j, algebraMap A K (g 0) * bb.repr m j + algebraMap A K (g (eN j).succ) = 0 := by
      intro j
      have hg' : algebraMap A K (g 0) • m +
          ∑ x, algebraMap A K (g x.succ) • bb (eN.symm x) = 0 := by
        simpa only [algebraMap_smul] using hg
      have h1 := congrArg (fun v => bb.repr v j) hg'
      simp only [map_add, map_sum, map_smul, map_zero, Finsupp.coe_add, Pi.add_apply,
        Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero, Pi.zero_apply,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Module.Basis.repr_self, Finsupp.single_apply] at h1
      rw [Finset.sum_eq_single (eN j)] at h1
      · simpa using h1
      · intro l _ hl
        rw [if_neg, mul_zero]
        intro h
        exact hl (by rw [← h, Equiv.apply_symm_apply])
      · intro h
        exact absurd (Finset.mem_univ _) h
    by_cases h0 : g 0 = 0
    · exfalso
      obtain ⟨j, hj⟩ := hg0
      apply hj
      refine Fin.cases h0 (fun l => ?_) j
      have := key (eN.symm l)
      rw [h0, map_zero, zero_mul, zero_add, Equiv.apply_symm_apply] at this
      exact hinj (this.trans (map_zero _).symm)
    · refine ⟨-g (eN i).succ, g 0, h0, ?_⟩
      have hne : algebraMap A K (g 0) ≠ 0 := fun h => h0 (hinj (h.trans (map_zero _).symm))
      rw [eq_div_iff hne, map_neg, eq_neg_iff_add_eq_zero, mul_comm]
      exact key i

end Submodule
