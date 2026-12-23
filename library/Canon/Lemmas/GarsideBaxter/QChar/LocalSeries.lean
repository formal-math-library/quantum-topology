/-
Local composition series in category O of a Borel algebra.
-/
import Canon.Lemmas.GarsideBaxter.Borel.Triangular
import Canon.Lemmas.GarsideBaxter.QChar.LWeight
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Order.RelSeries

/-!
# Local composition series

An object of category `O` can have infinite length.  For a weight `ω` it has a finite chain of
submodules each step of which is a simple module of highest ℓ-weight or has no weight `≥ ω`.

A vector that the `e_i` kill and on which the `φ^+_{i,m}` act by scalars spans the whole space of
its weight in the module that it generates, so it gives a simple subquotient.

## Main statements

* `GarsideBaxter.QChar.exists_common_eigenvector_mod`
* `GarsideBaxter.QChar.exists_smul_sub_mem`
* `GarsideBaxter.QChar.exists_simpleStep`
* `GarsideBaxter.QChar.exists_localSeries`
-/

open QuantumGroup QuantumGroup.QuantumAffine.Borel
open QuantumGroup.QuantumAffine (borel phi toLoop)
open GarsideBaxter.Borel

namespace GarsideBaxter.QChar

/-- Commuting operators have a common eigenvector modulo a common invariant subspace. -/
theorem exists_common_eigenvector_mod {ι E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : ι → Module.End ℂ E) {A B : Submodule ℂ E} [Module.Finite ℂ A] (hAB : ¬ A ≤ B)
    (hA : ∀ t, ∀ v ∈ A, f t v ∈ A) (hB : ∀ t, ∀ v ∈ B, f t v ∈ B)
    (hcomm : ∀ s t v, f s (f t v) = f t (f s v)) :
    ∃ v ∈ A, v ∉ B ∧ ∃ χ : ι → ℂ, ∀ t, f t v - χ t • v ∈ B := by
  classical
  let Good : ℕ → Prop := fun n => ∃ D : Submodule ℂ E, D ≤ A ∧ ¬ D ≤ B ∧
    (∀ t, ∀ v ∈ D, f t v ∈ D) ∧ Module.finrank ℂ D = n
  have hex : ∃ n, Good n := ⟨_, A, le_rfl, hAB, hA, rfl⟩
  obtain ⟨D, hDA, hDB, hD, hrank⟩ := Nat.find_spec hex
  have : Module.Finite ℂ D := Submodule.finiteDimensional_of_le hDA
  obtain ⟨v, hv, hvB⟩ := SetLike.not_le_iff_exists.1 hDB
  refine ⟨v, hDA hv, hvB, ?_⟩
  suffices h : ∀ t, ∃ c : ℂ, f t v - c • v ∈ B from
    ⟨fun t => (h t).choose, fun t => (h t).choose_spec⟩
  intro t
  -- an eigenvalue of `f t` on `D` modulo `B`
  set N : Submodule ℂ D := B.comap D.subtype
  let g : Module.End ℂ (D ⧸ N) :=
    N.mapQ N ((f t).restrict (hD t)) fun x hx =>
      Submodule.mem_comap.2 (hB t x.1 (Submodule.mem_comap.1 hx))
  have : Nontrivial (D ⧸ N) :=
    Submodule.Quotient.nontrivial_iff.2 fun h =>
      hvB (show (⟨v, hv⟩ : D) ∈ N from h ▸ Submodule.mem_top)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue g
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  obtain ⟨⟨u, hu⟩, rfl⟩ := N.mkQ_surjective w
  refine ⟨c, ?_⟩
  let K : Submodule ℂ E := D ⊓ B.comap (f t - c • 1)
  have hK : ∀ s, ∀ x ∈ K, f s x ∈ K := fun s x hx => by
    refine ⟨hD s x hx.1, ?_⟩
    have := hB s _ hx.2
    simpa [hcomm s t] using this
  have hKB : ¬ K ≤ B := fun hle => by
    refine hw.2 ((Submodule.Quotient.mk_eq_zero N).2 (hle ⟨hu, ?_⟩))
    have h := Module.End.mem_eigenspace_iff.1 hw.1
    simp only [g, Submodule.mkQ_apply, Submodule.mapQ_apply] at h
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at h
    simpa [N] using h
  have hKD : K = D := Submodule.eq_of_le_of_finrank_le inf_le_left
    (hrank ▸ Nat.find_min' hex ⟨K, inf_le_left.trans hDA, hKB, hK, rfl⟩)
  have hvK : v ∈ K := by rw [hKD]; exact hv
  simpa [K] using hvK.2

section Series

variable {α : Type*} [Preorder α] (G : α → α → Prop)

/-- A single good step is a chain of good steps. -/
theorem exists_series_pair {a b : α} (hab : a < b) (h : G a b) :
    ∃ s : LTSeries α, s.head = a ∧ s.last = b ∧ ∀ r : Fin s.length, G (s r.castSucc) (s r.succ) :=
  ⟨⟨1, ![a, b], fun r => by obtain rfl : r = 0 := Fin.fin_one_eq_zero r; exact hab⟩, rfl, rfl,
    fun r => by obtain rfl : r = 0 := Fin.fin_one_eq_zero r; exact h⟩

/-- Chains of good steps compose. -/
theorem exists_series_trans {a b c : α} :
    (∃ s : LTSeries α, s.head = a ∧ s.last = b ∧ ∀ r : Fin s.length, G (s r.castSucc) (s r.succ)) →
    (∃ s : LTSeries α, s.head = b ∧ s.last = c ∧ ∀ r : Fin s.length, G (s r.castSucc) (s r.succ)) →
    ∃ s : LTSeries α,
      s.head = a ∧ s.last = c ∧ ∀ r : Fin s.length, G (s r.castSucc) (s r.succ) := by
  rintro ⟨s, hsa, hsb, hs⟩ ⟨t, htb, htc, ht⟩
  have hc : s.last = t.head := hsb.trans htb.symm
  refine ⟨RelSeries.smash s t hc, (RelSeries.head_smash hc).trans hsa,
    (RelSeries.last_smash hc).trans htc, ?_⟩
  refine Fin.addCases (fun r => ?_) fun r => ?_
  · exact (congrArg₂ G (RelSeries.smash_castAdd hc r) (RelSeries.smash_succ_castAdd hc r)).mpr
      (hs r)
  · exact (congrArg₂ G (RelSeries.smash_natAdd hc r) (RelSeries.smash_succ_natAdd hc r)).mpr
      (ht r)

end Series

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

/-- The step from `N` to `P` is a simple module of highest ℓ-weight or has no weight `≥ ω`. -/
def GoodStep (ω : I → ℂˣ) (N P : Submodule (borel C q) V) : Prop :=
  (∃ Ψ, IsSimpleOfLWeight C q (↥P ⧸ N.submoduleOf P) Ψ) ∨
    ∀ ν, Below C q ω ν → weightSpace C q (↥P ⧸ N.submoduleOf P) ν = ⊥

/-- The orbit of a vector that the `e_i` kill and on which the `φ^+` act by scalars is its line up
to weights strictly below. -/
theorem exists_smul_sub_mem_strictBelow (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {ω : I → ℂˣ} {v : V} (hv : v ∈ weightSpace C q V ω)
    (he : ∀ i, e C q i • v = 0) (hval : ∀ i n, ∃ c : ℂ, phiPlus C q V i n v = c • v)
    (b : borel C q) : ∃ c : ℂ, b • v - c • v ∈ strictBelow C q V ω := by
  obtain ⟨g, hg, hbg⟩ := exists_act_eq_act_loweringPart hC hind hq
    (fun i => (xPlus_zero_apply i v).trans (he i)) hval b.2
  rw [act_coe, Algebra.lsmul_apply] at hbg
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (act_loweringPart_mem_sup hC hind hq hv hg)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  exact ⟨c, by rwa [hbg, ← hxy, add_sub_cancel_left]⟩

/-- The same for a vector with these properties modulo a submodule. -/
theorem exists_smul_sub_mem (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (hV : (⨆ ω, weightSpace C q V ω) = ⊤)
    {N : Submodule (borel C q) V} {ω : I → ℂˣ} {v : V} {Ψ : I → PowerSeries ℂ}
    (hv : v ∈ weightSpace C q V ω) (he : ∀ i, e C q i • v ∈ N)
    (hΨ : ∀ i m, phiPlus C q V i m v - PowerSeries.coeff m (Ψ i) • v ∈ N) (b : borel C q) :
    ∃ c : ℂ, b • v - c • v ∈
      N.restrictScalars ℂ ⊔ ⨆ (ν) (_ : ν ≠ ω), weightSpace C q V ν := by
  obtain ⟨c, hc⟩ := exists_smul_sub_mem_strictBelow hC hind hq
    (apply_mem_weightSpace N.mkQ hv)
    (fun i => by rw [← map_smul]; exact (Submodule.Quotient.mk_eq_zero N).2 (he i))
    (fun i n => ⟨PowerSeries.coeff n (Ψ i), by
      have h := (Submodule.Quotient.eq N).2 (hΨ i n)
      have hφ : toLoop C q (phi C q 1 i n) ∈ borel C q := phi_mem_borel hC hind hq i n
      rw [phiPlus, act_apply hφ] at h ⊢
      rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul N,
        ← Submodule.Quotient.mk_smul N (PowerSeries.coeff n (Ψ i)), h]⟩) b
  have hle : strictBelow C q (V ⧸ N) ω ≤ (strictBelow C q V ω).map (N.mkQ.restrictScalars ℂ) := by
    refine iSup₂_le fun n hn => ?_
    rw [← map_weightSpace_of_surjective hV (f := N.mkQ) (Submodule.mkQ_surjective N)]
    exact Submodule.map_mono (weightSpace_le_strictBelow ω hn)
  obtain ⟨y, hy, hyc⟩ := hle hc
  refine ⟨c, ?_⟩
  rw [← sub_add_cancel (b • v - c • v) y]
  refine add_mem (Submodule.mem_sup_left ((Submodule.Quotient.eq N).1 ?_))
    (Submodule.mem_sup_right ?_)
  · rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]
    exact hyc.symm
  · refine (iSup₂_le fun n hn => ?_ : strictBelow C q V ω ≤ _) hy
    refine le_iSup₂_of_le (ω * rootWeight C q (-fun i => (n i : ℤ))) (fun h => hn ?_) le_rfl
    have h0 := mul_eq_left.1 h
    rw [← rootWeight_zero (C := C) (q := q)] at h0
    funext i
    simpa using congrFun (rootWeight_injective hC hq h0) i

variable (hphi : ∀ (i : I) (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q)
include hphi

/-- A submodule is stable under the `φ^+_{i,m}`. -/
theorem phiPlus_mem (N : Submodule (borel C q) V) (i : I) (m : ℕ) {v : V} (hv : v ∈ N) :
    phiPlus C q V i m v ∈ N := by
  rw [phiPlus, act_apply (hphi i m)]
  exact N.smul_mem _ hv

/-- **Simple steps.** A vector of weight `lam` of `P` outside `N` that is killed by the `e_i` and
an eigenvector of the `φ^+` modulo `N` gives `N ≤ N' < U ≤ P` with `U ⧸ N'` simple of highest
ℓ-weight, the vector lying in `U` outside `N'`. -/
theorem exists_simpleStep (hV : (⨆ ω, weightSpace C q V ω) = ⊤) {N P : Submodule (borel C q) V}
    (hNP : N ≤ P) {lam : I → ℂˣ} {v : V} (hvP : v ∈ P) (hvN : v ∉ N)
    (hv : v ∈ weightSpace C q V lam) (he : ∀ i, e C q i • v ∈ N) {Ψ : I → PowerSeries ℂ}
    (hΨ : ∀ i m, phiPlus C q V i m v - PowerSeries.coeff m (Ψ i) • v ∈ N)
    (hline : ∀ b : borel C q, ∃ c : ℂ, b • v - c • v ∈
      N.restrictScalars ℂ ⊔ ⨆ (ν) (_ : ν ≠ lam), weightSpace C q V ν) :
    ∃ N' U : Submodule (borel C q) V, N ≤ N' ∧ N' < U ∧ U ≤ P ∧ v ∈ U ∧ v ∉ N' ∧
      IsSimpleOfLWeight C q (↥U ⧸ N'.submoduleOf U) Ψ := by
  classical
  set R : Submodule ℂ V := N.restrictScalars ℂ ⊔ ⨆ (ν) (_ : ν ≠ lam), weightSpace C q V ν with hR
  have hNR : N.restrictScalars ℂ ≤ R := le_sup_left
  have hRlam : ∀ x ∈ R, x ∈ weightSpace C q V lam → x ∈ N := by
    intro x hx hxlam
    obtain ⟨n, hn, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ y).1 hy
    let u : (I → ℂˣ) → V := fun ν =>
      (if ν = lam then n + (f.sum fun _ x => x) else 0) - if ν ∈ f.support then f ν else 0
    have hf' : ∀ ν, f ν ∈ weightSpace C q V ν := fun ν => by
      by_cases h : ν = lam
      · have := hf ν
        rw [iSup_neg (not_not.2 h), Submodule.mem_bot] at this
        rw [this]
        exact Submodule.zero_mem _
      · simpa [h] using hf ν
    have hu : ∀ ν ∈ insert lam f.support, u ν ∈ weightSpace C q V ν := fun ν _ => by
      refine Submodule.sub_mem _ ?_ ?_
      · split_ifs with h
        exacts [h ▸ hxlam, Submodule.zero_mem _]
      · split_ifs
        exacts [hf' ν, Submodule.zero_mem _]
    have hsum : ∑ ν ∈ insert lam f.support, u ν ∈ N := by
      simp only [u, Finsupp.sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_insert_self, if_true, Finset.sum_ite_mem,
        Finset.inter_eq_right.2 (Finset.subset_insert lam f.support), add_sub_cancel_right]
      exact hn
    have h := mem_of_sum_mem N _ u hu hsum lam (Finset.mem_insert_self _ _)
    have hflam : f lam = 0 := by simpa using hf lam
    simpa [u, hflam] using h
  set U : Submodule (borel C q) V := N ⊔ Submodule.span (borel C q) {v} with hUdef
  have hvU : v ∈ U := Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
  let N' : Submodule (borel C q) V :=
    { carrier := {x | x ∈ U ∧ ∀ b : borel C q, b • x ∈ R}
      add_mem' := fun hx hy => ⟨U.add_mem hx.1 hy.1, fun b => by
        rw [smul_add]; exact R.add_mem (hx.2 b) (hy.2 b)⟩
      zero_mem' := ⟨U.zero_mem, fun b => by rw [smul_zero]; exact R.zero_mem⟩
      smul_mem' := fun a x hx => ⟨U.smul_mem a hx.1, fun b => by rw [smul_smul]; exact hx.2 _⟩ }
  have hNN' : N ≤ N' := fun x hx =>
    ⟨Submodule.mem_sup_left hx, fun b => hNR (N.smul_mem b hx)⟩
  have hvN' : v ∉ N' := fun h => hvN (hRlam v (by simpa using h.2 1) hv)
  have hN'U : N' < U := lt_of_le_of_ne (fun x hx => hx.1) fun h => hvN' (by rw [h]; exact hvU)
  refine ⟨N', U, hNN', hN'U, sup_le hNP ((Submodule.span_singleton_le_iff_mem _ _).2 hvP),
    hvU, hvN', ?_, GarsideBaxter.Borel.isHighestLWeight_of_generator
      (v := (N'.submoduleOf U).mkQ ⟨v, hvU⟩) ?_ ?_ (fun i => ?_) fun i m => ⟨hphi i m, ?_⟩⟩
  · refine (covBy_iff_quot_is_simple hN'U.le).1 ⟨hN'U, fun M hN'M hMU => ?_⟩
    obtain ⟨x, hxM, hxN'⟩ := SetLike.exists_of_lt hN'M
    obtain ⟨b, hb⟩ : ∃ b : borel C q, b • x ∉ R := by
      by_contra h
      push Not at h
      exact hxN' ⟨hMU.le hxM, h⟩
    -- the component of weight `lam` of `b • x` lies in `M` and is `v` modulo `N`
    obtain ⟨n, hn, y, hy, hx⟩ := Submodule.mem_sup.1 (hMU.le (M.smul_mem b hxM))
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨c, hc⟩ := hline a
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul, sub_zero] at hc
      exact hb (hx ▸ R.add_mem (hNR hn) hc)
    obtain ⟨s, w, hw, hws⟩ := exists_sum_eq hV (b • x)
    let u : (I → ℂˣ) → V := fun ν => if ν ∈ s then w ν else 0
    have hsum : ∑ ν ∈ insert lam s, u ν = b • x := by
      simp [u, Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.subset_insert lam s), hws]
    have hu : ∀ ν ∈ insert lam s, u ν ∈ weightSpace C q V ν := fun ν _ => by
      dsimp only [u]
      split_ifs with h
      exacts [hw ν h, Submodule.zero_mem _]
    have hmem := mem_of_sum_mem M _ u hu (hsum ▸ M.smul_mem b hxM)
    have hcomp : u lam - c • v ∈ R := by
      have hrest : ∑ ν ∈ (insert lam s).erase lam, u ν ∈ R := Submodule.sum_mem _ fun ν hν =>
        Submodule.mem_sup_right <| Submodule.mem_iSup_of_mem ν <|
          Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hν)
            (hu ν (Finset.mem_of_mem_erase hν))
      rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self lam s), ← hx] at hsum
      have : u lam - c • v =
          n + (a • v - c • v) - ∑ ν ∈ (insert lam s).erase lam, u ν := by
        rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, hsum]
        abel
      rw [this]
      exact R.sub_mem (R.add_mem (hNR hn) hc) hrest
    have hcv : c • v ∈ M := by
      have h := hN'M.le (hNN' (hRlam _ hcomp (Submodule.sub_mem _
        (hu lam (Finset.mem_insert_self _ _)) (Submodule.smul_mem _ c hv))))
      exact (M.sub_mem_iff_right (hmem lam (Finset.mem_insert_self _ _))).1 h
    refine hMU.not_ge (sup_le (fun z hz => hN'M.le (hNN' hz))
      ((Submodule.span_singleton_le_iff_mem _ _).2 ?_))
    simpa [smul_smul, inv_mul_cancel₀ hc0] using M.smul_of_tower_mem c⁻¹ hcv
  · exact fun h => hvN' ((Submodule.Quotient.mk_eq_zero (N'.submoduleOf U)).1 h)
  · refine eq_top_iff.2 fun w _ => ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := (N'.submoduleOf U).mkQ_surjective w
    obtain ⟨n, hn, y, hy, rfl⟩ := Submodule.mem_sup.1 (hUdef ▸ hx)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [Submodule.mem_span_singleton]
    refine ⟨a, ?_⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    change a • v - (n + a • v) ∈ N'
    simpa using hNN' hn
  · rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero (N'.submoduleOf U)).2 (hNN' (he i))
  · have h := hNN' (hΨ i m)
    rw [phiPlus, act_apply (hphi i m)] at h
    rw [← map_smul, ← LinearMap.map_smul_of_tower, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq]
    exact h

omit hphi in
/-- **Local composition series.** Between two submodules of an object of category `O` lies a
finite chain of submodules whose steps are simple of highest ℓ-weight or have no weight `≥ ω`. -/
theorem exists_localSeries (hfin : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (hV : IsCategoryO C q V)
    (ω : I → ℂˣ) {N P : Submodule (borel C q) V} (hNP : N ≤ P) :
    ∃ s : LTSeries (Submodule (borel C q) V), s.head = N ∧ s.last = P ∧
      ∀ r : Fin s.length, GoodStep ω (s r.castSucc) (s r.succ) := by
  classical
  have hphi : ∀ (i : I) (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q :=
    fun i m => phi_mem_borel hfin hind hq i m
  set A := (finite_setOf_below hfin hq hV ω).toFinset
  let d : Submodule (borel C q) V → ℕ := fun M =>
    ∑ ν ∈ A, Module.finrank ℂ ↥(weightSpace C q V ν ⊓ M.restrictScalars ℂ)
  have hfinite : ∀ (ν) (M : Submodule (borel C q) V),
      Module.Finite ℂ ↥(weightSpace C q V ν ⊓ M.restrictScalars ℂ) := fun ν M => by
    have := hV.2.1 ν
    exact Submodule.finiteDimensional_of_le inf_le_left
  have hmono : Monotone d := fun M M' h => Finset.sum_le_sum fun ν _ => by
    have := hfinite ν M'
    exact Submodule.finrank_mono (inf_le_inf_left _ h)
  have hstrict : ∀ {M M' : Submodule (borel C q) V}, M ≤ M' → ∀ ν ∈ A, ∀ v ∈ weightSpace C q V ν,
      v ∈ M' → v ∉ M → d M < d M' := by
    intro M M' h ν hν v hv hvM' hvM
    have := hfinite ν M'
    refine Finset.sum_lt_sum (fun μ _ => ?_) ⟨ν, hν, Submodule.finrank_lt_finrank_of_lt ?_⟩
    · have := hfinite μ M'
      exact Submodule.finrank_mono (inf_le_inf_left _ h)
    · refine lt_of_le_of_ne (inf_le_inf_left _ h) fun heq => hvM ?_
      exact (heq.symm.le ⟨hv, hvM'⟩ : v ∈ weightSpace C q V ν ⊓ M.restrictScalars ℂ).2
  induction hn : d P - d N using Nat.strong_induction_on generalizing N P with
  | _ n ih =>
    by_cases hall : ∀ ν ∈ A, ∀ v ∈ P, v ∈ weightSpace C q V ν → v ∈ N
    · have hgood : ∀ ν, Below C q ω ν → weightSpace C q (↥P ⧸ N.submoduleOf P) ν = ⊥ := by
        intro ν hν
        rw [weightSpace_subquotient_eq_bot_iff hV.1]
        intro v hvP hv
        by_cases hne : weightSpace C q V ν = ⊥
        · rw [hne, Submodule.mem_bot] at hv
          exact hv ▸ N.zero_mem
        · exact hall ν ((Set.Finite.mem_toFinset _).2 ⟨hν, hne⟩) v hvP hv
      rcases eq_or_lt_of_le hNP with rfl | hlt
      · exact ⟨RelSeries.singleton _ N, rfl, rfl, fun r => Fin.elim0 r⟩
      · exact exists_series_pair _ hlt (.inr hgood)
    · push Not at hall
      obtain ⟨ν₀, hν₀, v₀, hv₀P, hv₀, hv₀N⟩ := hall
      let B := A.filter fun ν => ∃ v ∈ P, v ∈ weightSpace C q V ν ∧ v ∉ N
      obtain ⟨lam, hlam, hmin⟩ := Finset.exists_min_image B
        (fun ν => (A.filter fun μ => Below C q ν μ).card)
        ⟨ν₀, Finset.mem_filter.2 ⟨hν₀, v₀, hv₀P, hv₀, hv₀N⟩⟩
      obtain ⟨hlamA, v₁, hv₁P, hv₁, hv₁N⟩ := Finset.mem_filter.1 hlam
      have := hfinite lam P
      obtain ⟨v, ⟨hv, hvP⟩, hvN, χ, hχ⟩ := exists_common_eigenvector_mod
        (fun t : I × ℕ => phiPlus C q V t.1 t.2)
        (A := weightSpace C q V lam ⊓ P.restrictScalars ℂ) (B := N.restrictScalars ℂ)
        (fun h => hv₁N (h ⟨hv₁, hv₁P⟩))
        (fun t x hx => ⟨phiPlus_mem_weightSpace hphi t hx.1, phiPlus_mem hphi P _ _ hx.2⟩)
        (fun t x hx => phiPlus_mem hphi N _ _ hx)
        (fun s t x => LinearMap.congr_fun (commute_phiPlus hphi s t).eq x)
      have hωlam : Below C q ω lam := ((Set.Finite.mem_toFinset _).1 hlamA).1
      have he : ∀ i, e C q i • v ∈ N := fun i => by
        by_contra heN
        have hw : e C q i • v ∈ weightSpace C q V (lam * rootWeight C q (Pi.single i 1)) :=
          (xPlus_zero_apply (C := C) (q := q) i v) ▸
            xPlus_apply_mem_weightSpace (toLoop_x_zero_mem_borel i) hv
        have hbel := below_mul_rootWeight_single (C := C) (q := q) lam i
        have hne : lam * rootWeight C q (Pi.single i 1) ≠ lam := fun h => by
          rw [mul_eq_left, ← rootWeight_zero (C := C) (q := q)] at h
          simpa using congrFun (rootWeight_injective hfin hq h) i
        have hμ : lam * rootWeight C q (Pi.single i 1) ∈ A :=
          (Set.Finite.mem_toFinset _).2 ⟨hωlam.trans hbel, fun h => heN <| by
            rw [h, Submodule.mem_bot] at hw
            exact hw ▸ N.zero_mem⟩
        refine (hmin _ (Finset.mem_filter.2 ⟨hμ, _, P.smul_mem _ hvP, hw, heN⟩)).not_gt
          (Finset.card_lt_card ⟨fun μ hμ' => ?_, fun hsub => ?_⟩)
        · rw [Finset.mem_filter] at hμ' ⊢
          exact ⟨hμ'.1, hbel.trans hμ'.2⟩
        · have := hsub (Finset.mem_filter.2 ⟨hlamA, Below.refl lam⟩)
          exact hne (hbel.antisymm hfin hq (Finset.mem_filter.1 this).2).symm
      let Ψ : I → PowerSeries ℂ := fun i => PowerSeries.mk fun m => χ (i, m)
      have hΨ : ∀ i m, phiPlus C q V i m v - PowerSeries.coeff m (Ψ i) • v ∈ N := fun i m => by
        simpa [Ψ] using hχ (i, m)
      obtain ⟨N', U, hNN', hN'U, hUP, hvU, hvN', hsimple⟩ :=
        exists_simpleStep hphi hV.1 hNP hvP hvN hv he hΨ
          (exists_smul_sub_mem hfin hind hq hV.1 hv he hΨ)
      have hlt := hstrict hN'U.le lam hlamA v hv hvU hvN'
      have h₁ := hmono hNN'
      have h₂ := hmono hUP
      exact exists_series_trans _ (exists_series_trans _ (ih (d N' - d N) (by omega) hNN' rfl)
        (exists_series_pair _ hN'U (.inl ⟨Ψ, hsimple⟩))) (ih (d P - d U) (by omega) hUP rfl)

end GarsideBaxter.QChar
