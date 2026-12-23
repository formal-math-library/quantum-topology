/-
Neighbourhoods in the topology of a curve, on its surface.
-/
import Canon.Lemmas.GromovWitten.PointSurface.Interpolation
import Canon.Lemmas.GromovWitten.PointSurface.OpenSets
import Canon.Lemmas.GromovWitten.PointSurface.Orders
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme.Morphisms
import Canon.Lemmas.StatementNotions.ChernForm.RegularFunctions

/-!
# Maps from a curve, given on its surface

A map from the surface of a curve to the points of a scheme comes from a morphism if it pulls back
regular functions to meromorphic ones and if the preimage of an open set contains almost all of each
component that it meets.

## Main results

* `GromovWitten.exists_meromorphicOn_apply_eq`: meromorphic functions with given values.
* `GromovWitten.IsPointSurface.exists_mem_pointsIn_subset`: neighbourhoods in the curve.
* `GromovWitten.IsPointSurface.exists_hom`: morphisms.
-/

open CategoryTheory AlgebraicGeometry Function Set StableMappingClass.Moduli FurtherNotions.StableMap
open AlgebraicGeometry.Scheme.ValuedPoints (evalOrZero)
open StatementNotions (evalOrZero_of_mem)
open StatementNotions.SchemePoints
open FurtherTheory.AnalyticPoints (map)
open scoped Manifold Topology

noncomputable section

namespace GromovWitten

/-- A meromorphic function with given values at finitely many points. -/
theorem exists_meromorphicOn_apply_eq {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] (T : Finset S) (c : S → ℂ) :
    ∃ F : S → ℂ, RiemannSurface.MeromorphicOn F univ ∧
      {y | ¬ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y}.Finite ∧
      (∀ t ∈ T, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F t ∧ F t = c t) ∧
      ∀ y, F y ≠ 0 → ∃ t ∈ T, c t ≠ 0 ∧ y ∈ connectedComponent t := by
  classical
  choose F hF ho hz h0 hd using fun t => exists_meromorphicOn_order_eq (S := S)
    (T := (T.erase t : Set S)) (Finset.finite_toSet _) (x := t) (by simp) 0 1
  have hne (t) : F t t ≠ 0 := fun h =>
    (((hF t).order_pos_iff (hd t t (ho t).ge)).2 h).ne' (ho t)
  have h1 (t s) (hs : s ∈ T) (hst : s ≠ t) : 0 < RiemannSurface.order (F t) s :=
    (WithTop.coe_lt_coe.2 one_pos).trans_le (hz t s (Finset.mem_erase.2 ⟨hst, hs⟩))
  have hds (t s) (hs : s ∈ T) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F t) s := by
    rcases eq_or_ne s t with rfl | hst
    exacts [hd s s (ho s).ge, hd t s (h1 t s hs hst).le]
  have hfin (t) : {y | ¬ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F t) y}.Finite := by
    refine (finite_order_ne_zero (hF t) (x := t) (by rw [ho t]; exact WithTop.coe_ne_top)).subset
      fun y hy => ⟨by_contra fun hyt => hy ?_, fun h => hy (hd t y h.ge)⟩
    refine (mdifferentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_connectedComponent.isOpen_compl.mem_nhds hyt] with z hz using h0 t z hz
  refine ⟨∑ t ∈ T, (c t / F t t) • F t, fun x _ => ?_, ?_, fun s hs => ⟨?_, ?_⟩, fun y hy => ?_⟩
  · have h := MeromorphicAt.sum (s := T) fun t _ =>
      (MeromorphicAt.const (c t / F t t) _).smul (hF t x trivial)
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    simp
  · refine ((T.finite_toSet.biUnion fun t _ => hfin t)).subset fun y hy => ?_
    by_contra h
    refine hy (MDifferentiableAt.sum fun t ht => ?_)
    exact (by_contra fun hty => h (mem_biUnion ht hty) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F t) y).const_smul _
  · exact MDifferentiableAt.sum fun t _ => (hds t s hs).const_smul _
  · rw [Finset.sum_apply, Finset.sum_eq_single_of_mem s hs fun t _ hts => ?_]
    · simp [hne]
    · rw [Pi.smul_apply, apply_eq_zero_of_order_pos (hds t s hs) (h1 t s hs hts.symm), smul_zero]
  · rw [Finset.sum_apply] at hy
    obtain ⟨t, ht, hty⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    refine ⟨t, ht, fun h => hty (by simp [h]), by_contra fun h => hty ?_⟩
    rw [Pi.smul_apply, h0 t y h, smul_zero]

namespace IsPointSurface

variable {n : ℕ} {N : NodalCurve n} {X X' : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X}

/-- A set that is a union of fibres and contains almost all of each component that it meets is a
neighbourhood of its points for the topology of the scheme. -/
theorem exists_mem_pointsIn_subset [LocallyOfFiniteType X.hom] (h : IsPointSurface N q)
    {S : Set N.carrier} (hS : ∀ x ∈ S, {y ∈ connectedComponent x | y ∉ S}.Finite)
    (hq : ∀ x y, q x = q y → x ∈ S → y ∈ S) {x : N.carrier} (hx : x ∈ S) :
    ∃ U : X.left.Opens, q x ∈ pointsIn U ∧ q ⁻¹' pointsIn U ⊆ S := by
  classical
  -- the branches and `x`
  have hT : (insert x N.branchSet).Finite := (finite_range _).insert x
  have hmem {y z : N.carrier} (hyz : q y = q z) (hy : y ≠ z) : y ∈ N.branchSet := by
    obtain rfl | ⟨k, hk⟩ := h.apply_eq_iff.1 hyz
    · exact absurd rfl hy
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hk
      exacts [⟨(k, false), rfl⟩, ⟨(k, true), rfl⟩]
  obtain ⟨F, hF, hD, hFT, hF0⟩ := exists_meromorphicOn_apply_eq hT.toFinset
    fun y => if q y = q x then 1 else 0
  simp only [Finite.mem_toFinset, mem_insert_iff] at hFT hF0
  have hxT {y : N.carrier} (hy : q y = q x) : y = x ∨ y ∈ N.branchSet :=
    or_iff_not_imp_left.2 (hmem hy)
  -- the points where the function is not regular or that are not in `S`
  let D := {y | ¬ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y}
  let B := ⋃ t ∈ {t | t ∈ insert x N.branchSet ∧ q t = q x}, {y ∈ connectedComponent t | y ∉ S}
  have hB : B.Finite := (hT.subset fun _ h => h.1).biUnion fun t ht => hS t (hq x t ht.2.symm hx)
  obtain ⟨U₁, hU₁⟩ := exists_pointsIn_eq_compl (X := X) ((hD.union hB).image q)
  have hU₁' {y} (hy : q y ∈ pointsIn U₁) : y ∉ D ∧ y ∉ B := by
    rw [hU₁] at hy
    exact ⟨fun h => hy ⟨y, .inl h, rfl⟩, fun h => hy ⟨y, .inr h, rfl⟩⟩
  have hxU₁ : q x ∈ pointsIn U₁ := by
    rw [hU₁]
    rintro ⟨y, hy | hy, hyx⟩
    · exact hy (hFT y (hxT hyx)).1
    · obtain ⟨t, -, -, hyS⟩ := mem_iUnion₂.1 hy
      exact hyS (hq x y hyx.symm hx)
  obtain ⟨s, hs⟩ := h.exists_section (U := U₁) hF (fun y hy => not_not.1 (hU₁' hy).1)
    fun y z hy hyz => by
      by_cases e : y = z
      · rw [e]
      · rw [(hFT y (.inr (hmem hyz e))).2, (hFT z (.inr (hmem hyz.symm (Ne.symm e)))).2, hyz]
  obtain ⟨U₂, hU₂, hxU₂, hU₁₂⟩ := exists_isAffineOpen_mem_and_subset (mem_pointsIn_iff.1 hxU₁)
  let s' : Γ(X.left, U₂) := X.left.presheaf.map (homOfLE hU₁₂).op s
  have hs' {y} (hy : q y ∈ pointsIn U₂) : q y ∈ pointsIn (X.left.basicOpen s') ↔ F y ≠ 0 := by
    rw [mem_pointsIn_basicOpen hU₂ s' _ hy, hs y (pointsIn_mono hU₁₂ hy),
      show evalHom _ hy s' = _ from evalHom_res hU₁₂ _ hy s, evalOrZero_of_mem]
  refine ⟨X.left.basicOpen s', (hs' (mem_pointsIn_iff.2 hxU₂)).2 ?_, fun y hy => ?_⟩
  · rw [(hFT x (.inl rfl)).2, if_pos rfl]
    exact one_ne_zero
  · have hy₂ := pointsIn_mono (X.left.basicOpen_le s') hy
    obtain ⟨t, ht, htx, hyt⟩ := hF0 y ((hs' hy₂).1 hy)
    by_contra hyS
    exact (hU₁' (pointsIn_mono hU₁₂ hy₂)).2 (mem_biUnion ⟨ht, by simpa using htx⟩ ⟨hyt, hyS⟩)

/-- **Morphisms given on the surface.**  A map from the surface to the points of a separated scheme
that agrees on the branches of the nodes comes from a morphism if the preimage of an open set
contains almost all of each component that it meets and regular functions are pulled back to
meromorphic ones. -/
theorem exists_hom [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x) (h : IsPointSurface N q)
    [LocallyOfFiniteType X'.hom] [IsSeparated X'.hom] {f : N.carrier → analyticPoints X'}
    (hf : ∀ x y, q x = q y → f x = f y)
    (hfin : ∀ (V : X'.left.Opens) x, f x ∈ pointsIn V →
      {y ∈ connectedComponent x | f y ∉ pointsIn V}.Finite)
    (hfun : ∀ (V : X'.left.Opens) (s : Γ(X'.left, V)), ∃ F : N.carrier → ℂ,
      RiemannSurface.MeromorphicOn F univ ∧ ∀ x, f x ∈ pointsIn V →
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x ∧ F x = evalOrZero s (f x)) :
    ∃ e : X ⟶ X', ∀ x, map e (q x) = f x := by
  have := isReduced_of_hasAxesChart hX
  let ε (p : analyticPoints X) : analyticPoints X' := f (surjInv h.surjective p)
  have hε (x) : ε (q x) = f x := hf _ _ (surjInv_eq h.surjective (q x))
  obtain ⟨e, he⟩ := FurtherNotions.ComplexVariety.exists_map_eq (S := X) (T := X') (ε := ε)
    fun p z ⟨V, b, hpV, hz⟩ => by
      obtain ⟨x, rfl⟩ := h.surjective p
      rw [hε] at hpV
      obtain ⟨U, hxU, hU⟩ := h.exists_mem_pointsIn_subset (S := f ⁻¹' pointsIn V)
        (fun x hx => hfin V x hx) (fun y z hyz hy => by rwa [mem_preimage, ← hf y z hyz]) hpV
      obtain ⟨F, hF, hFV⟩ := hfun V b
      obtain ⟨s, hs⟩ := h.exists_section (U := U) hF (fun y hy => (hFV y (hU hy)).1)
        fun y z hy hyz => by
          rw [(hFV y (hU hy)).2, (hFV z (hU (hyz ▸ hy :))).2, hf y z hyz]
      refine ⟨U, s, hxU, fun y hy => ?_⟩
      obtain ⟨y, rfl⟩ := h.surjective y
      rw [Function.comp_apply, hε, hz _ (hU hy), ← evalOrZero_of_mem, ← (hFV y (hU hy)).2, hs y hy,
        evalOrZero_of_mem]
  exact ⟨e, fun x => (congrFun he _).trans (hε x)⟩

end IsPointSurface

end GromovWitten
