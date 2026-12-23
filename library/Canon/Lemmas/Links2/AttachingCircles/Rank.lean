/-
The rank of the homology classes of disjoint circles on a closed surface.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ConnectedSubfamily
import Canon.Lemmas.FloerAnalysis.CLS.DegreeRelation
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.Links2.AttachingCircles.ClassRank
import Canon.Lemmas.Links2.AttachingCircles.DualCircles
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# The homology classes of disjoint circles

Let `n` disjoint embedded circles cut a closed surface into `k` regions.  An integer for each region
makes a function that jumps across the circles, and the circles, taken as often as the jumps, bound.
So there are `k - 1` independent relations between the classes of the circles.  There are no more,
and the classes span a subgroup of rank `n + 1 - k` of the first homology.

## Main results

* `Published2.Links.AttachingCircles.exists_hasJump`, `sum_mul_degree_eq_zero` and
  `eq_of_hasJump_zero`: the jumps of a function that is constant on the regions.
* `Published2.Links.AttachingCircles.linearIndependent_curveClass_iff`: the classes are independent
  exactly when the circles do not separate the surface.
* `Published2.Links.AttachingCircles.finrank_range_curveClass_add`: the rank.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open Module StandardForms.Blanchfield
open scoped Manifold ContDiff Real

noncomputable section

namespace Published2.Links.AttachingCircles

section LinearAlgebra

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] {n k : ℕ}
  {v : Fin n → M}

/-- If some of finitely many elements are linearly independent, then the span of all has at least
their number as its rank. -/
theorem le_finrank_range {e : Fin k → Fin n} (h : LinearIndependent R (v ∘ e)) :
    k ≤ (range v).finrank R := by
  have : Module.Finite R (Submodule.span R (range v)) := .span_of_finite R (finite_range v)
  have h1 := finrank_span_eq_card h
  rw [Fintype.card_fin] at h1
  rw [← h1]
  exact Submodule.finrank_mono (Submodule.span_mono (range_comp_subset_range e v))

/-- The rank of finitely many elements and the rank of the relations between them. -/
theorem finrank_range_add_finrank_ker (v : Fin n → M) :
    (range v).finrank R + finrank R (LinearMap.ker (Fintype.linearCombination R v)) = n := by
  rw [Set.finrank, ← Fintype.range_linearCombination,
    ← (Fintype.linearCombination R v).quotKerEquivRange.finrank_eq,
    Submodule.finrank_quotient_add_finrank, finrank_fin_fun]

/-- Let `k` relations between `n` elements be such that only equal multiples of them add up to the
trivial relation.  Then the elements span a submodule of rank at most `n + 1 - k`. -/
theorem finrank_range_add_le [IsNoetherianRing R] {J : Fin k → Fin n → R}
    (hJ : ∀ m, Fintype.linearCombination R v (J m) = 0)
    (h : ∀ a, Fintype.linearCombination R J a = 0 → ∀ i j, a i = a j) :
    (range v).finrank R + k ≤ n + 1 := by
  have h1 := finrank_range_add_finrank_ker (R := R) v
  have h2 := finrank_range_add_finrank_ker (R := R) J
  have h3 : (range J).finrank R ≤ finrank R (LinearMap.ker (Fintype.linearCombination R v)) :=
    Submodule.finrank_mono (Submodule.span_le.2 (range_subset_iff.2 hJ))
  have h4 : finrank R (LinearMap.ker (Fintype.linearCombination R J)) ≤ 1 := by
    have h5 : LinearMap.ker (Fintype.linearCombination R J) ≤ Submodule.span R {fun _ => 1} := by
      intro a ha
      rcases isEmpty_or_nonempty (Fin k) with hk | ⟨⟨i⟩⟩
      · rw [Subsingleton.elim a 0]
        exact zero_mem _
      · exact Submodule.mem_span_singleton.2 ⟨a i, funext fun j => by simp [h a ha i j]⟩
    exact (Submodule.finrank_mono h5).trans ((finrank_span_le_card _).trans (by simp))
  omega

end LinearAlgebra

section Jumps

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ}
  {c : Fin n → Circle → S} {f : S → ℤ}

/-- A function that is constant near every point off disjoint circles jumps by one number across
each circle. -/
theorem exists_hasJump (hc : IsCurveFamily c)
    (hf : ∀ p ∉ ⋃ i, range (c i), ∀ᶠ z in 𝓝 p, f z = f p) :
    ∃ m : Fin n → ℤ, ∀ i θ, HasJump f (c i) θ (m i) := by
  have hother : ∀ i θ, ∀ᶠ y in 𝓝 (c i (Circle.exp θ)), y ∉ range (c i) → y ∉ ⋃ k, range (c k) :=
    fun i θ => by
      have hK : IsClosed (⋃ k : {k : Fin n // k ≠ i}, range (c k)) :=
        isClosed_iUnion_of_finite fun k => (isCompact_range (hc.continuous k)).isClosed
      have hx : c i (Circle.exp θ) ∈ (⋃ k : {k : Fin n // k ≠ i}, range (c k))ᶜ := fun h => by
        obtain ⟨⟨k, hk⟩, hkx⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hc.disjoint hk) hkx (mem_range_self _)
      filter_upwards [hK.isOpen_compl.eventually_mem hx] with y hy hyi h
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      by_cases hki : k = i
      · exact hyi (hki ▸ hk)
      · exact hy (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩)
  have hloc : ∀ i θ, ∃ n : ℤ, ∀ᶠ a in 𝓝 θ, HasJump f (c i) a n := fun i θ => by
    obtain ⟨n, -, hn⟩ := exists_eventually_hasJump (hc.injective i) (hc.contMDiff i)
      (hc.velocity_ne_zero i) (x₀ := c i (Circle.exp θ)) (θ := θ) (mem_chart_source ℂ _) (f := f)
      ((hother i θ).mono fun y hy h => hf y (hy h))
    exact ⟨n, hn.mono fun a ha => ha.1⟩
  choose m hm using hloc
  have hml : ∀ i, IsLocallyConstant (m i) := fun i =>
    (IsLocallyConstant.iff_eventually_eq _).2 fun θ =>
      (hm i θ).mono fun a ha => (hm i a).self_of_nhds.unique ha
  refine ⟨fun i => m i 0, fun i θ => ?_⟩
  have h := (hm i θ).self_of_nhds
  rwa [(hml i).apply_eq_of_preconnectedSpace θ 0] at h

/-- The circles, taken as often as the function jumps across them, form a combination along which no
map to the circle turns. -/
theorem sum_mul_degree_eq_zero [CompactSpace S] (hc : IsCurveFamily c)
    (hf : ∀ p ∉ ⋃ i, range (c i), ∀ᶠ z in 𝓝 p, f z = f p) {m : Fin n → ℤ}
    (hm : ∀ i θ, HasJump f (c i) θ (m i)) (u : C(S, Circle)) :
    ∑ i, m i * Circle.degree (u.comp ⟨c i, hc.continuous i⟩) = 0 := by
  choose H hH using fun i => Surgery.exists_isCircleLift u (hc.continuous i)
  have key := sum_jump_mul_degree_eq_zero (m := 1) (c := fun _ => c) (fun _ => hc) (f := f)
    (A := fun _ i => m i) (u := u) (H := fun _ => H)
    (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun p hp => hf p fun h => hp (mem_iUnion.2 ⟨0, h⟩))
    (fun _ i θ _ => hm i θ) (fun _ => hH)
    (n := fun _ i => Circle.degree (u.comp ⟨c i, hc.continuous i⟩))
    (fun _ i θ => Circle.lift_add_two_pi (f := u.comp ⟨c i, hc.continuous i⟩) (hH i).1
      (hH i).2 θ)
  simpa using key

/-- Without jumps the function is constant off the circles. -/
theorem eq_of_hasJump_zero [PreconnectedSpace S] (hc : IsCurveFamily c)
    (hf : ∀ p ∉ ⋃ i, range (c i), ∀ᶠ z in 𝓝 p, f z = f p) (hm : ∀ i θ, HasJump f (c i) θ 0)
    {x y : S} (hx : x ∉ ⋃ i, range (c i)) (hy : y ∉ ⋃ i, range (c i)) : f x = f y := by
  have hset : (⋃ _ : Fin 1, Manifold3.circleSet c) = ⋃ i, range (c i) := by
    simp [Manifold3.circleSet, iUnion_const]
  have hg : ∀ p ∉ ⋃ i, range (c i), ∀ᶠ z in 𝓝 p, f z - f y = f p - f y := fun p hp =>
    (hf p hp).mono fun z hz => by rw [hz]
  have key := HS.eq_zero_of_hasJump_zero (C := fun _ : Fin 1 => c) (fun _ => hc)
    (Z := ∅) finite_empty (fun i i' h => absurd (Subsingleton.elim i i') h)
    (g := fun z => f z - f y) (fun p hp q hq => ?_)
    (fun _ i θ _ => show HasJump (f - fun _ => f y) (c i) θ 0 by
      simpa using (hm i θ).sub (hasJump_const (f y))) (y₀ := y)
    (by rw [hset]; exact hy) (notMem_empty _) (sub_self _) x (by rw [hset, union_empty]; exact hx)
  · exact sub_eq_zero.1 key
  · rw [hset] at hp hq
    have hfc : ContinuousOn (fun z => f z - f y) (⋃ i, range (c i))ᶜ := fun z hz =>
      (tendsto_nhds_of_eventually_eq (hg z hz)).mono_left nhdsWithin_le_nhds
    exact isPreconnected_connectedComponentIn.constant
      (hfc.mono (connectedComponentIn_subset _ _)) hq (mem_connectedComponentIn hp)

end Jumps

section Classes

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g n k : ℕ}
  {c : Fin n → C(Circle, S)}

/-- **Independent circles.**  The classes of disjoint circles on a closed surface are linearly
independent exactly when the circles together do not separate the surface. -/
theorem linearIndependent_curveClass_iff (hS : Surface.IsOfType S g 0 0)
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    LinearIndependent ℤ (fun i => curveClass (c i)) ↔ IsConnected (⋃ i, range (c i))ᶜ := by
  have := hS.compactSpace
  have := hS.connectedSpace
  have hcf := Diag.isCurveFamily_of_isSmoothEmbedding hc hd
  rw [linearIndependent_iff_injective_fintypeLinearCombination, injective_iff_map_eq_zero]
  simp only [linearCombination_curveClass_eq_zero_iff hS]
  constructor
  · refine fun hind => ⟨(dense_compl_iUnion_range hcf).nonempty, by_contra fun hsep => ?_⟩
    classical
    have hcl : IsClosed (⋃ i, range (c i)) :=
      isClosed_iUnion_of_finite fun i => (isCompact_range (c i).continuous).isClosed
    obtain ⟨u, v, hu, hv, hsub, ⟨x, hx, hxu⟩, ⟨y, hy, hyv⟩, hne⟩ :
        ∃ u v : Set S, IsOpen u ∧ IsOpen v ∧ (⋃ i, range (c i))ᶜ ⊆ u ∪ v ∧
          ((⋃ i, range (c i))ᶜ ∩ u).Nonempty ∧ ((⋃ i, range (c i))ᶜ ∩ v).Nonempty ∧
            ¬((⋃ i, range (c i))ᶜ ∩ (u ∩ v)).Nonempty := by
      simpa [IsPreconnected] using hsep
    have hf : ∀ p ∉ ⋃ i, range (c i), ∀ᶠ z in 𝓝 p,
        (if z ∈ u then (1 : ℤ) else 0) = if p ∈ u then 1 else 0 := fun p hp => by
      rcases hsub hp with h | h
      · exact (hu.eventually_mem h).mono fun z hz => by simp [h, hz]
      · filter_upwards [hcl.isOpen_compl.eventually_mem hp, hv.eventually_mem h] with z hz hzv
        rw [if_neg fun hzu => hne ⟨z, hz, hzu, hzv⟩, if_neg fun hpu => hne ⟨p, hp, hpu, h⟩]
    obtain ⟨m, hm⟩ := exists_hasJump hcf hf
    have h0 := hind m (sum_mul_degree_eq_zero hcf hf hm)
    have key := eq_of_hasJump_zero hcf hf (fun i θ => by simpa [h0] using hm i θ) hx hy
    rw [if_pos hxu, if_neg fun hyu => hne ⟨y, hy, hyu, hyv⟩] at key
    exact one_ne_zero key
  · intro hconn m hm
    obtain ⟨u, hu⟩ := exists_degree_eq_ite hc hd hconn.isPreconnected
    ext j
    have h := hm (u j)
    have h1 : ∀ i, Circle.degree ((u j).comp (c i)) = if i = j then 1 else 0 := fun i => hu i j
    simpa [h1] using h

/-- **The rank of the classes of disjoint circles.**  On a closed surface let `n` disjoint circles
be given, and `k` points off the circles, one in each component of the complement.  Then the classes
of the circles span a subgroup of rank `n + 1 - k` of the first homology. -/
theorem finrank_range_curveClass_add (hS : Surface.IsOfType S g 0 0)
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) {w : Fin k → S}
    (hwc : ∀ m, w m ∉ ⋃ i, range (c i))
    (hw : ∀ p ∉ ⋃ i, range (c i), ∃! m, w m ∈ connectedComponentIn (⋃ i, range (c i))ᶜ p) :
    (range fun i => curveClass (c i)).finrank ℤ + k = n + 1 := by
  classical
  have := hS.compactSpace
  have := hS.connectedSpace
  have := ChartedSpace.locallyConnectedSpace ℂ S
  have hcf := Diag.isCurveFamily_of_isSmoothEmbedding hc hd
  have hcl : IsClosed (⋃ i, range (c i)) :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (c i).continuous).isClosed
  -- the regions give relations
  let f (m : Fin k) (z : S) : ℤ :=
    if z ∈ connectedComponentIn (⋃ i, range (c i))ᶜ (w m) then 1 else 0
  have hf : ∀ m, ∀ p ∉ ⋃ i, range (c i), ∀ᶠ z in 𝓝 p, f m z = f m p := fun m p hp => by
    filter_upwards [hcl.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hp)]
      with z hz
    have h1 := connectedComponentIn_eq hz
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [connectedComponentIn_eq h, ← h1]
      exact mem_connectedComponentIn hp
    · rw [connectedComponentIn_eq h]
      exact hz
  have hfw : ∀ m m', f m (w m') = if m = m' then 1 else 0 := fun m m' =>
    if_congr ⟨fun h => (hw (w m) (hwc m)).unique (mem_connectedComponentIn (hwc m)) h,
      fun h => h ▸ mem_connectedComponentIn (hwc m)⟩ rfl rfl
  choose J hJ using fun m => exists_hasJump hcf (hf m)
  have hle : (range fun i => curveClass (c i)).finrank ℤ + k ≤ n + 1 := by
    refine finrank_range_add_le (J := J) (fun m => (linearCombination_curveClass_eq_zero_iff hS c
      (J m)).2 (sum_mul_degree_eq_zero hcf (hf m) (hJ m))) fun a ha m m' => ?_
    have hfa : ∀ p ∉ ⋃ i, range (c i), ∀ᶠ z in 𝓝 p, ∑ m, a m * f m z = ∑ m, a m * f m p :=
      fun p hp => (eventually_all.2 fun m => hf m p hp).mono fun z hz => by simp only [hz]
    have key := eq_of_hasJump_zero hcf hfa (fun i θ => ?_) (hwc m) (hwc m')
    · simpa [hfw] using key
    · filter_upwards [eventually_all.2 fun m => hJ m i θ] with ε hε
      rw [← Finset.sum_sub_distrib]
      simp only [← mul_sub, hε]
      simpa [Fintype.linearCombination_apply] using congrFun ha i
  -- some of the circles do not separate the surface
  obtain ⟨T, hT, hpre⟩ := exists_subfamily_isPreconnected_compl (C := fun i => range (c i))
    (W := Finset.univ.image w) (m := n + 1 - k)
    (fun i => (isCompact_range (c i).continuous).isClosed)
    (fun i => (dense_compl_iUnion_range hcf).mono
      (compl_subset_compl.2 (subset_iUnion (fun i => range (c i)) i))) hd
    (fun p hp => by
      obtain ⟨m, hm, -⟩ := hw p hp
      exact ⟨w m, by simp, hm⟩) (by
      have := Finset.card_image_le (s := Finset.univ) (f := w)
      simp only [Finset.card_univ, Fintype.card_fin] at this ⊢
      omega)
  have hge : n + 1 - k ≤ (range fun i => curveClass (c i)).finrank ℤ := by
    let e := T.orderEmbOfFin hT
    have he : ⋃ i, range (c (e i)) = ⋃ i ∈ T, range (c i) := by
      rw [← Finset.set_biUnion_coe, ← Finset.range_orderEmbOfFin T hT, biUnion_range]
    refine le_finrank_range (e := e) ((linearIndependent_curveClass_iff hS (c := fun i => c (e i))
      (fun i => hc (e i)) fun i j hij => hd (e.injective.ne hij)).2 ⟨?_, he ▸ hpre⟩)
    exact (dense_compl_iUnion_range hcf).nonempty.mono
      (compl_subset_compl.2 (iUnion_subset fun i => subset_iUnion (fun i => range (c i)) (e i)))
  omega

end Classes

end Published2.Links.AttachingCircles
