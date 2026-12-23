import Canon.Lemmas.Links2.FramedFunction.Family

/-!
# Families of framed functions in other room

A family of manifolds in `ℝ^∞ × ℝ^d` may lie in `ℝ^r × ℝ^d` and in `ℝ^r' × ℝ^d`.  The framed
functions on it are the same.
-/

open CobordismProgram.LongManifold Filter HigherBord
open scoped ContDiff Manifold Topology

namespace Published2.FramedFunction

variable {r r' n d l : ℕ} {k : ℤ}

/-- The coordinates of a vector in other room. -/
theorem room_fst (z : (Fin r → ℝ) × (Fin d → ℝ)) (j : Fin r') :
    (room r r' d z).1 j = extendZero r z.1 j := by
  change (if h : (j : ℕ) < r then ContinuousLinearMap.proj (⟨j, h⟩ : Fin r) else 0 :
    (Fin r → ℝ) →L[ℝ] ℝ) z.1 = _
  unfold extendZero
  split_ifs <;> rfl

/-- The passage to other room does not increase the norm. -/
theorem norm_room_le (z : (Fin r → ℝ) × (Fin d → ℝ)) : ‖room r r' d z‖ ≤ ‖z‖ := by
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun j => ?_,
    norm_snd_le z⟩
  rw [room_fst, extendZero]
  split_ifs with h
  · exact (norm_le_pi_norm z.1 _).trans (norm_fst_le z)
  · simp

/-- Vectors that fit into other room are the same in `ℝ^∞ × ℝ^d`. -/
theorem extendZero_room {z : (Fin r → ℝ) × (Fin d → ℝ)} (hz : room r' r d (room r r' d z) = z) :
    extendZero r' (room r r' d z).1 = extendZero r z.1 := by
  funext i
  by_cases hi : i < r'
  · rw [extendZero, dif_pos hi, room_fst]
  · rw [extendZero, dif_neg hi, extendZero]
    split_ifs with hi'
    · have h := room_fst (r' := r) (room r r' d z) ⟨i, hi'⟩
      rw [hz, extendZero, dif_neg hi] at h
      exact h.symm
    · rfl

/-- They have the same norm. -/
theorem norm_room {z : (Fin r → ℝ) × (Fin d → ℝ)} (hz : room r' r d (room r r' d z) = z) :
    ‖room r r' d z‖ = ‖z‖ :=
  (norm_room_le z).antisymm <| by
    conv_lhs => rw [← hz]
    exact norm_room_le _

variable {M : Set (Total r d l)} {M' : Set (Total r' d l)} {x : Total r d l}
  {c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ)}

/-- Tangent vectors fit into the other room. -/
theorem IsParametrization.room_room (hc : IsParametrization M x c)
    (hM : Total.toInf '' M ⊆ Total.toInf '' M') (u : EuclideanSpace ℝ (Fin n)) :
    FramedFunction.room r' r d (FramedFunction.room r r' d (fderiv ℝ c 0 u)) = fderiv ℝ c 0 u := by
  have hd := (hc.contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h1 := (FramedFunction.room r' r d).hasFDerivAt.comp 0
    ((FramedFunction.room r r' d).hasFDerivAt.comp 0 hd)
  have h2 := h1.unique (hd.congr_of_eventuallyEq (by
    filter_upwards [hc.eventually_mem] with y hy
    obtain ⟨z, -, hzy⟩ := hM ⟨_, hy, rfl⟩
    have h3 : extendZero r (c y).1 = extendZero r' z.1 := (congrArg Prod.fst hzy).symm
    have h4 : (c y).2 = z.2.1 := (congrArg (fun z => z.2.1) hzy).symm
    rw [Function.comp_apply, Function.comp_apply, room_eq (z' := (z.1, z.2.1)) h3 h4]
    exact room_eq h3.symm h4.symm))
  exact DFunLike.congr_fun h2 u

/-- The vectors of a family of framed functions fit into other room. -/
theorem IsTypicalFamily.room_room {f : Total r d l → ℝ}
    {v : Total r d l → ℕ → (Fin r → ℝ) × (Fin d → ℝ)} (h : IsTypicalFamily n k M f v)
    (hM : Total.toInf '' M ⊆ Total.toInf '' M') (hx : x ∈ M) (i : ℕ) :
    FramedFunction.room r' r d (FramedFunction.room r r' d (v x i)) = v x i := by
  obtain ⟨c, hc, j, u, hu, h0, -⟩ := h.isTypicalPoint x hx
  by_cases hi : i < j
  · rw [hu ⟨i, hi⟩]
    exact hc.room_room hM _
  · rw [h0 i (not_lt.1 hi), map_zero, map_zero]

/-- A family of framed functions may be read in other room. -/
theorem IsTypicalFamily.room {f : TotalInf d l → ℝ}
    {v : Total r d l → ℕ → (Fin r → ℝ) × (Fin d → ℝ)}
    (h : IsTypicalFamily n k M (f ∘ Total.toInf) v)
    (hM : Total.toInf '' M = Total.toInf '' M') (hM' : IsSubmersed n M')
    {v' : Total r' d l → ℕ → (Fin r' → ℝ) × (Fin d → ℝ)} (hv : ∀ x ∈ M, ∀ x' ∈ M',
      x.toInf = x'.toInf → ∀ i, v' x' i = FramedFunction.room r r' d (v x i)) :
    IsTypicalFamily n k M' (f ∘ Total.toInf) v' := by
  -- The point of the given room that corresponds to a point.
  let t (x' : Total r' d l) : Total r d l :=
    ((FramedFunction.room r' r d (x'.1, x'.2.1)).1, x'.2)
  have ht : Continuous t := by fun_prop
  have htM {x' : Total r' d l} (hx' : x' ∈ M') : t x' ∈ M ∧ (t x').toInf = x'.toInf := by
    obtain ⟨x, hx, hxx'⟩ := hM.superset ⟨x', hx', rfl⟩
    have h1 : FramedFunction.room r' r d (x'.1, x'.2.1) = (x.1, x.2.1) :=
      room_eq (congrArg Prod.fst hxx').symm (congrArg (fun z => z.2.1) hxx').symm
    have h2 : t x' = x := Prod.ext (congrArg Prod.fst h1 :) (congrArg Prod.snd hxx').symm
    exact ⟨h2 ▸ hx, h2 ▸ hxx'⟩
  have hvt {x' : Total r' d l} (hx' : x' ∈ M') (i : ℕ) :
      v' x' i = FramedFunction.room r r' d (v (t x') i) :=
    hv _ (htM hx').1 _ hx' (htM hx').2 i
  have hv0 {x' : Total r' d l} (hx' : x' ∈ M') {i : ℕ} (hi : v' x' i ≠ 0) : v (t x') i ≠ 0 :=
    fun h => hi (by rw [hvt hx', h, map_zero])
  refine ⟨hM', fun x' hx' => ?_, fun x' hx' => ?_, fun i => ?_⟩
  · obtain ⟨g, hg, hgf⟩ := h.exists_contDiff _ (htM hx').1
    refine ⟨fun e => g ((FramedFunction.room r' r d (e.1, e.2.1)).1, e.2), by fun_prop, ?_⟩
    have h1 : Tendsto t (𝓝[M'] x') (𝓝[M] (t x')) :=
      ht.continuousWithinAt.tendsto_nhdsWithin fun y hy => (htM hy).1
    filter_upwards [h1 hgf, self_mem_nhdsWithin] with y hy hyM
    exact (congrArg f (htM hyM).2).symm.trans hy
  · obtain ⟨c, hc, j, u, hu, h0, hj⟩ := h.isTypicalPoint _ (htM hx').1
    have hc' := hc.room hM.subset (htM hx').2
    have hd (u : EuclideanSpace ℝ (Fin n)) : fderiv ℝ (FramedFunction.room r r' d ∘ c) 0 u =
        FramedFunction.room r r' d (fderiv ℝ c 0 u) := by
      rw [((FramedFunction.room r r' d).hasFDerivAt.comp 0
        (hc.contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).fderiv]
      rfl
    have hg : inMember (f ∘ Total.toInf) (t x') c =ᶠ[𝓝 0]
        inMember (f ∘ Total.toInf) x' (FramedFunction.room r r' d ∘ c) := by
      filter_upwards [hc.eventually_mem] with y hy
      obtain ⟨z, -, hzy⟩ := hM.subset ⟨_, hy, rfl⟩
      have h1 : FramedFunction.room r r' d (c y) = (z.1, z.2.1) :=
        room_eq (congrArg Prod.fst hzy).symm (congrArg (fun z => z.2.1) hzy).symm
      refine congrArg f (hzy.symm.trans ?_)
      have h2 : z.2.2 = x'.2.2 := congrArg (fun z => z.2.2) hzy
      rw [Function.comp_apply, h1, ← h2]
    have hs := h.contDiffAt hc
    refine ⟨_, hc', j, u, fun i => by rw [hvt hx', hu, hd],
      fun i hi => by rw [hvt hx', h0 i hi, map_zero], ?_⟩
    obtain ⟨hj, hj0⟩ | ⟨hj, hjk⟩ | ⟨w, hj, hjk, hw⟩ := hj
    · exact .inl ⟨by rwa [← hg.fderiv_eq], hj0⟩
    · exact .inr (.inl ⟨hj.congr hg hs, hjk⟩)
    · refine .inr (.inr ⟨w, hj.congr hg hs, hjk, ?_⟩)
      have h1 : Tendsto t (𝓝[{y ∈ M' | v' y j ≠ 0}] x') (𝓝[{y ∈ M | v y j ≠ 0}] (t x')) :=
        ht.continuousWithinAt.tendsto_nhdsWithin fun y hy => ⟨(htM hy.1).1, hv0 hy.1 hy.2⟩
      have h2 := ((FramedFunction.room r r' d).continuous.tendsto _).comp (hw.comp h1)
      rw [map_smul, ← norm_room (hc.room_room hM.subset w), ← hd] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [Function.comp_apply, Function.comp_apply, map_smul, ← hvt hy.1,
        ← norm_room (h.room_room hM.subset (htM hy.1).1 j), ← hvt hy.1]
  · have h1 : ContinuousOn (fun x' => FramedFunction.room r r' d (v (t x') i))
        {x' ∈ M' | v' x' i ≠ 0} :=
      (FramedFunction.room r r' d).continuous.comp_continuousOn ((h.continuousOn i).comp
        ht.continuousOn fun y hy => ⟨(htM hy.1).1, hv0 hy.1 hy.2⟩)
    exact h1.congr fun x' hx' => hvt hx'.1 i

end Published2.FramedFunction
