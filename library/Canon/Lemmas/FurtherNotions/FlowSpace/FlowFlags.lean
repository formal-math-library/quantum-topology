/-
The lines over a flow space and the boundary map of a Borel–Anosov representation.
-/
import Canon.Lemmas.FurtherNotions.Anosov.FlowSplitting
import Canon.Lemmas.FurtherNotions.FlowSpace.BoundaryFlags

/-!
# Lines over a flow and the boundary map

A word-hyperbolic group acts cocompactly on a space with a flow whose orbits run between points of
the boundary of the group.  When the singular values of a representation separate exponentially, the
lines into which the flat bundle over an orbit splits are those of the two flags that the boundary
map gives at the ends of the orbit.

## Main results

* `FurtherNotions.FlowSpace.lineFlag_line`
* `FurtherNotions.FlowSpace.lineFlag_line_rev`
-/

open Matrix FockGoncharov Topology Filter FurtherNotions.Anosov GarsideBaxter.HigherTeichmuller
open SimpleGraph (mulCayley connected_mulCayley)
open scoped MatrixGroups Matrix.Norms.L2Operator

namespace FurtherNotions.FlowSpace

section Gapped

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] {m : ℕ} (D : GappedFlow Γ X m)

theorem isProjChain_split (x : X) : IsProjChain fun p => D.split p x :=
  ⟨fun _ _ hpq hq => D.split_mul_split_of_le hpq hq x, fun _ hp => D.trace_split hp x⟩

theorem isProjChain_limProj (x : X) : IsProjChain fun p => D.limProj p x :=
  ⟨fun p q hpq _ => ⟨D.limProj_mul_limProj hpq x, by
    have h := congrArg star (D.limProj_mul_limProj hpq x)
    rwa [star_mul, D.star_limProj, D.star_limProj] at h⟩, fun _ hp => D.trace_limProj hp x⟩

theorem isLineSplitting_line (x : X) : IsLineSplitting fun i => D.line i x :=
  (isProjChain_split D x).isLineSplitting

/-- The sums of the first lines are the limits in the direction of the flow. -/
theorem lineFlag_line (x : X) :
    lineFlag (fun i => D.line i x) = chainFlag fun p => D.limProj p x :=
  chainFlag_eq_of_mul_eq (isProjChain_split D x) (isProjChain_limProj D x) fun p _ =>
    D.limProj_mul_split p x

/-- The sums of the last lines are the limits in the opposite direction. -/
theorem lineFlag_line_rev (x : X) :
    lineFlag (fun i => D.line i.rev x) = chainFlag fun p => D.rev.limProj p x := by
  rw [← lineFlag_line D.rev]
  congr 1
  funext i
  have h1 := D.split_rev (p := m - (i + 1)) (Nat.sub_le _ _) x
  have h2 := D.split_rev (p := m - i) (Nat.sub_le _ _) x
  have hi := i.2
  rw [Nat.sub_sub_self hi] at h1
  rw [Nat.sub_sub_self hi.le] at h2
  rw [GappedFlow.line, GappedFlow.line, h1, h2, Fin.val_rev, show m - (i + 1) + 1 = m - i by omega]
  abel

end Gapped

variable {G X : Type*} [Group G] [TopologicalSpace X] {S : Set G} {m : ℕ} {ρ : G →* RealPGL m}
  {F : CocompactFlow G X} {L M : ℝ} {D : GappedFlow (liftGroup ρ) X m} {x : X}
  {r r' : GeodesicRay S}

/-- The orbit of `x` **follows** the ray `r` when the elements whose translates of the core it meets
in positive time are near `r`. -/
def Follows (F : CocompactFlow G X) (x : X) (r : GeodesicRay S) : Prop :=
  ∃ K : ℕ, ∀ t, 0 ≤ t → ∀ g, F.flow t x ∈ F.tile g → ∃ k, (mulCayley S).dist g (r.1 k) ≤ K

/-- The time is bounded in the word length. -/
def IsFast (S : Set G) (F : CocompactFlow G X) (L M : ℝ) : Prop :=
  ∀ x ∈ F.core, ∀ t, 0 ≤ t → ∀ g, F.flow t x ∈ F.tile g → t ≤ L * wordLength S g + M

/-- The sums of the first lines over an orbit that follows a ray are the flag of the boundary map at
the end of the ray. -/
theorem lineFlag_line_eq_boundaryFlag (hG : Group.IsWordHyperbolic G) (h : IsBorelAnosov S ρ)
    (hL : 0 < L) (hLM : IsFast S F L M) (hD : D.toCodedFlow = F.bundle ρ) (hr : Follows F x r) :
    lineFlag (fun i => D.line i x) = boundaryFlag S ρ (Quot.mk _ r) := by
  choose c hc using fun n : ℕ => F.exists_mem_tile (F.flow n x)
  obtain ⟨g, hg⟩ := F.exists_mem_tile x
  obtain ⟨K, hK⟩ := hr
  -- the elements go to infinity
  have h1 : Tendsto (fun n => (mulCayley S).dist 1 (c n)) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop
      (L * (N + (mulCayley S).dist g 1) + M)] with n hn
    have h2 := hLM _ hg n n.cast_nonneg (g⁻¹ * c n) (by
      rw [← F.symm_flow, F.symm_mem_tile]
      exact hc n)
    rw [wordLength_inv_mul h.2.1] at h2
    have h3 : ((N + (mulCayley S).dist g 1 : ℕ) : ℝ) < (mulCayley S).dist g (c n) := by
      refine lt_of_mul_lt_mul_left ?_ hL.le
      push_cast
      linarith
    have h4 := (connected_mulCayley h.2.1).dist_triangle (u := g) (v := 1) (w := c n)
    have h5 := Nat.cast_lt.1 h3
    omega
  rw [lineFlag_line, boundaryFlag_mk hG h]
  congr 1
  funext p
  obtain ⟨C, -, hC⟩ := F.exists_norm_limProj_sub_le hD (isCompact_singleton (x := x))
    F.isCompact_core
  have h2 : Tendsto (fun n => topProj (lift ρ (c n)) p) atTop (𝓝 (D.limProj p x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_exp_neg_mul D.rate_pos C))
    rw [norm_sub_rev]
    exact hC p x rfl n n.cast_nonneg _ (hc n) _ (coe_lift ρ _)
  have h3 := goTogether_of_near_ray h.2.1 h1 fun n => hK n n.cast_nonneg _ (hc n)
  exact tendsto_nhds_unique h2
    (tendsto_map'_iff.1 (h3.tendsto_topProj hG h (goTogether_ray_self h.2.1 r) p))

theorem IsFast.rev (hS : Subgroup.closure S = ⊤) (h : IsFast S F L M) : IsFast S F.rev L M :=
  fun x hx t ht g hg => by
    have h1 : F.flow t ((F.hol g).symm (F.flow (-t) x)) = (F.hol g).symm x := by
      rw [← F.symm_flow, ← F.flow.map_add, add_neg_cancel, F.flow.map_zero_apply]
    have h2 := h ((F.hol g).symm (F.flow (-t) x)) hg t ht g⁻¹ (by
      rw [h1, ← mul_one g⁻¹, F.symm_mem_tile, F.mem_tile_one]
      exact hx)
    rwa [← mul_one g⁻¹, wordLength_inv_mul hS, SimpleGraph.dist_comm, ← wordLength_inv_mul hS,
      inv_one, one_mul] at h2

/-- **The lines over an orbit** that follows one ray in positive and one in negative time are the
lines of the flags that the boundary map gives at the ends of the rays. -/
theorem pairLine_boundaryFlag (hG : Group.IsWordHyperbolic G) (h : IsBorelAnosov S ρ)
    (hL : 0 < L) (hLM : IsFast S F L M) (hD : D.toCodedFlow = F.bundle ρ) (hr : Follows F x r)
    (hr' : Follows F.rev x r') :
    IsTransverse (boundaryFlag S ρ (Quot.mk _ r)) (boundaryFlag S ρ (Quot.mk _ r')) ∧
      pairLine (boundaryFlag S ρ (Quot.mk _ r)) (boundaryFlag S ρ (Quot.mk _ r')) =
        fun i => D.line i x := by
  have h1 := lineFlag_line_eq_boundaryFlag hG h hL hLM hD hr
  have h2 := lineFlag_line_eq_boundaryFlag hG h hL (hLM.rev h.2.1) (F.toCodedFlow_rev hD) hr'
  rw [lineFlag_line, ← lineFlag_line_rev] at h2
  rw [← h1, ← h2]
  exact ⟨(isLineSplitting_line D x).isTransverse, (isLineSplitting_line D x).pairLine_eq⟩

/-- **From gaps to a contracted splitting.**  Over a flow whose orbits run between the points of the
boundary, the flow contracts the lines of the two flags that the boundary map gives at the ends of
each orbit. -/
theorem exists_contraction_pairLine [RegularSpace X] [LocallyCompactSpace X]
    (hG : Group.IsWordHyperbolic G) (h : IsBorelAnosov S ρ) (hL : 0 < L) (hLM : IsFast S F L M)
    {e : X → GromovBoundary S × GromovBoundary S}
    (he : ∀ x r, Quot.mk _ r = (e x).1 → Follows F x r)
    (he' : ∀ x r, Quot.mk _ r = (e x).2 → Follows F.rev x r) :
    (∀ x, IsTransverse (boundaryFlag S ρ (e x).1) (boundaryFlag S ρ (e x).2)) ∧
    ∃ (Q : X → Matrix (Fin m) (Fin m) ℝ) (c C : ℝ), 0 < c ∧ Continuous Q ∧ (∀ x, (Q x).PosDef) ∧
      (∀ g (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ g → |A.val.det| = 1 → ∀ x,
        A.valᵀ * Q (F.hol g x) * A.val = Q x) ∧
      ∀ x t, 0 ≤ t → ∀ i j, i < j → ∀ v w : Fin m → ℝ,
        pairLine (boundaryFlag S ρ (e x).1) (boundaryFlag S ρ (e x).2) i *ᵥ v = v →
        pairLine (boundaryFlag S ρ (e x).1) (boundaryFlag S ρ (e x).2) j *ᵥ w = w →
          (v ⬝ᵥ Q (F.flow t x) *ᵥ v) * (w ⬝ᵥ Q x *ᵥ w) ≤
            C * Real.exp (-c * t) * ((v ⬝ᵥ Q x *ᵥ v) * (w ⬝ᵥ Q (F.flow t x) *ᵥ w)) := by
  obtain ⟨D, hD⟩ := F.exists_gappedFlow_of_isBorelAnosov h hL hLM
  obtain ⟨Q, hQc, hQp, hQ⟩ := D.exists_form
  obtain ⟨C, hC⟩ := D.exists_contraction hQc hQp hQ
  have hflow : D.flow = F.flow := by rw [hD]; rfl
  rw [hflow] at hC
  rw [hD] at hQ
  have key : ∀ x, IsTransverse (boundaryFlag S ρ (e x).1) (boundaryFlag S ρ (e x).2) ∧
      pairLine (boundaryFlag S ρ (e x).1) (boundaryFlag S ρ (e x).2) = fun i => D.line i x :=
    fun x => by
      obtain ⟨r, hr⟩ := Quot.exists_rep (e x).1
      obtain ⟨r', hr'⟩ := Quot.exists_rep (e x).2
      rw [← hr, ← hr']
      exact pairLine_boundaryFlag hG h hL hLM hD (he x r hr) (he' x r' hr')
  refine ⟨fun x => (key x).1, Q, D.rate, C, D.rate_pos, hQc, hQp,
    fun g A hA hA' x => hQ ⟨(g, A), hA, hA'⟩ x, fun x => ?_⟩
  rw [(key x).2]
  exact hC x

end FurtherNotions.FlowSpace
