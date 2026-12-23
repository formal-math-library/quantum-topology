/-
Invariants of paths of a punctured surface on the boundary arcs of an integer function.
-/
import Canon.Lemmas.FloerAnalysis.CLS.SurfaceWindings

/-!
# Windings and boundary arcs

Let an integer function on a closed surface be locally constant off closed curves and jump across
the `i`-th one by the passages of an arc from the angle `s i` to `t i`.  In the surface without
finitely many points off the curves these arcs are homologous to the small circles round the
points, each as often as the value there: subtracting from the function these values on the small
discs leaves a function of compact support.  For the angle of a function without zeros off the
points this says that its windings, weighted by the values, are its increases along the arcs.
With `s i = 0`, `t i = 2 π A i` these are the statements about whole circles.

## Main results

* `FloerTheory.TorsionNonvanishing.sum_arc_eq_sum_circle`: additive invariants of paths.
* `FloerTheory.TorsionNonvanishing.sum_winding_mul_eq_sum_angle`: the windings.
-/

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open Set Filter Topology Metric Function HeegaardFloer HeegaardFloer.CurveFamily
  HeegaardFloer.ModelDisk FloerAnalysis
open scoped Manifold Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

open scoped Classical in
/-- **Arcs and small circles.**  An additive invariant of paths of a closed surface without
finitely many points takes on the arcs of the jumps of an integer function the sum of its values
on small circles round the points, weighted by the values of the function there. -/
theorem sum_arc_eq_sum_circle [CompactSpace S] {ι : Type*} [Fintype ι] {c : ι → Circle → S}
    (hc : IsArrangement c) {g : S → ℤ} (hg : ∀ p ∉ ⋃ i, range (c i), ∀ᶠ z in 𝓝 p, g z = g p)
    {s t : ι → ℝ}
    (hjump : ∀ i θ, (∀ j, j ≠ i → c i (Circle.exp θ) ∉ range (c j)) →
      (∀ m : ℤ, θ ≠ s i + m * (2 * π)) → (∀ m : ℤ, θ ≠ t i + m * (2 * π)) →
      HasJump g (c i) θ (crossCount θ (s i) (t i)))
    {P : Finset S} {r : S → ℝ}
    (hr : ∀ q ∈ P, 0 < r q ∧ closedBall (chartAt ℂ q q) (r q) ⊆ (chartAt ℂ q).target)
    (hdisj : (P : Set S).PairwiseDisjoint
      fun q => (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q))
    (hdc : ∀ q ∈ P, ∀ i,
      Disjoint ((chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q)) (range (c i)))
    {U : TopologicalSpace.Opens S} (hU : (U : Set S) = (P : Set S)ᶜ) {γ : ι ⊕ P → Circle → U}
    (hγc : ∀ i z, (γ (.inl i) z : S) = c i z)
    (hγq : ∀ (q : P) z, (γ (.inr q) z : S) = coordCircle (q : S) (r q) z)
    (hγ : ∀ k, Continuous (γ k)) {G : Type*} [AddCommGroup G] {Θ : ∀ ⦃x y : U⦄, Path x y → G}
    (hΘ : IsPathInvariant Θ) :
    ∑ i, Θ (curvePath (γ (.inl i)) (hγ _) (s i) (t i)) =
      ∑ q : P, g q • Θ (curvePath (γ (.inr q)) (hγ _) 0 (2 * π)) := by
  set φ := fun q : S => chartAt ℂ q
  set K : S → Set S := fun q => (φ q).symm '' closedBall (φ q q) (r q)
  have hcK : ∀ (q : P) z, coordCircle (q : S) (r q) z ∈ K q := fun q z =>
    ⟨_, coordCircle_mem_closedBall _ (hr q q.2).1.le z, rfl⟩
  have hqK : ∀ q ∈ P, q ∈ K q := fun q hq =>
    ⟨_, mem_closedBall_self (hr q hq).1.le, (φ q).left_inv (mem_chart_source ℂ q)⟩
  have hKc : ∀ q ∈ P, IsClosed (K q) := fun q hq =>
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((φ q).continuousOn_symm.mono (hr q hq).2)).isClosed
  -- near a point in no other disc the function less the values on the discs
  set F : S → ℤ := fun p => g p - ∑ q ∈ P, g q * (1 - outside q (r q) p)
  have hin : ∀ q ∈ P, ∀ p ∈ K q, g p = g q := fun q hq p hp => by
    refine ((convex_closedBall _ (r q)).isPreconnected.image _
      ((φ q).continuousOn_symm.mono (hr q hq).2)).constant (fun z hz => ?_) hp (hqK q hq)
    refine (continuousAt_const.congr (f := fun _ => g z) ?_).continuousWithinAt
    refine (hg z fun hu => ?_).mono fun w hw => hw.symm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    exact Set.disjoint_left.1 (hdc q hq i) hz hi
  have hFout : ∀ p, (∀ q ∈ P, p ∉ K q) → F p = g p := fun p hp => by
    simp only [F]
    rw [Finset.sum_eq_zero fun q hq => by rw [outside, if_neg (hp q hq), sub_self, mul_zero],
      sub_zero]
  have hFin : ∀ q ∈ P, ∀ p, (∀ q' ∈ P, q' ≠ q → p ∉ K q') →
      F p = g p - g q * (1 - outside q (r q) p) := fun q hq p hp => by
    simp only [F]
    rw [Finset.sum_eq_single_of_mem q hq fun q' hq' hne => by
      rw [outside, if_neg (hp q' hq' hne), sub_self, mul_zero]]
  have hF0 : ∀ q ∈ P, ∀ p ∈ K q, F p = 0 := fun q hq p hp => by
    rw [hFin q hq p fun q' hq' hne h => Set.disjoint_left.1 (hdisj hq' hq hne) h hp,
      hin q hq p hp, outside, if_pos hp]
    ring
  -- the curves, in the surface and without the points
  set e : ι ⊕ P → Circle → S := fun k z => (γ k z : S) with he
  have hrange : ∀ (q : P) i, Disjoint (range (e (.inl i))) (range (e (.inr q))) := fun q i => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    simp only [e, hγc, hγq] at hw
    exact Set.disjoint_left.1 (hdc q q.2 i) (hcK q w) (hw ▸ mem_range_self z)
  have harr : IsArrangement γ := by
    refine ⟨fun k z z' h => ?_, fun k => ?_, fun k z => ?_, fun k k' hkk => ?_⟩
    · replace h : e k z = e k z' := congrArg Subtype.val h
      rcases k with i | q <;> simp only [e, hγc, hγq] at h
      exacts [hc.injective i h, injective_coordCircle (hr q q.2).1 (hr q q.2).2 h]
    · refine fun x => (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := U)
        (fun θ : ℝ => γ k (Circle.exp θ)) univ x).1 ?_
      have hk : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => e k (Circle.exp θ) := by
        rcases k with i | q
        · simpa only [e, hγc] using hc.contMDiff i
        · simpa only [e, hγq] using contMDiff_coordCircle (hr q q.2).1.le (hr q q.2).2
      exact hk x
    · have hv : velocity (γ k) z = velocity (e k) z := rfl
      rw [hv]
      rcases k with i | q
      · rw [show e (.inl i) = c i from funext (hγc i)]
        exact hc.velocity_ne_zero i z
      · rw [show e (.inr q) = coordCircle (q : S) (r q) from funext (hγq q)]
        exact velocity_coordCircle_ne_zero (hr q q.2).1 (hr q q.2).2 z
    · suffices (range (e k) ∩ range (e k')).Finite by
        refine (this.preimage Subtype.val_injective.injOn).subset ?_
        rintro _ ⟨⟨z, rfl⟩, z', h⟩
        exact ⟨⟨z, rfl⟩, z', congrArg Subtype.val h⟩
      rcases k with i | q <;> rcases k' with i' | q'
      · simp only [e, hγc]
        exact hc.finite_inter fun h => hkk (congrArg Sum.inl h)
      · exact finite_empty.subset (hrange q' i).inter_eq.subset
      · exact finite_empty.subset (hrange q i').symm.inter_eq.subset
      · refine finite_empty.subset ?_
        rintro _ ⟨⟨z, rfl⟩, w, hw⟩
        simp only [e, hγq] at hw
        exact Set.disjoint_left.1 (hdisj q'.2 q.2 fun h => hkk
            (congrArg Sum.inr (Subtype.ext h.symm)))
          (hw ▸ hcK q' w) (hcK q z)
  have hloc : ∀ p : U, (p ∉ ⋃ k, range (γ k)) → ∀ᶠ z : U in 𝓝 p, F z = F p := by
    intro p hp
    refine continuous_subtype_val.continuousAt.eventually (p := fun z : S => F z = F p) ?_
    have hgp := hg p fun h => hp <| by
      obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨.inl i, z, Subtype.ext ((hγc i z).trans hz)⟩
    have hev : ∀ q ∈ P, ∀ᶠ z in 𝓝 (p : S), z ∈ K q ↔ (p : S) ∈ K q := fun q hq => by
      refine eventually_mem_coordDisc (hr q hq).1 (hr q hq).2 fun ⟨z, hz⟩ => hp ?_
      exact mem_iUnion.2 ⟨.inr ⟨q, hq⟩, z, Subtype.ext ((hγq ⟨q, hq⟩ z).trans hz)⟩
    filter_upwards [hgp, P.eventually_all.2 hev] with z hz hz'
    simp only [F, hz]
    exact congrArg (g p - ·) (Finset.sum_congr rfl fun q hq =>
      congrArg (fun x => g q * (1 - x)) (if_congr (hz' q hq) rfl rfl))
  have hsupp : IsCompact (closure {p : U | (p ∉ ⋃ k, range (γ k)) ∧ F p ≠ 0}) := by
    set O : Set S := ⋃ q ∈ P, (φ q).symm '' ball (φ q q) (r q)
    have hOo : IsOpen O := isOpen_biUnion fun q hq =>
      (φ q).isOpen_image_symm_of_subset_target isOpen_ball
        (ball_subset_closedBall.trans (hr q hq).2)
    have hOU : Oᶜ ⊆ U := fun p hp => by
      rw [hU]
      exact fun (hpP : p ∈ P) => hp (mem_iUnion₂.2
        ⟨p, hpP, _, mem_ball_self (hr p hpP).1, (φ p).left_inv (mem_chart_source ℂ p)⟩)
    refine IsCompact.of_isClosed_subset (s := (Subtype.val : U → S) ⁻¹' Oᶜ) ?_ isClosed_closure
      (closure_minimal (fun p hp hmem => hp.2 ?_)
        (hOo.isClosed_compl.preimage continuous_subtype_val))
    · refine Subtype.isCompact_iff.2 ?_
      rw [image_preimage_eq_of_subset fun z hz => ⟨⟨z, hOU hz⟩, rfl⟩]
      exact hOo.isClosed_compl.isCompact
    · obtain ⟨q, hq, hqm⟩ := mem_iUnion₂.1 hmem
      exact hF0 q hq p (image_mono ball_subset_closedBall hqm)
  have hcount : ∀ (θ : ℝ) (m : ℤ), crossCount θ 0 (2 * π * m) = m := fun θ m => by
    rw [crossCount, show (2 * π * m - θ) / (2 * π) = (0 - θ) / (2 * π) + m by
      field_simp; ring, Int.floor_add_intCast]
    ring
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝 0) :=
    (continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds
  have hjumpF : ∀ k θ, (∀ k', k' ≠ k → γ k (Circle.exp θ) ∉ range (γ k')) →
      (∀ m : ℤ, θ ≠ Sum.elim s (fun _ : P => 0) k + m * (2 * π)) →
      (∀ m : ℤ, θ ≠ Sum.elim t (fun q : P => 2 * π * ((-g q : ℤ) : ℝ)) k + m * (2 * π)) →
      HasJump (fun p : U => F p) (γ k) θ (crossCount θ (Sum.elim s (fun _ : P => 0) k)
        (Sum.elim t (fun q : P => 2 * π * ((-g q : ℤ) : ℝ)) k)) := by
    intro k θ hoth hs ht
    rw [hasJump_coe_iff U (γ k) F θ]
    rcases k with i | q
    · rw [show (fun z => (γ (.inl i) z : S)) = c i from funext (hγc i)]
      have hout : ∀ᶠ ε : ℝ in 𝓝 0, F (sidePoint (c i) θ ε) = g (sidePoint (c i) θ ε) :=
        ((tendsto_sidePoint (c i) θ).eventually (P.eventually_all.2 fun q hq =>
          (hKc q hq).isOpen_compl.eventually_mem fun hz =>
            Set.disjoint_left.1 (hdc q hq i) hz (mem_range_self _))).mono fun ε hε => hFout _ hε
      filter_upwards [hjump i θ (fun j hj ⟨z, hz⟩ => hoth (.inl j) (fun h => hj (Sum.inl.inj h))
          ⟨z, Subtype.ext ((hγc j z).trans (hz.trans (hγc i _).symm))⟩) hs ht,
        hout.filter_mono nhdsWithin_le_nhds, hneg.eventually hout] with ε e₀ e₁ e₂
      rw [e₁, e₂]
      exact e₀
    · rw [show (fun z => (γ (.inr q) z : S)) = coordCircle (q : S) (r q) from funext (hγq q),
        Sum.elim_inr, Sum.elim_inr, hcount]
      set cq := coordCircle (q : S) (r q)
      have hnc : cq (Circle.exp θ) ∉ ⋃ i, range (c i) := fun hu => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hu
        exact Set.disjoint_left.1 (hdc _ q.2 i) (hcK q _) hi
      have hnear : ∀ᶠ p in 𝓝 (cq (Circle.exp θ)), ∀ q' ∈ P, q' ≠ (q : S) → p ∉ K q' :=
        P.eventually_all.2 fun q' hq' => by
          by_cases h : q' = (q : S)
          · exact Eventually.of_forall fun _ h' => absurd h h'
          · exact ((hKc q' hq').isOpen_compl.eventually_mem fun hz =>
              Set.disjoint_left.1 (hdisj hq' q.2 h) hz (hcK q _)).mono fun _ hp _ => hp
      have hval : ∀ᶠ ε : ℝ in 𝓝 0, F (sidePoint cq θ ε) =
          g q * outside (q : S) (r q) (sidePoint cq θ ε) :=
        ((tendsto_sidePoint cq θ).eventually (hnear.and (hg _ hnc))).mono fun ε hε => by
          rw [hFin q q.2 _ hε.1, hε.2, hin q q.2 _ (hcK q _)]
          ring
      filter_upwards [hasJump_outside (hr q q.2).1 (hr q q.2).2 θ,
        hval.filter_mono nhdsWithin_le_nhds, hneg.eventually hval] with ε e₀ e₁ e₂
      rw [e₁, e₂, ← mul_sub, e₀, mul_neg_one]
  have hzero := harr.sum_curvePath_eq_zero hΘ hloc hsupp hjumpF
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hΘ.curvePath_two_pi_mul,
    neg_zsmul, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] at hzero
  exact hzero

/-- The increase of an angle along an arc of a closed curve, in either direction. -/
theorem angleChange_curvePath_eq {X : Type*} [TopologicalSpace X] (f : C(X, Circle))
    {c : Circle → X} (hc : Continuous c) {ϑ : ℝ → ℝ} (hϑ : Continuous ϑ)
    (he : ∀ u, Complex.exp (ϑ u * Complex.I) = f (c (Circle.exp u))) (s t : ℝ) :
    angleChange f (curvePath c hc s t) = ϑ t - ϑ s := by
  rw [angleChange_eq f _ (L := fun u : unitInterval => ϑ ((1 - (u : ℝ)) * s + u * t))
    (by fun_prop) fun u => Subtype.ext (by rw [Circle.coe_exp, he]; rfl)]
  simp

open scoped Classical in
/-- **Windings are increases along the arcs.**  For a function without zeros off finitely many
points the windings round them, weighted by an integer function, are the increases of its angle
along the arcs of the jumps of that function. -/
theorem sum_winding_mul_eq_sum_angle [CompactSpace S] {ι : Type*} [Fintype ι] {c : ι → Circle → S}
    (hc : IsArrangement c) {g : S → ℤ} (hg : ∀ p ∉ ⋃ i, range (c i), ∀ᶠ z in 𝓝 p, g z = g p)
    {s t : ι → ℝ}
    (hjump : ∀ i θ, (∀ j, j ≠ i → c i (Circle.exp θ) ∉ range (c j)) →
      (∀ m : ℤ, θ ≠ s i + m * (2 * π)) → (∀ m : ℤ, θ ≠ t i + m * (2 * π)) →
      HasJump g (c i) θ (crossCount θ (s i) (t i)))
    {P : Finset S} {h : S → ℂ} (hh : ContinuousOn h (P : Set S)ᶜ) (h0 : ∀ p ∉ P, h p ≠ 0)
    {r : S → ℝ} {n : S → ℤ}
    (hr : ∀ q ∈ P, 0 < r q ∧ closedBall (chartAt ℂ q q) (r q) ⊆ (chartAt ℂ q).target)
    (hdisj : (P : Set S).PairwiseDisjoint
      fun q => (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q))
    (hdc : ∀ q ∈ P, ∀ i,
      Disjoint ((chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q)) (range (c i)))
    (hn : ∀ q ∈ P,
      HasWinding (fun z => h ((chartAt ℂ q).symm (chartAt ℂ q q + r q * z))) (n q))
    {ϑ : ι → ℝ → ℝ} (hϑ : ∀ i, Continuous (ϑ i))
    (hang : ∀ i θ, Complex.exp (ϑ i θ * Complex.I) =
      h (c i (Circle.exp θ)) / ‖h (c i (Circle.exp θ))‖) :
    2 * π * ((∑ q ∈ P, n q * g q : ℤ) : ℝ) = ∑ i, (ϑ i (t i) - ϑ i (s i)) := by
  set U : TopologicalSpace.Opens S := ⟨(P : Set S)ᶜ, P.finite_toSet.isClosed.isOpen_compl⟩
  set K : S → Set S := fun q => (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q)
  have hqK : ∀ q ∈ P, q ∈ K q := fun q hq => ⟨_, mem_closedBall_self (hr q hq).1.le,
    (chartAt ℂ q).left_inv (mem_chart_source ℂ q)⟩
  have hcU : ∀ i z, c i z ∈ U := fun i z (hz : c i z ∈ P) =>
    Set.disjoint_left.1 (hdc _ hz i) (hqK _ hz) (mem_range_self z)
  have hqU : ∀ (q : P) z, coordCircle (q : S) (r q) z ∈ U := fun ⟨q, hq⟩ z hz => by
    have he : coordCircle q (r q) z = q := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hz hq hne) (hqK _ hz)
        ⟨_, coordCircle_mem_closedBall q (hr q hq).1.le z, rfl⟩
    have := ((mem_range_coordCircle_iff (hr q hq).1 (hr q hq).2).1 ⟨z, he⟩).2
    rw [sub_self, norm_zero] at this
    exact (hr q hq).1.ne this
  set γ : ι ⊕ P → Circle → U := Sum.elim (fun i z => ⟨c i z, hcU i z⟩)
    fun q z => ⟨coordCircle (q : S) (r q) z, hqU q z⟩
  have hγ : ∀ k, Continuous (γ k) := by
    rintro (i | q)
    exacts [(hc.continuous i).subtype_mk _,
      ((isQuotientMap_exp.continuous_iff (g := coordCircle (q : S) (r q))).2
        (contMDiff_coordCircle (hr q q.2).1.le (hr q q.2).2).continuous).subtype_mk _]
  set G : C(U, Circle) :=
    ⟨fun p => ⟨h p / ‖h p‖, mem_sphere_zero_iff_norm.2 (by simp [h0 _ p.2])⟩,
      ((hh.comp_continuous continuous_subtype_val fun p => p.2).div
        (Complex.continuous_ofReal.comp
          (hh.comp_continuous continuous_subtype_val fun p => p.2).norm)
        fun p => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 _ p.2))).subtype_mk _⟩
  have hrel := sum_arc_eq_sum_circle hc hg hjump hr hdisj hdc (U := U) rfl (γ := γ)
    (fun _ _ => rfl) (fun _ _ => rfl) hγ (isPathInvariant_angleChange G)
  have hround : ∀ q : P, angleChange G (curvePath (γ (.inr q)) (hγ _) 0 (2 * π)) =
      2 * π * (n q : ℝ) := fun q => by
    obtain ⟨ϑ₁, ϑ₂, c₁, c₂, h₁, h₂, hnq⟩ := hn q q.2
    have hΘ := isPathInvariant_angleChange G
    have e₁ := angleChange_curvePath G (hγ (.inr q)) neg_pi_div_two_le_pi_div_two c₁
      fun u hu => (h₁ u hu).trans (by simp [G, γ, coordCircle, Circle.coe_exp]; rfl)
    have e₂ := angleChange_curvePath G (hγ (.inr q)) pi_div_two_le_three_pi_div_two c₂
      fun u hu => (h₂ u hu).trans (by simp [G, γ, coordCircle, Circle.coe_exp]; rfl)
    have hp := primitive_add_two_pi (hγ (.inr q)) hΘ (-(π / 2))
    rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring] at hp
    rw [curvePath_eq_primitive _ hΘ] at e₁ e₂
    linarith
  rw [Finset.sum_congr rfl fun i _ => angleChange_curvePath_eq G (hγ (.inl i)) (hϑ i)
      (fun u => hang i u) (s i) (t i), Finset.sum_congr rfl fun q _ => congrArg _ (hround q)]
    at hrel
  rw [hrel, ← Finset.sum_coe_sort P]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [zsmul_eq_mul]; ring

end FloerTheory.TorsionNonvanishing
