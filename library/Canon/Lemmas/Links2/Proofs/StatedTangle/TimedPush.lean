/-
Pushing the arcs of a tangle inwards for a given time along each arc.
-/
import Canon.Bridge.Proofs.Skein.Marked.GoodPush
import Canon.Lemmas.Links2.Proofs.StatedTangle.Curves

/-!
# Timed pushes of the arcs of a tangle

An inward push of the surface moves the arcs of a germ of a tangle, for a time which depends on the
parameter of the arc and vanishes at its two ends.  Short pushes keep families of germs of tangles,
and the pushed arcs enter the surface transversally when the time grows away from the ends.

## Main results

* `Published2.Links.StatedTangle.exists_pos_forall_isTangleGerm_timedPush`: short pushes keep
  families of germs.
* `Published2.Links.StatedTangle.bandVel_timedPush_ne_zero`,
  `Published2.Links.StatedTangle.entersAcross_timedPush`: pushed arcs enter transversally.
-/

noncomputable section

open Set Filter Function Manifold Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {f : Fin m → ℝ → ℝ}

/-- **Small pushes keep families of germs of tangles.**  Let the maps `Ψ (t, ·)` of the surface
keep interior points in the interior, with `Ψ (0, ·)` the identity.  Then all members of a family of
germs of tangles stay germs of tangles when their arcs are pushed by `Ψ` for small multiples of a
time which vanishes at their ends.  The set `X u` of the points at which the arcs may end can depend
on the time `u`. -/
theorem exists_pos_forall_isTangleGerm_timedPush [T2Space F] {Ψ : EuclideanHalfSpace 1 × F → F}
    (hΨ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ) (h0 : ∀ x, Ψ (halfLineMk 0, x) = x)
    (hint : ∀ t x, (𝓡∂ 2).IsInteriorPoint x → (𝓡∂ 2).IsInteriorPoint (Ψ (t, x))) {X : ℝ → Set F}
    {C : ℝ → Fin n → ℝ × ℝ → F × ℝ} {A : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (hC : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ fun q : ℝ × ℝ × ℝ => C q.1 i q.2)
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => A q.1 j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleGerm (𝓡∂ 2) (X u) (C u) (A u))
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hf0 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f j t)
    (hfe : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), f j t = 0) :
    ∃ κ > 0, ∀ ε : ℝ, |ε| ≤ κ → ∀ u ∈ Icc (0 : ℝ) 1,
      IsTangleGerm (𝓡∂ 2) (X u) (C u) fun j => timedPush Ψ (fun p => ε ^ 2 * f j p.1) (A u j) := by
  set D : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hD
  set Φ : Fin m → (ℝ × ℝ) × ℝ × ℝ → F × ℝ := fun j x =>
    timedPush Ψ (fun p => x.1.1 ^ 2 * f j p.1) (A x.1.2 j) x.2 with hΦ
  have hsm : ∀ j, ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ (Φ j) (univ ×ˢ D) := by
    intro j
    have hA' : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞
        (fun x : (ℝ × ℝ) × ℝ × ℝ => A x.1.2 j x.2) (univ ×ˢ D) :=
      (hA j).comp (contDiff_fst.snd.prodMk contDiff_snd).contMDiff.contMDiffOn
        fun x hx => ⟨mem_univ _, hx.2⟩
    have hT : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ × ℝ => x.1.1 ^ 2 * f j x.2.1 :=
      (contDiff_fst.fst.pow 2).mul ((hf j).comp contDiff_snd.fst)
    exact contMDiffOn_timedPush hΨ (T := fun x p => x.1.1 ^ 2 * f j p.1) hT.contDiffOn
      (fun x hx => mul_nonneg (sq_nonneg _) (hf0 j _ hx.2.1)) hA'
  have hΦ0 : ∀ j (u : ℝ) p, Φ j ((0, u), p) = A u j p := fun j u p =>
    timedPush_of_eq_zero h0 (A u j) (by simp)
  have hcore : IsCompact (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) := isCompact_Icc.prod isCompact_singleton
  -- the differentials
  have hinj0 : ∀ j, ∀ x ∈ ({0} ×ˢ Icc 0 1 : Set (ℝ × ℝ)) ×ˢ (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)),
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) (fun q : ℝ × ℝ => Φ j (x.1, q))
        D x.2) := by
    rintro j ⟨⟨e, u⟩, t, s⟩ ⟨⟨he, hu⟩, ht, hs⟩
    obtain rfl : e = 0 := he
    obtain rfl : s = 0 := hs
    show Injective (mfderivWithin _ _ (fun q : ℝ × ℝ => Φ j ((0, u), q)) D (t, 0))
    rw [show (fun q : ℝ × ℝ => Φ j ((0, u), q)) = A u j from funext (hΦ0 j u)]
    exact (h u hu).injective_mfderivWithin j t ht
  choose δ hδ0 hδ using fun j => exists_pos_forall_injective_mfderivWithin_slice_prod
    uniqueDiffOn_strip (hsm j) ((isCompact_singleton.prod isCompact_Icc).prod hcore)
    (fun x hx => ⟨mem_univ _, hx.2.1, mem_univ _⟩) (hinj0 j)
  -- the arcs among themselves
  obtain ⟨η, hη0, hη⟩ := exists_pos_forall_eq_slice_prod uniqueDiffOn_strip convex_strip hsm
    (K := (Icc (-1) 1 ×ˢ Icc 0 1) ×ˢ (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)))
    ((isCompact_Icc.prod isCompact_Icc).prod hcore) (fun x hx => ⟨mem_univ _, hx.2.1, mem_univ _⟩)
    (h := fun x => |x.1.1|) continuous_fst.fst.abs
    (by
      rintro i j ⟨⟨e, u⟩, t, s⟩ ⟨⟨-, hu⟩, ht, hs⟩ ⟨⟨e', u'⟩, t', s'⟩ ⟨-, ht', hs'⟩ he he' h1 heq
      obtain rfl : e = 0 := abs_nonpos_iff.1 he
      obtain rfl : e' = 0 := abs_nonpos_iff.1 he'
      obtain rfl : u = u' := (Prod.ext_iff.1 h1).2
      obtain rfl : s = 0 := hs
      obtain rfl : s' = 0 := hs'
      rw [hΦ0, hΦ0] at heq
      obtain ⟨rfl, rfl⟩ := (h u hu).arc_injective i j t ht t' ht' heq
      exact ⟨rfl, rfl⟩)
    (by
      rintro j ⟨⟨e, u⟩, p⟩ ⟨⟨-, hu⟩, hp⟩ he
      exact hinj0 j _ ⟨⟨abs_nonpos_iff.1 he, hu⟩, hp⟩)
  -- the arcs and the closed components
  set Z : Set ((ℝ × ℝ) × ℝ × ℝ) := (Icc (-1) 1 ×ˢ Icc 0 1) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) with hZ
  have hZc : IsCompact Z :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  set S : Set ((ℝ × ℝ) × ℝ × ℝ) := ⋃ i, ⋃ j,
    Z ∩ (fun z => (Φ j (z.1, z.2.1, 0), C z.1.2 i (z.2.2, 0))) ⁻¹' diagonal (F × ℝ) with hS
  have hScl : IsClosed S := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    (((hsm j).continuousOn.comp (f := fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1, z.2.1, (0 : ℝ)))
      (by fun_prop) fun z hz => ⟨mem_univ _, hz.2.1, mem_univ _⟩).prodMk
      ((hC i).continuous.comp
        (continuous_fst.snd.prodMk
          (continuous_snd.snd.prodMk continuous_const))).continuousOn).preimage_isClosed_of_isClosed
      hZc.isClosed isClosed_diagonal
  have hSc : IsCompact ((fun z : (ℝ × ℝ) × ℝ × ℝ => z.1.1) '' S) :=
    (hZc.of_isClosed_subset hScl
      (iUnion₂_subset fun _ _ => inter_subset_left)).image continuous_fst.fst
  have hS0 : (0 : ℝ) ∉ (fun z : (ℝ × ℝ) × ℝ × ℝ => z.1.1) '' S := by
    rintro ⟨⟨⟨e, u⟩, t, s⟩, hz, rfl : e = 0⟩
    obtain ⟨i, j, ⟨⟨-, hu⟩, ht, -⟩, heq⟩ := mem_iUnion₂.1 hz
    replace heq : Φ j ((0, u), t, 0) = C u i (s, 0) := heq
    rw [hΦ0] at heq
    exact (h u hu).closed_ne_arc i s j t ht heq.symm
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.isOpen_iff.1 hSc.isClosed.isOpen_compl 0 hS0
  -- one bound
  obtain ⟨κ, ⟨⟨hκ0, hκ1⟩, hκη, hκρ⟩, hκδ⟩ : ∃ κ : ℝ,
      ((0 < κ ∧ κ ≤ 1) ∧ κ ≤ η ∧ κ < ρ) ∧ ∀ j, κ < δ j := by
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), (x ≤ 1 ∧ x ≤ η ∧ x < ρ) ∧ ∀ j, x < δ j :=
      nhdsWithin_le_nhds (((eventually_le_nhds zero_lt_one).and ((eventually_le_nhds hη0).and
        (eventually_lt_nhds hρ0))).and (eventually_all.2 fun j => eventually_lt_nhds (hδ0 j)))
    obtain ⟨κ, hκ, ⟨a, b, c⟩, d⟩ := (h1.and h2).exists
    exact ⟨κ, ⟨⟨hκ, a⟩, b, c⟩, d⟩
  refine ⟨κ, hκ0, fun ε hε u hu => ?_⟩
  have hεI : ε ∈ Icc (-1 : ℝ) 1 := abs_le.1 (hε.trans hκ1)
  have hg := h u hu
  -- the ends stay in place
  have hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s,
      timedPush Ψ (fun p => ε ^ 2 * f j p.1) (A u j) (t, s) = A u j (t, s) :=
    fun j t ht s => timedPush_of_eq_zero h0 (A u j) (by rw [hfe j t ht, mul_zero])
  refine ⟨hg.closed, fun j => KRel.contMDiffOn_slice_prod (hsm j) (ε, u), fun j t ht => ?_,
    fun j j' t ht t' ht' e => ?_, fun i s j t ht e => ?_, fun j t ht s => ?_, fun j t ht s => ?_,
    fun j t ht => ?_, fun j j' t ht t' ht' => ?_⟩
  · exact hδ j ((ε, u), t, 0) ⟨Metric.mem_thickening_iff.2
      ⟨((0, u), t, 0), ⟨⟨rfl, hu⟩, ht, rfl⟩,
        by simpa [Prod.dist_eq, hδ0 j] using hε.trans_lt (hκδ j)⟩, mem_univ _, ht, mem_univ _⟩
  · have := hη j j' ((ε, u), t, 0) ⟨⟨hεI, hu⟩, ht, rfl⟩ ((ε, u), t', 0) ⟨⟨hεI, hu⟩, ht', rfl⟩
      (hε.trans hκη) (hε.trans hκη) rfl e
    exact ⟨this.1, congrArg (fun x : (ℝ × ℝ) × ℝ × ℝ => x.2.1) this.2⟩
  · refine hρ (show ε ∈ Metric.ball 0 ρ by simpa using hε.trans_lt hκρ)
      ⟨((ε, u), t, Int.fract s), mem_iUnion₂.2 ⟨i, j, ⟨⟨hεI, hu⟩, ht, Int.fract_nonneg s,
        (Int.fract_lt_one s).le⟩, ?_⟩, rfl⟩
    show Φ j ((ε, u), t, 0) = C u i (Int.fract s, 0)
    rw [← apply_add_int_of_periodic (hg.closed.2.1 i) ⌊s⌋, Int.fract_add_floor]
    exact e.symm
  · by_cases he : t = 0 ∨ t = 1
    · rw [hend j t he]
      exact hg.mem_boundary_iff j t ht s
    · refine iff_of_false (fun hb => ?_) he
      have h1 : A u j (t, s) ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) := fun h1 =>
        he ((hg.mem_boundary_iff j t ht s).1 h1)
      rw [ModelWithCorners.boundary_of_boundaryless_right] at h1 hb
      have h2 : (𝓡∂ 2).IsInteriorPoint (A u j (t, s)).1 :=
        ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h2 => h1 ⟨h2, mem_univ _⟩
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb.1 (hint _ _ h2)
  · rw [hend j t ht, hend j t ht]
    exact hg.end_vertical j t ht s
  · simp only [hend j t ht]
    exact hg.end_upward j t ht
  · rw [hend j t ht, hend j' t' ht']
    exact hg.end_height j j' t ht t' ht'

/-- **A pushed arc enters the surface transversally** at an end when the time of the push grows
away from the end, or does not decrease and the arc entered transversally before. -/
theorem bandVel_timedPush_ne_zero {Ψ : EuclideanHalfSpace 1 × F → F}
    (hΨ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ) (h0 : ∀ x, Ψ (halfLineMk 0, x) = x)
    {a : ℝ × ℝ → F × ℝ} (h : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ a bandRect) {b : Bool}
    (hb : (a (endTime b, 0)).1 ∈ (𝓡∂ 2).boundary F) {g : ℝ → ℝ}
    (hspeed : 0 < normalSpeed 2 Ψ (a (endTime b, 0)).1) (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t) (hge : g (endTime b) = 0)
    (hgd : 0 ≤ (1 - 2 * endTime b) * deriv g (endTime b))
    (hne : (1 - 2 * endTime b) * deriv g (endTime b) = 0 → (bandVel a (endTime b, 0)).1 0 ≠ 0) :
    (bandVel (timedPush Ψ (fun p => g p.1) a) (endTime b, 0)).1 0 ≠ 0 := by
  have hp : ((endTime b, 0) : ℝ × ℝ) ∈ bandRect :=
    ⟨endTime_mem_Icc b, by norm_num, zero_le_one⟩
  have hd : HasFDerivAt (fun q : ℝ × ℝ => g q.1)
      (deriv g (endTime b) • ContinuousLinearMap.fst ℝ ℝ ℝ) (endTime b, 0) :=
    ((hg.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt (endTime b, 0) hasFDerivAt_fst
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.1 := hg.comp contDiff_fst
  rw [bandVel_timedPush_normal hΨ h0 h hc.contDiffOn (fun q hq => hg0 _ hq.1) hp hge,
    hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_bandRect _ hp)]
  have hn := bandVel_normal_sign h hp hb
  rcases hgd.eq_or_lt with hz | hpos
  · have hz' : deriv g (endTime b) = 0 :=
      (mul_eq_zero.1 hz.symm).resolve_left (by cases b <;> norm_num [endTime])
    simpa [hz'] using hne hz.symm
  · have hpos := mul_pos hpos hspeed
    cases b <;> simp [endTime] at hn hpos ⊢ <;> intro hc <;> linarith

/-- **Pushed arcs enter the surface transversally**, when the time of the push grows away from the
ends. -/
theorem entersAcross_timedPush {Ψ : EuclideanHalfSpace 1 × F → F}
    (hΨ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ) (h0 : ∀ x, Ψ (halfLineMk 0, x) = x)
    {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hspeed : ∀ j b, 0 < normalSpeed 2 Ψ (a j (endTime b, 0)).1) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hf0 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f j t) (hfe : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), f j t = 0)
    (hfd : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), 0 < (1 - 2 * t) * deriv (f j) t) :
    EntersAcross fun j => timedPush Ψ (fun p => f j p.1) (a j) := fun j b =>
  bandVel_timedPush_ne_zero hΨ h0 (contMDiffOn_bandRect h j)
    (h.end_vertical j _ (endTime_mem_pair b) 0).2 (hspeed j b) (hf j) (hf0 j)
    (hfe j _ (endTime_mem_pair b)) (hfd j _ (endTime_mem_pair b)).le
    fun hz => absurd hz (hfd j _ (endTime_mem_pair b)).ne'

end Published2.Links.StatedTangle
