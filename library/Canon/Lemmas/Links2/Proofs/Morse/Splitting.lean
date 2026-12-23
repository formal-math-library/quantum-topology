/-
Pseudo-gradients and splittings of Morse functions in the proofs and in the official notions.
-/
import Canon.Bridge.Proofs.Export.Manifold.MorseSplitting
import Canon.Lemmas.Bordism.MorseSurfaceBottom
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.LinearField
import Canon.Lemmas.Links2.Proofs.Morse.MorseFunction
import Canon.Lemmas.Links2.Proofs.Morse.MorseLemma
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Knot.AdaptedFunction
import Canon.Published2.Dynamics.Connection
import Canon.Published2.MorseSplitting.LowerSide

/-!
# Pseudo-gradients and splittings

The official pseudo-gradient of a Morse function is its gradient in a Morse chart at each critical
point.  The proofs only ask that it vanishes there, which is weaker: twice a gradient will do.  But
by the lemma of Morse each field of the proofs becomes an official one by a change near the critical
points, away from the surfaces that split the function.  So the surfaces are the same, and their
lower sides, open in the proofs and closed in the official notion, correspond.

## Main results

* `Published2.Links.Morse.isPseudoGradient_iff`,
  `Published2.Links.Morse.exists_isPseudoGradient_eqOn`: pseudo-gradients.
* `Published2.Links.Morse.hasNoConnection_iff`: sets of zeros that no orbit connects.
* `Published2.Links.Morse.isLowCritical_iff`,
  `Published2.Links.Morse.isLowCritical_iff_of_isMorseFunction`: critical points of low index.
* `Published2.Links.Morse.isSplitting_iff`, `Published2.Links.Morse.exists_isSplitting_iff`:
  splittings.
* `Published2.Links.Morse.isSplittingSet_iff`,
  `Published2.Links.Morse.isLowerSide_iff`: lower sides.
-/

open Set Filter QuadraticMap QuadraticForm
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.Morse

section Field

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)}

/-- The official pseudo-gradients are those of the proofs which are the gradient of the function in
a Morse chart at each critical point, for a Morse function. -/
theorem isPseudoGradient_iff : Export.Manifold.IsPseudoGradient n f X ↔
    Canon.IsMorseFunction (𝓡 n) f ∧ Canon.IsPseudoGradient f X ∧
      ∀ p, Canon.IsCriticalPoint (𝓡 n) f p → ∃ e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M,
        ∃ ε : Fin n → ℝ, p ∈ e.source ∧ e p = 0 ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ x ∈ e.source,
          f x = f p + ∑ i, ε i * e x i ^ 2 ∧
            Canon.differential (𝓡 n) (𝓡 n) e x (X x) = WithLp.toLp 2 fun i => 2 * ε i * e x i :=
  ⟨fun h => ⟨isMorseFunction_iff.2 h.isMorseFunction, ⟨h.contMDiff_field, h.eq_zero, h.pos⟩,
    h.normal_form⟩, fun ⟨hf, hX, hn⟩ => ⟨isMorseFunction_iff.1 hf, hX.contMDiff_field, hX.pos, hn⟩⟩

/-- A Morse chart is a chart in which the function increases along the linear field. -/
theorem isNormalChart_of_isMorseChart {p : M} {i : ℕ}
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (h : Canon.IsMorseChart f p i φ) :
    Canon.IsNormalChart f p i φ where
  mem_atlas := h.1
  mem_source := h.2.1
  map_center := h.2.2.1
  not_critical _ hx hne hc := hne (h.eq_of_isCriticalPoint hx hc)
  fderiv_pos _ := h.fderiv_comp_symm_pos

/-- **Every pseudo-gradient of the proofs becomes an official one** by a change near the critical
points, when these are finitely many non-degenerate ones, as for a Morse function on a closed
manifold.  The field need not change on a given closed set without critical points. -/
theorem exists_isPseudoGradient_eqOn [T2Space M] [SigmaCompactSpace M]
    (hf : Canon.IsMorseFunction (𝓡 n) f) (hfin : {p | Canon.IsCriticalPoint (𝓡 n) f p}.Finite)
    (hX : Canon.IsPseudoGradient f X) {L : Set M} (hLc : IsClosed L)
    (hL : ∀ p, Canon.IsCriticalPoint (𝓡 n) f p → p ∉ L) :
    ∃ Y : M → EuclideanSpace ℝ (Fin n), Export.Manifold.IsPseudoGradient n f Y ∧ EqOn Y X L := by
  obtain ⟨U, hU, hdis⟩ := hfin.t2_separation
  choose i hi e he using fun q : {p // Canon.IsCriticalPoint (𝓡 n) f p} =>
    exists_hasMorseIndex hf.1 (hf.2 q.1 q.2)
  have ho : ∀ q : {p // Canon.IsCriticalPoint (𝓡 n) f p}, IsOpen (U q.1 ∩ Lᶜ) := fun q =>
    (hU q.1).2.inter hLc.isOpen_compl
  let e' := fun q : {p // Canon.IsCriticalPoint (𝓡 n) f p} => (e q).restr (U q.1 ∩ Lᶜ)
  have hs : ∀ q, (e' q).source = (e q).source ∩ (U q.1 ∩ Lᶜ) := fun q =>
    (e q).restr_source' _ (ho q)
  have he' : ∀ q, Canon.IsMorseChart f q.1 (i q) (e' q) := fun q =>
    (he q).restr (ho q) ⟨(hU q.1).1, hL _ q.2⟩ fun _ _ => rfl
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  choose K hKn hKc hKs using fun q => exists_mem_nhds_isClosed_subset
    ((e' q).open_source.mem_nhds (he' q).2.1)
  have hhalf : Canon.IsPseudoGradient f fun x => (2⁻¹ : ℝ) • X x :=
    ⟨hX.contMDiff_field.const_smul_section, fun p hp => by simp [hX.eq_zero p hp], fun x hx => by
      rw [map_smul]
      exact mul_pos (by norm_num) (hX.pos x hx)⟩
  obtain ⟨Z, hZ, hZL, hlin⟩ := HandleCalculus.exists_isLinearChart_of_finite hhalf hf hfin
    (fun q => isNormalChart_of_isMorseChart (he' q)) (fun q q' hne => by
      simp only [hs]
      exact (hdis q.2 q'.2 fun h => hne (Subtype.ext h)).mono (fun _ h => h.2.1) fun _ h => h.2.1)
    hKc hKs (fun q => mem_interior_iff_mem_nhds.2 (hKn q)) (L := L) fun q => by
      simp only [hs]
      exact Set.disjoint_left.2 fun x hx => hx.2.2
  refine ⟨fun x => (2 : ℝ) • Z x, isPseudoGradient_iff.2 ⟨hf,
    ⟨hZ.contMDiff_field.const_smul_section, fun p hp => by simp [hZ.eq_zero p hp], fun x hx => ?_⟩,
    fun p hp => ?_⟩, fun x hx => ?_⟩
  · rw [map_smul]
    exact mul_pos two_pos (hZ.pos x hx)
  · have hc := hlin ⟨p, hp⟩
    refine ⟨_, hc.mem_atlas, fun l => Canon.morseSign (i ⟨p, hp⟩) l, hc.mem_source, hc.map_center,
      fun l => (Canon.morseSign_eq_or _ l).symm, fun x hx => ⟨?_, PiLp.ext fun l => ?_⟩⟩
    · refine (he' ⟨p, hp⟩).2.2.2 x ?_
      rw [(e' _).restr_source' _ isOpen_interior] at hx
      exact hx.1
    · rw [map_smul]
      exact (congrArg (2 * ·) (hc.differential_apply x hx l)).trans (mul_assoc _ _ _).symm
  · simp [hZL hx]

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] in
/-- **Connections between the zeros of a field.**  No orbit runs from a zero of the field outside
`L` into one in `L`, in the sense of the proofs, exactly when the flow has no connection from the
first set of zeros to the second in the official sense. -/
theorem hasNoConnection_iff (φ : Flow ℝ M) (L : Set M) :
    Canon.HasNoConnection X φ L ↔
      Published2.Dynamics.HasNoConnection φ {a | X a = 0 ∧ a ∉ L} {b | X b = 0 ∧ b ∈ L} := by
  rw [Published2.Dynamics.HasNoConnection, Set.disjoint_left]
  exact ⟨fun h x ⟨a, ha, hxa⟩ ⟨b, hb, hxb⟩ => h x a b ha.1 hb.1 ha.2 hb.2 hxa hxb,
    fun h x a b ha hb haL hbL hxa hxb => h ⟨a, ⟨ha, haL⟩, hxa⟩ ⟨b, ⟨hb, hbL⟩, hxb⟩⟩

end Field

section Splitting

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {f : M → ℝ} {p : M}

/-- **Critical points of low index.**  A function on a three-manifold has at a critical point a
second derivative positive on a plane exactly when its negative has there index two or three. -/
theorem isLowCritical_iff : Canon.IsLowCritical f p ↔
    Manifold.IsCriticalPoint (𝓡 3) f p ∧ 2 ≤ Manifold.morseIndexB (𝓡 3) (fun x => -f x) p := by
  let Q : QuadraticForm ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.BilinMap.toQuadraticMap (Manifold.chartHessianB (𝓡 3) f p).toLinearMap₁₂
  have hQ : ∀ w, Q w = Canon.chartHessian (𝓡 3) f p w w := fun w => by
    rw [← Export.Manifold3.chartHessianB_eq_chartHessian]
    rfl
  have hpos : Manifold.morseIndexB (𝓡 3) (fun x => -f x) p = sigPos Q := by
    simpa using Manifold.morseIndex_const_sub f (I := 𝓡 3) (x := p)
      BoundarylessManifold.isInteriorPoint 0
  refine and_congr_right fun _ => ?_
  rw [hpos]
  constructor
  · rintro ⟨L, hL⟩
    have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv =>
      by_contra fun hne => by simpa [hv] using hL v hne
    have hle := le_sigPos_of_posDef (V := LinearMap.range L.toLinearMap) Q fun w hw => by
      obtain ⟨v, hv⟩ := LinearMap.mem_range.1 w.2
      rw [QuadraticMap.restrict_apply, hQ, ← hv]
      exact hL v fun h => hw (Subtype.ext (by simp [← hv, h]))
    rwa [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin] at hle
  · intro h
    obtain ⟨V, hV, hdef⟩ := exists_finrank_eq_sigPos_and_posDef Q
    obtain ⟨g, hg⟩ := finrank_le_iff_exists_linearMap.1
      (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ≤ Module.finrank ℝ V by
        rwa [finrank_euclideanSpace_fin, hV])
    refine ⟨LinearMap.toContinuousLinearMap (V.subtype ∘ₗ g), fun v hv => ?_⟩
    have := hdef (g v) fun h0 => hv (hg (h0.trans (map_zero g).symm))
    rwa [QuadraticMap.restrict_apply, hQ] at this

variable [IsManifold (𝓡 3) ∞ M] {X : M → EuclideanSpace ℝ (Fin 3)} {h : M → ℝ}

/-- The index of a Morse function at its critical points decides which of them are low. -/
theorem isLowCritical_iff_of_isMorseFunction (hf : Canon.IsMorseFunction (𝓡 3) f)
    (hp : Canon.IsCriticalPoint (𝓡 3) f p) :
    Canon.IsLowCritical f p ↔ Manifold.morseIndexB (𝓡 3) f p ≤ 1 :=
  Export.Manifold3.isLowCritical_iff hf.1 hp ((isMorseFunction_iff.1 hf).2 p hp)

/-- **Splittings.**  The official splittings are those of the proofs whose field is an official
pseudo-gradient. -/
theorem isSplitting_iff : Export.Manifold.IsSplitting f X h ↔
    Export.Manifold.IsPseudoGradient 3 f X ∧ Canon.IsSplitting f X h := by
  refine ⟨fun hs => ⟨hs.1, (isPseudoGradient_iff.1 hs.1).2.1, ⟨hs.2, hs.3⟩, fun p hp => ?_⟩,
    fun ⟨hX, hs⟩ => ⟨hX, hs.cut.1, hs.cut.2, fun p hp hi => ?_, fun p hp hi => ?_⟩⟩
  · rw [isLowCritical_iff_of_isMorseFunction (isPseudoGradient_iff.1 hs.1).1 hp]
    refine ⟨fun h0 => not_lt.1 fun hi => ?_, hs.neg_of_index_le_one p hp⟩
    exact h0.not_gt (hs.pos_of_two_le_index p hp hi)
  · exact (hs.neg_iff p hp).2
      ((isLowCritical_iff_of_isMorseFunction (isPseudoGradient_iff.1 hX).1 hp).2 hi)
  · refine (hs.cut.ne_zero_of_field_eq_zero (hX.eq_zero p hp)).lt_or_gt.resolve_left fun h0 => ?_
    have := (isLowCritical_iff_of_isMorseFunction (isPseudoGradient_iff.1 hX).1 hp).1
      ((hs.neg_iff p hp).1 h0)
    omega

/-- **The splitting surfaces are the same.**  For a Morse function with finitely many critical
points, as on a closed three-manifold, a function defines a splitting surface in the official sense
exactly when it does in the sense of the proofs. -/
theorem exists_isSplitting_iff [T2Space M] [SigmaCompactSpace M]
    (hf : Canon.IsMorseFunction (𝓡 3) f) (hfin : {p | Canon.IsCriticalPoint (𝓡 3) f p}.Finite) :
    (∃ X : M → EuclideanSpace ℝ (Fin 3), Export.Manifold.IsSplitting f X h) ↔
      ∃ X, Canon.IsSplitting f X h := by
  refine ⟨fun ⟨X, hX⟩ => ⟨X, (isSplitting_iff.1 hX).2⟩, fun ⟨X, hX⟩ => ?_⟩
  obtain ⟨Y, hY, hYX⟩ := exists_isPseudoGradient_eqOn hf hfin hX.pseudoGradient (L := {x | h x = 0})
    (isClosed_eq hX.cut.1.continuous continuous_const) fun p hp =>
      hX.cut.ne_zero_of_field_eq_zero (hX.pseudoGradient.eq_zero p hp)
  refine ⟨Y, isSplitting_iff.2 ⟨hY, (isPseudoGradient_iff.1 hY).2.1, ⟨hX.cut.1, fun x hx => ?_⟩,
    hX.neg_iff⟩⟩
  rw [hYX hx]
  exact hX.cut.2 x hx

omit [IsManifold (𝓡 3) ∞ M] in
/-- The two sides of a splitting surface: the open lower side is the interior of the closed one, and
the closed one is its closure, as zero is a regular value of the defining function. -/
theorem interior_closure_lowerSide (hh : Canon.IsFlowCut X h) :
    interior {x | h x ≤ 0} = {x | h x < 0} ∧ closure {x | h x < 0} = {x | h x ≤ 0} := by
  have hc := hh.1.continuous
  have hd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h x := fun x =>
    hh.1.mdifferentiableAt (by simp)
  have hle : {x | h x < 0} ⊆ {x | h x ≤ 0} := fun x (hx : h x < 0) => hx.le
  have hcrit : ∀ {x}, h x = 0 → ¬ Manifold.IsCriticalPoint (𝓡 3) h x := fun {x} hx hcx => by
    have h0 := hh.2 x hx
    rw [show Canon.differential (𝓡 3) 𝓘(ℝ, ℝ) h x = 0 from hcx.2] at h0
    exact lt_irrefl (0 : ℝ) h0
  constructor
  · refine Subset.antisymm (fun x hx => lt_of_le_of_ne
      (interior_subset (s := {x | h x ≤ 0}) hx : h x ≤ 0) fun h0 => hcrit h0
      ((Manifold.isCriticalPoint_const_sub_iff 0).1 (Manifold.isCriticalPoint_of_isLocalMin
        BoundarylessManifold.isInteriorPoint (mdifferentiableAt_const.sub (hd x)) ?_)))
      (interior_maximal hle (isOpen_lt hc continuous_const))
    filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
    rw [h0]
    exact sub_le_sub_left hy 0
  · refine Subset.antisymm (closure_minimal hle (isClosed_le hc continuous_const))
      fun x hx => by_contra fun hx' => ?_
    have h0 : h x = 0 := (hx : h x ≤ 0).antisymm (not_lt.1 fun h => hx' (subset_closure h))
    refine hcrit h0 (Manifold.isCriticalPoint_of_isLocalMin BoundarylessManifold.isInteriorPoint
      (hd x) ?_)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
    rw [h0]
    exact not_lt.1 fun h => hy (subset_closure h)

/-- **Lower sides.**  For a Morse function with finitely many critical points, as on a closed
three-manifold, the official lower sides are the closures of the open ones of the proofs. -/
theorem isLowerSide_iff [T2Space M] [SigmaCompactSpace M] (hf : Canon.IsMorseFunction (𝓡 3) f)
    (hfin : {p | Canon.IsCriticalPoint (𝓡 3) f p}.Finite) {W : Set M} :
    Published2.MorseSplitting.IsLowerSide f W ↔
      Canon.IsSplittingSet f (interior W) ∧ closure (interior W) = W := by
  constructor
  · rintro ⟨X, h, hs, rfl⟩
    obtain ⟨h1, h2⟩ := interior_closure_lowerSide (isSplitting_iff.1 hs).2.cut
    rw [h1]
    exact ⟨⟨X, h, (isSplitting_iff.1 hs).2, rfl⟩, h2⟩
  · rintro ⟨⟨X, h, hs, hW⟩, hW'⟩
    obtain ⟨Y, hY⟩ := (exists_isSplitting_iff hf hfin).2 ⟨X, hs⟩
    exact ⟨Y, h, hY, by rw [← hW', ← hW, (interior_closure_lowerSide hs.cut).2]⟩

/-- **Splitting sets.**  For a Morse function with finitely many critical points, as on a closed
three-manifold, the splitting sets of the proofs are the interiors of the official lower sides. -/
theorem isSplittingSet_iff [T2Space M] [SigmaCompactSpace M] (hf : Canon.IsMorseFunction (𝓡 3) f)
    (hfin : {p | Canon.IsCriticalPoint (𝓡 3) f p}.Finite) {U : Set M} :
    Canon.IsSplittingSet f U ↔
      Published2.MorseSplitting.IsLowerSide f (closure U) ∧ interior (closure U) = U := by
  refine ⟨fun hU => ?_, fun ⟨hU, hU'⟩ => hU' ▸ ((isLowerSide_iff hf hfin).1 hU).1⟩
  obtain ⟨X, h, hs, rfl⟩ := id hU
  obtain ⟨h1, h2⟩ := interior_closure_lowerSide hs.cut
  rw [h2, h1, isLowerSide_iff hf hfin, h1]
  exact ⟨⟨hU, h2⟩, rfl⟩

end Splitting

end Published2.Links.Morse
