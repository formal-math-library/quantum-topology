import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.SharedLemmasB.BoundaryOrientations
import Canon.Other.Proofs.Manifold.BoundaryOrientation

/-!
# Boundary orientations, outward vector first

`Canon.IsBoundaryOrientation` orients the boundary of an oriented manifold by the rule that an
outward vector followed by a positive frame of the boundary is positive.  The library has this rule
in two further forms, for embeddings onto the boundary and for manifolds modelled on `ℝⁿ × [0, ∞)`;
where they apply, all three say the same.

## Main results

* `Published3.Links.BoundaryOrientation.isBoundaryOrientation_iff_outwardFirst`: manifolds modelled
  on `ℝⁿ × [0, ∞)`.
* `Published3.Links.BoundaryOrientation.isBoundary_iff`: embeddings onto the boundary.
* `Published3.Links.BoundaryOrientation.isOutwardVector_iff`: outward vectors.
-/

noncomputable section

open Module Set Filter Manifold
open scoped Manifold Topology

namespace Published3.Links.BoundaryOrientation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]

/-- **Outward vectors**: the two conditions on a tangent vector at a boundary point agree. -/
theorem isOutwardVector_iff {x : W} (ν : TangentSpace J x) :
    Canon.IsOutwardVector J x ν ↔ IsOutwardPointing J x ν := by
  refine and_congr_right fun hx => ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, fun s hs hst => ?_⟩,
    fun ⟨ε, hε, h⟩ => ⟨ε / 2, half_pos hε, h _ (half_pos hε) (half_lt_self hε)⟩⟩
  have hp : extChartAt J x x ∈ closure (range J) := (J.isBoundaryPoint_iff.1 hx).1
  have hs1 : 0 < s / t := div_pos hs ht
  have hs2 : s / t < 1 := (div_lt_one ht).2 hst
  have := J.convex_range.combo_closure_interior_mem_interior hp h (a := 1 - s / t) (b := s / t)
    (by linarith) hs1 (by ring)
  have he : extChartAt J x x - s • (show F from ν) = (1 - s / t) • extChartAt J x x +
      (s / t) • (extChartAt J x x - t • (show F from ν)) := by
    rw [smul_sub, smul_smul, div_mul_cancel₀ _ ht.ne', sub_smul, one_smul]
    abel
  exact he ▸ this

/-- At an interior point the differential of a map that reaches a boundary point is tangent to the
boundary: some linear form vanishes on its image and is positive on the outward vectors. -/
theorem exists_outwardForm {f : N → W} {y : N} (hI : I.IsInteriorPoint y)
    (hf : MDifferentiableAt I J f y) (hy : J.IsBoundaryPoint (f y)) :
    ∃ ℓ : F →L[ℝ] ℝ, (∀ v, ℓ (Canon.differential I J f y v) = 0) ∧
      ∀ ν, Canon.IsOutwardVector J (f y) ν → 0 < ℓ ν := by
  obtain ⟨g, hg⟩ := geometric_hahn_banach_open_point J.convex_range.interior isOpen_interior
    (J.isBoundaryPoint_iff.1 hy).2
  have hcl : ∀ a ∈ range J, g a ≤ g (extChartAt J (f y) (f y)) := fun a ha => by
    have h1 : a ∈ closure (interior (range J)) := by
      rw [J.convex_range.closure_interior_eq_closure_of_nonempty_interior J.nonempty_interior]
      exact subset_closure ha
    exact closure_minimal (fun b hb => (hg b hb).le)
      (isClosed_le g.continuous continuous_const) h1
  refine ⟨g, fun v => ?_, fun ν hν => ?_⟩
  · have hmem : range I ∈ 𝓝 (extChartAt I y y) := mem_interior_iff_mem_nhds.1 hI
    have hd : DifferentiableAt ℝ (writtenInExtChartAt I J y f) (extChartAt I y y) :=
      ((mdifferentiableAt_iff _ _).1 hf).2.differentiableAt hmem
    have hm : IsLocalMax (fun z => g (writtenInExtChartAt I J y f z)) (extChartAt I y y) := by
      refine .of_forall fun z => ?_
      have hz : writtenInExtChartAt I J y f z ∈ range J := mem_range_self _
      refine (hcl _ hz).trans_eq (congrArg g ?_)
      simp [writtenInExtChartAt]
    have h0 := hm.hasFDerivAt_eq_zero (g.hasFDerivAt.comp (extChartAt I y y) hd.hasFDerivAt)
    have h1 : Canon.differential I J f y = fderiv ℝ (writtenInExtChartAt I J y f)
        (extChartAt I y y) := by
      rw [Canon.differential, hf.mfderiv, fderivWithin_of_mem_nhds hmem]
    rw [h1]
    exact DFunLike.congr_fun h0 v
  · obtain ⟨-, t, ht, h⟩ := hν
    have := hg _ h
    rw [map_sub, map_smul, smul_eq_mul] at this
    exact pos_of_mul_pos_right (by linarith : 0 < t * g ν) ht.le

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A frame `ν, L b₁, …, L bₙ` decides whether the map `(t, v) ↦ t ν + L v` carries the product of
the positive line and an orientation to another orientation. -/
theorem preservesOrientation_normal_iff (L : E →L[ℝ] F) {ν : F}
    (oE : Orientation ℝ E (Fin (finrank ℝ E))) (oF : Orientation ℝ F (Fin (finrank ℝ F)))
    (h : finrank ℝ E + 1 = finrank ℝ F) (b : Basis (Fin (finrank ℝ E)) ℝ E)
    (c : Basis (Fin (finrank ℝ F)) ℝ F) (h0 : c (Fin.cast h 0) = ν)
    (hc : ∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = L (b i)) :
    Canon.PreservesOrientation
        ((ContinuousLinearMap.toSpanSingleton ℝ ν).coprod L).toLinearMap
        (Canon.prodOrientation Canon.realOrientation oE) oF ↔
      (b.orientation = oE ↔ c.orientation = oF) := by
  set A := ((ContinuousLinearMap.toSpanSingleton ℝ ν).coprod L).toLinearMap
  have hd : finrank ℝ F = finrank ℝ (ℝ × E) := by rw [finrank_prod, finrank_self, ← h, add_comm]
  let w : Fin (finrank ℝ ℝ) → ℝ := fun _ => 1
  have hAv : ∀ t v, A (t, v) = t • ν + L v := fun t v => by simp [A]
  have hfm : Canon.frameMap A hd (Canon.prodFrame w b) = c := by
    funext i
    obtain ⟨s, hs⟩ := (Canon.prodFrameEquiv ℝ E).surjective (Fin.cast hd i)
    have hval : (i : ℕ) = (Canon.prodFrameEquiv ℝ E s : ℕ) := (congrArg Fin.val hs).symm
    rw [Canon.frameMap, ← hs, Canon.prodFrame, Function.comp_apply, Equiv.symm_apply_apply]
    rcases s with k | k
    · obtain rfl : i = Fin.cast h 0 := Fin.ext <| by
        have hk : (k : ℕ) = 0 := Nat.lt_one_iff.1 (k.2.trans_eq (finrank_self ℝ))
        simpa [Canon.prodFrameEquiv, hk] using hval
      rw [Sum.elim_inl, hAv, map_zero, add_zero, h0, one_smul]
    · obtain rfl : i = Fin.cast h k.succ := Fin.ext <| by
        simpa [Canon.prodFrameEquiv, add_comm] using hval
      rw [Sum.elim_inr, hAv, zero_smul, zero_add, hc]
  have hpos : Canon.IsPositiveFrame (Canon.prodOrientation Canon.realOrientation oE)
      (Canon.prodFrame w b) ↔ b.orientation = oE := by
    have hw : Canon.IsPositiveFrame Canon.realOrientation w := by
      rw [Canon.realOrientation]
      convert Canon.isPositiveFrame_orientation_self _ using 1
      funext i
      simp [w]
    rw [Canon.isPositiveFrame_prodOrientation_iff, or_iff_left fun h => hw.not_neg h.1,
      and_iff_right hw, Canon.isPositiveFrame_basis_iff, eq_comm]
  have hposF : ∀ o' : Orientation ℝ F (Fin (finrank ℝ F)),
      Canon.IsPositiveFrame o' (Canon.frameMap A hd (Canon.prodFrame w b)) ↔ c.orientation = o' :=
    fun o' => by rw [hfm, Canon.isPositiveFrame_basis_iff, eq_comm]
  constructor
  · rintro ⟨_, hA⟩
    rw [← hpos, ← hposF]
    exact hA _
  · intro hbc
    have hbij : Function.Bijective A := by
      have hs : Function.Surjective A := by
        rw [← LinearMap.range_eq_top, eq_top_iff, ← c.span_eq, Submodule.span_le, ← hfm]
        rintro _ ⟨i, rfl⟩
        exact ⟨_, rfl⟩
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd.symm).2 hs, hs⟩
    refine (Canon.preservesOrientation_or_neg hbij _ oF).resolve_right ?_
    rintro ⟨_, hA⟩
    have h1 := hA (Canon.prodFrame w b)
    rw [hpos, hbc, hposF] at h1
    rcases c.orientation_eq_or_eq_neg oF with h2 | h2
    · exact Module.Ray.ne_neg_self oF (h2.trans (h1.1 h2.symm))
    · have h3 : c.orientation = -oF := (_root_.neg_neg _).symm.trans (congrArg Neg.neg h2).symm
      exact Module.Ray.ne_neg_self oF ((h1.2 h3).symm.trans h3)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A map with injective differential is differentiable there: otherwise the differential is zero,
the manifold is of dimension zero and every map on it is differentiable. -/
theorem mdifferentiableAt_of_injective {f : N → W} {y : N}
    (h : Function.Injective (Canon.differential I J f y)) : MDifferentiableAt I J f y := by
  by_contra hf
  have hE : Subsingleton E := ⟨fun v w => h (by
    rw [Canon.differential, mfderiv_zero_of_not_mdifferentiableAt hf]
    rfl)⟩
  have hH : Subsingleton H := I.injective.subsingleton
  refine hf ((mdifferentiableAt_iff _ _).2 ⟨?_, ?_⟩)
  · have h1 : (chartAt H y).source ∈ 𝓝 y :=
      (chartAt H y).open_source.mem_nhds (mem_chart_source H y)
    have h2 : (chartAt H y).source = {y} := Set.eq_singleton_iff_unique_mem.2
      ⟨mem_chart_source H y, fun z hz => (chartAt H y).injOn hz (mem_chart_source H y)
        (Subsingleton.elim _ _)⟩
    rw [h2] at h1
    exact tendsto_nhds.2 fun s _ hs => mem_of_superset h1 (singleton_subset_iff.2 hs)
  · exact (hasFDerivAt_of_subsingleton _ _).differentiableAt.differentiableWithinAt

variable [IsManifold I 1 N] [IsManifold J 1 W]

/-- The rule of `Canon.IsBoundaryOrientation` in terms of bases, for a manifold without boundary:
the map immerses it in the boundary, and a basis is positive exactly when an outward vector followed
by its image is. -/
theorem isBoundaryOrientation_iff [BoundarylessManifold I N] {oN : Canon.ManifoldOrientation I N}
    {oW : Canon.ManifoldOrientation J W} {f : N → W} :
    Canon.IsBoundaryOrientation oN oW f ↔ ∀ y, J.IsBoundaryPoint (f y) ∧
      MDifferentiableAt I J f y ∧ Function.Injective (Canon.differential I J f y) ∧
      ∃ h : finrank ℝ E + 1 = finrank ℝ F, ∀ (b : Basis (Fin (finrank ℝ E)) ℝ E)
        (c : Basis (Fin (finrank ℝ F)) ℝ F), Canon.IsOutwardVector J (f y) (c (Fin.cast h 0)) →
          (∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = Canon.differential I J f y (b i)) →
            (b.orientation = oN.orient y ↔ c.orientation = oW.orient (f y)) := by
  refine forall_congr' fun y => and_congr_right fun hy => ⟨fun hb => ?_, ?_⟩
  · obtain ⟨ν, hν⟩ := Canon.exists_isOutwardVector hy
    have hA := hb ν hν
    have hinj : Function.Injective (Canon.differential I J f y) := fun v w hvw => by
      have := hA.bijective.1 (a₁ := ((0 : ℝ), v)) (a₂ := (0, w)) (by
        simpa [Canon.normalFirstMap] using hvw)
      exact (Prod.ext_iff.1 this).2
    have h : finrank ℝ E + 1 = finrank ℝ F := by
      rw [hA.finrank_eq, finrank_prod, finrank_self, add_comm]
    exact ⟨mdifferentiableAt_of_injective hinj, hinj, h, fun b c h0 hc =>
      (preservesOrientation_normal_iff _ _ _ h b c rfl hc).1 (hb _ h0)⟩
  · rintro ⟨hf, hinj, h, hb⟩ ν hν
    obtain ⟨ℓ, hℓ, hℓν⟩ := exists_outwardForm (BoundarylessManifold.isInteriorPoint (I := I)) hf hy
    let b := finBasis ℝ E
    have hli : LinearIndependent ℝ (Fin.cons ν (Canon.differential I J f y ∘ b) :
        Fin (finrank ℝ E + 1) → F) := by
      refine linearIndependent_finCons.2 ⟨b.linearIndependent.map'
        (Canon.differential I J f y).toLinearMap (LinearMap.ker_eq_bot.2 hinj), fun hmem => ?_⟩
      have h1 : Submodule.span ℝ (range (Canon.differential I J f y ∘ b)) ≤
          LinearMap.ker ℓ.toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hℓ _
      exact (hℓν ν hν).ne' (h1 hmem)
    let c := (basisOfLinearIndependentOfCardEqFinrank hli (by simp [h])).reindex (finCongr h)
    have hc0 : c (Fin.cast h 0) = ν := by simp [c]
    have hcs : ∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = Canon.differential I J f y (b i) :=
      fun i => by simp [c]
    exact (preservesOrientation_normal_iff _ _ _ h b c hc0 hcs).2 (hb b c (hc0 ▸ hν) hcs)

/-- **Oriented boundaries**: for an embedding of a non-empty manifold without boundary onto the
boundary of another manifold, of any model, the official rule `Manifold.Orientation.IsBoundary` is
the rule `Canon.IsBoundaryOrientation`. -/
theorem isBoundary_iff [BoundarylessManifold I N] [Nonempty N] {oN : Manifold.Orientation I N}
    {oW : Manifold.Orientation J W} {f : N → W} :
    oN.IsBoundary f oW ↔ ContMDiff I J 1 f ∧ Topology.IsEmbedding f ∧ range f = J.boundary W ∧
      Canon.IsBoundaryOrientation oN.toOther oW.toOther f := by
  refine and_congr_right fun hf => and_congr_right fun _ => and_congr_right fun hr => ?_
  rw [isBoundaryOrientation_iff]
  constructor
  · rintro ⟨hinj, h, hb⟩ y
    exact ⟨hr.subset (mem_range_self y), (hf y).mdifferentiableAt one_ne_zero, hinj y, h,
      fun b c h0 hc => hb y b c ((isOutwardVector_iff _).1 h0) hc⟩
  · intro hb
    obtain ⟨y⟩ := ‹Nonempty N›
    obtain ⟨-, -, -, h, -⟩ := hb y
    exact ⟨fun x => (hb x).2.2.1, h, fun x b c h0 hc =>
      (hb x).2.2.2.2 b c ((isOutwardVector_iff _).2 h0) hc⟩

section

/-- The rule on frames does not depend on how the frames are numbered. -/
theorem forall_basis_iff {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] {n k m : ℕ} (hk : k = n) (hm : m = n + 1) (L : V → V') (P : V' → Prop)
    (o : Orientation ℝ V (Fin k)) (o' : Orientation ℝ V' (Fin m)) :
    (∃ h : k + 1 = m, ∀ (b : Basis (Fin k) ℝ V) (c : Basis (Fin m) ℝ V'), P (c (Fin.cast h 0)) →
        (∀ i : Fin k, c (Fin.cast h i.succ) = L (b i)) →
          (b.orientation = o ↔ c.orientation = o')) ↔
      ∀ (c : Basis (Fin (n + 1)) ℝ V') (b : Basis (Fin n) ℝ V), (∀ i : Fin n, c i.succ = L (b i)) →
        P (c 0) → (c.orientation = Orientation.reindex ℝ V' (finCongr hm) o' ↔
          b.orientation = Orientation.reindex ℝ V (finCongr hk) o) := by
  subst hk hm
  simp only [Fin.cast_refl, id_eq, exists_const, finCongr_refl, Orientation.reindex_refl]
  exact ⟨fun h c b hc h0 => (h b c h0 hc).symm, fun h b c h0 hc => (h c b hc h0).symm⟩

variable {n : ℕ} {W Y : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 n).prod (𝓡∂ 1)) 1 W] [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) 1 Y]

/-- **Outward vector first**: on manifolds modelled on `ℝⁿ × [0, ∞)` the rule
`Canon.IsBoundaryOrientation` is the official rule
`TangentOrientation.IsBoundaryOrientationOutwardFirst`, the two orientations being counted on frames
of `n + 1` and of `n` vectors. -/
theorem isBoundaryOrientation_iff_outwardFirst {oY : Canon.ManifoldOrientation (𝓡 n) Y}
    {oW : Canon.ManifoldOrientation ((𝓡 n).prod (𝓡∂ 1)) W}
    {o : TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) W (n + 1)}
    (ho : ∀ x, o.toFun x = Orientation.reindex ℝ _
      (finCongr (SharedLemmasB.OutwardVectors.finrank_model n)) (oW.orient x)) {f : Y → W} :
    Canon.IsBoundaryOrientation oY oW f ↔ o.IsBoundaryOrientationOutwardFirst f fun y =>
      Orientation.reindex ℝ _ (finCongr finrank_euclideanSpace_fin) (oY.orient y) := by
  have hout : ∀ {x : W}, ((𝓡 n).prod (𝓡∂ 1)).IsBoundaryPoint x →
      ∀ w : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) x,
        Canon.IsOutwardVector ((𝓡 n).prod (𝓡∂ 1)) x w ↔ WithLp.ofLp (Prod.snd w) 0 < 0 :=
    fun hx w => (isOutwardVector_iff w).trans
      (SharedLemmasB.OutwardVectors.isOutwardPointing_iff_neg hx w)
  have hb := fun y => forall_basis_iff finrank_euclideanSpace_fin
    (SharedLemmasB.OutwardVectors.finrank_model n) (Canon.differential (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) f y)
    (Canon.IsOutwardVector ((𝓡 n).prod (𝓡∂ 1)) (f y)) (oY.orient y) (oW.orient (f y))
  rw [isBoundaryOrientation_iff]
  constructor
  · refine fun h => ⟨fun y => ⟨(h y).1, (h y).2.1, (h y).2.2.1⟩, fun y c e hce hc0 => ?_⟩
    have := (hb y).1 (h y).2.2.2 c e hce ((hout (h y).1 _).2 hc0)
    rwa [← ho] at this
  · rintro ⟨h, h'⟩ y
    refine ⟨(h y).1, (h y).2.1, (h y).2.2, (hb y).2 fun c e hce hc0 => ?_⟩
    have := h' y c e hce ((hout (h y).1 _).1 hc0)
    rwa [ho] at this

end

end Published3.Links.BoundaryOrientation

end
