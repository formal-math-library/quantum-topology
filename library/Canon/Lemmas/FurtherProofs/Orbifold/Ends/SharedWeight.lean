/-
Weights on the ends of a four-orbifold, carried to another orbifold with the same ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Weight
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.PerturbationCut
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Carry
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RestrictedMajorant
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Ends
import Canon.Lemmas.Topology.PartialHomeomorphUnion

/-!
# Weights on orbifolds which share ends

A perturbation which lives on the ends of a four-orbifold and depends on the slices of the
connection is given by functions of connections on the slices.  If some of the ends are ends of
another orbifold, these functions give a perturbation there, too.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsWeight.exists_isWeight`
-/

open scoped Quaternion Topology ENNReal
open Set Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {T : MetricFrame I M 4}
  {T' : MetricFrame I₁ L 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {κ κ₀ η : Type*} {S : κ₀ → SliceDatum J} {σ : κ₀ → ℝ} {K : η → SliceDatum J} {δ : η → ℝ}
  {f : κ → κ₀} {W : F.Ends S σ}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace E₁] [BorelSpace E₁] [I₁.Boundaryless] [MeasurableSpace L]
  [BorelSpace L] [T2Space L] in
/-- The ends of `W` which are listed by `f` are identified with the ends `.inr k` of `W'`. -/
private theorem exists_identification [Nonempty κ] (hf : Injective f) (W : F.Ends S σ)
    (W' : F'.Ends (Sum.elim K fun k => S (f k)) (Sum.elim δ fun k => σ (f k))) :
    ∃ j : OpenPartialHomeomorph M L, F.toMetricBundle.IsIdentification F'.toMetricBundle j ∧
      j.source = (⋃ k, (W.endAt (f k)).map.target) ∧
      ∀ k (p : ℝ × (S (f k)).Slice), 0 < σ (f k) * p.1 →
        j ((W.endAt (f k)).map p) = (W'.endAt (.inr k)).map p := by
  let b (k : κ) : OpenPartialHomeomorph (ℝ × (S (f k)).Slice) L := (W'.endAt (.inr k)).map
  have hb (k) (p : ℝ × (S (f k)).Slice) : p ∈ (b k).source ↔ 0 < σ (f k) * p.1 :=
    (W'.endAt (.inr k)).mem_source_map p
  let i (k : κ) : OpenPartialHomeomorph M L := (W.endAt (f k)).map.symm.trans (b k)
  have hi (k) : (i k).source = (W.endAt (f k)).map.target := by
    refine inter_eq_left.2 fun x hx => ?_
    exact (hb k _).2 (((W.endAt (f k)).mem_source_map _).1 ((W.endAt (f k)).map.map_target hx))
  have hi' (k) : (i k).target ⊆ (W'.endAt (.inr k)).map.target := inter_subset_left
  obtain ⟨j, hs, -, hj⟩ := OpenPartialHomeomorph.exists_iUnion i
    (fun k l hkl => by
      show Disjoint (i k).source (i l).source
      rw [hi, hi]
      exact W.isEndSystem.disjoint (hf.ne hkl))
    fun k l hkl => (W'.isEndSystem.disjoint (i := .inr k) (j := .inr l)
      (Sum.inr_injective.ne hkl)).mono (hi' k) (hi' l)
  refine ⟨j, .of_forall_exists fun x hx => ?_, hs.trans (iUnion_congr hi), fun k p hp => ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hs.subset hx)
    refine ⟨i k, (W.endAt (f k)).isIdentification.symm.trans (W'.endAt (.inr k)).isIdentification,
      hk, ?_⟩
    filter_upwards [(i k).open_source.mem_nhds hk] with y hy using hj k hy
  · have h1 := ((W.endAt (f k)).mem_source_map p).2 hp
    refine (hj k ((hi k).superset ((W.endAt (f k)).map.map_source h1))).trans ?_
    exact congrArg (b k) ((W.endAt (f k)).map.left_inv h1)

/-- The part of the ends which are listed by `f` between the times `R` and `R'`. -/
private def between (W : F.Ends S σ) (f : κ → κ₀) (R R' : ℝ) : Set M :=
  (⋃ k, (W.endAt (f k)).map.target) ∩ {x | W.time x ∈ Icc R R'}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] in
private theorem isCompact_between (W : F.Ends S σ) (f : κ → κ₀) {R R' : ℝ} (hR : 0 < R) :
    IsCompact (W.between f R R') := by
  have hc : Continuous W.time := W.isEndSystem.contMDiff.continuous
  refine (W.isEndSystem.isCompact_le R').of_isClosed_subset ?_ fun x hx => hx.2.2
  have h1 : W.between f R R' = {x | W.time x ∈ Icc R R'} ∩
      (⋃ k ∈ (range f)ᶜ, (W.endAt k).map.target)ᶜ := by
    ext x
    refine ⟨fun hx => ⟨hx.2, fun h => ?_⟩, fun hx => ⟨?_, hx.1⟩⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx.1
      obtain ⟨l, hl, hl'⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (W.isEndSystem.disjoint fun h => hl ⟨k, h⟩) hk hl'
    · obtain ⟨l, hl⟩ := mem_iUnion.1 (W.isEndSystem.iUnion_target.superset (hR.trans_le hx.1.1))
      by_contra h
      refine hx.2 (mem_iUnion₂.2 ⟨l, ?_, hl⟩)
      rintro ⟨k, rfl⟩
      exact h (mem_iUnion.2 ⟨k, hl⟩)
  rw [h1]
  exact (isClosed_Icc.preimage hc).inter
    (isOpen_biUnion fun k _ => (W.endAt k).map.open_target).isClosed_compl

variable {τ : ∀ k, ℝ → ((S k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →
    (S k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {q : Perturbation F} {R R' : ℝ}

/-- A weight is cut off on the other ends. -/
private theorem IsWeight.exists_part (hq : W.IsWeight τ q R R') (f : κ → κ₀) :
    ∃ (θ : M → ℝ) (Q : Perturbation F), IsSmoothFunction I θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ (⋃ k, (W.endAt (f k)).map.target) ∧ (∀ x, |θ x| ≤ 1) ∧
      (∀ x ∈ W.between f R R', θ =ᶠ[𝓝 x] 1) ∧ Q.IsWithin (W.between f R R') ∧
      Q.IsLocalOver W.time ∧
      ∀ A x, x ∈ W.between f R R' → Q.toFun A x = q.toFun A x := by
  set C := W.between f R R' with hCd
  set U := ⋃ k, (W.endAt (f k)).map.target with hUd
  have hC : IsCompact C := W.isCompact_between f hq.pos
  have hU : IsOpen U := isOpen_iUnion fun k => (W.endAt (f k)).map.open_target
  have : LocallyCompactSpace M := OrbifoldSpace.locallyCompactSpace_quotient I M
  obtain ⟨V, hV, hCV, hVU⟩ := exists_compact_between hC hU inter_subset_left
  obtain ⟨θ, hθ, h1, h0, hθ'⟩ := exists_isSmoothFunction_one_nhds I hC.isClosed hCV
  have hθV : tsupport θ ⊆ V :=
    closure_minimal (fun x hx => by_contra fun h => hx (h0 x h)) hV.isClosed
  have hθ1 (x) (hx : x ∈ C) : θ =ᶠ[𝓝 x] 1 := eventually_nhdsSet_iff_forall.1 h1 x hx
  obtain ⟨Q, hQ, -, hQs, -, hQJ⟩ := q.exists_cut hθ (.intro hV h0)
  have hcut (x : M) : ∃ φ, Q.IsCutAt {y | x ∈ C → y ∈ U} φ x := by
    by_cases hx : x ∈ C
    swap
    · exact ⟨1, contMDiff_const, .rfl, ⟨univ, isOpen_univ, mem_univ x, fun A _ y _ => by simp⟩,
        fun h1 _ => by simp [hx, funext fun y => h1 y .rfl]⟩
    refine ⟨θ, hθ, hθ1 x hx, ⟨U, hU, hx.1, fun A hA y hy => ?_⟩, fun {g h} h1 h0 =>
      (hQJ (hq.isLocalOver _ _ x fun y hy => ?_)).le⟩
    · rw [hQ, hQ]
      refine congrArg _ ?_
      obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      by_cases hyR : W.time y ∈ Icc R R'
      swap
      · rw [q.eq_zero fun h => hyR (hq.mem_Icc h), q.eq_zero fun h => hyR (hq.mem_Icc h)]
      obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (W.endAt (f k)).map.source, (W.endAt (f k)).map p = y :=
        ⟨_, (W.endAt (f k)).map.map_target hk, (W.endAt (f k)).map.right_inv hk⟩
      have hp' := ((W.endAt (f k)).mem_source_map p).1 hp
      refine (hq.apply_map (hA.smul hθ) (f k) hp' p.2).trans
        (Eq.trans ?_ (hq.apply_map hA (f k) hp' p.2).symm)
      refine congrArg (fun a => liftForm (τ (f k) p.1 a p.2)) (funext fun z => ?_)
      have h1 : (W.endAt (f k)).map (p.1, z) ∈ C := by
        refine ⟨mem_iUnion.2 ⟨k, (W.endAt (f k)).map.map_source
          (((W.endAt (f k)).mem_source_map (p.1, z)).2 hp')⟩, ?_⟩
        have h2 := W.time_map (f k) hp'
        exact (congrArg (· ∈ Icc R R') (h2.trans
          (W.time_map (f k) (p := (p.1, z)) hp').symm)).mp hyR
      refine congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ) ?_
      show θ ((W.endAt (f k)).map (p.1, z)) • A ((W.endAt (f k)).map (p.1, z)) = _
      rw [(hθ1 _ h1).eq_of_nhds, Pi.one_apply, one_smul]
      rfl
    · by_cases hyU : y ∈ U
      · rw [indicator_of_mem (show y ∈ {y | x ∈ C → y ∈ U} from fun _ => hyU)]
        exact h1 y (hθ1 y ⟨hyU, (congrArg (· ∈ Icc R R') hy).mpr hx.2⟩)
      · rw [indicator_of_notMem (s := {y | x ∈ C → y ∈ U}) fun h => hyU (h hx)]
        exact h0 y (notMem_tsupport_iff_eventuallyEq.1 fun h => hyU (hVU (hθV h)))
  have hCm : MeasurableSet C := hC.isClosed.measurableSet
  refine ⟨θ, Q.restrict (c := fun x => x ∈ C) (V := fun p => {y | p → y ∈ U}) (fun p => ?_)
    (fun p => ?_) hcut, hθ, .intro hV h0, hθV.trans hVU, fun x => abs_le.2
      ⟨by linarith [(hθ' x).1], (hθ' x).2⟩, hθ1, ⟨?_, fun {g h} hgh x hx => ?_⟩,
    fun g h x hgh => hQJ (hq.isLocalOver _ _ x fun y hy => ?_), fun A x hx => ?_⟩
  · by_cases hp : p
    · exact hCm.congr (ext fun x => by simp [hp])
    · exact hCm.compl.congr (ext fun x => by simp [hp])
  · by_cases hp : p
    · exact hU.measurableSet.congr (ext fun x => by simp [hp])
    · exact MeasurableSet.univ.congr (ext fun x => by simp [hp])
  · refine hQs.trans_subset fun x hx => ⟨hVU (hθV hx.2), hq.mem_Icc hx.1⟩
  · refine hQJ (hq.isLocalOver _ _ x fun y hy => ?_)
    by_cases hyU : y ∈ {y | x ∈ C → y ∈ U}
    · rw [indicator_of_mem hyU, indicator_of_mem hyU]
      exact hgh ⟨hyU hx, (congrArg (· ∈ Icc R R') hy).mpr hx.2⟩
    · rw [indicator_of_notMem hyU, indicator_of_notMem hyU]
  · exact indicator_eq_indicator Iff.rfl (hgh y hy)
  · refine (hQ A x).trans ?_
    rw [(hθ1 x hx).eq_of_nhds, Pi.one_apply, one_smul]

/-- **Weights on orbifolds which share ends**: the functions of the slices give a perturbation on
the other orbifold. -/
theorem IsWeight.exists_isWeight (hq : W.IsWeight τ q R R') (hf : Injective f)
    (W' : F'.Ends (Sum.elim K fun k => S (f k)) (Sum.elim δ fun k => σ (f k))) :
    ∃ q', W'.IsWeight (Sum.rec (fun _ _ _ => 0) fun k => τ (f k)) q' R R' := by
  have h0 : liftForm 0 = 0 := PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · refine ⟨0, fun {A} _ k => ?_, hq.pos, fun hx => hx.elim, ⟨empty_subset _, fun _ _ _ => rfl⟩,
      Perturbation.isLocalOver_zero, Perturbation.hasCompactDomain_zero⟩
    rcases k with k | k
    · exact fun _ _ => h0.symm
    · exact isEmptyElim k
  obtain ⟨j, hj, hjs, hjW⟩ := exists_identification hf W W'
  obtain ⟨θ, Q, hθ, hθc, hθU, hθ1, hθC, hQC, hQl, hQq⟩ := hq.exists_part f
  obtain ⟨δ', θ', hχ⟩ := hj.toIsIdentification.exists_isSharedCutoff hθ hθc
    (hθU.trans hjs.superset) hθ1
  have hC : IsCompact (W.between f R R') := W.isCompact_between f hq.pos
  have hCj : W.between f R R' ⊆ j.source := inter_subset_left.trans hjs.superset
  obtain ⟨P, hPs, hPJ, hP⟩ := hχ.exists_perturbation hθC hj (fun f g => hQC.eqOn) hC.isClosed
    hQC.support_subset
  -- the times
  have ht {x} (hx : x ∈ W.between f R R') : ∃ k, ∃ p : ℝ × (S (f k)).Slice, 0 < σ (f k) * p.1 ∧
      (W.endAt (f k)).map p = x ∧ W'.time (j x) = W.time x := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx.1
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (W.endAt (f k)).map.source, (W.endAt (f k)).map p = x :=
      ⟨_, (W.endAt (f k)).map.map_target hk, (W.endAt (f k)).map.right_inv hk⟩
    have hp' := ((W.endAt (f k)).mem_source_map p).1 hp
    refine ⟨k, p, hp', rfl, ?_⟩
    rw [hjW k p hp', W.time_map (f k) hp']
    exact W'.time_map (.inr k) hp'
  have hJ {g h : L → ℝ≥0∞} (hgh : EqOn g h (j '' W.between f R R')) :
      P.majorant.toFun g = P.majorant.toFun h := by
    have h1 := indicator_congr (f := g ∘ j) (g := h ∘ j) fun x hx => hgh (mem_image_of_mem j hx)
    rw [hPJ, hPJ, h1]
  have hJR {z} (hz : z ∈ P.support) : W'.time z ∈ Icc R R' := by
    obtain ⟨x, hx, rfl⟩ := hPs.subset hz
    obtain ⟨-, -, -, -, h1⟩ := ht hx
    exact h1 ▸ hx.2
  refine ⟨P, fun {A} hA k t hkt y => ?_, hq.pos, hJR, ⟨fun z hz => (hJR hz).1,
    fun {g h} hgh z _ => congrFun (hJ fun z hz => hgh (hJR (hPs.superset hz)).1) z⟩,
    fun g h z hgh => ?_, _,
      hC.image_of_continuousOn (j.continuousOn.mono hCj), fun g h => hJ⟩
  · rcases k with k | k
    · refine (P.eq_zero fun h => ?_).trans h0.symm
      obtain ⟨x, hx, hx'⟩ := hPs.subset h
      obtain ⟨l, p, hp, rfl, -⟩ := ht hx
      refine disjoint_left.1 (W'.isEndSystem.disjoint (i := .inl k) (j := .inr l) Sum.inl_ne_inr)
        ((W'.endAt (.inl k)).map.map_source
          (((W'.endAt (.inl k)).mem_source_map (t, y)).2 hkt)) ?_
      rw [← hx', hjW l p hp]
      exact (W'.endAt (.inr l)).map.map_source (((W'.endAt (.inr l)).mem_source_map _).2 hp)
    have hkt' : 0 < σ (f k) * t := hkt
    have hjk (z : (S (f k)).Slice) :
        j ((W.endAt (f k)).map (t, z)) = (W'.endAt (.inr k)).map (t, z) := hjW k (t, z) hkt'
    have hU (z : (S (f k)).Slice) :
        (W.endAt (f k)).map (t, z) ∈ ⋃ k, (W.endAt (f k)).map.target :=
      mem_iUnion.2 ⟨k, (W.endAt (f k)).map.map_source
        (((W.endAt (f k)).mem_source_map (t, z)).2 hkt')⟩
    have hz (z : (S (f k)).Slice) : W.time ((W.endAt (f k)).map (t, z)) = σ (f k) * t :=
      W.time_map (f k) hkt'
    refine (congrArg (P.toFun A) (hjk y)).symm.trans ?_
    by_cases htR : σ (f k) * t ∈ Icc R R'
    · have hzC (z : (S (f k)).Slice) : (W.endAt (f k)).map (t, z) ∈ W.between f R R' :=
        ⟨hU z, (congrArg (· ∈ Icc R R') (hz z)).mpr htR⟩
      have hA' : F.IsConnection fun x => θ x • A (j x) :=
        ⟨hχ.isSmooth_smul_comp hj.forms hA.1, fun x i => by
          show (θ x • A (j x) i).re = 0
          rw [Quaternion.re_smul, hA.2, smul_zero]⟩
      rw [hP, indicator_of_mem (j.map_source (hCj (hzC y))), j.left_inv (hCj (hzC y)),
        hQq _ _ (hzC y)]
      refine (hq.apply_map hA' (f k) hkt' y).trans ?_
      refine congrArg (fun a => liftForm (τ (f k) t a y)) (funext fun z => ?_)
      refine congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ) ?_
      show θ ((W.endAt (f k)).map (t, z)) • A (j ((W.endAt (f k)).map (t, z))) = _
      rw [(hθC _ (hzC z)).eq_of_nhds, Pi.one_apply, one_smul]
      exact congrArg A (hjk z)
    · have hc : Continuous fun z : (S (f k)).Slice => (W.endAt (f k)).map (t, z) :=
        (W.endAt (f k)).map.continuousOn.comp_continuous (by fun_prop) fun z =>
          ((W.endAt (f k)).mem_source_map (t, z)).2 hkt'
      obtain ⟨B, hB, hBA⟩ := QuaternionBundle.exists_isConnection_comp hj hA
        (isCompact_range hc).isClosed (range_subset_iff.2 fun z => hjs.superset (hU z))
      have h1 := hq.apply_map hB (f k) hkt' y
      rw [q.eq_zero fun h => htR ((congrArg (· ∈ Icc R R') (hz y)).mp (hq.mem_Icc h))] at h1
      refine (P.eq_zero fun h => ?_).trans (h1.trans ?_)
      · obtain ⟨x, hx, hx'⟩ := hPs.subset h
        have h2 := j.injOn (hCj hx) (hjs.superset (hU y)) hx'
        exact htR ((congrArg (· ∈ Icc R R') (hz y)).mp (h2 ▸ hx.2))
      · refine congrArg (fun a => liftForm (τ (f k) t a y)) (funext fun z => ?_)
        refine congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ) ?_
        exact (hBA _ (mem_range_self z)).eq_of_nhds.trans (congrArg A (hjk z))
  · rw [hPJ, hPJ]
    by_cases hz : z ∈ j '' W.between f R R'
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      obtain ⟨x, hx, rfl⟩ := hz
      rw [j.left_inv (hCj hx)]
      refine hQl _ _ x fun y hy => ?_
      by_cases hyC : y ∈ W.between f R R'
      · rw [indicator_of_mem hyC, indicator_of_mem hyC]
        obtain ⟨-, -, -, -, h1⟩ := ht hx
        obtain ⟨-, -, -, -, h2⟩ := ht hyC
        exact hgh (j y) (h2.trans (hy.trans h1.symm))
      · rw [indicator_of_notMem hyC, indicator_of_notMem hyC]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]

end FurtherProofs.Orbifold.QuaternionBundle.Ends
