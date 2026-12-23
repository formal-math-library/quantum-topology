import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.TangentPush
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Triple
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Apart

/-!
# Index data exist

In general position there is, for every choice of the orientations of the circles, a continuous
field to the left of both systems and to the first side of the stems at the basepoint, and every
small time of its push keeps the corners of a generator apart from the circles and the stems.  So
every common tuple of the two systems has a value.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.IsSystemsData`: data for
  several systems at once.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.exists_isSystemsData`: data for
  several systems that cross in pairs without points on three.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.exists_isPairData`: the data.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.exists_hasValue`: every
  generator has a value. -/

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.TransverseField

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ}

/-- Reversing circles keeps families crossing. -/
theorem crosses_orient {g g' : Fin n → Circle → S} (hg : IsCurveFamily g) (hg' : IsCurveFamily g')
    (h : Crosses g g') (ε ε' : Fin n → Bool) : Crosses (orient ε g) (orient ε' g') := by
  intro k l t u e
  rw [velocity_orient hg, velocity_orient hg']
  have := h k l (if ε k then t else t⁻¹) (if ε' l then u else u⁻¹) e
  cases hk : ε k <;> cases hl : ε' l <;>
    simp only [hk, hl, Bool.false_eq_true, if_false, if_true] at this ⊢ <;>
    simp only [signOf, Bool.false_eq_true, if_false, if_true, Int.cast_one, Int.cast_neg, one_mul,
      map_neg, neg_mul, mul_neg, neg_neg, Complex.neg_im, ne_eq, neg_eq_zero] <;>
    exact this

/-- A field to the left of oriented circles is nowhere tangent to the circles. -/
theorem im_ne_zero_of_pointsTo_orient {g : Fin n → Circle → S} (hg : IsCurveFamily g)
    {ε : Fin n → Bool} {V : S → ℂ} (hV : PointsTo (orient ε g) (fun _ => 1) V) (k : Fin n)
    (t : Circle) : (conj (velocity (g k) t) * V (g k t)).im ≠ 0 := by
  have h := hV k (if ε k then t else t⁻¹)
  intro e
  cases hk : ε k <;> simp [velocity_orient hg, orient, hk, signOf, e] at h

/-- The value of a continuous field at a point off a closed set may be prescribed without changing
it on the set. -/
theorem exists_field_eqOn_compl [CompactSpace S] {V : S → ℂ} (hV : IsContinuousField V) {z : S}
    {A : Set S} (hA : IsClosed A) (hz : z ∉ A) (c : ℂ) :
    ∃ V' : S → ℂ, IsContinuousField V' ∧ V' z = c ∧ EqOn V' V A := by
  have : T2Space S := RiemannSurface.toT2Space
  obtain ⟨K, hK, hzK, hKs⟩ := exists_compact_subset
    ((chartAt ℂ z).open_source.inter hA.isOpen_compl) ⟨mem_chart_source ℂ z, hz⟩
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl (isClosed_singleton (x := z))
    (disjoint_singleton_right.2 fun h => h hzK)
  set g : S → ℂ := fun p => (f p : ℂ) * (c - V z) with hg
  have hsupp : tsupport g ⊆ K := closure_minimal (fun p hp => by
    by_contra hpK
    exact hp (by simp [g, hf0 fun h => hpK (interior_subset h)])) hK.isClosed
  refine ⟨V + localField (chartAt ℂ z) g, fun φ hφ => ?_, ?_, fun p hp => ?_⟩
  · refine ((hV φ hφ).add (isContinuousField_localField (IsManifold.chart_mem_maximalAtlas z)
      ((Complex.continuous_ofReal.comp f.continuous).mul continuous_const).continuousOn
      (hsupp.trans (hKs.trans inter_subset_left)) φ hφ)).congr fun p _ => ?_
    exact component_add _ _ φ p
  · have h1 : deriv (chartAt ℂ z ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) = 1 :=
      ChartChange.deriv_self (mem_chart_source ℂ z)
    simp [localField, mem_chart_source, h1, g, hf1 rfl]
  · have h0 : g p = 0 := image_eq_zero_of_notMem_tsupport fun h => (hKs (hsupp h)).2 hp
    simp [localField, h0]

/-- **One field for several families** that cross in pairs and have no common point of three. -/
theorem exists_transverse_family {ι : Type*} [Finite ι] {e : ι → Fin n → Circle → S}
    (he : ∀ i, IsCurveFamily (e i)) (hcross : ∀ i j, i ≠ j → Crosses (e i) (e j))
    (hthree : ∀ p : S, ∃ i j, i ≠ j ∧ ∀ k, p ∈ ⋃ l, range (e k l) → k = i ∨ k = j) :
    ∃ V : S → ℂ, IsContinuousField V ∧ ∀ i, PointsTo (e i) (fun _ => 1) V := by
  classical
  have : T2Space S := RiemannSurface.toT2Space
  obtain ⟨V, hV, -, hP⟩ := exists_transverse_of_local he (s := fun _ _ => (1 : ℝ)) fun p => by
    obtain ⟨i, j, hij, hk⟩ := hthree p
    obtain ⟨C, U, hU, hp, hs, hi, hj⟩ := exists_local (he i) (he j) (hcross i j hij)
      (sa := fun _ => 1) (sb := fun _ => 1) (fun _ => one_ne_zero) (fun _ => one_ne_zero) p
    set K := ⋃ k ∈ {k | k ≠ i ∧ k ≠ j}, ⋃ l, range (e k l)
    have hK : IsClosed K := (toFinite _).isClosed_biUnion fun k _ =>
      isClosed_iUnion_of_finite fun l => (isCompact_range ((he k).continuous l)).isClosed
    refine ⟨C, U ∩ Kᶜ, hU.inter hK.isOpen_compl, ⟨hp, fun h => ?_⟩,
      inter_subset_left.trans hs, fun k l t ht => ?_⟩
    · obtain ⟨k, hk', h⟩ := mem_iUnion₂.1 h
      exact (hk k h).elim hk'.1 hk'.2
    · rcases eq_or_ne k i with rfl | hki
      · exact hi l t ht.1
      rcases eq_or_ne k j with rfl | hkj
      · exact hj l t ht.1
      exact absurd (mem_iUnion₂.2 ⟨k, ⟨hki, hkj⟩, mem_iUnion.2 ⟨l, mem_range_self t⟩⟩) ht.2
  exact ⟨V, hV, hP⟩

namespace GradingModel

variable {M : GradingModel n} {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
  {x : SymmetricProductSpace M.Surface n}

/-- A point of the disc is off the moved circles. -/
theorem notMem_movedCircle (hs : s ∈ M.fixedGroup) {p : M.Surface} (hp : p ∈ M.disc) (i : Fin n) :
    p ∉ range (M.movedCircle s i) := by
  rintro ⟨t, ht⟩
  have hp' : s (M.circle i t) = s p := ht.trans (hs.2 hp).symm
  exact disjoint_left.1 (M.disc_off i).1 hp ⟨t, s.injective hp'⟩

section Systems

variable (M) {ι : Type*} [Finite ι] (s : ι → M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface)

/-- Index data for the systems moved by the maps `s i` with the orientations `ε i` and the corners
`W`. -/
structure IsSystemsData (W : Set M.Surface) (ε : ι → Fin n → Bool) (I : IndexData M.Surface) :
    Prop where
  /-- The data. -/
  index : IsIndexData I W M.base
  /-- The section. -/
  sect_eq : I.sect = M.sect
  /-- Its zeros. -/
  zeros_eq : I.zeros = M.zeros
  /-- Their signs. -/
  sign_eq : I.sign = M.sign
  /-- The systems. -/
  system : ∀ i, IsSystemData I W M.base (orient (ε i) (M.movedCircle (s i)))
  /-- The moved stems. -/
  tether : ∀ i, IsTether I.push I.time W (orient (ε i) (M.movedCircle (s i))) M.base
    (M.movedTether (s i) (ε i))
  /-- The side of the stems at the basepoint. -/
  stem_side : 0 < (conj M.stemDir * I.field M.base).im

variable {M s}

/-- **Data for several systems exist.** -/
theorem exists_isSystemsData (hs : ∀ i, s i ∈ M.fixedGroup)
    (hcross : ∀ i j, i ≠ j → Crosses (M.movedCircle (s i)) (M.movedCircle (s j)))
    (hthree : ∀ p, ∃ i j, i ≠ j ∧ ∀ k, p ∈ ⋃ l, range (M.movedCircle (s k) l) → k = i ∨ k = j)
    {W : Set M.Surface} (hfin : W.Finite) (hbase : M.base ∈ W)
    (hpts : ∀ i k, s i (M.basePoint k) ∈ W)
    (hstems : ∀ p ∈ W, p = M.base ∨ ∀ i k, p ∈ range (s i ∘ M.stem k) → p = s i (M.basePoint k))
    (ε : ι → Fin n → Bool) : ∃ I, M.IsSystemsData s W ε I := by
  have hg := M.circle_attaching.isCurveFamily
  have hgi : ∀ i, IsCurveFamily (M.movedCircle (s i)) := fun i => M.isCurveFamily_movedCircle _
  have hgo : ∀ i, IsCurveFamily (orient (ε i) (M.movedCircle (s i))) := fun i =>
    isCurveFamily_orient (hgi i) _
  have hz : M.base ∈ M.disc := mem_of_mem_nhds M.disc_mem
  -- the field
  obtain ⟨V₀, hV₀, hP₀⟩ := exists_transverse_family hgo
    (fun i j hij => crosses_orient (hgi i) (hgi j) (hcross i j hij) _ _)
    (fun p => by simpa only [range_orient] using hthree p)
  have hoff : ∀ p ∈ M.disc, p ∉ ⋃ i, ⋃ k, range (M.movedCircle (s i) k) := fun p hp h => by
    obtain ⟨i, h⟩ := mem_iUnion.1 h
    obtain ⟨k, h⟩ := mem_iUnion.1 h
    exact M.notMem_movedCircle (hs i) hp k h
  obtain ⟨V, hV, hVz, hVeq⟩ := exists_field_eqOn_compl hV₀
    (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun k =>
      (isCompact_range ((hgi i).continuous k)).isClosed) (hoff M.base hz) (Complex.I * M.stemDir)
  have hP : ∀ i, PointsTo (orient (ε i) (M.movedCircle (s i))) (fun _ => 1) V := fun i k t => by
    rw [hVeq (mem_iUnion.2 ⟨i, mem_iUnion.2
      ⟨k, range_orient (ε i) (M.movedCircle (s i)) k ▸ mem_range_self t⟩⟩)]
    exact hP₀ i k t
  have hstem : 0 < (conj M.stemDir * V M.base).im := by
    rw [hVz, mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im,
      Complex.ofReal_re]
    exact Complex.normSq_pos.2 M.stemDir_ne_zero
  obtain ⟨Φ, hΦ⟩ := exists_push hV
  -- the stems
  let A : ι × Fin n → Set M.Surface := fun x => range (s x.1 ∘ M.stem x.2)
  have hcompact : ∀ x, IsCompact (A x) := fun x => by
    show IsCompact (range (s x.1 ∘ M.stem x.2))
    rw [range_comp]
    exact (M.isCompact_range_stem _).image (s x.1).continuous
  have hside : ∀ p ∈ W, ∀ x, p ∈ A x →
      ∃ w, IsTangentTo (A x) p w ∧ (conj w * V p).im ≠ 0 := by
    rintro p hp ⟨i, k⟩ hpx
    rcases hstems p hp with rfl | h
    · refine ⟨_, (M.stem_start k).of_inter M.disc_mem ?_, hstem.ne'⟩
      rintro q ⟨⟨t, rfl⟩, hq⟩
      exact ⟨t, ((s i).injective ((hs i).2 hq)).symm⟩
    · rw [h i k hpx]
      refine ⟨(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (s i) (M.basePoint k) : ℂ →L[ℝ] ℂ)
        (velocity (M.circle k) (Circle.exp (M.baseAngle k))), ?_, ?_⟩
      · show IsTangentTo (range (s i ∘ M.stem k)) _ _
        rw [range_comp]
        exact (M.stem_tangent k).image (s i)
      have e := im_ne_zero_of_pointsTo_orient (hgi i) (hP i) k (Circle.exp (M.baseAngle k))
      rwa [movedCircle, MOV.velocity_comp (M.circle_attaching.1 k).contMDiff (s i).contMDiff] at e
  -- a small time
  have hself : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, PushApart Φ
      (⋃ k, range (orient (ε i) (M.movedCircle (s i)) k))
      (⋃ k, range (orient (ε i) (M.movedCircle (s i)) k)) t :=
    eventually_all.2 fun i => eventually_pushApart_self hΦ (hgo i) (hP i)
  have hpt : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q ∈ W, ∀ i,
      PushApart Φ {q} (⋃ k, range (orient (ε i) (M.movedCircle (s i)) k)) t :=
    (eventually_all_finite hfin).2 fun q _ => eventually_all.2 fun i =>
      eventually_pushApart_point hΦ (hgo i) (hP i) q
  obtain ⟨t, ⟨h₁, h₂, hA⟩, ht⟩ := ((hself.and
    (hpt.and (eventually_pushApart_points hΦ hfin hcompact hside))).filter_mono
      nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (s := {0}ᶜ))).exists
  have hz' : ∀ i, s i M.base = M.base := fun i => (hs i).2 hz
  have hzero : ∀ k, M.stem k 0 = M.base := fun k => M.stem_of_nonpos k 0 le_rfl
  have hone : ∀ k, M.stem k 1 = M.basePoint k := fun k => M.stem_of_one_le k 1 le_rfl
  refine ⟨⟨Φ, t, V, M.sect, M.zeros, M.sign⟩,
    ⟨hΦ, hV, ht, M.sect_continuous, M.zero_iff, M.zeros_simple, hbase⟩, rfl, rfl, rfl,
    fun i => ⟨hgo i, hP i, fun k u h0 => hoff _ (interior_subset
        (M.zeros_subset ((M.zero_iff _).1 h0))) (mem_iUnion.2 ⟨i, mem_iUnion.2
        ⟨k, range_orient (ε i) (M.movedCircle (s i)) k ▸ mem_range_self u⟩⟩), ?_, h₁ i,
      fun a b ha hb hab h0 q hq => h₂ q hq i a b ha hb hab h0 q rfl⟩,
    fun i => ⟨fun f => ?_, IsPushable.sum _ fun k _ => isPushable_single
      ⟨(s i).continuous.comp (M.stem_continuous k), by simpa [hzero, hz'] using hbase,
        by simpa [hone] using hpts i k, hA (i, k)⟩ 1, fun k => ?_⟩, hstem⟩
  · simp only [range_orient]
    exact fun h => hoff M.base hz (mem_iUnion.2 ⟨i, h⟩)
  · simp [movedTether, movedCircle, chainBoundary_single, hzero, hone, hz', orient_exp_signAngle,
      basePoint]
  · simpa [movedTether, movedCircle, orient_exp_signAngle, basePoint] using hpts i k

omit [Finite ι] in
/-- **On the standard and one moved system** they are data of a generator. -/
theorem IsSystemsData.isPairData {W : Set M.Surface} {ε : ι → Fin n → Bool}
    {I : IndexData M.Surface} (h : M.IsSystemsData s W ε I) {i j : ι}
    (hi : s i = Diffeomorph.refl 𝓘(ℝ, ℂ) M.Surface ∞) (hj : s j ∈ M.fixedGroup)
    {x : SymmetricProductSpace M.Surface n} (hW : M.cornerSet (s j) x ⊆ W) :
    M.IsPairData (s j) x (ε i) (ε j) I := by
  classical
  have hsys : ∀ l, IsSystemData I (M.cornerSet (s j) x) M.base
      (orient (ε l) (M.movedCircle (s l))) := fun l =>
    ⟨(h.system l).family, (h.system l).pointsTo, (h.system l).sect_ne_zero,
      (h.system l).basepoint_notMem, (h.system l).self,
      fun a b ha hb hab h0 p hp q hq => (h.system l).points a b ha hb hab h0 p (hW hp) q hq⟩
  have hcorner : ∀ k, M.basePoint k ∈ M.cornerSet (s j) x ∧
      s j (M.basePoint k) ∈ M.cornerSet (s j) x := fun k =>
    ⟨Or.inr (Or.inl (Or.inl ⟨k, rfl⟩)), Or.inr (Or.inl (Or.inr ⟨k, rfl⟩))⟩
  have htet : ∀ l, (∀ k, s l (M.basePoint k) ∈ M.cornerSet (s j) x) → s l M.base = M.base →
      IsTether I.push I.time (M.cornerSet (s j) x) (orient (ε l) (M.movedCircle (s l))) M.base
        (M.movedTether (s l) (ε l)) := fun l hl hz => by
    refine ⟨(h.tether l).boundary, fun γ hγ => ?_, fun k => ?_⟩
    · have h' := (h.tether l).pushable γ hγ
      obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hγ)
      obtain rfl : γ = s l ∘ M.stem k := Finset.mem_singleton.1 (Finsupp.support_single_subset hk)
      exact ⟨h'.continuous, Or.inl (by simp [M.stem_of_nonpos k 0 le_rfl, hz]),
        by simpa [M.stem_of_one_le k 1 le_rfl, basePoint] using hl k,
        fun a b ha hb hab h0 p hp q hq => h'.apart a b ha hb hab h0 p (hW hp) q hq⟩
    · simpa [movedTether, movedCircle, orient_exp_signAngle, basePoint] using hl k
  have hst := hsys i
  have htt := htet i (fun k => by simpa [hi] using (hcorner k).1) (by simp [hi])
  rw [hi] at hst htt
  exact ⟨⟨h.index.push, h.index.field, h.index.ne_zero, h.index.sect, h.index.zero_iff,
      h.index.sign, Or.inl rfl⟩, h.sect_eq, h.zeros_eq, h.sign_eq, hst, hsys j, htt,
    htet j (fun k => (hcorner k).2) (hj.2 (mem_of_mem_nhds M.disc_mem)), h.stem_side⟩

end Systems

variable {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}

/-- The standard system and a moved one, as systems moved by two maps. -/
def pairMaps (M : GradingModel n) (s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface) :
    Fin 2 → M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface :=
  ![Diffeomorph.refl 𝓘(ℝ, ℂ) M.Surface ∞, s]

/-- Both maps fix the disc. -/
theorem pairMaps_mem (hs : s ∈ M.fixedGroup) (i : Fin 2) : M.pairMaps s i ∈ M.fixedGroup := by
  fin_cases i
  · exact ⟨fun p _ => by
      show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id p : ℂ →L[ℝ] ℂ).det
      rw [mfderiv_id]
      exact lt_of_lt_of_eq one_pos (LinearMap.det_id).symm, fun _ _ => rfl⟩
  · exact hs

/-- The two systems cross. -/
theorem pairMaps_crosses (hs : M.IsGeneral s) (i j : Fin 2) (hij : i ≠ j) :
    Crosses (M.movedCircle (M.pairMaps s i)) (M.movedCircle (M.pairMaps s j)) := by
  have h := SmallTranslate.crosses_of_isTransversePair hs.transverse
  fin_cases i <;> fin_cases j
  exacts [absurd rfl hij, h, fun a b u t e e0 => h b a t u e.symm (by
    simp [pairMaps, movedCircle, Complex.mul_im] at e0 ⊢
    linarith), absurd rfl hij]

/-- The corners of a generator meet the stems of either system only at base points. -/
theorem cornerSet_stems (hs : M.IsGeneral s) {θ θ' : Fin n → ℝ}
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) = x)
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) = x) :
    ∀ p ∈ M.cornerSet s x, p = M.base ∨ ∀ i k,
      p ∈ range (M.pairMaps s i ∘ M.stem k) → p = M.pairMaps s i (M.basePoint k) := by
  have hm : ∀ {p : M.Surface} {i j : Fin n}, p ∈ range (M.movedCircle s i) →
      p ∈ range (s ∘ M.stem j) → p = s (M.basePoint j) := by
    rintro p i j ⟨t, rfl⟩ ⟨u, hu⟩
    exact congrArg s (eq_basePoint_of_mem (mem_range_self t) ⟨u, s.injective hu⟩)
  rintro p (rfl | (⟨a, rfl⟩ | ⟨a, rfl⟩) | hp)
  · exact Or.inl rfl
  · refine Or.inr (Fin.forall_fin_two.2 ⟨fun j => eq_basePoint_of_mem (mem_range_self _),
      fun j h => absurd (Or.inr h) (hs.base_off a j)⟩)
  · refine Or.inr (Fin.forall_fin_two.2 ⟨fun j h => absurd (Or.inr h) (hs.moved_off a j),
      fun j => hm (mem_range_self _)⟩)
  · obtain ⟨a, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hx.symm ▸ hp)
    obtain ⟨l, hl⟩ := SymmetricProductSpace.mem_points_mk.1 (hx'.symm ▸ hp)
    exact Or.inr (Fin.forall_fin_two.2
      ⟨fun j => eq_basePoint_of_mem (mem_range_self _), fun j => hm ⟨_, hl⟩⟩)

/-- The corners of a generator are finitely many. -/
theorem finite_cornerSet {θ : Fin n → ℝ}
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) = x) :
    (M.cornerSet s x).Finite :=
  Finite.insert _ (((finite_range _).union (finite_range _)).union
    ((finite_range fun k => M.circle k (Circle.exp (θ k))).subset fun _ hp =>
      SymmetricProductSpace.mem_points_mk.1 (hx.symm ▸ hp)))

/-- **Index data exist** for every choice of orientations. -/
theorem exists_isPairData (hs : M.IsGeneral s) {θ θ' : Fin n → ℝ}
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) = x)
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) = x)
    (ε ε' : Fin n → Bool) : ∃ I, M.IsPairData s x ε ε' I := by
  obtain ⟨I, hI⟩ := exists_isSystemsData (pairMaps_mem hs.mem) (pairMaps_crosses hs)
    (fun _ => ⟨0, 1, zero_ne_one, fun k _ => by fin_cases k <;> simp⟩)
    (finite_cornerSet hx) (Or.inl rfl)
    (Fin.forall_fin_two.2 ⟨fun k => Or.inr (Or.inl (Or.inl ⟨k, rfl⟩)),
      fun k => Or.inr (Or.inl (Or.inr ⟨k, rfl⟩))⟩) (cornerSet_stems hs hx hx') ![ε, ε']
  exact ⟨I, hI.isPairData (i := 0) (j := 1) rfl hs.mem subset_rfl⟩

/-- **Every generator has a value**: index data exist for all orientations. -/
theorem exists_hasValue (hs : M.IsGeneral s) {θ θ' : Fin n → ℝ}
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) = x)
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) = x) :
    ∃ q, M.HasValue s x q := by
  choose I hI using fun ε ε' => exists_isPairData hs hx hx' ε ε'
  exact ⟨_, θ, θ', I, hx, hx', hI, rfl⟩

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
