/-
The limits of sequences of twisted curves of index zero and one.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerField
import Canon.Lemmas.BorderedFloer.Strips.Compactness.EndKinds
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.Genericity
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.EastEnds
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.TwoLevels
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.ConstantCurve

/-!
# The kinds of limits of twisted curves

Where the non-trivial static simple curves have weight at least one and the twisted ones at least
zero, the static levels, the levels of chords lost, the excess and twice the defects are at most the
index.  So in index zero the maps themselves converge in the space, and in index one they do, or
break into a static curve of index one and a twisted one of index zero, or tend to a twisted curve
of index zero with the chords changed at east infinity.

## Main results

* `BorderedFloer.Isotopy.LimitLevels.count_le`: the count.
* `BorderedFloer.Isotopy.TwistedDiagram.IsRegularStructure.exists_tendsto_of_index_zero`:
  compactness in index zero.
* `BorderedFloer.Isotopy.TwistedDiagram.IsRegularStructure.exists_end_of_index_one`: the ends in
  index one.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {J : H.StructureFamily} {V : H.Surface → ℂ} {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {G : Type*} [MetricSpace G]
  {e : SymmetricProductSpace H.Surface H.genus → G} {U : Set H.Surface}
  {K : H.structuresSplitOver U} {p : ℝ≥0∞} [Fact (1 ≤ p)] {R R₁ R₂ : Set ℝ}

/-- The weight of a curve made of trivial strips is not negative. -/
theorem IsSimpleCurve.levelWeight_nonneg {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (hU : U ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver U)
    (hV : Strips.IsAngularField H.1 V) (hn : H.IsDomain Pm Pp u v n) (hu : ∀ q, u q ∈ x.1) :
    0 ≤ levelWeight H.1 V x y n ρs Pm Pp v := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have h0 : ∀ a ∉ H.alphaSet ∪ H.betaSet, n a = 0 := fun a ha => by
    obtain ⟨w, hw, hwn⟩ := hn
    refine (hwn a ha).unique (hasDiscWinding_zero_of_forall_ne
      SymmetricProductSpace.isQuotientMap_mk mk_fibres
      (MultiplicityUnique.continuousOn_diskExtension w) fun z hz p hp i hi => ha (.inl ?_))
    rw [diskExtension, dif_pos hz] at hp
    refine (x.2.1 (((points_of_eventually_const hJ h hw (fun q _ => ?_) ⟨z, hz⟩).2 a).1
      (hp ▸ SymmetricProductSpace.mem_points_mk.2 ⟨i, hi⟩))).1.1
    have hfin : (x.1 \ {u q}).Finite := (CurvePunctures.finite_generator x).subset sdiff_subset
    filter_upwards [h.continuous.1.continuousAt (hfin.isClosed.isOpen_compl.mem_nhds
      (show u q ∉ x.1 \ {u q} from fun h => h.2 rfl))] with r hr
    exact by_contra fun hne => hr ⟨hu r, hne⟩
  have he : H.eulerMeasure n = 0 := by
    have h' : EqOn n 0 (offCurves (fun _ : Fin 1 => H.alphaSet) fun _ => H.betaSet) := fun a ha =>
      h0 a (by rwa [offCurves_eq] at ha)
    refine Eq.trans ?_ (map_zero (AddMonoidHom.mk' H.eulerMeasure eulerMeasure_add))
    simp [AnalyticBorderedDiagram.eulerMeasure, FloerAnalysis.eulerMeasure_congr h',
      h0 _ (H.sectorPoint_notMem _)]
  rw [levelWeight, Adjunction.maslovNumber_eq_two_mul_eulerMeasure hV
    (h.isChordDomain hU hJ hn).eq_on_regions (h.hasCornerJumps hn), he]
  positivity

namespace LimitLevels

variable {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- The weights of the levels are at least one, and at least zero for the twisted level. -/
theorem le_levelWeight (D : LimitLevels H J V x y n ρs e w) (hU : U ∈ 𝓝 H.puncture)
    (hV : Strips.IsAngularField H.1 V)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver U)
    (hmid : H.IsRegularStructure p ⟨J, hJ⟩ 0 R) (hbot : H.bot.IsRegularStructure p ⟨J, hJ⟩ 1 R₁)
    (htop : H.top.IsRegularStructure p ⟨J, hJ⟩ 1 R₂) (i : Fin D.m) :
    (if i = D.i₀ then 0 else 1) ≤ levelWeight H.1 V (D.z i.castSucc) (D.z i.succ) (D.nl i)
      (D.ρl i) (D.Pml i) (D.Ppl i) (D.vl i) := by
  have hs : ∀ {o}, compare i D.i₀ = o → IsSimpleCurve (H.stage o) J (D.z i.castSucc) (D.z i.succ)
      (D.ρl i) (D.Pml i) (D.Ppl i) (D.El i) (D.ul i) (D.vl i) := fun ho => ho ▸ D.isSimpleCurve i
  split_ifs with hi
  · by_cases h : ∃ q, D.ul i q ∉ (D.z i.castSucc).1
    · exact_mod_cast hmid.le_levelWeight V hV _ _ _ _ _ _ _ _ _ _ _ (hs (compare_eq_iff_eq.2 hi))
        (D.isTautological_level i) (D.isDomain_level i) (D.nonempty i) h
    · exact (hs (compare_eq_iff_eq.2 hi)).levelWeight_nonneg hU hJ hV (D.isDomain_level i)
        fun q => by_contra fun hq => h ⟨q, hq⟩
  · rcases lt_or_gt_of_ne hi with h | h
    · exact_mod_cast hbot.le_levelWeight V hV _ _ _ _ _ _ _ _ _ _ _ (hs (compare_lt_iff_lt.2 h))
        (D.isTautological_level i) (D.isDomain_level i) (D.nonempty i) (D.nontrivial i hi)
    · exact_mod_cast htop.le_levelWeight V hV _ _ _ _ _ _ _ _ _ _ _ (hs (compare_gt_iff_gt.2 h))
        (D.isTautological_level i) (D.isDomain_level i) (D.nonempty i) (D.nontrivial i hi)

/-- **The count.**  The levels, the levels of chords lost, the excess and twice the defects exceed
the index by at most one; if so, every static level has weight one and the twisted one weight
zero. -/
theorem count_le (D : LimitLevels H J V x y n ρs e w)
    (hw : ∀ i, (if i = D.i₀ then 0 else 1) ≤ levelWeight H.1 V (D.z i.castSucc) (D.z i.succ)
      (D.nl i) (D.ρl i) (D.Pml i) (D.Ppl i) (D.vl i))
    {K : ℕ} (hK : H.embeddedIndex x y n ρs = K) :
    D.m + (ρs.length - ∑ i, (D.ρl i).length) + D.excess + 2 * ∑ i, D.δ i ≤ K + 1 ∧
      (D.m + (ρs.length - ∑ i, (D.ρl i).length) + D.excess + 2 * ∑ i, D.δ i = K + 1 →
        ∀ i, levelWeight H.1 V (D.z i.castSucc) (D.z i.succ) (D.nl i) (D.ρl i) (D.Pml i)
          (D.Ppl i) (D.vl i) = if i = D.i₀ then 0 else 1) := by
  have hm : ∑ i : Fin D.m, (if i = D.i₀ then (0 : ℚ) else 1) + 1 = D.m := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ D.i₀), if_pos rfl, add_zero,
      Finset.sum_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)]
    have := D.i₀.pos
    simp [Finset.card_erase_of_mem, Nat.cast_sub (show 1 ≤ D.m from this)]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin D.m))) fun i _ => hw i
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le D.length_le
  have hdq : (ρs.length : ℚ) = ∑ i, ((D.ρl i).length : ℚ) + d := by exact_mod_cast hd
  have key := D.index_eq
  rw [hK, hdq] at key
  have hd' : ρs.length - ∑ i, (D.ρl i).length = d := by omega
  rw [hd']
  constructor
  · have : ((D.m + d + D.excess + 2 * ∑ i, D.δ i : ℕ) : ℚ) ≤ ((K + 1 : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast this
  · intro heq i
    have hq : (D.m : ℚ) + d + D.excess + 2 * ∑ i, (D.δ i : ℚ) = K + 1 := by exact_mod_cast heq
    exact ((Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin D.m)))
      fun j _ => hw j).1 (by linarith) i (Finset.mem_univ i)).symm

/-- **No loss.**  With one level, no defect, no excess and no level lost, the maps converge in the
space of tautological maps. -/
theorem exists_tendsto_of_no_loss (D : LimitLevels H J V x y n ρs e w) (hU : IsOpen U)
    (hpU : H.puncture ∈ U)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver U) (he : Continuous e)
    (he' : Function.Injective e) (hm : D.m = 1) (hδ : D.δ D.i₀ = 0)
    (hlen : ∑ i, (D.ρl i).length = ρs.length) (hex : D.excess = 0) :
    ∃ v : tautMaps H J x y n ρs, Tendsto w atTop (𝓝 v.1) := by
  obtain ⟨hmem, -⟩ := D.mem_tautMaps_of_one_level hm hδ
  have hb : ∀ l, D.blk l = D.i₀ := fun l => Fin.ext (by omega)
  have hinj : ∀ {l l'}, D.τ l' = D.τ l → l' = l := fun h =>
    D.eq_of_length_eq hlen (by rw [hb, hb]) h
  have hρ : D.ρl D.i₀ = ρs := by
    refine D.chordList_eq D.i₀ (t := D.τ) (fun a b hab =>
      (D.τ_le a b hab.le (by rw [hb, hb])).lt_of_ne fun h => hab.ne (hinj h))
      (fun s => exists_congr fun l => (and_iff_right (hb l)).symm) fun l d => ?_
    have h := D.mem_iff_of_full hU hpU hJ (l := l) (fun l' _ h => hinj h) (D.exists_full hex l) d
    rw [h, hb l]
  exact ⟨⟨D.wl D.i₀, by rwa [hρ] at hmem⟩,
    D.system.tendsto_of_eq_one hm he he' (D.stripForm_eq D.i₀)⟩

end LimitLevels

/-- **Compactness in index zero.**  A sequence of twisted tautological maps of index zero has a
subsequence that converges in the space. -/
theorem TwistedDiagram.IsRegularStructure.exists_tendsto_of_index_zero
    (hmid : H.IsRegularStructure p K 0 R) (hbot : H.bot.IsRegularStructure p K 1 R₁)
    (htop : H.top.IsRegularStructure p K 1 R₂)
    (hH : H.IsBirth) (hU : U ∈ 𝓝 H.puncture) (hV : IsAngularField H V) (he : Continuous e)
    (he' : Function.Injective e) (hi : H.embeddedIndex x y n ρs = 0)
    (w : ℕ → tautMaps H (K.1 : H.StructureFamily) x y n ρs) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p, Tendsto (w ∘ φ) atTop (𝓝 p) := by
  obtain ⟨U', hU', hpU', hJ'⟩ := exists_isOpen_structuresSplitOver H.1 hU K.2
  obtain ⟨φ, hφ, ⟨D⟩⟩ := exists_limitLevels hH hU' hpU' hJ' hV he he' w
  obtain ⟨hle, -⟩ := D.count_le (D.le_levelWeight hU hV.toIsAngularField K.2 hmid hbot htop)
    (K := 0) (by simpa using hi)
  have hlen := D.length_le
  have hm := D.i₀.pos
  obtain ⟨p, hp⟩ := D.exists_tendsto_of_no_loss hU' hpU' hJ' he he' (by omega)
    (by
      have := Finset.single_le_sum (f := D.δ) (fun i _ => Nat.zero_le _) (Finset.mem_univ D.i₀)
      omega)
    (by omega) (by omega)
  exact ⟨φ, hφ, p, tendsto_subtype_rng.2 hp⟩

/-- **The ends in index one.**  A sequence of twisted tautological maps of index one has a
subsequence that converges in the space, or to the map of an end at east infinity, or breaks into
the two stories of an end below or above. -/
theorem TwistedDiagram.IsRegularStructure.exists_end_of_index_one
    (hmid : H.IsRegularStructure p K 0 R) (hbot : H.bot.IsRegularStructure p K 1 R₁)
    (htop : H.top.IsRegularStructure p K 1 R₂)
    (hH : H.IsBirth) (hU : U ∈ 𝓝 H.puncture) (hV : IsAngularField H V) (he : Continuous e)
    (he' : Function.Injective e) (hi : H.embeddedIndex x y n ρs = 1)
    (w : ℕ → tautMaps H (K.1 : H.StructureFamily) x y n ρs) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ v : tautMaps H (K.1 : H.StructureFamily) x y n ρs,
          Tendsto (fun j => (w (φ j)).1) atTop (𝓝 v.1)) ∨
      (∃ v, H.IsEastMap K.1 x y n ρs v ∧ Tendsto (fun j => (w (φ j)).1) atTop (𝓝 v)) ∨
      ∃ (v : Fin 2 → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
        (Q : Fin 3 → SymmetricProductSpace H.Surface H.genus)
        (W : Fin 2 → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus) (c : ℕ → Fin 2 → ℝ),
        IsChainLimit (fun j z => e (stripForm (w (φ j)).1 z)) 2 (e ∘ Q) (fun i z => e (W i z)) c ∧
        (∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (v i) z = W i z) ∧
        (((∀ j, c j 1 = 0) ∧ ∃ a l, H.IsLowerPair K.1 x y n ρs a l (v 0) (v 1)) ∨
          ((∀ j, c j 0 = 0) ∧ ∃ a l, H.IsUpperPair K.1 x y n ρs a l (v 0) (v 1)))) := by
  obtain ⟨U', hU', hpU', hJ'⟩ := exists_isOpen_structuresSplitOver H.1 hU K.2
  obtain ⟨φ, hφ, ⟨D⟩⟩ := exists_limitLevels hH hU' hpU' hJ' hV he he' w
  refine ⟨φ, hφ, ?_⟩
  obtain ⟨hle, heq⟩ := D.count_le (D.le_levelWeight hU hV.toIsAngularField K.2 hmid hbot htop)
    (K := 1) (by simpa using hi)
  have hlen := D.length_le
  have hpos := D.i₀.pos
  have hδ : ∀ i, D.δ i = 0 := fun i => by
    have := Finset.single_le_sum (f := D.δ) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hδ' : ∑ i, D.δ i = 0 := Finset.sum_eq_zero fun i _ => hδ i
  by_cases hm : D.m = 2
  · exact .inr (.inr (D.exists_pair hU' hpU' hJ' hm hδ (heq (by omega)) (by omega) (by omega)))
  have hm : D.m = 1 := by omega
  by_cases hno : ∑ i, (D.ρl i).length = ρs.length ∧ D.excess = 0
  · exact .inl (D.exists_tendsto_of_no_loss hU' hpU' hJ' he he' hm (hδ _) hno.1 hno.2)
  refine .inr (.inl ⟨D.wl D.i₀, D.isEastMap hU' hpU' hJ' hi hm (hδ _)
    ((heq (by omega) _).trans (if_pos rfl)) (by omega),
    D.system.tendsto_of_eq_one hm he he' (D.stripForm_eq D.i₀)⟩)

end BorderedFloer.Isotopy

end
