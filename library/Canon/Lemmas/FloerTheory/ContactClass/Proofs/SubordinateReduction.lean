/-
Signed counts reduce modulo two on the diagrams of a subordinate triple.
-/
import Canon.Lemmas.ContactCurves.CobordismReduction
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary
import Canon.Lemmas.FloerTheory.CorrectionTerm.Proofs.SignedLevels
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.VertexComplex
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension

/-!
# Reduction modulo two for a turned two-handle

A periodic domain of two families of an admissible triple is a triply periodic domain without
jump across the third family.  So both diagrams of a triple subordinate to a two-handle turned
around are admissible for all `Spin^c` structures, and at generic paths their signed counts
reduce to the counts modulo two (Ozsváth and Szabó, *Holomorphic disks and topological invariants
for closed three-manifolds*, Section 4 and Definition 8.8).  Reduction of hat classes is then a
map: a class over the integers that reduces to a class that is not zero is not zero, and the
class of an open book modulo two is determined by the homogeneous classes and the triangle map.

## Main results

* `FloerTheory.ContactClass.countsReduce_vertex`: the counts at a vertex reduce.
* `FloerTheory.ContactClass.existsUnique_reducesModTwo_vertex`: reduction at a vertex is a map.
* `FloerTheory.ContactClass.holdsForGenericPath_countsReduce`: on admissible diagrams.
* `FloerTheory.ContactClass.isAdmissibleDiagram_of_turnedTwoHandle`: the two diagrams are admissible.
* `FloerTheory.ContactClass.holdsForGenericPaths_countsReduce_turnedTwoHandle`: both reduce.
* `FloerTheory.ContactClass.holdsForGenericPaths_ne_zero_of_reducesModTwo`: lifts are not zero.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Degeneration ContactCurves.CobordismReduction
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)

noncomputable section

namespace FloerTheory.ContactClass

section Periodic

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [LocallyConnectedSpace S] {d : ℕ} {g h : Fin d → Circle → S}
  {b : Set S} {φ : S → ℤ}

omit [RiemannSurface S] in
/-- A periodic domain does not jump across a circle at a point off its two families. -/
theorem hasCircleJump_zero_of_isPeriodicDomain (hg : IsClosed (circleSet g))
    (hh : IsClosed (circleSet h)) (hφ : IsPeriodicDomain univ (circleSet g) (circleSet h) b φ)
    {T : Set S} (hT : circleSet g ∪ circleSet h ⊆ T) (γ : Circle → S) :
    HasCircleJump φ T γ 0 := by
  refine AbsoluteGrading.hasCircleJump_of_forall_hasJump fun t ht => ?_
  have hW : IsOpen (univ \ (circleSet g ∪ circleSet h)) := isOpen_univ.sdiff (hg.union hh)
  have hmem : γ (Circle.exp t) ∈ univ \ (circleSet g ∪ circleSet h) :=
    ⟨trivial, fun h' => ht (hT h')⟩
  have hev : ∀ᶠ p in 𝓝 (γ (Circle.exp t)), φ p = φ (γ (Circle.exp t)) :=
    mem_of_superset (hW.connectedComponentIn.mem_nhds (mem_connectedComponentIn hmem))
      fun p hp => hφ.1 _ hmem p hp
  have h := (tendsto_sidePoint γ t).eventually hev
  filter_upwards [nhdsWithin_le_nhds h,
    nhdsWithin_le_nhds ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually h)] with e e₁ e₂
  rw [e₁, e₂, sub_self]

/-- **The jumps of a periodic domain**: one number along each circle of either family, read off
the other. -/
theorem exists_circleJumps_of_isPeriodicDomain (hg : IsCurveFamily g) (hh : IsCurveFamily h)
    (hgh : Crosses g h) (hφ : IsPeriodicDomain univ (circleSet g) (circleSet h) b φ) :
    ∃ jg jh : Fin d → ℤ, (∀ i T, circleSet h ⊆ T → HasCircleJump φ T (g i) (jg i)) ∧
      ∀ i T, circleSet g ⊆ T → HasCircleJump φ T (h i) (jh i) := by
  have hgc : IsClosed (circleSet g) := isClosed_iUnion_of_finite hg.isClosed_range
  have hhc : IsClosed (circleSet h) := isClosed_iUnion_of_finite hh.isClosed_range
  have hs := isSplit_of_isPeriodicDomain hgc hhc
    (fun p hp => MOV.exists_isCrossingChart_of_crosses hg hh hgh hp) hφ
  have hs' : IsSplit (circleSet h) (circleSet g) φ := fun p => by
    obtain ⟨U, hU, hp, u, v, hu, hv, huv⟩ := hs p
    exact ⟨U, hU, hp, v, u, hv, hu, fun x hx => by
      rw [huv x ⟨hx.1, fun hh' => hx.2 hh'.symm⟩, add_comm]⟩
  have hfin : (circleSet g ∩ circleSet h).Finite := finite_curves_inter hg hh hgh
  choose jg hjg using Surgery.exists_hasJump_of_isSplit hg hhc hfin hs
  choose jh hjh using Surgery.exists_hasJump_of_isSplit hh hgc (inter_comm _ _ ▸ hfin) hs'
  exact ⟨jg, jh,
    fun i T hT => AbsoluteGrading.hasCircleJump_of_forall_hasJump fun t ht =>
      hjg i t fun h' => ht (hT h'),
    fun i T hT => AbsoluteGrading.hasCircleJump_of_forall_hasJump fun t ht =>
      hjh i t fun h' => ht (hT h')⟩

end Periodic

section Triple

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [LocallyConnectedSpace S] {d : ℕ} {a u v : Fin d → Circle → S} {z : S}

omit [RiemannSurface S] [LocallyConnectedSpace S] in
/-- Families whose crossings have a sign that is not zero cross. -/
private theorem crosses_of_crossingSign_ne_zero {g g' : Fin d → Circle → S}
    (h : ∀ (i j : Fin d) (s t : Circle), g i s = g' j t → crossingSign (g i) (g' j) s t ≠ 0) :
    Crosses g g' :=
  fun i j s t e h0 => h i j s t e (by simp [crossingSign, h0])

/-- A function without negative values off the circles of two families that vanishes off the
circles of three and is constant on the regions of the two vanishes off the two. -/
theorem eq_zero_of_eq_zero_offTriple {g h k : Fin d → Circle → S} {φ : S → ℤ} {b : Set S}
    (hg : IsCurveFamily g) (hh : IsCurveFamily h) (hk : IsCurveFamily k)
    (hφ : IsPeriodicDomain univ (circleSet g) (circleSet h) b φ)
    (h0 : ∀ p ∈ (circleSet g ∪ circleSet h ∪ circleSet k)ᶜ, φ p = 0) {q : S}
    (hq : q ∈ univ \ (circleSet g ∪ circleSet h)) : φ q = 0 := by
  have hW : IsOpen (univ \ (circleSet g ∪ circleSet h)) := isOpen_univ.sdiff
    ((isClosed_iUnion_of_finite hg.isClosed_range).union
      (isClosed_iUnion_of_finite hh.isClosed_range))
  obtain ⟨w, hwk, hw⟩ := (dense_compl_iUnion_range hk).inter_nhds_nonempty
    (hW.connectedComponentIn.mem_nhds (mem_connectedComponentIn hq))
  rw [← hφ.1 q hq w hw]
  exact h0 w fun hw' => hw'.elim (connectedComponentIn_subset _ _ hw).2 hwk

/-- **The two pairs with the first family of an admissible triple are admissible.** -/
theorem isAdmissibleDiagram_pairs_of_triple (ha : IsCurveFamily a) (hu : IsCurveFamily u)
    (hv : IsCurveFamily v) (hau : Crosses a u) (hav : Crosses a v)
    (H : ∀ P, IsTriplyPeriodicDomain a u v z P →
      (∀ p ∈ (circleSet a ∪ circleSet u ∪ circleSet v)ᶜ, 0 ≤ P p) →
      ∀ p ∈ (circleSet a ∪ circleSet u ∪ circleSet v)ᶜ, P p = 0) :
    IsAdmissibleDiagram univ a u {z} ∧ IsAdmissibleDiagram univ a v {z} := by
  constructor
  · intro φ hφ hpos q hq
    obtain ⟨ja, ju, hja, hju⟩ := exists_circleJumps_of_isPeriodicDomain ha hu hau hφ
    have hP : IsTriplyPeriodicDomain a u v z φ := by
      refine ⟨ja, ju, 0, fun x hx y hy => hφ.1 x ⟨trivial, fun h => hx (Or.inl h)⟩ y
          (connectedComponentIn_mono _ (show (circleSet a ∪ circleSet u ∪ circleSet v)ᶜ ⊆
            univ \ (circleSet a ∪ circleSet u) from fun w hw => ⟨trivial, fun h => hw (Or.inl h)⟩)
          hy),
        hφ.2.1 z rfl, fun i => hja i _ fun w hw => Or.inl (Or.inl hw),
        fun i => hju i _ fun w hw => Or.inl (Or.inl hw), fun i => ?_⟩
      exact hasCircleJump_zero_of_isPeriodicDomain (isClosed_iUnion_of_finite ha.isClosed_range)
        (isClosed_iUnion_of_finite hu.isClosed_range) hφ (fun w hw => Or.inl hw) (v i)
    exact eq_zero_of_eq_zero_offTriple ha hu hv hφ
      (H φ hP fun p hp => hpos p ⟨trivial, fun h => hp (Or.inl h)⟩) hq
  · intro φ hφ hpos q hq
    obtain ⟨ja, jv, hja, hjv⟩ := exists_circleJumps_of_isPeriodicDomain ha hv hav hφ
    have hsub : ∀ w, w ∈ circleSet a ∪ circleSet v →
        w ∈ circleSet a ∪ circleSet u ∪ circleSet v := fun w hw => hw.imp_left Or.inl
    have hP : IsTriplyPeriodicDomain a u v z φ := by
      refine ⟨ja, 0, jv, fun x hx y hy => hφ.1 x ⟨trivial, fun h => hx (hsub x h)⟩ y
          (connectedComponentIn_mono _ (show (circleSet a ∪ circleSet u ∪ circleSet v)ᶜ ⊆
            univ \ (circleSet a ∪ circleSet v) from fun w hw => ⟨trivial, fun h => hw (hsub w h)⟩)
          hy),
        hφ.2.1 z rfl, fun i => hja i _ fun w hw => Or.inl (Or.inr hw), fun i => ?_,
        fun i => hjv i _ fun w hw => Or.inl (Or.inl hw)⟩
      exact hasCircleJump_zero_of_isPeriodicDomain (isClosed_iUnion_of_finite ha.isClosed_range)
        (isClosed_iUnion_of_finite hv.isClosed_range) hφ (fun w hw => Or.inl hw) (u i)
    have h0 := H φ hP fun p hp => hpos p ⟨trivial, fun h => hp (hsub p h)⟩
    exact eq_zero_of_eq_zero_offTriple ha hv hu hφ
      (fun p hp => h0 p fun h => hp (h.elim (Or.imp_left Or.inl) fun h => Or.inl (Or.inr h))) hq

end Triple

section Counts

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {hd : 0 < D.genus + 1 - 1}
  {J : D.StructurePath}

omit [CompactSpace Y] in
/-- **Signed counts reduce** at a regular path on generators with a domain antichain. -/
theorem countsReduce_of_isRegular (hJ : IsRegular D hd J) {G : Set D.Generator}
    (hanti : FlavourLevels.HasDomainAntichain (pointed D hd) G) (or : D.Orientations) :
    CountsReduce or J G := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  obtain ⟨l, w, hw⟩ := (data D hd).exists_range_eq_marked
  have hz : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (pointed D hd).w_notMem (0 : Fin 1)
  have hnn : ∀ (x y : D.Generator) (s : Disc D.lower D.upper J x y) n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint s.1.1 n → 0 ≤ n := by
    rintro x y ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ n hn
    exact GLUA.isClassMultiplicity_nonneg (data D hd).toNearlySymmetricData hJ.1 hu
      ((pointed D hd).w_notMem (0 : Fin 1)) hn
  intro x y n
  have hfin := (data D hd).finite_levelDisc (by norm_num) ENNReal.ofNat_ne_top hJ.1 hJ.2 rfl
    (0 : Fin 1) hw hanti x.2 y.2 n
  rw [integralHomology_count_eq_weightCount or J hnn hz hfin]
  rcases lt_or_ge n 0 with hn | hn
  · rw [DiscLevels.weightCount_of_neg hnn x.1 y.1 hn, Int.cast_zero]
    exact (DiscLevels.count_of_neg x.1 y.1 hn).symm
  · have := Fintype.ofFinite (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x.1 y.1 n)
    refine Eq.trans ?_ (DiscLevels.levelCount_eq_natCard ha hb hab hz hn hfin).symm
    change (((∑ᶠ s : DiscLevels.LevelDisc D.lower D.upper D.basepoint J x.1 y.1 n,
      CoherentOrientation.diskSign or (x := x.1) (y := y.1) J s.1.1.1 s.1.2.1 : ℤ)) : ZMod 2) = _
    rw [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype, Int.cast_sum]
    refine (Finset.sum_congr rfl fun s _ => ?_).trans ((Finset.sum_const (1 : ZMod 2)).trans ?_)
    · rcases CorrectionTerm.diskSign_eq_one_or hJ or x.1 y.1 s.1 with h | h <;> rw [h] <;> decide
    · rw [nsmul_one]; rfl

/-- **The counts at a vertex reduce**: for every system of orientations, on its structure. -/
theorem countsReduce_vertex {X : BasedThreeManifold} {f : Flavour}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} (n : FloerVertex X f s)
    (or : n.diagram.Orientations) :
    CountsReduce or n.path (n.diagram.spinGenerators s) := by
  by_cases hd : 0 < n.diagram.genus + 1 - 1
  · exact countsReduce_of_isRegular (GenericPaths.isRegular_of_mem hd n.mem_generic)
      (GenericPaths.hasDomainAntichain_of_isAdmissibleFor hd n.isAdmissible) or
  · exact countsReduce_of_genus (by omega)

/-- **Reduction of hat classes at a vertex is a map**: every class has exactly one reduction. -/
theorem existsUnique_reducesModTwo_vertex {X : BasedThreeManifold}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} (n : FloerVertex X Flavour.hat s)
    (or : n.diagram.Orientations)
    (c : n.diagram.integralHomology or n.path Flavour.hat (n.diagram.spinGenerators s)) :
    ∃! e : n.diagram.homology n.path Flavour.hat (n.diagram.spinGenerators s),
      AnalyticDiagram.ReducesModTwo c e :=
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  existsUnique_reducesModTwo (countsReduce_vertex n or) c

omit [CompactSpace Y] in
/-- **On an admissible diagram the counts reduce** at generic paths, on every set of
generators. -/
theorem holdsForGenericPath_countsReduce :
    D.HoldsForGenericPath fun J => IsAdmissibleDiagram univ D.lower D.upper {D.basepoint} →
      ∀ (or : D.Orientations) (G : Set D.Generator), CountsReduce or J G := by
  by_cases hg : 0 < D.genus + 1 - 1
  · refine AnalyticDiagram.holdsForGenericPath_mono
      (AnalyticBridge.holdsForGenericPath_isRegular D hg) fun J hJ hadm or G => ?_
    refine countsReduce_of_isRegular hJ
      (FlavourLevels.hasDomainAntichain_of_isAdmissible (D := pointed D hg) ?_ G) or
    exact (congrArg (IsAdmissibleDiagram univ D.lower D.upper) range_const).mpr hadm
  · exact ⟨univ, isOpen_univ, trivial, univ, IsGδ.univ, dense_univ, fun J _ _ or G =>
      countsReduce_of_genus (by omega)⟩

end Counts

variable {X : BasedThreeManifold} {X₀ : BasedThreeManifold}
  {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀} {T : Knot.Tube K}
  {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

/-- **Both diagrams of a turned two-handle are admissible**: their periodic domains are triply
periodic domains of the admissible triple. -/
theorem isAdmissibleDiagram_of_turnedTwoHandle (σ : TurnedTwoHandleTriple h D₀ J₀ D J) :
    IsAdmissibleDiagram univ D₀.lower D₀.upper {D₀.basepoint} ∧
      IsAdmissibleDiagram univ D.lower D.upper {D.basepoint} := by
  obtain ⟨e, ⟨hlow, hup, -, hz, -, -, -⟩, -, -, ⟨hT, -⟩, hadm⟩ := σ.surfaceEquiv
  obtain ⟨hS, ha, hc, hb, hac, hab, -, -⟩ := hT
  have := hS.compactSpace
  have : LocallyConnectedSpace D₀.Surface := ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨hpair, hpair'⟩ := isAdmissibleDiagram_pairs_of_triple (u := D₀.upper) (v := σ.third)
    (Diag.isCurveFamily_of_isSmoothEmbedding ha.1 ha.2.1)
    (Diag.isCurveFamily_of_isSmoothEmbedding hb.1 hb.2.1)
    (Diag.isCurveFamily_of_isSmoothEmbedding hc.1 hc.2.1)
    (crosses_of_crossingSign_ne_zero hab) (crosses_of_crossingSign_ne_zero hac) hadm
  refine ⟨hpair, fun φ hφ hpos q hq => ?_⟩
  have hsUnion : ∀ {m n : ℕ} {g : Fin m → Circle → D₀.Surface} {g' : Fin n → Circle → D.Surface},
      (range fun i => range (e ∘ g i)) = range (range ∘ g') →
        e '' circleSet g = circleSet g' := fun {m n g g'} hset => by
    have := congrArg sUnion hset
    simpa only [sUnion_range, range_comp e, ← image_iUnion, circleSet, Function.comp_apply]
      using this
  have hA : e.symm '' circleSet D.lower = circleSet D₀.lower := by
    rw [← hsUnion hlow, ← image_comp, e.symm_comp_self, image_id]
  have hB : e.symm '' circleSet D.upper = circleSet σ.third := by
    rw [← hsUnion hup, ← image_comp, e.symm_comp_self, image_id]
  have hP : IsPeriodicDomain univ (circleSet D₀.lower) (circleSet σ.third) {D₀.basepoint}
      (φ ∘ e) := by
    have := Diag.isPeriodicDomain_image (f := e.symm) e.symm.isEmbedding (φ := φ ∘ e)
      (by simpa [Function.comp_assoc] using hφ)
    rwa [image_univ, e.symm.range_coe, hA, hB, image_singleton, ← hz, e.symm_apply_apply] at this
  have hmem : ∀ p, p ∈ univ \ (circleSet D₀.lower ∪ circleSet σ.third) ↔
      e p ∈ univ \ (circleSet D.lower ∪ circleSet D.upper) := fun p => by
    rw [← hsUnion hlow, ← hsUnion hup]
    simp [e.injective.mem_set_image]
  have h0 := hpair' _ hP (fun p hp => hpos (e p) ((hmem p).1 hp)) (e.symm q)
    ((hmem _).2 (by rwa [e.apply_symm_apply]))
  simpa using h0

/-- **The counts of both diagrams of a turned two-handle reduce** at generic paths, on every set
of generators and for every system of orientations. -/
theorem holdsForGenericPaths_countsReduce_turnedTwoHandle (h : W.IsTwoHandle T c)
    (D₀ : AnalyticDiagram (-X₀.orientation)) (D : AnalyticDiagram (-X.orientation)) :
    D₀.HoldsForGenericPath fun J₀ => D.HoldsForGenericPath fun J =>
      TurnedTwoHandleTriple h D₀ J₀ D J →
        (∀ (or₀ : D₀.Orientations) (G : Set D₀.Generator), CountsReduce or₀ J₀ G) ∧
          ∀ (or : D.Orientations) (G : Set D.Generator), CountsReduce or J G :=
  AnalyticDiagram.holdsForGenericPath_mono holdsForGenericPath_countsReduce fun _ hJ₀ =>
    AnalyticDiagram.holdsForGenericPath_mono holdsForGenericPath_countsReduce fun _ hJ σ =>
      have hσ := isAdmissibleDiagram_of_turnedTwoHandle σ
      ⟨hJ₀ hσ.1, hJ hσ.2⟩

/-- **Lifts are not zero**: at generic paths of the diagrams of a turned two-handle a class over
the integers that reduces modulo two to a class that is not zero is not zero. -/
theorem holdsForGenericPaths_ne_zero_of_reducesModTwo (h : W.IsTwoHandle T c)
    (D₀ : AnalyticDiagram (-X₀.orientation)) (D : AnalyticDiagram (-X.orientation)) :
    D₀.HoldsForGenericPath fun J₀ => D.HoldsForGenericPath fun J =>
      TurnedTwoHandleTriple h D₀ J₀ D J →
        ∀ (or : D.Orientations) (c : D.integralHomology or J Flavour.hat Set.univ)
          (e : D.homology J Flavour.hat Set.univ),
          AnalyticDiagram.ReducesModTwo c e → e ≠ 0 → c ≠ 0 :=
  AnalyticDiagram.holdsForGenericPath_mono
    (holdsForGenericPaths_countsReduce_turnedTwoHandle h D₀ D) fun _ h₀ =>
      AnalyticDiagram.holdsForGenericPath_mono h₀ fun _ hJ σ or _ _ hc he =>
        have : Finite D.Generator := AnalyticBridge.finite_generator D
        ne_zero_of_reducesModTwo ((hJ σ).2 or _) hc he

end FloerTheory.ContactClass

end
