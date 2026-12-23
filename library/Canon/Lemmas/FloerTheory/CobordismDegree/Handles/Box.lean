/-
The value of a cup product on a fundamental cycle is the sum over boxes in the handles.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.Handles.Concentration

/-!
# The cup product on the boxes of the handles

A product of a class on the middle discs and a class which vanishes near the boundary is
supported in the interiors of the handles.  There the fundamental cycle may be replaced by the sum
of one box for each handle.

## Main results

* `FloerTheory.CobordismDegree.IsTwoHandles.linearCombination_eq_boxesChain`: the boxes represent the
  fundamental class.
* `FloerTheory.CobordismDegree.IsTwoHandles.linearCombination_cochainCup_handles`: the product on the
  boxes.
-/

open Set Metric Filter Topology Module AlgebraicTopology
open SingularSimplex (affine affineSimplex)
open Manifold.FlatTorus (cubeVertex cubeCentre)
open FloerTheory.NegativeDefinite.TraceSquare
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.CobordismDegree

/-- The box is in the range of the map through which it is read. -/
theorem boxChain_mem_singularChainsIn {Y : Type} [TopologicalSpace Y] {d : ℕ}
    (g : C(EuclideanSpace ℝ (Fin d), Y)) : boxChain g ∈ singularChainsIn Y (range g) d := by
  refine Submodule.sum_mem _ fun π _ => Submodule.smul_of_tower_mem _ _ ?_
  refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1
  rw [affineSimplex, SingularSimplex.toMap_ofMap]
  exact ⟨_, rfl⟩

namespace IsTwoHandles

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 4) X} {C : Set X}
  {h : Fin n → Plane × Plane → X} {r : ℝ}

/-- The image of an open set of inner points of a handle is open. -/
theorem isOpen_image (H : IsTwoHandles o C h) (j : Fin n) {U : Set (Plane × Plane)} (hU : IsOpen U)
    (hUs : U ⊆ ball 0 1 ×ˢ ball 0 1) : IsOpen (H.handleMap j '' (Subtype.val ⁻¹' U)) := by
  have hg := H.isClosedEmbedding_handlesMap
  have hB : IsClosed (H.handlesMap '' ({j} ×ˢ (Subtype.val ⁻¹' U))ᶜ) :=
    hg.isClosedMap _ ((isOpen_discrete _).prod (hU.preimage continuous_subtype_val)).isClosed_compl
  convert (H.isClosed.union hB).isOpen_compl using 1
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    rintro (hC | ⟨p, hp, e⟩)
    · exact ((mem_ball_zero_iff.1 (hUs hq).1).ne ((H.mem_iff j q.2).1 hC)).elim
    · exact hp ((hg.injective (a₁ := p) (a₂ := (j, q)) e) ▸ ⟨rfl, hq⟩)
  · intro hx
    rcases H.mem_or_mem_range x with hC | ⟨p, rfl⟩
    · exact (hx (Or.inl hC)).elim
    · have hp : p ∈ ({j} ×ˢ (Subtype.val ⁻¹' U) : Set (Fin n × ↥fullHandle)) :=
        not_not.1 fun hp => hx (Or.inr ⟨p, hp, rfl⟩)
      obtain ⟨i, q⟩ := p
      obtain ⟨rfl, hq⟩ := hp
      exact ⟨q, hq, rfl⟩

omit [T2Space X] in
/-- A neighbourhood of the boundary contains the outer parts of the handles. -/
theorem exists_radius (H : IsTwoHandles o C h) {O : Set X} (hO : IsOpen O)
    (hbO : (𝓡∂ 4).boundary X ⊆ O) :
    ∃ r ∈ Ioo (3 / 4 : ℝ) 1, ∀ j, ∀ q ∈ fullHandle, r ≤ ‖q.2‖ → h j q ∈ O := by
  have : CompactSpace ↥fullHandle := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  set Bad : Set (Fin n × ↥fullHandle) := H.handlesMap ⁻¹' Oᶜ
  have hBad : IsCompact Bad := (hO.isClosed_compl.preimage (map_continuous _)).isCompact
  have hlt : ∀ q ∈ Bad, ‖(q.2 : Plane × Plane).2‖ < 1 := fun q hq =>
    lt_of_le_of_ne (mem_closedBall_zero_iff.1 q.2.2.2) fun h1 =>
      hq (hbO (H.isBoundaryPoint q.1 q.2 q.2.2 h1))
  rcases Bad.eq_empty_or_nonempty with he | hne
  · exact ⟨4 / 5, by norm_num, fun j q hq _ =>
      not_not.1 fun hn => (he ▸ notMem_empty ((j, ⟨q, hq⟩) : Fin n × ↥fullHandle)) hn⟩
  · obtain ⟨q₀, hq₀, hmax⟩ := hBad.exists_isMaxOn hne
      (continuous_norm.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_snd))).continuousOn
    set m := ‖(q₀.2 : Plane × Plane).2‖
    obtain ⟨r, hr1, hr2⟩ := exists_between (max_lt (show (3 / 4 : ℝ) < 1 by norm_num) (hlt q₀ hq₀))
    refine ⟨r, ⟨(le_max_left _ _).trans_lt hr1, hr2⟩, fun j q hq hrq => not_not.1 fun hn => ?_⟩
    have h3 : ‖q.2‖ ≤ m := isMaxOn_iff.1 hmax (j, ⟨q, hq⟩) hn
    linarith [le_max_right (3 / 4 : ℝ) m]

/-- The chain of the boxes of the handles. -/
def boxesChain (H : IsTwoHandles o C h) (hr : r ∈ Ioo (3 / 4 : ℝ) 1) : singularChain X 4 :=
  ∑ j, boxChain ((H.handleMap j).comp (boxMap hr))

/-- The boxes may be taken for the fundamental cycle in the values of a cocycle which vanishes on
the complement of the middle discs and near the boundary. -/
theorem linearCombination_eq_boxesChain [CompactSpace X] (H : IsTwoHandles o C h)
    {z : singularChain X (2 + 2)} (hz : Manifold.IsFundamentalCycle o z) {O : Set X}
    (hO : IsOpen O) (hbO : (𝓡∂ 4).boundary X ⊆ O) (hr : r ∈ Ioo (3 / 4 : ℝ) 1)
    (hrO : ∀ j, ∀ q ∈ fullHandle, r ≤ ‖q.2‖ → h j q ∈ O) :
    singularChainBoundary X 4 (H.boxesChain hr) ∈
        singularChainsIn X (middlesCompl h) 3 ⊔ singularChainsIn X O 3 ∧
      ∀ {R : Type} [CommRing R], ∀ χ ∈ relativeCocycles R X R (middlesCompl h ∪ O) 4,
        Finsupp.linearCombination ℤ χ z = Finsupp.linearCombination ℤ χ (H.boxesChain hr) := by
  classical
  set Z := middlesCompl h
  have hZ : IsOpen Z := H.isOpen_middlesCompl
  choose Ω hΩ hΩc hΩh hcentre hmid hbd using fun j => exists_boxRegion hr (e := H.handleMap j)
    (H.handleMap_injective j) (Z := Z) (O := O) (fun U hU hUs => H.isOpen_image j hU hUs)
    (fun q hq => H.mem_middlesCompl j q.2 hq) fun q hq => hrO j q q.2 hq
  have hdisj : ∀ i j, i ≠ j → range (H.handleMap i) ⊆ (Ω j)ᶜ := by
    rintro i j hij - ⟨q, rfl⟩ hq
    obtain ⟨p, -, e⟩ := hΩh j hq
    exact hij (H.eq_of_eq j i p p.2 q q.2 e).1.symm
  have hΩi : ∀ j, ∀ w ∈ Ω j, (𝓡∂ 4).IsInteriorPoint w := fun j w hw => by
    obtain ⟨q, hq, rfl⟩ := hΩh j hw
    exact H.isInteriorPoint j q hq
  have hb : singularChainBoundary X 4 (H.boxesChain hr) ∈
      singularChainsIn X Z 3 ⊔ singularChainsIn X O 3 := by
    rw [boxesChain, map_sum]
    exact Submodule.sum_mem _ fun j _ => sup_le_sup (singularChainsIn_mono inter_subset_left _)
      (singularChainsIn_mono inter_subset_left _) (hbd j)
  have hloc : ∀ j, ∀ w ∈ Ω j, Manifold.IsLocalCycleAt o (H.boxesChain hr) w := fun j w hw => by
    have h1 := isLocalCycleAt_boxChain_boxMap (o := o) (e := H.handleMap j) hr
      (H.handleMap_injective j) (G := fun x => h j (planes x))
      (fun q => congrArg (h j) (planes.apply_symm_apply q)) (s := 1) (H.hasLocalSign j)
    rw [one_smul] at h1
    have h2 := Manifold.IsLocalCycleAt.of_isPreconnected finrank_euclideanSpace_fin (hΩ j) (hΩc j)
      (hΩi j) (sup_le (singularChainsIn_mono inter_subset_right _)
        (singularChainsIn_mono inter_subset_right _) (hbd j)) (hcentre j) hw h1
    refine h2.of_homologousRel ⟨0, H.boxesChain hr - boxChain ((H.handleMap j).comp (boxMap hr)),
      ?_, by rw [map_zero, sub_self]⟩
    rw [boxesChain, ← Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    refine Submodule.sum_mem _ fun i hi => singularChainsIn_mono ?_ _
      (boxChain_mem_singularChainsIn _)
    rintro - ⟨p, rfl⟩ (e : _ = w)
    exact hdisj i j (Finset.ne_of_mem_erase hi) ⟨_, rfl⟩ (e ▸ hw)
  refine ⟨hb, fun χ hχ => ?_⟩
  obtain ⟨hχV, hχd⟩ := hχ
  set K : Set X := (Z ∪ O)ᶜ
  have hKi : ∀ w ∈ K, (𝓡∂ 4).IsInteriorPoint w := fun w hw =>
    ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint w).resolve_right fun hb => hw (Or.inr (hbO hb))
  have hKΩ : ∀ w ∈ K, ∃ j, w ∈ Ω j := fun w hw => by
    obtain ⟨j, q, ⟨hq1, hq2⟩, rfl⟩ := mem_iUnion.1
      (not_not.1 fun hn => hw (Or.inl hn) : w ∈ ⋃ j, h j '' ({0} ×ˢ closedBall (0 : Plane) 1))
    have hq : q ∈ fullHandle :=
      ⟨(mem_singleton_iff.1 hq1).symm ▸ mem_closedBall_self zero_le_one, hq2⟩
    exact ⟨j, hmid j ⟨q, hq⟩ (mem_singleton_iff.1 hq1)
      (not_le.1 fun hle => hw (Or.inr (hrO j q hq hle)))⟩
  exact Manifold.linearCombination_eq_of_forall_isLocalCycleAt (o := o)
    finrank_euclideanSpace_fin (hZ.union hO).isClosed_compl.isCompact hKi
    (singularChainsIn_mono (fun w hw hn => hn (Or.inr (hbO hw))) _ hz.2.1)
    (by
      rw [compl_compl]
      exact sup_le (singularChainsIn_mono subset_union_left _)
        (singularChainsIn_mono subset_union_right _) hb)
    (fun w hw => hz.2.2 w (hKi w hw))
    (fun w hw => by
      obtain ⟨j, hj⟩ := hKΩ w hw
      exact hloc j w hj) hχd (by
    rw [compl_compl]
    exact mem_relativeCochains_iff_isVanishingOn.1 hχV)

/-- **The cup product of a class on the middle discs with one supported away from the boundary**
is, on a fundamental cycle, the sum of the products of the values on the two factors of the
boxes. -/
theorem linearCombination_cochainCup_handles [CompactSpace X] (H : IsTwoHandles o C h)
    {z : singularChain X (2 + 2)} (hz : Manifold.IsFundamentalCycle o z) {O : Set X}
    (hO : IsOpen O) (hbO : (𝓡∂ 4).boundary X ⊆ O) (hr : r ∈ Ioo (3 / 4 : ℝ) 1)
    (hrO : ∀ j, ∀ q ∈ fullHandle, r ≤ ‖q.2‖ → h j q ∈ O) {R : Type} [CommRing R]
    {w x : singularCochain X R 2} (hw : singularCoboundary R X R 2 w = 0)
    (hwZ : IsVanishingOn w (middlesCompl h)) (hx : singularCoboundary R X R 2 x = 0)
    (hxO : IsVanishingOn x O) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 2 2 w x) z =
      ∑ j, w (affineSimplex ((H.handleMap j).comp (frontMap hr))
          ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) *
        (x (affineSimplex ((H.handleMap j).comp (backMap hr)) ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) -
          x (affineSimplex ((H.handleMap j).comp (backMap hr))
            ![!₂[0, 0], !₂[0, 1], !₂[1, 1]])) := by
  obtain ⟨χ, hχmem, -, hχ⟩ := exists_relativeCocycles_union_linearCombination_eq
    (LinearMap.mul R R) (isOpen_preimage_val_of_isOpen H.isOpen_middlesCompl (middlesCompl h ∪ O))
    (isOpen_preimage_val_of_isOpen hO (middlesCompl h ∪ O))
    (mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_isVanishingOn.2 hwZ, hw⟩)
    (mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_isVanishingOn.2 hxO, hx⟩)
  obtain ⟨hbd', hrep⟩ := H.linearCombination_eq_boxesChain hz hO hbO hr hrO
  rw [← hχ z (Submodule.mem_sup_right (singularChainsIn_mono hbO _ hz.2.1)),
    hrep χ hχmem, hχ _ hbd', boxesChain, map_sum]
  exact Finset.sum_congr rfl fun j _ => linearCombination_cochainCup_boxMap hr _
    (fun q hq => H.mem_middlesCompl j q.2 hq) hwZ

end IsTwoHandles

end FloerTheory.CobordismDegree

end
