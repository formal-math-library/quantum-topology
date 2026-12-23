/-
Pieces of discs with one boundary have one Euler characteristic.
-/
import Canon.Lemmas.FloerLinks.RootValue.RimGraph
import Canon.Lemmas.FloerLinks.TraceSurfaces

/-!
# The Euler characteristic of a piece of discs

Each disc of a piece has Euler characteristic one and there are as many as the graph on the
boundary has components.  The walls over the segments outside meet the piece in the uprights over
the ends on the rim.  So the foam has one Euler characteristic for all pieces of discs between two
webs, whatever the number of pigments and whichever web is below.

## Main results

* `FloerLinks.RootValue.IsDiscFoam.hasEulerValue_support`: the value of the piece.
* `FloerLinks.RootValue.IsDiscFoam.eulerChar_eq`,
  `FloerLinks.RootValue.IsDiscFoam.eulerChar_eq_reverse`: **one Euler characteristic.**
-/

open GlFoam GlFoam.Triangulation FoamCat FloerLinks.OneLine FloerLinks.Trace Set

namespace FloerLinks.RootValue

set_option maxSynthPendingDepth 3

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {N N' : ℕ} {P : LocalTerm N} {W : FoamBetween Γ Γ'}

/-- The strips over the segments that leave the set. -/
def outerStrips (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) : Set Trace.Space :=
  Locality.wallSurface (N := 1) U Γ (fun _ => {0}) fun _ => True

/-- Webs with the same segments outside have the same strips. -/
theorem outerStrips_congr (h : outerSegments U Γ = outerSegments U Γ') :
    outerStrips U Γ = outerStrips U Γ' := by
  have key : ∀ {A B : PlaneWeb}, outerSegments U A = outerSegments U B →
      outerStrips U A ⊆ outerStrips U B := by
    rintro A B hAB x ⟨hz, e, he, -, hx⟩
    obtain ⟨e₁, ht, hh⟩ := exists_sameSegment hAB he
    exact ⟨hz, e₁, by rw [ht, hh]; exact he, trivial, by rw [ht, hh]; exact hx⟩
  exact (key h).antisymm (key h.symm)

/-- Triangles that fill a disc have Euler characteristic one. -/
theorem eulerChar_eq_one {T : ℕ} {V : Fin T → Fin 3 → Trace.Space} (hV : IsSpatial V)
    (A : Finset (Fin T))
    (φ : ↥(⋃ t ∈ A, convexHull ℝ (range (V t))) ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) :
    eulerChar V A = 1 := by
  obtain ⟨K, hK, hs, hc⟩ := exists_complex hV A
  obtain ⟨-, -, he⟩ := K.exists_isHomologyFinite_and_eulerCharacteristic_space hK
  have : ContractibleSpace (Metric.closedBall (0 : ℝ × ℝ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace K.space := ((Homeomorph.setCongr hs).trans φ).contractibleSpace
  rw [← hc, ← he, Geometry.SimplicialComplex.eulerCharacteristic_eq_one_of_contractibleSpace]

/-- Finitely many disjoint sets of value one have as value their number. -/
theorem hasEulerValue_sUnion (S : Finset (Set Trace.Space))
    (hS : ∀ C ∈ S, HasEulerValue C 1) (hd : (S : Set (Set Trace.Space)).Pairwise Disjoint) :
    HasEulerValue (⋃ C ∈ S, C) (S.card : ℤ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using HasEulerValue.empty
  | insert C S hC ih =>
    have hSC : C ∩ ⋃ C' ∈ S, C' = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
      obtain ⟨C', hC', hx'⟩ := mem_iUnion₂.1 hx.2
      exact Set.disjoint_left.1 (hd (Finset.mem_insert_self C S) (Finset.mem_insert_of_mem hC')
        fun e => hC (e ▸ hC')) hx.1 hx'
    have h := (hS C (Finset.mem_insert_self C S)).union
      (ih (fun C' hC' => hS C' (Finset.mem_insert_of_mem hC'))
        (hd.mono (Finset.coe_subset.2 (Finset.subset_insert C S))))
      (hSC ▸ HasEulerValue.empty)
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hC]
    convert h using 1
    push_cast
    ring

/-- Upright segments over finitely many points have as value their number. -/
theorem hasEulerValue_uprights {R : Set (ℝ × ℝ)} (hR : R.Finite) :
    HasEulerValue (R ×ˢ Icc (0 : ℝ) 1) (R.ncard : ℤ) := by
  classical
  refine HasEulerValue.prod_Icc ?_ zero_le_one
  refine ⟨hR.toFinset, inferInstance, fun p => {(p : ℝ × ℝ)}, fun _ => 1,
    fun p => ⟨convex_singleton _, isCompact_singleton, singleton_nonempty _⟩, fun x => ?_, ?_⟩
  · simp only [mem_singleton_iff, Finset.sum_filter]
    rw [Finset.sum_coe_sort hR.toFinset (fun p => if x = p then (1 : ℤ) else 0),
      Finset.sum_ite_eq]
    simp [hR.mem_toFinset]
  · simp [Set.ncard_eq_toFinset_card R hR]

namespace IsDiscFoam

variable (h : IsDiscFoam U P W)
include h

/-- A disc of the piece has value one. -/
theorem hasEulerValue_component {x : Trace.Space} (hx : x ∈ P.support) :
    HasEulerValue (connectedComponentIn P.support x) 1 := by
  classical
  set K := connectedComponentIn P.support x with hK
  let A := Finset.univ.filter fun t => IsLocal U W t ∧ convexHull ℝ (range (W.vertex t)) ⊆ K
  have hA : (⋃ t ∈ A, convexHull ℝ (range (W.vertex t))) = K := by
    refine Subset.antisymm (iUnion₂_subset fun t ht => (Finset.mem_filter.1 ht).2.2)
      fun y hy => ?_
    have hyP := connectedComponentIn_subset _ _ hy
    rw [h.support_eq] at hyP
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hyP
    refine mem_biUnion (x := t) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht, ?_⟩) hyt
    rw [hK, connectedComponentIn_eq hy]
    exact (convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn hyt
      (hull_subset_support h.realized ht)
  obtain ⟨φ⟩ := h.discs x hx
  have hv := Locality.hasEulerValue_foam W A
  rw [hA, eulerChar_eq_one (IsSpatial.of_isEmbedded W.embedded) A
    ((Homeomorph.setCongr hA).trans φ)] at hv
  exact hv

/-- **The value of the piece** is the number of components of the graph. -/
theorem hasEulerValue_support : HasEulerValue P.support (rimCount U Γ Γ' : ℤ) := by
  classical
  have hfin : (connectedComponentIn P.support '' P.support).Finite := by
    refine (finite_range fun t : Fin W.numTriangles =>
      connectedComponentIn P.support (W.vertex t 0)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hx
    rw [h.support_eq] at hx'
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx'
    exact ⟨t, (connectedComponentIn_eq
      ((convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn hxt
        (hull_subset_support h.realized ht) (subset_convexHull ℝ _ (mem_range_self 0)))).symm⟩
  have hv := hasEulerValue_sUnion hfin.toFinset
    (fun C hC => by
      obtain ⟨x, hx, rfl⟩ := hfin.mem_toFinset.1 hC
      exact h.hasEulerValue_component hx)
    fun C hC C' hC' hne => by
      obtain ⟨x, -, rfl⟩ := hfin.mem_toFinset.1 hC
      obtain ⟨x', -, rfl⟩ := hfin.mem_toFinset.1 hC'
      exact Set.disjoint_left.2 fun y hy hy' =>
        hne ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm)
  rw [← Set.ncard_eq_toFinset_card _ hfin, h.ncard_components] at hv
  convert hv using 1
  ext y
  simp only [Set.Finite.mem_toFinset, mem_iUnion, exists_prop]
  exact ⟨fun hy => ⟨_, mem_image_of_mem _ hy, mem_connectedComponentIn hy⟩, by
    rintro ⟨_, ⟨x, -, rfl⟩, hy⟩
    exact connectedComponentIn_subset _ _ hy⟩

/-- The piece meets the strips in the uprights over the ends on the rim. -/
theorem support_inter_outerStrips :
    P.support ∩ outerStrips U Γ = rimEnds U Γ ×ˢ Icc (0 : ℝ) 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, hz, e, he, -, hxe⟩
    rw [h.support_eq] at hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
    obtain ⟨t', ho, hxt'⟩ := exists_isOver_mem h.walls h.strict h.arcs he hxe hz
    have hthin := thickness_of_discs h.strict h.closed h.discs h.realized h.thin h.thinTop
    exact ⟨Locality.isEnd_of_mem_piece h.walls h.strict h.arcs
      (singleColouring hthin (0 : Fin 1)) ht (ho.not_isLocal h.walls) hxt hxt', hz⟩
  · rintro ⟨p, z⟩ ⟨hp, hz⟩
    obtain ⟨e, -, he, hep, -, -⟩ := exists_outer_of_mem_rimEnds h.arcs hp
    refine ⟨h.upright_mem_support hp hz, hz, e, he, trivial, ?_⟩
    rcases PlaneWeb.mem_segmentsThrough.1 hep with q | q <;> rw [← q]
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]

/-- The Euler characteristic from the piece, the strips and the ends on the rim. -/
theorem eulerChar_add_ncard {m : ℤ} (hm : HasEulerValue (outerStrips U Γ) m) :
    eulerChar W.vertex Finset.univ + (rimEnds U Γ).ncard = rimCount U Γ Γ' + m := by
  classical
  have hfin : (rimEnds U Γ).Finite :=
    ((finite_range Γ.tail).union (finite_range Γ.head)).subset fun p hp => by
      obtain ⟨e, -, -, hep, -⟩ := exists_outer_of_mem_rimEnds h.arcs hp
      exact (PlaneWeb.mem_segmentsThrough.1 hep).imp (fun q => ⟨e, q⟩) fun q => ⟨e, q⟩
  have hv := h.hasEulerValue_support.union hm
    (h.support_inter_outerStrips ▸ hasEulerValue_uprights hfin)
  have hthin := thickness_of_discs h.strict h.closed h.discs h.realized h.thin h.thinTop
  have hW : (⋃ t ∈ (Finset.univ : Finset (Fin W.numTriangles)),
      convexHull ℝ (range (W.vertex t))) = P.support ∪ outerStrips U Γ := by
    ext x
    have := Locality.mem_surface_iff h.walls h.strict h.arcs (singleColouring hthin (0 : Fin 1))
      (fun _ => True) x
    simp only [Finset.filter_true, true_and] at this
    rw [this, mem_union, h.support_eq]
    refine or_congr ?_ ?_
    · simp
    · simp [outerStrips, Locality.wallSurface]
  have hfoam := Locality.hasEulerValue_foam W Finset.univ
  rw [hW] at hfoam
  have := hfoam.eq hasUniqueWeights_space hv
  omega

omit h in
/-- The strips have a value. -/
theorem exists_hasEulerValue_outerStrips : ∃ m, HasEulerValue (outerStrips U Γ) m :=
  ⟨_, Locality.hasEulerValue_wallSurface U Γ (γ := fun _ => ({0} : Finset (Fin 1)))
    (fun _ => rfl) _⟩

variable {P' : LocalTerm N'}

/-- **Pieces of discs between two webs give one Euler characteristic.** -/
theorem eulerChar_eq {W' : FoamBetween Γ Γ'} (h' : IsDiscFoam U P' W') :
    eulerChar W.vertex Finset.univ = eulerChar W'.vertex Finset.univ := by
  obtain ⟨m, hm⟩ := exists_hasEulerValue_outerStrips (U := U) (Γ := Γ)
  have := h.eulerChar_add_ncard hm
  have := h'.eulerChar_add_ncard hm
  omega

/-- **The same with the webs exchanged.** -/
theorem eulerChar_eq_reverse {W' : FoamBetween Γ' Γ} (h' : IsDiscFoam U P' W') :
    eulerChar W.vertex Finset.univ = eulerChar W'.vertex Finset.univ := by
  obtain ⟨m, hm⟩ := exists_hasEulerValue_outerStrips (U := U) (Γ := Γ)
  have := h.eulerChar_add_ncard hm
  have := h'.eulerChar_add_ncard (outerStrips_congr h.outer ▸ hm)
  rw [rimCount_comm h.rimEnds_eq, ← h.rimEnds_eq] at this
  omega

end IsDiscFoam

end FloerLinks.RootValue
