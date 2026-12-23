/-
The chains on blob diagrams as a homotopy colimit.
-/
import Canon.Lemmas.FurtherNotions.LocalHomotopyColimit.Projection
import Canon.Lemmas.FieldTheoryResults.BlobGluing.Hocolim

/-!
# Visible cuts

In every blob diagram some cuts are interior to no blob.  Therefore the complex of chains on all
blob diagrams is the homotopy colimit of the complexes of those with given cuts outside the blobs.

## Main results

* `FurtherNotions.LocalHocolim.quasiIso_localCocone`.
-/

open CategoryTheory Limits FurtherProofs.BlobGluing FieldTheoryResults.BlobGluing

universe w

noncomputable section

namespace FurtherNotions.LocalHocolim

variable {C : Type} [LinearOrder C] {K : Type w} [CommRing K]
  {F : (Cuts C)ᵒᵈ ⥤ ChainComplex (ModuleCat.{w} K) ℕ} {E : Finset (Blob C)} {B : Blob C}
  {S v x : Finset C} {n : ℕ} {z : Finset (Blob C) →₀ Total F}

/-- The cuts that are interior to no blob. -/
def visible (E : Finset (Blob C)) (x : Finset C) : Finset C := outside (⋃ B ∈ E, B.interior) x

theorem visible_outside (hB : B ∈ E) : visible E (outside B.interior x) = visible E x := by
  have h : B.interior ⊆ ⋃ B ∈ E, B.interior := Set.subset_biUnion_of_mem (u := Blob.interior) hB
  rw [visible, outside_outside, Set.union_eq_self_of_subset_left h, visible]

/-- The components with given visible cuts. -/
def withVisible (E : Finset (Blob C)) (v : Finset C) : Total F →ₗ[K] Total F :=
  DFinsupp.filterLinearMap K (fun i => Value F i) fun i => visible E i.1.1 = v

theorem withVisible_apply (w : Total F) (i : Cuts C × ℕ) :
    withVisible E v w i = if visible E i.1.1 = v then w i else 0 :=
  DFinsupp.filter_apply _ i w

theorem withVisible_single (i : Cuts C × ℕ) (a : Value F i) :
    withVisible E v (DFinsupp.single i a : Total F) =
      if visible E i.1.1 = v then DFinsupp.single i a else 0 :=
  DFinsupp.filter_single (β := fun i => Value F i) (fun i => visible E i.1.1 = v) i a

theorem glue_withVisible (hB : B ∈ E) (w : Total F) :
    glue B.interior (withVisible E v w) = withVisible E v (glue B.interior w) := by
  suffices h : glue B.interior ∘ₗ withVisible E v =
      (withVisible E v ∘ₗ glue B.interior : Total F →ₗ[K] Total F) from congr($h w)
  refine DFinsupp.lhom_ext fun ⟨x, q⟩ a => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, withVisible_single]
  by_cases h : (outside B.interior x.1).Nonempty
  · rw [glue_single h, withVisible_single, visible_outside hB]
    split
    · rw [glue_single h]
    · rw [map_zero]
  · rw [glue_single_of_not h, map_zero]
    split
    · rw [glue_single_of_not h]
    · rw [map_zero]

/-- The component at the blobs `E` with given visible cuts. -/
def visiblePart (E : Finset (Blob C)) (v : Finset C) :
    (Finset (Blob C) →₀ Total F) →ₗ[K] (Finset (Blob C) →₀ Total F) :=
  Finsupp.lsingle E ∘ₗ withVisible E v ∘ₗ Finsupp.lapply E

theorem visiblePart_apply : visiblePart E v z = Finsupp.single E (withVisible E v (z E)) := rfl

theorem visiblePart_mem (hz : z ∈ localChains F S n) :
    visiblePart E v z ∈ localChains F (S ∪ v) n := by
  rw [visiblePart_apply]
  by_cases h0 : withVisible E v (z E) = 0
  · rw [h0, Finsupp.single_zero]
    exact zero_mem _
  obtain ⟨hE, hw⟩ := hz E fun h => h0 (by rw [h, map_zero])
  obtain ⟨h1, h2⟩ := mem_coefficients.1 hw
  have key (i) (hi : withVisible E v (z E) i ≠ 0) : visible E i.1.1 = v ∧ z E i ≠ 0 := by
    rw [withVisible_apply] at hi
    exact ⟨by_contra fun h => hi (if_neg h), fun h => hi (by rw [h, ite_self])⟩
  obtain ⟨i, hi⟩ := not_forall.1 fun h => h0 (DFinsupp.ext h)
  refine single_mem_chainsOn ⟨fun B hB => ⟨(hE.1 B hB).1, ?_⟩, hE.2⟩ (mem_coefficients.2
    ⟨fun j hj => ?_, fun B hB => ?_⟩)
  · rw [Finset.coe_union, Set.disjoint_union_right]
    refine ⟨(hE.1 B hB).2, Set.disjoint_right.2 fun t ht htB => ?_⟩
    rw [← (key i hi).1] at ht
    exact (mem_outside.1 ht).2 (Set.mem_biUnion hB htB)
  · obtain ⟨h, hj⟩ := key j hj
    exact ⟨(h1 j hj).1, Finset.union_subset (h1 j hj).2.1 (h ▸ outside_subset _ _), (h1 j hj).2.2⟩
  · rw [glue_withVisible hB, h2 B hB, map_zero]

/-- A chain is the sum of its components with given visible cuts. -/
theorem exists_sum_visiblePart [DenselyOrdered C] (hz : z ∈ localChains F ∅ n) :
    ∃ T : Finset (Finset (Blob C) × Cuts C), (∀ e ∉ T, visiblePart e.1 e.2.1 z = 0) ∧
      ∑ e ∈ T, visiblePart e.1 e.2.1 z = z := by
  classical
  let V : Finset (Cuts C) :=
    (z.support.biUnion fun E => (z E).support.image fun i => visible E i.1.1).subtype _
  have hV (E i) (hi : z E i ≠ 0) : ∃ v ∈ V, visible E i.1.1 = v.1 := by
    have hE : z E ≠ 0 := fun h => hi (by rw [h]; rfl)
    obtain ⟨hE', hw⟩ := hz E hE
    obtain ⟨t, ht, htE⟩ := exists_visible i.1.2 (fun B hB => (hE'.1 B hB).1)
      ((mem_coefficients.1 hw).1 i hi).2.2 hE'.2
    refine ⟨⟨visible E i.1.1, t, mem_outside.2 ⟨ht, by simpa using htE⟩⟩, ?_, rfl⟩
    exact Finset.mem_subtype.2 (Finset.mem_biUnion.2 ⟨E, Finsupp.mem_support_iff.2 hE,
      Finset.mem_image_of_mem _ (DFinsupp.mem_support_iff.2 hi)⟩)
  refine ⟨z.support ×ˢ V, fun ⟨E, v⟩ h => ?_, ?_⟩
  · suffices h0 : withVisible E v.1 (z E) = 0 by rw [visiblePart_apply, h0, Finsupp.single_zero]
    refine DFinsupp.ext fun i => ?_
    rw [withVisible_apply, DFinsupp.zero_apply]
    by_contra hi
    obtain ⟨hi, hi'⟩ := ite_ne_right_iff.1 hi
    obtain ⟨v', hv', e⟩ := hV E i hi'
    obtain rfl : v' = v := Subtype.ext (e.symm.trans hi)
    exact h (Finset.mem_product.2 ⟨Finsupp.mem_support_iff.2 fun h => hi' (by rw [h]; rfl), hv'⟩)
  · rw [Finset.sum_product]
    conv_rhs => rw [← z.sum_single]
    refine Finset.sum_congr rfl fun E _ => ?_
    simp only [visiblePart_apply, ← Finsupp.single_finsetSum]
    refine congrArg _ (DFinsupp.ext fun i => ?_)
    rw [DFinsupp.finsetSum_apply]
    simp only [withVisible_apply]
    by_cases hi : z E i = 0
    · simp [hi]
    · obtain ⟨v, hv, e⟩ := hV E i hi
      rw [Finset.sum_eq_single_of_mem v hv fun v' _ h => if_neg fun e' => h (Subtype.ext
        (e'.symm.trans e)), if_pos e]

variable (F) in
/-- The chains with given cuts outside the blobs, in the chains on all blob diagrams. -/
def localCocone : Cocone (Subcomplex.functor (localDiagram F)) where
  pt := (localPart F ∅).complex
  ι := { app S := Subcomplex.incl fun _ => localChains_mono (Finset.empty_subset S.ofDual.1) }

theorem mem_legRange {S : Cuts C} (z : (localPart F ∅).complex.X n) :
    z ∈ legRange (localCocone F) n (.toDual S) ↔ (localPart F ∅).val n z ∈ localChains F S.1 n :=
  ⟨fun ⟨y, hy⟩ => hy ▸ (localPart F S.1).val_mem y, fun h => ⟨⟨_, h⟩, rfl⟩⟩

/-- The chains on all blob diagrams are a homotopy colimit. -/
theorem quasiIso_localCocone [DenselyOrdered C] : QuasiIso (hocolimDesc (localCocone F)) := by
  refine quasiIso_hocolimDesc _ (fun S n z z' h => ?_) fun n => ?_
  · exact (localPart F S.ofDual.1).val_injective n (congrArg ((localPart F ∅).val n) h)
  let π (e : ULift.{w} (Finset (Blob C) × Cuts C)) :
      (localCocone F).pt.X n →ₗ[K] (localCocone F).pt.X n :=
    (visiblePart e.down.1 e.down.2.1).restrict (p := localChains F ∅ n) fun z hz =>
      localChains_mono (Finset.empty_subset _) (visiblePart_mem hz)
  have hπ (e) (b : (localCocone F).pt.X n) :
      (localPart F ∅).val n (π e b) = visiblePart e.down.1 e.down.2.1 ((localPart F ∅).val n b) :=
    rfl
  refine ⟨_, π, fun e => .toDual e.down.2, fun e S => .toDual ⟨S.ofDual.1 ∪ e.down.2.1,
    S.ofDual.2.mono Finset.subset_union_left⟩, fun b => ?_, fun e S S' h => ?_,
    fun e S => Finset.subset_union_left, fun e S => Finset.subset_union_right, fun e b => ?_,
    fun e S b hb => ?_⟩
  · obtain ⟨T, h1, h2⟩ := exists_sum_visiblePart ((localPart F ∅).val_mem b)
    refine ⟨T.map Equiv.ulift.symm.toEmbedding, fun e he => ?_, ?_⟩
    · exact (localPart F ∅).val_injective n ((hπ e b).trans (h1 e.down fun h => he
        (Finset.mem_map_of_mem _ h)))
    · refine (localPart F ∅).val_injective n ?_
      refine (map_sum ((localPart F ∅).val n) _ _).trans ?_
      rw [Finset.sum_map]
      exact h2
  · exact Finset.union_subset_union_left h
  · have h := visiblePart_mem (E := e.down.1) (v := e.down.2.1) ((localPart F ∅).val_mem b)
    rw [Finset.empty_union] at h
    exact (mem_legRange _).2 h
  · exact (mem_legRange _).2 (visiblePart_mem ((mem_legRange b).1 hb))

end FurtherNotions.LocalHocolim

end
