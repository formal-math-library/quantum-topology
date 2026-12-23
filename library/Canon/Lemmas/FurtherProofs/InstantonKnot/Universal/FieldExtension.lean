/-
Fields of connections extend to compact sets.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointTransport

/-!
# Extension of fields of connections

A field of connections on an open set `O` extends to a neighbourhood of each compact set in the
components which meet `O`.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField.exists_extension`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {O V Q K : Set M}

/-- **Fields extend to compact sets.**  The field does not change outside of `V`. -/
theorem exists_extension (hO : IsOpen O) (θ : F.ConnectionField 𝒟 O) (hK : IsCompact K)
    (hθ : θ.SeesOnly K) (hV : IsOpen V) (hQ : IsCompact Q) (hQV : Q ⊆ V)
    (hc : ∀ x ∈ Q, ∃ y ∈ O, x ∈ connectedComponent y) : ∃ O', IsOpen O' ∧ O ∪ Q ⊆ O' ∧
      ∃ θ' : F.ConnectionField 𝒟 O', (∃ K', IsCompact K' ∧ θ'.SeesOnly K') ∧
        ∀ x ∈ O \ V, (θ'.toFun x).Agrees (θ.toFun x) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have h1 (x : M) (hx : x ∈ Q) : ∃ (U : Set M) (η : F.ConnectionField 𝒟 U), IsOpen U ∧ x ∈ U ∧
      ∃ K', IsCompact K' ∧ η.SeesOnly K' := by
    obtain ⟨y, hy, hxy⟩ := hc x hx
    obtain ⟨η, -, K', hK', hη⟩ := ((θ.toFun y).mono fun A hA => ⟨hA, hy⟩).exists_fourForm_eq hxy
      ⟨K, hK, hθ y hy⟩
    obtain ⟨S⟩ := F.nonempty_segmentTransport x
    obtain ⟨ϑ, hϑ⟩ := exists_near S η fun A hA => θ.isConnection hA
    exact ⟨_, ϑ, isOpen_interior, mem_interior_iff_mem_nhds.2 S.source_mem, K' ∪ S.support,
      hK'.union S.isCompact_support, fun z hz => (hϑ z hz).trans_subset
        (union_subset_union_left _ hη)⟩
  choose U η hU hxU K' hK' hη using h1
  obtain ⟨t, ht⟩ := hQ.elim_nhds_subcover' (fun x hx => U x hx ∩ V) fun x hx =>
    ((hU x hx).inter hV).mem_nhds ⟨hxU x hx, hQV hx⟩
  replace ht : Q ⊆ ⋃ i : t, U i.1 i.1.2 ∩ V := fun x hx =>
    have ⟨i, hi, h⟩ := mem_iUnion₂.1 (ht hx)
    mem_iUnion.2 ⟨⟨i, hi⟩, h⟩
  obtain ⟨L, hL, hQL, hLt⟩ := exists_compact_between hQ
    (isOpen_iUnion fun i : t => (hU i.1 i.1.2).inter hV) ht
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hL.isClosed
    (fun i : t => U i.1 i.1.2 ∩ V) (fun i => (hU i.1 i.1.2).inter hV) hLt
  have hf1 {x : M} (hx : x ∈ L) : ∑ i, f i x = 1 := by
    rw [← finsum_eq_sum_of_fintype, f.sum_eq_one hx]
  let χ (i : Option t) (x : M) : ℝ := i.elim (1 - ∑ i, f i x) (f · x)
  have hχ : IsWeight I χ (fun i => i.elim O fun i => U i.1 i.1.2) (O ∪ interior L) :=
    { isOpen := hO.union isOpen_interior
      contMDiff := fun i => by
        cases i with
        | none => exact contMDiff_const.sub (ContMDiff.sum fun i _ => (f i).contMDiff)
        | some i => exact (f i).contMDiff
      sum_eq_one := fun {x} _ => by
        rw [Fintype.sum_option]
        exact sub_add_cancel _ _
      eventuallyEq_zero := fun {x i} hx hi => by
        cases i with
        | none =>
          filter_upwards [mem_interior_iff_mem_nhds.1 (hx.resolve_left hi)] with y hy
          exact sub_eq_zero.2 (hf1 hy).symm
        | some i => exact notMem_tsupport_iff_eventuallyEq.1 fun h => hi (hf i h).1 }
  let ϑ (i : Option t) : F.ConnectionField 𝒟 (i.elim O fun i => U i.1 i.1.2) :=
    match i with
    | none => θ
    | some i => η i.1 i.1.2
  refine ⟨O ∪ interior L, hχ.isOpen, union_subset_union_right _ hQL, glue hχ ϑ,
    ⟨K ∪ ⋃ i : t, K' i.1 i.1.2, hK.union (isCompact_iUnion fun i => hK' i.1 i.1.2), ?_⟩, ?_⟩
  · refine SeesOnly.glue hχ ϑ fun i => ?_
    cases i with
    | none => exact fun x hx => (hθ x hx).trans subset_union_left
    | some i =>
      exact fun x hx => (hη i.1 i.1.2 x hx).trans
        ((subset_iUnion (fun i : t => K' i.1 i.1.2) i).trans subset_union_right)
  · intro x hx
    refine glue_agrees hχ ϑ (i := none) (.inl hx.1) fun i hi => ?_
    cases i with
    | none => exact (hi rfl).elim
    | some i => exact Function.notMem_support.1 fun h => hx.2 (hf i (subset_tsupport _ h)).2

end FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField
