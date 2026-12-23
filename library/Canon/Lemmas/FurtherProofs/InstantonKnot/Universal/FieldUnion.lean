/-
Fields of connections which agree are joined.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.ConnectionField

/-!
# Unions of fields of connections

Fields of connections on open sets which agree on the common parts are one field on the union.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField.exists_iUnion`: many fields.
* `FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField.exists_union`: two fields.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {𝒟 𝒟' : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])}

theorem PointConnection.Agrees.symm {x : M} {θ : F.PointConnection 𝒟 x}
    {θ' : F.PointConnection 𝒟' x} (h : θ.Agrees θ') : θ'.Agrees θ :=
  ⟨h.1.symm, h.2.symm, h.3.symm⟩

namespace ConnectionField

theorem mono_agrees {O O' : Set M} (θ : F.ConnectionField 𝒟 O) (h𝒟 : 𝒟' ⊆ 𝒟) (hO : O' ⊆ O) (x : M) :
    ((θ.mono h𝒟 hO).toFun x).Agrees (θ.toFun x) := ⟨rfl, rfl, rfl⟩

variable {ι : Type*} [Nonempty ι] {O : ι → Set M}

/-- **Fields which agree** on the common parts of their sets are one field on the union. -/
theorem exists_iUnion (hO : ∀ i, IsOpen (O i)) (θ : ∀ i, F.ConnectionField 𝒟 (O i))
    (h : ∀ i j, ∀ x ∈ O i ∩ O j, ((θ i).toFun x).Agrees ((θ j).toFun x)) :
    ∃ θ' : F.ConnectionField 𝒟 (⋃ i, O i), ∀ i, ∀ x ∈ O i,
      (θ'.toFun x).Agrees ((θ i).toFun x) := by
  have h1 (x : M) : ∃ i, x ∈ ⋃ i, O i → x ∈ O i := by
    by_cases hx : x ∈ ⋃ i, O i
    · exact (mem_iUnion.1 hx).imp fun i hi _ => hi
    · exact ⟨Classical.arbitrary ι, fun h => (hx h).elim⟩
  choose i hi using h1
  let θ' (x : M) : F.PointConnection {A | A ∈ 𝒟 ∧ x ∈ ⋃ i, O i} x :=
    ((θ (i x)).toFun x).mono fun _ hA => ⟨hA.1, hi x hA.2⟩
  have h2 (k : ι) {x : M} (hx : x ∈ O k) : (θ' x).Agrees ((θ k).toFun x) :=
    (PointConnection.mono_agrees _ _).trans (h _ _ x ⟨hi x (mem_iUnion_of_mem k hx), hx⟩)
  refine ⟨{ toFun := θ', isConnection := (θ (Classical.arbitrary ι)).isConnection, isSmoothAt := ?_,
            isSmoothFamilyAt := ?_ }, fun k x hx => h2 k hx⟩
  · intro A b x hA hb hx
    refine ((θ (i x)).isSmoothAt hA hb (hi x hx)).congr_of_eventuallyEq ?_
    filter_upwards [(hO (i x)).mem_nhds (hi x hx)] with y hy
    rw [(h2 _ hy).form_eq]
  · intro P _ _ _ U B hU hB hB' p hp x hx v
    refine ((θ (i x)).isSmoothFamilyAt hU hB hB' p hp x (hi x hx) v).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually ((hO (i x)).mem_nhds (hi x hx))] with z hz
    rw [(h2 _ hz).form_eq]

/-- **Two fields which agree** on the common part of their sets are one field on the union. -/
theorem exists_union {O O' : Set M} (hO : IsOpen O) (hO' : IsOpen O') (θ : F.ConnectionField 𝒟 O)
    (θ' : F.ConnectionField 𝒟' O') (h : ∀ x ∈ O ∩ O', (θ.toFun x).Agrees (θ'.toFun x)) :
    ∃ η : F.ConnectionField (𝒟 ∩ 𝒟') (O ∪ O'), (∀ x ∈ O, (η.toFun x).Agrees (θ.toFun x)) ∧
      ∀ x ∈ O', (η.toFun x).Agrees (θ'.toFun x) := by
  have h1 := θ.mono_agrees inter_subset_left (Subset.refl O) (𝒟' := 𝒟 ∩ 𝒟')
  have h2 := θ'.mono_agrees inter_subset_right (Subset.refl O') (𝒟' := 𝒟 ∩ 𝒟')
  obtain ⟨η, hη⟩ := exists_iUnion (O := fun i : Bool => cond i O O') (Bool.rec hO' hO)
    (Bool.rec (θ'.mono inter_subset_right Subset.rfl) (θ.mono inter_subset_left Subset.rfl)) (by
      rintro (_ | _) (_ | _) x hx
      · exact ⟨rfl, rfl, rfl⟩
      · exact (h2 x).trans ((h x hx.symm).symm.trans (h1 x).symm)
      · exact (h1 x).trans ((h x hx).trans (h2 x).symm)
      · exact ⟨rfl, rfl, rfl⟩)
  have hU : O ∪ O' ⊆ ⋃ i : Bool, cond i O O' :=
    union_subset (subset_iUnion (cond · O O') true) (subset_iUnion (cond · O O') false)
  have h3 := η.mono_agrees Subset.rfl hU
  exact ⟨η.mono Subset.rfl hU, fun x hx => (h3 x).trans ((hη true x hx).trans (h1 x)),
    fun x hx => (h3 x).trans ((hη false x hx).trans (h2 x))⟩

end ConnectionField

end FurtherProofs.InstantonKnot.QuaternionBundle
