/-
Smooth fields of connections on the fibres of a bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FamilyAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointAverage

/-!
# Fields of connections

A smooth field of connections on the fibres of a bundle over an open set, over the connections
modulo gauge, is a connection on the universal bundle.  Fields on different sets are glued with a
partition of unity.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField F 𝒟 O`: smooth fields of
  connections on the open set `O`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField.glue`: fields are glued.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- Connections at the points of `O` over the connections in `𝒟` modulo gauge, which depend smoothly
on the point. -/
structure ConnectionField (F : QuaternionBundle T)
    (𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])) (O : Set M) where
  /-- The connection at a point. -/
  toFun (x : M) : F.PointConnection {A | A ∈ 𝒟 ∧ x ∈ O} x
  isConnection {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : A ∈ 𝒟 → F.IsConnection A
  isSmoothAt {A b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x : M} : A ∈ 𝒟 → F.IsConnection b → x ∈ O →
    F.IsSmoothAt (fun y => (toFun y).form A b) x
  isSmoothFamilyAt {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {U : Set P} {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : IsOpen U →
      F.forms.IsSmoothFamily U B → MapsTo B U 𝒟 → ∀ p ∈ U, ∀ x ∈ O, ∀ v,
        F.IsSmoothFamilyAt (fun q y => (toFun y).form (B q) (variation B q v)) p x

namespace ConnectionField

variable {F : QuaternionBundle T} {𝒟 𝒟' : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {O O' : Set M}

/-- A field on a smaller set, over fewer connections. -/
def mono (θ : F.ConnectionField 𝒟 O) (h𝒟 : 𝒟' ⊆ 𝒟) (hO : O' ⊆ O) : F.ConnectionField 𝒟' O' where
  toFun x := (θ.toFun x).mono fun _ hA => ⟨h𝒟 hA.1, hO hA.2⟩
  isConnection hA := θ.isConnection (h𝒟 hA)
  isSmoothAt hA hb hx := θ.isSmoothAt (h𝒟 hA) hb (hO hx)
  isSmoothFamilyAt hU hB h p hp x hx := θ.isSmoothFamilyAt hU hB (h.mono_right h𝒟) p hp x (hO hx)

/-- The connections of the field depend on the connections in the set `K` only. -/
def SeesOnly (θ : F.ConnectionField 𝒟 O) (K : Set M) : Prop := ∀ x ∈ O, (θ.toFun x).support ⊆ K

section Glue

variable {ι : Type*} [Fintype ι] {O : ι → Set M}

/-- The functions `χ i` are weights on `O'` for fields on the sets `O i`. -/
structure IsWeight (I : ModelWithCorners ℝ E H) (χ : ι → M → ℝ) (O : ι → Set M) (O' : Set M) :
    Prop where
  isOpen : IsOpen O'
  contMDiff (i : ι) : ContMDiff I 𝓘(ℝ) ∞ (χ i)
  sum_eq_one {x : M} : x ∈ O' → ∑ i, χ i x = 1
  eventuallyEq_zero {x : M} {i : ι} : x ∈ O' → x ∉ O i → χ i =ᶠ[𝓝 x] 0

omit [TopologicalSpace M] in
open Classical in
private theorem sum_ne_zero (χ : ι → M → ℝ) {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ι → V)
    (x : M) : ∑ i : {i // χ i x ≠ 0}, χ i x • f i = ∑ i, χ i x • f i :=
  (Finset.sum_subtype (Finset.univ.filter fun i => χ i x ≠ 0) (by simp) fun i =>
    χ i x • f i).symm.trans (Finset.sum_filter_of_ne fun i _ h h0 => h (by rw [h0, zero_smul]))

variable [Nonempty ι]

open Classical in
/-- **Fields are glued** with weights. -/
def glue {χ : ι → M → ℝ} (h : IsWeight I χ O O') (θ : ∀ i, F.ConnectionField 𝒟 (O i)) :
    F.ConnectionField 𝒟 O' where
  toFun x := .average (ι := {i // χ i x ≠ 0}) (fun i => χ i x)
    (fun i => ((θ i).toFun x).mono fun _ hA => ⟨hA.1, not_not.1 fun hi =>
      i.2 (h.eventuallyEq_zero hA.2 hi).eq_of_nhds⟩) fun ⟨_, hA⟩ => by
        simpa [h.sum_eq_one hA.2] using sum_ne_zero χ (fun _ => (1 : ℝ)) x
  isConnection := (θ (Classical.arbitrary ι)).isConnection
  isSmoothAt {A b x} hA hb hx := by
    have h1 (i : ι) : F.IsSmoothAt (fun y => χ i y • ((θ i).toFun y).form A b) x := by
      by_cases hi : x ∈ O i
      · exact ((θ i).isSmoothAt hA hb hi).smul (h.contMDiff i x)
      · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
        filter_upwards [h.eventuallyEq_zero hx hi] with y hy
        rw [hy, Pi.zero_apply, zero_smul, Pi.zero_apply]
    refine (ContMDiffAt.sum fun i (_ : i ∈ Finset.univ) => h1 i).congr_of_eventuallyEq
      (.of_forall fun y => ?_)
    exact (congrArg (F.turn _ y) ((LinearMap.sum_apply _ _ _).trans
      (sum_ne_zero χ (fun i => ((θ i).toFun y).form A b) y))).trans (map_sum _ _ _)
  isSmoothFamilyAt {P _ _ _ U B} hU hB hB' p hp x hx v := by
    have h1 (i : ι) : F.IsSmoothFamilyAt
        (fun q y => χ i y • ((θ i).toFun y).form (B q) (variation B q v)) p x := by
      by_cases hi : x ∈ O i
      · exact ((θ i).isSmoothFamilyAt hU hB hB' p hp x hi v).smul (h.contMDiff i x)
      · refine ((MetricBundle.isSmoothFamily_iff_forall hU).1
          MetricBundle.isSmooth_zero.isSmoothFamily p hp x).congr_of_eventuallyEq ?_
        filter_upwards [continuousAt_snd.eventually (h.eventuallyEq_zero hx hi)] with z hz
        rw [hz, Pi.zero_apply, zero_smul, Pi.zero_apply]
    exact (MetricBundle.IsSmoothFamilyAt.sum fun i (_ : i ∈ Finset.univ) => h1 i)
      |>.congr_of_eventuallyEq (.of_forall fun z => (LinearMap.sum_apply _ _ _).trans
        (sum_ne_zero χ (fun i => ((θ i).toFun z.2).form (B z.1) (variation B z.1 v)) z.2))

variable {χ : ι → M → ℝ} (h : IsWeight I χ O O') (θ : ∀ i, F.ConnectionField 𝒟 (O i))

/-- Where only one weight is not zero, its field does not change. -/
theorem glue_agrees {x : M} (hx : x ∈ O') {i : ι} (hi : ∀ j, j ≠ i → χ j x = 0) :
    ((glue h θ).toFun x).Agrees ((θ i).toFun x) := by
  have h1 : χ i x = 1 := (Fintype.sum_eq_single i hi).symm.trans (h.sum_eq_one hx)
  have h2 : Subsingleton {j // χ j x ≠ 0} :=
    ⟨fun j k => Subtype.ext ((not_imp_comm.1 (hi j) j.2).trans (not_imp_comm.1 (hi k) k.2).symm)⟩
  exact PointConnection.Agrees.trans (PointConnection.average_agrees
    (i := (⟨i, h1.trans_ne one_ne_zero⟩ : {j // χ j x ≠ 0})) h1) (PointConnection.mono_agrees _ _)

theorem SeesOnly.glue {K : Set M} (hK : ∀ i, (θ i).SeesOnly K) : (glue h θ).SeesOnly K :=
  fun x hx => iUnion_subset fun i => hK i x
    (not_not.1 fun hi => i.2 (h.eventuallyEq_zero hx hi).eq_of_nhds)

end Glue

end ConnectionField

end FurtherProofs.InstantonKnot.QuaternionBundle
