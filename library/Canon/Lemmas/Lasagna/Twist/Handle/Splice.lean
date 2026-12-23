/-
Surfaces spliced from two surfaces which agree near the seam.
-/
import Canon.Lemmas.Lasagna.Twist.Field
import Canon.Lemmas.Lasagna.Twist.Saddle.Patches

/-!
# Spliced surfaces

Let two surfaces of `ℝ⁴` with smooth framings agree, with their boundaries, orientations and
framings, on an open set `O` off an open set `B`, and let the closed set `K` lie between `B` and
`O`.  Then the first surface off `B` and the second in `K` make one surface.

## Main results

* `Lasagna.Surface.exists_spliced`: the surface.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The tangent bundle of four-space. -/
private abbrev TE4 : Type := TangentBundle (𝓡 4) E4

/-- The points of two sets spliced along a seam are those of one of them near the seam and those
of the other away from it. -/
private theorem mem_spliced_iff {α : Type*} {S T B K O : Set α} (hBK : B ⊆ K)
    (h : ∀ z ∈ O, z ∉ B → (z ∈ T ↔ z ∈ S)) (z : α) :
    (z ∈ O → (z ∈ S \ B ∪ T ∩ K ↔ z ∈ T)) ∧ (z ∉ K → (z ∈ S \ B ∪ T ∩ K ↔ z ∈ S)) := by
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · by_cases hB : z ∈ B
    · simp [hB, hBK hB]
    · have := h z hz hB
      simp only [mem_union, mem_sdiff, mem_inter_iff, hB, not_false_eq_true, and_true]
      tauto
  · simp only [mem_union, mem_sdiff, mem_inter_iff, hz, and_false, or_false, and_iff_left_iff_imp]
    exact fun _ hB => hz (hBK hB)

/-- **A spliced surface.** -/
theorem Surface.exists_spliced (S T : Surface (𝓡 4) E4) {B K O : Set E4} (hB : IsOpen B)
    (hK : IsClosed K) (hO : IsOpen O) (hBK : B ⊆ K) (hKO : K ⊆ O) {nS nT : E4 → E4}
    (hnS : ContDiff ℝ ∞ nS) (hnT : ContDiff ℝ ∞ nT)
    (hS : S.normal = (fun x => (⟨x, nS x⟩ : TE4)) '' S.carrier)
    (hT : T.normal = (fun x => (⟨x, nT x⟩ : TE4)) '' T.carrier)
    (hc : ∀ z ∈ O, z ∉ B → (z ∈ T.carrier ↔ z ∈ S.carrier))
    (hb : ∀ z ∈ O, z ∉ B → (z ∈ T.boundary ↔ z ∈ S.boundary))
    (hf : ∀ q : TE4 × TE4, q.1.proj ∈ O → q.1.proj ∉ B → (q ∈ T.frames ↔ q ∈ S.frames))
    (hn : ∀ z ∈ T.carrier ∩ O, z ∉ B → nT z = nS z) :
    ∃ R : Surface (𝓡 4) E4, R.carrier = S.carrier \ B ∪ T.carrier ∩ K ∧
      R.boundary = S.boundary \ B ∪ T.boundary ∩ K ∧
      R.frames = {q | q ∈ S.frames ∧ q.1.proj ∉ B} ∪ {q | q ∈ T.frames ∧ q.1.proj ∈ K} ∧
      R.normal = {v | v ∈ S.normal ∧ v.proj ∉ B} ∪ {v | v ∈ T.normal ∧ v.proj ∈ K} := by
  set F : Set (TE4 × TE4) :=
    {q | q ∈ S.frames ∧ q.1.proj ∉ B} ∪ {q | q ∈ T.frames ∧ q.1.proj ∈ K} with hFdef
  set N : Set TE4 :=
    {v | v ∈ S.normal ∧ v.proj ∉ B} ∪ {v | v ∈ T.normal ∧ v.proj ∈ K} with hNdef
  have hnm : ∀ (U : Surface (𝓡 4) E4) (n : E4 → E4),
      U.normal = (fun x => (⟨x, n x⟩ : TE4)) '' U.carrier → ∀ v : TE4,
      (v ∈ U.normal ↔ v.proj ∈ U.carrier ∧ v.2 = n v.proj) := by
    intro U n hU v
    rw [hU]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, rfl⟩
    · rintro ⟨hx, e⟩
      exact ⟨v.proj, hx, Bundle.TotalSpace.ext rfl (heq_of_eq e.symm)⟩
  have hclS : IsCompact S.carrier ∧ IsCompact T.carrier ∧ S.boundary ⊆ S.carrier ∧
      T.boundary ⊆ T.carrier := by
    obtain ⟨X, _, _, _, _, _, _, i, _, hi, -, -, -, -, -, hcS, hbS, -, -⟩ :=
      S.exists_parametrization'
    obtain ⟨Y, _, _, _, _, _, _, j, _, hj, -, -, -, -, -, hcT, hbT, -, -⟩ :=
      T.exists_parametrization'
    exact ⟨hcS ▸ isCompact_range hi.continuous, hcT ▸ isCompact_range hj.continuous,
      hbS ▸ hcS ▸ image_subset_range _ _, hbT ▸ hcT ▸ image_subset_range _ _⟩
  obtain ⟨hSc, hTc, hSb, hTb⟩ := hclS
  refine Surface.exists_of_patches ((hSc.diff hB).union (hTc.inter_right hK))
    (union_subset_union (sdiff_subset_sdiff_left hSb) (inter_subset_inter_left K hTb))
    (fun q hq => hq.imp (fun h => ⟨(S.proj_mem_carrier_of_mem_frames h.1).1, h.2⟩)
      (fun h => ⟨(T.proj_mem_carrier_of_mem_frames h.1).1, h.2⟩))
    (fun v hv => hv.imp (fun h => ⟨((hnm S nS hS v).1 h.1).1, h.2⟩)
      (fun h => ⟨((hnm T nT hT v).1 h.1).1, h.2⟩)) fun x hx => ?_
  have hcar := fun z => mem_spliced_iff hBK hc z
  have hbd := fun z => mem_spliced_iff hBK hb z
  by_cases hxO : x ∈ O
  · -- near the seam it is the second surface
    have hxT : x ∈ T.carrier := ((hcar x).1 hxO).1 hx
    obtain ⟨U, Φ, hxU, hUO, hP⟩ := T.exists_isPatch hO hxT hxO (n := nT)
      hnT.contDiffOn (fun y hy => (hnm T nT hT _).2 ⟨hy.1, rfl⟩)
    refine ⟨U, Φ, nT, hxU, hP.congr hP.isOpen subset_rfl (fun y hy => (hcar y).1 (hUO hy))
      (fun y hy => (hbd y).1 (hUO hy)) (fun q hq => ?_) fun v hv => ?_⟩
    · have hy := hUO hq.2
      by_cases hB' : q.1.proj ∈ B
      · simp [hFdef, hB', hBK hB']
      · have := hf q hy hB'
        simp only [hFdef, mem_union, mem_ofPred_eq, hB', not_false_eq_true, and_true]
        tauto
    · have hy := hUO hv.2
      by_cases hB' : v.proj ∈ B
      · simp [hNdef, hB', hBK hB']
      · have hvT : v.proj ∈ T.carrier := ((hcar _).1 hy).1 hv.1
        have hvS : v.proj ∈ S.carrier := (hc _ hy hB').1 hvT
        have e := hn _ ⟨hvT, hy⟩ hB'
        simp only [hNdef, mem_union, mem_ofPred_eq, hB', not_false_eq_true, and_true,
          hnm S nS hS v, hnm T nT hT v, hvS, hvT, e, true_and]
        tauto
  · -- away from it the first
    have hxK : x ∉ K := fun h => hxO (hKO h)
    have hxS : x ∈ S.carrier := ((hcar x).2 hxK).1 hx
    obtain ⟨U, Φ, hxU, hUK, hP⟩ := S.exists_isPatch hK.isOpen_compl hxS hxK (n := nS)
      hnS.contDiffOn (fun y hy => (hnm S nS hS _).2 ⟨hy.1, rfl⟩)
    refine ⟨U, Φ, nS, hxU, hP.congr hP.isOpen subset_rfl (fun y hy => (hcar y).2 (hUK hy))
      (fun y hy => (hbd y).2 (hUK hy)) (fun q hq => ?_) fun v hv => ?_⟩
    · have hy : q.1.proj ∉ K := hUK hq.2
      have hB' : q.1.proj ∉ B := fun h => hy (hBK h)
      simp [hFdef, hy, hB']
    · have hy : v.proj ∉ K := hUK hv.2
      have hB' : v.proj ∉ B := fun h => hy (hBK h)
      simp [hNdef, hy, hB']

end Lasagna

end
