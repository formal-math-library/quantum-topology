/-
The form of a surface where a field of connections is that of the slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.FieldFormComap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SliceField

/-!
# Surfaces in a part of a cylinder

Let a field of connections on a manifold be that of the slices on a part which is isometric to a
part of a cylinder.  Then the form of a surface in this part is the form of a surface in the
cylinder.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField.surfaceForm_eq_sliceField`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N] [CompactSpace N] [MeasurableSpace N]
  [BorelSpace N] {n : ℕ} {T : MetricFrame I M (n + 1)} {S : MetricFrame I' N n} [S.HasGreen]
  {F : QuaternionBundle T} {G : QuaternionBundle S} {j : OpenPartialHomeomorph (ℝ × N) M}
  {J : Set ℝ} {𝒟 : Set (M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ])} {O : Set M}

/-- **Surfaces in a part of a cylinder.** -/
theorem surfaceForm_eq_sliceField (h : G.cylinder.IsIdentification F.toMetricBundle j)
    (hJ : IsOpen J) (hj : J ×ˢ univ ⊆ j.source) (hO : IsOpen O) (θ : F.ConnectionField 𝒟 O)
    (hθ : ∀ t (ht : t ∈ J) (y : N), (θ.toFun (j (t, y))).Agrees
      ((G.horizontalConnection y).comapSlice h (fun y => hj ⟨ht, mem_univ y⟩) rfl))
    (hJO : j '' (J ×ˢ univ) ⊆ O)
    {β : M → PiLp 2 fun _ : Fin (n + 1) => PiLp 2 fun _ : Fin (n + 1) => ℝ}
    {β' : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => PiLp 2 fun _ : Fin (n + 1) => ℝ}
    (hβ : IsBivector T β) (hβ' : IsBivector S.cylinder β') (hβJ : tsupport β ⊆ j '' (J ×ˢ univ))
    (hβJ' : tsupport β' ⊆ J ×ˢ univ) (hββ' : ∀ p ∈ j.source, β' p = β (j p))
    {A : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} {A' : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]}
    {a : Fin 2 → M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]}
    {a' : Fin 2 → ℝ × N → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} (hA : A ∈ 𝒟)
    (h𝒟 : F.IsNeighbourhood 𝒟 A) (hA' : A' ∈ G.cylinder.irreducibleSlices G (.refl _) J)
    (ha : ∀ i, F.IsConnection (a i)) (ha' : ∀ i, G.cylinder.IsConnection (a' i))
    (hAA' : ∀ p : ℝ × N, p.1 ∈ J → A' p = A (j p))
    (haa' : ∀ i, ∀ p : ℝ × N, p.1 ∈ J → a' i p = a i (j p)) :
    θ.surfaceForm β A a = (sliceField G.cylinder.toMetricBundle.isIdentification_refl hJ
      (subset_univ _)).surfaceForm β' A' a' := by
  have hr := G.cylinder.toMetricBundle.isIdentification_refl
  have hJ' : IsOpen (J ×ˢ (univ : Set N)) := hJ.prod isOpen_univ
  have h1 {t : ℝ} (ht : t ∈ J) : sliceForm (OpenPartialHomeomorph.refl (ℝ × N)) t A' =
      sliceForm j t A := funext fun y => congrArg (tailForm n ℍ[ℝ]) (hAA' (t, y) ht)
  have h2 {t : ℝ} (ht : t ∈ J) (i : Fin 2) :
      sliceForm (OpenPartialHomeomorph.refl (ℝ × N)) t (a' i) = sliceForm j t (a i) :=
    funext fun y => congrArg (tailForm n ℍ[ℝ]) (haa' i (t, y) ht)
  have h3 {t : ℝ} (ht : t ∈ J) (y : N) := sliceField_agrees (j := .refl (ℝ × N)) (x := (t, y)) hr hJ
    (subset_univ _) ht rfl
  refine (surfaceForm_eq_of_isIdentification h θ (sliceField hr hJ (subset_univ _)) hβ hβ' hO
    (hβJ.trans hJO) (fun p hp => ⟨⟨p, hβJ' hp, rfl⟩, hj (hβJ' hp)⟩)
    (hβJ.trans (image_subset_iff.2 fun p hp => j.map_source (hj hp))) hββ' hA h𝒟 hA' ha ha'
    (fun p hp => Filter.eventually_of_mem (hJ'.mem_nhds (hβJ' hp)) fun q hq => hAA' q hq.1)
    (fun i p hp => haa' i p (hβJ' hp).1) (fun i p hp => ?_) fun p hp => ?_).symm
  · filter_upwards [hJ'.mem_nhds (hβJ' hp)] with ⟨t, y⟩ hq
    rw [(h3 hq.1 y).form_eq, (hθ t hq.1 y).form_eq]
    show (G.horizontalConnection y).form (sliceForm (OpenPartialHomeomorph.refl (ℝ × N)) t A')
      (sliceForm (OpenPartialHomeomorph.refl (ℝ × N)) t (a' i)) =
        (G.horizontalConnection y).form (sliceForm j t A) (sliceForm j t (a i))
    rw [h1 hq.1, h2 hq.1]
  · obtain ⟨t, y⟩ := p
    have ht := (hβJ' hp).1
    rw [(h3 ht y).curvature_eq, (hθ t ht y).curvature_eq]
    show (G.horizontalConnection y).curvature
      (sliceForm (OpenPartialHomeomorph.refl (ℝ × N)) t A')
      (fun i => sliceForm (OpenPartialHomeomorph.refl (ℝ × N)) t (a' i)) =
        (G.horizontalConnection y).curvature (sliceForm j t A) fun i => sliceForm j t (a i)
    rw [h1 ht, funext fun i => h2 ht i]

end FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField
