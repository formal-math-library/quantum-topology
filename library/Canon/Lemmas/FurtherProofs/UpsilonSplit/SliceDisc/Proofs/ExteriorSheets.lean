/-
Sheet numbers in the covering of the exterior of the thin tori.
-/
import Canon.Lemmas.DiscEmbedding.SheetPotential
import Canon.Lemmas.Knot.AlexanderOne.RimOrientation
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.ExteriorLifts

/-!
# Sheet numbers in the exterior

A potential of the core of a thickened map extends to the thickened map, unchanged where the fibre
segment misses the trace.  For lifts by potentials a sheet number in the exterior is the sum of
the signs in four-space over the pairs of points with a given difference of potentials.

## Main results

* `Knot.AlexanderOne.CutData.map_eq_one_of_norm_lt`
* `Knot.AlexanderOne.CutData.exists_potential_tube`
* `Knot.AlexanderOne.CutData.sheetNumber_exterior`
-/

open Set Metric Topology TopManifold Multiplicative
open scoped Manifold
open TopManifold.Compression (Coords)
open Knot.AlexanderOne.Rim (IsRim exterior exteriorCharts isManifold_one_exterior
  exteriorOrientation)

open VanKampen (IsSideTransport)

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData

open _root_.Knot _root_.Knot.AlexanderOne
open FurtherProofs.UpsilonSplit

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (D : CutData K)
  {ρ : Fin D.genus → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4))}
  {τ : PathTransport ↥(D.pushedᶜ) (Multiplicative ℤ)}

/-- Points nearer to the centre than the pushed surface are off the trace. -/
theorem notMem_surfaceTrace_of_norm_lt {y : EuclideanSpace ℝ (Fin 4)} (h : ‖y‖ < 1 - D.level) :
    y ∉ Subtype.val '' D.surfaceTrace := by
  rintro ⟨p, hp, rfl⟩
  obtain ⟨-, ⟨x, hx, he⟩, hn⟩ := (mem_pushTrace_iff D.isPushDepth).1 hp
  rw [← he] at hn
  linarith [D.depth_le x hx]

/-- Paths nearer to the centre than the pushed surface are not counted: on maps to that ball the
constants are potentials. -/
theorem map_eq_one_of_norm_lt (hτ : IsSideTransport D.sideCollar D.offTrace τ)
    {a b : exterior D.ballCompl ρ} (γ : Path a b)
    (h : ∀ t, ‖(γ t : EuclideanSpace ℝ (Fin 4))‖ < 1 - D.level) :
    (τ.comap D.toPushed).toFun γ = 1 :=
  hτ.map_of_mem _ fun t ht => D.notMem_surfaceTrace_of_norm_lt (h t) ⟨_, ht, rfl⟩

/-- **A potential of the core extends to the tube**, unchanged where the fibre segment misses the
trace. -/
theorem exists_potential_tube (hτ : IsSideTransport D.sideCollar D.offTrace τ)
    {S E : Type} [TopologicalSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : C(S × E, exterior D.ballCompl ρ)) {n : S → ℤ}
    (hn : ∀ {a a' : S} (α : Path a a'), (τ.comap D.toPushed).toFun
      ((α.prod (Path.refl (0 : E))).map F.continuous) = (ofAdd (n a))⁻¹ * ofAdd (n a')) :
    ∃ n' : S × E → ℤ,
      (∀ a v, (∀ s ∈ Icc (0 : ℝ) 1, (F (a, s • v) : EuclideanSpace ℝ (Fin 4)) ∉
        Subtype.val '' D.surfaceTrace) → n' (a, v) = n a) ∧
      ∀ {q q' : S × E} (β : Path q q'),
        (τ.comap D.toPushed).toFun (β.map F.continuous) = (ofAdd (n' q))⁻¹ * ofAdd (n' q') := by
  refine ⟨fun q => toAdd (ofAdd (n q.1) * (τ.comap D.toPushed).toFun
    (((Path.refl q.1).prod (Path.segment (0 : E) q.2)).map F.continuous)), fun a v hv => ?_,
    fun {q q'} β => ?_⟩
  · have h : (τ.comap D.toPushed).toFun
        (((Path.refl a).prod (Path.segment (0 : E) v)).map F.continuous) = 1 := by
      refine hτ.map_of_mem _ fun t hmem => hv t t.2 ⟨_, hmem, ?_⟩
      simp [Path.segment, AffineMap.lineMap_apply_module]
      rfl
    simp [h]
  · exact PathTransport.map_eq_of_tube _ F (fun α => hn α) β

variable (hρ : ∀ k, IsRim (ρ k) D.ballCompl)
  (hd : Pairwise fun i j => Disjoint (ρ i).target (ρ j).target)

open scoped Classical in
/-- **Sheet numbers in the exterior** for lifts by potentials. -/
theorem sheetNumber_exterior
    {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
    {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
    {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
    {oA : Manifold.Orientation IA A} {oB : Manifold.Orientation IB B}
    {f : A → exterior D.ballCompl ρ} {g : B → exterior D.ballCompl ρ} (n : A → ℤ) (n' : B → ℤ)
    (k : ℤ) :
    letI := exteriorCharts hρ hd D.isOpen_ballCompl
    haveI := isManifold_one_exterior hρ hd D.isOpen_ballCompl
    MDifferentiable IA (𝓡∂ 4) f → MDifferentiable IB (𝓡∂ 4) g →
      DiscEmbedding.sheetNumber oA oB (exteriorOrientation hρ hd D.isOpen_ballCompl) f g
          (fun a => (⟨f a, ofAdd (n a)⟩ : (τ.comap (D.toPushed (ρ := ρ))).Cover))
          (fun b => ⟨g b, ofAdd (n' b)⟩) (ofAdd k) =
        ∑ᶠ q : A × B, if n q.1 - n' q.2 = k then
          Manifold.intersectionSign oA oB (Manifold.Orientation.euclidean 4)
            (Subtype.val ∘ f) (Subtype.val ∘ g) q.1 q.2 else 0 := by
  let _ := exteriorCharts hρ hd D.isOpen_ballCompl
  have := isManifold_one_exterior hρ hd D.isOpen_ballCompl
  intro hf hg
  rw [DiscEmbedding.sheetNumber_mk_potential]
  refine finsum_congr fun q => ?_
  have hiff : ofAdd (n q.1) * (ofAdd (n' q.2))⁻¹ = ofAdd k ↔ n q.1 - n' q.2 = k := by
    rw [← ofAdd_neg, ← ofAdd_add, ofAdd.apply_eq_iff_eq, sub_eq_add_neg]
  by_cases h : n q.1 - n' q.2 = k
  · rw [if_pos h, if_pos (hiff.2 h)]
    exact Rim.intersectionSign_exteriorOrientation hρ hd D.isOpen_ballCompl (hf _) (hg _)
  · rw [if_neg h, if_neg (mt hiff.1 h)]

end FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData
