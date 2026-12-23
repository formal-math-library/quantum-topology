/-
Disjoint curves of a compact surface with boundary are cores of bands off collars of the boundary.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.MarkedSurface.Moves.EdgeArms
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.FiniteOrderSimple.CollarSmoothing
import Canon.Manifold3.ThurstonNorm.Proofs.Smoothing.CurveIsotopy

/-!
# Collars of the boundary and bands round curves

## Main results

* `FurtherTheorems.FibredClass.exists_thin_collar`: half-open collars are thinned.
* `FurtherTheorems.FibredClass.exists_collars_bands`: collars of the boundary circles of a compact
  surface and bands round disjoint curves, disjoint from each other.
-/

open scoped Manifold ContDiff NNReal
open Set Function Topology TopologicalSpace Surface

noncomputable section

namespace FurtherTheorems.FibredClass

/-- Half-open collars over a compact space are thinned into a neighbourhood of their edge. -/
theorem exists_thin_collar {B X : Type*} [TopologicalSpace B] [CompactSpace B] [TopologicalSpace X]
    {d : B × ℝ≥0 → X} (hd : IsOpenEmbedding d) {W : Set X} (hW : IsOpen W)
    (h0 : ∀ b, d (b, 0) ∈ W) :
    ∃ d' : B × ℝ≥0 → X, IsOpenEmbedding d' ∧ range d' ⊆ W ∧ ∀ b, d' (b, 0) = d (b, 0) := by
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (s := (univ : Set B))
    (t := {(0 : ℝ≥0)}) isCompact_univ isCompact_singleton (hW.preimage hd.continuous) (by
      rintro ⟨b, t⟩ ⟨-, rfl⟩
      exact h0 b)
  obtain ⟨ε, hε, hεv⟩ := exists_Ico_subset_of_mem_nhds (hv.mem_nhds (h0v rfl)) ⟨1, zero_lt_one⟩
  let s : ℝ≥0 → ℝ≥0 := fun t => ε * (t / (1 + t))
  have hs : StrictMono s := fun t t' h => by
    refine mul_lt_mul_of_pos_left ?_ hε
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    ring_nf
    rw [add_comm (t * t')]
    exact add_lt_add_left h _
  have hr : range s = Iio ε := by
    ext t
    constructor
    · rintro ⟨t, rfl⟩
      exact mul_lt_of_lt_one_right hε ((div_lt_one (by positivity)).2 (lt_one_add t))
    · intro ht
      have h1 : 0 < (ε : ℝ) - t := sub_pos.2 ht
      refine ⟨⟨t / (ε - t), div_nonneg t.2 h1.le⟩, NNReal.coe_injective ?_⟩
      change (ε : ℝ) * (t / (ε - t) / (1 + t / (ε - t))) = t
      have h2 : (ε : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hε.ne'
      have h3 : 1 + (t : ℝ) / (ε - t) = ε / (ε - t) := by field_simp; ring
      rw [h3]
      field_simp
  have hso : IsOpenEmbedding s := by
    refine ⟨hs.isEmbedding_of_ordConnected ?_, ?_⟩ <;> rw [hr]
    · exact ordConnected_Iio
    · exact isOpen_Iio
  refine ⟨d ∘ Prod.map id s, hd.comp (IsOpenEmbedding.id.prodMap hso), ?_, fun b => by simp [s]⟩
  rintro _ ⟨⟨b, t⟩, rfl⟩
  exact huv ⟨hu (mem_univ b), hεv ⟨zero_le, hr.subset (mem_range_self t)⟩⟩

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **Collars and bands.**  The boundary of a compact surface and disjoint simple closed curves of
its interior have disjoint half-open collars and bands. -/
theorem exists_collars_bands (o : Manifold.Orientation (𝓡∂ 2) S) {m : ℕ} {C : Fin m → Set S}
    (hC : ∀ i, IsSimpleClosedCurve (C i)) (hd : Pairwise (Disjoint on C))
    (hi : ∀ i, C i ⊆ (𝓡∂ 2).interior S) :
    ∃ (n : ℕ) (d : Fin n × Circle × ℝ≥0 → S) (c : (Fin m × Circle) × ℝ → S),
      IsOpenEmbedding d ∧ IsOpenEmbedding c ∧ Disjoint (range c) (range d) ∧
      (∀ x, x ∈ (𝓡∂ 2).boundary S ↔ ∃ i z, d (i, z, 0) = x) ∧
      ∀ i, range (fun z => c ((i, z), 0)) = C i := by
  let K : Option (Fin m) → Set S := fun i => i.elim ((𝓡∂ 2).boundary S) C
  obtain ⟨G, hG, hKG, hGG⟩ := MarkedSurface.exists_isOpen_pairwise_disjoint_of_isCompact
    (K := K) (by
      rintro (_ | i)
      · exact (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞)
          (by simp)).isCompact
      · exact (hC i).isCompact) (by
      have h0 : ∀ i, Disjoint ((𝓡∂ 2).boundary S) (C i) := fun i =>
        ((𝓡∂ 2).disjoint_interior_boundary.mono_left (hi i)).symm
      rintro (_ | i) (_ | j) hij
      exacts [(hij rfl).elim, h0 j, (h0 i).symm, hd fun h => hij (congrArg some h)])
  -- the collars
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.isManifold_boundary 2 S
  have : CompactSpace ((𝓡∂ 2).boundary S) := Manifold.compactSpace_boundary
  obtain ⟨c₀, -, hc₀, hc₀0, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 1) (M := S)
  obtain ⟨n, P, -⟩ := Manifold.exists_homeomorph_fin_prod_circle (C := (𝓡∂ 2).boundary S)
  have h0 : Manifold.halfLineHomeomorph 0 = Manifold.halfLineMk 0 := rfl
  obtain ⟨d, hd, hdG, hd0⟩ := exists_thin_collar (d := fun q : (Fin n × Circle) × ℝ≥0 =>
    c₀ (Manifold.halfLineHomeomorph q.2, P q.1)) (hc₀.comp ((Homeomorph.prodComm _ _).trans
      (Manifold.halfLineHomeomorph.prodCongr P)).isOpenEmbedding) (hG none) fun b => by
        rw [h0, hc₀0]
        exact hKG none (P b).2
  -- the bands
  have hb : ∀ i, ∃ b : Circle × ℝ → S, IsOpenEmbedding b ∧ range b ⊆ G (some i) ∧
      range (fun z => b (z, 0)) = C i := fun i => by
    obtain ⟨γ, hγ, hγC⟩ := hC i
    let V : Opens S := ⟨G (some i) ∩ (𝓡∂ 2).interior S,
      (hG _).inter ((𝓡∂ 2).isOpen_interior (M := S) (n := ∞) (by simp))⟩
    have hγV : ∀ z, γ z ∈ V := fun z =>
      have h : γ z ∈ C i := hγC ▸ mem_range_self z
      ⟨hKG (some i) h, hi i h⟩
    have : BoundarylessManifold (𝓡∂ 2) V :=
      ⟨fun x => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 x.2.2⟩
    obtain ⟨b, hb, hb0⟩ := FiniteOrderSimple.exists_collar (o.restrictOpens V)
      (γ₀ := ⟨fun z => ⟨γ z, hγV z⟩, hγ.continuous.subtype_mk _⟩) (hγ.codRestrict _ hγV)
    refine ⟨fun q => b q, V.isOpenEmbedding'.comp hb, ?_, ?_⟩
    · rintro _ ⟨q, rfl⟩
      exact (b q).2.1
    · rw [← hγC]
      exact congrArg range (funext fun z => congrArg Subtype.val (hb0 z))
  choose b hb hbG hb0 using hb
  have hbij : ∀ {i j p q}, b i p = b j q → i = j := fun {i j p q} h => by
    by_contra hne
    exact disjoint_left.1 (hGG (some i) (some j) fun h => hne (Option.some.inj h)) (hbG i ⟨p, rfl⟩)
      (h ▸ hbG j ⟨q, rfl⟩)
  refine ⟨n, d ∘ (Homeomorph.prodAssoc _ _ _).symm,
    (fun q : Fin m × Circle × ℝ => b q.1 q.2) ∘ Homeomorph.prodAssoc _ _ _,
    hd.comp (Homeomorph.isOpenEmbedding _), .comp ?_ (Homeomorph.isOpenEmbedding _), ?_,
    fun x => ?_, hb0⟩
  · refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun i => (hb i).continuous) ?_
      (isOpenMap_prod_of_discrete_left.2 fun i => (hb i).isOpenMap)
    rintro ⟨i, q⟩ ⟨i', q'⟩ h
    obtain rfl : i = i' := hbij h
    exact Prod.ext rfl ((hb i).injective h)
  · rw [disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨q', h⟩
    exact disjoint_left.1 (hGG none (some q.1.1) (by simp)) (hdG ⟨_, h⟩) (hbG _ ⟨_, rfl⟩)
  · constructor
    · intro hx
      obtain ⟨⟨i, z⟩, hz⟩ := P.surjective ⟨x, hx⟩
      refine ⟨i, z, (hd0 (i, z)).trans ?_⟩
      rw [h0, hc₀0, hz]
    · rintro ⟨i, z, rfl⟩
      refine mem_of_eq_of_mem (hd0 (i, z)) ?_
      rw [h0, hc₀0]
      exact (P (i, z)).2

end FurtherTheorems.FibredClass
