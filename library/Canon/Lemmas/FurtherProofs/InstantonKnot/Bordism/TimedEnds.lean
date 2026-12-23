/-
The ends of four-manifolds with a proper time.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Timed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedCylinder

/-!
# The ends of four-manifolds with a proper time

An oriented four-manifold with a proper time is a cylinder over a closed three-manifold far out.
This consists of slices, and the half cylinders over them are the ends.

## Main results

* `FurtherProofs.InstantonKnot.isTimed_refl`: the cylinder.
* `FurtherProofs.InstantonKnot.exists_piece`: the part over an interval of times and a slice.
* `FurtherProofs.InstantonKnot.IsTimed.exists_ends`: the ends at positive or at negative times.
-/

open scoped Manifold ContDiff
open Set Manifold Function
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y M : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace M]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M]
  {o : Manifold.Orientation (𝓡 3) Y} {oM : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) M}
  {i : OpenPartialHomeomorph (ℝ × Y) M} {t : M → ℝ} {b : ℝ}

/-- The cylinder. -/
theorem isTimed_refl [CompactSpace Y] (o : Manifold.Orientation (𝓡 3) Y) (b : ℝ) :
    IsTimed o (realLine.prod o) (.refl (ℝ × Y)) Prod.fst b where
  mem_source _ _ := mem_univ _
  mem_target _ _ := mem_univ _
  contMDiffOn := contMDiffOn_id
  contMDiffOn_symm := contMDiffOn_id
  preservesAt q _ := Orientation.preservesAt_id _ q
  continuous_time := continuous_fst
  time_apply _ _ := rfl
  isCompact_time a b := by
    rw [← prod_univ]
    exact isCompact_Icc.prod isCompact_univ
  exists_mem_connectedComponent z a := ⟨(|a| + 1, z.2),
    (isPreconnected_univ.image (fun r : ℝ => (r, z.2)) (by fun_prop)).subset_connectedComponent
      ⟨z.1, mem_univ _, rfl⟩ ⟨|a| + 1, mem_univ _, rfl⟩, by
    rw [abs_of_nonneg (by positivity)]
    linarith [le_abs_self a]⟩

/-- The part of a four-manifold over an open set of times and a slice. -/
theorem exists_piece (h : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ i i.source)
    (h' : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ i.symm i.target)
    (hp : ∀ q ∈ i.source, (realLine.prod o).PreservesAt oM i q) {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [Nonempty N]
    {T' : MetricFrame (𝓡 3) N 3} {oN : Manifold.Orientation (𝓡 3) N} (hN : T'.IsOriented oN)
    {a : N → Y} (ha : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ a) (hi : Injective a)
    (ho : oN.Preserves o a) {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
    (hT : T.IsOriented oM) {s : ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hs : ∀ r ∈ S, ∀ y, (r + s, y) ∈ i.source) :
    ∃ E : OpenPartialHomeomorph (ℝ × N) M, (∀ p, E p = i (p.1 + s, a p.2)) ∧
      E.source = {p | p.1 ∈ S} ∧ T'.cylinder.IsPositive T E := by
  have hmem (p : ℝ × N) (hp : p.1 ∈ S) : (p.1 + s, a p.2) ∈ i.source := hs _ hp _
  have hloc (q : ℝ × Y) (hq : q ∈ i.source) :
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ i q :=
    PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ { i with
      contMDiffOn_toFun := h
      contMDiffOn_invFun := h' } hq
  have hs (r : ℝ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ => r + s) r :=
    PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ { (Homeomorph.addRight s).toOpenPartialHomeomorph
      with
      contMDiffOn_toFun := (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
      contMDiffOn_invFun := (contDiff_id.add contDiff_const).contMDiff.contMDiffOn } (mem_univ r)
  have hf (p : ℝ × N) := (hs p.1).prodMap (ha p.2)
  obtain ⟨Φ, h1, h2, h3⟩ := exists_partialDiffeomorph_of_injOn (U := {p : ℝ × N | p.1 ∈ S})
    (f := fun p : ℝ × N => i (p.1 + s, a p.2)) (I := 𝓘(ℝ, ℝ).prod (𝓡 3))
    (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) (n := ∞) (fun p hp => (hf p).comp _ _ (hloc _ (hmem p hp)))
    (fun p hp q hq hpq => by
      have h4 := i.injOn (hmem p hp) (hmem q hq) hpq
      exact Prod.ext (add_right_cancel (congrArg Prod.fst h4)) (hi (congrArg Prod.snd h4)))
    (hS.preimage continuous_fst)
  refine ⟨Φ.toOpenPartialHomeomorph, fun p => congrFun h3 p, h1, ?_⟩
  refine hN.cylinder.isPositive hT Φ.contMDiffOn_toFun Φ.contMDiffOn_invFun fun p hp' => ?_
  have h4 : p.1 ∈ S := h1.le hp'
  refine (?_ : (realLine.prod oN).PreservesAt oM Φ p)
  rw [h3]
  exact Orientation.PreservesAt.comp (f := Prod.map (fun r : ℝ => r + s) a)
    (hp _ (hmem p h4)) (Orientation.PreservesAt.prodMap
      (Orientation.preservesAt_ofModel_of_hasDerivAt_pos ((hasDerivAt_id p.1).add_const s) one_pos
        _) (ho p.2) ((hs p.1).mdifferentiableAt (by simp)) ((ha p.2).mdifferentiableAt (by simp)))
    ((hloc _ (hmem p h4)).mdifferentiableAt (by simp)) ((hf p).mdifferentiableAt (by simp))

/-- **The ends of a manifold with a proper time**, at positive times or at negative ones. -/
theorem IsTimed.exists_ends (h : IsTimed o oM i t b) {ε : ℝ} (hε : ε * ε = 1) (s : ℝ) {ι : Type}
    {N : ι → Type} [∀ j, TopologicalSpace (N j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N j)] [∀ j, IsManifold (𝓡 3) ∞ (N j)]
    [∀ j, Nonempty (N j)] {T' : ∀ j, MetricFrame (𝓡 3) (N j) 3}
    {oN : ∀ j, Manifold.Orientation (𝓡 3) (N j)} (hN : ∀ j, (T' j).IsOriented (oN j))
    {a : ∀ j, N j → Y} (ha : ∀ j, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (a j))
    (ho : ∀ j, (oN j).Preserves o (a j)) (hi : Bijective fun p : Σ j, N j => a p.1 p.2)
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} (hT : T.IsOriented oM) :
    ∃ e : ∀ j, OpenPartialHomeomorph (ℝ × N j) M,
      (∀ j p, e j p = i (p.1 + ε * (b + s), a j p.2)) ∧
        (∀ j, (e j).source = {p | -s < ε * p.1} ∧ (T' j).cylinder.IsPositive T (e j) ∧
          ∀ r, -s < r → IsClosed (e j '' {p | r ≤ ε * p.1})) ∧
        Pairwise (onFun Disjoint fun j => (e j).target) ∧
        ∀ r, -s ≤ r → ⋃ j, e j '' {p | r < ε * p.1} = {z | b + s + r < ε * t z} := by
  have habs (x : ℝ) : ε * x ≤ |x| := by
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl
    · exact (one_mul x).trans_le (le_abs_self x)
    · exact (neg_one_mul x).trans_le (neg_le_abs x)
  have h1 (r : ℝ) : ε * (r + ε * (b + s)) = ε * r + (b + s) := by
    rw [mul_add, ← mul_assoc, hε, one_mul]
  have h2 (r : ℝ) (hr : -s < ε * r) (y : Y) : (r + ε * (b + s), y) ∈ i.source :=
    h.mem_source _ ((by linarith [h1 r] : b < _).trans_le (habs _))
  choose e he hs hp using fun j => exists_piece h.contMDiffOn h.contMDiffOn_symm h.preservesAt
    (hN j) (ha j) (hi.1.comp (sigma_mk_injective (i := j))) (ho j) hT
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)) h2
  have ht {j : ι} {p : ℝ × N j} (hp : -s < ε * p.1) : ε * t (e j p) = ε * p.1 + (b + s) := by
    rw [he, h.time_apply _ (h2 _ hp _), h1]
  have hd : Pairwise (onFun Disjoint fun j => (e j).target) := fun j k hjk => by
    refine disjoint_left.2 fun z hz hz' => hjk ?_
    obtain ⟨p, hp, rfl⟩ := (e j).image_source_eq_target.ge hz
    obtain ⟨q, hq, h3⟩ := (e k).image_source_eq_target.ge hz'
    rw [he, he] at h3
    have h4 := i.injOn (h2 _ ((hs k).le hq) _) (h2 _ ((hs j).le hp) _) h3
    exact congrArg Sigma.fst (@hi.1 ⟨j, p.2⟩ ⟨k, q.2⟩ (congrArg Prod.snd h4).symm)
  have hU (r : ℝ) (hr : -s ≤ r) : ⋃ j, e j '' {p | r < ε * p.1} = {z | b + s + r < ε * t z} := by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, p, hp, rfl⟩
      have hp : r < ε * p.1 := hp
      show _ < ε * t (e j p)
      linarith [ht (hr.trans_lt hp)]
    · intro hz
      have hz : b + s + r < ε * t z := hz
      have h3 := h.mem_target z ((by linarith : b < ε * t z).trans_le (habs _))
      have h4 := h.time_apply _ (i.map_target h3)
      rw [i.right_inv h3] at h4
      obtain ⟨⟨j, x⟩, hx⟩ := hi.2 (i.symm z).2
      refine ⟨j, (t z - ε * (b + s), x), ?_, ?_⟩
      · show r < ε * (t z - ε * (b + s))
        linarith [h1 (t z - ε * (b + s)), congrArg (ε * ·) (sub_add_cancel (t z) (ε * (b + s)))]
      · rw [he, sub_add_cancel]
        exact (congrArg i (Prod.ext h4 hx)).trans (i.right_inv h3)
  refine ⟨e, he, fun j => ⟨hs j, hp j, fun r hr => ?_⟩, hd, hU⟩
  have h3 : IsClosed {z | b + s + r ≤ ε * t z} :=
    isClosed_le continuous_const (continuous_const.mul h.continuous_time)
  refine (congrArg IsClosed (Set.ext fun z => ⟨fun hz => ?_, ?_⟩)).mp (h3.inter
    (isOpen_iUnion fun k : {k // k ≠ j} => (e k).open_target).isClosed_compl)
  · have hz' : b + s + r ≤ ε * t z := hz.1
    have h4 : z ∈ ⋃ j, e j '' {p | -s < ε * p.1} := by
      rw [hU _ le_rfl]
      show _ < ε * t z
      linarith
    obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 h4
    obtain rfl : k = j := by_contra fun hk => hz.2 (mem_iUnion.2 ⟨⟨k, hk⟩,
      (e k).map_source ((hs k).ge hp)⟩)
    exact ⟨p, show r ≤ ε * p.1 by linarith [ht hp], rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have hp : r ≤ ε * p.1 := hp
    have h4 := ht (hr.trans_le hp)
    refine ⟨show _ ≤ ε * t (e j p) by linarith, fun h5 => ?_⟩
    obtain ⟨⟨k, hk⟩, h5⟩ := mem_iUnion.1 h5
    exact disjoint_left.1 (hd hk) h5 ((e j).map_source ((hs j).ge (hr.trans_le hp)))

end FurtherProofs.InstantonKnot
