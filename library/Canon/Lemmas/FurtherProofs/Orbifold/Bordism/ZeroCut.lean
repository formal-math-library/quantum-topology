/-
Four-orbifolds cut along the slices at time zero.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Timed

/-!
# Cuts at time zero over orbifolds

A four-orbifold with a time, which is a cylinder over a closed three-orbifold near time zero, is cut
there into the part with negative and that with positive times.

## Main result

* `FurtherProofs.Orbifold.exists_isCut_zero`: the necks over the slices.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join (IsCut)
open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {Y M : Type} [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
  [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓡 3) Y 3}
  {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T} {F₀ : QuaternionBundle T₀}
  {c : OpenPartialHomeomorph (ℝ × Y) M} {t : M → ℝ}

/-- **A four-orbifold is cut at time zero.** -/
theorem exists_isCut_zero (ht : Continuous t) (hs : c.source = Ioo (-1) 1 ×ˢ univ)
    (htc : c.target = {z | |t z| < 1}) (hc : F.cylinder.AgreesAlong F₀.toMetricBundle c)
    (hp : ∀ q ∈ c.source, t (c q) = q.1) {κ : Type} {N : κ → 𝒮} [∀ k, Nonempty (datum (N k)).Slice]
    {y : ∀ k, (datum (N k)).Slice → Y} {m : ∀ k, (datum (N k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hy : IsDivision N F y m) {η : Type} [IsEmpty η] {K : η → Type} [∀ k, TopologicalSpace (K k)]
    (c' : ∀ k, OpenPartialHomeomorph (ℝ × K k) M) :
    ∃ n : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N k)).Slice) M,
      IsCut n c' {z | t z < 0} {z | 0 < t z} ∧ (∀ k p, n k p = c (p.1, y k p.2)) ∧
        (∀ k, IsMark F₀ (N k) (n k) fun p => m k p.2) ∧ (∀ k, ∀ z ∈ (n k).target, |t z| < 1) ∧
          Pairwise (onFun Disjoint fun k => (n k).target) := by
  have hmem {r : ℝ} (hr : r ∈ Ioo (-1) 1) (x : Y) : (r, x) ∈ c.source := hs.ge ⟨hr, mem_univ _⟩
  choose n hn hns hna using fun k => exists_piece hc (hy.isCoveredAt k)
    (hy.map_mul k) (hy.bijective.1.comp (sigma_mk_injective (i := k))) (s := 0)
    (S := Ioo (-1) 1) isOpen_Ioo fun r hr x => by rw [add_zero]; exact hmem hr x
  simp only [add_zero] at hn
  have hns' (k) : (n k).source = Ioo (-1) 1 ×ˢ univ := (hns k).trans (by ext; simp)
  have hnt (k) {r : ℝ} (x : (datum (N k)).Slice) (hr : r ∈ Ioo (-1) 1) : t (n k (r, x)) = r := by
    rw [hn, hp _ (hmem hr _)]
  refine ⟨n, ?_, hn, hna, fun k z hz => ?_, fun j k hjk => disjoint_left.2 fun z hz hz' => hjk ?_⟩
  · exact
    { isOpen_left := isOpen_lt ht continuous_const
      isOpen_right := isOpen_lt continuous_const ht
      disjoint := disjoint_left.2 fun z (h : t z < 0) => h.not_gt
      compl_eq := by
        ext z
        simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt, mem_iUnion, mem_range,
          IsEmpty.exists_iff, or_false]
        refine ⟨fun h => ?_, ?_⟩
        · have h1 : t z = 0 := le_antisymm h.2 h.1
          have h2 : z ∈ c.target := htc.ge (by simp [h1])
          obtain ⟨q, hq, rfl⟩ := c.image_source_eq_target.ge h2
          obtain ⟨⟨k, x⟩, hx⟩ := hy.bijective.2 q.2
          rw [hp q hq] at h1
          exact ⟨k, x, (hn k (0, x)).trans (congrArg c (Prod.ext h1.symm hx))⟩
        · rintro ⟨k, x, rfl⟩
          rw [hnt k x (by norm_num)]
          exact ⟨le_rfl, le_rfl⟩
      source_eq := hns'
      source_eq' := isEmptyElim
      mem_left := fun k r x h1 h2 => (hnt k x ⟨h1, h2.trans one_pos⟩).trans_lt h2
      mem_right := fun k r x h1 h2 => h1.trans_eq (hnt k x ⟨by linarith, h2⟩).symm
      mem_right' := isEmptyElim
      mem_left' := isEmptyElim }
  · obtain ⟨p, hp, rfl⟩ := (n k).image_source_eq_target.ge hz
    have hp := ((hns' k).le hp).1
    exact abs_lt.2 ((hnt k p.2 hp).symm ▸ hp)
  · obtain ⟨p, hp, rfl⟩ := (n j).image_source_eq_target.ge hz
    obtain ⟨q, hq, h⟩ := (n k).image_source_eq_target.ge hz'
    rw [hn, hn] at h
    have h1 := c.injOn (hmem ((hns' k).le hq).1 _) (hmem ((hns' j).le hp).1 _) h
    exact congrArg Sigma.fst (@hy.bijective.1 ⟨j, p.2⟩ ⟨k, q.2⟩ (congrArg Prod.snd h1).symm)

end FurtherProofs.Orbifold
