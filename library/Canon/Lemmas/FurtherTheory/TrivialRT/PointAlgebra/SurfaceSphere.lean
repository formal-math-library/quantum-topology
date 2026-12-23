import Canon.Lemmas.FurtherTheory.PointDefects.StratumBalls
import Canon.Lemmas.FurtherTheory.PointDefects.StratumLinks
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.Equator
import Canon.Lemmas.FurtherTheory.TrivialRT.PointAlgebra.Connected

/-!
# The sphere around a point of a surface

The boundary of a ball around a point of a surface is the sphere with one circle, so the surface
meets it in a connected curve.

## Main results

* `FurtherTheory.EulerExamples.nonempty_iso_equator`: the boundary of such a ball.
* `FurtherTheory.EulerExamples.isPreconnected_of_isStratumBall`: the surface is connected there.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Ribbonisation

universe u

noncomputable section

namespace FurtherTheory

/-- The points of a simplex are connected. -/
theorem isPreconnected_simplex {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}
    {s : Finset ℕ} (hs : s ∈ P.faces) : IsPreconnected {y : P.Space | P.support y.1 ⊆ s} := by
  have h : Subtype.val '' {y : P.Space | P.support y.1 ⊆ s} =
      {w | (∀ v, 0 ≤ w v) ∧ (∀ v ∉ s, w v = 0) ∧ ∑ v ∈ s, w v = 1} := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2.1, fun v => eq_zero_of_support_subset y hy,
        sum_eq_one P y (subset_vertexFinset hs) hy⟩
    · rintro ⟨h₀, h, h₁⟩
      refine ⟨⟨w, mem_points_of_mem_faces hs h₀ h h₁⟩, fun v hv => ?_, rfl⟩
      exact by_contra fun hv' => (mem_filter.1 hv).2 (h v hv')
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 (h ▸ Convex.isPreconnected ?_)
  refine fun x hx y hy a b ha hb hab => ⟨fun v => ?_, fun v hv => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1 v)) (mul_nonneg hb (hy.1 v))
  · simp [hx.2.1 v hv, hy.2.1 v hv]
  · simp [sum_add_distrib, ← mul_sum, hx.2.2, hy.2.2, hab]

namespace EulerExamples

namespace Equator

open Globe (Label points adjacency wall half realise realise_adjacency vertices_join)

theorem orient_plain {u : Finset ℕ} (hu : plain.IsTop u) : plain.orient u = sign u :=
  if_pos hu

theorem equivalent_plain : Equivalent plain (joinSphere 1 wall 1 points) := by
  have hJ : ∀ {w}, w ∈ (joinSphere 1 wall 1 points).vertices → w ∈ range 5 := fun {w} hw => by
    rw [mem_range]
    rcases vertices_join hw with ⟨h, h'⟩ | ⟨h, h'⟩
    · have : w / 2 < 3 := h'
      omega
    · have h' : (points.label {w / 2}).isSome := h'
      simp only [Globe.points, twoPointSphere] at h'
      split_ifs at h' with h₀ h₁
      · have := singleton_injective h₀
        omega
      · have := singleton_injective h₁
        omega
      · simp at h'
  refine equivalent_of_table
    (fun v => if v = 3 then 1 else if v = 4 then 3 else if v = 0 then 0 else 6 - 2 * v)
    (range 5)
    (range 5) (fun w hw => vertices_plain hw) (fun w hw => hJ hw) ?_ ?_ ?_ sign
    (fun u => (-1) ^ ((range 3 \ evenPart u).sum id) *
      (if oddPart u = ∅ then 1 else -(if oddPart u = {0} then -1 else 1)) *
      shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·)))
    (fun u hu => orient_plain hu) (fun u hu => (if_pos hu).trans (by rw [one_mul]; rfl)) ?_
  all_goals decide +kernel

end Equator

variable {k : Type u} [Field k] {σ : SurfaceLabel k}

/-- The boundary of a ball around a point of a surface is the sphere with one circle. -/
theorem nonempty_iso_equator {S : DefectObj (eulerRTData k)}
    {B : DefectBordism (DefectObj.empty (eulerRTData k)) S} (hB : IsStratumBall B ⟨2, σ⟩) :
    Nonempty (Iso S.complex (equatorObj σ).complex) := by
  obtain ⟨a, ha, hcone, hl, hbase⟩ := hB
  obtain ⟨x, o, hx, -, h⟩ := B.isModelled a hcone.apex (fun ⟨_, h, _⟩ => nomatch h) ha
  obtain rfl := Option.some_inj.1 (hl.symm.trans hx)
  obtain ⟨i, y, ε, R, hxy, hR, -, hε, -, e⟩ := h.resolve_left fun h => by simpa using h.1
  obtain rfl : 2 = i := Fin.castSucc_injective _ (congrArg Sigma.fst hxy)
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hxy).2
  obtain rfl := hε two_pos
  have hR : Equivalent R (surfaceSphere (P := PEmpty.{u + 2}) σ) := class_mk_eq_mk_iff.1 hR
  have hE : Equivalent (equatorObj σ).complex
      (joinSphere 1 ⟨2, σ⟩ 1 (surfaceSphere (P := PEmpty.{u + 2}) σ)) := by
    have h := Equator.equivalent_plain.mapLabel (Globe.realise σ)
    have h' : Globe.points.mapLabel (Globe.realise σ) = surfaceSphere (P := PEmpty.{u + 2}) σ :=
      twoPointSphere_mapLabel _ _ _
    rw [joinSphere_mapLabel] at h
    exact h' ▸ h
  rw [link_eq_reverse_map hcone ha hbase] at e
  obtain ⟨e', -⟩ := exists_iso_map S.complex.reverse B.injOn_out
  have h := (equivalence_equivalent.trans ⟨e'⟩ e).map Iso.reverse
  rw [reverse_reverse_eq, reverse_joinSphere] at h
  exact equivalence_equivalent.trans h (equivalence_equivalent.trans
    (equivalent_joinSphere (Nat.succ_le_succ (Nat.zero_le _)) _ _ hR)
      (equivalence_equivalent.symm hE))

/-- The circle is connected. -/
theorem isPreconnected_equator : IsPreconnected
    {y : (equatorObj σ).complex.Space | (equatorObj σ).complex.labelAt y = some ⟨2, σ⟩} := by
  let C (s : Finset ℕ) : Set (equatorObj σ).complex.Space :=
    {y | (equatorObj σ).complex.support y.1 ⊆ s}
  have h : {y : (equatorObj σ).complex.Space | (equatorObj σ).complex.labelAt y = some ⟨2, σ⟩} =
      C {0, 1} ∪ (C {1, 2} ∪ C {0, 2}) := by
    ext y
    have hy := nonempty_of_mem_faces y.2.2.2.1
    change (equatorObj σ).complex.label ((equatorObj σ).complex.support y.1) = _ ↔
      (equatorObj σ).complex.support y.1 ⊆ _ ∨ (equatorObj σ).complex.support y.1 ⊆ _ ∨
        (equatorObj σ).complex.support y.1 ⊆ _
    generalize (equatorObj σ).complex.support y.1 = s at hy
    rw [label_equator]
    constructor
    · intro h
      split_ifs at h with h₀ h₃ h₄
      · exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])
      · exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])
      · exact (by decide : ∀ s ∈ (range 5).powerset, ¬ range 3 ⊆ s → 3 ∉ s → 4 ∉ s →
          s ⊆ {0, 1} ∨ s ⊆ {1, 2} ∨ s ⊆ {0, 2}) s (mem_powerset.2 h₀.2.1) h₀.2.2.1 h₃ h₄
    · intro h
      have h' : s ⊆ range 5 ∧ ¬ range 3 ⊆ s ∧ ¬ {3, 4} ⊆ s ∧ 3 ∉ s ∧ 4 ∉ s := by
        have key : ∀ t ∈ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset ℕ)), ∀ s ∈ t.powerset,
          s ⊆ range 5 ∧ ¬ range 3 ⊆ s ∧ ¬ {3, 4} ⊆ s ∧ 3 ∉ s ∧ 4 ∉ s := by decide
        rcases h with h | h | h
        all_goals exact key _ (by decide) s (mem_powerset.2 h)
      rw [if_pos ⟨hy, h'.1, h'.2.1, h'.2.2.1⟩, if_neg h'.2.2.2.1, if_neg h'.2.2.2.2]
      rfl
  have hf {s : Finset ℕ} (h : s.Nonempty ∧ s ⊆ range 5 ∧ ¬ range 3 ⊆ s ∧ ¬ {3, 4} ⊆ s) :
      s ∈ (equatorObj σ).complex.faces :=
    mem_faces.2 (by rw [label_equator, if_pos h]; rfl)
  have hv (v : ℕ) (hv : v < 3) : ∃ y : (equatorObj σ).complex.Space, ∀ s, v ∈ s → y ∈ C s := by
    obtain ⟨y, hy⟩ := exists_support_eq (hf (s := {v}) (by
      interval_cases v <;> decide))
    exact ⟨y, fun s hs => hy.subset.trans (singleton_subset_iff.2 hs)⟩
  obtain ⟨y₁, h₁⟩ := hv 1 (by decide)
  obtain ⟨y₂, h₂⟩ := hv 2 (by decide)
  rw [h]
  exact (isPreconnected_simplex (hf (by decide))).union y₁ (h₁ _ (by decide))
    (.inl (h₁ _ (by decide))) ((isPreconnected_simplex (hf (by decide))).union y₂
      (h₂ _ (by decide)) (h₂ _ (by decide)) (isPreconnected_simplex (hf (by decide))))

/-- On the boundary of a ball around a point of a surface this surface is connected. -/
theorem isPreconnected_of_isStratumBall {S : DefectObj (eulerRTData k)}
    {B : DefectBordism (DefectObj.empty (eulerRTData k)) S} (hB : IsStratumBall B ⟨2, σ⟩) :
    IsPreconnected {y : S.complex.Space | S.complex.labelAt y = some ⟨2, σ⟩} :=
  let ⟨e⟩ := nonempty_iso_equator hB
  EulerRT.isPreconnected_labelAt_of_iso e isPreconnected_equator

end EulerExamples

end FurtherTheory
