/-
Surgery on a part of a 3-manifold and on the whole.
-/
import Canon.Lemmas.FurtherTheory.NullMove.Comparison
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Surgery through an embedding

Let a 3-manifold less a closed set be embedded in another one.  The result of a surgery along solid
tori off the set, less the image of the set, is then embedded in the result of the surgery along
their images.

## Main results

* `InstantonKnot.exists_surgeryEmbedding`: that embedding.
-/

open scoped Manifold ContDiff Topology
open Set Clasper FurtherTheory.NullMove

namespace FurtherProofs.InstantonKnot

variable {M N Y Z : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {ι : Type*} {o : Manifold.Orientation (𝓡 3) M}
  {oN : Manifold.Orientation (𝓡 3) N} {oY : Manifold.Orientation (𝓡 3) Y}
  {oZ : Manifold.Orientation (𝓡 3) Z} {κ : ι → ℝ × ℂ → M} {g : M → N} {μ : ι → ℝ × ℂ → N}
  {f : Y → Z} {ν : ι → ℝ × ℂ → Z}

/-- **Surgery goes through an embedding.**  The surgery on `M` along `κ`, less the image of a
compact set `S`, is embedded in the surgery on `Y` along the image of `κ`, if `M` less `S` is
embedded in `Y`. -/
theorem exists_surgeryEmbedding [T2Space M] [T2Space N] [T2Space Y]
    (h : IsFramedSurgery o κ oN g μ) {S : Set M} (hS : IsCompact S) {incl : M → Y}
    (hinj : InjOn incl Sᶜ)
    (hincl : ∀ x ∉ S, ContMDiffAt (𝓡 3) (𝓡 3) ∞ incl x) (hor : ∀ x ∉ S, o.PreservesAt oY incl x)
    (hκ : ∀ x, ∀ q : ℝ × ℂ, ‖q.2‖ ≤ 1 → κ x q ∉ S)
    (h' : IsFramedSurgery oY (fun x q => incl (κ x q)) oZ f ν) :
    ∃ j : N → Z, (∀ p ∉ S, p ∉ GraphClasper.tubeCores κ → j (g p) = f (incl p)) ∧
      (∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, j (μ x q) = ν x q) ∧
      InjOn j (g '' S)ᶜ ∧ (∀ y ∉ g '' S, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j y) ∧
      ∀ y ∉ g '' S, oN.PreservesAt oZ j y := by
  have hcore : ∀ p ∉ S, (incl p ∈ GraphClasper.tubeCores (fun x q => incl (κ x q)) ↔
      p ∈ GraphClasper.tubeCores κ) := fun p hp => by
    simp only [GraphClasper.tubeCores, mem_iUnion, mem_range]
    refine exists_congr fun x => exists_congr fun t => ⟨fun e => ?_, fun e => by rw [e]⟩
    exact hinj (hκ x _ (by simp)) hp e
  have hcoreS : ∀ p ∈ GraphClasper.tubeCores κ, p ∉ S := by
    intro p hp
    obtain ⟨x, t, rfl⟩ := mem_iUnion.1 hp
    exact hκ x _ (by simp)
  -- the point over a point of the surgered manifold
  have hpiece : ∀ x (s : ℝ) {w : ℂ}, w ≠ 0 → ‖w‖ < 1 → ∃ p ∉ S, p ∉ GraphClasper.tubeCores κ ∧
      g p = μ x (s, w) ∧ f (incl p) = ν x (s, w) := fun x s w hw0 hw1 => by
    obtain ⟨hn, hp, e⟩ := apply_tube_of_isFramedSurgery h x s hw0 hw1
    exact ⟨_, hκ x _ (hn.trans_lt hw1).le, hp, e,
      (apply_tube_of_isFramedSurgery h' x s hw0 hw1).2.2⟩
  have key : ∀ y, ∃ z : Z, y ∉ g '' S →
      (∀ p ∉ S, p ∉ GraphClasper.tubeCores κ → g p = y → z = f (incl p)) ∧
      ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, μ x q = y → z = ν x q := by
    intro y
    by_cases hyS : y ∈ g '' S
    · exact ⟨f (incl hyS.choose), fun h => absurd hyS h⟩
    by_cases hy : ∃ p, p ∉ GraphClasper.tubeCores κ ∧ g p = y
    · obtain ⟨p₀, hp₀, rfl⟩ := hy
      have hp₀S : p₀ ∉ S := fun hm => hyS ⟨p₀, hm, rfl⟩
      refine ⟨f (incl p₀), fun _ => ⟨fun p _ hp hpe => by rw [h.2.2.1 hp hp₀ hpe],
        fun x q hq hqe => ?_⟩⟩
      obtain ⟨s, w⟩ := q
      have hw1 : ‖w‖ < 1 := by simpa using hq.2
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact h.2.2.2.2.2.2.2.1 x s ⟨p₀, hp₀, hqe.symm⟩
      obtain ⟨p, -, hp, e1, e2⟩ := hpiece x s hw0 hw1
      rw [← e2, h.2.2.1 hp hp₀ (e1.trans hqe)]
    · rcases mem_or_mem_of_isFramedSurgery h y with hy' | ⟨x₀, q₀, hq₀, rfl⟩
      · exact absurd hy' hy
      · refine ⟨ν x₀ q₀, fun _ => ⟨fun p _ hp hpe => absurd ⟨p, hp, hpe⟩ hy, fun x q hq hqe => ?_⟩⟩
        obtain ⟨rfl, h2, h3⟩ := (h.2.2.2.2.2.2.1 x x₀ q hq q₀ hq₀).1 hqe
        exact ((h'.2.2.2.2.2.2.1 x x q hq q₀ hq₀).2 ⟨rfl, h2, h3⟩).symm
  choose j hj using key
  have hgS : ∀ p ∉ S, p ∉ GraphClasper.tubeCores κ → g p ∉ g '' S := by
    rintro p hp hpc ⟨p', hp', e⟩
    exact hp (h.2.2.1 (fun hc => hcoreS p' hc hp') hpc e ▸ hp')
  have hj1 : ∀ p ∉ S, p ∉ GraphClasper.tubeCores κ → j (g p) = f (incl p) := fun p hp hpc =>
    (hj _ (hgS p hp hpc)).1 p hp hpc rfl
  have hμS : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, μ x q ∉ g '' S := by
    rintro x ⟨s, w⟩ hq ⟨p', hp', e⟩
    have hw1 : ‖w‖ < 1 := by simpa using hq.2
    have hp'c : p' ∉ GraphClasper.tubeCores κ := fun hc => hcoreS p' hc hp'
    rcases eq_or_ne w 0 with rfl | hw0
    · exact h.2.2.2.2.2.2.2.1 x s ⟨p', hp'c, e⟩
    · obtain ⟨p, hp, hpc, e1, -⟩ := hpiece x s hw0 hw1
      exact hp (h.2.2.1 hp'c hpc (e.trans e1.symm) ▸ hp')
  have hj2 : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, j (μ x q) = ν x q :=
    fun x q hq => (hj _ (hμS x q hq)).2 x q hq rfl
  -- it is smooth and preserves orientation
  have hC : IsClosed (GraphClasper.tubeCores κ) := h.1.isCompact_tubeCores.isClosed
  have hlocal : ∀ y ∉ g '' S, ContMDiffAt (𝓡 3) (𝓡 3) ∞ j y ∧ oN.PreservesAt oZ j y := by
    intro y hy
    rcases mem_or_mem_of_isFramedSurgery h y with ⟨p, hp, rfl⟩ | ⟨x, q, hq, rfl⟩
    · have hpS : p ∉ S := fun hm => hy ⟨p, hm, rfl⟩
      have hopen : (GraphClasper.tubeCores κ)ᶜ ∈ 𝓝 p := hC.isOpen_compl.mem_nhds hp
      have hev : ∀ᶠ z in 𝓝 p, j (g z) = (f ∘ incl) z := by
        filter_upwards [hopen, hS.isClosed.isOpen_compl.mem_nhds hpS] with z h1 h2 using hj1 z h2 h1
      have hp' : incl p ∉ GraphClasper.tubeCores fun x q => incl (κ x q) := mt (hcore p hpS).1 hp
      have hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (incl p) :=
        h'.2.1.contMDiffAt (h'.1.isCompact_tubeCores.isClosed.isOpen_compl.mem_nhds hp')
      have hcomp : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (f ∘ incl) p := hf.comp p (hincl p hpS)
      have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ j (g p) :=
        Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (h.2.1.contMDiffAt hopen)
          (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.2.2.2.1 p hp)) hcomp hev
      exact ⟨h1, (h.2.2.2.1 p hp).of_comp_right
        (((h'.2.2.2.1 _ hp').comp (hor p hpS) (hf.mdifferentiableAt (by simp))
          ((hincl p hpS).mdifferentiableAt (by simp))).congr_of_eventuallyEq
            (hev.mono fun z hz => hz.symm))
        (h1.mdifferentiableAt (by simp)) ((h.2.1.contMDiffAt hopen).mdifferentiableAt (by simp))⟩
    · have hopen : (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 ∈ 𝓝 q :=
        (isOpen_univ.prod Metric.isOpen_ball).mem_nhds hq
      have hev : ∀ᶠ z in 𝓝 q, j (μ x z) = ν x z :=
        Filter.eventually_of_mem hopen fun z hz => hj2 x z hz
      have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ j (μ x q) :=
        Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) ((h.2.2.2.2.1 x).contMDiffAt hopen)
          (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.2.2.2.2.2.1 x q hq))
          ((h'.2.2.2.2.1 x).contMDiffAt hopen) hev
      exact ⟨h1, (h.2.2.2.2.2.1 x q hq).of_comp_right
        ((h'.2.2.2.2.2.1 x q hq).congr_of_eventuallyEq (hev.mono fun z hz => hz.symm))
        (h1.mdifferentiableAt (by simp))
        (((h.2.2.2.2.1 x).contMDiffAt hopen).mdifferentiableAt (by simp))⟩
  refine ⟨j, hj1, hj2, ?_, ?_, fun y hy => (hlocal y hy).2⟩
  · -- it is injective
    have hcases : ∀ y ∉ g '' S, (∃ p ∉ S, p ∉ GraphClasper.tubeCores κ ∧ g p = y) ∨
        ∃ x s, μ x (s, 0) = y := fun y hy => by
      rcases mem_or_mem_of_isFramedSurgery h y with ⟨p, hp, rfl⟩ | ⟨x, ⟨s, w⟩, hq, rfl⟩
      · exact Or.inl ⟨p, fun hm => hy ⟨p, hm, rfl⟩, hp, rfl⟩
      · rcases eq_or_ne w 0 with rfl | hw0
        · exact Or.inr ⟨x, s, rfl⟩
        · obtain ⟨p, hp, hpc, e, -⟩ := hpiece x s hw0 (by simpa using hq.2)
          exact Or.inl ⟨p, hp, hpc, e⟩
    have hball : ∀ s : ℝ, (s, (0 : ℂ)) ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 := fun s => by simp
    intro y hy y' hy' e
    rcases hcases y hy with ⟨p, hp, hpc, rfl⟩ | ⟨x, s, rfl⟩ <;>
      rcases hcases y' hy' with ⟨p', hp', hpc', rfl⟩ | ⟨x', s', rfl⟩
    · rw [hj1 p hp hpc, hj1 p' hp' hpc'] at e
      rw [hinj hp hp' (h'.2.2.1 (mt (hcore p hp).1 hpc) (mt (hcore p' hp').1 hpc') e)]
    · rw [hj1 p hp hpc, hj2 x' _ (hball s')] at e
      exact absurd ⟨_, mt (hcore p hp).1 hpc, e⟩ (h'.2.2.2.2.2.2.2.1 x' s')
    · rw [hj1 p' hp' hpc', hj2 x _ (hball s)] at e
      exact absurd ⟨_, mt (hcore p' hp').1 hpc', e.symm⟩ (h'.2.2.2.2.2.2.2.1 x s)
    · rw [hj2 x _ (hball s), hj2 x' _ (hball s')] at e
      exact (h.2.2.2.2.2.2.1 x x' _ (hball s) _ (hball s')).2
        ((h'.2.2.2.2.2.2.1 x x' _ (hball s) _ (hball s')).1 e)
  · intro y hy
    have hclosed : IsClosed (g '' S) := (hS.image_of_continuousOn
      (h.2.1.continuousOn.mono fun p hp hc => hcoreS p hc hp)).isClosed
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.eventually_of_mem (hclosed.isOpen_compl.mem_nhds hy) fun z hz => (hlocal z hz).1)
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hlocal y hy).2)

end FurtherProofs.InstantonKnot
