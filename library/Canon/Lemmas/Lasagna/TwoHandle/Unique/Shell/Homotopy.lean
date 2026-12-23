/-
Homotopic fields along moving strands.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidDiagram
import Canon.Lemmas.Lasagna.SupportedIsotopy

/-!
# Homotopic fields along moving strands

Two diagrams of the same moving strands, whose vectors of the disc are joined by a homotopy of
vectors without zeros that rests at both ends, are isotopic rel boundary.

## Main results

* `Lasagna.IsBraidPath.isIsotopicRel_of_vectors`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A function that is continuous after composition with a continuous map of a compact set is
continuous on the image. -/
theorem continuousOn_image_of_comp {X Y Z : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] {g : X → Y} {K : Set X}
    (hK : IsCompact K) (hg : ContinuousOn g K) {f : Y → Z} (hf : ContinuousOn (f ∘ g) K) :
    ContinuousOn f (g '' K) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨g '' (K ∩ (f ∘ g) ⁻¹' t), ?_, ?_⟩
  · exact ((hK.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hK.isClosed ht)
      inter_subset_left).image_of_continuousOn (hg.mono inter_subset_left)).isClosed
  · ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨⟨x, ⟨hx, hy⟩, rfl⟩, x, hx, rfl⟩
    · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, h⟩
      exact ⟨hxt, h⟩

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {T : Knot.Tube L} {σ : CablePerm k} {γ : Strand k → ℝ → ℂ}

/-- **Homotopic fields give isotopic diagrams.** -/
theorem IsBraidPath.isIsotopicRel_of_vectors (h : IsBraidPath σ γ)
    {D D' : Diagram (fun _ : Unit => cable T k) (cable T k)} (hb : IsHalfBall (D.ball ()))
    (hb' : IsHalfBall (D'.ball ())) (hc : D.surface.carrier = strandCylinders T γ)
    (hc' : D'.surface.carrier = strandCylinders T γ) (hf : D.surface.frames = sheetFrames T γ)
    (hf' : D'.surface.frames = sheetFrames T γ) (V : ℝ → Strand k → ℝ → ℂ)
    (hV : ∀ a, ContinuousOn (fun p : ℝ × ℝ => V p.1 a p.2) (Icc 0 1 ×ˢ Icc (1 / 2) 1))
    (hV0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a, ∀ r ∈ Icc (1 / 2 : ℝ) 1, V s a r ≠ 0)
    (hVe : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a, V s a (1 / 2) = V 0 a (1 / 2) ∧ V s a 1 = V 0 a 1)
    (hn : D.surface.normal = sheetVectors T γ (V 0) (Icc (1 / 2 : ℝ) 1))
    (hn' : D'.surface.normal = sheetVectors T γ (V 1) (Icc (1 / 2 : ℝ) 1)) :
    D.IsIsotopicRel D' := by
  classical
  let N : ℝ → E4 → E4 := fun s x =>
    if hx : ∃ q : Strand k × ℝ × ℝ, q.2.1 ∈ Icc (1 / 2 : ℝ) 1 ∧ x = strandSheet T γ q.1 q.2 then
      strandSheetField T γ (V s) hx.choose.1 hx.choose.2
    else 0
  have hN : ∀ s (a : Strand k) r (θ : ℝ), r ∈ Icc (1 / 2 : ℝ) 1 →
      N s (strandSheet T γ a (r, θ)) = strandSheetField T γ (V s) a (r, θ) := fun s a r θ hr => by
    have hx : ∃ q : Strand k × ℝ × ℝ, q.2.1 ∈ Icc (1 / 2 : ℝ) 1 ∧
        strandSheet T γ a (r, θ) = strandSheet T γ q.1 q.2 := ⟨(a, r, θ), hr, rfl⟩
    simp only [N, dif_pos hx]
    obtain ⟨hr', he⟩ := hx.choose_spec
    generalize hx.choose = q at hr' he ⊢
    obtain ⟨b, r', θ'⟩ := q
    obtain ⟨rfl, hrr, n, hnq⟩ := strandSheet_eq T γ a
      (show (0 : ℝ) < (r, θ).1 by linarith [hr.1]) (show (0 : ℝ) < (r', θ').1 by linarith [hr'.1])
      (fun hi e => h.eq_of_meet hr hi e) he
    obtain rfl : r = r' := hrr
    obtain rfl : θ' = θ + n * (2 * Real.pi) := hnq
    exact strandSheetField_periodic ..
  have hset : ∀ s, sheetVectors T γ (V s) (Icc (1 / 2 : ℝ) 1) =
      (fun x => (⟨x, N s x⟩ : TangentBundle (𝓡 4) E4)) '' strandCylinders T γ := fun s => by
    ext y
    constructor
    · rintro ⟨a, r, θ, hr, rfl⟩
      exact ⟨_, strandSheet_mem_strandCylinders a hr θ, by simp only [hN s a r θ hr]⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, r, θ, hr, rfl⟩ := mem_strandCylinders_iff.1 hx
      exact ⟨a, r, θ, hr, by simp only [hN s a r θ hr]⟩
  have hball : ∀ i, ∀ p ∈ closedBall (0 : E4) 1, (D.ball i).toFun p = (D'.ball i).toFun p :=
    fun _ p hp => (hb p hp).trans (hb' p hp).symm
  refine D.isIsotopicRel_of_fields D' hball (hc.trans hc'.symm) (hf.trans hf'.symm) N ?_
    (hn.trans (hc ▸ hset 0)) (hn'.trans (hc' ▸ hset 1)) ?_ ?_
  · -- continuity, strand by strand
    let S : Set (ℝ × ℝ) := Icc (1 / 2 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi)
    have hcar : Icc (0 : ℝ) 1 ×ˢ D.surface.carrier =
        ⋃ a : Strand k, Prod.map id (strandSheet T γ a) '' (Icc (0 : ℝ) 1 ×ˢ S) := by
      rw [hc]
      ext ⟨s, x⟩
      simp only [mem_iUnion, mem_prod]
      constructor
      · rintro ⟨hs, hx⟩
        obtain ⟨a, r, θ, hr, rfl⟩ := mem_strandCylinders_iff.1 hx
        refine ⟨a, (s, r, toIcoMod Real.two_pi_pos 0 θ), ⟨hs, hr, ?_⟩, ?_⟩
        · exact Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 θ)
        · refine Prod.ext rfl ?_
          show strandSheet T γ a (r, toIcoMod Real.two_pi_pos 0 θ) = strandSheet T γ a (r, θ)
          rw [show toIcoMod Real.two_pi_pos 0 θ =
            θ + ((-toIcoDiv Real.two_pi_pos 0 θ : ℤ) : ℝ) * (2 * Real.pi) by
              rw [toIcoMod, zsmul_eq_mul]; push_cast; ring, strandSheet_periodic]
      · rintro ⟨a, ⟨s', r, θ⟩, ⟨hs, hr, -⟩, e⟩
        cases e
        exact ⟨hs, strandSheet_mem_strandCylinders a hr θ⟩
    rw [hcar]
    have hcpt : IsCompact (Icc (0 : ℝ) 1 ×ˢ S) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hsh : ∀ a : Strand k, Continuous (Prod.map (id : ℝ → ℝ) (strandSheet T γ a)) := fun a =>
      continuous_id.prodMap (contDiff_strandSheet T a (h.1 a)).continuous
    refine (locallyFinite_of_finite _).continuousOn_iUnion
      (fun a => (hcpt.image (hsh a)).isClosed) fun a => ?_
    refine continuousOn_image_of_comp hcpt (hsh a).continuousOn ?_
    have hcF : ContinuousOn (fun q : ℝ × ℝ × ℝ => strandSheetField T γ (V q.1) a q.2)
        (Icc (0 : ℝ) 1 ×ˢ S) := by
      refine ContinuousOn.smul (f := fun q : ℝ × ℝ × ℝ => q.2.1) (by fun_prop)
        (ContinuousOn.clm_apply ?_ (continuousOn_const.prodMk ?_))
      · exact ((((contDiff_tubeFun T a.1).fderiv_right (m := 0) (by simp)).continuous).comp
          ((continuous_const.mul continuous_snd.snd).prodMk
            ((h.1 a).continuous.comp continuous_snd.fst))).continuousOn
      · exact (hV a).comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
          fun q hq => ⟨hq.1, hq.2.1⟩
    exact hcF.congr fun q hq => hN q.1 a q.2.1 q.2.2 hq.2.1
  · intro s hs q hq
    rw [hf] at hq
    obtain ⟨a, r, θ, u, v, hr, -, rfl⟩ := hq
    show N s (strandSheet T γ a (r, θ)) ∉ _
    rw [hN s a r θ hr]
    intro hmem
    obtain ⟨α, β, he⟩ := Submodule.mem_span_pair.1 hmem
    rw [← map_smul, ← map_smul, ← map_add] at he
    exact strandSheetField_ne T a (h.1 a) (hV0 s hs a r hr) (by simp only; linarith [hr.1]) _
      he.symm
  · intro s hs x hx
    have hxc : x ∈ D.surface.carrier := by
      obtain ⟨S, _, _, _, _, _, -, f, -, -, -, -, -, -, -, hcf, hbf, -, -⟩ :=
        D.surface.exists_parametrization'
      rw [hcf]
      rw [hbf] at hx
      exact image_subset_range _ _ hx
    rw [hc] at hxc
    obtain ⟨a, r, θ, hr, rfl⟩ := mem_strandCylinders_iff.1 hxc
    rw [D.boundary_eq'] at hx
    have hnorm : r = 1 / 2 ∨ r = 1 := by
      have hnr := norm_strandSheet T γ a (show (0 : ℝ) ≤ (r, θ).1 by linarith [hr.1])
      simp only at hnr
      rcases hx with ⟨p, -, hp⟩ | hx
      · right
        rw [← hnr, ← hp]
        exact norm_eq_of_mem_sphere p
      · obtain ⟨i, p, -, e⟩ := mem_iUnion.1 hx
        left
        rw [← hnr, ← e]
        show ‖(D.ball ()).toFun p‖ = _
        rw [hb _ (sphere_subset_closedBall p.2), norm_smul, norm_eq_of_mem_sphere]
        norm_num
    rw [hN s a r θ hr, hN 0 a r θ hr, strandSheetField, strandSheetField]
    rcases hnorm with rfl | rfl
    · rw [(hVe s hs a).1]
    · rw [(hVe s hs a).2]

end Lasagna

end
