/-
Banded trees in the plane, as examples of graphs in genus zero.
-/
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.Skein.LadderGraph
import Canon.Lemmas.Surface.Disc
import Canon.Skein.StripGraph
import Canon.Topology.DeformationRetract
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Banded trees in the plane

* `FurtherTheorems.GraphLikeBasis.path n`: a straight chain of `n` edges; for `n = 0` a single
  vertex.
* `FurtherTheorems.GraphLikeBasis.tripod`: one trivalent vertex with three edges to univalent ones.
* `FurtherTheorems.GraphLikeBasis.isDeformationRetract_path`,
  `FurtherTheorems.GraphLikeBasis.isDeformationRetract_tripod`: the plane, an open disc, retracts by
  deformation onto them.
* `FurtherTheorems.GraphLikeBasis.not_contractibleSpace_of_sphere_subset`: a plane set with a hole is
  not contractible.
-/

open scoped Manifold ContDiff
open Set Skein Skein.LadderGraph

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- The plane is an open disc without holes. -/
theorem nonempty_homeomorph_plane :
    Nonempty (EuclideanSpace ℝ (Fin 2) ≃ₜ interior (Manifold3.discWithHoles 0)) := by
  rw [Manifold3.discWithHoles_zero, interior_closedBall _ one_ne_zero]
  exact ⟨Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.trans Homeomorph.unitBall⟩

/-- A real vector space retracts by deformation, along the rays, onto the set where a continuous
positively homogeneous function is at most `1`. -/
theorem isDeformationRetract_le_one {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] {f : E → ℝ} (hf : Continuous f)
    (h : ∀ t, 0 ≤ t → ∀ x, f (t • x) = t * f x) :
    Topology.IsDeformationRetract {x | f x ≤ 1} := by
  have h1 : ∀ x, 0 < max 1 (f x) := fun x => lt_max_of_lt_left one_pos
  have hc : Continuous fun x => (max 1 (f x))⁻¹ :=
    (continuous_const.max hf).inv₀ fun x => (h1 x).ne'
  refine ⟨⟨fun x => (max 1 (f x))⁻¹ • x, hc.smul continuous_id⟩, fun x => ?_, ⟨
    { toFun := fun p => (1 - (p.1 : ℝ) + p.1 * (max 1 (f p.2))⁻¹) • p.2
      continuous_toFun := by
        have := hc.comp (continuous_snd (X := unitInterval) (Y := E))
        fun_prop
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp
      prop' := fun t x hx => by simp [max_eq_left (show f x ≤ 1 from hx)] }⟩⟩
  show f ((max 1 (f x))⁻¹ • x) ≤ 1
  rw [h _ (inv_nonneg.2 (h1 x).le), inv_mul_le_one₀ (h1 x)]
  exact le_max_right _ _

/-- A set in the plane that contains a circle but not its centre is not contractible. -/
theorem not_contractibleSpace_of_sphere_subset {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (hρ : 0 < ρ) (hS : Metric.sphere p ρ ⊆ S)
    (hp : p ∉ S) : ¬ ContractibleSpace S := by
  intro hc
  let φ := Complex.orthonormalBasisOneI.repr
  let γ : C(Circle, S) := ⟨fun z => ⟨p + ρ • φ z,
    hS (by simp [norm_smul, abs_of_pos hρ, Circle.norm_coe])⟩, by fun_prop⟩
  let f : C(S, ℂ) := ⟨fun x => φ.symm x, by fun_prop⟩
  refine Circle.not_nullhomotopic_of_comp_eq_id γ (Surface.Disc.directionFrom (φ.symm p) f
    fun x h => hp (φ.symm.injective h ▸ x.2)) (fun z => Circle.ext ?_)
    ((id_nullhomotopic S).comp_left γ)
  rw [Surface.Disc.coe_directionFrom]
  change (φ.symm (p + ρ • φ z) - _) / (‖φ.symm (p + ρ • φ z) - _‖ : ℂ) = _
  rw [← map_sub, add_sub_cancel_left, map_smul, φ.symm_apply_apply]
  simp [abs_of_pos hρ, hρ.ne', Circle.norm_coe]

/-- The straight strip from the point `p` with the length `u` and the half width `v`. -/
def band (p u v : EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  p + (q.1 • u + q.2 • v)

/-- Straight strips are smooth. -/
theorem contMDiffOn_band (p u v : EuclideanSpace ℝ (Fin 2)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (band p u v) (Icc 0 1 ×ˢ Icc (-1) 1) :=
  (show ContDiff ℝ ∞ (band p u v) by unfold band; fun_prop).contMDiff.contMDiffOn

/-- Straight strips are immersed. -/
theorem mfderivWithin_band_injective (p : EuclideanSpace ℝ (Fin 2)) {u v : EuclideanSpace ℝ (Fin 2)}
    (huv : u 0 * v 1 ≠ u 1 * v 0) :
    ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (band p u v) (Icc 0 1 ×ˢ Icc (-1) 1) q) := by
  intro q hq
  have hd : HasFDerivWithinAt (band p u v) ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v) (Icc 0 1 ×ˢ Icc (-1) 1) q :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v).hasFDerivAt.const_add _).hasFDerivWithinAt
  rw [mfderivWithin_eq_fderivWithin,
    hd.fderivWithin ((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num)) q hq)]
  refine (injective_iff_map_eq_zero _).2 fun (a : ℝ × ℝ) ha => ?_
  have h : a.1 • u + a.2 • v = 0 := ha
  have h0 : a.1 * u 0 + a.2 * v 0 = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  have h1 : a.1 * u 1 + a.2 * v 1 = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
  have h2 : a.1 * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * h0 - v 0 * h1
  have h3 : a.2 * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination u 0 * h1 - u 1 * h0
  exact Prod.ext ((mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 huv))
    ((mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 huv))

/-- A straight chain of `n` edges, with `n + 1` vertices; for `n = 0` a single vertex. -/
def path (n : ℕ) : StripGraph (EuclideanSpace ℝ (Fin 2)) (n + 1) n where
  ends e b := if b then e.succ else e.castSucc
  disc v := box (4 * v - 1) (4 * v + 1) (-1) 1
  strip e := band !₂[4 * e + 1, 0] !₂[2, 0] !₂[0, 1]
  valence_le v := by
    refine (Finset.card_le_card_of_injOn (t := Finset.univ) Prod.snd
      (fun _ _ => Finset.mem_univ _) ?_).trans (by decide : _ ≤ 3)
    rintro ⟨e, b⟩ he ⟨e', b'⟩ he' (rfl : b = b')
    have h := (Finset.mem_filter.1 he).2.trans (Finset.mem_filter.1 he').2.symm
    cases b
    · exact congrArg (·, _) (Fin.castSucc_injective _ h)
    · exact congrArg (·, _) (Fin.succ_injective _ h)
  disc_homeomorph v := box_homeomorph (by linarith) (by norm_num)
  disjoint_disc v w h := by
    rw [Set.disjoint_left]
    rintro x ⟨⟨hv, hv'⟩, -⟩ ⟨⟨hw, hw'⟩, -⟩
    have h1 : (v : ℝ) < w + 1 := by linarith
    have h2 : (w : ℝ) < v + 1 := by linarith
    exact h (Fin.ext (le_antisymm (Nat.lt_succ_iff.1 (by exact_mod_cast h1))
      (Nat.lt_succ_iff.1 (by exact_mod_cast h2))))
  contMDiffOn_strip e := contMDiffOn_band _ _ _
  mfderivWithin_strip_injective e := mfderivWithin_band_injective _ (by simp)
  strip_injective e e' q hq q' hq' h := by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
    simp [band] at h0 h1
    obtain ⟨⟨ha, hb⟩, -⟩ := hq
    obtain ⟨⟨ha', hb'⟩, -⟩ := hq'
    have h2 : (e : ℝ) < e' + 1 := by linarith
    have h3 : (e' : ℝ) < e + 1 := by linarith
    have he : (e : ℕ) = e' := le_antisymm (Nat.lt_succ_iff.1 (by exact_mod_cast h2))
      (Nat.lt_succ_iff.1 (by exact_mod_cast h3))
    rw [he] at h0
    exact ⟨Fin.ext he, Prod.ext (by linarith) h1⟩
  strip_inter_disc e v := by
    ext x
    constructor
    · rintro ⟨⟨q, ⟨⟨ha, hb⟩, hq⟩, rfl⟩, ⟨hv, hv'⟩, -⟩
      simp [band] at hv hv'
      have h1 : (e : ℝ) < v + 1 := by linarith
      have h2 : (v : ℝ) < e + 2 := by linarith
      have h3 : (e : ℕ) < v + 1 := by exact_mod_cast h1
      have h4 : (v : ℕ) < e + 2 := by exact_mod_cast h2
      obtain h | h : (v : ℕ) = e ∨ (v : ℕ) = e + 1 := by omega
      · refine ⟨false, Fin.ext h.symm, q.2, hq, congrArg _ (Prod.ext ?_ rfl)⟩
        rw [h] at hv'
        exact le_antisymm ha (by simp; linarith)
      · refine ⟨true, Fin.ext h.symm, q.2, hq, congrArg _ (Prod.ext ?_ rfl)⟩
        rw [h] at hv
        push_cast at hv
        exact le_antisymm (by simp; linarith) hb
    · rintro ⟨b, rfl, s, hs, rfl⟩
      refine ⟨mem_image_of_mem _ ⟨by cases b <;> simp, hs⟩, ?_⟩
      obtain ⟨hs, hs'⟩ := hs
      cases b <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [band, hs, hs'] <;> linarith

/-- The plane retracts by deformation onto a straight chain. -/
theorem isDeformationRetract_path (n : ℕ) : Topology.IsDeformationRetract (path n).support := by
  have hn : (0 : ℝ) < 4 * n + 1 := by positivity
  have h : (path n).support = {x : EuclideanSpace ℝ (Fin 2) |
      max |x 1| (max (x 0 / (4 * n + 1)) (-x 0)) ≤ 1} := by
    ext x
    simp only [StripGraph.support, path, mem_union, mem_iUnion, mem_ofPred_eq, max_le_iff, abs_le,
      div_le_one hn]
    constructor
    · rintro (⟨v, ⟨hv, hv'⟩, h1⟩ | ⟨e, q, ⟨⟨ha, hb⟩, hq⟩, rfl⟩)
      · have : (v : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 v.2
        exact ⟨h1, by linarith, by linarith [(v : ℕ).cast_nonneg (α := ℝ)]⟩
      · have : (e : ℝ) + 1 ≤ n := by exact_mod_cast e.2
        refine ⟨by simpa [band] using hq, ?_, ?_⟩ <;> simp [band] <;> linarith
    · rintro ⟨h1, h2, h3⟩
      have hv := Nat.floor_le (show 0 ≤ (x 0 + 1) / 4 by linarith)
      have hv' := Nat.lt_floor_add_one ((x 0 + 1) / 4)
      set v := ⌊(x 0 + 1) / 4⌋₊
      have hvn : (v : ℝ) < n + 1 := by linarith
      have hvn : v < n + 1 := by exact_mod_cast hvn
      by_cases hx : x 0 ≤ 4 * v + 1
      · exact Or.inl ⟨⟨v, hvn⟩, ⟨by simp; linarith, hx⟩, h1⟩
      · have hlt : (v : ℝ) < n := by linarith
        refine Or.inr ⟨⟨v, by exact_mod_cast hlt⟩, ((x 0 - (4 * v + 1)) / 2, x 1),
          ⟨⟨by simp; linarith, by simp; linarith⟩, h1⟩, ?_⟩
        ext i
        fin_cases i <;> simp [band]
  rw [h]
  refine isDeformationRetract_le_one (by fun_prop) fun t ht x => ?_
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht, mul_div_assoc,
    ← mul_neg, mul_max_of_nonneg _ _ ht]

/-- One trivalent vertex, at the origin, with three edges, to the right, to the left and upwards,
to univalent vertices. -/
def tripod : StripGraph (EuclideanSpace ℝ (Fin 2)) 4 3 where
  ends e b := if b then e.succ else 0
  disc := ![box (-2) 2 (-2) 2, box 4 6 (-1) 1, box (-6) (-4) (-1) 1, box (-1) 1 4 6]
  strip := ![band !₂[2, 0] !₂[2, 0] !₂[0, 1], band !₂[-2, 0] !₂[-2, 0] !₂[0, 1],
    band !₂[0, 2] !₂[0, 2] !₂[1, 0]]
  valence_le := by decide
  disc_homeomorph v := by fin_cases v <;> exact box_homeomorph (by norm_num) (by norm_num)
  disjoint_disc v w h := by
    rw [Set.disjoint_left]
    rintro x hv hw
    fin_cases v <;> fin_cases w <;> simp [box] at h hv hw <;> linarith
  contMDiffOn_strip e := by fin_cases e <;> exact contMDiffOn_band _ _ _
  mfderivWithin_strip_injective e := by
    fin_cases e <;> exact mfderivWithin_band_injective _ (by simp)
  strip_injective e e' q hq q' hq' h := by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
    obtain ⟨⟨ha, hb⟩, hc, hd⟩ := hq
    obtain ⟨⟨ha', hb'⟩, hc', hd'⟩ := hq'
    fin_cases e <;> fin_cases e' <;> simp [band] at h0 h1 <;>
      first
        | exact ⟨rfl, Prod.ext (by linarith) (by linarith)⟩
        | linarith
  strip_inter_disc e v := by
    ext x
    constructor
    · rintro ⟨⟨q, ⟨⟨ha, hb⟩, hc, hd⟩, rfl⟩, hv⟩
      fin_cases e <;> fin_cases v <;> simp [band, box] at hv <;>
        first
          | linarith
          | exact ⟨false, rfl, q.2, ⟨hc, hd⟩, congrArg _ (Prod.ext (by simp; linarith) rfl)⟩
          | exact ⟨true, rfl, q.2, ⟨hc, hd⟩, congrArg _ (Prod.ext (by simp; linarith) rfl)⟩
    · rintro ⟨b, rfl, s, hs, rfl⟩
      refine ⟨mem_image_of_mem _ ⟨by cases b <;> simp, hs⟩, ?_⟩
      obtain ⟨hs, hs'⟩ := hs
      fin_cases e <;> cases b <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [band] <;> linarith

/-- The plane retracts by deformation onto the tripod. -/
theorem isDeformationRetract_tripod : Topology.IsDeformationRetract tripod.support := by
  have h : tripod.support = {x : EuclideanSpace ℝ (Fin 2) |
      min (max (|x 0| / 2) (|x 1| / 2)) (min (max (|x 0| / 6) |x 1|)
        (max |x 0| (max (x 1 / 6) (-x 1)))) ≤ 1} := by
    ext x
    simp only [StripGraph.support, mem_union, mem_iUnion, mem_ofPred_eq, min_le_iff,
      div_le_one (two_pos (α := ℝ)), max_le_iff, div_le_one (show (0 : ℝ) < 6 by norm_num), abs_le]
    constructor
    · rintro (⟨v, hv⟩ | ⟨e, q, ⟨⟨ha, hb⟩, hc, hd⟩, rfl⟩)
      · fin_cases v <;> simp [tripod, box] at hv <;> obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hv
        · exact Or.inl ⟨⟨h1, h2⟩, h3, h4⟩
        · exact Or.inr (Or.inl ⟨⟨by linarith, h2⟩, h3, h4⟩)
        · exact Or.inr (Or.inl ⟨⟨h1, by linarith⟩, h3, h4⟩)
        · exact Or.inr (Or.inr ⟨⟨h1, h2⟩, h4, by linarith⟩)
      · fin_cases e <;> simp [tripod, band]
        · exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, hc, hd⟩)
        · exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, hc, hd⟩)
        · exact Or.inr (Or.inr ⟨⟨hc, hd⟩, by linarith, by linarith⟩)
    · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h4, h3⟩)
      · exact Or.inl ⟨0, ⟨h1, h2⟩, h3, h4⟩
      · rcases le_total (x 0) (-4) with ha | ha
        · exact Or.inl ⟨2, ⟨h1, ha⟩, h3, h4⟩
        rcases le_total (x 0) (-2) with hb | hb
        · refine Or.inr ⟨1, (-(x 0 + 2) / 2, x 1), ⟨⟨?_, ?_⟩, h3, h4⟩, ?_⟩
          · simp; linarith
          · simp; linarith
          · ext i; fin_cases i <;> simp [tripod, band]
        rcases le_total (x 0) 2 with hc | hc
        · exact Or.inl ⟨0, ⟨hb, hc⟩, by linarith, by linarith⟩
        rcases le_total (x 0) 4 with hd | hd
        · refine Or.inr ⟨0, ((x 0 - 2) / 2, x 1), ⟨⟨?_, ?_⟩, h3, h4⟩, ?_⟩
          · simp; linarith
          · simp; linarith
          · ext i; fin_cases i <;> simp [tripod, band]
        · exact Or.inl ⟨1, ⟨hd, h2⟩, h3, h4⟩
      · rcases le_total (x 1) 2 with ha | ha
        · exact Or.inl ⟨0, ⟨by linarith, by linarith⟩, by linarith, ha⟩
        rcases le_total (x 1) 4 with hb | hb
        · refine Or.inr ⟨2, ((x 1 - 2) / 2, x 0), ⟨⟨?_, ?_⟩, h1, h2⟩, ?_⟩
          · simp; linarith
          · simp; linarith
          · ext i; fin_cases i <;> simp [tripod, band]
        · exact Or.inl ⟨3, ⟨h1, h2⟩, hb, h4⟩
  rw [h]
  refine isDeformationRetract_le_one (by fun_prop) fun t ht x => ?_
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht, mul_div_assoc,
    ← mul_neg, mul_max_of_nonneg _ _ ht, mul_min_of_nonneg _ _ ht]

end FurtherTheorems.GraphLikeBasis
