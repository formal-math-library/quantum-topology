/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.FurtherTheory.DefectTQFT.ChiralTorus
import Canon.Lemmas.FurtherTheory.GraphHQFT.Columns
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfInputs
import Canon.Lemmas.HQFT.StateSum.Renumber
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.SpaceSphere
import Canon.FurtherTheorems.GraphHQFT.Plexus

/-!
# A plexus in the torus

In the torus `ℝ³ / ℤ³` two coupons are joined by an arc. The skeleton is dual to the triangulation
by 27 cubes, each of them cut into six tetrahedra.
-/

open Set
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT.TorusPlexus

open TorusCobordism Manifold.FlatTorus
open RibbonGraphB (level)
open FieldTheoryResults.SurgeryHQFT (box IsBoxEmbedding toSpace preservesAt_toSpace)

/-! ### The graph -/

/-- Space wound around the torus. -/
def wind (p : ℝ × ℝ × ℝ) : Torus :=
  Manifold.OverHalfSpace.diffeomorph 3 (Manifold.FlatTorus 3) ∞ (proj (toSpace p))

theorem contMDiff_wind : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ wind :=
  (Manifold.OverHalfSpace.diffeomorph 3 (Manifold.FlatTorus 3) ∞).contMDiff.comp
    ((contMDiff_proj ∞).comp toSpace.contDiff.contMDiff)

theorem preservesAt_wind (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      TorusCobordism.orientation wind p :=
  (Manifold.ModelChange.preserves_equiv _ _ (Manifold.FlatTorus.orientation 3) _).comp
    ((preserves_proj 3 _).comp (preservesAt_toSpace p)
      ((contMDiff_proj ∞).mdifferentiable (by simp) _)
      toSpace.differentiableAt.mdifferentiableAt)
    ((Manifold.OverHalfSpace.diffeomorph 3 (Manifold.FlatTorus 3) ∞).mdifferentiable (by simp) _)
    (((contMDiff_proj ∞).comp toSpace.contDiff.contMDiff).mdifferentiable (by simp) p)

/-- Points of space with the same image differ by integers. -/
theorem wind_eq_wind_iff {p q : ℝ × ℝ × ℝ} : wind p = wind q ↔
    (∃ n : ℤ, q.1 - p.1 = n) ∧ (∃ n : ℤ, q.2.1 - p.2.1 = n) ∧ ∃ n : ℤ, q.2.2 - p.2.2 = n := by
  rw [wind, wind, EmbeddingLike.apply_eq_iff_eq, proj_eq_proj_iff, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  rfl

/-- The place of a box around the graph. -/
def place (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-1 / 12 + 5 / 6 * p.2.1, 1 / 24 + -1 / 12 * p.1, 1 / 6 + 1 / 6 * p.2.2)

theorem contDiff_place : ContDiff ℝ ∞ place :=
  ContDiff.prodMk (by fun_prop) (ContDiff.prodMk (by fun_prop) (by fun_prop))

theorem det_fderiv_place (p : ℝ × ℝ × ℝ) : 0 < (fderiv ℝ place p).det := by
  let y := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h : HasFDerivAt place _ p := ((y.hasFDerivAt.const_mul (5 / 6)).const_add (-1 / 12)).prodMk
    (((hasFDerivAt_fst.const_mul (-1 / 12)).const_add (1 / 24)).prodMk
      ((z.hasFDerivAt.const_mul (1 / 6)).const_add (1 / 6)))
  rw [h.fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord),
    Matrix.det_fin_three]
  simp [y, z, LinearMap.toMatrix_apply, RibbonGraphB.spaceCoord]
  norm_num

/-- The box around the graph. -/
def column : ℝ × ℝ × ℝ → Torus :=
  wind ∘ place

/-- The neighbourhood of the box on which its embedding is used. -/
def around : Set (ℝ × ℝ × ℝ) :=
  Ioo (-4) 5 ×ˢ Ioo (-1 / 20) (21 / 20) ×ˢ Ioo (-2) 2

theorem box_subset_around : box ⊆ around :=
  prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num))
    (prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num))
      (Icc_subset_Ioo (by norm_num) (by norm_num)))

theorem injOn_column : InjOn column around := by
  intro p hp q hq h
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩, m, hm⟩ := wind_eq_wind_iff.1 h
  obtain ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩, h₄, h₅⟩ := hp
  obtain ⟨⟨h₀', h₁'⟩, ⟨h₂', h₃'⟩, h₄', h₅'⟩ := hq
  simp only [place] at hk hl hm
  have key : ∀ n : ℤ, (-1 : ℝ) < n → (n : ℝ) < 1 → n = 0 := fun n h h' => by
    have : -1 < n := by exact_mod_cast h
    have : n < 1 := by exact_mod_cast h'
    omega
  rw [key k (by linarith) (by linarith), Int.cast_zero] at hk
  rw [key l (by linarith) (by linarith), Int.cast_zero] at hl
  rw [key m (by linarith) (by linarith), Int.cast_zero] at hm
  exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))

variable {X : Type v'} [TopologicalSpace X] (x : X)

theorem isThick_column : IsThick (xCobordism x).toCobordism ∅ column := by
  refine .of_isBoxEmbedding ⟨around, isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo), box_subset_around,
    (contMDiff_wind.comp contDiff_place.contMDiff).contMDiffOn, injOn_column, fun _ _ => ?_,
    fun p _ => ?_⟩
  · exact (BoundarylessManifold.isInteriorPoint : (𝓡∂ 3).IsInteriorPoint (M := Torus) _)
  · change Manifold.Orientation.PreservesAt _
      (DefectTQFT.SphereCobordism.ofOrientation TorusCobordism.orientation).toOrientation _ p
    rw [DefectTQFT.SphereCobordism.toOrientation_ofOrientation]
    exact (preservesAt_wind _).comp
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_place p))
      (contMDiff_wind.mdifferentiable (by simp) _)
      (contDiff_place.contMDiff.mdifferentiable (by simp) p)

theorem mapsTo_part {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hcd : c + d ≤ 1) : MapsTo (subBox a b c d) box box := fun p hp => by
  obtain ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩, hz⟩ := hp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hz⟩ <;> simp only [subBox] <;> nlinarith

theorem mapsTo_arc : MapsTo (subBox (1 / 3) (1 / 3) (1 / 5) (3 / 5)) box box := by
  apply mapsTo_part <;> norm_num

/-- The heights of the coupons. -/
def bottom (c : Fin 2) : ℝ :=
  ![0, 4 / 5] c

theorem mapsTo_coupon (c : Fin 2) : MapsTo (subBox 0 1 (bottom c) (1 / 5)) box box := by
  fin_cases c <;> apply mapsTo_part <;> norm_num [bottom]

theorem isThick_part {a b c d : ℝ} (h : MapsTo (subBox a b c d) box box) (hbd : 0 < b * d) :
    IsThick (xCobordism x).toCobordism ∅ (column ∘ subBox a b c d) :=
  (isThick_column x).comp_subBox hbd h isOpen_univ (subset_univ _) fun p _ =>
    ⟨⟨fun h => h.elim, fun h => h.elim⟩, by simp⟩

/-- Parts of the box meet only where their heights agree. -/
theorem height_eq {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : MapsTo f box box) (hg : MapsTo g box box)
    {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box) (e : column (f p) = column (g q)) :
    (f p).2.1 = (g q).2.1 :=
  congrArg (fun r : ℝ × ℝ × ℝ => r.2.1)
    (injOn_column (box_subset_around (hf hp)) (box_subset_around (hg hq)) e)

/-- Two coupons joined by an arc. -/
def graph : RibbonGraph (xCobordism x).toCobordism where
  arcs := 1
  coupons := 2
  legs
    | 0, true => [(0, false)]
    | 1, false => [(0, true)]
    | _, _ => []
  arc _ := column ∘ subBox (1 / 3) (1 / 3) (1 / 5) (3 / 5)
  coupon c := column ∘ subBox 0 1 (bottom c) (1 / 5)
  isThick_arc r := by
    convert isThick_part x mapsTo_arc (by norm_num)
    refine eq_empty_of_forall_notMem fun e he => ?_
    cases e
    · exact he 0 true (by simp [Subsingleton.elim r 0])
    · exact he 1 false (by simp [Subsingleton.elim r 0])
  isThick_coupon c := isThick_part x (mapsTo_coupon c) (by norm_num)
  arc_eq_coupon c top i := by
    refine ⟨1, one_pos, fun s _ z _ t _ => congrArg column ?_⟩
    fin_cases c <;> cases top
    · exact i.elim0
    · obtain rfl := Fin.fin_one_eq_zero i
      simp [subBox, bottom, joint, level, FieldTheoryResults.SurgeryHQFT.portPlace]
      constructor <;> ring
    · obtain rfl := Fin.fin_one_eq_zero i
      simp [subBox, bottom, joint, level, FieldTheoryResults.SurgeryHQFT.portPlace]
      constructor <;> ring
    · exact i.elim0
  coupon_disjoint c c' h := by
    refine disjoint_left.2 fun _ ⟨p, hp, e⟩ ⟨q, hq, e'⟩ => ?_
    have := height_eq (mapsTo_coupon c) (mapsTo_coupon c') hp hq (e.trans e'.symm)
    obtain ⟨-, ⟨h₀, h₁⟩, -⟩ := hp
    obtain ⟨-, ⟨h₂, h₃⟩, -⟩ := hq
    fin_cases c <;> fin_cases c' <;> norm_num [bottom, subBox] at this h <;> linarith
  arc_disjoint r r' h := absurd (Subsingleton.elim r r') h
  arc_coupon r c p hp q hq e := by
    have := height_eq mapsTo_arc (mapsTo_coupon c) hp hq e
    obtain ⟨-, ⟨h₀, h₁⟩, -⟩ := hp
    obtain ⟨-, ⟨h₂, h₃⟩, -⟩ := hq
    fin_cases c
    · refine ⟨false, true, by simp [Subsingleton.elim r 0], ?_⟩
      norm_num [bottom, level, subBox] at this ⊢
      linarith
    · refine ⟨true, false, by simp [Subsingleton.elim r 0], ?_⟩
      norm_num [bottom, level, subBox] at this ⊢
      linarith
  end_notMem r e h := by
    cases e
    · exact absurd (by simp [Subsingleton.elim r 0]) (h 0 true)
    · exact absurd (by simp [Subsingleton.elim r 0]) (h 1 false)

end FurtherTheory.GraphHQFT.TorusPlexus
