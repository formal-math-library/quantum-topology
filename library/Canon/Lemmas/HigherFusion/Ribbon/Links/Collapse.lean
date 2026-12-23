import Canon.Lemmas.HigherFusion.Ribbon.Cells.CollapseSlide
import Canon.Lemmas.HigherFusion.Ribbon.Links.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Collapsing the slabs makes framed maps fibre bundles over the walls

A framed map to the stratified space of a cell, followed by the collapse of the slabs around the
walls, rests exactly over the slabs.  So it is a fibre bundle over the walls, and on the way to the
collapse framed maps that are such bundles remain so.

## Main results

* `HigherFusion.Cell.isClean_collapse`: after the collapse framed maps are fibre bundles.
* `HigherFusion.Cell.isClean_thinSlide`: on the way to the collapse they remain fibre bundles.
-/

open CategoryTheory Filter HigherBord Opposite Set Simplicial Topology
open scoped Matrix

noncomputable section

namespace HigherFusion

namespace Region

variable {P : ParameterSpace} {X W : Set P.Space} {f f' : P.Space → Fin 3 → ℝ}
  {F F' : Matrix (Fin 3) (Fin 3) ℝ} {x : P.Space}

/-- On each side of a point a monotone function rests or it rises. -/
theorem exists_sign_eq_of_monotone {c : ℝ → ℝ} (hc : Monotone c) (t₀ : ℝ) :
    ∃ p : SignType → SignType, ∀ᶠ t in 𝓝 t₀,
      SignType.sign (c t - c t₀) = p (SignType.sign (t - t₀)) := by
  have h₁ : ∃ r : SignType, ∀ᶠ t in 𝓝[>] t₀, SignType.sign (c t - c t₀) = r := by
    by_cases h : ∃ t₁ > t₀, c t₁ = c t₀
    · obtain ⟨t₁, ht, h⟩ := h
      refine ⟨0, Filter.mem_of_superset (Ioo_mem_nhdsGT ht) fun t ht => ?_⟩
      exact sign_eq_zero_iff.2 (sub_eq_zero.2 (le_antisymm (h ▸ hc ht.2.le) (hc ht.1.le)))
    · refine ⟨1, Filter.mem_of_superset self_mem_nhdsWithin fun t ht => ?_⟩
      exact sign_eq_one_iff.2 (sub_pos.2 ((hc ht.le).lt_of_ne fun e => h ⟨t, ht, e.symm⟩))
  have h₂ : ∃ l : SignType, ∀ᶠ t in 𝓝[<] t₀, SignType.sign (c t - c t₀) = l := by
    by_cases h : ∃ t₁ < t₀, c t₁ = c t₀
    · obtain ⟨t₁, ht, h⟩ := h
      refine ⟨0, Filter.mem_of_superset (Ioo_mem_nhdsLT ht) fun t ht => ?_⟩
      exact sign_eq_zero_iff.2 (sub_eq_zero.2 (le_antisymm (hc ht.2.le) (h ▸ hc ht.1.le)))
    · refine ⟨-1, Filter.mem_of_superset self_mem_nhdsWithin fun t ht => ?_⟩
      exact sign_eq_neg_one_iff.2 (sub_neg.2 ((hc ht.le).lt_of_ne fun e => h ⟨t, ht, e⟩))
  obtain ⟨r, hr⟩ := h₁
  obtain ⟨l, hl⟩ := h₂
  refine ⟨fun s => if s = 1 then r else if s = -1 then l else 0, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.1 hr, eventually_nhdsWithin_iff.1 hl] with t hr hl
  rcases lt_trichotomy t t₀ with h | rfl | h
  · rw [sign_neg (sub_neg.2 h)]
    exact hl h
  · simp
  · rw [sign_pos (sub_pos.2 h)]
    exact hr h

/-- A monotone function of the height keeps the condition. -/
theorem IsClean.lift (h : IsClean X W f F x) (hf : ContinuousWithinAt (f · 2) X x) {c : ℝ → ℝ}
    (hc : Monotone c) (hx : f' x 2 = c (f x 2)) (hf' : ∀ᶠ y in 𝓝[X] x, f' y 2 = c (f y 2))
    (hF : ∀ v, (F' *ᵥ v) 0 = (F *ᵥ v) 0 ∧ (F' *ᵥ v) 1 = (F *ᵥ v) 1) : IsClean X W f' F' x := by
  obtain ⟨p, hp⟩ := exists_sign_eq_of_monotone hc (f x 2)
  obtain ⟨k, q, hk, H⟩ := h
  refine ⟨k, p ∘ q, ?_, H.imp id fun ⟨hW, k', hk', v, h0, h1, hv⟩ =>
    ⟨hW, k', hk', v, (hF v).1.trans h0, (hF v).2.trans h1, hv⟩⟩
  filter_upwards [hk, hf', hf.eventually hp] with y h1 h2 h3
  rw [h2, hx, h3, h1, Function.comp_apply]

/-- Where a map rests over a wall it satisfies the condition. -/
theorem isClean_of_eventually_eq (h : ∀ᶠ y in 𝓝[X] x, f y 2 = f x 2) : IsClean X W f F x := by
  by_cases hx : x ∈ W
  · exact ⟨fun y => y.1 2 - x.1 2, fun _ => 0, h.mono fun y hy => by rw [hy, sub_self, sign_zero],
      .inl ⟨hx, fun _ => rfl⟩⟩
  obtain ⟨v, hv, h0⟩ := (F.updateRow 2 0).exists_mulVec_eq_zero_iff.2
    (Matrix.det_eq_zero_of_row_eq_zero 2 fun j => by simp)
  have hF : ∀ i ≠ 2, (F *ᵥ v) i = 0 := fun i hi => by
    simpa [Matrix.mulVec, Matrix.updateRow_ne hi] using congrFun h0 i
  let l : (Fin 3 → ℝ) →L[ℝ] ℝ := (dotProductBilin ℝ ℝ v).toContinuousLinearMap
  refine ⟨fun y => l y.1, fun _ => 0, h.mono fun y hy => by rw [hy, sub_self, sign_zero],
    .inr ⟨hx, l, ⟨⟨univ, univ_mem, (l.contDiff.comp contDiff_fst).contDiffOn⟩,
      l.hasFDerivAt.hasFDerivWithinAt⟩, v, hF 0 (by decide), hF 1 (by decide),
        fun h => hv (dotProduct_self_eq_zero.1 h)⟩⟩

end Region

namespace Cell

open Region

open ParameterSpace (simplex line)

variable (J : Cell) {R : Region (simplex J.dim)} (g : Map R J.region)

/-- The height does not decrease on the way to the collapse. -/
theorem monotone_slide (z : ((simplex J.dim).prod line).Point) : Monotone (J.slide · z) :=
  monotone_of_hasDerivAt_nonneg (J.hasDerivAt_slide · z) fun y => J.slideSlope_nonneg y z

variable (β : (Δ[1] : SSet.{0}) _⦋J.dim⦌)

/-- The slide does not change where a map is defined. -/
theorem comp_thinSlide_U : (g.comp (J.thinSlide β)).U = g.U :=
  Set.ext fun _ => and_iff_left_of_imp fun hx => g.isFramedMap.mapsTo _ hx

variable {g} in
/-- The height after the slide. -/
theorem comp_thinSlide_height {x : SpacePoint J.dim} (hx : x ∈ g.U) :
    (g.comp (J.thinSlide β)).ψ x 2 = J.slide (g.ψ x 2) (x.2, clock β x.2) :=
  have h := g.isFramedMap.mapsTo x hx
  (congrFun ((Map.comp_ψ g (J.thinSlide β) ⟨hx, h⟩).trans
    (Map.vertical_ψ J.isVertical_slide (x := (g.ψ x, (x.2, clock β x.2))) h)) 2 :)

variable {g} in
/-- The slide does not change the first two coordinates of the derivative. -/
theorem comp_thinSlide_frame {x : SpacePoint J.dim} (hx : x ∈ g.U) (v : Fin 3 → ℝ) :
    ((g.comp (J.thinSlide β)).frame x 0 *ᵥ v) 0 = (g.frame x 0 *ᵥ v) 0 ∧
      ((g.comp (J.thinSlide β)).frame x 0 *ᵥ v) 1 = (g.frame x 0 *ᵥ v) 1 := by
  have h := g.isFramedMap.mapsTo x hx
  have h' := (Map.comp_frame g (J.thinSlide β) ⟨hx, h⟩ 0).trans (congrArg (· * g.frame x 0)
    (Map.vertical_frame J.isVertical_slide (x := (g.ψ x, (x.2, clock β x.2))) h 0))
  rw [h', ← Matrix.mulVec_mulVec, slopeFrame]
  constructor <;> simp [Matrix.mulVec_diagonal]

/-- **On the way to the collapse of the slabs framed maps that are fibre bundles over the walls
remain so.** -/
theorem isClean_thinSlide {x : SpacePoint J.dim} (hx : x ∈ g.U)
    (h : IsClean {y ∈ g.U | y.2 ∈ ({x.2} : Set _)} R.wall g.ψ (g.frame x 0) x) :
    IsClean {y ∈ (g.comp (J.thinSlide β)).U | y.2 ∈ ({x.2} : Set _)} R.wall
      (g.comp (J.thinSlide β)).ψ ((g.comp (J.thinSlide β)).frame x 0) x := by
  rw [J.comp_thinSlide_U g β]
  refine h.lift ?_ (J.monotone_slide (x.2, clock β x.2)) (J.comp_thinSlide_height β hx)
    (eventually_nhdsWithin_of_forall ?_) (J.comp_thinSlide_frame β hx)
  · exact ((continuous_apply 2).continuousAt.comp_continuousWithinAt
      (g.continuousOn_ψ x hx)).mono fun _ h => h.1
  · rintro ⟨y, s⟩ ⟨hy, rfl⟩
    exact J.comp_thinSlide_height β hy

/-- **After the collapse of the slabs framed maps are fibre bundles over the walls.** -/
theorem isClean_collapse {x : SpacePoint J.dim} (hx : x ∈ g.U) (hβ : clock β x.2 = 1) :
    IsClean {y ∈ (g.comp (J.thinSlide β)).U | y.2 ∈ ({x.2} : Set _)} R.wall
      (g.comp (J.thinSlide β)).ψ ((g.comp (J.thinSlide β)).frame x 0) x := by
  by_cases hw : (g.ψ x, x.2) ∈ J.region.wall
  · obtain ⟨j, hj : g.ψ x 2 = J.middle j x.2⟩ := hw
    have hj' := J.middle_mem j x.2
    have key : ∀ y ∈ Icc ((J.I 2).a j x.2) ((J.I 2).b j x.2),
        J.slide y (x.2, clock β x.2) = J.middle j x.2 := fun y hy => by
      simp [slide, hβ, J.collapse_eq j hy]
    rw [J.comp_thinSlide_U g β]
    refine isClean_of_eventually_eq ?_
    have hc : ContinuousWithinAt (g.ψ · 2) {y ∈ g.U | y.2 ∈ ({x.2} : Set _)} x :=
      ((continuous_apply 2).continuousAt.comp_continuousWithinAt
        (g.continuousOn_ψ x hx)).mono fun _ h => h.1
    have hx2 : g.ψ x 2 ∈ Ioo ((J.I 2).a j x.2) ((J.I 2).b j x.2) := hj ▸ hj'
    filter_upwards [self_mem_nhdsWithin, hc.eventually (isOpen_Ioo.mem_nhds hx2)]
    rintro ⟨y, s⟩ ⟨hy, rfl⟩ h
    rw [J.comp_thinSlide_height β hy, J.comp_thinSlide_height β hx]
    exact (key _ (Ioo_subset_Icc_self h)).trans (key _ (Ioo_subset_Icc_self hx2)).symm
  · exact J.isClean_thinSlide g β hx (g.isFramedMap.isClean_of_det_ne_zero _ hx
      (fun h => hw (g.isFramedMap.cut x hx h).1) fun h => hw (g.isFramedMap.singular x hx h).1)

end Cell

end HigherFusion

end
