/-
Framed curves that are graphs over the height.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Heights

/-!
# Framed curves that are graphs over the height

## Main definitions

* `FurtherTheorems.FramedCurves.graphs`: curves that are graphs over the height.

## Main statements

* `FurtherTheorems.FramedCurves.isFramedAt_graph`: a graph is framed by independent normal vectors.
* `FurtherTheorems.FramedCurves.isFramedAt_graphs`: the same for several disjoint graphs.
-/

open Set Filter Topology HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {k n : ℕ}

theorem deriv_height {γ : ℝ → EuclideanSpace ℝ (Fin (k + 2))} (hγ : ContDiff ℝ ∞ γ)
    (hh : ∀ t, γ t height = t) (t : ℝ) : deriv γ t height = 1 := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (height : Fin (k + 2))).hasFDerivAt.comp_hasDerivAt t
    (hγ.differentiable (by simp) t).hasDerivAt
  exact h1.unique ((hasDerivAt_id t).congr_of_eventuallyEq (.of_forall hh))

/-- A graph over the heights with normal vectors, which does not move. -/
theorem isFramedAt_graph {γ : ℝ → EuclideanSpace ℝ (Fin (k + 2))} (hγ : ContDiff ℝ ∞ γ)
    (hh : ∀ t, γ t height = t) {g : ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
    {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ} (hy : y.1 = γ (y.1 height))
    (hg : ContinuousAt g (y.1 height)) (hl : LinearIndependent ℝ (g (y.1 height)))
    (hn : ∀ j, ⟪g (y.1 height) j, deriv γ (y.1 height)⟫ = 0) :
    IsFramedAt {z : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | z.1 = γ (z.1 height)}
      (fun z => g (z.1 height)) y ∧
    IsTangent {z : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | z.1 = γ (z.1 height)} y
      (deriv γ (y.1 height), 0) := by
  let L : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] Fin (k + 1) → ℝ :=
    .pi fun i : Fin (k + 1) => EuclideanSpace.proj i.castSucc
  have hL : ∀ x i, L x i = x i.castSucc := fun _ _ => rfl
  let H : EuclideanSpace ℝ (Fin (k + 2)) × ℝ →L[ℝ] ℝ :=
    (EuclideanSpace.proj height).comp (.fst ℝ _ ℝ)
  let F : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → ℝ := fun z => L (z.1 - γ (z.1 height))
  have hF : ContDiff ℝ ∞ F := L.contDiff.comp (contDiff_fst.sub (hγ.comp H.contDiff))
  have hd : ∀ e, fderiv ℝ F y e = L (e.1 - e.1 height • deriv γ (y.1 height)) := fun e => by
    have h1 := (hγ.differentiable (by simp) (y.1 height)).hasDerivAt.hasFDerivAt.comp y
      H.hasFDerivAt
    have h2 : fderiv ℝ F y = _ := (L.hasFDerivAt.comp y (hasFDerivAt_fst.sub h1)).fderiv
    rw [h2]
    rfl
  have hd1 := deriv_height hγ hh (y.1 height)
  have hker : ∀ e : EuclideanSpace ℝ (Fin (k + 2)) × ℝ, fderiv ℝ F y e = 0 ↔
      e.1 = e.1 height • deriv γ (y.1 height) := fun e => by
    rw [hd, ← sub_eq_zero (a := e.1)]
    refine ⟨fun h => PiLp.ext fun i => ?_, fun h => by rw [h, map_zero]⟩
    induction i using Fin.lastCases with
    | last => simp [hd1]
    | cast i => exact congrFun h i
  have hloc : IsLocalEquation {z : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | z.1 = γ (z.1 height)} y F :=
    by
    refine ⟨hF, fun α => ⟨(WithLp.toLp 2 (Fin.snoc α 0), 0), ?_⟩, univ, isOpen_univ, trivial, ?_⟩
    · rw [hd]
      funext i
      simp [hL, height]
    · ext z
      refine and_congr_left fun _ => ?_
      change z.1 = γ (z.1 height) ↔ L (z.1 - γ (z.1 height)) = 0
      refine ⟨fun h => by rw [← h, sub_self, map_zero], fun h => PiLp.ext fun i => ?_⟩
      induction i using Fin.lastCases with
      | last => exact (hh _).symm
      | cast i => exact sub_eq_zero.1 (congrFun h i)
  refine ⟨⟨⟨hy, k + 1, F, by simp, hloc, fun _ _ => trivial, fun r _ => ⟨(0, r), ?_, rfl⟩⟩, ?_, hl,
    fun j e he => ?_⟩, hloc.isTangent hy ((hker _).2 ?_)⟩
  · exact (hker _).2 (by simp)
  · exact (hg.comp (f := fun z : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => z.1 height)
      H.continuous.continuousAt).continuousWithinAt
  · have h1 : e = e height • deriv γ (y.1 height) := (hker (e, 0)).1 (he _ _ hloc)
    rw [h1, real_inner_smul_right, hn, mul_zero]
  · simp [hd1]

/-- Curves that are graphs over the height. -/
def graphs (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin (k + 2))) :
    Set (EuclideanSpace ℝ (Fin (k + 2))) :=
  {x | ∃ i, x = γ i (x height)}

open Classical in
/-- The vectors at the points of graphs. -/
def graphsFrame (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin (k + 2)))
    (g : Fin n → ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)))
    (x : EuclideanSpace ℝ (Fin (k + 2))) : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) :=
  if h : ∃ i, x = γ i (x height) then g h.choose (x height) else 0

variable {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin (k + 2))}
  {g : Fin n → ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

theorem isClosed_graphs (hγ : ∀ i, Continuous (γ i)) : IsClosed (graphs γ) := by
  have h : graphs γ = ⋃ i, {x | x = γ i (x height)} := by
    ext x
    simp [graphs]
  rw [h]
  exact isClosed_iUnion_of_finite fun i => isClosed_eq continuous_id
    ((hγ i).comp (by fun_prop))

variable (hinj : ∀ t, Function.Injective fun i => γ i t)
include hinj

theorem graphsFrame_eq {x : EuclideanSpace ℝ (Fin (k + 2))} {i : Fin n} (hx : x = γ i (x height)) :
    graphsFrame γ g x = g i (x height) := by
  have h : ∃ i, x = γ i (x height) := ⟨i, hx⟩
  rw [graphsFrame, dif_pos h, hinj _ (h.choose_spec.symm.trans hx)]

/-- **Graphs** over the height that do not meet are framed by normal vectors. -/
theorem isFramedAt_graphs (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hh : ∀ i t, γ i t height = t)
    {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ} {i : Fin n} (hy : y.1 = γ i (y.1 height))
    (hg : ContinuousAt (g i) (y.1 height)) (hl : LinearIndependent ℝ (g i (y.1 height)))
    (hn : ∀ j, ⟪g i (y.1 height) j, deriv (γ i) (y.1 height)⟫ = 0) :
    IsFramedAt (Prod.fst ⁻¹' graphs γ) (fun z => graphsFrame γ g z.1) y ∧
      IsTangent (Prod.fst ⁻¹' graphs γ) y (deriv (γ i) (y.1 height), 0) := by
  let W : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ) :=
    {z | ∀ j : {j // j ≠ i}, z.1 ≠ γ j (z.1 height)}
  have hW : IsOpen W := by
    have h2 : W = ⋂ j : {j // j ≠ i}, {z | z.1 ≠ γ j (z.1 height)} := by
      ext z
      simp [W]
    rw [h2]
    exact isOpen_iInter_of_finite fun j => isOpen_ne_fun continuous_fst
      ((hγ j).continuous.comp (by fun_prop))
  have hyW : y ∈ W := fun j hj => j.2 (hinj _ (hj.symm.trans hy))
  have hT : {z : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | z.1 = γ i (z.1 height)} ∩ W =
      Prod.fst ⁻¹' graphs γ ∩ W := by
    ext z
    refine and_congr_left fun hz => ⟨fun h => ⟨i, h⟩, ?_⟩
    rintro ⟨j, hj⟩
    by_cases hij : j = i
    · exact hij ▸ hj
    · exact absurd hj (hz ⟨j, hij⟩)
  obtain ⟨h1, h2⟩ := isFramedAt_graph (hγ i) (hh i) hy hg hl hn
  exact ⟨h1.congr hW hyW hT fun z hz => graphsFrame_eq hinj hz.1,
    fun c F hF => h2 c F (hF.congr_inter hW hyW hT.symm)⟩

end FurtherTheorems.FramedCurves
