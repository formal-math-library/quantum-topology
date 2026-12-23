/-
The change of a height along a path.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Deck

/-!
# The change of a height along a path

A height of a real class on the universal cover of `N` changes along a path of the cover by an
amount that depends only on the image of the path in `N`, and depends on it continuously.

## Main results

* `FurtherTheorems.FibredClass.IsHeight.exists_change`
* `FurtherTheorems.FibredClass.exists_forall_abs_change_sub_le`: a map homotopic to the identity alters
  the changes along all paths by a bounded amount.
-/

open Set Function Manifold3
open scoped unitInterval

namespace FurtherTheorems.FibredClass

variable {N Y : Type*} [TopologicalSpace N] [PathConnectedSpace N] [TopologicalSpace Y]
  [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] {x₀ : N} {π : C(Y, N)}
  {v : RealFirstCohomology N x₀} {h : Y → ℝ}

/-- **The change of a height along a path** is a continuous function of the image of the path. -/
theorem IsHeight.exists_change (hπ : IsCoveringMap π) (hπs : Surjective π)
    (hh : IsHeight π v h) :
    ∃ r : C(C(I, N), ℝ), ∀ c : C(I, Y), r (π.comp c) = h (c 1) - h (c 0) := by
  have huniq : ∀ c c' : C(I, Y), π.comp c = π.comp c' →
      h (c 1) - h (c 0) = h (c' 1) - h (c' 0) := by
    intro c c' hcc
    obtain ⟨g, hg, hg0⟩ := hπ.exists_homeomorph_of_simplyConnected hπ (c 0) (c' 0)
      (DFunLike.congr_fun hcc 0)
    have hgc : ∀ t, g (c t) = c' t := congrFun <| hπ.eq_of_comp_eq
      (g.continuous.comp c.continuous) c'.continuous
      (funext fun t => (congrFun hg (c t)).trans (DFunLike.congr_fun hcc t)) 0 hg0
    have := hh.apply_sub_eq (g := (g : C(Y, Y))) (congrFun hg) (c 0) (c 1)
    simp only [ContinuousMap.coe_coe, hgc] at this
    linarith
  choose y hy using fun a : C(I, N) => hπs (a 0)
  let L : C(I, N) → C(I, Y) := fun a => hπ.liftPath a (y a) (hy a).symm
  have hL : ∀ a, π.comp (L a) = a := fun a => ContinuousMap.ext fun t =>
    congrFun (hπ.liftPath_lifts a (y a) (hy a).symm) t
  refine ⟨⟨fun a => h (L a 1) - h (L a 0), continuous_iff_continuousAt.2 fun a₀ => ?_⟩,
    fun c => huniq _ _ (hL _)⟩
  obtain ⟨e, hye, he⟩ := hπ.isLocalHomeomorph (y a₀)
  let A : Set C(I, N) := {a | a 0 ∈ e.target}
  have hA : IsOpen A := e.open_target.preimage (continuous_eval_const (0 : I))
  have ha₀ : a₀ ∈ A := by
    show a₀ 0 ∈ e.target
    rw [← hy a₀, he]
    exact e.map_source hye
  let f : C(A, Y) := ⟨fun a => e.symm (a.1 0), e.continuousOn_symm.comp_continuous
    ((continuous_eval_const (0 : I)).comp continuous_subtype_val) fun a => a.2⟩
  let H : C(I × A, N) := ⟨fun p => p.2.1 p.1, by fun_prop⟩
  have H0 : ∀ a, H (0, a) = π (f a) := fun a => by
    show a.1 0 = π (e.symm (a.1 0))
    rw [he, e.right_inv a.2]
  let G := hπ.liftHomotopy H f H0
  have hG : ∀ p, π (G p) = H p := congrFun (hπ.liftHomotopy_lifts H f H0)
  refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hA.mem_nhds ha₀)
  refine (((hh.continuous.comp (G.continuous.comp (Continuous.prodMk_right 1))).sub
    (hh.continuous.comp (G.continuous.comp (Continuous.prodMk_right 0)))) : Continuous
      fun a : A => h (G (1, a)) - h (G (0, a))).congr fun a => ?_
  exact huniq ⟨fun t => G (t, a), by fun_prop⟩ _ ((ContinuousMap.ext fun t => hG (t, a)).trans
    (hL a.1).symm)

omit [PathConnectedSpace N] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] in
/-- A map homotopic to the identity alters the changes of a height along all paths by a bounded
amount. -/
theorem exists_forall_abs_change_sub_le [CompactSpace N] (hπ : IsCoveringMap π)
    {r : C(C(I, N), ℝ)} (hr : ∀ c : C(I, Y), r (π.comp c) = h (c 1) - h (c 0)) {J : C(N, N)}
    (hJ : (ContinuousMap.id N).Homotopic J) :
    ∃ B, ∀ c : C(I, Y), |r (J.comp (π.comp c)) - (h (c 1) - h (c 0))| ≤ B := by
  obtain ⟨H⟩ := hJ
  let β : C(N, ℝ) := r.comp (H.toContinuousMap.comp .prodSwap).curry
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn β.continuous.continuousOn
  refine ⟨B + B, fun c => ?_⟩
  let G := hπ.liftHomotopy (H.toContinuousMap.comp (.prodMap (.id I) (π.comp c))) c
    fun t => H.apply_zero _
  have hG : ∀ s t, π (G (s, t)) = H (s, π (c t)) := fun s t =>
    congrFun (hπ.liftHomotopy_lifts _ _ _) (s, t)
  have hG0 : ∀ t, G (0, t) = c t := fun t => hπ.liftHomotopy_zero _ _ _ t
  have h1 := hr ⟨fun t => G (1, t), by fun_prop⟩
  have h2 : ∀ t, β (π (c t)) = h (G (1, t)) - h (c t) := fun t => by
    rw [← hG0 t]
    refine (congrArg r (ContinuousMap.ext fun s => ?_)).trans (hr ⟨fun s => G (s, t), by fun_prop⟩)
    rw [hG0]
    exact (hG s t).symm
  have h3 : π.comp ⟨fun t => G (1, t), by fun_prop⟩ = J.comp (π.comp c) :=
    ContinuousMap.ext fun t => (hG 1 t).trans (H.apply_one _)
  rw [h3] at h1
  rw [h1]
  have h4 := hB (π (c 0)) (mem_univ _)
  have h5 := hB (π (c 1)) (mem_univ _)
  rw [h2, Real.norm_eq_abs] at h4 h5
  simp only [ContinuousMap.coe_mk]
  rw [abs_le] at *
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

end FurtherTheorems.FibredClass
