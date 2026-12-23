/-
The disc coordinate of a tube, extended to the whole 3-manifold.
-/
import Canon.Lemmas.Knot.TubeChange
import Canon.Lemmas.Knot.TubeProduct
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Manifold.Intersection
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The collapse of the complement of a tube

The disc coordinate of the solid tori of a tube extends to a continuous map of the 3-manifold to the
Riemann sphere.  On a surface transverse to the link it is an open embedding near each crossing.

## Main results

* `Knot.Tube.exists_collapse`: the map to the Riemann sphere.
* `Knot.Tube.exists_isOpenEmbedding_of_transverse`: its restriction to a transverse surface.
-/

open Set Topology Filter
open scoped Manifold ContDiff

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- **The collapse of the complement of a tube.**  The disc coordinate of the solid tori extends to
a continuous map to the Riemann sphere that sends all other points to infinity. -/
theorem exists_collapse [T2Space M] (T : Tube L) : ∃ P : C(M, OnePoint ℂ),
    (∀ i t w, P (T i (t, w)) = (w : OnePoint ℂ)) ∧
      ∀ y, (∀ i p, T i p ≠ y) → P y = OnePoint.infty := by
  classical
  let P : M → OnePoint ℂ := fun y =>
    if h : ∃ q : Fin n × ℝ × ℂ, T q.1 q.2 = y then (h.choose.2.2 : OnePoint ℂ) else OnePoint.infty
  have h1 : ∀ i t w, P (T i (t, w)) = (w : OnePoint ℂ) := fun i t w => by
    have h : ∃ q : Fin n × ℝ × ℂ, T q.1 q.2 = T i (t, w) := ⟨(i, t, w), rfl⟩
    rw [show P (T i (t, w)) = (h.choose.2.2 : OnePoint ℂ) from dif_pos h]
    exact congrArg _ (T.injective h.choose_spec).2.1
  have h2 : ∀ y, (∀ i p, T i p ≠ y) → P y = OnePoint.infty := fun y hy =>
    dif_neg fun ⟨q, hq⟩ => hy q.1 q.2 hq
  refine ⟨⟨P, continuous_iff_continuousAt.2 fun y => ?_⟩, h1, h2⟩
  by_cases hy : ∃ i p, T i p = y
  · obtain ⟨i, p, rfl⟩ := hy
    refine Tendsto.mono_left ?_ ((T.isOpenMap i).nhds_le p)
    rw [tendsto_map'_iff, show P ∘ T i = fun p => ((p.2 : ℂ) : OnePoint ℂ) from
      funext fun p => h1 i p.1 p.2, h1 i p.1 p.2]
    exact (OnePoint.continuous_coe.comp continuous_snd).continuousAt
  · push Not at hy
    rw [ContinuousAt, h2 y hy, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨-, hK⟩
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    have hc : IsClosed (⋃ i, T.circleMap i '' (univ ×ˢ K)) := isClosed_iUnion_of_finite fun i =>
      ((isCompact_univ.prod hK).image (T.continuous_circleMap i)).isClosed
    have hyc : y ∉ ⋃ i, T.circleMap i '' (univ ×ˢ K) := fun h => by
      obtain ⟨i, x, -, hx⟩ := mem_iUnion.1 h
      obtain ⟨p, hp⟩ := (T.range_circleMap i).le ⟨x, hx⟩
      exact hy i p hp
    filter_upwards [hc.isOpen_compl.mem_nhds hyc] with z hz
    by_cases hz' : ∃ i p, T i p = z
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := hz'
      exact Or.inl ⟨w, fun hw => hz (mem_iUnion.2 ⟨i, (t, w), ⟨mem_univ _, hw⟩, rfl⟩),
        (h1 i t w).symm⟩
    · push Not at hz'
      exact Or.inr (h2 z hz')

/-- **The disc coordinate near a crossing.**  A smooth surface transverse to a link is mapped to the
disc of a tube by an open embedding near every point on the link. -/
theorem exists_isOpenEmbedding_of_transverse (T : Tube L) {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {f : F → M}
    (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f) {k : Fin n}
    (hL : Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) f (L k)) {Z : Type*} [TopologicalSpace Z]
    {P : M → Z} {h : ℂ → Z} (hh : IsOpenEmbedding h) (hP : ∀ t w, P (T k (t, w)) = h w) {x : F}
    {t : ℝ} (hx : f x = L k t) :
    ∃ W : Set F, IsOpen W ∧ x ∈ W ∧ IsOpenEmbedding fun y : W => P (f y) := by
  have hTx : T k (t, 0) = f x := (T.core k t).trans hx.symm
  obtain ⟨g, hg0, hg, hTg⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
    ((T.contMDiff_self k) (t, 0)) (T.mfderiv_self_bijective k (t, 0))
  rw [hTx] at hg0 hg hTg
  let q : F → ℂ := fun y => (g (f y)).2
  have hq : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ q x := by
    have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℂ) ∞ (g ∘ f) x := hg.comp x (hf x)
    exact (contDiff_snd.contMDiff _).comp x h1
  have hfd : MDifferentiableAt (𝓡 2) (𝓡 3) f x := (hf x).mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) g (f x) := hg.mdifferentiableAt (by simp)
  have hTd (p) : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T k) p :=
    (T.contMDiff_self k p).mdifferentiableAt (by simp)
  have hbij : Function.Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) q x) := by
    -- the differential of the tube is inverse to that of the coordinates
    have h1 (w : EuclideanSpace ℝ (Fin 3)) : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T k) (t, 0)
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) g (f x) w) = w := by
      have h2 := mfderiv_comp (f x) (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ × ℂ)) (I'' := 𝓡 3) (g := T k)
        (hTd _) hgd
      rw [hg0] at h2
      have h3 : T k ∘ g =ᶠ[𝓝 (f x)] id := hTg
      rw [h3.mfderiv_eq, mfderiv_id] at h2
      exact (DFunLike.congr_fun h2 w).symm
    -- the core of the tube is the link
    have h4 (a : ℝ) : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T k) (t, 0) (a, 0) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L k) t a := by
      have hi : HasFDerivAt (fun s : ℝ => (s, (0 : ℂ))) (ContinuousLinearMap.inl ℝ ℝ ℂ) t :=
        (hasFDerivAt_id t).prodMk (hasFDerivAt_const 0 t)
      have h2 := mfderiv_comp t (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℂ)) (I'' := 𝓡 3) (g := T k)
        (hTd (t, 0)) hi.differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv, hi.fderiv, show T k ∘ (fun s : ℝ => (s, (0 : ℂ))) = L k from
        funext fun s => T.core k s] at h2
      exact (DFunLike.congr_fun h2 a).symm
    have h5 (u : EuclideanSpace ℝ (Fin 2)) : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) q x u =
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) g (f x) (mfderiv (𝓡 2) (𝓡 3) f x u) : ℝ × ℂ).2 := by
      have hs : HasFDerivAt (Prod.snd : ℝ × ℂ → ℂ) (ContinuousLinearMap.snd ℝ ℝ ℂ)
          ((g ∘ f) x) :=
        hasFDerivAt_snd
      have h2 := mfderiv_comp x (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ × ℂ)) (I'' := 𝓘(ℝ, ℂ)) (g := Prod.snd)
        (f := g ∘ f) hs.differentiableAt.mdifferentiableAt (hgd.comp x hfd)
      rw [mfderiv_comp x hgd hfd, mfderiv_eq_fderiv, hs.fderiv] at h2
      exact DFunLike.congr_fun h2 u
    have hsum : Function.Injective (Manifold.sumDeriv (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) f (L k) x t) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 (hL x t hx)
    have hinj : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) q x) := by
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      let v : ℝ × ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) g (f x) (mfderiv (𝓡 2) (𝓡 3) f x u)
      have hv : v = (v.1, 0) := Prod.ext rfl ((h5 u).symm.trans hu)
      have h6 : mfderiv (𝓡 2) (𝓡 3) f x u = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L k) t v.1 :=
        (h1 _).symm.trans ((congrArg _ hv).trans (h4 v.1))
      have h7 : Manifold.sumDeriv (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) f (L k) x t (u, -v.1) = 0 := by
        rw [Manifold.sumDeriv, LinearMap.coprod_apply]
        exact (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 3) => a + b) h6
          (map_neg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L k) t) v.1)).trans (add_neg_cancel _)
      exact congrArg Prod.fst (hsum (h7.trans (map_zero _).symm))
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ ℂ := by
      rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) q x).toLinearMap) hfin).1 hinj⟩
  have : IsManifold (𝓡 2) 1 F := .of_le (n := ∞) (by simp)
  have hq1 : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) 1 q y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hq.of_le (by simp))
  obtain ⟨Φ, hxΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv one_ne_zero
    (BoundarylessManifold.isInteriorPoint) hq1 hbij
  obtain ⟨V, hV, hVo, hxV⟩ := _root_.eventually_nhds_iff.1 ((hf x).continuousAt.eventually hTg)
  let Ψ := Φ.toOpenPartialHomeomorph.restrOpen V hVo
  refine ⟨Ψ.source, Ψ.open_source, ⟨hxΦ, hxV⟩, ?_⟩
  have e : (fun y : Ψ.source => P (f y)) = h ∘ Ψ.source.domRestrict Ψ := by
    funext y
    have h1 := hV y y.2.2
    rw [← h1]
    exact (hP _ _).trans (congrArg h (hΦ y.2.1))
  rw [e]
  exact hh.comp Ψ.isOpenEmbedding_restrict

end Knot.Tube
