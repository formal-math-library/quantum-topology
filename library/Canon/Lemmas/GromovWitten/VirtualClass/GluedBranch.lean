/-
The branch divisor of a glued map.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchCount
import Canon.Lemmas.GromovWitten.VirtualClass.GluedDegree

/-!
# The branch divisor of a glued map

A map that is glued from two polar maps has the branch points of the first that are no poles, and
the inverses of those of the second.

## Main results

* `GromovWitten.IsGlued.branchPoints_eq`
-/

open Function Set OnePoint Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

open FixedMaps

/-- The number of critical points at a point under a map that is locally a biholomorphism. -/
theorem mapRamification_eq_of_eventuallyEq {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] {j : X → Y} {x : X} {f : X → Z} {f' : Y → Z}
    (hj : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω j x) (h : f' ∘ j =ᶠ[𝓝 x] f) :
    mapRamification f' (j x) = mapRamification f x := by
  have hc := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
  rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at hc
  have hx : f' (j x) = f x := h.self_of_nhds
  rw [mapRamification, ramification, ← order_comp_isLocalDiffeomorphAt hj, mapRamification,
    ramification]
  congr 3
  refine meromorphicOrderAt_congr (nhdsWithin_le_nhds ?_)
  filter_upwards [hc h] with w hw
  have hw' : f' (j ((chartAt ℂ x).symm w)) = f ((chartAt ℂ x).symm w) := hw
  simp only [comp_apply, hw', hx]

variable {n : ℕ} {μ : Fin n → ℕ} {C : NodalCurve 0} {f : C.carrier → OnePoint ℂ} {P Q : PolarMap μ}
  {R : ℝ} {D : Fin n → ℂ → P.curve.carrier} {E : Fin n → ℂ → Q.curve.carrier}
  {j : P.curve.carrier → C.carrier} {k : Q.curve.carrier → C.carrier}

open scoped Classical in
/-- On the left side a glued map has the branch points of the left map. -/
theorem IsGlued.count_branchPoints (hR : 1 < R) (hD : P.IsRoots R D) (hE : Q.IsRoots R E)
    (h : IsGlued f P Q R D E j k) {q : OnePoint ℂ} (hq : q ∈ sphereDisc R) :
    (branchPoints C f).count q = (branchPoints P.curve P.toFun).count q := by
  have hinj : InjOn j {x | P.toFun x ∈ sphereDisc R} := h.bijOn_left.injOn
  have hmem : ∀ x, P.toFun x = q → P.toFun x ∈ sphereDisc R := fun x hx => by rwa [hx]
  rw [FixedMaps.count_branchPoints (h.mdifferentiable hR),
    FixedMaps.count_branchPoints P.mdifferentiable]
  have hconst : ∀ x, (∀ y ∈ connectedComponent x, P.toFun y = q) → P.toFun x = q ∧
      ∀ y ∈ connectedComponent x, P.toFun y = P.toFun x := fun x hx =>
    ⟨hx x mem_connectedComponent, fun y hy => (hx y hy).trans (hx x mem_connectedComponent).symm⟩
  congr 1
  · have h1 : connectedComponent '' {y | ∀ z ∈ connectedComponent y, f z = q} =
        image j '' (connectedComponent '' {x | ∀ z ∈ connectedComponent x, P.toFun z = q}) := by
      ext S
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain rfl : f y = q := hy y mem_connectedComponent
        obtain ⟨x, hx, rfl⟩ := h.bijOn_left.surjOn hq
        have hc := (h.const_iff hR hx).1 hy
        exact ⟨_, ⟨x, fun z hz => (hc z hz).trans (h.apply_left x hx).symm, rfl⟩,
          h.image_connectedComponent hx hc⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        obtain ⟨rfl, hc⟩ := hconst x hx
        exact ⟨j x, fun z hz => ((h.const_iff hR hq).2 hc z hz).trans (h.apply_left x hq),
          (h.image_connectedComponent hq hc).symm⟩
    rw [h1, finsum_mem_image]
    · refine finsum_mem_congr rfl ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨rfl, hc⟩ := hconst x hx
      rw [h.image_connectedComponent hq hc, h.genus_connectedComponent hq hc,
        h.ncard_branchSet_inter hR hD hE hq hc]
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      exact (hinj.image_eq_image_iff (fun z hz => hmem z (hx z hz))
        fun z hz => hmem z (hy z hz)).1 hxy
  · have h1 : {y | f y = q ∧ ¬ ∀ z ∈ connectedComponent y, f z = f y} =
        j '' {x | P.toFun x = q ∧ ¬ ∀ z ∈ connectedComponent x, P.toFun z = P.toFun x} := by
      ext y
      constructor
      · rintro ⟨rfl, hy⟩
        obtain ⟨x, hx, rfl⟩ := h.bijOn_left.surjOn hq
        exact ⟨x, ⟨(h.apply_left x hx).symm, fun h' => hy ((h.const_iff hR hx).2 h')⟩, rfl⟩
      · rintro ⟨x, ⟨rfl, hx⟩, rfl⟩
        exact ⟨h.apply_left x hq, fun h' => hx ((h.const_iff hR hq).1 h')⟩
    rw [h1, finsum_mem_image (hinj.mono fun x hx => hmem x hx.1)]
    refine finsum_mem_congr rfl ?_
    rintro x ⟨rfl, -⟩
    rw [mapRamification_eq_of_eventuallyEq (h.isLocalDiffeomorphAt_left x hq)
      (h.comp_eventuallyEq hq), if_congr (h.apply_mem_branchSet_iff hR hD hE hq) rfl rfl]

open scoped Classical in
/-- Over the outside of a circle a polar map has no branch points but its poles. -/
theorem PolarMap.IsRoots.count_branchPoints (hR : 1 < R) (hD : P.IsRoots R D) {q : OnePoint ℂ}
    (hq : sphereInv q ∈ sphereDisc R) (hq' : q ≠ (∞ : OnePoint ℂ)) :
    (branchPoints P.curve P.toFun).count q = 0 := by
  rw [FixedMaps.count_branchPoints P.mdifferentiable, finsum_mem_eq_zero_of_forall_eq_zero,
    zero_add, finsum_mem_eq_zero_of_forall_eq_zero]
  · rintro x ⟨rfl, -⟩
    obtain ⟨i, u, hu, rfl⟩ := hD.exists_apply_eq x hq
    rw [mapRamification_eq_zero_of_injOn P.mdifferentiable (hD.exists_injOn hR hu ?_), zero_add,
      if_neg]
    · rintro ⟨p, hp⟩
      exact hD.toFun_branch p (by rwa [hp])
    · rintro rfl
      rw [hD.toFun_apply i 0 hu, zero_pow (hD.pos hR i).ne', sphereInv_zero] at hq'
      exact hq' rfl
  · rintro _ ⟨x, hx, rfl⟩
    obtain rfl : P.toFun x = q := hx x mem_connectedComponent
    exact absurd ((forall_mem_connectedComponent_iff P.mdifferentiable x).1 hx)
      (hD.not_eventually_eq hR hq)

open scoped Classical in
/-- **The branch divisor of a glued map** consists of the branch points of the left map that are no
poles and of the inverses of those of the right map. -/
theorem IsGlued.branchPoints_eq (hR : 1 < R) (hD : P.IsRoots R D) (hE : Q.IsRoots R E)
    (h : IsGlued f P Q R D E j k) :
    branchPoints C f = (branchPoints P.curve P.toFun).filter (· ≠ (∞ : OnePoint ℂ)) +
      ((branchPoints Q.curve Q.toFun).filter (· ≠ (∞ : OnePoint ℂ))).map sphereInv := by
  have hinv : branchPoints C (fun x => sphereInv (f x)) = (branchPoints C f).map sphereInv :=
    branchPoints_comp_left ⟨sphereInvHomeomorph.toEquiv, mdifferentiable_sphereInv,
      mdifferentiable_sphereInv⟩ (h.mdifferentiable hR)
  have hcount : ∀ (s : Multiset (OnePoint ℂ)) q,
      (s.map sphereInv).count q = s.count (sphereInv q) := fun s q => by
    conv_lhs => rw [← sphereInv_sphereInv q]
    exact s.count_map_eq_count' _ sphereInvHomeomorph.injective _
  have hfilter : ∀ (s : Multiset (OnePoint ℂ)) {q}, q ∈ sphereDisc R →
      (s.filter (· ≠ (∞ : OnePoint ℂ))).count q = s.count q := fun s q hq =>
    Multiset.count_filter_of_pos fun h => infty_notMem_sphereDisc (h ▸ hq)
  have hzero : ∀ {P : PolarMap μ} {D : Fin n → ℂ → P.curve.carrier}, P.IsRoots R D →
      ∀ {q}, sphereInv q ∈ sphereDisc R →
        ((branchPoints P.curve P.toFun).filter (· ≠ (∞ : OnePoint ℂ))).count q = 0 := by
    intro P D hD q hq
    rw [Multiset.count_filter]
    split_ifs with hq'
    exacts [hD.count_branchPoints hR hq hq', rfl]
  ext q
  rw [Multiset.count_add, hcount]
  rcases mem_sphereDisc_or hR q with hq | hq
  · rw [h.count_branchPoints hR hD hE hq, hfilter _ hq, hzero hE (by rwa [sphereInv_sphereInv]),
      add_zero]
  · rw [hzero hD hq, zero_add, hfilter _ hq, ← h.symm.count_branchPoints hR hE hD hq, hinv, hcount,
      sphereInv_sphereInv]

end GromovWitten

end
