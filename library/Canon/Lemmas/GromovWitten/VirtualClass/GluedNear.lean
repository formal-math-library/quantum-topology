/-
Nodal curves glued from polar maps near given ones.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Glue
import Canon.Lemmas.GromovWitten.VirtualClass.GluedConnected
import Canon.Lemmas.GromovWitten.VirtualClass.GluedStable
import Canon.Lemmas.GromovWitten.VirtualClass.NodalLimit
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Body

/-!
# Gluing polar maps near given ones

Let nodal curves with maps to the sphere be glued from polar maps `P₀`, `Q₀` and from polar maps
`P`, `Q` near them.  The embeddings that show this are exact where the two sides meet, so they fit
together, and the second curve is near the first one.

## Main definitions

* `StableMappingClass.Moduli.NodalCurve.IsNearOver`: almost conformal embeddings in a part of a
  nodal curve.

## Main results

* `GromovWitten.IsGlued.exists_isNearOver`: one side.
* `GromovWitten.IsGlued.exists_isNearlyWithinBy`: both sides.
-/

open Function Set OnePoint Metric Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace StableMappingClass.Moduli

/-- A map that is read, through holomorphic local diffeomorphisms of its two sides, as a map of
small dilatation is itself one. -/
theorem contMDiffAt_and_hasDilatationLE_of_comp {M N X Y : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [RiemannSurface M] [TopologicalSpace N] [ChartedSpace ℂ N] [RiemannSurface N]
    [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [RiemannSurface Y] {i : M → X} {j : N → Y} {g : M → N} {H : X → Y} {x : M}
    {ε : ℝ} (hi : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω i x)
    (hj : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω j (g x)) (hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 g x)
    (hH : ∀ᶠ y in 𝓝 x, H (i y) = j (g y)) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 H (i x) ∧
      (HasDilatationLE g {x} ε → HasDilatationLE H {i x} ε) := by
  set ψ := hi.localInverse
  have hx : ψ (i x) = x := hi.localInverse_left_inv hi.localInverse_mem_target
  have hψ : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω ψ (i x) := hi.localInverse_isLocalDiffeomorphAt
  have heq : H =ᶠ[𝓝 (i x)] j ∘ g ∘ ψ := by
    have h1 : ∀ᶠ y in 𝓝 (i x), H (i (ψ y)) = j (g (ψ y)) :=
      hψ.contMDiffAt.continuousAt.eventually (hx.symm ▸ hH)
    filter_upwards [h1, hi.localInverse_eventuallyEq_right] with y hy hy'
    exact (congrArg H hy').symm.trans hy
  have c1 := contMDiffAt_real_of_contMDiffAt hψ.contMDiffAt
  have c2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 g (ψ (i x)) := hx.symm ▸ hg
  have hj' : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω j ((g ∘ ψ) (i x)) := by
    rwa [comp_apply, hx]
  have c3 := contMDiffAt_real_of_contMDiffAt hj'.contMDiffAt
  have c21 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (g ∘ ψ) (i x) := c2.comp (i x) c1
  have c : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (j ∘ g ∘ ψ) (i x) := ContMDiffAt.comp (i x) c3 c21
  refine ⟨c.congr_of_eventuallyEq heq, fun hd y hy L hL => ?_⟩
  obtain rfl : y = i x := hy
  have h1 : HasDilatationLE (g ∘ ψ) {i x} ε := by
    have := HasDilatationLE.comp (K := {i x}) (k := g) (h := ψ) (ε := 0) (δ := ε)
      (by rwa [image_singleton, hx]) (hasDilatationLE_of_isLocalDiffeomorphAt hψ)
      (fun z hz => by rw [hz]; exact c1.mdifferentiableAt one_ne_zero)
      (fun z hz => by rw [hz]; exact c2.mdifferentiableAt one_ne_zero) (by simp)
    simpa using this
  have h2 := HasDilatationLE.comp (k := j) (δ := 0)
    (by rw [image_singleton]; exact hasDilatationLE_of_isLocalDiffeomorphAt hj') h1
    (fun z hz => by rw [hz]; exact c21.mdifferentiableAt one_ne_zero)
    (fun z hz => by rw [hz]; exact c3.mdifferentiableAt one_ne_zero) (by simp)
  rw [heq.mfderiv_eq] at hL
  simpa using h2 (i x) rfl L hL

/-- An empty family of coordinates leaves out nothing. -/
theorem core_sumElim_elim0 {X σ : Type*} [TopologicalSpace X] (z : σ → OpenPartialHomeomorph X ℂ)
    (r : ℝ) : core (Sum.elim z Fin.elim0) r = core z r := by
  ext x
  simp [core]

namespace NodalCurve

section Image

variable {m n : ℕ} {B : NodalCurve m} {C : NodalCurve n} {j : B.carrier → C.carrier}
  {S : Set B.carrier} {N : Set B.carrier}

/-- A marked disc in a part of a curve that is embedded in another one. -/
theorem IsMarkedDisc.image {A : Set B.carrier} {p : B.carrier} (h : B.IsMarkedDisc A p N)
    (hN : N ⊆ S) (hj : ContinuousOn j S) (hinj : InjOn j S)
    (hs : ∀ x ∈ S, j x ∈ C.specialSet ↔ x ∈ B.specialSet) :
    C.IsMarkedDisc (j '' A) (j p) (j '' N) := by
  obtain ⟨a, ha, rfl, rfl, rfl, hp⟩ := h
  have haS : ∀ w, a w ∈ S := fun w => hN (mem_range_self w)
  refine ⟨⟨j ∘ a, hj.comp_continuous a.continuous haS⟩,
    fun v w hvw => ha (hinj (haS v) (haS w) hvw), range_comp j a, image_comp j a _, rfl, ?_⟩
  rw [← image_singleton, ← hp]
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, (hs x (hN hx)).1 hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (hs x (hN hx)).2 hx'⟩

/-- A neck in a part of a curve that is embedded in another one. -/
theorem IsNeck.image {A A' : Set B.carrier} (h : B.IsNeck A A' N)
    (hN : N ⊆ S) (hj : ContinuousOn j S) (hinj : InjOn j S)
    (hs : ∀ x ∈ S, j x ∈ C.specialSet ↔ x ∈ B.specialSet)
    (hp : ∀ w ∈ B.nodePairs, Sym2.map j w ∈ C.nodePairs) :
    C.IsNeck (j '' A) (j '' A') (j '' N) := by
  obtain ⟨a, ha, rfl, rfl, rfl, hd⟩ | ⟨p, q, P, Q, hpq, hPQ, rfl, hP, hQ⟩ := h
  · have haS : ∀ w, a w ∈ S := fun w => hN (mem_range_self w)
    refine .inl ⟨⟨j ∘ a, hj.comp_continuous a.continuous haS⟩,
      fun v w hvw => ha (hinj (haS v) (haS w) hvw), range_comp j a, image_comp j a _,
      image_comp j a _, Set.disjoint_left.2 ?_⟩
    rintro _ ⟨x, hx, rfl⟩ hy
    exact Set.disjoint_left.1 hd hx ((hs x (hN hx)).1 hy)
  · refine .inr ⟨j p, j q, j '' P, j '' Q, hp _ hpq, Set.disjoint_left.2 ?_,
      (image_union j P Q).symm, hP.image (subset_union_left.trans hN) hj hinj hs,
      hQ.image (subset_union_right.trans hN) hj hinj hs⟩
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact Set.disjoint_left.1 hPQ hx (hinj (hN (.inr hy)) (hN (.inl hx)) hyx ▸ hy)

end Image

variable {X κ : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ}

/-- Over the part `V` of the nodal curve `C` the map `H` is a **near embedding** of the set `K`: on
the neighbourhood `U` of `K` it is injective and `C¹`, with values in `V`, its dilatation on `K` is
at most `ε`, it misses the special points there, and it leaves out the necks `N k` between the
images of the sets `A (k, false)` and `A (k, true)`. -/
structure IsNearOver (C : NodalCurve n) (V : Set C.carrier) (U K : Set X) (A : κ × Bool → Set X)
    (N : κ → Set C.carrier) (ε : ℝ) (H : X → C.carrier) : Prop where
  isOpen : IsOpen U
  subset : K ⊆ U
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 H U
  injOn : InjOn H U
  mapsTo : MapsTo H U V
  hasDilatationLE : HasDilatationLE H K ε
  disjoint : Disjoint (H '' K) C.specialSet
  isNeck : ∀ k, C.IsNeck (H '' A (k, false)) (H '' A (k, true)) (N k)
  inter_eq : ∀ k, N k ∩ H '' K = H '' A (k, false) ∪ H '' A (k, true)
  pairwise : Pairwise (Disjoint on N)
  union_eq : H '' K ∪ ⋃ k, N k = V

end NodalCurve

end StableMappingClass.Moduli

namespace GromovWitten

variable {n : ℕ} {μ : Fin n → ℕ} {C₀ C : NodalCurve 0} {f₀ : C₀.carrier → OnePoint ℂ}
  {f : C.carrier → OnePoint ℂ} {P₀ Q₀ P Q : PolarMap μ} {R : ℝ} {D₀ : Fin n → ℂ → P₀.curve.carrier}
  {E₀ : Fin n → ℂ → Q₀.curve.carrier} {D : Fin n → ℂ → P.curve.carrier}
  {E : Fin n → ℂ → Q.curve.carrier} {j₀ : P₀.curve.carrier → C₀.carrier}
  {k₀ : Q₀.curve.carrier → C₀.carrier} {j : P.curve.carrier → C.carrier}
  {k : Q.curve.carrier → C.carrier}

/-- **One side.**  A map that shows that `P` is near `P₀` embeds the left side of a curve glued from
`P₀` in that of a curve glued from `P`. -/
theorem IsGlued.exists_isNearOver (hR : 1 < R) (hD₀ : P₀.IsRoots R D₀) (hD : P.IsRoots R D)
    (hE : Q.IsRoots R E) (h₀ : IsGlued f₀ P₀ Q₀ R D₀ E₀ j₀ k₀) (h : IsGlued f P Q R D E j k)
    {z : Fin P₀.curve.nodes × Bool → OpenPartialHomeomorph P₀.curve.carrier ℂ}
    (hz : IsCoordinateSystem P₀.curve.branch z) {r ε : ℝ} (hr : r ≤ 1)
    (hzR : ∀ s, ∀ x ∈ (z s).symm '' closedBall 0 r, sphereInv (P₀.toFun x) ∉ sphereDisc R)
    {g : P₀.curve.carrier → P.curve.carrier} (hg : P₀.IsNearBy P R D₀ D z r ε g)
    {H : C₀.carrier → C.carrier} (hH : ∀ x, P₀.toFun x ∈ sphereDisc R → H (j₀ x) = j (g x)) :
    ∃ U N, C.IsNearOver {y | f y ∈ sphereDisc R} U
        (j₀ '' (core z r ∩ {x | P₀.toFun x ∈ sphereDisc R})) (fun s => j₀ '' rim (z s) r) N ε H ∧
      (∀ k, ∀ y ∈ N k, sphereInv (f y) ∉ sphereDisc R) ∧
      ∀ y ∈ U, f₀ y ∈ sphereDisc R ∧ (sphereInv (f (H y)) ∈ sphereDisc R → f₀ y = f (H y)) := by
  obtain ⟨⟨U, N, cap, hU, hKU, hgd, hgi, hdil, hfree, hneck, -, hdisj, hcov⟩, hexact⟩ := hg
  simp only [core_sumElim_elim0, Sum.elim_inl, iUnion_of_empty, union_empty]
    at hKU hdil hfree hneck hcov
  set S₀ := {x | P₀.toFun x ∈ sphereDisc R}
  set S := {x | P.toFun x ∈ sphereDisc R}
  set K := core z r
  -- the discs of the roots are in the core
  have hDK : ∀ i, ∀ u ∈ rootDisc (μ i) R, D₀ i u ∈ K := fun i u hu s hs => by
    refine hzR s _ (image_mono ball_subset_closedBall hs) ?_
    rwa [hD₀.toFun_apply i u hu, sphereInv_sphereInv, coe_pow_mem_sphereDisc]
  have hval : ∀ i, ∀ u ∈ rootDisc (μ i) R, P.toFun (g (D₀ i u)) = P₀.toFun (D₀ i u) :=
    fun i u hu => by rw [hexact i u hu, hD.toFun_apply i u hu, hD₀.toFun_apply i u hu]
  have hP₀ : ∀ x ∈ U, sphereInv (P₀.toFun x) ∈ sphereDisc R → P.toFun (g x) = P₀.toFun x :=
    fun x hx hxR => by
      obtain ⟨i, u, hu, rfl⟩ := hD₀.exists_apply_eq x hxR
      exact hval i u hu
  have hP : ∀ x ∈ U, sphereInv (P.toFun (g x)) ∈ sphereDisc R → P.toFun (g x) = P₀.toFun x :=
    fun x hx hxR => by
      obtain ⟨i, u, hu, hux⟩ := hD.exists_apply_eq (g x) hxR
      obtain rfl := hgi (hKU (hDK i u hu)) hx ((hexact i u hu).trans hux)
      exact hval i u hu
  have hgS : ∀ x ∈ U, g x ∈ S ↔ x ∈ S₀ := fun x hx => by
    by_cases h1 : sphereInv (P₀.toFun x) ∈ sphereDisc R
    · simp only [S, S₀, mem_ofPred, hP₀ x hx h1]
    by_cases h2 : sphereInv (P.toFun (g x)) ∈ sphereDisc R
    · simp only [S, S₀, mem_ofPred, hP x hx h2]
    exact iff_of_true ((mem_sphereDisc_or hR _).resolve_right h2)
      ((mem_sphereDisc_or hR _).resolve_right h1)
  have hrim : ∀ s, rim (z s) r ⊆ K := fun s => hz.rim_subset_core hr s
  have hrimS : ∀ s, rim (z s) r ⊆ S₀ := fun s x hx => (mem_sphereDisc_or hR _).resolve_right
    (hzR s x (image_mono sphere_subset_closedBall hx))
  have hNR : ∀ l, ∀ x ∈ N l, sphereInv (P.toFun x) ∉ sphereDisc R := fun l x hx hxR => by
    obtain ⟨i, u, hu, rfl⟩ := hD.exists_apply_eq x hxR
    have h1 : D i u ∈ N l ∩ g '' K := ⟨hx, _, hDK i u hu, hexact i u hu⟩
    rw [(hneck l).2, ← image_union] at h1
    obtain ⟨w, hw, hwu⟩ := h1
    have h2 : ∀ s, w ∈ rim (z s) r → False := fun s hws => by
      obtain rfl := hgi (hKU (hrim s hws)) (hKU (hDK i u hu)) (hwu.trans (hexact i u hu).symm)
      refine hzR s _ (image_mono sphere_subset_closedBall hws) ?_
      rwa [hD₀.toFun_apply i u hu, sphereInv_sphereInv, coe_pow_mem_sphereDisc]
    exact hw.elim (h2 _) (h2 _)
  have hNS : ∀ l, N l ⊆ S := fun l x hx => (mem_sphereDisc_or hR _).resolve_right (hNR l x hx)
  -- the embedding of the left side
  have hjc : ContinuousOn j S := fun x hx =>
    (h.isLocalDiffeomorphAt_left x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hji : InjOn j S := h.bijOn_left.injOn
  have himg : ∀ T ⊆ S₀, H '' (j₀ '' T) = j '' (g '' T) := fun T hT => by
    rw [image_image, image_image]
    exact image_congr fun x hx => hH x (hT hx)
  have hspecial : ∀ x ∈ S, j x ∈ C.specialSet ↔ x ∈ P.curve.unmarked.specialSet := fun x hx => by
    simp only [NodalCurve.specialSet, range_eq_empty, union_empty]
    exact h.apply_mem_branchSet_iff hR hD hE hx
  have hat : ∀ x ∈ U ∩ S₀, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 H (j₀ x) ∧
      (HasDilatationLE g {x} ε → HasDilatationLE H {j₀ x} ε) := fun x hx =>
    contMDiffAt_and_hasDilatationLE_of_comp (h₀.isLocalDiffeomorphAt_left x hx.2)
      (h.isLocalDiffeomorphAt_left _ ((hgS x hx.1).2 hx.2)) (hgd.contMDiffAt (hU.mem_nhds hx.1))
      (by filter_upwards [(P₀.isOpen_preimage R).mem_nhds hx.2] with y hy using hH y hy)
  have hKS : K ∩ S₀ ⊆ U ∩ S₀ := inter_subset_inter_left _ hKU
  refine ⟨j₀ '' (U ∩ S₀), fun l => j '' N l, ⟨?_, image_mono hKS, ?_, ?_, ?_, ?_, ?_, fun l => ?_,
    fun l => ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact isOpen_image_of_isLocalDiffeomorphAt (hU.inter (P₀.isOpen_preimage R))
      fun x hx => h₀.isLocalDiffeomorphAt_left x hx.2
  · rintro _ ⟨x, hx, rfl⟩
    exact (hat x hx).1.contMDiffWithinAt
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [hH x hx.2, hH y hy.2] at hxy
    rw [hgi hx.1 hy.1 (hji ((hgS x hx.1).2 hx.2) ((hgS y hy.1).2 hy.2) hxy)]
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_ofPred, hH x hx.2, h.apply_left _ ((hgS x hx.1).2 hx.2)]
    exact (hgS x hx.1).2 hx.2
  · rintro _ ⟨x, hx, rfl⟩
    exact (hat x (hKS hx)).2 (hdil.mono (singleton_subset_iff.2 hx.1) le_rfl) _ rfl
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ hs
    rw [hH x hx.2, hspecial _ ((hgS x (hKU hx.1)).2 hx.2)] at hs
    exact Set.disjoint_left.1 hfree ⟨x, hx.1, rfl⟩ hs
  · rw [himg _ (hrimS _), himg _ (hrimS _)]
    exact (hneck l).1.image (hNS l) hjc hji hspecial fun w hw => h.nodePairs_eq ▸ .inl ⟨w, hw, rfl⟩
  · rw [himg _ (hrimS _), himg _ (hrimS _), himg _ inter_subset_right, ← image_union, ← (hneck l).2]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, _, ⟨w, hw, rfl⟩, hwx⟩
      obtain rfl := hji ((hgS w (hKU hw.1)).2 hw.2) (hNS l hx) hwx
      exact ⟨_, ⟨hx, w, hw.1, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨hx, w, hw, rfl⟩, rfl⟩
      exact ⟨⟨_, hx, rfl⟩, _, ⟨w, ⟨hw, (hgS w (hKU hw)).1 (hNS l hx)⟩, rfl⟩, rfl⟩
  · intro l m hlm
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact Set.disjoint_left.1 (hdisj fun h => hlm (Sum.inl_injective h)) hx
      (hji (hNS m hy) (hNS l hx) hyx ▸ hy)
  · refine Subset.antisymm (union_subset ?_ (iUnion_subset fun l => ?_)) fun y hy => ?_
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [mem_ofPred, hH x hx.2, h.apply_left _ ((hgS x (hKU hx.1)).2 hx.2)]
      exact (hgS x (hKU hx.1)).2 hx.2
    · rintro _ ⟨x, hx, rfl⟩
      exact h.bijOn_left.mapsTo (hNS l hx)
    · obtain ⟨x, hx, rfl⟩ := h.bijOn_left.surjOn hy
      obtain ⟨w, hw, rfl⟩ | hx' := hcov.superset (mem_univ x)
      · have hwS := (hgS w (hKU hw)).1 hx
        exact .inl ⟨_, ⟨w, ⟨hw, hwS⟩, rfl⟩, hH w hwS⟩
      · obtain ⟨l, hl⟩ := mem_iUnion.1 hx'
        exact .inr (mem_iUnion.2 ⟨l, x, hl, rfl⟩)
  · rintro l _ ⟨x, hx, rfl⟩
    rw [h.apply_left x (hNS l hx)]
    exact hNR l x hx
  · rintro _ ⟨x, hx, rfl⟩
    rw [h₀.apply_left x hx.2, hH x hx.2, h.apply_left _ ((hgS x hx.1).2 hx.2)]
    exact ⟨hx.2, fun hR' => (hP x hx.1 hR').symm⟩

/-- Two maps of the sides which are exact on the roots are one map of the glued curve. -/
theorem IsGlued.exists_join (hR : 1 < R) (hD₀ : P₀.IsRoots R D₀) (hE₀ : Q₀.IsRoots R E₀)
    (h₀ : IsGlued f₀ P₀ Q₀ R D₀ E₀ j₀ k₀) (h : IsGlued f P Q R D E j k)
    {g : P₀.curve.carrier → P.curve.carrier} {g' : Q₀.curve.carrier → Q.curve.carrier}
    (hg : ∀ i, ∀ u ∈ rootDisc (μ i) R, g (D₀ i u) = D i u)
    (hg' : ∀ i, ∀ u ∈ rootDisc (μ i) R, g' (E₀ i u) = E i u) :
    ∃ H : C₀.carrier → C.carrier, (∀ x, P₀.toFun x ∈ sphereDisc R → H (j₀ x) = j (g x)) ∧
      ∀ x, Q₀.toFun x ∈ sphereDisc R → H (k₀ x) = k (g' x) := by
  have hmeet : ∀ x x', P₀.toFun x ∈ sphereDisc R → Q₀.toFun x' ∈ sphereDisc R → j₀ x = k₀ x' →
      j (g x) = k (g' x') := fun x x' hx hx' hxx => by
    obtain ⟨i, u, hu, rfl, rfl⟩ := h₀.exists_root hR hD₀ hE₀ hx hx' hxx
    rw [hg i u hu.1, hg' i _ hu.2.1, h.apply_root i u hu.1 hu.2.1 hu.2.2]
  have key : ∀ y, ∃ t, (∀ x, P₀.toFun x ∈ sphereDisc R → j₀ x = y → t = j (g x)) ∧
      ∀ x, Q₀.toFun x ∈ sphereDisc R → k₀ x = y → t = k (g' x) := fun y => by
    rcases mem_sphereDisc_or hR (f₀ y) with hy | hy
    · obtain ⟨x, hx, rfl⟩ := h₀.bijOn_left.surjOn hy
      exact ⟨_, fun x' hx' h' => by rw [h₀.bijOn_left.injOn hx' hx h'],
        fun x' hx' h' => hmeet x x' hx hx' h'.symm⟩
    · obtain ⟨x, hx, rfl⟩ := h₀.bijOn_right.surjOn hy
      exact ⟨_, fun x' hx' h' => (hmeet x' x hx' hx h').symm,
        fun x' hx' h' => by rw [h₀.bijOn_right.injOn hx' hx h']⟩
  choose H hH hH' using key
  exact ⟨H, fun x hx => hH _ x hx rfl, fun x hx => hH' _ x hx rfl⟩

/-- **Gluing near polar maps.**  Let nodal curves be glued from `P₀`, `Q₀` and from `P`, `Q`, by
roots over the same region.  If `P` is near `P₀` and `Q` is near `Q₀`, then the second curve is near
the first one, by a map that is exact where the two sides meet. -/
theorem IsGlued.exists_isNearlyWithinBy (hR : 1 < R) (hD₀ : P₀.IsRoots R D₀)
    (hE₀ : Q₀.IsRoots R E₀) (hD : P.IsRoots R D) (hE : Q.IsRoots R E)
    (h₀ : IsGlued f₀ P₀ Q₀ R D₀ E₀ j₀ k₀) (h : IsGlued f P Q R D E j k)
    {z : Fin P₀.curve.nodes × Bool → OpenPartialHomeomorph P₀.curve.carrier ℂ}
    (hz : IsCoordinateSystem P₀.curve.branch z)
    {w : Fin Q₀.curve.nodes × Bool → OpenPartialHomeomorph Q₀.curve.carrier ℂ}
    (hw : IsCoordinateSystem Q₀.curve.branch w) {r ε : ℝ} (hr : r ≤ 1)
    (hzR : ∀ s, ∀ x ∈ (z s).symm '' closedBall 0 r, sphereInv (P₀.toFun x) ∉ sphereDisc R)
    (hwR : ∀ s, ∀ x ∈ (w s).symm '' closedBall 0 r, sphereInv (Q₀.toFun x) ∉ sphereDisc R)
    {g : P₀.curve.carrier → P.curve.carrier} (hg : P₀.IsNearBy P R D₀ D z r ε g)
    {g' : Q₀.curve.carrier → Q.curve.carrier} (hg' : Q₀.IsNearBy Q R E₀ E w r ε g')
    {c : ((Fin P₀.curve.nodes ⊕ Fin Q₀.curve.nodes) × Bool) ⊕ Fin 0 →
      OpenPartialHomeomorph C₀.carrier ℂ}
    (hcz : ∀ l b, ∀ v ∈ closedBall (0 : ℂ) r,
      (c (.inl (.inl l, b))).symm v = j₀ ((z (l, b)).symm v))
    (hcw : ∀ l b, ∀ v ∈ closedBall (0 : ℂ) r,
      (c (.inl (.inr l, b))).symm v = k₀ ((w (l, b)).symm v)) :
    ∃ H : C₀.carrier → C.carrier, C.IsNearlyWithinBy c r ε H ∧
      ∀ i, ∀ u ∈ rootRing (μ i) R, H (j₀ (D₀ i u)) = j (D i u) := by
  obtain ⟨H, hH, hH'⟩ := h₀.exists_join hR hD₀ hE₀ h hg.2 hg'.2
  obtain ⟨U, N, hN, hNR, hUf⟩ := h₀.exists_isNearOver hR hD₀ hD hE h hz hr hzR hg hH
  obtain ⟨U', N', hN', hNR', hUf'⟩ :=
    h₀.symm.exists_isNearOver hR hE₀ hE hD h.symm hw hr hwR hg' hH'
  simp only [sphereInv_sphereInv] at hNR' hUf'
  set K := j₀ '' (core z r ∩ {x | P₀.toFun x ∈ sphereDisc R})
  set K' := k₀ '' (core w r ∩ {x | Q₀.toFun x ∈ sphereDisc R})
  have himg : ∀ l b (T : Set ℂ), T ⊆ closedBall 0 r →
      (c (.inl (.inl l, b))).symm '' T = j₀ '' ((z (l, b)).symm '' T) := fun l b T hT => by
    rw [image_image]
    exact image_congr fun v hv => hcz l b v (hT hv)
  have himg' : ∀ l b (T : Set ℂ), T ⊆ closedBall 0 r →
      (c (.inl (.inr l, b))).symm '' T = k₀ '' ((w (l, b)).symm '' T) := fun l b T hT => by
    rw [image_image]
    exact image_congr fun v hv => hcw l b v (hT hv)
  -- the core of the glued curve
  have hcore : core c r = K ∪ K' := by
    refine Subset.antisymm (fun y hy => ?_) (union_subset ?_ ?_)
    · rcases mem_sphereDisc_or hR (f₀ y) with hy' | hy'
      · obtain ⟨x, hx, rfl⟩ := h₀.bijOn_left.surjOn hy'
        refine .inl ⟨x, ⟨fun s hs => hy (.inl (.inl s.1, s.2)) ?_, hx⟩, rfl⟩
        rw [himg _ _ _ ball_subset_closedBall]
        exact mem_image_of_mem _ hs
      · obtain ⟨x, hx, rfl⟩ := h₀.bijOn_right.surjOn hy'
        refine .inr ⟨x, ⟨fun s hs => hy (.inl (.inr s.1, s.2)) ?_, hx⟩, rfl⟩
        rw [himg' _ _ _ ball_subset_closedBall]
        exact mem_image_of_mem _ hs
    · rintro _ ⟨x, hx, rfl⟩ (⟨l | l, b⟩ | i) hs
      · rw [himg _ _ _ ball_subset_closedBall] at hs
        obtain ⟨x', hx', he⟩ := hs
        have h1 := hzR _ x' (image_mono ball_subset_closedBall hx')
        exact hx.1 _ (h₀.bijOn_left.injOn ((mem_sphereDisc_or hR _).resolve_right h1) hx.2 he ▸ hx')
      · rw [himg' _ _ _ ball_subset_closedBall] at hs
        obtain ⟨x', hx', he⟩ := hs
        have h1 := hwR _ x' (image_mono ball_subset_closedBall hx')
        rw [← h₀.apply_right x' ((mem_sphereDisc_or hR _).resolve_right h1), he,
          h₀.apply_left x hx.2] at h1
        exact h1 hx.2
      · exact i.elim0
    · rintro _ ⟨x, hx, rfl⟩ (⟨l | l, b⟩ | i) hs
      · rw [himg _ _ _ ball_subset_closedBall] at hs
        obtain ⟨x', hx', he⟩ := hs
        have h1 := hzR _ x' (image_mono ball_subset_closedBall hx')
        rw [← h₀.apply_left x' ((mem_sphereDisc_or hR _).resolve_right h1), he,
          h₀.apply_right x hx.2, sphereInv_sphereInv] at h1
        exact h1 hx.2
      · rw [himg' _ _ _ ball_subset_closedBall] at hs
        obtain ⟨x', hx', he⟩ := hs
        have h1 := hwR _ x' (image_mono ball_subset_closedBall hx')
        exact hx.1 _
          (h₀.bijOn_right.injOn ((mem_sphereDisc_or hR _).resolve_right h1) hx.2 he ▸ hx')
      · exact i.elim0
  have hmeet : ∀ y, f₀ y ∈ sphereDisc R → sphereInv (f₀ y) ∈ sphereDisc R → y ∈ K' :=
    fun y hy hy' => by
      obtain ⟨x, hx, rfl⟩ := h₀.bijOn_right.surjOn hy'
      refine ⟨x, ⟨fun s hs => hwR s x (image_mono ball_subset_closedBall hs) ?_, hx⟩, rfl⟩
      rwa [← h₀.apply_right x hx]
  have hrim : ∀ l b, rim (c (.inl (.inl l, b))) r = j₀ '' rim (z (l, b)) r := fun l b =>
    himg l b _ sphere_subset_closedBall
  have hrim' : ∀ l b, rim (c (.inl (.inr l, b))) r = k₀ '' rim (w (l, b)) r := fun l b =>
    himg' l b _ sphere_subset_closedBall
  have hoff : ∀ l, Disjoint (N l) (H '' K') := fun l => Set.disjoint_left.2 fun y hy hy' =>
    hNR l y hy (hN'.union_eq.subset (.inl hy'))
  have hoff' : ∀ l, Disjoint (N' l) (H '' K) := fun l => Set.disjoint_left.2 fun y hy hy' =>
    hNR' l y hy (hN.union_eq.subset (.inl hy'))
  have hNN : ∀ l l', Disjoint (N l) (N' l') := fun l l' => Set.disjoint_left.2 fun y hy hy' =>
    (mem_sphereDisc_or hR (f y)).elim (hNR' l' y hy') (hNR l y hy)
  refine ⟨H, ⟨U ∪ U', Sum.elim N N', fun i => i.elim0, hN.isOpen.union hN'.isOpen, ?_, ?_, ?_, ?_,
    ?_, ?_, fun i => i.elim0, ?_, ?_⟩, fun i u hu => ?_⟩
  · rw [hcore]
    exact union_subset_union hN.subset hN'.subset
  · rintro y (hy | hy)
    · exact (hN.contMDiffOn.contMDiffAt (hN.isOpen.mem_nhds hy)).contMDiffWithinAt
    · exact (hN'.contMDiffOn.contMDiffAt (hN'.isOpen.mem_nhds hy)).contMDiffWithinAt
  · have h1 : ∀ x ∈ U, ∀ y ∈ U', H x = H y → x = y := fun x hx y hy hxy => by
      have h2 := (hUf x hx).2 (hxy ▸ hN'.mapsTo hy)
      exact hN'.injOn (hN'.subset (hmeet x (hUf x hx).1 (h2 ▸ hxy ▸ hN'.mapsTo hy))) hy hxy
    rintro x (hx | hx) y (hy | hy) hxy
    exacts [hN.injOn hx hy hxy, h1 x hx y hy hxy, (h1 y hy x hx hxy.symm).symm, hN'.injOn hx hy hxy]
  · rw [hcore]
    exact fun y hy => hy.elim (hN.hasDilatationLE y) (hN'.hasDilatationLE y)
  · rw [hcore, image_union]
    exact disjoint_union_left.2 ⟨hN.disjoint, hN'.disjoint⟩
  · rw [hcore, image_union]
    rintro (l | l)
    · simp only [hrim, Sum.elim_inl]
      exact ⟨hN.isNeck l,
        by rw [inter_union_distrib_left, (hoff l).inter_eq, union_empty, hN.inter_eq]⟩
    · simp only [hrim', Sum.elim_inr]
      exact ⟨hN'.isNeck l,
        by rw [inter_union_distrib_left, (hoff' l).inter_eq, empty_union, hN'.inter_eq]⟩
  · rintro ((l | l) | i) ((m | m) | i') hlm
    · exact hN.pairwise fun h => hlm (by rw [h])
    · exact hNN l m
    · exact i'.elim0
    · exact (hNN m l).symm
    · exact hN'.pairwise fun h => hlm (by rw [h])
    · exact i'.elim0
    all_goals exact i.elim0
  · rw [hcore, image_union]
    refine univ_subset_iff.1 fun y _ => .inl ?_
    rcases mem_sphereDisc_or hR (f y) with hy | hy
    · obtain hy | hy := hN.union_eq.superset hy
      exacts [.inl (.inl hy), .inr (mem_iUnion.2 ((mem_iUnion.1 hy).elim fun l hl => ⟨.inl l, hl⟩))]
    · obtain hy | hy := hN'.union_eq.superset hy
      exacts [.inl (.inr hy), .inr (mem_iUnion.2 ((mem_iUnion.1 hy).elim fun l hl => ⟨.inr l, hl⟩))]
  · rw [hH _ ((hD₀.toFun_mem_iff hR hu.1).2 hu), hg.2 i u hu.1]

end GromovWitten

end
