import Canon.Bridge.Proofs.Manifold3.TubularExists
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CompletionExclusion
import Canon.Lemmas.FundamentalGroup.LoopBasis
import Canon.Lemmas.Links.Proofs.Knot.BoundarySlopes.CrossingArc
import Canon.Lemmas.Links.Proofs.Knot.BoundarySlopes.PeripheralPaths
import Canon.Lemmas.Links.Proofs.Knot.BoundarySlopes.SlopeLoops
import Canon.Lemmas.Links.Proofs.Knot.BoundarySlopes.SurfaceType
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.Manifold3.TubularBoundaryCover
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Manifold.ThreeManifold.BoundaryPi1Injective

/-!
# Simple arcs and all paths in the boundary condition for surfaces

Let `S` be a surface in a compact orientable 3-manifold whose boundary is a torus, injective on
fundamental groups and with boundary circles of one slope.  If every simple arc of `S` that moves
into the torus moves in `S` into the boundary of `S`, then so does every path of `S` with ends on
the boundary.

A component `X` of the double cover of `S` by the boundary of its tubular neighbourhood is an
orientable surface.  A path of `X` that moves into the torus conjugates a power of the boundary
circle at one end to a power of that at the other end.  This makes it homotopic into the boundary
unless `X` is an annulus that it crosses, and then a simple arc of `S` has a lift that crosses `X`.

## Main results

* `exists_homotopic_or_exists_cylinder`: the paths of an orientable surface.
* `isBoundaryPi1Injective_of_arcs`
-/

open Set Function Topology Surface FundamentalGroup unitInterval

noncomputable section

namespace Published.Links.BoundarySlope

/-- Through every boundary point of a surface runs a boundary circle, and it contains the connected
sets of boundary points that meet it. -/
theorem exists_boundary_circle {X : Type*} [TopologicalSpace X] {g n : ℕ} (hX : IsOfType X g n 0)
    {x : X} (hx : ¬ IsPlanarAt x) :
    ∃ γ : C(Circle, X), Injective γ ∧ (∀ z, ¬ IsPlanarAt (γ z)) ∧ γ 1 = x ∧
      ∀ K : Set X, IsPreconnected K → (∀ y ∈ K, ¬ IsPlanarAt y) → ∀ y ∈ K, y ∈ range γ →
        K ⊆ range γ := by
  obtain ⟨δ, hδc, hδi, hδb, hδd, hδ⟩ := BordismPresentation.Markings.exists_boundary_circles hX
  obtain ⟨i, z, rfl⟩ := hδ x hx
  have := hX.t2Space
  let γ : C(Circle, X) := ⟨fun w => δ i (z * w), (hδc i).comp (by fun_prop)⟩
  have hr : range γ = range (δ i) := (Homeomorph.mulLeft z).surjective.range_comp (δ i)
  refine ⟨γ, fun v w h => mul_left_cancel (hδi i h), fun w => hδb i _, by simp [γ],
    fun K hK hKb y hy hyγ => ?_⟩
  rw [hr] at hyγ ⊢
  refine subset_range_of_isPreconnected (c := fun i => ⟨δ i, hδc i⟩) (fun i j z w h => ?_) hK
    (fun y hy => ?_) hy hyγ
  · by_cases hij : i = j
    · subst hij
      exact ⟨rfl, hδi i h⟩
    · exact absurd ⟨w, h.symm⟩ (disjoint_left.1 (hδd hij) ⟨z, rfl⟩)
  · obtain ⟨i, w, h⟩ := hδ y (hKb y hy)
    exact ⟨i, w, h.symm⟩

variable {M : Type} [TopologicalSpace M] {T : C(Canon.Torus, M)} (hT : IsEmbedding T)
  {p q : ℤ} {hpq : IsCoprime p q} {A : Set Canon.Torus}
  (hA : ∀ a ∈ A, (Canon.Slope.ofCoprime p q hpq).IsRepresentedBy (connectedComponentIn A a))

include hT hA in
/-- **Paths of a surface that move into a torus.**  Let an orientable surface be mapped to a space,
injectively on fundamental groups and locally, its boundary going to circles of one slope on an
embedded torus.  A path between boundary points that moves into the torus moves into the boundary of
the surface, or it crosses an annulus. -/
theorem exists_homotopic_or_exists_cylinder {X : Type} [TopologicalSpace X] {g n : ℕ}
    (hX : IsOfType X g n 0) {f : C(X, M)} (hf : ∀ z, Injective (FundamentalGroup.map f z))
    (hli : IsLocallyInjective f) (hfA : ∀ z, ¬ IsPlanarAt z → f z ∈ T '' A) {x y : X}
    (hx : ¬ IsPlanarAt x) (hy : ¬ IsPlanarAt y) (α : Path x y) {β : Path (f x) (f y)}
    (hβ : ∀ t, β t ∈ range T) (h : (α.map f.continuous).Homotopic β) :
    (∃ η : Path x y, (∀ t, ¬ IsPlanarAt (η t)) ∧ α.Homotopic η) ∨
      ∃ F : Circle × I ≃ₜ X, (F.symm x).2 = 0 ∧ (F.symm y).2 = 1 := by
  obtain ⟨γ₀, h₀, hb₀, rfl, hmax⟩ := exists_boundary_circle hX hx
  by_cases hy₀ : y ∈ range γ₀
  · obtain ⟨z, rfl⟩ := hy₀
    obtain ⟨η, hη⟩ := exists_homotopic_map hX h₀ hb₀ (hf _)
      (fun _ _ _ hl hl' => commute_of_forall_mem_range hT hl hl')
      (fun z => image_subset_range _ _ (hfA _ (hb₀ z))) α β hβ h
    exact .inl ⟨_, fun t => hb₀ _, hη⟩
  · obtain ⟨γ₁, h₁, hb₁, rfl, -⟩ := exists_boundary_circle hX hy
    have hd : Disjoint (range γ₀) (range γ₁) := disjoint_left.2 fun v hv hv' =>
      hy₀ (hmax _ (isPreconnected_range γ₁.continuous) (by rintro _ ⟨z, rfl⟩; exact hb₁ z) v hv' hv
        ⟨1, rfl⟩)
    have hli' : ∀ γ : C(Circle, X), Injective γ → IsLocallyInjective (f.comp γ) := fun γ hγ z => by
      obtain ⟨V, hV, hzV, hVi⟩ := hli (γ z)
      exact ⟨γ ⁻¹' V, hV.preimage γ.continuous, hzV, fun a ha b hb hab => hγ (hVi ha hb hab)⟩
    obtain ⟨a, b, ha, he⟩ := exists_zpow_circleClass_eq hT hA (hli' γ₀ h₀) (hli' γ₁ h₁)
      (fun z => hfA _ (hb₀ z)) (fun z => hfA _ (hb₁ z)) β hβ
    obtain ⟨rfl, rfl⟩ := eq_annulus_of_path hX h₀ h₁ hb₀ hb₁
      (fun hr => hy₀ (hr ▸ ⟨1, rfl⟩)) (hf _) α β h ha he
    obtain ⟨F, ε, δ, hF₀, hF₁⟩ := BordismPresentation.Markings.exists_cylinder_homeomorph hX
      γ₀.continuous γ₁.continuous h₀ h₁ hb₀ hb₁ hd
    exact .inr ⟨F, by rw [F.symm_apply_eq.2 (by rw [hF₀, one_zpow] : γ₀ 1 = F (1, 0))],
      by rw [F.symm_apply_eq.2 (by rw [hF₁, one_zpow] : γ₁ 1 = F (1, 1))]⟩

include hT in
/-- **The condition on simple arcs gives the condition on all paths** for a surface in a compact
orientable 3-manifold with a torus as boundary, if the surface is injective on fundamental groups
and its boundary circles have one slope. -/
theorem isBoundaryPi1Injective_of_arcs [T2Space M] [CompactSpace M]
    (hor : Canon.IsOrientableManifold 3 M) (hTr : range T = Canon.manifoldBoundary 3 M)
    {S : Set M} (hS : IsClosed S) (hflat : ∀ x ∈ S, ∃ e, Manifold3.IsSideChart S e ∧ x ∈ e.source)
    (hinj : Canon.IsPi1Injective S) (harc : Canon.IsBoundaryIncompressible S)
    (hrep : ∀ a ∈ T ⁻¹' S,
      (Canon.Slope.ofCoprime p q hpq).IsRepresentedBy (connectedComponentIn (T ⁻¹' S) a)) :
    Canon.IsBoundaryPi1Injective S := by
  have hM : TopManifold.IsTopologicalManifold 3 M := .ofOther hor.1
  have hSp := Manifold3.isProperSubmanifold_of_sideCharts hS hflat
  have hSm := hSp.isTopologicalManifold hM
  obtain ⟨D, τ, h, hτ, hfix, hh, hcl, -, hinjh, hS0, -, -, hDp, hD2, -⟩ :=
    Manifold3.exists_tubularBoundary hM hS hflat
  have hcov := Manifold3.TubularBoundary.isCoveringMap_proj hDp.2.1 hτ hfix hh hcl hinjh hS0
  have hfib {x y : D} := Manifold3.TubularBoundary.proj_eq_proj_iff hinjh hS0 (x := x) (y := y)
  have hsur := Manifold3.TubularBoundary.surjective_proj (h := h) hS0
  set pr : D → S := Manifold3.TubularBoundary.proj h hS0
  have hDm := hDp.isTopologicalManifold hM
  have : CompactSpace D := isCompact_iff_compactSpace.1 hDp.2.1.isCompact
  have : LocallyPathConnectedSpace D := hDm.toOther.locallyPathConnectedSpace
  intro a b ha hb α ⟨β, hβ, hαβ⟩
  obtain ⟨x, rfl⟩ := hsur a
  -- the component of the double
  obtain ⟨X, hXo, hXc, x, rfl⟩ : ∃ X : Set D, IsClopen X ∧ IsConnected X ∧ ∃ x₀ : X, x₀ = x :=
    ⟨connectedComponent x, ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩,
      isConnected_connectedComponent, ⟨x, mem_connectedComponent⟩, rfl⟩
  obtain ⟨y, α', rfl, hα'⟩ : ∃ (y : X) (α' : Path x y), pr y = b ∧ ∀ t, pr (α' t) = α t := by
    have h₀ : α.toContinuousMap 0 = pr x := α.source
    let Γ := hcov.liftPath α.toContinuousMap x h₀
    have hΓ0 : Γ 0 = x := hcov.liftPath_zero _ _ h₀
    have hΓp : ∀ t, pr (Γ t) = α t := fun t => congrFun (hcov.liftPath_lifts _ _ h₀) t
    have hmem : ∀ t, Γ t ∈ X := fun t =>
      (isPreconnected_range Γ.continuous).subset_isClopen hXo ⟨_, ⟨0, rfl⟩, hΓ0 ▸ x.2⟩ ⟨t, rfl⟩
    exact ⟨⟨Γ 1, hmem 1⟩, ⟨⟨fun t => ⟨Γ t, hmem t⟩, by fun_prop⟩, Subtype.ext hΓ0, rfl⟩,
      (hΓp 1).trans α.target, hΓp⟩
  have hprX : Continuous fun z : X => pr z := hcov.continuous.comp continuous_subtype_val
  obtain rfl : α'.map hprX = α := Path.ext (funext hα')
  have hloc : IsLocalHomeomorph fun z : X => pr z :=
    hcov.isLocalHomeomorph.comp hXo.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have : CompactSpace X := isCompact_iff_compactSpace.1 hXo.isClosed.isCompact
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 hXc
  have hXor : Canon.IsOrientableManifold 2 X := by
    obtain ⟨c, hc, -⟩ := hD2.toOther hM hDm
    have : Nonempty D := ⟨x⟩
    exact (Canon.isOrientableManifold_two_of_prod_real hDm.toOther (hor.of_isOpenEmbedding (hc.comp
      ((Homeomorph.refl D).prodCongr (orderIsoIooNegOneOne ℝ).toHomeomorph).isOpenEmbedding)))
        |>.of_isOpenEmbedding hXo.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨g, n, hXt⟩ := exists_isOfType hXor
  let f : C(X, M) := ⟨fun z => (pr z : M), continuous_subtype_val.comp hprX⟩
  have hf : ∀ z, Injective (FundamentalGroup.map f z) := fun z a b hab => by
    let i : C(X, D) := ⟨Subtype.val, continuous_subtype_val⟩
    let k : C(D, S) := ⟨pr, hcov.continuous⟩
    let l : C(S, M) := ⟨Subtype.val, continuous_subtype_val⟩
    have e : ∀ c, FundamentalGroup.map f z c =
        FundamentalGroup.map l (pr z) (FundamentalGroup.map k z (FundamentalGroup.map i z c)) :=
      fun c => (map_comp_apply l (k.comp i) z c).trans (congrArg _ (map_comp_apply k i z c))
    exact (map_subtypeVal_bijective_of_isClopen hXo z).1 (hcov.injective_path_homotopic_map _ _
      (hinj (pr z) ((e a).symm.trans (hab.trans (e b)))))
  have hXS (z : X) : z ∈ TopManifold.boundary 2 X ↔ pr z ∈ Canon.manifoldBoundary 2 S := by
    rw [← hSm.boundary_eq_other]
    exact (TopManifold.mem_boundary_iff_of_isLocalHomeomorph hloc z).symm
  have hplanar (z : X) : ¬ IsPlanarAt z ↔ pr z ∈ Canon.manifoldBoundary 2 S := by
    rw [← hXS, (TopManifold.IsTopologicalManifold.ofOther hXor.1).boundary_eq_other]
    exact Iff.rfl
  have hST (s : S) : s ∈ Canon.manifoldBoundary 2 S ↔ (s : M) ∈ range T := by
    rw [hTr, ← hSm.boundary_eq_other, ← hM.boundary_eq_other, hSp.mem_boundary_subtype_iff]
  rw [← hTr] at hβ
  have hfA : ∀ z : X, ¬ IsPlanarAt z → f z ∈ T '' (T ⁻¹' S) := fun z hz => by
    obtain ⟨t, ht⟩ := (hST _).1 ((hplanar z).1 hz)
    exact ⟨t, by rw [mem_preimage, ht]; exact (pr z).2, ht⟩
  have hli : IsLocallyInjective f := fun z => by
    obtain ⟨V, hV, hzV, hVi⟩ := hloc.isLocallyInjective z
    exact ⟨V, hV, hzV, fun a ha b hb hab => hVi ha hb (Subtype.ext hab)⟩
  rcases exists_homotopic_or_exists_cylinder hT hrep hXt hf hli hfA ((hplanar x).2 ha)
    ((hplanar y).2 hb) α' hβ hαβ with ⟨η, hη, hαη⟩ | ⟨F, hF0, hF1⟩
  · exact ⟨η.map hprX, fun t => (hplanar _).1 (hη t), hαη.map ⟨_, hprX⟩⟩
  · obtain ⟨⟨z, s⟩, rfl⟩ := F.surjective x
    obtain ⟨⟨w, r⟩, rfl⟩ := F.surjective y
    rw [F.symm_apply_apply] at hF0 hF1
    obtain rfl : s = 0 := hF0
    obtain rfl : r = 1 := hF1
    obtain ⟨u, v, c, hu, hv, hc, hcT, hno⟩ := exists_arc_of_cylinder hcov hτ hfix hfib
      (IsEmbedding.subtypeVal.comp F.isEmbedding) (by
        rwa [F.surjective.range_comp, Subtype.range_coe]) (b := Canon.manifoldBoundary 2 S)
      (fun y => by
        rw [comp_apply, ← hXS, ← mem_preimage, TopManifold.preimage_boundary F,
          TopManifold.boundary_circle_prod_unitInterval]
        rfl)
      (f := Subtype.val) continuous_subtype_val (fun s hs => (hST s).1 hs)
      ⟨⟨F.symm ∘ α', by fun_prop⟩, by simp, by simp⟩ hβ (by
        refine Eq.subst (motive := fun c => Path.Homotopic c β) (Path.ext (funext fun t => ?_)) hαβ
        exact congrArg (fun v : X => (pr v : M)) (F.apply_symm_apply (α' t)).symm)
    refine absurd (harc.exists_boundary_path u v hu hv c hc ?_) hno
    rwa [← hTr]

end Published.Links.BoundarySlope
