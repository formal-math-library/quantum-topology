/-
Isomorphisms of stable maps and the obstructions of maps with discs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.JoinCovers
import Canon.Lemmas.GromovWitten.FixedMaps.MarkAction

/-!
# Isomorphisms and the obstructions of maps with discs

An isomorphism of the closed parts of two maps with discs carries the covers of the one curve to
covers of the other, and sections to sections.  So it gives an isomorphism of the obstruction
groups.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.IsIso.mapCover`: the image of a cover.
* `GromovWitten.FixedMaps.StableMap.IsIso.pullClasses`: the pull-back of obstructions.

## Main results

* `GromovWitten.FixedMaps.StableMap.IsIso.residueAt_pull`: the pull-back keeps residues.
-/

open Filter Function Module RiemannSurface Set Topology
open StableMappingClass.Moduli TopologicalRecursion
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps.StableMap.IsIso

variable {g h n d : ℕ} {F F' : StableMap g (h + n) d}
  {H : Biholomorph F.curve.carrier F'.curve.carrier} (hH : F.IsIso F' H)

/-- The **image of a cover** under an isomorphism. -/
def mapCover (C : NodeCover F) : NodeCover F' where
  fst := C.fst.map H.toEquiv.toEmbedding
  snd := C.snd.map H.toEquiv.toEmbedding
  disjoint := (Finset.disjoint_map _).2 C.disjoint
  disjoint_fst := by
    rw [Finset.coe_map, disjoint_right]
    rintro _ ⟨x, hx, rfl⟩ hx'
    exact disjoint_right.1 C.disjoint_fst hx (hH.mem_branches_iff.1 hx')
  disjoint_snd := by
    rw [Finset.coe_map, disjoint_right]
    rintro _ ⟨x, hx, rfl⟩ hx'
    exact disjoint_right.1 C.disjoint_snd hx (hH.mem_branches_iff.1 hx')
  mark_mem j := Finset.mem_map.2 ⟨_, C.mark_mem j, hH.2.1 _⟩
  exists_mem_fst y := by
    obtain ⟨x, rfl⟩ := H.toEquiv.surjective y
    obtain ⟨p, hp, hpx⟩ := C.exists_mem_fst x
    exact ⟨_, Finset.mem_map_of_mem _ hp,
      H.mdifferentiable_toFun.continuous.mapsTo_connectedComponent x hpx⟩
  exists_mem_snd y := by
    obtain ⟨x, rfl⟩ := H.toEquiv.surjective y
    obtain ⟨p, hp, hpx⟩ := C.exists_mem_snd x
    exact ⟨_, Finset.mem_map_of_mem _ hp,
      H.mdifferentiable_toFun.continuous.mapsTo_connectedComponent x hpx⟩

include hH in
/-- The pull-back of a section with poles is one. -/
theorem pullPolar_mem {l : ℤ} {S : Set F.curve.carrier} {S' : Set F'.curve.carrier}
    (hS : H.toEquiv ⁻¹' S' ⊆ S) {v : Bool → F'.curve.carrier → ℂ}
    (hv : v ∈ polarSections F'.curve.node F'.toFun l S') :
    (fun b => v b ∘ H.toEquiv) ∈ polarSections F.curve.node F.toFun l S := by
  have h1 (y) : F'.toFun (H.toEquiv y) = F.toFun y := hH.2.2 y
  refine ⟨fun b y => ⟨fun hb => ?_, fun hb => (hv.1 b _).2 ((h1 y).trans hb)⟩,
    fun y z hz hy => hv.2.1 _ z hz ((h1 y).trans hy), fun b k => ?_⟩
  · have h2 := (hv.1 b (H.toEquiv y)).1 ((h1 y).trans_ne hb)
    exact ⟨h2.1.comp_mdifferentiable H.mdifferentiable_toFun,
      fun hy => (h2.2 fun h => hy (hS h)).comp y (H.mdifferentiable_toFun y)⟩
  · obtain ⟨k', hk'⟩ : s(H.toEquiv (F.curve.node k).1, H.toEquiv (F.curve.node k).2) ∈
        F'.curve.nodePairs := hH.1 ▸ ⟨_, ⟨k, rfl⟩, rfl⟩
    obtain ⟨h3, h4⟩ | ⟨h3, h4⟩ := Sym2.eq_iff.1 hk'
    · exact (congrArg (v b) h3).symm.trans ((hv.2.2 b k').trans (congrArg (v b) h4))
    · exact (congrArg (v b) h4).symm.trans ((hv.2.2 b k').symm.trans (congrArg (v b) h3))

include hH in
/-- **The pull-back keeps the residues** of the products of sections and differentials. -/
theorem residueAt_pull {l : ℤ} {S R : Set F'.curve.carrier} (hS : S.Finite)
    {v : Bool → F'.curve.carrier → ℂ} (hv : v ∈ polarSections F'.curve.node F'.toFun l R)
    {θ : Bool → atlas ℂ F'.curve.carrier → ℂ → ℂ}
    (hθ : θ ∈ markForms F'.curve.node F'.toFun (-l) S) {x : F.curve.carrier}
    (hx : x ∉ branches F.curve.node) :
    residueAt (lineProduct F.toFun (fun b => v b ∘ H.toEquiv) fun b => pullForm H.toEquiv (θ b)) x =
      residueAt (lineProduct F'.toFun v θ) (H.toEquiv x) := by
  set e := chartMem x
  set e' := chartMem (H.toEquiv x)
  set J := H.toEquiv ∘ e.1.symm
  have hz : chartAt ℂ x x ∈ e.1.target := mem_chart_target ℂ x
  have hJ : ∀ w ∈ e.1.target, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J w := fun w hw =>
    (H.mdifferentiable_toFun _).comp w (mdifferentiableAt_atlas_symm e.2 hw)
  have hJx : J (chartAt ℂ x x) = H.toEquiv x :=
    congrArg H.toEquiv ((chartAt ℂ x).left_inv (mem_chart_source ℂ x))
  have he' : J (chartAt ℂ x x) ∈ e'.1.source := hJx ▸ mem_chart_source ℂ _
  refine (residue_congr ?_).trans (residue_comp_mul_deriv (f := lineProduct F'.toFun v θ e')
    (RiemannSurface.analyticAt_chart_comp (Filter.eventually_of_mem
      (e.1.open_target.mem_nhds hz) hJ) he')
    (congrArg e'.1 hJx) (deriv_chart_comp_ne_zero e.1.open_target hz hJ (fun w hw w' hw' h =>
      e.1.symm.injOn hw hw' (H.toEquiv.injective h)) he')
    (meromorphicAt_markProduct F'.mdifferentiable.continuous hS hv hθ
      fun h => hx (hH.mem_branches_iff.1 h)))
  filter_upwards [nhdsWithin_le_nhds (e.1.open_target.mem_nhds hz), nhdsWithin_le_nhds
    ((hJ _ hz).continuousAt.eventually (e'.1.open_source.mem_nhds he'))] with w h1 h2
  have h3 : e'.1.symm ((e'.1 ∘ J) w) = J w := e'.1.left_inv h2
  have h4 : frameAt F'.toFun (J w) = frameAt F.toFun (e.1.symm w) := by
    rw [frameAt, frameAt, ← hH.2.2]
    rfl
  have h5 (b : Bool) : pullForm H.toEquiv (θ b) e w =
      θ b e' ((e'.1 ∘ J) w) * deriv (e'.1 ∘ J) w := by
    rw [pullForm_apply, indicator_of_mem h1, tensorAlong_eq (isTensorAt_of_mem_formsOn (hθ.1 b) _)
      (hJ w h1) h2, zpow_one]
    rfl
  rw [lineProduct, lineProduct, h3, h4, h5, mul_assoc]
  rfl

theorem preimage_fst_mapCover (C : NodeCover F) :
    H.toEquiv ⁻¹' (hH.mapCover C).fst = (C.fst : Set F.curve.carrier) :=
  (congrArg _ (Finset.coe_map _ _)).trans (preimage_image_eq _ H.toEquiv.injective)

theorem preimage_snd_mapCover (C : NodeCover F) :
    H.toEquiv ⁻¹' (hH.mapCover C).snd = (C.snd : Set F.curve.carrier) :=
  (congrArg _ (Finset.coe_map _ _)).trans (preimage_image_eq _ H.toEquiv.injective)

/-- The pull-back of sections over the intersection of the two open sets. -/
def pullOverlap (C : NodeCover F) : OverlapSections (hH.mapCover C) →ₗ[ℝ] OverlapSections C where
  toFun p := (fun i => ⟨fun b => (p.1 i).1 b ∘ H.toEquiv, hH.pullPolar_mem (preimage_union.trans
    (congrArg₂ _ (hH.preimage_fst_mapCover C) (hH.preimage_snd_mapCover C))).le (p.1 i).2⟩, p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (P Q : ℕ) (ε : ℝ) (μ : Fin h → ℕ)

theorem innerSections_le_comap_pullOverlap (C : NodeCover F) :
    innerSections (hH.mapCover C) ≤ (innerSections C).comap (hH.pullOverlap C) :=
  fun p hp => ⟨fun i => hH.pullPolar_mem (hH.preimage_fst_mapCover C).le (hp.1 i),
    fun j => (hp.2 j).imp fun _ h => ⟨h.1, h.2.1, fun i =>
      (congrArg ((p.1 i).1 false) (hH.2.1 _)).trans (h.2.2 i)⟩⟩

theorem outerSections_le_comap_pullOverlap (C : NodeCover F) :
    outerSections (hH.mapCover C) P Q ε μ ≤ (outerSections C P Q ε μ).comap (hH.pullOverlap C) :=
  fun _ hp => ⟨fun i => hH.pullPolar_mem (hH.preimage_snd_mapCover C).le (hp.1 i), hp.2⟩

/-- The **pull-back of the classes** of a cover. -/
def pullObstructions (C : NodeCover F) :
    JoinObstructions (hH.mapCover C) P Q ε μ →ₗ[ℝ] JoinObstructions C P Q ε μ :=
  Submodule.mapQ _ _ (hH.pullOverlap C) (sup_le
    ((hH.innerSections_le_comap_pullOverlap C).trans (Submodule.comap_mono le_sup_left))
    ((hH.outerSections_le_comap_pullOverlap P Q ε μ C).trans (Submodule.comap_mono le_sup_right)))

/-- The **pull-back of the cohomology classes** `H¹(Σ)`. -/
def pullClasses : joinClasses F' P Q ε μ →ₗ[ℝ] joinClasses F P Q ε μ :=
  ((LinearMap.pi fun C => hH.pullObstructions P Q ε μ C ∘ₗ LinearMap.proj (hH.mapCover C)) ∘ₗ
    Submodule.subtype _).codRestrict _ fun x C C' hC => by
      have hC' : hH.mapCover C ≤ hH.mapCover C' :=
        ⟨Finset.map_subset_map.2 hC.1, Finset.map_subset_map.2 hC.2⟩
      refine Eq.trans ?_ (congrArg (hH.pullObstructions P Q ε μ C') (x.2 _ _ hC'))
      obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective _ (x.1 (hH.mapCover C))
      change JoinObstructions.restrict P Q ε μ hC (hH.pullObstructions P Q ε μ C (x.1 _)) = _
      rw [← hp]
      rfl

end GromovWitten.FixedMaps.StableMap.IsIso
