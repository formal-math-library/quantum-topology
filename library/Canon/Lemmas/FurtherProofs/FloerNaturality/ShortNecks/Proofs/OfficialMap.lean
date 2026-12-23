/-
The chain map of an official stabilisation on a short neck.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.StabilisationInverse
import Canon.Lemmas.FurtherProofs.FloerNaturality.PositiveCurves.Proofs.JoinedTransport
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.CopiedPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlacedMarking

/-!
# Official stabilisations on short necks

The chain map of a stabilisation of vertices with a long neck is `x ↦ x × {c}` for all regular paths
near a short neck to which the path of the connected sum is joined, followed by the identification
of their complexes with that of the new vertex.

## Main definitions

* `FurtherProofs.FloerNaturality.neckMap`: the map of chains `x ↦ x × {c}`.

## Main results

* `FurtherProofs.FloerNaturality.homMk_stabilisation`: the chain map of the stabilisation.
-/

open CategoryTheory Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality FloerTheory.NaturalityStabilisation
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A map is a chain map when its composite with a surjective chain map is one. -/
theorem isEquivariantChainMap_of_comp {R M M' M'' : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
    {U δ : Module.End R M} {U' δ' : Module.End R M'} {U'' δ'' : Module.End R M''}
    {φ : M →ₗ[R] M'} {ψ : M' →ₗ[R] M''} {χ : M →ₗ[R] M''} (hφ : IsEquivariantChainMap U δ U' δ' φ)
    (hs : Surjective φ) (hχ : IsEquivariantChainMap U δ U'' δ'' χ) (h : χ = ψ ∘ₗ φ) :
    IsEquivariantChainMap U' δ' U'' δ'' ψ := by
  subst h
  have key : ∀ {A : Module.End R M} {A' : Module.End R M'} {A'' : Module.End R M''},
      φ ∘ₗ A = A' ∘ₗ φ → (ψ ∘ₗ φ) ∘ₗ A = A'' ∘ₗ ψ ∘ₗ φ → ψ ∘ₗ A' = A'' ∘ₗ ψ :=
    fun {A A' A''} h1 h2 => (LinearMap.cancel_right hs).1 <| by
      rw [LinearMap.comp_assoc, ← h1, ← LinearMap.comp_assoc, h2, LinearMap.comp_assoc]
  exact ⟨key hφ.1 hχ.1, key hφ.2 hχ.2⟩

/-- Equal chain maps have one morphism. -/
theorem homMk_congr {R : Type*} [CommRing R] {C C' : VariableComplex R}
    {φ ψ : C.carrier →ₗ[R] C'.carrier}
    (hφ : IsEquivariantChainMap C.variableMap C.differential C'.variableMap C'.differential φ)
    (hψ : IsEquivariantChainMap C.variableMap C.differential C'.variableMap C'.differential ψ)
    (h : φ = ψ) : VariableComplex.homMk φ hφ = VariableComplex.homMk ψ hψ := by
  subst h
  rfl

section Copies

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : PointedDiagram} {S : Set D.Generator}

/-- The regular paths near a path whose discs have positive index. -/
def PositiveDatum.near (q : PositiveDatum S) : Filter (LowPath q.data 3 S q.surface) :=
  (nhds (X := EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace q.surface.Carrier D.d))
    q.path).comap Subtype.val

instance (q : PositiveDatum S) : q.near.NeBot :=
  Filter.comap_neBot fun _ hO => exists_lowPath_mem S q.isPath hO

variable {m : Fin D.k} {f : Flavour} {hk : D.k = 1} {hS : IsClassClosed D S}
  {hord : HasDomainOrder D S}

/-- The identification with a copy is the identity of the chains. -/
theorem IsCopy.isIdentityTransport {X Y : MarkedSurface D.Surface} {r : PathDatum S X}
    {r' : PathDatum S Y} (h : IsCopy r.2.1 r'.2.1) : IsIdentityTransport m f hk hS hord r r' :=
  transport_eq_homMk_id_of_intertwinesPaths m f hk hS hord h.holomorphic copyMap_map
    h.intertwinesPaths

/-- Near a path that is joined to a copy of a regular path the identifications with the latter are
the identity of the chains. -/
theorem PositiveDatum.IsJoined.eventually_isIdentityTransport {p q : PositiveDatum S}
    (h : p.IsJoined q) {Y : MarkedSurface D.Surface} {r : PathDatum S Y}
    (hr : IsCopy r.2.1 p.path) : ∀ᶠ r' in q.near,
      IsIdentityTransport m f hk hS hord r (⟨q.data, r'⟩ : PathDatum S q.surface) := by
  obtain ⟨O, hO, O', hO', hOO⟩ := h.isIdentityNear m f hk hS hord
  exact Filter.mem_comap.2 ⟨O', hO', fun r' hr' => IsIdentityTransport.trans
    (IsCopy.isIdentityTransport (r' := ⟨p.data, p.path, p.isPath, hr.isLowRegular r.2.2.2⟩) hr)
    (hOO ⟨p.path, p.isPath, hr.isLowRegular r.2.2.2⟩ r' (mem_of_mem_nhds hO) hr')⟩

end Copies

/-- The map of chains `[x, i] ↦ [x × {c}, i]` to the stabilised diagram of a neck. -/
def neckMap {D : PointedDiagram} (N : NeckPlace D) {c : BoundaryCoordinates D.Surface 1} {l : ℝ}
    (hc : IsShrunkCoordinate c N.coord l) (S : Set D.Generator) (f : Flavour) :
    (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (N.generators hc S × f.levels →₀ ZMod 2) :=
  relabel (ZMod 2) f.levels
    ((modelGenerator hc.target (disjoint_source_of_shrunk hc N.disjoint)).image S)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {n n' : FloerVertex X f s} {hd : 0 < n.diagram.genus + 1 - 1}
  {K : StabilisationDatum n.diagram n.path} {ε : Ioo (0 : ℝ) (1 / 4)}
  {J' : n'.diagram.StructurePath} {h : K.ConnectedSum ε ≃ₜ n'.diagram.Surface}
  (hp : K.IsPlacedBy ε n'.diagram J' h) (hlong : IsLongNeck K ε s J')
  {N : NeckPlace (AnalyticBridge.pointed n.diagram hd)} {l : ℝ}
  {c : BoundaryCoordinates n.diagram.Surface 1} (hc : IsShrunkCoordinate c N.coord l)
  {φ : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ K.ConnectedSum ε}
  (hold : ∀ x ∉ (N.coord.coord 0).source, φ (oldMap c x) = K.oldPart ε x)
  (hlower : (φ ∘ newMap c) '' range torusLower = K.newPart ε '' range K.lowerCircle)
  (hupper : (φ ∘ newMap c) '' range torusUpper = K.newPart ε '' range K.upperCircle)
  {S : Set (AnalyticBridge.pointed n.diagram hd).Generator}
  (hS : ∀ x, x ∈ S ↔ ∃ y : n.diagram.spinGenerators s, y.1.1 = x.1)
  {κ : (N.model hc).Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface}
  (hκ : ∀ y, κ y = h (φ y)) (H : IsDiagramMarking (N.model hc) n'.diagram κ)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hp hκ in
/-- The stretched path is a copy of that of the connected sum. -/
theorem isCopy_of_isPlacedBy (ho : IsOrientationPreservingOn φ univ) :
    IsCopy (S := (N.model hc).Surface) (Z := H.surface) (Z' := ⟨K.ConnectedSum ε, φ, ho⟩)
      (d := (N.model hc).d) (H.path J') (K.path ε) := by
  refine IsCopy.of_intertwinesPaths (κ := h.symm) ⟨hp.2.1, hp.1⟩ (fun y => ?_) ?_
  · exact (congrArg h.symm (hκ y)).trans (h.symm_apply_apply _)
  · have e : n'.diagram.genus + 1 - 1 = n.diagram.genus + 1 := H.points_eq
    exact (H.intertwinesPaths J').comp (hp.2.2.1.symm
        (exists_diffeomorph_carries_of_mdifferentiable hp.1 hp.2.1 e))
      (exists_diffeomorph_carries_of_mdifferentiable (h := Homeomorph.refl n'.diagram.Surface)
        mdifferentiable_id mdifferentiable_id e)
      (exists_diffeomorph_carries_of_mdifferentiable hp.2.1 hp.1 e.symm)

include hlong in
/-- **The official stabilisation on a short neck.**  When the path of the connected sum is joined to
a path `q` of a short neck, the chain map of the stabilisation is `x ↦ x × {c}` for all regular
paths near `q`, followed by the identification of their complexes with that of the new vertex. -/
theorem homMk_stabilisation {p q : PositiveDatum (N.generators hc S)} (hj : p.IsJoined q)
    (hcopy : IsCopy (H.path J') p.path)
    {ψ : n.Chains →ₗ[ZMod 2] n'.Chains} (hψ : IsStabilisationChainMap n n' K ε J' ψ)
    (hψ' : IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential ψ)
    (H₀ : IsDiagramMarking (AnalyticBridge.pointed n.diagram hd) n.diagram
      (Diffeomorph.refl 𝓘(ℝ, ℂ) n.diagram.Surface ∞))
    (m : Fin (N.model hc).k) (hk : (N.model hc).k = 1)
    (hS' : IsClassClosed (N.model hc) (N.generators hc S))
    (hord : HasDomainOrder (N.model hc) (N.generators hc S)) :
    ∀ᶠ r : LowPath q.data 3 (N.generators hc S) q.surface in q.near, ∃ hσ,
      VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n') ψ hψ' ≫
          (H.vertexIso (readsGenerators_of_isPlacedBy hp hc hold hlower hupper hS hκ H) m).hom =
        (H₀.vertexIso (n := n) (readsGenerators_refl hS) (0 : Fin 1)).hom ≫
          VariableComplex.homMk (C := lowComplex (D := AnalyticBridge.pointed n.diagram hd)
            (0 : Fin 1) f S H₀.surface (H₀.vertexDatum S).2.1)
          (C' := lowComplex m f (N.generators hc S) q.surface r.1) (neckMap N hc S f) hσ ≫
          (transport (D := N.model hc) m f hk hS' hord
            (⟨q.data, r⟩ : PathDatum (N.generators hc S) q.surface)
            (H.vertexDatum (N.generators hc S))).hom := by
  obtain ⟨hε, h', _, -, hp', rfl, -, T, L, hL, hreg, hhom⟩ := hψ
  have hread := readsGenerators_of_isPlacedBy hp hc hold hlower hupper hS hκ H
  -- the stretched path over the marked surface
  obtain ⟨A, hA⟩ := H.exists_data
  have hlow : IsLowRegular (D := markedDiagram (N.model hc) H.surface) 3
      (markedGenerator (N.model hc) H.surface '' N.generators hc S) (H.path J') :=
    H.isLowRegular (isLowRegular_of_isLongNeck hlong H.genus_pos (by norm_num)
      ENNReal.ofNat_ne_top) fun x hx => let ⟨y, hy⟩ := (hread x).1 hx; ⟨y.1, y.2, hy⟩
  have hJ' := hA _ hlong.2.1
  filter_upwards [hj.eventually_isIdentityTransport (m := m) (f := f) (hk := hk) (hS := hS')
    (hord := hord) (r := ⟨A, H.path J', hJ', hlow⟩) hcopy] with r hr
  obtain ⟨hid, hr⟩ := hr
  -- the chain maps
  obtain ⟨σ, ⟨-, _, h'', hp'', hσ⟩, -⟩ :=
    existsUnique_isStabilisationMap_of_isLongNeck n (f := f) hlong
  obtain ⟨cc, hcc, -⟩ := exists_bijective_continuationChainMap (f := f) hlong hL hreg
  obtain ⟨e₀, he₀⟩ := exists_generatorEquiv hp
  let e : n.diagram.spinGenerators s ≃ n'.diagram.spinGenerators s := e₀.subtypeEquiv fun x =>
    CrossingClass.mem_spinGenerators_iff_of_appendsCrossing hp s ((he₀ x _).2 rfl)
  have he : ∀ {g : K.ConnectedSum ε ≃ₜ n'.diagram.Surface}, K.IsPlacedBy ε n'.diagram J' g →
      levelMap (pointCoefficient fun (x : n.diagram.spinGenerators s)
        (y : n'.diagram.spinGenerators s) => K.AppendsCrossing ε g x.1.1 y.1.1) f.levels =
      relabel (ZMod 2) f.levels e := fun {g} hg' =>
    levelMap_pointCoefficient_equiv e (fun x y => ((appendsCrossing_iff hg' hp x.1 y.1.1).trans
      (he₀ x.1 y.1)).trans ⟨fun hy => Subtype.ext hy, fun hy => congrArg Subtype.val hy⟩) f.levels
  have ha : IsEquivariantChainMap n.chainU n.chainDifferential
      (lowerLevel (ZMod 2) (n'.diagram.spinGenerators s) f.levels)
      (levelDifferential (spinCount n'.diagram s J') f.levels) (relabel (ZMod 2) f.levels e) := by
    rw [← he hp'']
    exact ⟨hσ.2.1, hσ.1⟩
  have hcont : IsEquivariantChainMap (lowerLevel (ZMod 2) (n'.diagram.spinGenerators s) f.levels)
      (levelDifferential (spinCount n'.diagram s J') f.levels) n'.chainU n'.chainDifferential
      (continuationChainMap n'.diagram f s L) := ⟨hcc.2.1, hcc.1⟩
  have hhom' : n.AreHomotopic n' ψ
      (continuationChainMap n'.diagram f s L ∘ₗ relabel (ZMod 2) f.levels e) := by
    rw [← he hp']
    exact hhom
  have E1 : VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n') ψ hψ' =
      VariableComplex.homMk (C := vertexComplex n) (C' := spinComplex n'.diagram f s J') _ ha ≫
        VariableComplex.homMk (C := spinComplex n'.diagram f s J') (C' := vertexComplex n') _
          hcont :=
    (VariableComplex.homMk_eq_iff hψ' (hcont.comp ha)).2 hhom'
  have E2 := H.homMk_continuation hread (m := m) hk (hord.isDiscSetting hS') hlong.2.1
    n'.mem_generic.1 ⟨hJ', hlow⟩ (H.vertexDatum (N.generators hc S)).2.2 hL hreg.1 hcont
  -- the generators
  obtain ⟨e₁, he₁⟩ := H.exists_spinEquiv hread
  obtain ⟨e₂, he₂⟩ := H₀.exists_spinEquiv (readsGenerators_refl hS)
  have hgen : relabel (ZMod 2) f.levels e₁ ∘ₗ relabel (ZMod 2) f.levels e =
      neckMap N hc S f ∘ₗ relabel (ZMod 2) f.levels e₂ := by
    have hx : ∀ x, e₁ (e x) = (modelGenerator hc.target
        (disjoint_source_of_shrunk hc N.disjoint)).image S (e₂ x) := fun x => by
      have h1 : x.1.1 = (e₂ x).1.1 := (carries_id_iff _ _).1 ((he₂ x _).2 rfl)
      refine ((he₁ (e x) _).1 ?_).symm
      have h2 := carries_modelGenerator_of_appendsCrossing hc hold hlower hupper (x := (e₂ x).1)
        (g := h) (x' := (e x).1.1) (h1 ▸ (he₀ x.1 _).2 rfl)
      rwa [show h ∘ φ = κ from funext fun y => (hκ y).symm] at h2
    rw [neckMap, ← Finsupp.lmapDomain_comp, ← Finsupp.lmapDomain_comp]
    exact congrArg (Finsupp.lmapDomain _ _) (funext fun p => Prod.ext (hx p.1) rfl)
  have hm₁ : complexMap n'.diagram f s κ (N.generators hc S) = relabel (ZMod 2) f.levels e₁ :=
    levelMap_pointCoefficient_equiv e₁ he₁ f.levels
  have hm₂ : complexMap (Q := AnalyticBridge.pointed n.diagram hd) n.diagram f s id S =
      relabel (ZMod 2) f.levels e₂ := levelMap_pointCoefficient_equiv e₂ he₂ f.levels
  rw [← hm₁, ← hm₂] at hgen
  have h1 := H.isEquivariantChainMap_complexMap (f := f) hread m J'
  have h2 := H₀.isEquivariantChainMap_complexMap (f := f) (readsGenerators_refl hS) (0 : Fin 1)
    n.path
  have hσ := isEquivariantChainMap_of_comp h2.1 h2.2.2 (hid.comp (h1.1.comp ha)) hgen
  refine ⟨hσ, ?_⟩
  let v := H.vertexDatum (N.generators hc S)
  let j : PathDatum (N.generators hc S) H.surface := ⟨A, H.path J', hJ', hlow⟩
  let r' : PathDatum (N.generators hc S) q.surface := ⟨q.data, r⟩
  have E3 :
      VariableComplex.homMk (C := vertexComplex n) (C' := spinComplex n'.diagram f s J') _ ha ≫
      (H.complexIso hread m J').hom ≫ (transport m f hk hS' hord j r').hom =
      (H₀.vertexIso (n := n) (readsGenerators_refl hS) (0 : Fin 1)).hom ≫
        VariableComplex.homMk (C := lowComplex (D := AnalyticBridge.pointed n.diagram hd)
          (0 : Fin 1) f S H₀.surface (H₀.vertexDatum S).2.1)
          (C' := lowComplex m f (N.generators hc S) q.surface r.1) (neckMap N hc S f) hσ := by
    rw [hr]
    exact homMk_congr (C := vertexComplex n)
      (C' := lowComplex m f (N.generators hc S) q.surface r.1) (hid.comp (h1.1.comp ha))
      (hσ.comp h2.1) hgen
  have E4 : pathIso m f hk (hord.isDiscSetting hS') j v =
      transport m f hk hS' hord j r' ≪≫ transport m f hk hS' hord r' v :=
    (transport_eq_pathIso m f hk hS' hord j v).symm.trans
      (transport_trans m f hk hS' hord j r' v).symm
  have E5 : (H.complexIso hread m J').hom ≫ (pathIso m f hk (hord.isDiscSetting hS') j v).hom =
      ((H.complexIso hread m J').hom ≫ (transport m f hk hS' hord j r').hom) ≫
        (transport m f hk hS' hord r' v).hom := by
    rw [E4, Iso.trans_hom, Category.assoc]
  rw [E1, Category.assoc]
  refine (congrArg (VariableComplex.homMk (C := vertexComplex n)
    (C' := spinComplex n'.diagram f s J') _ ha ≫ ·) (E2.trans E5)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (transport m f hk hS' hord r' v).hom) E3).trans (Category.assoc _ _ _))

end FurtherProofs.FloerNaturality

end
