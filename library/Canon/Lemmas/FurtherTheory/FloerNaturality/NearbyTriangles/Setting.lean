/-
The data of a multi-diagram carried to the nearby surfaces of a trivialised family, and the
families over the triangle carried back from there.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Pushforward
import Canon.Lemmas.FloerAnalysis.CONT.FamilyLift
import Canon.Lemmas.FloerAnalysis.CONT.Family.LocalEquivalence
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnergy

/-!
# Triangles for nearby complex structures

Let `T a` be surfaces with the area form of the surface of a multi-diagram, and let `Φ a` identify
the symmetric products, as in `IsTrivialisedFamily`.  The diagram and its data have images on
`T a`.  A family over the triangle for these data is carried back by `Φ a` to one on the symmetric
product of the fixed surface that is nearly symmetric but for the complex structure on `V`, which
is the one carried back.  So the triangles for all parameters are maps to one space with their
edges on the same tori.

## Main definitions

* `pullbackFamily`: the family that a diffeomorphism carries to a given one.
* `IsNearlySymmetricThrough`, `IsTriangleFamilyThrough`: the paths and the families over the
  triangle that are carried to nearly symmetric ones.
* `diagramAt`, `dataAt`: the diagram on `T a` and its data.

## Main results

* `isNearlySymmetricThrough_iff`: paths for the two data.
* `isTriangleFamilyThrough_pullbackFamily`, `isTriangleFamily_pullbackFamily_symm`: families.
-/

open scoped Manifold ContDiff Topology
open Set Function FloerAnalysis HeegaardFloer HeegaardFloer.ModuliTransport SymmetricProductSpace

noncomputable section

namespace FurtherTheory.FloerNaturality

section Through

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  (φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace S' d)

/-- The family over the triangle that the diffeomorphism `φ` carries to `K`. -/
def pullbackFamily (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) :
    EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) :=
  fun z => pullbackPath φ (fun _ => K z) 0

variable {φ} in
/-- The diffeomorphism carries the pulled back family to the given one. -/
theorem mfderiv_pullbackFamily
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) (z : ℂ)
    (x : SymmetricProductSpace S d) (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ x (pullbackFamily φ K z x v) =
      K z (φ x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ x v) :=
  intertwines_pullbackPath φ (fun _ => K z) 0 x v

variable {φ} in
/-- The pullback of a smooth family is smooth. -/
theorem contMDiffOn_pullbackFamily
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)} {O : Set ℂ}
    (hK : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun p : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d) =>
        (⟨p.2.1, K p.1 p.2.1 p.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d))) (O ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun p : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨p.2.1, pullbackFamily φ K p.1 p.2.1 p.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (O ×ˢ univ) := by
  have h₁ : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent)
      (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) ∞
      (Prod.map (id : ℂ → ℂ) (tangentMap 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ)) :=
    contMDiff_id.prodMap (φ.contMDiff.contMDiff_tangentMap le_rfl)
  refine ((φ.symm.contMDiff.contMDiff_tangentMap le_rfl).comp_contMDiffOn
    (hK.comp h₁.contMDiffOn fun a ha => ⟨ha.1, mem_univ _⟩)).congr fun a _ => ?_
  obtain ⟨z, ⟨x, v⟩⟩ := a
  have key : ∀ (b c : SymmetricProductSpace S d) (_ : b = c) (w : Fin d → ℂ),
      (⟨b, w⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) = ⟨c, w⟩ := by
    rintro b c rfl w
    rfl
  refine (key _ _ (φ.symm_apply_apply x).symm _).trans
    (congrArg (Bundle.TotalSpace.mk (φ.symm (φ x))) ?_)
  refine (mfderiv_mfderiv_symm φ.symm x (pullbackFamily φ K z x v)).symm.trans ?_
  exact congrArg (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ.symm (φ x))
    (mfderiv_pullbackFamily K z x v)

/-- The path `J` on `Sym^d(S)` is *nearly symmetric through* the diffeomorphism `φ` to
`Sym^d(S')`: it is smooth, with almost complex structures that tame the form of `g` off `V` and
are on `V` the complex structure carried back by `φ`. -/
structure IsNearlySymmetricThrough (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) : Prop where
  /-- The structures are almost complex and depend smoothly on the time. -/
  isAlmostComplexPath : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J
  /-- On `V` they are the complex structure carried back. -/
  eq_pullback : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, J s x =
    pullbackPath φ (complexStructurePath (SymmetricProductSpace S' d)) s x
  /-- Off `V` they tame the form. -/
  tames : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V →
    ∀ v w : Fin d → ℂ, v ≠ 0 → mkDeriv p w = J s (SymmetricProductSpace.mk p) (mkDeriv p v) →
    0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k)

/-- The family `K` over the triangle is *nearly symmetric through* the diffeomorphism `φ`, with
the paths `Jab`, `Jbc`, `Jac` at the vertices and corner size `R`. -/
structure IsTriangleFamilyThrough (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x)
    (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (R : ℝ)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) : Prop where
  /-- The family is smooth off the vertices. -/
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
    (fun p : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
      (⟨p.2.1, K p.1 p.2.1 p.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
    (puncturedTriangle ×ˢ univ)
  /-- Its members are nearly symmetric through `φ`. -/
  isNearlySymmetricThrough : ∀ z ∈ puncturedTriangle,
    IsNearlySymmetricThrough φ V g fun _ => K z
  /-- At `-i` it is the first path. -/
  incoming : ∀ z ∈ puncturedTriangle, z ∈ incomingEnd R → K z = Jab (stripCoordinate z)
  /-- At `-1` it is the second path. -/
  corner : ∀ z ∈ puncturedTriangle, Complex.I * z ∈ incomingEnd R →
    K z = Jbc (stripCoordinate (Complex.I * z))
  /-- At `i` it is the third path. -/
  outgoing : ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd R → K z = Jac (stripCoordinate z)

end Through

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ a : P} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W)

/-- The multi-diagram on the surface `T a`. -/
abbrev diagramAt (ha : a ∈ U) : MultiDiagram N :=
  imageDiagram D (h a) (hF.isOrientationPreservingOn ha Δ.data_conditions.2.2.2)

include hF in
/-- The image of a set that contains `V` and misses the torus of some circles misses the torus of
their images. -/
theorem disjoint_image_torus (ha : a ∈ U) (hWV : W ⊆ Δ.nearDiagonal)
    {V : Set (SymmetricProductSpace D.Surface D.d)} (hV : Δ.nearDiagonal ⊆ V)
    {c : Fin D.d → Circle → D.Surface} (hc : Disjoint V (torus (range ∘ c))) :
    Disjoint (Φ a '' V) (torus (range ∘ fun k => h a ∘ c k)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨q, hq, hqx⟩
  choose s hs using hq
  have hq' : q = fun k => h a (c k (s k)) := funext fun k => (hs k).symm
  have hp : SymmetricProductSpace.mk (fun k => c k (s k)) ∈ torus (range ∘ c) :=
    ⟨_, fun k => mem_range_self (s k), rfl⟩
  have hpV := fun h => disjoint_left.1 hc h hp
  rw [hq', ← hF.apply_of_notMem a ha _ fun h => hpV (hV (hWV h))] at hqx
  exact hpV ((Φ a).injective hqx ▸ hx)

include hF in
/-- The conditions on the data at the parameter `a`, for two families. -/
theorem isNearlySymmetric_data (ha : a ∈ U) (hWV : W ⊆ Δ.nearDiagonal) (i j : Fin N) :
    IsNearlySymmetric.Data SymmetricProductSpace.mk (range ∘ fun k => h a ∘ D.curve i k)
      (range ∘ fun k => h a ∘ D.curve j k) (h a '' Δ.marked) (Φ a '' Δ.nearDiagonal) (g' a) := by
  obtain ⟨J, hJ⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨hfin, hoff, hVo, hdiag, hB, -, hg⟩ := (hJ i j).1
  have hmem : ∀ q : Fin D.d → T a, SymmetricProductSpace.mk (fun k => (h a).symm (q k)) ∈
      Δ.nearDiagonal → SymmetricProductSpace.mk q ∈ Φ a '' Δ.nearDiagonal := fun q hq => by
    simpa only [(h a).apply_symm_apply] using hF.mk_comp_mem_image ha hWV hq
  refine ⟨hfin.image _, ?_, (Φ a).toHomeomorph.isOpenMap _ hVo, ?_, ?_, ?_, hF.invariant a ha⟩
  · show Disjoint (h a '' Δ.marked)
      (⋃ k, range (h a ∘ D.curve i k) ∪ range (h a ∘ D.curve j k))
    simp only [range_comp, ← image_union, ← image_iUnion]
    exact (disjoint_image_iff (h a).injective).2 hoff
  · rintro _ ⟨q, hq, rfl⟩
    exact hmem q (hdiag ⟨_, fun hi => hq fun k l e => hi (congrArg (h a).symm e), rfl⟩)
  · rintro _ ⟨q, ⟨k, x, hx, hxk⟩, rfl⟩
    exact hmem q (hB ⟨_, ⟨k, by rwa [← hxk, (h a).symm_apply_apply]⟩, rfl⟩)
  · have hdisj := fun i => disjoint_image_torus hF ha hWV Subset.rfl
      ((Δ.disjoint_closure i).mono_left subset_closure)
    exact disjoint_union_right.2 ⟨hdisj i, hdisj j⟩

/-- The data at the parameter `a`: the images of the marked points and of the open set, with the
metric of `T a`. -/
def dataAt (ha : a ∈ U) (hWV : W ⊆ Δ.nearDiagonal) :
    MultiAnalyticData (diagramAt hF ha) where
  marked := h a '' Δ.marked
  nearDiagonal := Φ a '' Δ.nearDiagonal
  metric := g' a
  exists_isNearlySymmetric :=
    ⟨complexStructure (SymmetricProductSpace (T a) D.d), fun i j =>
      have h := isNearlySymmetric_data hF ha hWV i j
      ⟨h, ComplexStructurePath.isNearlySymmetricPathFor_smul_I h.2.2.2.1 (g' a)⟩⟩
  meetsEveryRegion q hq := by
    obtain ⟨x, rfl⟩ := (h a).surjective q
    have hcurves : (⋃ i, ⋃ c, range (h a ∘ D.curve i c)) =
        h a '' ⋃ i, ⋃ c, range (D.curve i c) := by
      simp only [range_comp, ← image_iUnion]
    change h a x ∉ ⋃ i, ⋃ c, range (h a ∘ D.curve i c) at hq
    rw [hcurves, (show Injective ⇑(h a) from (h a).injective).mem_set_image] at hq
    obtain ⟨z, hz, hzx⟩ := Δ.meetsEveryRegion x hq
    refine ⟨h a z, mem_image_of_mem _ hz, ?_⟩
    show h a z ∈ connectedComponentIn (⋃ i, ⋃ c, range (h a ∘ D.curve i c))ᶜ (h a x)
    rw [hcurves, ← image_compl_eq (f := ⇑(h a)) (h a).bijective,
      ← BordismB.image_connectedComponentIn_of_isEmbedding (Φ := ⇑(h a))
        (h a).toHomeomorph.isEmbedding (by rfl)]
    exact mem_image_of_mem _ hzx
  w_mem m := mem_image_of_mem _ (Δ.w_mem m)
  disjoint_closure i := by
    rw [show closure (Φ a '' Δ.nearDiagonal) = Φ a '' closure Δ.nearDiagonal from
      ((Φ a).toHomeomorph.image_closure _).symm]
    exact disjoint_image_torus hF ha hWV subset_closure (Δ.disjoint_closure i)

include hF in
/-- **Paths read through `Φ a`.**  A path on `Sym^d` of the surface is nearly symmetric through
`Φ a` exactly when `Φ a` carries it to a path for the data at `a`. -/
theorem isNearlySymmetricThrough_iff (ha : a ∈ U) (hWV : W ⊆ Δ.nearDiagonal)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (T a) D.d)}
    (hJ : Intertwines (Φ a) J J') :
    IsNearlySymmetricThrough (Φ a) Δ.nearDiagonal Δ.metric J ↔
      IsNearlySymmetricPathFor SymmetricProductSpace.mk (Φ a '' Δ.nearDiagonal) (g' a) J' := by
  refine ⟨fun hJ₀ => isNearlySymmetricPathFor_of_intertwines hF.isClosed_support hWV
    (hF.apply_of_notMem a ha) (hF.area_eq a ha) hJ hJ₀.isAlmostComplexPath
    (fun s hs x hx v => ContinuousLinearMap.ext_iff.1 (hJ₀.eq_pullback s hs x hx) v) hJ₀.tames,
    fun hJ' => ⟨isAlmostComplexPath_of_intertwines hJ.symm hJ'.1, fun s hs x hx => ?_,
      fun s hs p hp v w hv hvw => ?_⟩⟩
  · refine ContinuousLinearMap.ext fun v => mfderiv_injective (Φ a) x ?_
    rw [hJ, intertwines_pullbackPath]
    exact hJ'.2.1 s hs _ (mem_image_of_mem _ hx) _
  · have hpW : SymmetricProductSpace.mk p ∉ W := fun hW => hp (hWV hW)
    have hΦp := hF.apply_of_notMem a ha p hpW
    have hder : ∀ v : Fin D.d → ℂ, mfderiv 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin D.d → ℂ) (Φ a)
        (SymmetricProductSpace.mk p) (mkDeriv p v) =
        mkDeriv (fun k => h a (p k)) fun k => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) (p k) (v k) :=
      fun v => by
        rw [← mfderiv_apply_tupleMap (h := h) (Φ := Φ) a p v, hF.mfderiv_tupleMap_of_notMem ha hpW,
          hF.tupleMap_of_notMem ha hpW]
    have hbase : ∀ (b c : SymmetricProductSpace (T a) D.d) (_ : b = c) (u : Fin D.d → ℂ),
        (show Fin D.d → ℂ from J' s b u) = J' s c u := by
      rintro b c rfl u
      rfl
    have key := (hder w).symm.trans ((congrArg (mfderiv 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin D.d → ℂ) (Φ a)
      (SymmetricProductSpace.mk p)) hvw).trans ((hJ s _ _).trans
        ((congrArg (J' s _) (hder v)).trans (hbase _ _ hΦp _))))
    refine lt_of_lt_of_eq (hJ'.2.2 s hs (fun k => h a (p k))
      (fun ⟨x, hx, hxp⟩ => hp ((Φ a).injective (hxp.trans hΦp.symm) ▸ hx)) _ _
      (fun h0 => hv (funext fun k =>
        mfderiv_injective (h a) (p k) ((congrFun h0 k).trans (map_zero _).symm))) key)
      (Finset.sum_congr rfl fun k _ => hF.area_eq a ha (p k) (v k) (w k))

/-- **Families read through `Φ a`.**  The pullback of a family for the data at `a` is nearly
symmetric through `Φ a`. -/
theorem isTriangleFamilyThrough_pullbackFamily (ha : a ∈ U) (hWV : W ⊆ Δ.nearDiagonal)
    {i j l : Fin N}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (T a) D.d)} {R : ℝ}
    {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (T a) D.d)}
    (hK : IsTriangleFamily (range ∘ (diagramAt hF ha).curve i)
      (range ∘ (diagramAt hF ha).curve j) (range ∘ (diagramAt hF ha).curve l)
      (dataAt hF ha hWV).marked (dataAt hF ha hWV).nearDiagonal
      (dataAt hF ha hWV).metric Jab Jbc Jac R K) :
    IsTriangleFamilyThrough (Φ a) Δ.nearDiagonal Δ.metric (pullbackPath (Φ a) Jab)
      (pullbackPath (Φ a) Jbc) (pullbackPath (Φ a) Jac) R (pullbackFamily (Φ a) K) where
  contMDiffOn := contMDiffOn_pullbackFamily hK.1
  isNearlySymmetricThrough z hz := (isNearlySymmetricThrough_iff hF ha hWV
    fun _ => mfderiv_pullbackFamily K z).2 (hK.2.1 z hz).1.2
  incoming z hz h := congrArg (fun J => pullbackPath (Φ a) (fun _ => J) 0) (hK.2.2.1 z hz h)
  corner z hz h := congrArg (fun J => pullbackPath (Φ a) (fun _ => J) 0) (hK.2.2.2.1 z hz h)
  outgoing z hz h := congrArg (fun J => pullbackPath (Φ a) (fun _ => J) 0) (hK.2.2.2.2 z hz h)

/-- A family that is nearly symmetric through `Φ a` is carried to one for the data at `a`. -/
theorem isTriangleFamily_pullbackFamily_symm (ha : a ∈ U) (hWV : W ⊆ Δ.nearDiagonal)
    (i j l : Fin N)
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {R : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTriangleFamilyThrough (Φ a) Δ.nearDiagonal Δ.metric Jab Jbc Jac R K) :
    IsTriangleFamily (range ∘ (diagramAt hF ha).curve i)
      (range ∘ (diagramAt hF ha).curve j) (range ∘ (diagramAt hF ha).curve l)
      (dataAt hF ha hWV).marked (dataAt hF ha hWV).nearDiagonal
      (dataAt hF ha hWV).metric (pullbackPath (Φ a).symm Jab) (pullbackPath (Φ a).symm Jbc)
      (pullbackPath (Φ a).symm Jac) R (pullbackFamily (Φ a).symm K) :=
  have hmem : ∀ z ∈ puncturedTriangle, IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (Φ a '' Δ.nearDiagonal) (g' a) fun _ => pullbackFamily (Φ a).symm K z := fun z hz =>
    (isNearlySymmetricThrough_iff hF ha hWV
      (intertwines_pullbackPath (Φ a).symm fun _ => K z).symm).1 (hK.isNearlySymmetricThrough z hz)
  ⟨contMDiffOn_pullbackFamily hK.contMDiffOn, fun z hz =>
    ⟨⟨isNearlySymmetric_data hF ha hWV i j, hmem z hz⟩, isNearlySymmetric_data hF ha hWV j l,
      hmem z hz⟩,
    fun z hz h => congrArg (fun J => pullbackPath (Φ a).symm (fun _ => J) 0) (hK.incoming z hz h),
    fun z hz h => congrArg (fun J => pullbackPath (Φ a).symm (fun _ => J) 0) (hK.corner z hz h),
    fun z hz h => congrArg (fun J => pullbackPath (Φ a).symm (fun _ => J) 0) (hK.outgoing z hz h)⟩

end FurtherTheory.FloerNaturality
