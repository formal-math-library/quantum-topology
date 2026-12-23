/-
The triangle maps with a top generator at the first vertex over all marked surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeClasses

/-!
# Top generators at the first vertex over all marked surfaces

Let the first two of three families of circles have top generators over all marked surfaces, and let
the triangles with a torsion generator at this corner have antichains of domains.  Then the triangle
maps with a top generator in the corner are a rule for maps between the complexes of all paths.

## Main definitions

* `FurtherProofs.FloerNaturality.IsLowCorner`: what the maps with a top generator at the first
  vertex need.

## Main results

* `FurtherProofs.FloerNaturality.eventually_exists_low_triangles`: nearby marked surfaces.
* `FurtherProofs.FloerNaturality.IsLowerMap.areHomotopicAt_common`: other data.
* `FurtherProofs.FloerNaturality.IsLowCorner.isCornerRule`: the maps are a rule.
* `FurtherProofs.FloerNaturality.IsLowCorner.exists_isRuleHom`: their classes.
-/

open CategoryTheory Set Function Filter Topology HeegaardFloer FloerAnalysis
  FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs triangles leftProduct)
open FloerTheory.TriangleEdges (cornerSum)
open FloerAnalysis.FlavourLevels (restrictCoeff)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}

/-- **Triangles with a torsion corner** at the first vertex on nearby surfaces. -/
theorem eventually_exists_low_triangles {M : MultiDiagram N} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Δ : MultiAnalyticData M} {c : ℝ → MarkedSurface M.Surface} {m : Fin M.k} (hp : 2 < p)
    (hp' : p ≠ ⊤) {r q : ∀ t, MarkedPath (c t)} (hr : IsContinuousCurve Δ.nearDiagonal c r)
    (hq : IsContinuousCurve Δ.nearDiagonal c q)
    (hr' : ∀ t, IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (markedMultiData (c t) Δ).nearDiagonal (markedMultiData (c t) Δ).metric (r t))
    (hq' : ∀ t, IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (markedMultiData (c t) Δ).nearDiagonal (markedMultiData (c t) Δ).metric (q t))
    {L : Fin N → Fin N → MarkedPath (c 0)} {K₀ : (markedMulti M (c 0)).FamilyOn}
    (hK₀ : (markedMultiData (c 0) Δ).IsRegularFamily p L i j l K₀) {S₂ : Set (M.Generator j l)}
    {S₃ : Set (M.Generator i l)}
    (G : IsProductSetting (markedMulti M (c 0)) m .minus .minus .minus
      (torsionGenerators (markedMulti M (c 0)) m i j) (markedPoint M (c 0) j l '' S₂)
      (markedPoint M (c 0) i l '' S₃))
    (hord : HasDomainOrder (M.pair i j hij) (torsionGenerators M m i j))
    (h₀ : IsLowPath (markedMultiData (c 0) Δ) p hij
      (torsionGenerators (markedMulti M (c 0)) m i j) (L i j))
    (h₁ : IsLowPath (markedMultiData (c 0) Δ) p hjl (markedPoint M (c 0) j l '' S₂) (L j l))
    (h₂ : IsLowPath (markedMultiData (c 0) Δ) p hil (markedPoint M (c 0) i l '' S₃) (L i l))
    (hLr : L j l = r 0) (hLq : L i l = q 0) : ∀ᶠ t in 𝓝 0, ∃ P : MarkedPath (c t),
      (markedMultiData (c t) Δ).IsRegularPath p i j hij P ∧
      (∀ θ, IsMarkedTop m i j (L i j) θ → IsMarkedTop m i j P θ) ∧
      ∀ L' : Fin N → Fin N → MarkedPath (c t), L' i j = P → L' j l = r t → L' i l = q t →
        ∃ K, (markedMultiData (c t) Δ).IsRegularFamily p L' i j l K ∧
          HaveEqualTriangles m (torsionGenerators M m i j) S₂ S₃ K K₀ := by
  obtain ⟨F⟩ := nonempty_nearbyMulti (Δ := Δ) hr.isSurfaceFamily
  have e := image_markedPoint_torsionGenerators m hij (c 0)
  obtain ⟨O₀, hO₀, O₁, hO₁, O₂, hO₂, h⟩ := F.exists_nhds_triangles hij hjl hil hp hp' G.one h₀.path
    h₁.path h₂.path (e ▸ h₀.hasPositiveIndexOn hp hp' G.fst.closed)
    (h₁.hasPositiveIndexOn hp hp' G.snd.closed) (h₂.hasPositiveIndexOn hp hp' G.top.closed)
    (e ▸ G.hasBoundedTriangles _ (mem_Iio.2 neg_one_lt_zero)) hK₀
  have hlim := fun {s : ∀ t, MarkedPath (c t)} (hs : IsContinuousCurve Δ.nearDiagonal c s) =>
    hs.tendsto F.time F.support F.map _ _ F.contDiff_time F.time_eq F.support_subset
      F.isTrivialisedFamily
  refine F.eventually_of ?_
  filter_upwards [h, hlim hr (hLr ▸ hO₁), hlim hq (hLq ▸ hO₂),
    F.eventually_exists_isMarkedTop hp hp' G.one hr.isSurfaceFamily hord h₀ hO₀]
    with a ha hra hqa ⟨P, hP, hθ, hPO⟩
  refine ⟨P, hP, hθ, fun L' e₀ e₁ e₂ => ?_⟩
  obtain ⟨K, hK, hKc⟩ := ha L' (e₀ ▸ hP.path) (e₁ ▸ hr' _) (e₂ ▸ hq' _) (e₀ ▸ hPO) (e₁ ▸ hra)
    (e₂ ▸ hqa)
  exact ⟨K, hK, hKc m⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- There are maps with a given top generator at the first vertex. -/
theorem exists_isLowerMap_of_isTopGenerator {D : MultiDiagram N} {Δ : MultiAnalyticData D}
    {m : Fin D.k} {f : Flavour} (S₂ : Set (D.Generator j l)) (S₃ : Set (D.Generator i l))
    {P Q R : D.PathOn} {θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hP : Δ.IsRegularPath 3 i j hij P) (hQ : Δ.IsRegularPath 3 j l hjl Q)
    (hR : Δ.IsRegularPath 3 i l hil R)
    (hθ : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) P θ) :
    ∃ φ : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2),
      IsLowerMap Δ m f hij Q R φ := by
  obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
  have := isLowerMap_leftProduct (m := m) (f := f) (S₂ := S₂) (S₃ := S₃) hij hjl hK
    (by rwa [trianglePaths_fst _ _ _ hjl]) (by rwa [trianglePaths_fst _ _ _ hjl])
  rw [trianglePaths_snd _ _ _ hij, trianglePaths_top] at this
  exact ⟨_, this⟩

/-- **Maps with a top generator at the first vertex do not depend on the data.** -/
theorem IsLowerMap.areHomotopicAt_common {D : MultiDiagram N} {Δ Δ' : MultiAnalyticData D}
    {m : Fin D.k} {f : Flavour} {Q R : D.PathOn} {S₂ : Set (D.Generator j l)}
    {S₃ : Set (D.Generator i l)}
    (H : IsProductSetting D m .minus f f (torsionGenerators D m i j) S₂ S₃)
    (htop : ∀ P, Δ.IsRegularPath 3 i j hij P →
      ∃ θ, IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) P θ)
    (hQ : Δ.IsRegularPath 3 j l hjl Q) (hR : Δ.IsRegularPath 3 i l hil R)
    (hQ' : Δ'.IsRegularPath 3 j l hjl Q) (hR' : Δ'.IsRegularPath 3 i l hil R)
    {φ φ' : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hij Q R φ) (hφ' : IsLowerMap Δ' m f hij Q R φ') :
    AreHomotopicAt m Q R φ φ' := by
  obtain ⟨P, hP, hP'⟩ := exists_isRegularPath_common Δ Δ' hij
  obtain ⟨θ, hθ⟩ := htop P hP
  have hmap : ∀ {B : MultiAnalyticData D} {K}, B.IsRegularPath 3 i j hij P →
      B.IsRegularFamily 3 (trianglePaths i l P Q R) i j l K → IsLowerMap B m f hij Q R
        (levelMap (restrictCoeff (leftProduct m K θ) S₂ S₃) f.levels) := fun hP hK => by
    have h := isLowerMap_leftProduct (m := m) (f := f) (S₂ := S₂) (S₃ := S₃) hij hjl hK
      (by rwa [trianglePaths_fst _ _ _ hjl]) (by rwa [trianglePaths_fst _ _ _ hjl])
    rwa [trianglePaths_snd _ _ _ hij, trianglePaths_top] at h
  obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
  obtain ⟨K', hK'⟩ := exists_trianglePaths hP' hQ' hR'
  have key := eq_of_isRegularFamily_common (fun K => {ψ | AreHomotopicAt m Q R
      (levelMap (restrictCoeff (leftProduct m K θ) S₂ S₃) f.levels) ψ})
    (fun B hP hQ hR K K' hK hK' => ext fun ψ => by
      have h := (hmap hP hK).areHomotopicAt H hQ hR (hmap hP hK')
      exact ⟨h.symm.trans, h.trans⟩) hP hQ hR hP' hQ' hR' hK hK'
  have h := (hmap hP hK).areHomotopicAt H hQ hR hφ
  exact h.symm.trans ((Set.ext_iff.1 key _).2 ((hmap hP' hK').areHomotopicAt H hQ' hR' hφ'))

variable {M : MultiDiagram N} {m : Fin M.k} {f : Flavour} {S₂ : Set (M.Generator j l)}
  {S₃ : Set (M.Generator i l)}

/-- On all marked surfaces the triangles with a torsion corner of the families `i` and `j`, between
the generators in `S₂` and in `S₃`, have antichains of domains, and this pair has top generators. -/
structure IsLowCorner (M : MultiDiagram N) (m : Fin M.k) (f : Flavour) (hij : i ≠ j)
    (S₂ : Set (M.Generator j l)) (S₃ : Set (M.Generator i l)) : Prop where
  /-- The antichains of domains. -/
  product : ∀ Z, IsProductSetting (markedMulti M Z) m .minus f f
    (torsionGenerators (markedMulti M Z) m i j) (markedPoint M Z j l '' S₂)
    (markedPoint M Z i l '' S₃)
  /-- The order of domains of the torsion generators. -/
  order : HasDomainOrder (M.pair i j hij) (torsionGenerators M m i j)
  /-- The top generators. -/
  top : ∀ Z (Δ : MultiAnalyticData M) Q, (markedMultiData Z Δ).IsRegularPath 3 i j hij Q → ∃ θ,
    IsTopGenerator (range ∘ (markedMulti M Z).curve i) (range ∘ (markedMulti M Z).curve j)
      ((markedMulti M Z).w m) Q θ

/-- The flavour with negative levels asks most. -/
theorem IsLowCorner.of_minus (H : IsLowCorner M m .minus hij S₂ S₃) (f : Flavour) :
    IsLowCorner M m f hij S₂ S₃ where
  product Z :=
    have G := H.product Z
    { ne := G.ne
      one := G.one
      fst := G.fst
      snd := ⟨G.snd.closed, G.snd.antichain, fun _ => G.snd.strong (mem_Iio.2 neg_one_lt_zero)⟩
      top := ⟨G.top.closed, G.top.antichain, fun _ => G.top.strong (mem_Iio.2 neg_one_lt_zero)⟩
      triangles := G.triangles
      finite := fun _ => G.finite (mem_Iio.2 neg_one_lt_zero) }
  order := H.order
  top := H.top

/-- Changes of the lower circles have top generators and antichains. -/
theorem IsSideSetting.isLowCorner {T T' : Set (Fin N)} {S : ∀ a b : Fin N, Set (M.Generator a b)}
    (H : IsSideSetting M m f T T' S) (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T') (hij : i ≠ j) :
    IsLowCorner M m f hij (S j l) (S i l) where
  product Z :=
    have ⟨Δ⟩ := nonempty_multiAnalyticData M
    (H.marked Z).product_lower (markedMultiData Z Δ) hi hj hl hij
  order := hasDomainOrder_of_hasDomainGuard m hij (H.lower.hasBlockGuard H.one hij hi hj ∅)
  top Z _ _ hQ := (H.marked Z).lower.exists_isTopGenerator H.one hij hi hj hQ

variable (hjl hil)

/-- **The triangle maps with a top generator** at the first vertex over one marked surface. -/
theorem IsLowCorner.isLocalRule (H : IsLowCorner M m f hij S₂ S₃) :
    IsLocalRule (M := M) hjl hil m (IsLowTurnRule hij m f S₂ S₃) where
  comp := by
    rintro Z Δ P P' R R' A C U U' φ hA hC ⟨ψ, hψ, e⟩
    exact ⟨_, hψ.comp_comp_joining (H.product Z) (isLowRegularJoining_marked hA)
      (isLowRegularJoining_marked hC), e.comp_comp A C⟩
  homotopic := by
    rintro Z Δ Δ' P R φ φ' hP hR hP' hR' ⟨ψ, hψ, e⟩ ⟨ψ', hψ', e'⟩
    exact e.areEquivariantlyHomotopic hjl hil e'
      (hψ.areHomotopicAt_common (H.product Z) (H.top Z Δ) hP hR hP' hR' hψ')

variable (f) in
/-- **The triangle maps with a top generator** at the first vertex are a rule. -/
theorem IsLowCorner.isCornerRule (H : IsLowCorner M m .minus hij S₂ S₃) :
    IsCornerRule (M := M) hjl hil m (IsLowTurnRule hij m f S₂ S₃) where
  toIsLocalRule := (H.of_minus f).isLocalRule hjl hil
  persists := by
    rintro Δ c r q hr hq
    have hr' := fun t => (isNearlySymmetricPathFor_markedMultiData (c t) Δ hjl).2 (r t).2.1
    have hq' := fun t => (isNearlySymmetricPathFor_markedMultiData (c t) Δ hil).2 (q t).2.1
    obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData (c 0) Δ) hij
    obtain ⟨θ₀, hθ₀⟩ := H.top (c 0) Δ P hP
    obtain ⟨θ, rfl⟩ := (bijective_relabel (markedPoint M (c 0) i j)).2 θ₀
    obtain ⟨L, K₀, rfl, e₁, e₂, hK₀⟩ :=
      exists_isRegularFamily_of_isPath hij hjl hil hP.path (hr' 0) (hq' 0)
    have key := eventually_exists_low_triangles (p := 3) (by norm_num) ENNReal.ofNat_ne_top hr
      hq hr' hq' hK₀ (H.product (c 0)) H.order (hjl := hjl) (hil := hil)
      (isLowPath_of_isRegularPath hP _) (e₁ ▸ ⟨hr' 0, (r 0).2.2⟩) (e₂ ▸ ⟨hq' 0, (q 0).2.2⟩) e₁ e₂
    refine ⟨levelMap (fun (x : S₂) (v : S₃) => cornerSum (fun x y v =>
      triangles (D := markedMulti M (c 0)) m K₀ (markedPoint M (c 0) i j y)
        (markedPoint M (c 0) j l x) (markedPoint M (c 0) i l v)) θ x.1 v.1) f.levels, ?_⟩
    filter_upwards [key] with t ⟨P, hP, htop, hK⟩
    obtain ⟨L', rfl, g₁, g₂⟩ :=
      exists_trianglePaths_eq (D := markedMulti M (c t)) hij hjl P (r t).1 (q t).1
    obtain ⟨K, hK, heq⟩ := hK L' rfl g₁ g₂
    have h := isLowerMap_leftProduct (D := markedMulti M (c t)) (m := m) (f := f) hij hjl hK
      (S₂ := markedPoint M (c t) j l '' S₂) (S₃ := markedPoint M (c t) i l '' S₃)
      (θ := relabel (ZMod 2) _ (markedPoint M (c t) i j) θ) (htop θ hθ₀) hP
    refine ⟨_, h.congr g₁ g₂, isReadOn_levelMap fun x v n => ?_⟩
    refine (Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).trans
      (Finsupp.sum_congr fun y hy => congrArg (_ * ·) ?_)
    exact heq y.1 (mem_torsionGenerators_of_isMarkedTop hij hθ₀ hy) x.1 x.2 v.1 v.2 _

variable {hjl hil} {Z : MarkedSurface M.Surface} {hk : M.k = 1}
  {hS : IsDiscSetting (M.pair j l hjl) f S₂} {hS' : IsDiscSetting (M.pair i l hil) f S₃}
  (H : IsLowCorner M m f hij S₂ S₃)
include H

/-- There are maps with a top generator at the first vertex, for all regular paths. -/
theorem IsLowCorner.exists_isLowerMap {Δ : MultiAnalyticData M} {Q R : MarkedPath Z}
    (hQ : (markedMultiData Z Δ).IsRegularPath 3 j l hjl Q)
    (hR : (markedMultiData Z Δ).IsRegularPath 3 i l hil R) :
    ∃ (ψ : (markedPoint M Z j l '' S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
        (markedPoint M Z i l '' S₃ × f.levels →₀ ZMod 2))
      (φ : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)),
      IsLowerMap (markedMultiData Z Δ) m f hij Q R ψ ∧ IsReadOn Z φ ψ := by
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hij
  obtain ⟨θ, hθ⟩ := H.top Z Δ P hP
  obtain ⟨ψ, hψ⟩ := exists_isLowerMap_of_isTopGenerator (f := f) (markedPoint M Z j l '' S₂)
    (markedPoint M Z i l '' S₃) hP hQ hR hθ
  obtain ⟨φ, hφ⟩ := exists_isReadOn ψ
  exact ⟨ψ, φ, hψ, hφ⟩

/-- There are maps with a top generator at the first vertex. -/
theorem IsLowCorner.hasMaps : HasMaps (M := M) hjl hil (IsLowTurnRule hij m f S₂ S₃) := fun Z => by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨Q, hQ⟩ := exists_regularPath (markedMultiData Z Δ) hjl
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨ψ, φ, h⟩ := H.exists_isLowerMap hQ hR
  exact ⟨Δ, ⟨_, lowPathOf S₂ hQ⟩, ⟨_, lowPathOf S₃ hR⟩, φ, (lowPathOf S₂ hQ).2.1,
    (lowPathOf S₃ hR).2.1, ψ, h⟩

/-- **The classes of the maps** with a top generator at the first vertex. -/
theorem IsLowCorner.exists_isRuleHom :
    ∃ g, IsRuleHom m (IsLowTurnRule hij m f S₂ S₃) hk hS hS' g :=
  (H.isLocalRule hjl hil).exists_isRuleHom H.hasMaps

/-- The class of the maps for regular paths. -/
theorem IsLowCorner.exists_eq {g : PathMaps hjl hil m f S₂ S₃}
    (hg : IsRuleHom m (IsLowTurnRule hij m f S₂ S₃) hk hS hS' g) {Δ : MultiAnalyticData M}
    {Q R : MarkedPath Z} (hQ : (markedMultiData Z Δ).IsRegularPath 3 j l hjl Q)
    (hR : (markedMultiData Z Δ).IsRegularPath 3 i l hil R) : ∃ ψ φ h,
      IsLowerMap (markedMultiData Z Δ) m f hij Q R ψ ∧ IsReadOn Z φ ψ ∧
        g Z ⟨_, lowPathOf S₂ hQ⟩ ⟨_, lowPathOf S₃ hR⟩ = VariableComplex.homMk φ h := by
  obtain ⟨ψ, φ, hψ, hφ⟩ := H.exists_isLowerMap hQ hR
  obtain ⟨h, e⟩ := hg.eq_homMk (r := ⟨_, lowPathOf S₂ hQ⟩) (q := ⟨_, lowPathOf S₃ hR⟩)
    (lowPathOf S₂ hQ).2.1 (lowPathOf S₃ hR).2.1 ⟨ψ, hψ, hφ⟩
  exact ⟨ψ, φ, h, hψ, hφ, e⟩

end FurtherProofs.FloerNaturality
