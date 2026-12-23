/-
Lemmas only: triangle maps at top generators along curves of marked surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.NearbyMaps.Proofs.MarkedSides
import Canon.Lemmas.FurtherProofs.FloerNaturality.NearbyMaps.Proofs.SideTriangles
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.NearbyDiscs

/-!
# Triangle maps on nearby marked surfaces

Along a smooth curve of marked surfaces let the paths at two vertices of a triangle move
continuously.  At times near zero there is then a regular path at the third vertex with the same top
generators, and a regular family with as many triangles between generators of given sets as a given
one at the time zero.

## Main definitions

* `FurtherProofs.FloerNaturality.IsLowPath`: paths that are regular in low index between given
  generators.
* `FurtherProofs.FloerNaturality.IsMarkedTop`: top generators over a marked surface.
* `FurtherProofs.FloerNaturality.HaveEqualTriangles`: families with as many triangles.

## Main results

* `FurtherProofs.FloerNaturality.eventually_exists_triangles`: the path and the family.
* `FurtherProofs.FloerNaturality.IsSideSetting.eventually_exists_triangles_lower`: the same for a
  change of the lower circles.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily
open HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (triangles)
open FloerAnalysis.FlavourLevels (IsClassClosed)

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A path of the data whose discs of low index between generators in `S` are regular. -/
structure IsLowPath (Δ : MultiAnalyticData M) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hij : i ≠ j)
    (S : Set (M.Generator i j)) (P : M.PathOn) : Prop where
  /-- It is a path of the data. -/
  path : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P
  /-- The discs of low index. -/
  low : IsLowRegular (D := M.pair i j hij) p S P

/-- Regular paths are regular in low index. -/
theorem isLowPath_of_isRegularPath {Δ : MultiAnalyticData M} {hij : i ≠ j} {P : M.PathOn}
    (hP : Δ.IsRegularPath p i j hij P) (S : Set (M.Generator i j)) : IsLowPath Δ p hij S P :=
  ⟨hP.path, isLowRegular_of_isRegularPath hP _⟩

/-- Their discs between generators in `S` have positive index. -/
theorem IsLowPath.hasPositiveIndexOn {Δ : MultiAnalyticData M} {hij : i ≠ j}
    {S : Set (M.Generator i j)} {P : M.PathOn} (hP : IsLowPath Δ p hij S P) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hS : IsClassClosed (M.pair i j hij) S) : HasPositiveIndexOn M P S :=
  hasPositiveIndexOn_of_isLowRegular (Δ := Δ) hp hp' hij hP.path hS hP.low

section Marked

variable (m : Fin M.k) {X Y : MarkedSurface M.Surface}

/-- With the path `P` over a marked surface the chain `θ` represents the top generator. -/
abbrev IsMarkedTop (i j : Fin N) (P : MarkedPath X)
    (θ : M.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2) : Prop :=
  IsTopGenerator (range ∘ (markedMulti M X).curve i) (range ∘ (markedMulti M X).curve j)
    ((markedMulti M X).w m) P (relabel (ZMod 2) _ (markedPoint M X i j) θ)

/-- Two families over marked surfaces have as many triangles with corners in the sets. -/
abbrev HaveEqualTriangles (G₁ : Set (M.Generator i j)) (G₂ : Set (M.Generator j l))
    (G₃ : Set (M.Generator i l)) (K : (markedMulti M X).FamilyOn)
    (K' : (markedMulti M Y).FamilyOn) : Prop :=
  ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, ∀ n,
    triangles (D := markedMulti M X) m K (markedPoint M X i j x) (markedPoint M X j l y)
        (markedPoint M X i l v) n =
      triangles (D := markedMulti M Y) m K' (markedPoint M Y i j x) (markedPoint M Y j l y)
        (markedPoint M Y i l v) n

/-- Torsion generators on a marked surface. -/
theorem image_markedPoint_torsionGenerators (hij : i ≠ j) (X : MarkedSurface M.Surface) :
    markedPoint M X i j '' torsionGenerators M m i j = torsionGenerators (markedMulti M X) m i j :=
  ext fun y => by
    obtain ⟨x, rfl⟩ := (markedPoint M X i j).surjective y
    rw [(markedPoint M X i j).injective.mem_set_image]
    exact (isTorsionGenerator_marked_iff (D := M.pair i j hij) m X).symm

end Marked

variable {Δ : MultiAnalyticData M} {c : ℝ → MarkedSurface M.Surface}

/-- What holds at the times of the identifications holds at times near zero. -/
theorem NearbyMulti.eventually_of (F : NearbyMulti Δ c) {Q : ℝ → Prop}
    (h : ∀ᶠ a in 𝓝 0, Q (F.time a)) : ∀ᶠ t in 𝓝 0, Q t := by
  filter_upwards [h, F.time_eq] with a h e
  exact e ▸ h

variable {m : Fin M.k} {T T' : Set (Fin N)} (hp : 2 < p) (hp' : p ≠ ⊤)

include hp hp'

/-- **Regular paths with the same top generators** over nearby surfaces. -/
theorem NearbyMulti.eventually_exists_isMarkedTop (F : NearbyMulti Δ c) (hk : M.k = 1)
    (hc : IsSurfaceFamily univ fun t => (c t).map) {hij : i ≠ j}
    (h : HasDomainOrder (M.pair i j hij) (torsionGenerators M m i j)) {P₀ : MarkedPath (c 0)}
    (hP₀ : IsLowPath (markedMultiData (c 0) Δ) p hij
      (torsionGenerators (markedMulti M (c 0)) m i j) P₀) {O : Set (MarkedPath (c 0))}
    (hO : O ∈ 𝓝 P₀) : ∀ᶠ a in 𝓝 0, ∃ P : MarkedPath (c (F.time a)),
      (markedMultiData (c (F.time a)) Δ).IsRegularPath p i j hij P ∧
        (∀ θ, IsMarkedTop m i j P₀ θ → IsMarkedTop m i j P θ) ∧ pullbackPath (F.map a) P ∈ O := by
  obtain ⟨O', hO', h'⟩ := F.exists_nhds_discs hij hk hp hp' hP₀.path
    (G := torsionGenerators M m i j) (fun x hx y hφ =>
      (FurtherTheory.TriangleEdges.isClassClosed_torsion (M.pair i j hij) m x y hφ).1 hx) h
    (image_markedPoint_torsionGenerators m hij (c 0) ▸ hP₀.low)
  filter_upwards [h', F.eventually_exists_isRegularPath hc hij hp hp' hP₀.path
    (inter_mem hO hO')] with a ha ⟨P, hP, hPO⟩
  exact ⟨P, hP, fun θ hθ => isTopGenerator_marked (D := M.pair i j hij) m
    (fun x y hx hy n => (ha P hP.path hPO.2).2 x hx y hy m n) hθ, hPO.1⟩

/-- Regular paths of related families with the same top generators over nearby surfaces. -/
theorem IsSide.eventually_exists_isMarkedTop (h : IsSide M m T) (hk : M.k = 1)
    (F : NearbyMulti Δ c) (hc : IsSurfaceFamily univ fun t => (c t).map) (hi : i ∈ T) (hj : j ∈ T)
    {hij : i ≠ j} {P₀ : MarkedPath (c 0)}
    (hP₀ : IsLowPath (markedMultiData (c 0) Δ) p hij
      (torsionGenerators (markedMulti M (c 0)) m i j) P₀) {O : Set (MarkedPath (c 0))}
    (hO : O ∈ 𝓝 P₀) : ∀ᶠ a in 𝓝 0, ∃ P : MarkedPath (c (F.time a)),
      (markedMultiData (c (F.time a)) Δ).IsRegularPath p i j hij P ∧
        (∀ θ, IsMarkedTop m i j P₀ θ → IsMarkedTop m i j P θ) ∧ pullbackPath (F.map a) P ∈ O :=
  F.eventually_exists_isMarkedTop hp hp' hk hc
    (hasDomainOrder_of_hasDomainGuard m hij (h.hasBlockGuard hk hij hi hj ∅)) hP₀ hO

variable {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {r q : ∀ t, MarkedPath (c t)}
  (hr : IsContinuousCurve Δ.nearDiagonal c r) (hq : IsContinuousCurve Δ.nearDiagonal c q)
  (hr' : ∀ t, IsNearlySymmetricPathFor SymmetricProductSpace.mk
    (markedMultiData (c t) Δ).nearDiagonal (markedMultiData (c t) Δ).metric (r t))
  (hq' : ∀ t, IsNearlySymmetricPathFor SymmetricProductSpace.mk
    (markedMultiData (c t) Δ).nearDiagonal (markedMultiData (c t) Δ).metric (q t))
  {L : Fin N → Fin N → MarkedPath (c 0)} {K₀ : (markedMulti M (c 0)).FamilyOn}
  (hK₀ : (markedMultiData (c 0) Δ).IsRegularFamily p L i j l K₀)

include hr hq hr' hq' hK₀

/-- **Triangles with a torsion corner** at the second vertex on nearby surfaces. -/
theorem eventually_exists_triangles {S₁ : Set (M.Generator i j)} {S₃ : Set (M.Generator i l)}
    (G : IsProductSetting (markedMulti M (c 0)) m .minus .minus .minus
      (markedPoint M (c 0) i j '' S₁) (torsionGenerators (markedMulti M (c 0)) m j l)
      (markedPoint M (c 0) i l '' S₃))
    (hord : HasDomainOrder (M.pair j l hjl) (torsionGenerators M m j l))
    (h₀ : IsLowPath (markedMultiData (c 0) Δ) p hij (markedPoint M (c 0) i j '' S₁) (L i j))
    (h₁ : IsLowPath (markedMultiData (c 0) Δ) p hjl
      (torsionGenerators (markedMulti M (c 0)) m j l) (L j l))
    (h₂ : IsLowPath (markedMultiData (c 0) Δ) p hil (markedPoint M (c 0) i l '' S₃) (L i l))
    (hLr : L i j = r 0) (hLq : L i l = q 0) : ∀ᶠ t in 𝓝 0, ∃ P : MarkedPath (c t),
      (markedMultiData (c t) Δ).IsRegularPath p j l hjl P ∧
      (∀ θ, IsMarkedTop m j l (L j l) θ → IsMarkedTop m j l P θ) ∧
      ∀ L' : Fin N → Fin N → MarkedPath (c t), L' i j = r t → L' j l = P → L' i l = q t →
        ∃ K, (markedMultiData (c t) Δ).IsRegularFamily p L' i j l K ∧
          HaveEqualTriangles m S₁ (torsionGenerators M m j l) S₃ K K₀ := by
  obtain ⟨F⟩ := nonempty_nearbyMulti (Δ := Δ) hr.isSurfaceFamily
  have e := image_markedPoint_torsionGenerators m hjl (c 0)
  obtain ⟨O₀, hO₀, O₁, hO₁, O₂, hO₂, h⟩ := F.exists_nhds_triangles hij hjl hil hp hp' G.one h₀.path
    h₁.path h₂.path (h₀.hasPositiveIndexOn hp hp' G.fst.closed)
    (e ▸ h₁.hasPositiveIndexOn hp hp' G.snd.closed) (h₂.hasPositiveIndexOn hp hp' G.top.closed)
    (e ▸ G.hasBoundedTriangles _ (mem_Iio.2 neg_one_lt_zero)) hK₀
  have hlim := fun {s : ∀ t, MarkedPath (c t)} (hs : IsContinuousCurve Δ.nearDiagonal c s) =>
    hs.tendsto F.time F.support F.map _ _ F.contDiff_time F.time_eq F.support_subset
      F.isTrivialisedFamily
  refine F.eventually_of ?_
  filter_upwards [h, hlim hr (hLr ▸ hO₀), hlim hq (hLq ▸ hO₂),
    F.eventually_exists_isMarkedTop hp hp' G.one hr.isSurfaceFamily hord h₁ hO₁]
    with a ha hra hqa ⟨P, hP, hθ, hPO⟩
  refine ⟨P, hP, hθ, fun L' e₀ e₁ e₂ => ?_⟩
  obtain ⟨K, hK, hKc⟩ := ha L' (e₀ ▸ hr' _) (e₁ ▸ hP.path) (e₂ ▸ hq' _) (e₀ ▸ hra) (e₁ ▸ hPO)
    (e₂ ▸ hqa)
  exact ⟨K, hK, hKc m⟩

variable {S : ∀ a b : Fin N, Set (M.Generator a b)} (H : IsSideSetting M m .minus T T' S)
include H

/-- **Triangles of a change of the lower circles** on nearby surfaces. -/
theorem IsSideSetting.eventually_exists_triangles_lower (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T')
    (h₀ : IsLowPath (markedMultiData (c 0) Δ) p hij
      (torsionGenerators (markedMulti M (c 0)) m i j) (L i j))
    (h₁ : IsLowPath (markedMultiData (c 0) Δ) p hjl (markedPoint M (c 0) j l '' S j l) (L j l))
    (h₂ : IsLowPath (markedMultiData (c 0) Δ) p hil (markedPoint M (c 0) i l '' S i l) (L i l))
    (hLr : L j l = r 0) (hLq : L i l = q 0) : ∀ᶠ t in 𝓝 0, ∃ P : MarkedPath (c t),
      (markedMultiData (c t) Δ).IsRegularPath p i j hij P ∧
      (∀ θ, IsMarkedTop m i j (L i j) θ → IsMarkedTop m i j P θ) ∧
      ∀ L' : Fin N → Fin N → MarkedPath (c t), L' i j = P → L' j l = r t → L' i l = q t →
        ∃ K, (markedMultiData (c t) Δ).IsRegularFamily p L' i j l K ∧
          HaveEqualTriangles m (torsionGenerators M m i j) (S j l) (S i l) K K₀ := by
  obtain ⟨F⟩ := nonempty_nearbyMulti (Δ := Δ) hr.isSurfaceFamily
  have e := image_markedPoint_torsionGenerators m hij (c 0)
  have G := (H.marked (c 0)).product_lower (markedMultiData (c 0) Δ) hi hj hl hij
  obtain ⟨O₀, hO₀, O₁, hO₁, O₂, hO₂, h⟩ := F.exists_nhds_triangles hij hjl hil hp hp' H.one h₀.path
    h₁.path h₂.path (e ▸ h₀.hasPositiveIndexOn hp hp' G.fst.closed)
    (h₁.hasPositiveIndexOn hp hp' G.snd.closed) (h₂.hasPositiveIndexOn hp hp' G.top.closed)
    (e ▸ G.hasBoundedTriangles _ (mem_Iio.2 neg_one_lt_zero)) hK₀
  have hlim := fun {s : ∀ t, MarkedPath (c t)} (hs : IsContinuousCurve Δ.nearDiagonal c s) =>
    hs.tendsto F.time F.support F.map _ _ F.contDiff_time F.time_eq F.support_subset
      F.isTrivialisedFamily
  refine F.eventually_of ?_
  filter_upwards [h, hlim hr (hLr ▸ hO₁), hlim hq (hLq ▸ hO₂),
    H.lower.eventually_exists_isMarkedTop hp hp' H.one F hr.isSurfaceFamily hi hj h₀ hO₀]
    with a ha hra hqa ⟨P, hP, hθ, hPO⟩
  refine ⟨P, hP, hθ, fun L' e₀ e₁ e₂ => ?_⟩
  obtain ⟨K, hK, hKc⟩ := ha L' (e₀ ▸ hP.path) (e₁ ▸ hr' _) (e₂ ▸ hq' _) (e₀ ▸ hPO) (e₁ ▸ hra)
    (e₂ ▸ hqa)
  exact ⟨K, hK, hKc m⟩

end FurtherProofs.FloerNaturality
