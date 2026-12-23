/-
The official families between the walls of the last links of a cube.
-/
import Canon.InstantonFloer.CubeComplex
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CubeFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CubeTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.DataOff
import Canon.Lemmas.FurtherProofs.SingularCube.LastLinks
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialComplex

/-!
# The official systems of a cube

Between walls along the links of the resolutions there are the families which give the official maps
of the cube.

## Main definition

* `FurtherProofs.SingularCube.IsOfficialSystem X L a Q c m κ`: the families `Q` are joined along
  the necks `a`, and count the official maps `m`.
-/

open Diagram Function GaugeAnalysis GaugeAnalysis.CubePages Manifold Set SingularInstanton
open TranslationFamily
open scoped Manifold
open FurtherProofs.InstantonKnot (Slab lastSign productSign frameSign)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold Bordism

/-- The links of the resolutions among the last ones. -/
def lastLink {N : ℕ} (v : Fin N → Fin 2) : lastLinks N 5 :=
  ⟨embed (raise _ v), fun i => by
    show (v i : ℕ) ≤ 1
    omega⟩

theorem resolution_lastLink {N : ℕ} (v : Fin N → Fin 2) : resolution (lastLink v).1 = v := by
  funext i
  have h : ((lastLink v).1 i : ℕ) = v i := rfl
  unfold resolution
  split_ifs with h1
  · exact Fin.ext ((congrArg Fin.val h1).symm.trans h)
  · have h2 : ((lastLink v).1 i : ℕ) ≠ 0 := fun h2 => h1 (Fin.ext h2)
    refine Fin.ext ?_
    show 1 = (v i : ℕ)
    omega

/-- The last links are those of the resolutions. -/
def lastEquiv {N : ℕ} : (Fin N → Fin 2) ≃ lastLinks N 5 where
  toFun := lastLink
  invFun v := resolution v.1
  left_inv := resolution_lastLink
  right_inv v := by
    refine Subtype.ext (funext fun i => Fin.ext ?_)
    have h := v.2 i
    show ((if v.1 i = 0 then 0 else 1 : Fin 2) : ℕ) = v.1 i
    split_ifs with h1
    · exact congrArg Fin.val h1.symm
    · have h2 : (v.1 i : ℕ) ≠ 0 := fun h2 => h1 (Fin.ext h2)
      show 1 = (v.1 i : ℕ)
      omega

theorem exists_lastLink_eq {N : ℕ} (v : lastLinks N 5) : ∃ w, lastLink w = v :=
  lastEquiv.surjective v

theorem lastLink_lt {N : ℕ} {v u : Fin N → Fin 2} : lastLink v < lastLink u ↔ v < u :=
  embed_raise_lt

/-- The changes between the links of two resolutions. -/
theorem card_changes_lastLink {N : ℕ} {v u : Fin N → Fin 2} (h : u ≤ v) :
    (changes (lastLink v).1 (lastLink u).1).card = (differing v u).card :=
  Finset.card_nbij' Prod.fst (fun i => (i, 0)) (fun _ hx => ((mem_changes_raise h).1 hx).2)
    (fun _ hi => (mem_changes_raise h).2 ⟨rfl, hi⟩)
    (fun _ hx => Prod.ext rfl ((mem_changes_raise h).1 hx).1.symm) fun _ _ => rfl

variable {P : PD} {o : P.Orientation} (X : ResolutionCubeData P o)
  {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {S : (Fin P.numCrossings → Fin 6) → FloerSlice}
  {K : ∀ v : lastLinks P.numCrossings 5, Wall F (S v).datum r} (L : Slab r)
  {p : ∀ ⦃v u : lastLinks P.numCrossings 5⦄, u < v → Passage (K v) (K u)}

/-- **The official families** of the data `X` of a cube of resolutions, on the passages `p` between
walls: they are joined along the necks `a`.  The chain groups of the vertices are those of the
slices, along `c`, and the official maps `m` count the solutions over the families, up to the signs
`κ`. -/
structure IsOfficialSystem
    (a : ∀ ⦃v z u : lastLinks P.numCrossings 5⦄ (h : u < z) (h' : z < v),
      (p (h.trans h')).Neck (p h') (p h))
    (Q : ∀ ⦃v u : lastLinks P.numCrossings 5⦄ (h : u < v),
      Family (p h).bundle (Times (changes v.1 u.1)))
    (c : ∀ v : P.Crossing → Fin 2, FloerChain (X.aux v) (X.field v) ≃+ (S (lastLink v)).Chain)
    (m : ∀ v u : P.Crossing → Fin 2, u < v →
      FloerChain (X.aux v) (X.field v) →+ FloerChain (X.aux u) (X.field u))
    (κ : (P.Crossing → Fin 2) → (P.Crossing → Fin 2) → ℤˣ) : Prop where
  isIn ⦃v u⦄ (h : u < v) : (Q h).IsIn (p h).ends (p h).late ((p h).dataOff (⋃ v, (K v).core)ᶜ)
  isComplete ⦃v u⦄ (h : u < v) : (p h).IsComplete (Q h) 3
  exists_isJoinedAlong ⦃v z u⦄ (h₁ : u < z) (h₂ : z < v) : ∃ g,
    IsFace (changes v.1 z.1) (changes z.1 u.1) id
      (isCut_changes (v := v.1) (w := z.1) (u := u.1) h₁ h₂).equiv g ∧
      (a h₁ h₂).IsJoinedAlong L (Q (h₁.trans h₂)) (Q h₂) (Q h₁)
        (isCut_changes (v := v.1) (w := z.1) (u := u.1) h₁ h₂).equiv
          fun l => g l + (2 * (r + 4) + 5 / 4)
  map_differential (v x) : c v (floerDifferential (X.aux v) (X.field v) x) =
    (S (lastLink v)).boundary (c v x)
  exists_isSign ⦃v z u⦄ (h₁ : u < z) (h₂ : z < v) : ∃ χ : ℤˣ,
    (a (lastLink_lt.2 h₁) (lastLink_lt.2 h₂)).IsSign L (fun _ => χ) ∧
      (κ v z * κ z u * κ v u : ℤ) = -(productSign Unit ℝ * lastSign Unit) * χ
  map_apply ⦃v u⦄ (h : u < v) (d : ℕ) : d + 1 = (differing v u).card → ∀ x, c u (m v u h x) =
    (κ v u * (quotientSign d * (-1) ^ (d * (d - 1) / 2)) * frameSign (timesBasis h) : ℤ) •
      ofMatrix ((p (lastLink_lt.2 h)).number (isComplete (lastLink_lt.2 h))) (c v x)
  edge_eq (u : P.Crossing → Fin 2) (i : P.Crossing) (hi : u i = 0) :
    m (update u i 1) u (lt_update hi) =
      cobordismChainMap (X.cobordism (update u i 1) u (le_update_one u i))
        (X.complex (update u i 1) u (le_update_one u i))
        (X.hasNoClosedComponent (update u i 1) u (le_update_one u i))
        (X.isRegular (update u i 1) u (le_update_one u i))
        ⟨X.base (update u i 1), X.base_isFraming (update u i 1)⟩
        ⟨X.base u, X.base_isFraming u⟩

end FurtherProofs.SingularCube
