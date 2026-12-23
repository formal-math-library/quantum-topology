/-
The change of an admissible colouring of an H-triangulation within its class.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Admissible
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.Instance
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.Sweep
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ShiftColouring

/-!
# The scalar state sum depends on the colouring only through its class

Two admissible colourings of one class are joined by changes at one point at a time. A change at
a point that is no vertex changes nothing; the star of a vertex is a sphere with two link edges,
so a change there keeps the state sum by the sweep.

## Main results

* `SpineCalculus.rankedSum_eq_of_represents`
-/

open TuraevViro RelativeModular
open scoped Manifold

universe w₁ w u

namespace SpineCalculus

namespace TetComplex

open scoped Classical in
/-- A shift by a potential that vanishes off a vertex keeps the state sum. -/
theorem rankedSum_shift_of_eq_zero {K : TetComplex} {v : K.Vertex} {G : Type w₁} [AddCommGroup G]
    {Z : Set G} {k : Type w} [Field k] {Λ : Type u} [DecidableEq Λ] {S : SymbolSystem G Z k Λ}
    {P : LinkSphere {t : K.Tet // ∃ i, K.vertex t i = v} {f : K.Face // K.IsFaceAt v f}
      {e : K.Edge // v ∈ K.ends e}} (hP : K.IsStarSphere v P) {eS eN : K.Edge}
    (hSv : v ∈ K.ends eS) (hNv : v ∈ K.ends eN) (hne : eS ≠ eN)
    (hlink : ∀ e, e ∈ K.link ∧ v ∈ K.ends e ↔ e = eS ∨ e = eN) (hS : S.IsRankFree)
    (hZ : RelativeModular.IsSmallSymmetric Z) {Φ : K.Colouring G} {g : K.Vertex → G}
    (hΦ : Φ.IsAdmissible Z) (hΦ' : (Φ.shift g).IsAdmissible Z) (hg : ∀ u, u ≠ v → g u = 0)
    (rk : K.Vertex ↪ ℕ) : K.rankedSum rk S Φ = K.rankedSum rk S (Φ.shift g) := by
  obtain ⟨x, rfl⟩ : ∃ x, g = Pi.single v x := ⟨g v, funext fun u => by
    by_cases h : u = v
    · rw [h, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, hg u h]⟩
  exact rankedSum_shift_single hP hSv hNv hne hlink hS hZ hΦ hΦ' rk

end TetComplex

variable {k : Type w} [Field k] {G : Type w₁} [AddCommGroup G] {X : Set G}
  {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {Λ : Type u} [DecidableEq Λ]

/-- The scalar sum does not change with a change of the colouring at one point. -/
theorem rankedSum_eq_of_shift {L : Set M} (H : HTriangulation M L)
    {π : H.tri.Tet → Equiv.Perm (Fin 4)}
    (hπ : H.tri.IsPositiveNumbering o π) (rk : (toTetComplex H hπ).Vertex ↪ ℕ)
    (S : SymbolSystem G X k Λ) (hS : S.IsRankFree) (hX : IsSmallSymmetric X)
    (Φ : (toTetComplex H hπ).Colouring G) (v : M) (x : G) (hΦ : Φ.IsAdmissible X)
    (hΦ' : (Φ.shift fun w => open Classical in (Pi.single v x : M → G) w).IsAdmissible X) :
    (toTetComplex H hπ).rankedSum rk S Φ = (toTetComplex H hπ).rankedSum rk S
      (Φ.shift fun w => open Classical in (Pi.single v x : M → G) w) := by
  classical
  by_cases hv : ∃ w : (toTetComplex H hπ).Vertex, (w : cornerSet H) = v
  · obtain ⟨w, rfl⟩ := hv
    obtain ⟨eS, eN, hSv, hNv, hne, hlink⟩ := exists_two_linkEdges_toTetComplex hπ w
    obtain ⟨P, hP⟩ := exists_isStarSphere_toTetComplex hπ w
    exact TetComplex.rankedSum_shift_of_eq_zero hP hSv hNv hne hlink hS hX hΦ hΦ'
      (fun u hu => Pi.single_eq_of_ne (fun h => hu (Subtype.ext h)) _) rk
  · have h : (fun u : (toTetComplex H hπ).Vertex =>
        (Pi.single v x : M → G) ((u : cornerSet H) : M)) = fun _ => 0 :=
      funext fun u => Pi.single_eq_of_ne (fun hu => hv ⟨u, hu⟩) _
    rw [h]
    congr 1
    obtain ⟨f, hn, ha⟩ := Φ
    simp [TetComplex.Colouring.shift]

/-- The scalar sum depends only on the class of the admissible colouring. -/
theorem rankedSum_eq_of_represents (S : SymbolSystem G X k Λ) (hX : IsSmallSymmetric X)
    (hS : S.IsRankFree) (φ : FirstCohomologyClass M G) {L : Set M} (H : HTriangulation M L)
    (π : H.tri.Tet → Equiv.Perm (Fin 4)) (hπ : H.tri.IsPositiveNumbering o π)
    (rk : (toTetComplex H hπ).Vertex ↪ ℕ) (Φ Φ' : H.Colouring G) (ha : Φ.IsAdmissible X)
    (ha' : Φ'.IsAdmissible X) (hr : Φ.Represents φ) (hr' : Φ'.Represents φ) :
    (toTetComplex H hπ).rankedSum rk S (toColouring H Φ hπ) =
      (toTetComplex H hπ).rankedSum rk S (toColouring H Φ' hπ) := by
  have hchain := reflTransGen_isAdmissible hX ha ha' hr hr'
  clear ha' hr'
  induction hchain with
  | refl => rfl
  | @tail Φ₁ Φ₂ _ h ih =>
    obtain ⟨h₁, h₂, v, x, hval⟩ := h
    rw [ih, toColouring_eq_shift H hπ _ hval]
    exact rankedSum_eq_of_shift H hπ rk S hS hX _ v x (toColouring_isAdmissible H Φ₁ hπ h₁)
      (toColouring_eq_shift H hπ _ hval ▸ toColouring_isAdmissible H Φ₂ hπ h₂)

end SpineCalculus
