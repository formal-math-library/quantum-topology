/-
Lemmas only: signed counts of the triangles of one regular family.
-/
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.AntichainEnds
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.GroupTheory.OrbitSumFibre
import Canon.Lemmas.Links5.RegularTriangle
import Canon.StatementNotions.SignedTriangleMap

/-!
# Signed counts of the triangles of a regular family

The triangles of a regular family are cut out transversally, and the coefficients of the map with
one generator in a corner are signed counts of triangles.

## Main results

* `FurtherProofs.ContactClass.hasRegularTriangles_of_isRegularFamily`: transversality.
* `FurtherProofs.ContactClass.middleCoefficient_single`: one generator in the middle corner.
* `FurtherProofs.ContactClass.firstCoefficient_single`: one generator in the first corner.
-/

open Set HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation middleCoefficient firstCoefficient)
open FloerTheory.TriangleLevels (signedTriangles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

open Classical in
/-- A sum over the tuples that the identity carries to one tuple. -/
private theorem finsum_carries_id {S : Type*} [TopologicalSpace S] {d : ℕ}
    {T : Set (SymmetricProductSpace S d)} (v : T) (F : T → ℤ) :
    ∑ᶠ w : T, (if Carries id w.1 v.1 then F w else 0) = F v :=
  (finsum_eq_single _ v fun _ hw => if_neg fun h => hw (Subtype.ext ((carries_id_iff _ _).1 h).symm)
    ).trans (if_pos ((carries_id_iff _ _).2 rfl))

section Coefficients

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b c : Fin d → Set S}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
  {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
  {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {P : Set ↥(torus a ∩ torus b)} (τ : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 P) (z : S)
  (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))

/-- **One generator in the middle corner** has the signed counts of triangles as coefficients. -/
theorem middleCoefficient_single (x : ↥(torus a ∩ torus b)) (t : ↥(torus b ∩ torus c))
    (v : ↥(torus a ∩ torus c)) (n : ℤ) :
    middleCoefficient τ z K id (Finsupp.single (t, ⟨0, mem_Iic.2 le_rfl⟩) 1) 1 x v.1 n =
      τ.levelCount z K x t v n := by
  refine (finsum_carries_id v _).trans ?_
  simp

/-- **One generator in the first corner** has the signed counts of triangles as coefficients. -/
theorem firstCoefficient_single (t : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c))
    (v : ↥(torus a ∩ torus c)) (n : ℤ) :
    firstCoefficient τ z K id (Finsupp.single (t, ⟨0, mem_Iic.2 le_rfl⟩) 1) 1 y v.1 n =
      τ.levelCount z K t y v n := by
  refine (finsum_carries_id v _).trans ?_
  simp

end Coefficients

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (r₁ : Δ.IsRegularPath p i j hij (J i j))
  (r₂ : Δ.IsRegularPath p j l hjl (J j l)) (r₃ : Δ.IsRegularPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)} (τ : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)

include hij hjl hil hp hp' r₁ r₂ r₃ hK

/-- **The triangles of a regular family are cut out transversally.** -/
theorem hasRegularTriangles_of_isRegularFamily :
    Published5.HasRegularTriangles (K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) _)
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) :=
  let ⟨h, _, _, hfam⟩ := hK
  (Links5.hasRegularTriangles_iff Δ hij hjl hil r₁.path r₂.path r₃.path hfam hp hp').2 h

/-- Signed counts by classes are signed counts of triangles. -/
theorem levelCount_eq_signedTriangles (hk : D.k = 1) (m : Fin D.k) {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l}
    (h : FloerTheory.TriangleLevels.HasTriangleAntichain ∅ x y v) (n : ℤ) :
    τ.levelCount (D.w m) K x y v n = signedTriangles τ K (D.w m) x y v n := by
  classical
  have := FloerTheory.TriangleLevels.finite_levelTriangle_of_antichain Δ hij hjl hil hp hp' r₁ r₂ r₃
    hK hk m h n
  refine Eq.trans ?_ (finsum_eq_finsum_finsum_mem_preimage (fun t : MinusTriangle.LevelTriangle
    (D.curve i) (D.curve j) (D.curve l) (D.w m) K x y v n => t.1.1.1) _).symm
  refine finsum_congr fun ψ => ?_
  split_ifs with hψ
  · refine (finsum_mem_eq_of_bijOn (fun t => t.1.2.1) ⟨?_, ?_, ?_⟩ ?_).symm
    · rintro t rfl
      exact t.1.2.2
    · rintro ⟨⟨⟨ψ, h⟩, u, hu⟩, hn⟩ rfl ⟨⟨⟨ψ', h'⟩, u', hu'⟩, hn'⟩ e e'
      obtain rfl : ψ' = ψ := e
      obtain rfl : u = u' := e'
      rfl
    · exact fun u hu => ⟨⟨⟨⟨ψ, (hψ.1 0).2 rfl⟩, u, hu⟩, (hψ.2 n).2 rfl⟩, rfl, rfl⟩
    · rintro t rfl
      rfl
  · refine (finsum_mem_eq_zero_of_forall_eq_zero fun t ht => (hψ ?_).elim).symm
    obtain rfl : t.1.1.1 = ψ := ht
    exact ⟨fun μ => ⟨fun h => (Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
      (D.transverse j l hjl) (D.transverse i l hil) _).unique h t.1.1.2, fun h => h ▸ t.1.1.2⟩,
      fun k => ⟨fun h => (existsUnique_isTriangleMultiplicity (D.w_notMem_circle' m i)
        (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) _).unique h t.2, fun h => h ▸ t.2⟩⟩

end FurtherProofs.ContactClass

end
