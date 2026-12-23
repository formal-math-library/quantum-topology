/-
The signed coefficient that a class of triangles gives for all regular families.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleSignUnique
import Canon.Lemmas.FloerApplications.Signs.Triangle.Twist
import Canon.Lemmas.FurtherNotions.SignedEdges.RegularSigns
import Canon.Lemmas.FurtherNotions.UnbrokenTriangles.ImmersedCount
import Canon.Lemmas.FurtherNotions.UnbrokenTriangles.SignedCount

/-!
# Signed coefficients of triangle maps from one class

Let one class alone, of index zero, have its multiplicity at a point and no negative multiplicity at
points that see the discs.  Then the signed coefficient of the triangle map is the sum of the signs
of its triangles.  When no disc can split off from these, and for the complex structure there is one
of them and it is immersed, the coefficient is one unit for all regular families.  Each of the two
units is the coefficient in a system of orientations or in its negative.

## Main results

* `FurtherNotions.UnbrokenTriangles.levelCount_eq_finsum`: the coefficient of a family.
* `FurtherNotions.UnbrokenTriangles.exists_units_levelCount`: the unit.
* `FurtherNotions.UnbrokenTriangles.exists_levelCount_eq`: a system with a given unit.
-/

open Complex Set Metric HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.UnbrokenTriangles

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {P : Set D.Surface} (hP : SeesDiscs D i j l P)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}
  {z : D.Surface} (hz : z ∉ ⋃ a, familySet D.curve a) {n : ℤ} (hn : IsTriangleMultiplicity z k n)
  (huniq : ∀ ψ : D.TriClass x y v,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
    IsTriangleMultiplicity z ψ n → (∀ s ∈ P, ∀ m, IsTriangleMultiplicity s ψ m → 0 ≤ m) → ψ = k)
  {𝒥ab 𝒥bc 𝒥ac :
    Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

include Δ hij hjl hil hP hz hn huniq in
/-- **The signed coefficient of a family** is the sum of the signs of the triangles of the class. -/
theorem levelCount_eq_finsum {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d))} {G : Set (D.Generator i j)}
    (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0)
    {Iab Ibc Iac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
    {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Iab Ibc Iac T K) :
    o.levelCount z K x y v n =
      ∑ᶠ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k, o.triangleSign K k u := by
  classical
  refine (finsum_eq_single _ k fun ψ hψ => ?_).trans (if_pos ⟨fun μ => ⟨fun h =>
    (Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl)
      (D.transverse i l hil) k).unique h hμ, fun h => h ▸ hμ⟩, fun m => ⟨fun h =>
    (existsUnique_isTriangleMultiplicity (D.notMem_circle hz i) (D.notMem_circle hz j)
      (D.notMem_circle hz l) k).unique h hn, fun h => h ▸ hn⟩⟩)
  split_ifs with h
  · exact finsum_mem_eq_zero_of_forall_eq_zero fun u hu => absurd (huniq ψ ((h.1 0).2 rfl)
      ((h.2 n).2 rfl) fun s hs m hm =>
        (Δ.multiplicity_nonneg_of_triangle hK hu (hP.notMem s hs) hm).1) hψ
  · rfl

variable {G : Set (D.Generator i j)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac {K | FarFloer.Signs.IsTamedTriangleFamily
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) K} G)
  (hk : ∀ s ∈ P, IsTriangleMultiplicity s k 0)
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
    (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) k = {u})
  (Λ : ImmersedTriangle (D.curve i) (D.curve j) (D.curve l) u)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)

include hij hjl hil hP hz hn huniq hk hu Λ hp hp' in
/-- **One unit for all families**: the signed coefficient of every regular family is the sign of the
one triangle of the complex structure. -/
theorem exists_units_levelCount : ∃ c : ℤˣ,
    o.HasTriangleSign (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) k u c ∧
    ∀ (J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (T : ℝ)
      (K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
      (∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J m)) →
      IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
        Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T K →
      (∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k, IsRegularTriangle p K
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
        x.1 y.1 v.1 u) → o.levelCount z K x y v n = c := by
  have hμ := isTriangleIndex_of_immersed hu Λ
  have hreg : ∀ w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) k, IsRegularTriangle p
        (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d))
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
        x.1 y.1 v.1 w := fun w hw => ImmersedTriangle.isRegularTriangle Δ hij hjl hil
    ((hu.le hw : w = u) ▸ Λ) hw hp hp'
  have hI := Δ.isNearlySymmetricPathFor_complexStructurePath
  have hfam := Δ.isTriangleFamily_complexStructure i j l
  obtain ⟨ε, hε, hs, he⟩ := SignedEdges.exists_hasTriangleSign_of_regular Δ hij hjl hil hp hp' hI hI
    hI hfam o (FarFloer.Signs.isTamedTriangleFamily_of_isTriangleFamily (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
      (fun c => (D.curve_isSmoothEmbedding i c).contMDiff.comp contMDiff_circleExp)
      (fun c => (D.curve_isSmoothEmbedding j c).contMDiff.comp contMDiff_circleExp)
      (fun c => (D.curve_isSmoothEmbedding l c).contMDiff.comp contMDiff_circleExp) hfam) hμ
    (hu.ge rfl) (hreg u (hu.ge rfl))
  obtain ⟨c, rfl⟩ : ∃ c : ℤˣ, (c : ℤ) = ε := hε.elim (fun h => ⟨1, h.symm⟩) fun h => ⟨-1, h.symm⟩
  refine ⟨c, hs, fun J T K hJ hK hreg' => ?_⟩
  rw [levelCount_eq_finsum Δ hij hjl hil hP hz hn huniq o hμ hK, ← finsum_triangleSign_eq Δ hij hjl
    hil hP hk hμ hp hp' o (fun _ => hI) hfam hreg hJ hK hreg', hu, finsum_mem_singleton, he]

include hij hjl hil hP hz hn huniq o hk hu Λ hp hp' in
/-- **A system with a given coefficient**, for the same systems of the pairs. -/
theorem exists_levelCount_eq (c : ℤˣ) : ∃ o' : TriangleOrientation oab obc oac Jab Jbc Jac
      {K | FarFloer.Signs.IsTamedTriangleFamily (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) K} G,
    ∀ (J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (T : ℝ)
      (K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
      (∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J m)) →
      IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
        Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T K →
      (∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k, IsRegularTriangle p K
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
        x.1 y.1 v.1 u) → o'.levelCount z K x y v n = c := by
  obtain ⟨c₀, hc₀, h⟩ := exists_units_levelCount Δ hij hjl hil hP hz hn huniq o hk hu Λ hp hp'
  rcases eq_or_ne c₀ c with rfl | hne
  · exact ⟨o, h⟩
  let o' := FarFloer.Signs.twistTriangle o (fun _ _ _ _ => -1) (oab' := oab) (obc' := obc)
    (oac' := oac) (χab := fun _ _ _ => 1) (χbc := fun _ _ _ => 1) (χac := fun _ _ _ => 1)
    (fun _ _ _ _ _ _ _ _ _ => (one_mul _).symm) (fun _ _ _ _ _ _ _ _ _ => (one_mul _).symm)
    (fun _ _ _ _ _ _ _ _ _ => (one_mul _).symm) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl
  obtain ⟨c₁, ⟨hK, hu', r, b, hr, hmap, hlin, hm, hn', hb, hs⟩, h'⟩ :=
    exists_units_levelCount Δ hij hjl hil hP hz hn huniq o' hk hu Λ hp hp'
  replace hs : (-1 : ℤ) * o.sign k _ r b = c₁ := hs
  have h0 : (c₀ : ℤ) = -c₁ :=
    o.hasTriangleSign_unique hc₀ ⟨hK, hu', r, b, hr, hmap, hlin, hm, hn', hb, by omega⟩
  obtain rfl : c₁ = c := by
    rw [Int.units_ne_iff_eq_neg.1 hne, Units.val_neg, neg_inj] at h0
    exact (Units.ext h0).symm
  exact ⟨o', h'⟩

end FurtherNotions.UnbrokenTriangles

end
