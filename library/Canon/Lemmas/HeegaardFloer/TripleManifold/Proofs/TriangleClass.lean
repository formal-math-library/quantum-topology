/-
The Spin^c structures of the classes of triangles on the four-manifold of a Heegaard triple.
-/
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Placement
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Smooth
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.TriangleClass
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Proofs.TriangleValue
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.ChernSquare
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.PlacedDomain
import Canon.Lemmas.Manifold3.HandlebodyUnionDiagram
import Canon.Lemmas.Manifold3.Proofs.HandlebodyFieldExists

/-!
# The `Spin^c` structures of the classes of triangles

A pointed Heegaard triple has a four-manifold `X`, on which every class `ψ` of triangles has a
`Spin^c` structure `s_z(ψ)`.  The number `c₁(s_z(ψ))²` computed on the surface of the triple is the
square of the first Chern class of this structure.

## Main result

* `FloerAnalysis.exists_isTriangleSpinClass`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

open HeegaardFloer TripleManifold TriangleSpinClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- **The `Spin^c` structures of the classes of triangles.**

A pointed Heegaard triple has a compact oriented four-manifold `X`, the union of the product of the
surface and a triangle with the products of the three handlebodies and its sides.  The closed
three-manifold `M` of the first two families of circles and that of the first and the third, `N`,
are parts of its boundary.  Every class `ψ` of triangles has a structure `s_z(ψ)` on `X`, and the
number `c₁(s_z(ψ))²` computed from the triple is the square of the first Chern class of every such
structure. -/
theorem exists_isTriangleSpinClass (hT : IsPointedTriple a b c z) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ChartedSpace (EuclideanHalfSpace 4) X) (_ : IsManifold (𝓡∂ 4) ∞ X)
      (o : Manifold.Orientation (𝓡∂ 4) X) (ι : Fin 3 → S → Manifold3.handlebody d)
      (h : Space ι ≃ₜ X) (M N : BordismB.ClosedOrientedManifold 3) (U V : Set M.carrier)
      (U' V' : Set N.carrier) (κ : S → M.carrier) (κ' : S → N.carrier)
      (p : M.carrier × unitInterval → X) (e : N.carrier → X), IsTripleManifold a b c o h ∧
        IsPlacement M.orientation N.orientation U U' κ κ' p e ∧
        IsComplexHeegaardDiagram M.orientation d 1 U V (fun i => κ ∘ a i) (fun i => κ ∘ b i)
          (fun _ => κ z) κ ∧
        IsComplexHeegaardDiagram N.orientation d 1 U' V' (fun i => κ' ∘ a i) (fun i => κ' ∘ c i)
          (fun _ => κ' z) κ' ∧
        ∀ {x y v : SymmetricProductSpace S d}
          (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v),
          (∃ s : SpinCStructure o,
            IsTriangleSpinClass M.orientation N.orientation s p e U V U' V' κ κ' a b c z ψ) ∧
          ∀ s : SpinCStructure o,
            IsTriangleSpinClass M.orientation N.orientation s p e U V U' V' κ κ' a b c z ψ →
              ∀ q, HasTriangleChernSquare z ψ q ↔ IsChernSquare o s q := by
  have := hT.1.compactSpace
  have habc (i : Fin 3) : IsAttachingFamily (![a, b, c] i) z := by
    fin_cases i
    exacts [hT.2.1, hT.2.2.1, hT.2.2.2.1]
  obtain ⟨oS, hoS⟩ := Diag.exists_complexPositive_orientation S
  have hoS' (p) : oS.toFun p = PlanarDomain.complexOrientation :=
    (hoS p).trans (Complex.basisOneI.orientation_reindex _)
  choose V _ _ _ _ _ oV k w c₀ e₀ hV hw using fun i =>
    Manifold3.exists_isHandlebodyField hT.1 (habc i) oS
  obtain ⟨X, _, _, _, _, _, o, j, f, ι, h, hG, hj, hf, hjo, hs, hX⟩ :=
    exists_isGluing_isTripleManifold hoS' hV
  obtain ⟨M, N, u, v, u', v', p, e, hM, hN, hcu, hcv, heu, hev, hP⟩ := hG.exists_isPlacement hj hV
  have hM' := hM.isComplexHeegaardDiagram (hV 0) (hV 1) hoS' hT.2.1 hT.2.2.1 hT.2.2.2.2.1
  have hN' := hN.isComplexHeegaardDiagram (hV 0) (hV 2) hoS' hT.2.1 hT.2.2.2.1 hT.2.2.2.2.2.1
  refine ⟨X, _, ‹_›, ‹_›, _, ‹_›, o, ι, h, M, N, _, _, _, _, _, _, p, e, hX, hP, hM', hN', fun ψ =>
    ⟨hG.exists_isTriangleSpinClass hj hjo hV hT.2.1 hw hM hN hcu hcv heu hev ψ, fun s hs' q =>
      hasTriangleChernSquare_iff hT hX fun P ja jb jc l hP' hl => ?_⟩⟩
  obtain ⟨ζ, hζ, hζ'⟩ := hG.exists_isClosedDomain hT hX.isHandlebodyOf hf hs hcu hcv hev hP'
  exact ⟨ζ, hζ', hP.hasChernValue hM'.complexStructure hN'.complexStructure hT hs' hP' hl
    (image_mono (prod_mono (hM'.complexStructure.range_eq.subset.trans inter_subset_left)
      subset_rfl)) subset_rfl subset_rfl subset_rfl hζ⟩

end FloerAnalysis
