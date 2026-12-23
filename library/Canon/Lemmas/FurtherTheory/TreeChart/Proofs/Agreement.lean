/-
The definition of the lasagna algebra of foam homology agrees with the construction of its source.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Proofs.IsotopyEnds
import Canon.Lemmas.FurtherTheory.TreeChart.Proofs.OfFormula

/-!
# Lasagna algebras of foam homology and the tree formula

`FoamCat.IsFoamKhRAlgebra` describes the lasagna algebra of foam homology by shells, isotopies and
straight two-ball diagrams.  In the source every lasagna diagram is cut open along a tree that joins
its spheres, and acts by the foams of the classes, side by side, followed by the map of a movie.
The two say the same.

## Main result

* `FoamCat.isFoamKhRAlgebra_iff_formula`: **the agreement.**
-/

open Set Function Metric Knot GlFoam Lasagna
open scoped ContDiff Manifold

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3

/-- The 3-sphere in four-dimensional space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

open FurtherTheory.TreeChart in
/-- **Agreement with the construction of the source.**  A lasagna algebra is one of foam homology
exactly when natural identifications of its modules with the homology of drawn links turn the map of
every lasagna diagram into the map by which the source defines it: cut the diagram open along a
tree that joins its spheres, so that `ℝ³ × [0, 1]` is left, put the foams of the classes side by
side and apply the map of a movie of the cobordism that the surface is there.  The links may be
arbitrary, seen in space after isotopies of their spheres. -/
theorem isFoamKhRAlgebra_iff_formula {N : ℕ} {k : Type} [CommRing k] (A : Lasagna.Theory.{0} k N) :
    IsFoamKhRAlgebra A ↔
    ∃ e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
        ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p),
      IsTransportNatural A e ∧
      ∀ (n : ℕ) (L K : Fin n → SphereLink) (T M : SphereLink) (D : Lasagna.Diagram L T)
        (g : Fin n → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (g₀ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
        (hg : ∀ i, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (g i))
        (hg₀ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g₀)
        (hL : ∀ i, (L i).IsMappedTo (g i) (K i)) (hT : T.IsMappedTo g₀ M)
        (X : Fin n → DrawnLink) (Y : Fin (n + 1) → DrawnLink) (Z : DrawnLink)
        (hX : ∀ i, IsVerticalLink (K i) (X i).link) (hZ : IsVerticalLink M Z.link)
        (Φ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 4))
        (S : LinkCobordism (Y (Fin.last n)).link Z.link)
        (f : KhR N k (Y (Fin.last n)).diagram →ₗ[k] KhR N k Z.diagram),
        (∀ h, h = g₀ ∨ h ∈ range g → ∃ G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3,
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × S3 => G q.1 q.2) ∧
          (∀ x, G 0 x = x) ∧ ∀ x, G 1 x = h x) →
        IsTreeChart D X g g₀ Φ → IsRow X Y → IsCobordismIn D Φ S →
        IsMovieMap N k (Y (Fin.last n)) Z S f →
        ∀ (d : Fin n → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)), ∃ y : ∀ j, KhR N k (Y j).diagram,
          IsRowProduct N k (fun i => (e (X i) (K i) (hX i) (d i)
            (A.transport (g i) (hg i) (L i) (K i) (hL i) (d i) (v i))).1) y ∧
          (e Z M hZ _ (A.transport g₀ hg₀ T M hT _ (A.evaluate D d v))).1 =
            f (y (Fin.last n)) := by
  constructor
  · rintro ⟨e, ht, hs, hc⟩
    exact ⟨e, ht, fun n L K T M D g g₀ hg hg₀ hL hT X Y Z hX hZ Φ S f hi hΦ hY hS hf d v =>
      exists_eval_eq_of_isotopyEnds ⟨ht, hs, hc⟩ D hg hg₀ hL hT hX hZ
        (fun i => hi _ (.inr ⟨i, rfl⟩)) (hi _ (.inl rfl)) hΦ hY hS hf d v⟩
  · rintro ⟨e, hn, h⟩
    obtain ⟨a, b, c⟩ := isReading_of_formula hn fun n L K T M D g g₀ hg hg₀ hL hT X Y Z hX hZ Φ S f
      hi hi₀ => h n L K T M D g g₀ hg hg₀ hL hT X Y Z hX hZ Φ S f
        (by rintro _ (rfl | ⟨i, rfl⟩); exacts [hi₀, hi i])
    exact ⟨e, a, b, c⟩

end FoamCat

end
