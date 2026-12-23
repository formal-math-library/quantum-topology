/-
Two lasagna algebras of foam homology agree on diagrams with one ball.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Carried
import Canon.Lemmas.FurtherTheory.TreeChart.Proofs.DrawnLinks
import Canon.Lemmas.FurtherTheory.TreeChart.Proofs.EmptyRow
import Canon.Lemmas.KhovanovStudies.SurvivingClass.ProductTheory
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.Proofs.Inputs
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Proofs.Collared
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Proofs.ShellOfCollars
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Proofs.Transport

/-!
# Diagrams with one ball in two algebras of foam homology

A diagram with one ball between drawn links is the shell of a cobordism, up to isotopy.  So if the
modules of a lasagna algebra are identified with foam homology and shells act by movies, the map of
the diagram is that of a movie.  Hence such identifications for two algebras give isomorphisms
between their modules, for all links: isotopies of the sphere make the links vertical.  These
isomorphisms commute with the maps of all diagrams with one ball.

## Main results

* `FoamCat.reading_evaluate_eq`: the readings of diagrams with one ball between drawn links.
* `FoamCat.exists_equiv_of_shells`: **the isomorphisms.**
-/

open Metric Knot Lasagna FurtherTheory.TreeChart
open KhovanovStudies.ProductTheory (prodTheory of_eq_of_iff)
open scoped Manifold ContDiff DirectSum

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {N : ℕ} {A B : Theory.{0} k N}
  {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
    ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}
  {e' : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
    ∀ p : ℤ × ℤ, B.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}
  (hN : 1 ≤ N)
  (he : ∀ X Y K K' hK hK' S f (E : Diagram (fun _ : Unit => K) K'), IsOrientedShellOver E S →
    IsMovieMap N k X Y S f → ∀ p x,
      (e Y K' hK' _ (A.evaluate E (fun _ => p) fun _ => x)).1 = f (e X K hK p x).1)
  (he' : ∀ X Y K K' hK hK' S f (E : Diagram (fun _ : Unit => K) K'), IsOrientedShellOver E S →
    IsMovieMap N k X Y S f → ∀ p x,
      (e' Y K' hK' _ (B.evaluate E (fun _ => p) fun _ => x)).1 = f (e' X K hK p x).1)

include hN he he'

/-- **Diagrams with one ball between drawn links** are read alike: classes of two algebras with the
same reading have values with the same reading. -/
theorem reading_evaluate_eq {X Y : DrawnLink} {K T : SphereLink} (hK : IsVerticalLink K X.link)
    (hT : IsVerticalLink T Y.link) (D : Diagram (fun _ : Unit => K) T) {p : ℤ × ℤ}
    {x : A.space K p} {y : B.space K p} (h : (e' X K hK p y).1 = (e X K hK p x).1) :
    (e' Y T hT _ (B.evaluate D (fun _ => p) fun _ => y)).1 =
      (e Y T hT _ (A.evaluate D (fun _ => p) fun _ => x)).1 := by
  let P := prodTheory A B
  obtain ⟨D₁, δ, hδ, hδ1, hb, hin, hout, h₁⟩ := Diagram.exists_collared.{0, 0} D
  obtain ⟨S, E, hE, h₂⟩ := D₁.exists_isOrientedShellOver P hK hT hδ hδ1 hb hin hout
  obtain ⟨f, hf, -⟩ := FurtherTheorems.LinksInSpheres.hasOneMovieMap (k := k) hN X Y S
  obtain ⟨ha, hb⟩ := of_eq_of_iff.1 ((h₂ (fun _ => p) fun _ => (x, y)).trans
    ((P.totalMap_of D₁ p (x, y)).symm.trans
      ((LinearMap.congr_fun (h₁ P) _).trans (P.totalMap_of D p (x, y)))))
  exact (coe_eq_of_of_eq hT hb).symm.trans ((he' X Y K T hK hT S f E hE hf p y).trans
    ((congrArg f h).trans ((he X Y K T hK hT S f E hE hf p x).symm.trans
      (coe_eq_of_of_eq hT ha))))

/-- **Two algebras whose shells act by movies have isomorphic modules**: the isomorphisms keep the
classes of drawn links and commute with the maps of diagrams with one ball. -/
theorem exists_equiv_of_shells :
    ∃ θ : ∀ K p, A.space K p ≃ₗ[k] B.space K p,
      (∀ X K hK p x, (e' X K hK p (θ K p x)).1 = (e X K hK p x).1) ∧
      ∀ (K T : SphereLink) (D : Diagram (fun _ : Unit => K) T) (p : ℤ × ℤ) (x : A.space K p),
        θ T _ (A.evaluate D (fun _ => p) fun _ => x) =
          B.evaluate D (fun _ => p) fun _ => θ K p x := by
  choose g K' X hi hm hv using exists_isotopyEnd_isVerticalLink
  have hi' : ∀ L, Manifold.IsSmoothlyIsotopicRefl (g L) := fun L => by
    obtain ⟨G, hG, h0, h1⟩ := hi L
    exact .of_family hG h0 h1
  have hg : ∀ L, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (g L) :=
    fun L => preserves_of_isotopicRefl (hi' L)
  let θ : ∀ K p, A.space K p ≃ₗ[k] B.space K p := fun K p =>
    A.transport (g K) (hg K) K (K' K) (hm K) p ≪≫ₗ e (X K) (K' K) (hv K) p ≪≫ₗ
      (e' (X K) (K' K) (hv K) p).symm ≪≫ₗ (B.transport (g K) (hg K) K (K' K) (hm K) p).symm
  have hθ : ∀ K p x, (e' (X K) (K' K) (hv K) p
      (B.transport (g K) (hg K) K (K' K) (hm K) p (θ K p x))).1 =
        (e (X K) (K' K) (hv K) p (A.transport (g K) (hg K) K (K' K) (hm K) p x)).1 :=
    fun K p x => by simp [θ]
  refine ⟨θ, fun Y K hK p x => ?_, fun K T D p x => ?_⟩
  · obtain ⟨D, hD⟩ := exists_diagram_eq_transport.{0, 0} (hg K) (hm K)
    obtain ⟨y, hy⟩ := (e' Y K hK p).surjective (e Y K hK p x)
    have h := reading_evaluate_eq hN he he' hK (hv K) D (congrArg Subtype.val hy)
    rw [coe_eq_of_of_eq (hv K) (hD A p x), coe_eq_of_of_eq (hv K) (hD B p y), ← hθ] at h
    rw [← (B.transport (g K) (hg K) K (K' K) (hm K) p).injective
      ((e' (X K) (K' K) (hv K) p).injective (Subtype.ext h)), hy]
  · obtain ⟨Φ, hΦ, hΦn, hΦg⟩ := exists_shellExtension (hi' T)
    obtain ⟨φ, hφ, hφn, hφg⟩ := exists_shellExtension (hi' K)
    obtain ⟨D', -, -, hD'⟩ := exists_carriedDiagram (prodTheory A B) hΦ hΦn
      (fun p => by simpa using hΦg p 1 (by norm_num)) (hg T) (fun _ : Unit => hφ) (fun _ => hφn)
      (fun _ p => by simpa using hφg p 1 (by norm_num)) (fun _ => hg K) (fun _ => hm K) (hm T) D
    obtain ⟨ha, hb⟩ := of_eq_of_iff.1 (hD' (fun _ => p) fun _ => (x, θ K p x))
    refine (B.transport (g T) (hg T) T (K' T) (hm T) _).injective
      ((e' (X T) (K' T) (hv T) _).injective (Subtype.ext ?_))
    rw [hθ]
    exact (coe_eq_of_of_eq (hv T) ha).symm.trans
      ((reading_evaluate_eq hN he he' (hv K) (hv T) D' (hθ K p x)).symm.trans
        (coe_eq_of_of_eq (hv T) hb))

end FoamCat

end
