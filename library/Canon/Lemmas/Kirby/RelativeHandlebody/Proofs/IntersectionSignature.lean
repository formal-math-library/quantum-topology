/-
The signature of a relative 2-handlebody is the signature of its intersection form.
-/
import Canon.Lemmas.Kirby.DrawnSignature
import Canon.Lemmas.Kirby.RelativeHandlebody.Proofs.ClosedSquares
import Canon.Lemmas.Kirby.RelativeHandlebody.Proofs.TotalSpaceForms
import Canon.Lemmas.Kirby.RelativeHandlebody.Proofs.WallSignature
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.InvariantForm

/-!
# The signature of the intersection form

The signature that is read on the Kirby diagrams of a relative 2-handlebody is the signature of the
intersection form on the second homology of its total space.

## Main results

* `Kirby.HandlebodyCat.exists_intersectionForm_signature`: the signature of a morphism.
* `Kirby.KirbyDiagram.exists_signature_eq_sigPos_sub_sigNeg`: the signature of a diagram.
-/

open CategoryTheory HandleCalculus.Wall FurtherNotions.RelativeHandlebody SingularHomology
open StatementNotions.KirbyReading MixedLemmas MixedLemmas.HalfSolvable
open scoped Manifold

noncomputable section

namespace Kirby

section

variable {V : Handlebody 0 0} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
  {o : Manifold.Orientation (𝓡∂ 4) X} {n : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → V.region.Body} {F : V.region.Body → X}
  {k : Fin n → ℂ × UnknotZeroTrace.Disc → X}

/-- The second homology of the 4-manifold of a closed diagram without dotted unknots is finitely
generated. -/
theorem finite_homologyTwo_of_kirbyTangle_eq {D : KirbyDiagram 0 0}
    (hV : kirbyTangle V = KirbyTangleCat.homMk (eraseDots D)) (hX : V.IsTotalSpace o T F k) :
    Module.Finite ℤ (H₂ X) := by
  obtain ⟨m, L, Y, _, _, _, oY, g, y, hY, -, hg, hgi, hgr, hy, -⟩ :=
    exists_isTwoHandlebody_of_kirbyTangle_eq hV hX
  obtain ⟨-, -, hf⟩ := hY.bijective_push (g := ⟨g, hg.contMDiff.continuous⟩) hg hgi fun z hz => by
    change z ∈ Set.range g
    rw [hgr]
    rintro rfl
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint z).1 hz hy
  have := hY.1
  obtain ⟨e⟩ : Nonempty (H₂ Y ≃ₗ[ℤ] (Fin m → ℤ)) := nonempty_homologyTwo_twoHandlebody hY
  exact .equiv ((LinearEquiv.ofBijective _ hf).trans e).symm

end

/-- Every morphism is the Kirby tangle of a relative 2-handlebody whose intersection form has the
signature of the morphism. -/
theorem HandlebodyCat.exists_hasSquares_form {X Y : HandlebodyCat} (f : X ⟶ Y) :
    ∃ V : CollaredHandlebody X.genus Y.genus, kirbyTangle V.handlebody = tangle f ∧
      Module.Finite ℤ (integralH2 V.space) ∧
      ∃ p q : ℕ, HasSquares V.form p q ∧ (p : ℤ) - q = signature f := by
  obtain ⟨G, hG⟩ := exists_wallForms
  have ht (D : KirbyDiagram 0 0) :
      tangle (ofDiagram (g := 0) (h := 0) D) = KirbyTangleCat.homMk D :=
    (Category.id_comp _).trans (Category.comp_id _)
  have key {X Y : HandlebodyCat} {f : X ⟶ Y} {V : CollaredHandlebody X.genus Y.genus}
      {e : integralH2 V.space ≃+ G.cycles f} (he : ∀ x y, G.form f (e x) (e y) = V.form x y)
      {p q : ℕ} : HasSquares V.form p q ↔ HasSquares (G.form f) p q :=
    hasSquares_iff_of_correspondence (g := LinearMap.id) Function.surjective_id
      (f := e.toIntLinearEquiv.toLinearMap) e.surjective fun x => he x x
  obtain ⟨p, q, h, hpq⟩ := G.hasSignature_signature (fun D => by
    obtain ⟨V, e, hV, he⟩ := hG (ofDiagram (g := 0) (h := 0) (eraseDots D))
    obtain ⟨p, q, h, hpq⟩ := exists_hasSquares_of_kirbyTangle_eq (hV.trans (ht _)) V.isTotalSpace
      V.isTopologicalOrientation fun x y => V.isIntersectionNumber_iff.2 rfl
    exact ⟨p, q, (key he).1 h, hpq.trans (D.signature_fill_eraseDots .hole).symm⟩) f
  have := G.finite_cycles (fun D => by
    obtain ⟨V, e, hV, -⟩ := hG (ofDiagram (g := 0) (h := 0) (eraseDots D))
    have := finite_homologyTwo_of_kirbyTangle_eq (hV.trans (ht _)) V.isTotalSpace
    exact .equiv e.toIntLinearEquiv) f
  obtain ⟨V, e, hV, he⟩ := hG f
  exact ⟨V, hV, .equiv e.toIntLinearEquiv.symm, p, q, (key he).2 h, hpq⟩

variable {s t : ℕ} {W : Handlebody s t} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
  {o : Manifold.Orientation (𝓡∂ 4) X} {n : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → W.region.Body} {F : W.region.Body → X}
  {k : Fin n → ℂ × UnknotZeroTrace.Disc → X} {μ : TopManifold.Orientation (2 + 2) X}

/-- **The signature of a relative 2-handlebody** is that of its intersection form.  Let `f` be the
Kirby tangle of the relative 2-handlebody `W`, and let `X` be a 4-manifold of `W`.  The intersection
numbers on the second homology of `X` are the values of a bilinear form `Q`, and the signature of
`f` is the number of its positive squares minus that of its negative squares. -/
theorem HandlebodyCat.exists_intersectionForm_signature
    {f : HandlebodyCat.mk s ⟶ HandlebodyCat.mk t} (hf : kirbyTangle W = tangle f)
    (hX : W.IsTotalSpace o T F k) (hμ : Published3.IsTopologicalOrientation o μ) :
    ∃ Q : LinearMap.BilinForm ℤ (H₂ X), (∀ x y m, IsIntersectionNumber μ x y m ↔ m = Q x y) ∧
      signature f = (sigPos Q.toQuadraticMap : ℤ) - sigNeg Q.toQuadraticMap := by
  obtain ⟨Q, -, hQ⟩ := Supplements.exists_intersectionForm hX.isTopologicalManifold μ
  obtain ⟨V, hV, _, p, q, h, hpq⟩ := exists_hasSquares_form f
  obtain ⟨e, he⟩ := ((isKirbyValue_kirbyTangle.eq_iff _ _).1
    (hf.trans hV.symm)).exists_linearEquiv_isIntersectionNumber hX V.isTotalSpace hμ
      V.isTopologicalOrientation
  have := Module.Finite.equiv e.symm
  obtain ⟨hp, hq⟩ := ((hasSquares_iff_of_correspondence (Q := Q) (g := LinearMap.id)
    Function.surjective_id (f := e.toLinearMap) e.surjective fun x =>
      (V.isIntersectionNumber_iff.1 ((he x x _).2 ((hQ x x _).2 rfl))).symm).2 h).sigPos_eq
  exact ⟨Q, hQ, by rw [hp, hq, hpq]⟩

/-- **The signature of a Kirby diagram** is that of the intersection form of the 4-manifold that it
presents.  Let `D` be a diagram of the Kirby tangle of the relative 2-handlebody `W`, and let `X` be
a 4-manifold of `W`.  The intersection numbers on the second homology of `X` are the values of a
bilinear form `Q`, and the signature of `D` is the number of its positive squares minus that of its
negative squares. -/
theorem KirbyDiagram.exists_signature_eq_sigPos_sub_sigNeg {D : KirbyDiagram (2 * s) (2 * t)}
    (hD : kirbyTangle W = KirbyTangleCat.homMk D)
    (hX : W.IsTotalSpace o T F k) (hμ : Published3.IsTopologicalOrientation o μ) :
    ∃ Q : LinearMap.BilinForm ℤ (H₂ X), (∀ x y m, IsIntersectionNumber μ x y m ↔ m = Q x y) ∧
      D.signature = (sigPos Q.toQuadraticMap : ℤ) - sigNeg Q.toQuadraticMap := by
  have e : HandlebodyCat.tangle (handlebodyEquivalence.functor.map (Genus.homMk (s := .mk s)
    (t := .mk t) W)) = KirbyTangleCat.homMk D := hD
  obtain ⟨Q, hQ, h⟩ := HandlebodyCat.exists_intersectionForm_signature (f :=
    handlebodyEquivalence.functor.map (Genus.homMk (s := .mk s) (t := .mk t) W)) rfl hX hμ
  exact ⟨Q, hQ, (HandlebodyCat.signature_ofTangle e).symm.trans h⟩

end Kirby

end
