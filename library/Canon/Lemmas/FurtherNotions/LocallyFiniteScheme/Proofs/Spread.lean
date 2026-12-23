import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Creation
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LocalisationPush
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.BasicCovers
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.ZeroCover
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ComponentsColimit
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.CoconeLift
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.Tail

/-!
# Functions on filtered colimits of animated algebras

A function on a filtered colimit comes from a stage.  So, after restriction to the indices under
that stage, the colimit cocone lifts to a left fibration with a natural element, the arrows out of
the algebra at the stage with the images of the function there.

## Main results

* `FurtherNotions.LocallyFiniteScheme.exists_spread`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat InfinityCat.LeftLocalization
open SSet hiding π₀
open SSet.Eventual

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

open DerivedGeometry DerivedGeometry.animatedAlgebras

section Transport

variable {k : Type u} [CommRing k] {X X' B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
  {p : X ⟶ B} {p' : X' ⟶ B}

/-- Maps of algebras along edges with one image in the base agree. -/
theorem pointMap_heq {x y : X _⦋0⦌} {x' y' : X' _⦋0⦌} (e : SSet.Edge x y) (e' : SSet.Edge x' y')
    (h : p.app _ e.edge = p'.app _ e'.edge) {r : pointRing π p x} {r' : pointRing π p' x'}
    (hr : r ≍ r') : (pointMap π p e).hom r ≍ (pointMap π p' e').hom r' := by
  have key : ∀ {a b a' b' : B _⦋0⦌} (α : SSet.Edge a b) (α' : SSet.Edge a' b'), α.edge = α'.edge →
      ∀ (r : pointRing π (𝟙 B) a) (r' : pointRing π (𝟙 B) a'), r ≍ r' →
        (edgeMap π α).hom r ≍ (edgeMap π α').hom r' := by
    intro a b a' b' α α' h r r' hr
    obtain rfl : a = a' := α.src_eq.symm.trans ((congrArg (B.δ 1) h).trans α'.src_eq)
    obtain rfl : b = b' := α.tgt_eq.symm.trans ((congrArg (B.δ 0) h).trans α'.tgt_eq)
    obtain rfl : α = α' := SSet.Edge.ext h
    obtain rfl := eq_of_heq hr
    rfl
  exact key (e.map p) (e'.map p') h r r' hr

/-- Being a unit depends only on the point of the base. -/
theorem isUnit_iff_of_heq {x : X _⦋0⦌} {x' : X' _⦋0⦌} (h : p.app _ x = p'.app _ x')
    {r : pointRing π p x} {r' : pointRing π p' x'} (hr : r ≍ r') : IsUnit r ↔ IsUnit r' := by
  have key : ∀ {a a' : B _⦋0⦌}, a = a' → ∀ (r : pointRing π (𝟙 B) a) (r' : pointRing π (𝟙 B) a'),
      r ≍ r' → (IsUnit r ↔ IsUnit r') := by
    rintro a _ rfl r r' hr
    obtain rfl := eq_of_heq hr
    rfl
  exact key h r r' hr

end Transport

section Family

/-- A function at the start of the first leg of a cocone extends to a natural element of a left
fibration to which the cocone lifts. -/
theorem exists_slice_spread {k : Type u} [CommRing k] {B K : SSet.{u + 1}} [Quasicategory B]
    (π : B ⟶ nerve (CommAlgCat.{u} k)) {v : K _⦋0⦌} (hv : IsStronglyInitial v) {h : K ⊗ Δ[1] ⟶ B}
    {s x : B _⦋0⦌} (hx : ι₁ ≫ h = const x) (e : SSet.Edge s x)
    (he : e.edge = h.app _ (K.σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1]))) (a : pointRing π (𝟙 B) s) :
    ∃ (T : SSet.{u + 1}) (q : T ⟶ B) (_ : leftFibrations q) (ρ : ∀ t, pointRing π q t)
      (_ : IsNaturalElement π q ρ) (H : K ⊗ Δ[1] ⟶ T) (t : T _⦋0⦌),
      H ≫ q = h ∧ ι₁ ≫ H = const t ∧ ρ t ≍ (edgeMap π e).hom a := by
  have hq := leftFibrations_sliceEnd s
  obtain ⟨c, hc, hce, -⟩ := exists_isStronglyInitial_slice π s
  have hρ : IsNaturalElement π (sliceEnd s) fun t => (edgeMap π (sliceEdge t)).hom a :=
    fun e => (edgeMap_sliceEdge_apply π e a).symm
  obtain ⟨t, D, ht, hD⟩ := hq.exists_edge_lift c (e.ofEq hc.symm rfl)
  obtain ⟨H, hH, hH₁⟩ := exists_cocone_lift hq hv hx D (hD.trans he)
  refine ⟨slice s, sliceEnd s, hq, _, hρ, H, t, hH, hH₁, ?_⟩
  refine (heq_of_eq (hρ D).symm).trans (pointMap_heq π D e hD ?_)
  refine (pointMap_heq π (p := 𝟙 B) (p' := 𝟙 B) (sliceEdge c) (SSet.Edge.id s) hce
    (HEq.refl a)).trans (heq_of_eq ?_)
  exact congrArg (fun m => m.hom a) (pointMap_id π (𝟙 B) s)

end Family

variable {k : Type u} [CommRing k] [Algebra ℚ k]


variable {k : Type u} [CommRing k] {J : Type u} [SmallCategory J] [IsFiltered J]
  {h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ animatedAlgebras k} {x : (animatedAlgebras k) _⦋0⦌}

/-- **A function on a filtered colimit of animated algebras spreads out**: after restriction to the
indices under one index, the cocone lifts to a colimit cocone in a left fibration with a natural
element that has the function as its value at the colimit. -/
theorem exists_spread (hh : InfinityCat.IsColimitCocone h x)
    (r : pointRing (animatedAlgebras.piZero k) (𝟙 _) x) :
    ∃ (j : J) (T : SSet.{u + 1}) (q : T ⟶ animatedAlgebras k) (_ : leftFibrations q)
      (ρ : ∀ t, pointRing (animatedAlgebras.piZero k) q t)
      (_ : IsNaturalElement (animatedAlgebras.piZero k) q ρ)
      (H : nerve (AsSmall.{u + 1} (Under j)) ⊗ Δ[1] ⟶ T) (t : T _⦋0⦌),
      H ≫ q = nerveMap (tail j) ▷ Δ[1] ≫ h ∧ InfinityCat.IsColimitCocone H t ∧ ρ t ≍ r := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨v, a, ha⟩ := LanglandsSpectral.exists_stage_piZero hh r
  obtain ⟨⟨j⟩, rfl⟩ := nerveEquiv.symm.surjective v
  have hh' := ((isCofinal_nerveMap_tail j).isColimitCocone_precomp_iff hh.1).2 hh
  obtain ⟨T, q, hq, ρ, hρ, H, t, hH, hH₁, ht⟩ := exists_slice_spread (animatedAlgebras.piZero k)
    (isStronglyInitial_tailVertex j) hh'.1 (cylinderLeg h hh.1 (nerveEquiv.symm (AsSmall.up.obj j)))
    (congrArg (fun w => h.app (op ⦋1⦌) (w, SSet.yonedaEquiv (𝟙 Δ[1])))
      ((congrArg ((nerve (AsSmall.{u + 1} J)).σ 0) (nerveMap_tail_tailVertex j)).symm.trans
        (σ_naturality_apply (nerveMap (tail j)) 0 (tailVertex j)).symm)) a
  refine ⟨j, T, q, hq, ρ, hρ, H, t, hH, ?_, ht.trans (heq_of_eq ha)⟩
  refine isColimitCocone_of_comp_leftFibration
    (isCoCartesianFibration_of_leftFibrations hq)
    (fun e => hq.isCoCartesianEdge e) (isStronglyInitial_tailVertex j)
    hH₁ ?_
  rw [hH]
  have hx := congrArg (fun m => (ι₁ ≫ m).app (op ⦋0⦌) (tailVertex j)) hH
  simp only [reassoc_of% hH₁, hh'.1, const_comp, SSet.const_app_vertex] at hx
  rwa [hx]

end FurtherNotions.LocallyFiniteScheme
