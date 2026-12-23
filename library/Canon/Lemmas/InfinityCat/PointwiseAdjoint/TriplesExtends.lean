import Canon.Lemmas.DerivedGeometry.MappingPrestack.TriplesExtension
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.MarkedDescent.Arrows

/-!
# CoCartesian sections on the triples of a left horn

Let `z : Z ⟶ K` be a map to a quasicategory and `v : Z ⟶ S`.  The triples of a simplex of `K`, an
arrow out of it and a point of `Z` over the end contract into those of a left horn without moving
the points of `Z`.  So coCartesian sections over the ends extend from the triples of the horn to
those of the simplex: restriction is a trivial fibration.

## Main results

* `InfinityCat.MarkedPair.Extends.of_retract_of_le`: retracts with a smaller extendable part.
* `InfinityCat.MarkedPair.trivialFibrations_restriction`: restriction along extendable pairs.
* `InfinityCat.MarkedPair.trivialFibrations_restriction_triples`: the case of a left horn.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MorphismProperty Limits SSet.ArrowRetraction

namespace InfinityCat.MarkedPair

variable {X S B C K Z Z₀ : SSet.{u}} {p : X ⟶ S} {v : B ⟶ S}

/-- Extendable pairs pass to retracts along which the smaller parts correspond. -/
theorem Extends.of_retract_of_le {A : B.Subcomplex} (j : B ⟶ Z₀) (r : Z₀ ⟶ B) (hjr : j ≫ r = 𝟙 B)
    (P : Z₀.Subcomplex) (hP : P ≤ A.preimage r) (hA : A ≤ P.preimage j)
    (h : Extends p (r ≫ v) P ⊤) : Extends p v A ⊤ := by
  refine ⟨le_top, fun T T' f hf => ?_⟩
  have hr : ∀ {Δ} (b : B.obj Δ), r.app Δ (j.app Δ b) = b := fun {Δ} b =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hjr Δ) b
  let f' : (rim P ⊤ T' : SSet.{u}) ⟶ X :=
    Subcomplex.lift ((rim P ⊤ T').ι ≫ r ▷ T) (by
      rintro Δ _ ⟨x, rfl⟩
      exact mem_rim.2 ⟨Set.mem_univ _, (mem_rim.1 x.2).2.imp id fun hx => hP _ hx⟩) ≫ f
  obtain ⟨F, hF, hFf⟩ := h.2 T T' f'
    ⟨by rw [Category.assoc, hf.comp]; rfl, fun e he => hf.edge _ he⟩
  let s : (over T (⊤ : B.Subcomplex) : SSet.{u}) ⟶ (over T (⊤ : Z₀.Subcomplex) : SSet.{u}) :=
    Subcomplex.lift ((over T (⊤ : B.Subcomplex)).ι ≫ j ▷ T) fun _ _ _ => Set.mem_univ _
  refine ⟨s ≫ F, ⟨?_, fun e he => hF.edge _ he⟩, fun Δ x hx => ?_⟩
  · ext Δ x
    exact (hF.app_eq (s.app Δ x)).trans (congrArg (v.app Δ) (hr x.1.1))
  · refine (hFf Δ _ (mem_rim.2 ⟨Set.mem_univ _, (mem_rim.1 hx).2.imp id fun h => hA _ h⟩)).trans ?_
    exact congrArg (fun w => f.app Δ w) (Subtype.ext (Prod.ext (hr x.1) rfl))

/-- **Restriction along an extendable pair is a trivial fibration.** -/
theorem trivialFibrations_restriction {u : C ⟶ S} {v : K ⟶ S} (r : C ⟶ K) [Mono r]
    (hu : r ≫ v = u) (h : Extends p v (Subcomplex.range r) ⊤) :
    trivialFibrations (restriction p r hu) := by
  subst hu
  refine (rlp_restrict_iff_extends (whiskerRight_fst_assoc _ _ _) (restriction_family r rfl)).2 ?_
  rw [baseAt_fst]
  exact h

/-- **The triples of a left horn.** CoCartesian sections over the ends of triples restrict from a
simplex to a left horn by a trivial fibration. -/
theorem trivialFibrations_restriction_triples [Quasicategory S] [Quasicategory K]
    (hp : IsCoCartesianFibration p) {n : ℕ} (k : Fin (n + 2)) (hk : k < Fin.last (n + 1))
    (σ : (Δ[n + 1] : SSet.{u}) ⟶ K) (z : Z ⟶ K) (v : Z ⟶ S)
    {σ' : ((Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ K}
    (hσ' : (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ σ = σ') :
    trivialFibrations (restriction p (arrowTriplesMap _ hσ' z)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) (arrowTriplesMap_end _ hσ' z)))) := by
  have := mono_arrowTriplesMap _ hσ' z
  refine trivialFibrations_restriction _ _ ?_
  obtain ⟨E, r, D, hr₁, hrE, hCE, hD₁, hD₀, hDE⟩ := exists_horn_contraction.{u} k hk
  let τ := r ≫ σ
  obtain ⟨h, h₁, hpt, hend⟩ := exists_triples_deformation τ z D hD₁
  let R := arrowTriplesMap r (q := σ) (q' := τ) rfl z
  let J := arrowTriplesMap ι₁ (q := τ) (q' := σ)
    (by rw [← Category.assoc, hr₁, Category.id_comp]) z
  have hJR : J ≫ R = 𝟙 _ := (arrowTriplesMap_comp _ _ _ _ _).trans (arrowTriplesMap_id _ _ hr₁ _)
  let M : (arrowTriples τ z).Subcomplex := E.preimage (triplePoint τ z)
  have hrange : ∀ {Δ} (y : (arrowTriples σ z).obj Δ),
      (triplePoint σ z).app Δ y ∈ (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj Δ ↔
        y ∈ (Subcomplex.range (arrowTriplesMap _ hσ' z)).obj Δ := by
    intro Δ y
    refine ⟨fun hy => ?_, ?_⟩
    · let P : (arrowTriples σ z).Subcomplex :=
        (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).preimage (triplePoint σ z)
      refine ⟨(triplesLift σ' z (Subcomplex.lift (P.ι ≫ triplePoint σ z) (by
        rintro _ _ ⟨w, rfl⟩
        exact w.2)) (P.ι ≫ tripleArrow σ z) (P.ι ≫ tripleEnd σ z)
        (by
          subst hσ'
          refine ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ σ) (Subcomplex.lift_ι _ _))).trans ?_
          simp only [Category.assoc, pullback.condition])
        (by rw [Category.assoc, tripleArrow_comp, Category.assoc])).app Δ ⟨y, hy⟩, ?_⟩
      refine (NatTrans.comp_app_apply _ _ _ _).symm.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (?_ : _ = P.ι) Δ) ⟨y, hy⟩)
      refine triples_ext ?_ ?_ ?_
      · rw [Category.assoc, arrowTriplesMap_point, ← Category.assoc, triplesLift_point]
        exact Subcomplex.lift_ι _ _
      · rw [Category.assoc, arrowTriplesMap_arrow, triplesLift_arrow]
      · rw [Category.assoc, arrowTriplesMap_end, triplesLift_end]
    · rintro ⟨w, rfl⟩
      refine (congrArg (· ∈ (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj Δ)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (arrowTriplesMap_point _ hσ' z) Δ) w)).mpr ?_
      exact ((triplePoint σ' z).app Δ w).2
  refine Extends.of_retract_of_le J R hJR M (fun Δ y hy => (hrange _).1 ?_) (fun Δ y hy => ?_) ?_
  · refine (congrArg (· ∈ (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj Δ)
      (ConcreteCategory.congr_hom (NatTrans.congr_app
      (arrowTriplesMap_point r (q := σ) (q' := τ) rfl z) Δ) y)).mpr ?_
    exact hrE _ hy
  · refine (congrArg (· ∈ E.obj Δ) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (arrowTriplesMap_point ι₁ (q := τ) (q' := σ)
        (by rw [← Category.assoc, hr₁, Category.id_comp]) z) Δ) y)).mpr ?_
    exact hCE _ ((hrange _).2 hy)
  refine Extends.of_deformation hp M ((β_ _ _).hom ≫ h) ?_ ?_ ?_
  · rw [← Category.assoc, lift_braiding_hom]
    exact h₁
  · rintro Δ _ ⟨y, rfl⟩
    refine (congrArg (· ∈ E.obj Δ) (ConcreteCategory.congr_hom (NatTrans.congr_app (?_ :
      (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (β_ _ _).hom ≫ h) ≫ triplePoint τ z =
        triplePoint τ z ≫ ι₀ ≫ D) Δ) y)).mpr (hD₀ Δ ⟨_, rfl⟩)
    rw [← Category.assoc (lift _ _), lift_braiding_hom, ← SSet.ι₀, Category.assoc, hpt,
      ι₀_comp_assoc]
  · rintro Δ _ ⟨⟨t, ⟨y, hy⟩⟩, rfl⟩
    change (triplePoint τ z).app Δ (h.app Δ (y, t)) ∈ E.obj Δ
    exact (congrArg (· ∈ E.obj Δ) (ConcreteCategory.congr_hom (NatTrans.congr_app hpt Δ)
      ((y, t) : (arrowTriples τ z ⊗ Δ[1]).obj Δ))).mpr (hDE Δ ⟨(⟨_, hy⟩, t), rfl⟩)

end InfinityCat.MarkedPair
