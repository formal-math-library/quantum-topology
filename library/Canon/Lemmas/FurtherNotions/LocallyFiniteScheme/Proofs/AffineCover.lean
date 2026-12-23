import Canon.Lemmas.DerivedGeometry.ProperPushforward.LaftLocality
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.AffineOpens
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.Scheme

/-!
# Schemes that are locally given by algebras almost of finite type

Over a field of characteristic zero, a quasi-compact derived scheme is locally almost of finite type
as a prestack exactly when affine opens with algebras almost of finite type cover it. All its affine
opens then have such algebras.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 2,
Proposition 3.5.3.

## Main results

* `FurtherNotions.LocallyFiniteScheme.isLocallyAlmostFiniteType_iff_exists_affineCover`
* `FurtherNotions.LocallyFiniteScheme.isLocallyAlmostFiniteType_iff_forall_isAffineOpenPoint`
-/

universe u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

open DerivedGeometry DerivedGeometry.animatedAlgebras DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- A quasi-compact derived scheme is locally almost of finite type exactly when the algebras of all
its affine opens are almost of finite type. -/
theorem isLocallyAlmostFiniteType_iff_forall_isAffineOpenPoint (hY : IsQuasiCompactScheme Y) :
    IsLocallyAlmostFiniteType Y ↔
      ∀ y, IsAffineOpenPoint Y y → IsAlmostFiniteType (Y.proj.app _ y) :=
  ⟨fun h _ hy => isAlmostFiniteType_of_isAffineOpenPoint h hy,
    isLocallyAlmostOfFiniteType_of_isQuasiCompactScheme hY⟩

/-- **Locally given by algebras almost of finite type.** A quasi-compact derived scheme is locally
almost of finite type exactly when affine opens with algebras almost of finite type cover it. -/
theorem isLocallyAlmostFiniteType_iff_exists_affineCover (hY : IsQuasiCompactScheme Y) :
    IsLocallyAlmostFiniteType Y ↔ ∃ C : Set (Y.points _⦋0⦌),
      (∀ y ∈ C, IsAffineOpenPoint Y y ∧ IsAlmostFiniteType (Y.proj.app _ y)) ∧
        ∀ x, IsField (pointRing (piZero k) Y.proj x) → ∃ y ∈ C, Nonempty (Edge y x) := by
  have hT := isEquivalence_toAnimated k
  rw [isLocallyAlmostFiniteType_iff_forall_isAffineOpenPoint hY]
  constructor
  · intro h
    refine ⟨{y | IsAffineOpenPoint Y y}, fun y hy => ⟨hy, h y hy⟩, fun x hx => ?_⟩
    obtain ⟨-, n, P, hP, hcov⟩ := hY
    obtain ⟨i, hi⟩ := hcov x hx
    obtain ⟨hZ, w, hw⟩ := hP i
    obtain ⟨e⟩ := hw.nonempty_edge ⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hi⟩
    exact ⟨w.1, ⟨P i, hZ, w.2, hw⟩, ⟨e.map (InfinityCat.fullSubcomplex Y.points (P i)).ι⟩⟩
  · rintro ⟨C, hC, hcov⟩
    have := animatedAlgebras.quasicategory k
    have := Y.2.innerFibration
    have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
    choose c e he using fun y : C => exists_chart_of_isAffineOpenPoint hT (hC y.1 y.2).1
    refine isAlmostFiniteType_of_charts hT (c := c) (fun x hx => ?_) fun y =>
      (isAlmostFiniteType_iff_of_isInvertibleEdge ((e y).map Y.proj) ((he y).map _)).1
        (hC y.1 y.2).2
    obtain ⟨y, hy, ⟨f⟩⟩ := hcov x hx
    obtain ⟨I⟩ := (he ⟨y, hy⟩).nonempty_invStruct
    exact ⟨⟨y, hy⟩, ⟨(InfinityCat.exists_compStruct I.inv f).choose⟩⟩

end FurtherNotions.LocallyFiniteScheme

end
