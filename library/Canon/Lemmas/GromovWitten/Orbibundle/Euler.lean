/-
The equivariant Euler class of an orbibundle.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.ThomAtlas
import Canon.Lemmas.GromovWitten.Orbibundle.Vanishing

/-!
# The Euler class of an orbibundle

The Thom class of the homotopy quotient of an orbibundle over a compact space pulls back along the
zero section to a polynomial over the cohomology of the base.  The polynomials that vanish on the
non-zero vectors are its multiples.

## Main definitions

* `GromovWitten.Orbibundle.eulerPolynomial`: the equivariant Euler class.
* `GromovWitten.Orbibundle.nonzero`: the non-zero vectors.

## Main results

* `GromovWitten.Orbibundle.borelPullback_nonzero_eq_zero_iff`.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains
  Polynomial

noncomputable section

namespace GromovWitten.Orbibundle

attribute [local instance] nonzeroSeqAction

variable {D m : ℕ} {B : Type} [TopologicalSpace B] [CompactSpace B] [Nonempty B]
  {chart : B → OrbifoldChart D B} {w : Fin (m + 1) → ℕ} (E : Orbibundle chart w)

/-- A cocycle of the Thom class of the homotopy quotient. -/
def borelThom : relativeCocycles ℂ (HomotopyQuotient Unit E.Total) ℂ (range E.borelZero)ᶜ
    (2 * m + 1 + 1) :=
  (E.borelAtlas.thomClass ℂ).out

/-- The product with it is an isomorphism. -/
theorem hasThomIso_borelThom : HasThomIso E.borelProj E.borelThom :=
  E.borelAtlas.hasThomIso _ (Quotient.out_eq _)

/-- The **equivariant Euler class**. -/
def eulerPolynomial : (ComplexCohomology B)[X] :=
  toPolynomial B (ComplexCohomology.of _ (eulerClass E.borelZero E.borelThom))

/-- The non-zero vectors. -/
def nonzero : SubMulAction (Unit → ℂˣ) E.Total where
  carrier := (range E.zero)ᶜ
  smul_mem' t x hx := by
    rintro ⟨b, hb⟩
    refine hx ⟨b, ?_⟩
    rw [← inv_smul_smul t x, ← hb]
    exact (E.scale_zero _ b).symm

omit [CompactSpace B] [Nonempty B] in
/-- The homotopy quotient of the non-zero vectors. -/
theorem range_nonzero : range (homotopyQuotientMap id (subInclusion E.nonzero)
    (subInclusion_smul E.nonzero)) = (range E.borelZero)ᶜ := by
  ext z
  obtain ⟨⟨x, e⟩, rfl⟩ := Quotient.mk_surjective z
  constructor
  · rintro ⟨y, hy⟩ ⟨b, hb⟩
    obtain ⟨⟨x', e'⟩, rfl⟩ := Quotient.mk_surjective y
    obtain ⟨⟨c, e''⟩, rfl⟩ := Quotient.mk_surjective b
    obtain ⟨t, ht⟩ := toOrbitSpace_eq_iff.1 (hy.trans hb.symm)
    have h1 : E.scale (t.1 ()) (E.zero c) = x'.1 := congrArg Prod.fst ht
    exact x'.2 ⟨c, (E.scale_zero _ c).symm.trans h1⟩
  · intro h
    refine ⟨toHomotopyQuotient (⟨x, ?_⟩, e), rfl⟩
    rintro ⟨b, rfl⟩
    exact h ⟨toHomotopyQuotient (ι := Unit) (P := Still B) (b, e), rfl⟩

/-- The Euler class vanishes on the non-zero vectors. -/
theorem pullToComplement_eulerClass : pullToComplement ℂ E.borelProj (range E.borelZero)ᶜ _
    (eulerClass E.borelZero E.borelThom) = 0 := by
  rw [pullToComplement, ← singularCohomologyB.map_map, eulerClass,
    map_map_section E.borelZero_comp_borelProj, map_restrict_absoluteClass]

/-- A class of the homotopy quotient that vanishes on the non-zero vectors is a multiple of the
Euler class. -/
theorem exists_eq_mul_eulerClass {n : ℕ} {x : singularCohomologyB ℂ _ ℂ n}
    (h : pullToComplement ℂ E.borelProj (range E.borelZero)ᶜ n x = 0) :
    ∃ a, ComplexCohomology.of n x =
      a * ComplexCohomology.of _ (eulerClass E.borelZero E.borelThom) := by
  rcases le_or_gt n (2 * m + 1) with hn | hn
  · refine ⟨0, ?_⟩
    rw [E.hasThomIso_borelThom.injective_pullToComplement E.borelProj_comp_borelZero hn
      (h.trans (map_zero _).symm), map_zero, zero_mul]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨a, ha⟩ := (E.hasThomIso_borelThom.pullToComplement_eq_zero_iff
      E.borelProj_comp_borelZero E.borelZero_comp_borelProj x).1 h
    exact ⟨ComplexCohomology.of k a, by rw [of_mul_of_eq, ha]⟩

/-- **Grothendieck's relation**: the polynomials that vanish on the non-zero vectors are the
multiples of the Euler class. -/
theorem borelPullback_nonzero_eq_zero_iff [T2Space B] {f : (ComplexCohomology B)[X]} :
    borelPullback (E.proj.comp (subInclusion E.nonzero))
      (comp_subInclusion_smul (fun t x => E.proj_scale (t ()) x) _) f = 0 ↔
        ∃ a, f = a * E.eulerPolynomial := by
  have hi := isOpenEmbedding_subInclusion E.nonzero E.isClosed_range_zero.isOpen_compl
  have hcomp : ∀ x : ComplexCohomology (HomotopyQuotient Unit (Still B)),
      ComplexCohomology.pullback (homotopyQuotientMap id (toStill (E.proj.comp (subInclusion
        E.nonzero))) (comp_subInclusion_smul (fun t x => E.proj_scale (t ()) x) _)) x = 0 ↔
      ∀ n, pullToComplement ℂ E.borelProj (range E.borelZero)ᶜ n (x n) = 0 := fun x => by
    have h1 : homotopyQuotientMap id (toStill (E.proj.comp (subInclusion E.nonzero)))
        (comp_subInclusion_smul (fun t x => E.proj_scale (t ()) x) _) =
        E.borelProj.comp (homotopyQuotientMap id (subInclusion E.nonzero)
          (subInclusion_smul E.nonzero)) := by
      ext z
      obtain ⟨a, rfl⟩ := Quotient.mk_surjective z
      rfl
    have h2 : (∀ n, pullToComplement ℂ E.borelProj (range E.borelZero)ᶜ n (x n) = 0) ↔
        ComplexCohomology.pullback ((ContinuousMap.id _).restrict (range E.borelZero)ᶜ)
          (ComplexCohomology.pullback E.borelProj x) = 0 := by
      rw [show ComplexCohomology.pullback ((ContinuousMap.id _).restrict (range E.borelZero)ᶜ)
        (ComplexCohomology.pullback E.borelProj x) = _ from singularCohomologyRingMap_map _ _ _ _]
      refine ⟨fun h => DFinsupp.ext fun n => ?_, fun h n => ?_⟩
      · exact (StableMappingClass.ComplexCohomology.pullback_apply _ _ _).trans (h n)
      · exact (StableMappingClass.ComplexCohomology.pullback_apply _ _ _).symm.trans
          (congrArg (fun a => a n) h)
    rw [h1, h2, ← range_nonzero, pullback_restrict_range_eq_zero_iff hi.isEmbedding]
    exact Eq.congr_left (singularCohomologyRingMap_map _ _ _ _).symm
  rw [borelPullback_apply, hcomp]
  constructor
  · intro h
    choose a ha using fun n => E.exists_eq_mul_eulerClass (h n)
    classical
    refine ⟨toPolynomial B (∑ n ∈ (ofPolynomial B f).support, a n), ?_⟩
    rw [eulerPolynomial, ← map_mul, Finset.sum_mul, ← Finset.sum_congr rfl fun n _ => ha n]
    refine (toPolynomial_ofPolynomial f).symm.trans (congrArg _ ?_)
    exact (DirectSum.sum_support_of _).symm
  · rintro ⟨a, rfl⟩
    refine (hcomp _).1 ?_
    rw [map_mul, map_mul]
    convert mul_zero _
    rw [eulerPolynomial, ofPolynomial_toPolynomial]
    refine (hcomp _).2 fun n => ?_
    rcases eq_or_ne n (2 * m + 1 + 1) with rfl | hn
    · rw [ComplexCohomology.of, DirectSum.lof_apply]
      exact E.pullToComplement_eulerClass
    · rw [ComplexCohomology.of, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hn, map_zero]

end GromovWitten.Orbibundle
