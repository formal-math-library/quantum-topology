/-
The value at halves of the Kirby colour as a piece of cabled homology.
-/
import Canon.Lasagna.CabledHomology
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.CableInvariance
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.GradedQuotient

/-!
# Halves of the Kirby colour and cabled homology

For a class `α` the multiplicities of the cables are `α⁺ + r` and `α⁻ + r`, so a bidegree of
cabled homology is spanned by one bidegree of each cable, indexed like the cables of the halves
`ω_|α|`.  If these bidegrees are the values of a functor, by isomorphisms under which the relators
and the cable relators span one another, that bidegree is the value at the halves.  Nothing is
assumed of the lasagna algebra or of how the functor arises.

## Main definitions

* `FoamCat.KirbyColour.cableIndex`: the cable and bidegree of `r` in the bidegree `q`.

## Main results

* `FoamCat.KirbyColour.nonempty_partsValue_equiv_cabledPiece`: the comparison.
* `FoamCat.KirbyColour.gradedPiece_eq_span_cableIndex`: the bidegree of cabled homology.
-/

noncomputable section

open CategoryTheory Lasagna
open scoped DirectSum Manifold

namespace FoamCat.KirbyColour

variable {n : ℕ}

/-- The winding numbers of a class: the absolute values of its entries. -/
abbrev classWindings (α : Fin n → ℤ) : Fin n → ℕ := fun i => (α i).natAbs

/-- The multiplicities `α⁺ + r`, `α⁻ + r` and the bidegree of their cable in the bidegree `q`. -/
def cableIndex (α : Fin n → ℤ) (q : ℤ × ℤ) (r : Fin n → ℕ) : Multiplicity α × (ℤ × ℤ) :=
  (⟨(fun i => (α i).toNat + r i, fun i => (-α i).toNat + r i), fun i => by
      have := Int.toNat_sub_toNat_neg (α i)
      push_cast
      omega⟩,
    q + (0, ∑ i, ((classWindings α i + 2 * r i : ℕ) : ℤ)))

/-- Different cables have different indices. -/
theorem cableIndex_injective (α : Fin n → ℤ) (q : ℤ × ℤ) :
    Function.Injective (cableIndex α q) := fun r r' h => funext fun i => by
  have := congrFun (congrArg (fun x => x.1.1.1) h) i
  simpa [cableIndex] using this

/-- The indices are those of the bidegree `q`. -/
theorem exists_cableIndex_eq_iff {α : Fin n → ℤ} {q : ℤ × ℤ} (x : Multiplicity α × (ℤ × ℤ)) :
    (∃ r, cableIndex α q r = x) ↔
      x.2 + (0, (1 - ((2 : ℕ) : ℤ)) * ∑ i, ((x.1.1.1 i : ℤ) + x.1.1.2 i)) = q := by
  constructor
  · rintro ⟨r, rfl⟩
    refine Prod.ext (by simp [cableIndex]) ?_
    have : ∀ i, ((classWindings α i + 2 * r i : ℕ) : ℤ) =
        ((cableIndex α q r).1.1.1 i : ℤ) + (cableIndex α q r).1.1.2 i := fun i => by
      simp only [cableIndex, classWindings]
      omega
    simp only [cableIndex] at this ⊢
    simp only [Prod.snd_add, this]
    ring
  · obtain ⟨⟨⟨kp, km⟩, hk⟩, d⟩ := x
    intro h
    let r : Fin n → ℕ := fun i => km i - (-α i).toNat
    have hr : ∀ i, (-α i).toNat + r i = km i ∧ (α i).toNat + r i = kp i := fun i => by
      have := hk i
      have := Int.toNat_sub_toNat_neg (α i)
      simp only [r]
      simp only at *
      omega
    refine ⟨r, Prod.ext (Subtype.ext (Prod.ext (funext fun i => (hr i).2) (funext fun i =>
      (hr i).1))) ?_⟩
    have hs : ∀ i, ((classWindings α i + 2 * r i : ℕ) : ℤ) = (kp i : ℤ) + km i := fun i => by
      have := hr i
      simp only [classWindings]
      omega
    rw [← h]
    refine Prod.ext (by simp [cableIndex]) ?_
    simp only [cableIndex, Prod.snd_add, hs]
    ring

variable {k : Type} [Field k] [CharZero k]
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  (A : Theory.{0} k 2) (T : Knot.Tube L) (α : Fin n → ℤ) (q : ℤ × ℤ)

/-- The summands of cabled homology. -/
abbrev cableSpace (x : Multiplicity α × (ℤ × ℤ)) : Type := A.space (cable T x.1.1) x.2

/-- The summand of one bidegree of the cable with `r` further pairs. -/
abbrev cableSummand (r : Fin n → ℕ) : Type := cableSpace A T α (cableIndex α q r)

omit [CharZero k] in
/-- **The bidegree `q` of cabled homology** is spanned by the classes at the indices of `q`. -/
theorem gradedPiece_eq_span_cableIndex :
    CabledHomology.gradedPiece (A := A) (T := T) (α := α) q =
      Submodule.span k {y : CabledHomology A T α | ∃ r v, y =
        CabledHomology.mk (cableIndex α q r).1.1 (cableIndex α q r).1.2 (cableIndex α q r).2 v} := by
  unfold CabledHomology.gradedPiece
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro y ⟨c, hc, d, v, hd, rfl⟩
    obtain ⟨r, hr⟩ := (exists_cableIndex_eq_iff (q := q) (⟨c, hc⟩, d)).2 hd
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 hr
    obtain rfl : (cableIndex α q r).1.1 = c := congrArg Subtype.val h1
    exact Submodule.subset_span ⟨r, v, rfl⟩
  · rintro y ⟨r, v, rfl⟩
    exact Submodule.subset_span ⟨_, _, _, v, (exists_cableIndex_eq_iff _).1 ⟨r, rfl⟩, rfl⟩

variable {A T α q} (Φ : MultilinearFunctor k n) (p : ℤ × ℤ)

/-- **Halves of the Kirby colour and cabled homology**: if isomorphisms of the values at the
cables with the bidegrees of the cables carry the relators into the span of the cable relators,
and those back into the span of the relators, the piece of the quotient is the value at the
halves. -/
theorem nonempty_partsValue_equiv_cabledPiece
    {Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hΨ : IsColourExtension Φ.toFunctor Ψ)
    (e : ∀ r, ↥(cableValue Φ p (classWindings α) r) ≃ₗ[k] cableSummand A T α q r)
    {S : Set (CableSum A T α)}
    (hfwd : ∀ x ∈ S, DirectSum.pickedProj (V := cableSpace A T α) (cableIndex_injective α q) e x ∈
      Submodule.span k (cableRelators Φ p (classWindings α)))
    (hbwd : ∀ y ∈ cableRelators Φ p (classWindings α),
      DirectSum.pickedIncl (V := cableSpace A T α) e y ∈ Submodule.span k S) :
    Nonempty (((Ψ ⋙ GradedObject.eval p).obj fun l => kirbyColourPart k (classWindings α l)) ≃ₗ[k]
      ↥(Submodule.span k {z : CableSum A T α ⧸ Submodule.span k S | ∃ r v, z =
        Submodule.Quotient.mk (DirectSum.lof k _ (cableSpace A T α)
          (cableIndex α q r) v)})) := by
  classical
  obtain ⟨i⟩ := nonempty_partsValue_iso_quotient Φ p (classWindings α) hΨ
  obtain ⟨j⟩ := DirectSum.nonempty_quotient_equiv_pickedPiece (V := cableSpace A T α)
    (cableIndex_injective α q) e hfwd hbwd
  exact ⟨i.toLinearEquiv.trans j⟩

/-- A relator that joins the classes of two cables by a morphism that every cocone absorbs
retracts into the span of the cable relators. -/
theorem pickedProj_relator_mem
    (e : ∀ r, ↥(cableValue Φ p (classWindings α) r) ≃ₗ[k] cableSummand A T α q r)
    {r r' : Fin n → ℕ}
    (f : cablePowers k (classWindings α) r ⟶ cablePowers k (classWindings α) r')
    (hf : ∀ (Z : ModuleCat.{0} k)
      (g : ∀ r, Φ.toFunctor.obj (cablePowers k (classWindings α) r) p ⟶ Z),
      IsCableCocone Φ p (classWindings α) g → Φ.toFunctor.map f p ≫ g r' = g r)
    (v : cableSummand A T α q r) [DecidableEq (Multiplicity α × (ℤ × ℤ))] :
    DirectSum.pickedProj (V := cableSpace A T α) (cableIndex_injective α q) e
      (DirectSum.lof k _ (cableSpace A T α)
          (cableIndex α q r) v -
        DirectSum.lof k _ (cableSpace A T α)
          (cableIndex α q r') (e r' ((Φ.toFunctor.map f p).hom ((e r).symm v)))) ∈
      Submodule.span k (cableRelators Φ p (classWindings α)) := by
  classical
  have h := Submodule.neg_mem _ (sub_mem_span_cableRelators f hf ((e r).symm v))
  rw [neg_sub] at h
  rw [map_sub, DirectSum.pickedProj_lof, DirectSum.pickedProj_lof, LinearEquiv.symm_apply_apply]
  exact h

end FoamCat.KirbyColour

end
