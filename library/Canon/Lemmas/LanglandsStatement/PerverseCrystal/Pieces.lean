import Canon.Lemmas.InfinityCat.HeartProduct
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Restrictions
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Pieces

/-!
# Simple perverse crystals on a disjoint union of sub-prestacks

Let a classical prestack be, up to nilpotent functions, the disjoint union of open and closed parts.
Then its crystals are the families of crystals on the parts.  So a crystal is simple perverse if it
is so on one part and vanishes on the others.

## Main results

* `LanglandsStatement.isSimplePerverse_of_pieces`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

/-- In a domain one of complete orthogonal idempotents is one. -/
theorem CompleteOrthogonalIdempotents.exists_eq_one {R I : Type*} [CommRing R] [IsDomain R]
    [Fintype I] {e : I → R} (he : CompleteOrthogonalIdempotents e) : ∃ i, e i = 1 := by
  by_contra! hn
  exact zero_ne_one (((Finset.sum_eq_zero fun i _ =>
    (IsIdempotentElem.iff_eq_zero_or_one.1 (he.idem i)).resolve_right (hn i)).symm).trans
      he.complete)

namespace LanglandsStatement

open DerivedGeometry Prestack
open ClassicalPrestack (classicalPointAt deRhamMap dmodPullback)

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- The values of isomorphic crystals vanish in the same degrees. -/
theorem ValueVanishes.of_iso {F G : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌} (e : hoObj F ≅ hoObj G)
    {y : (dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌} {n : ℤ} (h : ValueVanishes X F y n) :
    ValueVanishes X G y n := by
  unfold ValueVanishes at h ⊢
  rw [sectionValue_eq_underlyingEvaluation] at h ⊢
  exact forall_tupleOf_of_retract (e.symm.retract.map
    (hoFunctor.map (underlyingEvaluation X.deRham y)).toFunctor)
    (fun M => M.HomologyVanishes n) (fun g g' hg hN => hN.of_maps g g' hg) h

/-- **A crystal is simple perverse** on a prestack covered by disjoint clopen parts if it is so on
one of them and vanishes on the others. -/
theorem isSimplePerverse_of_pieces [IsAlgClosed k] {I : Type} {P : I → ObjectProperty X.obj}
    (hP : ∀ i {a b : X.obj}, (a ⟶ b) → P i a → P i b)
    (hdisj : ∀ i j a, IsReduced (X.p.obj a) → Nontrivial (X.p.obj a) → P i a → P j a → i = j)
    (hcov : ∀ a : X.obj, IsReduced (X.p.obj a) → ∃ (n : ℕ) (e : Fin n → X.p.obj a),
      CompleteOrthogonalIdempotents e ∧ ∀ (l : Fin n) (b : X.obj) (φ : a ⟶ b),
        IsReduced (X.p.obj b) → (X.p.map φ).hom (e l) = 1 → ∃ i, P i b)
    {F : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌} {i : I}
    (hF : IsSimplePerverse (X.restrictPoints (P i) (hP i))
      ((dmodPullback (X.restrictPointsι (P i) (hP i))).app _ F))
    (h₀ : ∀ j ≠ i, IsZeroVertex _ ((dmodPullback (X.restrictPointsι (P j) (hP j))).app _ F)) :
    IsSimplePerverse X F := by
  have he := SatakeTheory.Tori.isEquivalence_pi'_sheafPullback
    (fun i => X.restrictPointsι (P i) (hP i))
    (fun i z z' _ _ => ⟨fun f g h => (P i).hom_ext h, fun f => ⟨(P i).homMk f, rfl⟩⟩)
    (fun i j z z' h₁ h₂ ⟨f⟩ => hdisj i j _ h₁ h₂ (hP i f z.property) z'.property)
    fun a ha => by
      obtain ⟨n, e, he, h⟩ := hcov a ha
      exact ⟨n, e, he, fun l b φ hb hl => by
        obtain ⟨i, hi⟩ := h l b φ hb hl
        exact ⟨i, ⟨b, hi⟩, ⟨𝟙 b⟩⟩⟩
  have hs (W : ClassicalPrestack k) := (SheafSuspensions.qcoh_stable_colimits W.deRham).1
  refine isSimpleIn_of_pi' (hs X) (fun i => hs _) he
    (fun F => mem_perverseCoconnective_iff_of_union hP fun a ha => ?_)
    (fun i x y e h d z hz n hn => (h d z hz n hn).of_iso e)
    (fun i F hF d y hy n _ => valueVanishes_of_isZeroVertex hF y n)
    (fun i x y h => SheafSuspensions.isSuspension_underlyingPullback _ h) hF h₀
  obtain ⟨n, e, he, h⟩ := hcov a inferInstance
  obtain ⟨l, hl⟩ := he.exists_eq_one
  exact h l a (𝟙 a) inferInstance (by rw [X.p.map_id]; exact hl)

end LanglandsStatement
