/-
The rank of sutured annular homology in one annular degree has the parity of the generators.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Parity.Count
import Canon.Khovanov.TangleHomology
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The parity of the rank in one annular degree

The sutured differential keeps the annular degree and squares to zero, so over a field the homology
in one annular degree has dimension `dim ker - dim im`, of the parity of the number of generators.

## Main results

* `FloerLinks.GrigsbyNi.even_finrank_skhWeightPiece_iff`: the parities agree.
-/

open Diagram KhovanovB Cancellation

namespace FloerLinks.GrigsbyNi

noncomputable section

variable (A : AnnularPD) (F : Type*) [Field F] (k : ℤ)

open Classical in
/-- **The homology and the generators of one annular degree have dimensions of one parity.** -/
theorem even_finrank_skhWeightPiece_iff :
    Even (Module.finrank F (skhWeightPiece F A k)) ↔
      Even (Finset.univ.filter fun x : EnhancedState A.toPD => kDegree A x = k).card := by
  set d := annularDifferential F A with hd
  set P : Submodule F (EnhancedState A.toPD → F) :=
    Submodule.span F (Pi.basisFun F (EnhancedState A.toPD) '' {x | kDegree A x = k}) with hP
  have hdd : ∀ v, d (d v) = 0 := fun v => LinearMap.congr_fun (annularDifferential_comp_self A F) v
  have hPd : ∀ v ∈ P, d v ∈ P := fun v hv => mem_span_iff_supportedIn.2
    (annularDifferential_supportedIn_kDegree A F k (mem_span_iff_supportedIn.1 hv))
  have hboundary : P ⊓ LinearMap.range d = P.map d := by
    refine le_antisymm ?_ ?_
    · rintro w ⟨hw, v, rfl⟩
      have hw' := mem_span_iff_supportedIn.1 hw
      refine ⟨restrictTo (kDegree A) k v,
        mem_span_iff_supportedIn.2 (supportedIn_restrictTo (kDegree A) k v), ?_⟩
      have h := restrictTo_comp_of_mapsTo (σ := id) (R := F) Function.injective_id
        (fun γ x hx => annularDifferential_supportedIn_kDegree A F γ hx) k v
      exact h.symm.trans (by rw [restrictTo_of_supportedIn hw']; simp [hd])
    · rintro w ⟨v, hv, rfl⟩
      exact ⟨hPd v hv, v, rfl⟩
  have hmapker : P.map d ≤ LinearMap.ker d := by
    rintro w ⟨v, -, rfl⟩
    exact hdd v
  -- the homology of degree `k` is the image of the cycles of that degree
  set Z : Submodule F (LinearMap.ker d) := P.submoduleOf (LinearMap.ker d)
  set q := ((LinearMap.range d).submoduleOf (LinearMap.ker d)).mkQ with hq
  have hpiece : Module.finrank F (skhWeightPiece F A k) + Module.finrank F (P.map d) =
      Module.finrank F Z := by
    have h := LinearMap.finrank_range_add_finrank_ker (K := F) (V := ↥Z)
      (V₂ := ↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) (q.domRestrict Z)
    rw [LinearMap.range_domRestrict] at h
    refine Eq.trans ?_ h
    have hker : Module.finrank F (LinearMap.ker (q.domRestrict Z)) =
        Module.finrank F (P.map d) := by
      rw [← hboundary]
      refine LinearEquiv.finrank_eq
        { toFun := fun v => ⟨(v.1.1 : LinearMap.ker d).1, v.1.2,
            (Submodule.Quotient.mk_eq_zero ((LinearMap.range d).submoduleOf (LinearMap.ker d))
              (x := v.1.1)).1 (LinearMap.mem_ker.1 v.2)⟩
          invFun := fun w => ⟨⟨⟨w.1, hmapker (hboundary ▸ w.2)⟩, w.2.1⟩,
            LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero
              ((LinearMap.range d).submoduleOf (LinearMap.ker d))).2 w.2.2)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hker]
    rfl
  have hrank : Module.finrank F (P.map d) + Module.finrank F Z = Module.finrank F P := by
    have h := (d.domRestrict P).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict] at h
    refine Eq.trans ?_ h
    congr 1
    exact LinearEquiv.finrank_eq
      { toFun := fun v => ⟨⟨v.1.1, v.2⟩, LinearMap.mem_ker.2 v.1.2⟩
        invFun := fun w => ⟨⟨w.1.1, LinearMap.mem_ker.1 w.2⟩, w.1.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hdim : Module.finrank F P =
      (Finset.univ.filter fun x : EnhancedState A.toPD => kDegree A x = k).card := by
    rw [hP, Set.image_eq_range]
    exact (finrank_span_eq_card ((Pi.basisFun F (EnhancedState A.toPD)).linearIndependent.comp _
      Subtype.val_injective)).trans (Fintype.card_subtype _)
  rw [← hdim, ← hrank, ← hpiece]
  simp only [Nat.even_add]
  tauto

end

end FloerLinks.GrigsbyNi
