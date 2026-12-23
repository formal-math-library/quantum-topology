/-
The pinch of an antiparallel bigon is minus one.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.PinchSign
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiPinch

/-!
# The pinch of an antiparallel bigon

From the web with the bigon pulled straight the step up to both thick edges and back down is minus
the identity.  Where the two strands have different pigments there is one term, minus one; where
they have one pigment `a` the terms are minus the Lagrange quotients at `xₐ`, whose sum is one.

* `FoamCat.sum_quotients_eq_one`: the Lagrange quotients.
* `FoamCat.pinchTerm_eq`: the terms.
* `FoamCat.pinch_eq_neg_one`: **the pinch.**
-/

open GlFoam GlFoam.DrawnDiagram LinkPoly.FoamEvaluation

namespace FoamCat

variable {N : ℕ}

/-- The Lagrange quotients of one point at others add up to one. -/
theorem sum_quotients_eq_one {S : Finset (Fin N)} (hS : S.Nonempty) (a : Fin N) :
    ∑ f ∈ S, (∏ j ∈ S.erase f, diagonal ℤ a j) / ∏ j ∈ S.erase f, diagonal ℤ f j = 1 := by
  classical
  let x : Fin N → RatFun (Fin N) ℤ := fun e =>
    algebraMap (MvPolynomial (Fin N) ℤ) (RatFun (Fin N) ℤ) (MvPolynomial.X e)
  have e := congrArg (Polynomial.eval (x a))
    (Lagrange.sum_basis (F := RatFun (Fin N) ℤ) (s := S) (v := x)
      (algebraMap_X_injective (σ := Fin N)).injOn hS)
  rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at e
  rw [← e]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Lagrange.basis, Polynomial.eval_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Lagrange.basisDivisor, LinkPoly.FoamEvaluation.diagonal, x, div_eq_inv_mul]

variable {D : DrawnDiagram} {r : D.State} {A B : Fin D.numCrossings} {l : Bool}
  (h : D.IsAntiBigon A B l) (hD : ∀ e, D.colour e = 1) (hA : D.rung r A = 1) (hB : D.rung r B = 1)
  {G : PlaneWeb} {left : Bool}
  (hs : IsCycleStep G (D.resolution r) 2 (D.bigonLoop l true A B) left)
  (hG : ∀ γ : Fin G.numEdges → Finset (Fin N), G.IsColouring γ → FoamBetween.IsFillable γ)
include h hD hA hB hG

/-- **The terms of a pinch** over a colouring of the web pulled straight. -/
theorem pinchTerm_eq {γ : Fin G.numEdges → Finset (Fin N)} (hγ : G.IsColouring γ) :
    ∃ a b : Fin N, (∀ S : Finset (Fin N), S.card = 2 → a ∈ S → b ∈ S →
        ∃ c : Colouring N hs.foam, (hs.slab 1).bottomPigments c = γ ∧ c.1 hs.membraneFacet = S) ∧
      ∀ c : Colouring N hs.foam, (hs.slab 1).bottomPigments c = γ →
        a ∈ c.1 hs.membraneFacet ∧ b ∈ c.1 hs.membraneFacet ∧
        (a ≠ b → IsAntiBigon.pinchTerm hs c = -1) ∧
        ∀ e, a = b → e ≠ a → c.1 hs.membraneFacet = {a, e} → IsAntiBigon.pinchTerm hs c =
          -((∏ j ∈ (Finset.univ.erase a).erase e, diagonal ℤ a j) /
            ∏ j ∈ (Finset.univ.erase a).erase e, diagonal ℤ e j) := by
  obtain ⟨u, v, -, -, huv, hu1, hv1, hflow⟩ := h.exists_corners hD hA hB
  obtain ⟨a, b, ha, hb, -, -, hab⟩ := hs.exists_runs hflow rfl huv hu1 hv1 hγ
  refine ⟨a, b, fun S hS => hs.exists_colouring_of_runs 1 hflow rfl hγ hab hS, fun c hc => ?_⟩
  subst hc
  obtain ⟨hamem, hbmem⟩ := hs.mem_membrane_of_runs 1 hflow rfl c ha hb
  obtain ⟨c', hb', ht', -⟩ := hs.symm.exists_colouring 1
    ((hs.slab 1).isColouring_topPigments c) ((hs.slab 1).isColouring_bottomPigments c)
    (hs.card_membrane c) (hs.isPigmentStep 1 c).rev
  have w := transferWeight_of_runs hs hflow huv hu1 hv1 1 1 c ha hb c' hb' ht'
    (hG _ ((hs.slab 1).isColouring_bottomPigments c))
    ((D.isThinning_pieceThickness r).isFillable _ ((hs.slab 1).isColouring_topPigments c))
  have term : IsAntiBigon.pinchTerm hs c = SlabFoam.transferWeight (hs.slab 1) c *
      SlabFoam.transferWeight (hs.symm.slab 1) c' := by
    have e₁ := hs.colourMatrix_eq 1 c
    have e₂ := hs.symm.colourMatrix_eq 1 c'
    rw [hb', ht'] at e₂
    rw [IsAntiBigon.pinchTerm, e₁, e₂]
    simp only [OneMemClass.coe_one, map_one, one_mul]
  rw [term]
  exact ⟨hamem, hbmem, w⟩

open Classical in
/-- **The pinch is minus one.** -/
theorem pinch_eq_neg_one (hN : 2 ≤ N) :
    colourBlock (SlabFoam.colourMatrix N (hs.slab 1)) *
        colourBlock (SlabFoam.colourMatrix N (hs.symm.slab 1)) = -1 := by
  rw [h.pinch_eq_diagonal hD hA hB hs, ← Matrix.diagonal_one, Matrix.diagonal_neg]
  refine congrArg Matrix.diagonal (funext fun γ => ?_)
  obtain ⟨a, b, hex, key⟩ := pinchTerm_eq h hD hA hB hs hG (isColouring_of_mem γ.2)
  by_cases e : a = b
  · subst e
    have col : ∀ f ∈ Finset.univ.erase a, ∃ c : Colouring N hs.foam,
        (hs.slab 1).bottomPigments c = γ.1 ∧ c.1 hs.membraneFacet = {a, f} := fun f hf =>
      hex {a, f} (Finset.card_pair (Finset.ne_of_mem_erase hf).symm) (by simp) (by simp)
    choose C hCb hCm using col
    have hsum : ∑ c ∈ IsAntiBigon.pinchSteps hs γ.1, IsAntiBigon.pinchTerm hs c =
        ∑ f ∈ Finset.univ.erase a, -((∏ j ∈ (Finset.univ.erase a).erase f, diagonal ℤ a j) /
          ∏ j ∈ (Finset.univ.erase a).erase f, diagonal ℤ f j) := by
      refine (Finset.sum_bij C (fun f hf => (IsAntiBigon.mem_pinchSteps hs).2 (hCb f hf))
        (fun f hf f' hf' he => ?_) (fun c hc => ?_) fun f hf => ?_).symm
      · have hmem : f ∈ ({a, f'} : Finset (Fin N)) := by rw [← hCm f' hf', ← he, hCm f hf]; simp
        simpa [Finset.ne_of_mem_erase hf] using hmem
      · have hc' := (IsAntiBigon.mem_pinchSteps hs).1 hc
        obtain ⟨f, hfa, hfm⟩ : ∃ f, f ≠ a ∧ c.1 hs.membraneFacet = {a, f} := by
          obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.1 (hs.card_membrane c)
          have ha := (key c hc').1
          rw [hS, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          exacts [⟨y, hxy.symm, hS⟩, ⟨x, hxy, hS.trans (Finset.pair_comm _ _)⟩]
        exact ⟨f, Finset.mem_erase.2 ⟨hfa, Finset.mem_univ _⟩, hs.colouring_eq_of_bottom 1
          ((hCb f _).trans hc'.symm) ((hCm f _).trans hfm.symm)⟩
      · exact ((key _ (hCb f hf)).2.2.2 f rfl (Finset.ne_of_mem_erase hf) (hCm f hf)).symm
    rw [hsum, Finset.sum_neg_distrib, sum_quotients_eq_one (Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      omega))]
  · obtain ⟨c, hcb, hcm⟩ := hex {a, b} (Finset.card_pair e) (by simp) (by simp)
    have hF : IsAntiBigon.pinchSteps hs γ.1 = {c} := by
      refine Finset.eq_singleton_iff_unique_mem.2
        ⟨(IsAntiBigon.mem_pinchSteps hs).2 hcb, fun c' hc' => ?_⟩
      have hc'' := (IsAntiBigon.mem_pinchSteps hs).1 hc'
      refine hs.colouring_eq_of_bottom 1 (hc''.trans hcb.symm) ?_
      obtain ⟨ha, hb, -⟩ := key c' hc''
      rw [hcm]
      exact (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb))
        (by rw [hs.card_membrane c', Finset.card_pair e])).symm
    rw [hF, Finset.sum_singleton, (key c hcb).2.2.1 e]

end FoamCat
