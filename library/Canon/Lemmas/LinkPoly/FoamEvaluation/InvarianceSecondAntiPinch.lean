/-
The pinch of an antiparallel bigon with both crossings thick.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiAlgebra
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiColours
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiCount
import Canon.Lemmas.LinkPoly.FoamEvaluation.LatticeRoundTrip
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceFamilies

/-!
# The pinch of an antiparallel bigon

From the web with the bigon pulled straight the step up to both thick edges and back down is
diagonal on the colourings.  Where the two strands have different pigments there is one term, of
square one; where they have one pigment `a` the terms are indexed by the other pigments `e` and are,
up to signs, the Lagrange quotients at `xₐ`.  The diagonal entries are eigenvalues, hence
polynomials, so the signs are equal and the square is one.

* `GlFoam.DrawnDiagram.IsAntiBigon.pinch_eq_diagonal`: the matrix is diagonal.
* `GlFoam.DrawnDiagram.IsAntiBigon.pinch_sq`: its square is one.
-/

namespace GlFoam

open FoamBetween LinkPoly.FoamEvaluation

namespace DrawnDiagram

namespace IsAntiBigon

variable {D : DrawnDiagram} {N : ℕ} {r : D.State} {A B : Fin D.numCrossings} {l : Bool}
  (h : D.IsAntiBigon A B l) (hD : ∀ e, D.colour e = 1) (hA : D.rung r A = 1) (hB : D.rung r B = 1)
  {G : PlaneWeb} {left : Bool}
  (hs : IsCycleStep G (D.resolution r) 2 (D.bigonLoop l true A B) left)

/-- The product of the entries of a coloured step and of the step back. -/
noncomputable def pinchTerm (hs : IsCycleStep G (D.resolution r) 2 (D.bigonLoop l true A B) left)
    (c : Colouring N hs.foam) : FractionRing (MvPolynomial (Fin N) ℤ) :=
  SlabFoam.colourMatrix N (hs.slab 1) ((hs.slab 1).bottomPigments c)
      ((hs.slab 1).topPigments c) *
    SlabFoam.colourMatrix N (hs.symm.slab 1) ((hs.slab 1).topPigments c)
      ((hs.slab 1).bottomPigments c)

open Classical in
/-- The coloured steps over a colouring of the first web. -/
noncomputable def pinchSteps (hs : IsCycleStep G (D.resolution r) 2 (D.bigonLoop l true A B) left)
    (γ : Fin G.numEdges → Finset (Fin N)) : Finset (Colouring N hs.foam) :=
  Finset.univ.filter fun c => (hs.slab 1).bottomPigments c = γ

/-- Their first web has that colouring. -/
theorem mem_pinchSteps {γ : Fin G.numEdges → Finset (Fin N)} {c : Colouring N hs.foam} :
    c ∈ pinchSteps hs γ ↔ (hs.slab 1).bottomPigments c = γ := by
  classical
  simp [pinchSteps]

variable (hG : ∀ γ : Fin G.numEdges → Finset (Fin N), G.IsColouring γ → FoamBetween.IsFillable γ)
include hG

/-- The square of that product is the square of the number of the coloured step. -/
theorem pinchTerm_sq (c : Colouring N hs.foam) :
    pinchTerm hs c ^ 2 = c.squareWeight ^ 2 := by
  obtain ⟨c', hb, ht, -⟩ := hs.symm.exists_colouring 1
    ((hs.slab 1).isColouring_topPigments c) ((hs.slab 1).isColouring_bottomPigments c)
    (hs.card_membrane c) (hs.isPigmentStep 1 c).rev
  have e₁ := hs.colourMatrix_eq 1 c
  have e₂ := hs.symm.colourMatrix_eq 1 c'
  rw [hb, ht] at e₂
  rw [pinchTerm, e₁, e₂]
  simp only [OneMemClass.coe_one, map_one, one_mul]
  exact hs.transferWeight_mul_sq 1 1 hb ht
    (hG _ ((hs.slab 1).isColouring_bottomPigments c))
    ((D.isThinning_pieceThickness r).isFillable _ ((hs.slab 1).isColouring_topPigments c))

omit hG
include h hD hA hB

open Classical in
/-- **The pinch is diagonal.**  Two coloured steps with one resolution have the same membrane, so
the same first web. -/
theorem pinch_eq_diagonal :
    colourBlock (SlabFoam.colourMatrix N (hs.slab 1)) *
        colourBlock (SlabFoam.colourMatrix N (hs.symm.slab 1)) =
      Matrix.diagonal fun γ => ∑ c ∈ pinchSteps hs γ.1, pinchTerm hs c := by
  ext γ γ''
  rw [Matrix.mul_apply]
  simp only [colourBlock, Matrix.submatrix_apply]
  have mem : ∀ c c' : Colouring N hs.foam,
      (hs.slab 1).topPigments c = (hs.slab 1).topPigments c' → c = c' := by
    intro c c' e
    obtain ⟨a, b, -, -, -, -, m, -⟩ := h.thick_colouring hD hA hB hs 1 c
    obtain ⟨a', b', -, -, -, -, m', -⟩ := h.thick_colouring hD hA hB hs 1 c'
    have hS : c.1 hs.membraneFacet = c'.1 hs.membraneFacet := by rw [m, m', e]
    exact hs.colouring_ext 1 (exchanged_colouring_unique (hs.isPigmentStep 1 c).rev
      (by rw [e, hS]; exact (hs.isPigmentStep 1 c').rev)) e
  by_cases hγ : γ = γ''
  · subst hγ
    rw [Matrix.diagonal_apply_eq]
    refine Eq.symm (Finset.sum_bij_ne_zero
      (fun c _ _ => ⟨(hs.slab 1).topPigments c,
        mem_of_isColouring ((hs.slab 1).isColouring_topPigments c)⟩)
      (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_)
    · exact fun c _ _ c' _ _ e => mem c c' (congrArg Subtype.val e)
    · intro γ' _ hne
      by_cases hex : ∃ c : Colouring N hs.foam,
          (hs.slab 1).bottomPigments c = γ.1 ∧ (hs.slab 1).topPigments c = γ'.1
      · obtain ⟨c, hb, ht⟩ := hex
        refine ⟨c, (mem_pinchSteps hs).2 hb, ?_, Subtype.ext ht⟩
        rw [pinchTerm, hb, ht]
        exact hne
      · simp only [not_exists, not_and] at hex
        exact absurd (by rw [hs.colourMatrix_eq_zero 1 hex, zero_mul]) hne
    · intro c hc _
      rw [pinchTerm, ((mem_pinchSteps hs).1 hc)]
  · rw [Matrix.diagonal_apply_ne _ hγ]
    refine Finset.sum_eq_zero fun γ' _ => ?_
    by_contra hne
    obtain ⟨hne₁, hne₂⟩ := mul_ne_zero_iff.1 hne
    obtain ⟨c, hb, ht⟩ : ∃ c : Colouring N hs.foam,
        (hs.slab 1).bottomPigments c = γ.1 ∧ (hs.slab 1).topPigments c = γ'.1 := by
      by_contra hex
      simp only [not_exists, not_and] at hex
      exact hne₁ (hs.colourMatrix_eq_zero 1 hex)
    obtain ⟨c', hb', ht'⟩ : ∃ c' : Colouring N hs.symm.foam,
        (hs.symm.slab 1).bottomPigments c' = γ'.1 ∧ (hs.symm.slab 1).topPigments c' = γ''.1 := by
      by_contra hex
      simp only [not_exists, not_and] at hex
      exact hne₂ (hs.symm.colourMatrix_eq_zero 1 hex)
    have hstep := (hs.symm.isPigmentStep 1 c').rev
    rw [hb', ht', Function.comp_assoc, show Fin.rev ∘ Fin.rev = id from funext Fin.rev_rev,
      Function.comp_id] at hstep
    obtain ⟨c'', hb'', ht'', -⟩ := hs.exists_colouring 1 (isColouring_of_mem γ''.2)
      (isColouring_of_mem γ'.2) (hs.symm.card_membrane c') hstep
    have := mem c c'' (ht.trans ht''.symm)
    exact hγ (Subtype.ext (hb.symm.trans ((congrArg _ this).trans hb'')))

open Classical in
/-- **The pinch squares to one.** -/
theorem pinch_sq (hN : 2 ≤ N) (hspl : HasIntegralSplitting N G) {d d' : ℤ}
    (hdeg : SlabFoam.HasWeightDegree N (hs.slab 1) d)
    (hdeg' : SlabFoam.HasWeightDegree N (hs.symm.slab 1) d') :
    colourBlock (SlabFoam.colourMatrix N (hs.slab 1)) *
        colourBlock (SlabFoam.colourMatrix N (hs.symm.slab 1)) *
      (colourBlock (SlabFoam.colourMatrix N (hs.slab 1)) *
        colourBlock (SlabFoam.colourMatrix N (hs.symm.slab 1))) = 1 := by
  have hr : ∀ γ : Fin (D.resolution r).numEdges → Finset (Fin N),
      (D.resolution r).IsColouring γ → FoamBetween.IsFillable γ :=
    (D.isThinning_pieceThickness r).isFillable
  have hG : ∀ γ : Fin G.numEdges → Finset (Fin N), G.IsColouring γ → FoamBetween.IsFillable γ :=
    fun γ hγ => hspl.isFillable hγ
  have hpair := SlabFoam.pairsInDegree_colourBlock (hdeg.stack hdeg') hG hG
  rw [SlabFoam.colourMatrix_stack _ _ hr,
    colourBlock_mul fun γ γ' _ hγ' => hs.colourMatrix_eq_zero 1 fun c _ ht =>
      hγ' (ht ▸ (hs.slab 1).isColouring_topPigments c),
    h.pinch_eq_diagonal hD hA hB hs] at hpair
  rw [h.pinch_eq_diagonal hD hA hB hs, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun γ => ?_)
  rw [← pow_two]
  obtain ⟨a, b, hab, hex⟩ := h.exists_thick_of_bottom hD hA hB hs 1 (isColouring_of_mem γ.2)
  -- the pigments at the bigon of the colourings over `γ`
  have key : ∀ c : Colouring N hs.foam, (hs.slab 1).bottomPigments c = γ.1 →
      a ∈ c.1 hs.membraneFacet ∧ b ∈ c.1 hs.membraneFacet ∧
      (a ≠ b → c.1 hs.membraneFacet = {a, b} ∧ c.squareWeight ^ 2 = 1) ∧
      (a = b → ∃ e, e ≠ a ∧ c.1 hs.membraneFacet = {a, e} ∧ c.squareWeight ^ 2 =
        (∏ j ∈ ({a, e} : Finset (Fin N))ᶜ, diagonal ℤ a j / diagonal ℤ e j) ^ 2) := by
    intro c hc
    obtain ⟨a', b', p₁, -, -, q₁, -, -, rest⟩ := h.thick_colouring hD hA hB hs 1 c
    obtain rfl : a' = a := Finset.singleton_injective (p₁.symm.trans (hab c hc).1)
    obtain rfl : b' = b := Finset.singleton_injective (q₁.symm.trans (hab c hc).2)
    exact rest
  by_cases e : a = b
  · subst e
    have col : ∀ f ∈ Finset.univ.erase a, ∃ c : Colouring N hs.foam,
        (hs.slab 1).bottomPigments c = γ.1 ∧ c.1 hs.membraneFacet = {a, f} := fun f hf =>
      hex {a, f} (Finset.card_pair (Finset.ne_of_mem_erase hf).symm) (by simp) (by simp)
    choose C hCb hCm using col
    have ha : a ∉ Finset.univ.erase a := by simp
    have hcompl : ∀ f, ({a, f} : Finset (Fin N))ᶜ = (Finset.univ.erase a).erase f := fun f => by
      ext j
      simp [and_comm]
    -- the Lagrange quotients and the signs
    let L : Fin N → FractionRing (MvPolynomial (Fin N) ℤ) := fun f =>
      (∏ j ∈ (Finset.univ.erase a).erase f, diagonal ℤ a j) /
        ∏ j ∈ (Finset.univ.erase a).erase f, diagonal ℤ f j
    let ε : Fin N → FractionRing (MvPolynomial (Fin N) ℤ) := fun f =>
      if hf : f ∈ Finset.univ.erase a then pinchTerm hs (C f hf) / L f else 1
    have hL : ∀ f ∈ Finset.univ.erase a, L f ≠ 0 := fun f _ =>
      div_ne_zero (Finset.prod_ne_zero_iff.2 fun j hj =>
          diagonal_ne_zero (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)).symm)
        (Finset.prod_ne_zero_iff.2 fun j hj => diagonal_ne_zero (Finset.ne_of_mem_erase hj).symm)
    have hε : ∀ f ∈ Finset.univ.erase a, ε f ^ 2 = 1 := by
      intro f hf
      obtain ⟨g, hga, hgm, hsq⟩ := (key _ (hCb f hf)).2.2.2 rfl
      obtain rfl : g = f := by
        have hg : g ∈ ({a, f} : Finset (Fin N)) := by rw [← hCm f hf, hgm]; simp
        simpa [hga] using hg
      simp only [ε, dif_pos hf]
      rw [div_pow, pinchTerm_sq hs hG, hsq, hcompl, Finset.prod_div_distrib, div_self]
      exact pow_ne_zero _ (hL g hf)
    have hsum : ∑ c ∈ pinchSteps hs γ.1,
        pinchTerm hs c = ∑ f ∈ Finset.univ.erase a, ε f * L f := by
      refine (Finset.sum_bij C (fun f hf => (mem_pinchSteps hs).2 (hCb f hf))
        (fun f hf f' hf' he => ?_) (fun c hc => ?_) fun f hf => ?_).symm
      · have hmem : f ∈ ({a, f'} : Finset (Fin N)) := by rw [← hCm f' hf', ← he, hCm f hf]; simp
        simpa [Finset.ne_of_mem_erase hf] using hmem
      · obtain ⟨f, hfa, hfm, -⟩ := (key c ((mem_pinchSteps hs).1 hc)).2.2.2 rfl
        exact ⟨f, Finset.mem_erase.2 ⟨hfa, Finset.mem_univ _⟩, hs.colouring_eq_of_bottom 1
          ((hCb f _).trans ((mem_pinchSteps hs).1 hc).symm) ((hCm f _).trans hfm.symm)⟩
      · simp only [ε, dif_pos hf]
        exact div_mul_cancel₀ _ (hL f hf)
    rw [hsum]
    have hrange : (∑ f ∈ Finset.univ.erase a, ε f * L f) ∈
        (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))).range := by
      rw [← hsum]
      refine hpair.eigenvalue_mem_range hspl (v := Pi.single γ 1)
        (fun h' => one_ne_zero (α := FractionRing (MvPolynomial (Fin N) ℤ))
          (by simpa using congrFun h' γ)) (funext fun γ' => ?_)
      by_cases hγ' : γ' = γ <;> simp [Matrix.vecMul_diagonal, hγ', mul_comm]
    obtain ⟨f₀, hf₀⟩ : (Finset.univ.erase a).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      omega)
    rw [← interpolation_sign hε ha rfl hrange hf₀]
    exact hε f₀ hf₀
  · obtain ⟨c, hcb, hcm⟩ := hex {a, b} (Finset.card_pair e) (by simp) (by simp)
    have hF : pinchSteps hs γ.1 = {c} := by
      refine Finset.eq_singleton_iff_unique_mem.2
        ⟨(mem_pinchSteps hs).2 hcb, fun c' hc' => ?_⟩
      exact hs.colouring_eq_of_bottom 1 (((mem_pinchSteps hs).1 hc').trans hcb.symm)
        (((key c' ((mem_pinchSteps hs).1 hc')).2.2.1 e).1.trans hcm.symm)
    rw [hF, Finset.sum_singleton, pinchTerm_sq hs hG]
    exact ((key c hcb).2.2.1 e).2

end IsAntiBigon

end DrawnDiagram

end GlFoam
