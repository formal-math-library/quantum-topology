/-
Rank one over the field with two elements gives rank one over the rationals.
-/
import Canon.Khovanov.TangleHomology
import Canon.Lemmas.Khovanov.AnnularFiltration
import Canon.Lemmas.Khovanov.ReducedRank

/-!
# Sutured annular homology in one degree over two fields

The part of one annular degree of sutured annular homology over a field has as dimension the
number of generators of this degree less twice the rank of the rows of this degree of the
differential.  Reduction modulo two lowers this rank, so the rational dimension is at most the one
over `F₂` and has its parity: rank one over `F₂` gives rank one over `ℚ`.

## Main results

* `FloerLinks.GrigsbyNi.finrank_skhWeightPiece_add_two_mul_rank`: the count in one degree.
* `FloerLinks.GrigsbyNi.finrank_tangleSKh_rat_eq_one`: rank one over `ℚ` from rank one over
  `F₂`.
-/

open Diagram KhovanovB Cancellation Module Submodule LinearMap

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

variable (A : AnnularPD)

/-- The integral matrix of the sutured differential on the rows of annular degree `k`. -/
def annularRows (k : ℤ) :
    Matrix {x : EnhancedState A.toPD // kDegree A x = k} (EnhancedState A.toPD) ℤ :=
  Matrix.of fun x y => if kDegree A y = kDegree A x.1 + 0 then
    cubeIncidence mulCoeff comulCoeff A.toPD x.1 y else 0

/-- **The count in one annular degree.** -/
theorem finrank_skhWeightPiece_add_two_mul_rank (K : Type) [Field K] (k : ℤ) :
    finrank K (skhWeightPiece K A k) + 2 * ((annularRows A k).map fun z => (z : K)).rank =
      Fintype.card {x : EnhancedState A.toPD // kDegree A x = k} := by
  classical
  set d := annularDifferential K A
  set S := {x : EnhancedState A.toPD | kDegree A x = k}
  set V := span K (Pi.basisFun K (EnhancedState A.toPD) '' S)
  have hV : ∀ f, f ∈ V ↔ SupportedIn (kDegree A) k f := fun f => by
    rw [Pi.basisFun K (EnhancedState A.toPD) |>.mem_span_image]
    simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Pi.basisFun_repr]
    rfl
  have hsq : ∀ f, d (d f) = 0 := fun f =>
    LinearMap.congr_fun (annularDifferential_comp_self A K) f
  have hBZ : V.map d ≤ ker d ⊓ V := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨hsq f, (hV _).2 (annularDifferential_supportedIn_kDegree A K k ((hV f).1 hf))⟩
  -- the dimension of the chains and of their image
  have hcardV : finrank K V = Fintype.card {x : EnhancedState A.toPD // kDegree A x = k} := by
    show finrank K (span K (Pi.basisFun K (EnhancedState A.toPD) '' S)) = _
    rw [Set.image_eq_range]
    exact (finrank_span_eq_card
      ((Pi.basisFun K (EnhancedState A.toPD)).linearIndependent.comp _ Subtype.val_injective)).trans
        rfl
  have hrank : finrank K (V.map d) = ((annularRows A k).map fun z => (z : K)).rank := by
    rw [Submodule.map_span, Matrix.rank_eq_finrank_span_row]
    rw [Set.image_image, Set.image_eq_range]
    suffices hrow : (fun x : {x : EnhancedState A.toPD // kDegree A x = k} =>
        d (Pi.basisFun K (EnhancedState A.toPD) x.1)) =
          ((annularRows A k).map fun z => (z : K)).row by
      exact hrow ▸ rfl
    refine funext fun x => ?_
    show Matrix.vecMul (Pi.basisFun K (EnhancedState A.toPD) x.1) _ = _
    rw [Pi.basisFun_apply, Matrix.single_vecMul, one_smul]
    funext y
    show (if kDegree A y = kDegree A x.1 + 0 then _ else 0 : K) =
      ((if kDegree A y = kDegree A x.1 + 0 then _ else 0 : ℤ) : K)
    split_ifs <;> simp
  -- cycles modulo boundaries
  let cls : ↥(ker d) →ₗ[K] SKh K A := SKh.class K A
  have hpiece : skhWeightPiece K A k = (V.submoduleOf (ker d)).map cls := rfl
  have hinter : range d ⊓ V = V.map d := by
    refine le_antisymm ?_ fun f hf => ⟨LinearMap.map_le_range hf, (hBZ hf).2⟩
    rintro _ ⟨⟨g, rfl⟩, hgV⟩
    let g₀ : EnhancedState A.toPD → K := fun x => if kDegree A x = k then g x else 0
    refine ⟨g₀, (hV _).2 fun x hx => by_contra fun h => hx (if_neg h), funext fun y => ?_⟩
    show ∑ x, g₀ x * _ = ∑ x, g x * _
    by_cases hy : kDegree A y = k
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : kDegree A x = k
      · exact congrArg (· * _) (if_pos hx)
      · rw [show Matrix.of (fun x y : EnhancedState A.toPD =>
            if kDegree A y = kDegree A x + 0 then
              (cubeIncidence mulCoeff comulCoeff A.toPD x y : K) else 0) x y = 0 from
          if_neg (by rw [add_zero, hy]; exact Ne.symm hx), mul_zero, mul_zero]
    · have h1 : d g y = 0 := by_contra fun h => hy ((hV _).1 hgV y h)
      have h2 : d g₀ y = 0 := by_contra fun h => hy (annularDifferential_supportedIn_kDegree A K k
        (fun x hx => by_contra fun hne => hx (if_neg hne)) y h)
      exact h2.trans h1.symm
  let e : ↥(ker d ⊓ V) →ₗ[K] ↥(skhWeightPiece K A k) :=
    (cls.comp (Submodule.inclusion inf_le_left)).codRestrict _ fun v =>
      hpiece ▸ mem_map_of_mem (show Submodule.inclusion inf_le_left v ∈ V.submoduleOf (ker d) from
        v.2.2)
  have hsurj : range e = ⊤ := by
    refine range_eq_top.2 fun w => ?_
    obtain ⟨v, hv, hvw⟩ := (hpiece ▸ w.2 : (w : SKh K A) ∈ (V.submoduleOf (ker d)).map cls)
    exact ⟨⟨v.1, v.2, hv⟩, Subtype.ext hvw⟩
  have hker : ker e = (V.map d).comap (ker d ⊓ V).subtype := by
    ext v
    rw [← hinter, LinearMap.mem_ker, Subtype.ext_iff, mem_comap, Submodule.mem_inf]
    exact (Submodule.Quotient.mk_eq_zero _).trans (iff_self_and.2 fun _ => v.2.2)
  have h1 := e.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, hker, (comapSubtypeEquivOfLe hBZ).finrank_eq, hrank] at h1
  have h2 := (d.domRestrict V).finrank_range_add_finrank_ker
  rw [range_domRestrict, hrank, ker_domRestrict, ← finrank_map_subtype_eq,
    Submodule.map_comap_subtype, inf_comm, hcardV] at h2
  omega

/-- **Rank one over `F₂` gives rank one over `ℚ`**, in every annular degree. -/
theorem finrank_skhWeightPiece_rat_eq_one (k : ℤ)
    (h : finrank (ZMod 2) (skhWeightPiece (ZMod 2) A k) = 1) :
    finrank ℚ (skhWeightPiece ℚ A k) = 1 := by
  have h1 := finrank_skhWeightPiece_add_two_mul_rank A (ZMod 2) k
  have h2 := finrank_skhWeightPiece_add_two_mul_rank A ℚ k
  have h3 := Matrix.rank_intCast_zmod_le_rank_intCast_rat 2 (annularRows A k)
  omega

/-- Sutured homology of rank one over `F₂` has rank one over `ℚ`. -/
theorem finrank_tangleSKh_rat_eq_one (n : ℕ)
    (h : finrank (ZMod 2) (tangleSKh (ZMod 2) n A) = 1) :
    finrank ℚ (tangleSKh ℚ n A) = 1 :=
  finrank_skhWeightPiece_rat_eq_one A n h

end GrigsbyNi

end FloerLinks

end
