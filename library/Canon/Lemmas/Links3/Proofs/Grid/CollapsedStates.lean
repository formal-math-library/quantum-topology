import Canon.Grid.State
import Canon.Lemmas.Grid.MonomialModel
import Canon.Lemmas.Grid.Torsion.CollapsedModel
import Canon.Published3.Grid.CollapsedHomology

/-!
# The collapsed grid complex with all columns marked

A proof works with the free module `Grid.States n` over `𝔽₂[v]` on the grid states, with an
endomorphism that counts rectangles. It is the official collapsed grid complex in which the
variables of all columns are identified.

## Main results

* `Published3.Links.CollapsedStates.exists_bijective_collapsed`: the modules and their differentials
  agree.
-/

open Published3.Grid MvPolynomial

namespace Published3.Links.CollapsedStates

variable {n : ℕ} [NeZero n]

/-- Setting all variables equal kills exactly the ideal of the differences of two variables. -/
private theorem ker_eval₂Hom :
    RingHom.ker (eval₂Hom (Polynomial.C : ZMod 2 →+* _) fun _ : Fin n => Polynomial.X) =
      Ideal.span {p | ∃ i j, p = X (id i) - X (id j)} := by
  refine le_antisymm (fun p hp => ?_) (Ideal.span_le.2 ?_)
  · set I : Ideal (MvPolynomial (Fin n) (ZMod 2)) := Ideal.span {p | ∃ i j, p = X (id i) - X (id j)}
    have h : (Polynomial.eval₂RingHom ((Ideal.Quotient.mk I).comp C)
        (Ideal.Quotient.mk I (X 0))).comp
        (eval₂Hom (Polynomial.C : ZMod 2 →+* _) fun _ : Fin n => Polynomial.X) =
          Ideal.Quotient.mk I := by
      refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
      rw [RingHom.comp_apply, eval₂Hom_X', Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨0, i, rfl⟩)
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← h, RingHom.comp_apply, RingHom.mem_ker.1 hp, map_zero]
  · rintro _ ⟨i, j, rfl⟩
    simp [RingHom.mem_ker]

/-- **The collapsed grid complex.** The official collapsed complex in which all columns are marked
is the free module on the official grid states over the polynomials in one variable: every variable
acts as the one variable, and the differentials agree for every grid diagram. -/
theorem exists_bijective_collapsed :
    ∃ F : ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸
        collapseRelations (id : Fin n → Fin n)) →ₛₗ[eval₂Hom (Polynomial.C : ZMod 2 →+* _)
          fun _ : Fin n => Polynomial.X] _root_.Grid.States n,
      Function.Bijective F ∧
      (∀ x : _root_.Grid.State n,
        F (Submodule.Quotient.mk (Finsupp.single x 1)) = Finsupp.single x 1) ∧
      ∀ (G : _root_.Grid.Diagram n) z, F (collapsedDifferential G id z) = G.totalOp 0 (F z) := by
  set φ : MvPolynomial (Fin n) (ZMod 2) →+* Polynomial (ZMod 2) :=
    eval₂Hom Polynomial.C fun _ => Polynomial.X with hφ
  have hsurj : Function.Surjective φ := fun p => ⟨Polynomial.eval₂RingHom C (X 0) p, by
    refine RingHom.congr_fun (?_ : φ.comp (Polynomial.eval₂RingHom C (X 0)) = RingHom.id _) p
    ext <;> simp [φ]⟩
  let F₀ : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →ₛₗ[φ] _root_.Grid.States n :=
    { toFun := Finsupp.mapRange φ (map_zero φ)
      map_add' := Finsupp.mapRange_add (map_add φ)
      map_smul' := fun p z => by ext x; simp }
  have hF₀ : ∀ x p, F₀ (Finsupp.single x p) = Finsupp.single x (φ p) := fun _ _ =>
    Finsupp.mapRange_single (hf := map_zero φ)
  have hker : LinearMap.ker F₀ = collapseRelations id := by
    refine le_antisymm (fun z hz => ?_) (Submodule.smul_le.2 fun p hp z _ => ?_)
    · rw [← z.sum_single]
      refine Submodule.sum_mem _ fun x _ => ?_
      have h : z x ∈ RingHom.ker φ := DFunLike.congr_fun (LinearMap.mem_ker.1 hz) x
      rw [ker_eval₂Hom] at h
      rw [← mul_one (z x), ← smul_eq_mul, ← Finsupp.smul_single]
      exact Submodule.smul_mem_smul h Submodule.mem_top
    · rw [LinearMap.mem_ker, map_smulₛₗ, (RingHom.mem_ker (f := φ)).1 (ker_eval₂Hom.ge hp),
        zero_smul]
  refine ⟨(collapseRelations id).liftQ F₀ hker.ge, ⟨?_, ?_⟩, fun x => ?_, fun G z => ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]
  · intro w
    obtain ⟨z, rfl⟩ := Finsupp.mapRange_surjective φ (map_zero φ) hsurj w
    exact ⟨Submodule.Quotient.mk z, rfl⟩
  · exact (hF₀ x 1).trans (by rw [map_one])
  · obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    change F₀ (G.minusDifferential (ZMod 2) (fun _ => 1) c) = G.totalOp 0 (F₀ c)
    rw [G.minusDifferential_eq (ZMod 2) _ (_root_.Grid.isSignFunction_of_two_eq_zero (by decide) _)]
    induction c using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | single x p =>
      rw [hF₀, _root_.Grid.Diagram.totalOp_single, _root_.Grid.Diagram.gradedDifferential,
        Finsupp.linearCombination_single, map_smulₛₗ, map_sum]
      congr 1
      refine _root_.Grid.EmptyRectB.sum_filter_src x _ _ _ _ (fun a b hab h => ?_)
        fun a b hab h => ?_
      · simp only [_root_.Grid.EmptyRectB.chain_ofCols, funext_iff]
        rfl
      · rw [hF₀]
        simp only [φ, _root_.Grid.EmptyRectB.chain_ofCols, Units.val_one, Int.cast_one, one_mul,
          map_prod, map_pow, coe_eval₂Hom, eval₂_X, Finset.prod_pow_eq_pow_sum,
          _root_.Grid.Diagram.rectNumO, Finset.card_filter, apply_ite Int.toNat, Int.toNat_one,
          Int.toNat_zero]
        rfl

end Published3.Links.CollapsedStates
