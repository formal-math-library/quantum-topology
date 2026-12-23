/-
Weights on the lines of a foam with strands.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Networks
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.UnitLines
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Labels
import Canon.FurtherTheorems.GeneralisedOrbifolds.Foam

/-!
# Weights on the lines of a foam

When the discs of a foam are removed, the powers of `ψ` on them move to its lines.  There they
become automorphisms: weights of the regions beside the line and its strand, which may be missing.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_eval_lineWithNetworks_eq`: the value of a line with
  networks on the discs there.
* `FurtherTheorems.GeneralisedOrbifolds.legTotal_eq_reversedExponent`: the exponents at the edges of a
  tetrahedron from those of its lines.
-/

open CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum FurtherTheory.Orbifold
  MonoidalCategory FurtherNotions.DualGraph FieldTheoryResults.Orbifold

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

/-- The exponents at the edges of a tetrahedron from those of its lines, in the reversed order of
the vertices. -/
theorem legTotal_eq_reversedExponent (X : Fin 4 → Fin 3 → ℕ) (p q : Fin 4) :
    legTotal (fun j b => X j.rev (![0, 2, 1] b)) p q =
      (reversedExponent (edgeExponents X) p q : ℤ) := by
  have h : ∀ (j : Fin 4) (b : Fin 3), (edgeStart j b = p ∧ edgeEnd j b = q) ↔
      (q.rev = edgeStart j.rev (![0, 2, 1] b) ∧ p.rev = edgeEnd j.rev (![0, 2, 1] b)) := by
    revert p q
    decide
  rw [reversedExponent, edgeExponents]
  simp only [Finset.sum_apply, Nat.cast_sum, legTotal]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Equiv.sum_comp Fin.revPerm _)
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (Equiv.sum_comp (Equiv.swap (1 : Fin 3) 2) _)
  have hb : Equiv.swap (1 : Fin 3) 2 b = ![0, 2, 1] b := by revert b; decide
  rw [hb, Fin.revPerm_apply, edgeExponent, if_congr (h j b) rfl rfl]
  split_ifs <;> simp

/-- The factors of a right action on the second of two objects. -/
theorem actRightBy_actFactor {C : Type*} [Category* C] [MonoidalCategory C] {A M : C} [MonObj A]
    (r : M ⊗ (A ⊗ A) ⟶ M) (L : C) (γ : A ⟶ A) :
    actRightBy (actFactorFst (actSecondRight r L)) γ = L ◁ actRightBy (actFactorFst r) γ ∧
      actRightBy (actFactorSnd (actSecondRight r L)) γ = L ◁ actRightBy (actFactorSnd r) γ := by
  constructor <;> simp only [actRightBy, actFactorFst, actFactorSnd, actSecondRight] <;> monoidal

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory

omit [IsIdempotentComplete C] in
/-- A power of `ψ` on a disc beside a line with a strand is a power of the weight of its region. -/
theorem actOnLine_psiPow (x : Option D.CrossingObject) (a : Fin 3) (m : ℕ) :
    D.actOnLine (lineLabel x) (![1, 0, 2] a) (D.psiPow m) = (lineRegion x a ^ m).hom := by
  have hone : D.actOnLine (lineLabel x) (![1, 0, 2] a) (𝟙 D.A) = 𝟙 _ := by
    cases x with
    | none =>
      fin_cases a
      exacts [actLeftBy_id D.bimodule.one_actLeft, actRightBy_id (D.actAt_one 1),
        actRightBy_id (D.actAt_one 0)]
    | some X =>
      fin_cases a
      exacts [actLeftBy_id (outerBimodule X.bimodule D.bimodule).one_actLeft,
        (actRightBy_actFactor D.bimodule.actRight X.X _).2.trans
          ((congrArg (X.X ◁ ·) (actRightBy_id (D.actAt_one 1))).trans
            (MonoidalCategory.whiskerLeft_id _ _)),
        (actRightBy_actFactor D.bimodule.actRight X.X _).1.trans
          ((congrArg (X.X ◁ ·) (actRightBy_id (D.actAt_one 0))).trans
            (MonoidalCategory.whiskerLeft_id _ _))]
  have hmul : ∀ γ, IsCentralEnd γ → D.actOnLine (lineLabel x) (![1, 0, 2] a) (D.psi.hom ≫ γ) =
      (lineRegion x a).hom ≫ D.actOnLine (lineLabel x) (![1, 0, 2] a) γ := fun γ hγ => by
    cases x with
    | none =>
      fin_cases a
      exacts [(actLeftBy_comp D.bimodule.mul_actLeft _ hγ.mul_right).symm,
        (actRightBy_comp (D.actAt_mul 1) _ hγ.mul_left).symm,
        (actRightBy_comp (D.actAt_mul 0) _ hγ.mul_left).symm]
    | some X =>
      have h := fun i => actRightBy_comp (D.actAt_mul i) D.psi.hom hγ.mul_left
      fin_cases a
      · have h0 := actLeftBy_comp (outerBimodule X.bimodule D.bimodule).mul_actLeft D.psi.hom
          hγ.mul_right
        rw [show actLeftBy (outerBimodule X.bimodule D.bimodule).actLeft D.psi.hom =
          X.leftWeight.hom ▷ D.T from actLeftBy_actFirstLeft _ _ _] at h0
        exact h0.symm
      · exact (actRightBy_actFactor D.bimodule.actRight X.X _).2.trans
          ((congrArg (X.X ◁ ·) (h 1).symm).trans ((MonoidalCategory.whiskerLeft_comp _ _ _).trans
            (congrArg (_ ≫ ·) (actRightBy_actFactor D.bimodule.actRight X.X _).2.symm)))
      · exact (actRightBy_actFactor D.bimodule.actRight X.X _).1.trans
          ((congrArg (X.X ◁ ·) (h 0).symm).trans ((MonoidalCategory.whiskerLeft_comp _ _ _).trans
            (congrArg (_ ≫ ·) (actRightBy_actFactor D.bimodule.actRight X.X _).1.symm)))
  induction m with
  | zero => exact hone
  | succ m ih =>
    have e : D.psiPow (m + 1) = D.psi.hom ≫ D.psiPow m := by
      simp only [SpecialOrbifoldDatum.psiPow, pow_succ, End.mul_def]
    rw [e, hmul _ (isCentralEnd_psiPow D m), ih, pow_succ]
    rfl

variable {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  (t : BordismTriangulation W τ τ') (f : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2)
  (F : t.toTriangulation.Simplex 2)

/-- **The line dual to a triangle** with a strand beside it and with networks on the discs there is
an expression between two pieces of the line whose value is an automorphism. -/
theorem exists_eval_lineWithNetworks_eq {N : t.toTriangulation.Simplex 1 → RibbonDiagramB C
      (FreeMonoidalCategory.of (D.A, true)) (FreeMonoidalCategory.of (D.A, true))}
    (hN : ∀ e, IsNetwork (D.discLabel t e) (N e) 1) (x : Option D.CrossingObject) :
    ∃ (E : RibbonDiagramB C (FreeMonoidalCategory.of (lineWith x, true))
        (FreeMonoidalCategory.of (lineWith x, true))) (φ : Aut (lineWith x)),
      D.lineWithNetworks t f N (lineLabel x) F =
          (RibbonDiagramB.id _).comp (E.comp (RibbonDiagramB.id _)) ∧
        RibbonDiagramB.eval θ E = φ.hom ∧
        (φ, strandWeight (x.getD (𝟙_ _)) fun a => lineExponent t f F (![0, 2, 1] a)) ∈
          lineAut x := by
  let n (i : Fin 3) : ℕ := if f (F.face i) = F then dualWeight t (F.face i).1 else 0
  have key (a : Fin 3) : (if f (F.face (![1, 0, 2] a)) = F then
        D.actOnLine (lineLabel x) (![1, 0, 2] a) (D.discLabel t (F.face (![1, 0, 2] a)))
      else 𝟙 (lineWith x)) = (lineRegion x a ^ n (![1, 0, 2] a)).hom := by
    by_cases h : f (F.face (![1, 0, 2] a)) = F
    · exact (if_pos h).trans ((actOnLine_psiPow x a _).trans
        (congrArg (fun n => (lineRegion x a ^ n).hom) (if_pos h).symm))
    · exact (if_neg h).trans ((congrArg Iso.hom (pow_zero (lineRegion x a)).symm).trans
        (congrArg (fun n => (lineRegion x a ^ n).hom) (if_neg h).symm))
  obtain ⟨E, hE, h⟩ := D.exists_lineWithNetworks_eq t f (fun e => isCentralEnd_psiPow D _) hN
    (lineLabel x) F
  refine ⟨E, lineRegion x 2 ^ n 2 * lineRegion x 0 ^ n 1 * lineRegion x 1 ^ n 0, hE, ?_, ?_⟩
  · exact h.trans (congrArg₂ (· ≫ ·) (key 1) (congrArg₂ (· ≫ ·) (key 0) (key 2)))
  · have h := mul_mem (mul_mem (pow_mem (lineRegion_mem_lineAut x 2) (n 2))
      (pow_mem (lineRegion_mem_lineAut x 0) (n 1))) (pow_mem (lineRegion_mem_lineAut x 1) (n 0))
    have c := strandRegion_commute (x.getD (𝟙_ D.CrossingObject)) 2
    have e : strandWeight (x.getD (𝟙_ _)) (fun a => (lineExponent t f F (![0, 2, 1] a) : ℤ)) =
        strandRegion (x.getD (𝟙_ _)) 2 ^ n 2 * strandRegion (x.getD (𝟙_ _)) 0 ^ n 1 *
          strandRegion (x.getD (𝟙_ _)) 1 ^ n 0 := by
      rw [mul_assoc, (((c 0).pow_pow (n 2) (n 1)).mul_right ((c 1).pow_pow (n 2) (n 0))).eq]
      simp only [strandWeight, zpow_natCast]
      rfl
    exact e ▸ h

end FurtherTheorems.GeneralisedOrbifolds

end
