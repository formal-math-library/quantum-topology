import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.FibreQuotient
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.UnitChain
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.LeadingEquivalence
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# The unit of the Knörrer functor is an isomorphism

The differential of the Knörrer reduction of a factorization of Koszul form is a Koszul differential
for the entries of `A - Ad_g Y` above the diagonal, where `A` is the variable of the fibre.  It is
contracted, by division by these entries, to the constant maps with values in the vectors that the
first columns kill.  This is the image of the unit.

## Main results

* `FurtherTheory.isIso_unit_of_knorrerReduction`: if the Knörrer reduction has a left adjoint, then
  the unit is an isomorphism.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherTheory

variable {n : ℕ} {E : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z}
  {P : MixedFactorization (configurationSpace n 2) (potential n)}
  (f : KoszulForm E Finset.univ id P)

theorem KoszulForm.pair_add_pair (u u' : (Root n 1 → ℂ) × (Root n 1 → ℂ)) (v : P.carrier) :
    f.pair u (f.pair u' v) + f.pair u' (f.pair u v) =
      (∑ a, (u.1 a * u'.2 a + u'.1 a * u.2 a)) • v := by
  have h := f.pair_pair (u + u') v
  have e : ∑ a, (u + u').1 a * (u + u').2 a = ∑ a, u.1 a * u.2 a + ∑ a, u'.1 a * u'.2 a +
      ∑ a, (u.1 a * u'.2 a + u'.1 a * u.2 a) := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e, add_smul, add_smul, ← f.pair_pair, ← f.pair_pair] at h
  simp only [map_add, LinearMap.add_apply] at h
  rw [← add_right_inj (f.pair u (f.pair u v) + f.pair u' (f.pair u' v)), ← h]
  abel

variable (P) in
/-- The differential of the Knörrer reduction. -/
def reductionDiff (r : ReducedPoint n) : Module.End ℂ (fibreMaps n P.carrier) :=
  (knorrerReductionObj P).diff ∅ r

theorem KoszulForm.reductionDiff_apply (r : ReducedPoint n) (u : fibreMaps n P.carrier)
    (A : strictUpper n) : (reductionDiff P r u).1 A =
      f.base r (u.1 A) + f.pair (fun a => fibreGap a r A, 0) (u.1 A) := by
  have h1 : reducedPart (slicePoint r A) = r := by
    refine ReducedPoint.ext (Matrix.ext fun i j => ?_) ?_ rfl
    · show (if j < i then 0 else ((1 : GL (Fin n) ℂ)⁻¹.val * r.X * (1 : GL (Fin n) ℂ).val) i j) = _
      split_ifs with h
      · exact (r.upper h).symm
      · simp
    · show (1 : GL (Fin n) ℂ)⁻¹ * r.g = r.g
      simp
  have h2 : knorrerColumns (slicePoint r A) = (fun a => fibreGap a r A, 0) := by
    refine Prod.ext (funext fun a => dualMatrix_slicePoint a r A) (funext fun a => ?_)
    show ((1 : GL (Fin n) ℂ)⁻¹.val * r.X * (1 : GL (Fin n) ℂ).val) a.col a.row = 0
    simpa using r.upper a.row_lt_col
  refine (f.diff_empty (slicePoint r A) (u.1 A)).trans ?_
  show f.base (reducedPart (slicePoint r A)) (u.1 A) +
    f.pair (knorrerColumns (slicePoint r A)) (u.1 A) = _
  rw [h1, h2]

/-- Division by an entry commutes with the differential up to the values at the projection. -/
theorem KoszulForm.fibreQuotient_reductionDiff (a : Root n 1) (r : ReducedPoint n)
    (u : fibreMaps n P.carrier) : fibreQuotient a r (reductionDiff P r u) =
      reductionDiff P r (fibreQuotient a r u) +
        fibreMap (f.pair (Pi.single a 1, 0)) (fibreDrop a r u) := by
  refine fibreQuotient_eq fun A => ?_
  have e : ((fun b => fibreGap b r (dropFibre a r A), 0) : (Root n 1 → ℂ) × (Root n 1 → ℂ)) =
      (fun b => fibreGap b r A, 0) - fibreGap a r A • (Pi.single a 1, 0) :=
    Prod.ext (funext fun b => by
      refine (fibreGap_dropFibre a b r A).trans ?_
      split_ifs with h
      · subst h
        simp
      · simp [h]) (by simp)
  have hq := fibreGap_smul_fibreQuotient (a := a) r u A
  rw [f.reductionDiff_apply, f.reductionDiff_apply]
  show fibreGap a r A • ((reductionDiff P r (fibreQuotient a r u)).1 A +
    f.pair (Pi.single a 1, 0) (u.1 (dropFibre a r A))) = _
  rw [f.reductionDiff_apply, smul_add, smul_add, ← map_smul, ← map_smul, hq, e, map_sub f.pair,
    map_smul f.pair, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_sub]
  abel

/-- Division by an entry, followed by the contraction with its generator. -/
def KoszulForm.contraction (a : Root n 1) (r : ReducedPoint n) :
    Module.End ℂ (fibreMaps n P.carrier) :=
  fibreMap (f.pair (0, Pi.single a 1)) ∘ₗ fibreQuotient a r

theorem KoszulForm.contracted_apply (a : Root n 1) (r : ReducedPoint n)
    (u : fibreMaps n P.carrier) (A : strictUpper n) :
    (contracted (knorrerReductionObj P) (f.contraction a) r u : fibreMaps n P.carrier).1 A =
      f.pair (Pi.single a 1, 0) (f.pair (0, Pi.single a 1) (u.1 (dropFibre a r A))) := by
  set q := (fibreQuotient a r u).1 A
  have h₁ : (reductionDiff P r (f.contraction a r u)).1 A =
      f.base r (f.pair (0, Pi.single a 1) q) +
        f.pair (fun b => fibreGap b r A, 0) (f.pair (0, Pi.single a 1) q) :=
    f.reductionDiff_apply r _ A
  have h₂ : (f.contraction a r (reductionDiff P r u)).1 A = f.pair (0, Pi.single a 1)
      (f.base r q + f.pair (fun b => fibreGap b r A, 0) q +
        f.pair (Pi.single a 1, 0) (u.1 (dropFibre a r A))) := by
    show f.pair (0, Pi.single a 1) ((fibreQuotient a r (reductionDiff P r u)).1 A) = _
    rw [f.fibreQuotient_reductionDiff]
    show f.pair (0, Pi.single a 1) ((reductionDiff P r (fibreQuotient a r u)).1 A +
      f.pair (Pi.single a 1, 0) (u.1 (dropFibre a r A))) = _
    rw [f.reductionDiff_apply]
  have h₃ := f.pair_add_pair (fun b => fibreGap b r A, 0) (0, Pi.single a 1) q
  have h₄ := f.pair_add_pair (Pi.single a 1, 0) (0, Pi.single a 1) (u.1 (dropFibre a r A))
  have h₅ : f.base r (f.pair (0, Pi.single a 1) q) = -f.pair (0, Pi.single a 1) (f.base r q) :=
    f.base_pair r _ q
  have hq : fibreGap a r A • q = u.1 A - u.1 (dropFibre a r A) := fibreGap_smul_fibreQuotient r u A
  show u.1 A - ((reductionDiff P r (f.contraction a r u)).1 A +
    (f.contraction a r (reductionDiff P r u)).1 A) = _
  rw [h₁, h₂, h₅]
  simp only [Pi.single_apply, Pi.zero_apply, mul_ite, mul_one, mul_zero, add_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, one_smul] at h₃ h₄
  rw [eq_sub_of_add_eq h₄, map_add, map_add, eq_add_of_sub_eq hq.symm, ← h₃]
  abel

theorem KoszulForm.sign_contraction (a : Root n 1) (r : ReducedPoint n)
    (u : fibreMaps n P.carrier) : fibreMap (twistedSign P) (f.contraction a r u) =
      -f.contraction a r (fibreMap (twistedSign P) u) := by
  refine Subtype.ext (funext fun A => ?_)
  show twistedSign P (f.pair (0, Pi.single a 1) ((fibreQuotient a r u).1 A)) =
    -f.pair (0, Pi.single a 1) ((fibreQuotient a r (fibreMap (twistedSign P) u)).1 A)
  rw [fibreQuotient_fibreMap]
  show _ = -f.pair (0, Pi.single a 1) (twistedSign P ((fibreQuotient a r u).1 A))
  simp [twistedSign, f.sign_pair]

theorem coe_gapWeight_inv (a : Root n 1) (s : StrongGroup Unit n 2) :
    (((gapWeight a s)⁻¹ : ℂˣ) : ℂ) =
      (s.2.2.2 : ℂ)⁻¹ * normalWeight a (sliceHom n (strongIncl Unit n 2 s)) := by
  have h : (normalWeight a (sliceHom n (strongIncl Unit n 2 s)) : ℂ) =
      entryCharacter a (sliceHom n (strongIncl Unit n 2 s)) * (s.2.2.2 : ℂ)⁻¹ := by
    simp [normalWeight]
    rfl
  have hd : ∀ i, (borelDiag (s.2.1 0) : GL (Fin n) ℂ).val i i = s.2.1 0 i := fun i =>
    Matrix.diagonal_apply_eq _ i
  rw [h, entryCharacter_apply]
  show _ = (s.2.2.2 : ℂ)⁻¹ * ((borelDiag (s.2.1 0) : GL (Fin n) ℂ).val a.col a.col *
    ((borelDiag (s.2.1 0) : GL (Fin n) ℂ).val a.row a.row)⁻¹ * (s.2.2.1 : ℂ)⁻¹ ^ 2 *
      (s.2.2.2 : ℂ)⁻¹)
  rw [hd, hd, gapWeight]
  push_cast
  field_simp

theorem KoszulForm.rep_contraction (a : Root n 1) (s : StrongGroup Unit n 2) (r : ReducedPoint n)
    (u : fibreMaps n P.carrier) : f.contraction a (strongIncl Unit n 2 s • r)
        (regularMapsRep (sliceFibre n) (twistedRep P) (strongIncl Unit n 2 s) u) =
      (s.2.2.2 : ℂ)⁻¹ • regularMapsRep (sliceFibre n) (twistedRep P) (strongIncl Unit n 2 s)
        (f.contraction a r u) := by
  refine Subtype.ext (funext fun A => ?_)
  let h := strongIncl Unit n 2 s
  set q := (fibreQuotient a r u).1 (h⁻¹ • A)
  show f.pair (0, Pi.single a 1) ((fibreQuotient a (h • r)
    (regularMapsRep (sliceFibre n) (twistedRep P) h u)).1 A) = (s.2.2.2 : ℂ)⁻¹ •
      topCharacter n h • P.rep (sliceHom n h) (f.pair (0, Pi.single a 1) q)
  rw [fibreQuotient_smul, f.rep_pair]
  show f.pair (0, Pi.single a 1) ((((gapWeight a s)⁻¹ : ℂˣ) : ℂ) • topCharacter n h •
    P.rep (sliceHom n h) q) = _
  have e : ((fun b => (((normalWeight b (sliceHom n h))⁻¹ : ℂˣ) : ℂ) * (0 : Root n 1 → ℂ) b,
      fun b => (normalWeight b (sliceHom n h) : ℂ) * (Pi.single a 1 : Root n 1 → ℂ) b) :
        (Root n 1 → ℂ) × (Root n 1 → ℂ)) =
      (normalWeight a (sliceHom n h) : ℂ) • (0, Pi.single a 1) :=
    Prod.ext (funext fun b => by simp) (funext fun b => by
      by_cases hb : b = a
      · subst hb
        simp
      · simp [hb])
  rw [e, map_smul f.pair, LinearMap.smul_apply, map_smul, map_smul, coe_gapWeight_inv, mul_smul,
    smul_comm (topCharacter n h)]

theorem KoszulForm.isPointwise_contraction (a : Root n 1) :
    IsPointwise (knorrerReductionObj P) (-1) (f.contraction a) where
  regular u := linearMap_comp_mem_regularMaps (fibreMap (f.pair (0, Pi.single a 1)))
    (fibreQuotient_mem u)
  parity r u := (f.sign_contraction a r u).trans (by
    rw [zpow_neg_one, inv_neg_one, neg_one_smul]
    rfl)
  equivariant s r u := (f.rep_contraction a s r u).trans (by
    rw [zpow_neg_one]
    rfl)

/-- The constant maps on the fibre. -/
def constFibre (W : Type*) [AddCommGroup W] [Module ℂ W] : W →ₗ[ℂ] fibreMaps n W where
  toFun w := ⟨fun _ => w, const_mem_regularMaps w⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem KoszulForm.contraction_constFibre (a : Root n 1) (r : ReducedPoint n) (w : P.carrier) :
    f.contraction a r (constFibre P.carrier w) = 0 := by
  rw [contraction, LinearMap.comp_apply, fibreQuotient_eq (v := 0) fun A => ?_, map_zero]
  exact (smul_zero _).trans (sub_self w).symm

/-- The values of the product of the projections. -/
theorem KoszulForm.contracted_prod (r : ReducedPoint n) (u : fibreMaps n P.carrier)
    (l : List (Root n 1)) : ∃ v : fibreMaps n P.carrier,
      (l.map fun a => contracted (knorrerReductionObj P) (f.contraction a) r).prod u = v ∧
      (∀ b ∈ l, ∀ A, f.pair (Pi.single b 1, 0) (v.1 A) = 0) ∧
      ∀ A A', (∀ b ∉ l, fibreGap b r A = fibreGap b r A') → v.1 A = v.1 A' := by
  induction l with
  | nil => exact ⟨u, rfl, fun b hb => absurd hb List.not_mem_nil,
      fun A A' h => congrArg u.1 (ext_fibreGap fun b => h b List.not_mem_nil)⟩
  | cons a l ih =>
    obtain ⟨v, hv, h₁, h₂⟩ := ih
    refine ⟨contracted (knorrerReductionObj P) (f.contraction a) r v, ?_, fun b hb A => ?_,
      fun A A' h => ?_⟩
    · rw [List.map_cons, List.prod_cons]
      exact congrArg (contracted (knorrerReductionObj P) (f.contraction a) r) hv
    · refine (congrArg (f.pair _) (f.contracted_apply a r v A)).trans ?_
      set w := v.1 (dropFibre a r A)
      rcases eq_or_ne b a with rfl | hba
      · simpa using f.pair_pair (Pi.single b 1, 0) (f.pair (0, Pi.single b 1) w)
      · have h₃ := f.pair_add_pair (Pi.single b 1, 0) (Pi.single a 1, 0)
          (f.pair (0, Pi.single a 1) w)
        have h₄ := f.pair_add_pair (Pi.single b 1, 0) (0, Pi.single a 1) w
        have hw : f.pair (Pi.single b 1, 0) w = 0 :=
          h₁ b ((List.mem_cons.1 hb).resolve_left hba) (dropFibre a r A)
        simp only [hw, map_zero, add_zero, Pi.single_apply, Pi.zero_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, if_neg hba.symm, zero_smul]
          at h₃ h₄
        rwa [h₄, map_zero, add_zero, Finset.sum_const_zero, zero_smul] at h₃
    · refine (f.contracted_apply a r v A).trans (Eq.trans ?_ (f.contracted_apply a r v A').symm)
      rw [h₂ _ (dropFibre a r A') fun b hb => ?_]
      rw [fibreGap_dropFibre, fibreGap_dropFibre]
      split_ifs with e
      · rfl
      · exact h b fun hb' => (List.mem_cons.1 hb').elim e hb

theorem neg_reducedPotential_mem : (fun r => -reducedPotential n r) ∈ (reducedSpace n).ring := by
  have h := regularMaps_complex.1 (linearMap_comp_mem_regularMaps
    (LinearMap.proj (0 : strictUpper n) : ((sliceFibre n).Point → ℂ) →ₗ[ℂ] ℂ)
      (curry_mem_regularMaps (comp_slicePoint_mem (potential_mem n))))
  exact (funext fun r => potential_slicePoint r (0 : strictUpper n)) ▸ h

variable {f} {L : E.carrier →ₗ[ℂ] P.carrier}

/-- The universal map to the Knörrer reduction is an isomorphism up to homotopy. -/
theorem KoszulForm.IsTop.isIso_upperTransposeHom (ht : f.IsTop L)
    (hL : IsUnitMap (upperInclusion n) (normalCharacter n) normalCharacter_mem
      (Module.finrank ℂ (strictUpper n)) (upperPullbackObj E) P L) :
    IsIso ((toHomotopy _).map (upperTransposeHom (X := P) hL.isConstant.hom)) := by
  obtain ⟨K, hK, h₀, hr⟩ := exists_contracted_prod f.isPointwise_contraction Finset.univ.toList
  refine isIso_of_contracted neg_reducedPotential_mem (i := constFibre P.carrier ∘ₗ L)
    (funext fun T => ?_) (fun w w' h => ht.injective
      (congrFun (congrArg Subtype.val h) (0 : strictUpper n))) hK
    (fun r w => h₀ r _ fun a => f.contraction_constFibre a r (L w)) fun r u => ?_
  · funext r
    refine LinearMap.ext fun w => Subtype.ext (funext fun A => ?_)
    show (Forms.single ∅ (fun _ => L) : Finset (Root n 2) → (upperSpace n).Point → _) T
      (upperSlice r A) w = _
    by_cases hT : T = ∅
    · subst hT
      rw [Forms.single_apply_self, Forms.single_apply_self]
      rfl
    · rw [Forms.single_apply_ne hT, Forms.single_apply_ne hT]
      rfl
  · obtain ⟨v, hv, h₁, h₂⟩ := f.contracted_prod r u Finset.univ.toList
    let φ : (Root n 1 → ℂ) →ₗ[ℂ] P.carrier :=
      LinearMap.applyₗ (v.1 (0 : strictUpper n)) ∘ₗ f.pair ∘ₗ LinearMap.inl ℂ _ _
    have h : φ = 0 := LinearMap.pi_ext' fun b => LinearMap.ext_ring
      (h₁ b (Finset.mem_toList.2 (Finset.mem_univ b)) (0 : strictUpper n))
    obtain ⟨w, hw⟩ := (ht.mem_range _).2 (LinearMap.congr_fun h)
    refine ⟨w, Eq.trans ?_ ((congrFun (congrArg DFunLike.coe (hr r)) u).trans hv).symm⟩
    exact Subtype.ext (funext fun A => hw.trans (h₂ (0 : strictUpper n) A fun b hb =>
      absurd (Finset.mem_toList.2 (Finset.mem_univ b)) hb))

/-- The unit of an adjunction is an isomorphism at an object with a universal map that is one. -/
theorem isIso_unit_of_universal {C D : Type*} [Category C] [Category D] {Φ : C ⥤ D} {Ψ : D ⥤ C}
    (adj : Φ ⊣ Ψ) {X : C} {Y : D} {u : X ⟶ Ψ.obj Y} (hu' : IsIso u)
    (hu : ∀ Z, Function.Bijective fun g : Y ⟶ Z => u ≫ Ψ.map g) : IsIso (adj.unit.app X) := by
  obtain ⟨k, hk : u ≫ Ψ.map k = _⟩ := (hu (Φ.obj X)).2 (adj.unit.app X)
  have : IsIso k := isIso_of_coyoneda_map_bijective k fun Z => by
    refine ((hu Z).of_comp_iff' _).1 ((congrArg Function.Bijective (funext fun g => ?_)).mp
      (adj.homEquiv X Z).bijective)
    rw [adj.homEquiv_unit, ← hk, Category.assoc, ← Ψ.map_comp]
    rfl
  rw [← hk]
  infer_instance

/-- If the Knörrer reduction has a left adjoint, then the unit is an isomorphism. -/
theorem isIso_unit_of_knorrerReduction
    {Φ : LargeHomotopyCategory (reducedSpace n) (fun r => -reducedPotential n r) (split := false) ⥤
      LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)}
    (adj : Φ ⊣ knorrerReductionHomotopy n) : IsIso adj.unit := by
  have : ∀ E, IsIso (adj.unit.app E) := fun ⟨E⟩ => by
    obtain ⟨P, L, f, hL, ht⟩ := exists_upperUnit E
    exact isIso_unit_of_universal adj (ht.isIso_upperTransposeHom hL)
      (bijective_upperTransposeHom hL)
  exact NatIso.isIso_of_isIso_app _

end FurtherTheory
