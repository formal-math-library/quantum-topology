/-
Tilting modules of a restricted quantum group of rank one over any field.
-/
import Canon.Lemmas.FurtherTheory.TiltingRibbon.TiltingTensor
import Canon.Lemmas.Tilting.NaturalSquare
import Canon.Lemmas.Tilting.RankOneDual
import Canon.Tilting.RibbonStructure

/-!
# Tilting modules in rank one over any field

Let `C` be a Cartan datum of rank one, `k` a field of any characteristic and `ζ` a unit of `k`.
The tilting modules of the restricted quantum group at `ζ` are the class
`Tilting.IsRibbonStructure.tiltingModules`, for the Hopf algebra structure
`QuantumGroup.RestrictedUq.hopfAlgebraOfIsFiniteType`.

## Main results

* `FurtherTheory.TiltingRibbon.isRepHom_weylPairing`: the invariant pairing of a Weyl module is a
  homomorphism to its dual, over any commutative ring.
* `FurtherTheory.TiltingRibbon.tiltingModules_rankOneWeyl`: the Weyl module of highest weight `n` is
  a tilting module when the Gaussian binomial coefficients `[n choose j]` are not zero;
  `FurtherTheory.TiltingRibbon.tiltingModules_rankOneWeyl_one`: so the natural module is one over
  every field.
* `FurtherTheory.TiltingRibbon.eq_zero_or_eq_id_of_idempotent_tensorSquare`: the tensor square of
  the natural module is indecomposable when `ζ_i ^ 2 = -1`, in particular at `ζ = 1` in
  characteristic two.
-/

universe u

namespace FurtherTheory.TiltingRibbon

open QuantumGroup Tilting CategoryTheory MonoidalCategory

section Pairing

variable {I : Type*} [Unique I] {C : CartanDatum I} (hC : C.IsFiniteType) (B : Type*) [CommRing B]
  (ζ : Bˣ) (x : I → ℤ) (n : ℕ) (hx : x default = n)

/-- The pairing of the Weyl module of highest weight `n` in rank one is invariant, at every unit
`ζ` of every commutative ring: it is a homomorphism from the Weyl module to its dual. -/
theorem isRepHom_weylPairing :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
    Hopf.IsRepHom (WeylModule.action C B ζ x) (Hopf.dualRep (WeylModule.action C B ζ x))
      (weylPairing C B ζ x n hx) := by
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
  refine Hopf.isRepHom_of_adjoin_eq_top (RestrictedUq.adjoin_generators_of_unique C B ζ) ?_
  rintro u ((⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | h)
  · refine (Module.Basis.ofEquivFun (WeylModule.rankOneCoord C B ζ x n hx)).ext fun a =>
      (Module.Basis.ofEquivFun (WeylModule.rankOneCoord C B ζ x n hx)).ext fun c => ?_
    rw [Module.Basis.coe_ofEquivFun]
    change weylPairing C B ζ x n hx (WeylModule.action C B ζ x
        (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r)
        ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single a 1)))
        ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single c 1)) =
      weylPairing C B ζ x n hx ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single a 1))
        (WeylModule.action C B ζ x (HopfAlgebra.antipode B
          (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r))
          ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single c 1)))
    rw [RestrictedUq.antipode_E_ofIsFiniteType, ← WeylModule.smul_eq_action,
      ← WeylModule.smul_eq_action,
      smul_assoc, ← smul_smul (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r),
      K_neg_root_pow_smul_rankOneCoord_symm_single C B ζ x n hx,
      smul_comm (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r), LinearMap.map_smul,
      LinearMap.map_smul,
      weylPairing_symm_single_right, weylPairing_symm_single_left,
      rankOneCoord_E_smul_symm_single, rankOneCoord_E_smul_symm_single, smul_eq_mul, smul_eq_mul]
    have ha := a.isLt
    have hc := c.isLt
    have hra : ((Fin.rev a : Fin (n + 1)) : ℕ) = n - a := by rw [Fin.val_rev]; omega
    have hrc : ((Fin.rev c : Fin (n + 1)) : ℕ) = n - c := by rw [Fin.val_rev]; omega
    rw [hra, hrc, Unique.eq_default i]
    by_cases hac : n - (c : ℕ) + r = a
    · have hca : n - (a : ℕ) + r = c := by omega
      rw [if_pos hac, if_pos hca, show n - (n - (c : ℕ)) = c by omega,
        show n - (n - (a : ℕ)) = a by omega]
      exact pairCoeff_mul_qBinomial_E (ζ ^ C.d default) (m := n - c) (b := c - r)
        (by omega) (by omega) (by omega)
    · have hca : ¬ n - (a : ℕ) + r = c := by omega
      rw [if_neg hac, if_neg hca, mul_zero, mul_zero, mul_zero, mul_zero]
  · refine (Module.Basis.ofEquivFun (WeylModule.rankOneCoord C B ζ x n hx)).ext fun a =>
      (Module.Basis.ofEquivFun (WeylModule.rankOneCoord C B ζ x n hx)).ext fun c => ?_
    rw [Module.Basis.coe_ofEquivFun]
    change weylPairing C B ζ x n hx (WeylModule.action C B ζ x
        (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r)
        ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single a 1)))
        ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single c 1)) =
      weylPairing C B ζ x n hx ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single a 1))
        (WeylModule.action C B ζ x (HopfAlgebra.antipode B
          (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r))
          ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single c 1)))
    rw [RestrictedUq.antipode_F_ofIsFiniteType, ← WeylModule.smul_eq_action,
      ← WeylModule.smul_eq_action,
      smul_assoc, ← smul_smul (RestrictedUq.K (RootDatum.rootLattice C) B ζ
        ((RootDatum.rootLattice C).root i) ^ r), LinearMap.map_smul,
      weylPairing_symm_single_right, weylPairing_symm_single_left,
      rankOneCoord_K_root_pow_smul, rankOneCoord_F_smul_symm_single,
      rankOneCoord_F_smul_symm_single, smul_eq_mul]
    have ha := a.isLt
    have hc := c.isLt
    have hra : ((Fin.rev a : Fin (n + 1)) : ℕ) = n - a := by rw [Fin.val_rev]; omega
    have hrc : ((Fin.rev c : Fin (n + 1)) : ℕ) = n - c := by rw [Fin.val_rev]; omega
    rw [hra, hrc, Unique.eq_default i]
    by_cases hac : n - (c : ℕ) = a + r
    · have hca : n - (a : ℕ) = c + r := by omega
      rw [if_pos hac, if_pos hca]
      linear_combination pairCoeff_mul_qBinomial_F (ζ ^ C.d default) (n := n) (m := a) (r := r)
        (b := c) (c := n - a) (a := n - c) (by omega) (by omega) (by omega)
    · have hca : ¬ n - (a : ℕ) = c + r := by omega
      rw [if_neg hac, if_neg hca, mul_zero, mul_zero, mul_zero, mul_zero]
  · refine (Module.Basis.ofEquivFun (WeylModule.rankOneCoord C B ζ x n hx)).ext fun a =>
      (Module.Basis.ofEquivFun (WeylModule.rankOneCoord C B ζ x n hx)).ext fun c => ?_
    rw [Module.Basis.coe_ofEquivFun]
    have ha := a.isLt
    have hra : ((Fin.rev a : Fin (n + 1)) : ℕ) = n - a := by rw [Fin.val_rev]; omega
    rcases h with rfl | rfl
    · change weylPairing C B ζ x n hx (WeylModule.action C B ζ x
          (RestrictedUq.K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root default))
          ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single a 1)))
          ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single c 1)) =
        weylPairing C B ζ x n hx ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single a 1))
          (WeylModule.action C B ζ x (HopfAlgebra.antipode B
            (RestrictedUq.K (RootDatum.rootLattice C) B ζ
              ((RootDatum.rootLattice C).root default)))
            ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single c 1)))
      rw [RestrictedUq.antipode_K_ofIsFiniteType, ← WeylModule.smul_eq_action,
        ← WeylModule.smul_eq_action,
        K_root_smul_rankOneCoord_symm_single, K_neg_root_smul_rankOneCoord_symm_single,
        LinearMap.map_smul, LinearMap.map_smul, LinearMap.smul_apply,
        weylPairing_symm_single_left, LinearEquiv.apply_symm_apply]
      by_cases hac : Fin.rev a = c
      · subst hac
        have e : -((n : ℤ) - 2 * (((Fin.rev a : Fin (n + 1)) : ℕ) : ℤ)) =
            (n : ℤ) - 2 * ((a : ℕ) : ℤ) := by rw [hra]; omega
        rw [e]
      · rw [Pi.single_eq_of_ne hac, mul_zero, smul_zero, smul_zero]
    · change weylPairing C B ζ x n hx (WeylModule.action C B ζ x
          (RestrictedUq.K (RootDatum.rootLattice C) B ζ
            (-(RootDatum.rootLattice C).root default))
          ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single a 1)))
          ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single c 1)) =
        weylPairing C B ζ x n hx ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single a 1))
          (WeylModule.action C B ζ x (HopfAlgebra.antipode B
            (RestrictedUq.K (RootDatum.rootLattice C) B ζ
              (-(RootDatum.rootLattice C).root default)))
            ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single c 1)))
      rw [RestrictedUq.antipode_K_ofIsFiniteType, neg_neg, ← WeylModule.smul_eq_action,
        ← WeylModule.smul_eq_action, K_root_smul_rankOneCoord_symm_single,
        K_neg_root_smul_rankOneCoord_symm_single, LinearMap.map_smul, LinearMap.map_smul,
        LinearMap.smul_apply, weylPairing_symm_single_left, LinearEquiv.apply_symm_apply]
      by_cases hac : Fin.rev a = c
      · subst hac
        have e : (n : ℤ) - 2 * (((Fin.rev a : Fin (n + 1)) : ℕ) : ℤ) =
            -((n : ℤ) - 2 * ((a : ℕ) : ℤ)) := by rw [hra]; omega
        rw [e]
      · rw [Pi.single_eq_of_ne hac, mul_zero, smul_zero, smul_zero]

end Pairing

section Weyl

variable {I : Type} [Unique I] (C : CartanDatum I) [Fact C.IsFiniteType] {k : Type u} [Field k]
  (ζ : kˣ) (n : ℕ)

/-- In rank one, over any field, the Weyl module of highest weight `n` is a tilting module when no
Gaussian binomial coefficient `[n choose j]` at `ζ_i` vanishes: it is isomorphic to its dual. -/
theorem tiltingModules_rankOneWeyl
    (h : ∀ j : Fin (n + 1), qBinomial (ζ ^ C.d default) n j ≠ 0) :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ Fact.out
    haveI : Fact (this = RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ
      Fact.out) := ⟨rfl⟩
    IsRibbonStructure.tiltingModules C ζ (rankOneWeyl C ζ n) := by
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ Fact.out
  have hW : HasWeylFiltration C k ζ (WeylModule C k ζ (fun _ => (n : ℤ))) :=
    hasWeylFiltration_weylModule C k ζ fun _ => Int.natCast_nonneg n
  have hr : Hopf.IsRepHom (WeylModule.action C k ζ fun _ => (n : ℤ))
      (Hopf.dualRep (WeylModule.action C k ζ fun _ => (n : ℤ)))
      (weylDualEquiv C k ζ (fun _ => (n : ℤ)) n rfl h).toLinearMap :=
    isRepHom_weylPairing Fact.out k ζ _ n rfl
  exact ⟨isTypeOne_weylModule_of_unique C k ζ _ n rfl, hW, hasWeylFiltration_of_iso
    (Hopf.FDRep.isoOfLinearEquiv (M := rankOneWeyl C ζ n) (N := (rankOneWeyl C ζ n)ᘁ)
      (weylDualEquiv C k ζ (fun _ => (n : ℤ)) n rfl h) hr) hW⟩

/-- In rank one, over any field and at any unit `ζ`, the Weyl module of highest weight `1` is a
tilting module. -/
theorem tiltingModules_rankOneWeyl_one :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ Fact.out
    haveI : Fact (this = RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ
      Fact.out) := ⟨rfl⟩
    IsRibbonStructure.tiltingModules C ζ (rankOneWeyl C ζ 1) :=
  tiltingModules_rankOneWeyl C ζ 1 fun j => by
    fin_cases j
    · exact ne_of_eq_of_ne (qBinomial_zero_right _ _) one_ne_zero
    · exact ne_of_eq_of_ne (qBinomial_self _ _) one_ne_zero

end Weyl

section Idempotent

open TensorProduct

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- Let `E` and `F` be operators on a space spanned by `u₀₀`, `u₀₁`, `u₁₀`, `u₁₁` that act as on the
tensor square of the natural module, `E u₀₁ = u₀₀`, `E u₁₀ = q u₀₀`, `F u₀₀ = q⁻¹ u₀₁ + u₁₀` and
`F u₀₁ = u₁₁`, with `q² = -1`.  Let `f` be an idempotent operator that commutes with `E` and `F`
and preserves the spans of `u₀₀` and of `u₀₁, u₁₀`.  If `f u₀₀ = 0`, then `f = 0`. -/
theorem eq_zero_of_idempotent_of_apply_eq_zero {q : k} (hq : q ^ 2 = -1) {E F f : Module.End k V}
    (hE : Commute f E) (hF : Commute f F) (hf : IsIdempotentElem f) {u₀₀ u₀₁ u₁₀ u₁₁ : V}
    (hspan : Submodule.span k {u₀₀, u₀₁, u₁₀, u₁₁} = ⊤) (h₀ : u₀₀ ≠ 0) (hE₀₁ : E u₀₁ = u₀₀)
    (hE₁₀ : E u₁₀ = q • u₀₀) (hF₀₀ : F u₀₀ = q⁻¹ • u₀₁ + u₁₀) (hF₀₁ : F u₀₁ = u₁₁)
    (hf₀₁ : f u₀₁ ∈ Submodule.span k {u₀₁, u₁₀}) (hf₀₀ : f u₀₀ = 0) : f = 0 := by
  have hE' : ∀ v, f (E v) = E (f v) := fun v => LinearMap.congr_fun hE v
  have hF' : ∀ v, f (F v) = F (f v) := fun v => LinearMap.congr_fun hF v
  have hf' : ∀ v, f (f v) = f v := fun v => LinearMap.congr_fun hf v
  have hqi : q⁻¹ = -q := inv_eq_of_mul_eq_one_right (by linear_combination -hq)
  have h₁₀ : f u₁₀ = q • f u₀₁ := by
    have h := hF' u₀₀
    rw [hf₀₀, map_zero, hF₀₀, map_add, map_smul, hqi, neg_smul] at h
    exact (neg_add_eq_zero.1 h).symm
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hf₀₁
  have hab0 : a + b * q = 0 := by
    have h := hE' u₀₁
    rw [hE₀₁, hf₀₀, ← hab, map_add, map_smul, map_smul, hE₀₁, hE₁₀, smul_smul, ← add_smul] at h
    exact (smul_eq_zero.1 h.symm).resolve_right h₀
  have h₀₁ : f u₀₁ = 0 := by
    have h := hf' u₀₁
    nth_rewrite 1 [← hab] at h
    rw [map_add, map_smul, map_smul, h₁₀, smul_smul, ← add_smul, hab0, zero_smul] at h
    exact h.symm
  refine LinearMap.ext_on hspan ?_
  rintro v (rfl | rfl | rfl | rfl)
  · exact hf₀₀
  · exact h₀₁
  · rw [h₁₀, h₀₁, smul_zero, LinearMap.zero_apply]
  · rw [← hF₀₁, hF', h₀₁, map_zero, LinearMap.zero_apply]

/-- Under the same assumptions on `E` and `F`, an idempotent operator `f` that commutes with them
and preserves the spans of `u₀₀` and of `u₀₁, u₁₀` is `0` or the identity. -/
theorem eq_zero_or_eq_one_of_idempotent {q : k} (hq : q ^ 2 = -1) {E F f : Module.End k V}
    (hE : Commute f E) (hF : Commute f F) (hf : IsIdempotentElem f) {u₀₀ u₀₁ u₁₀ u₁₁ : V}
    (hspan : Submodule.span k {u₀₀, u₀₁, u₁₀, u₁₁} = ⊤) (h₀ : u₀₀ ≠ 0) (hE₀₁ : E u₀₁ = u₀₀)
    (hE₁₀ : E u₁₀ = q • u₀₀) (hF₀₀ : F u₀₀ = q⁻¹ • u₀₁ + u₁₀) (hF₀₁ : F u₀₁ = u₁₁)
    (hf₀₁ : f u₀₁ ∈ Submodule.span k {u₀₁, u₁₀}) (hf₀₀ : f u₀₀ ∈ Submodule.span k {u₀₀}) :
    f = 0 ∨ f = 1 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hf₀₀
  have hcc : c * (c - 1) = 0 := by
    have h := LinearMap.congr_fun hf u₀₀
    rw [Module.End.mul_apply, ← hc, map_smul, ← hc, smul_smul] at h
    have h' : (c * (c - 1)) • u₀₀ = 0 := by rw [mul_sub, mul_one, sub_smul, h, sub_self]
    exact (smul_eq_zero.1 h').resolve_right h₀
  rcases mul_eq_zero.1 hcc with h | h
  · exact Or.inl (eq_zero_of_idempotent_of_apply_eq_zero hq hE hF hf hspan h₀ hE₀₁ hE₁₀ hF₀₀ hF₀₁
      hf₀₁ (by rw [← hc, h, zero_smul]))
  · refine Or.inr (sub_eq_zero.1 (eq_zero_of_idempotent_of_apply_eq_zero hq
      ((Commute.one_left E).sub_left hE) ((Commute.one_left F).sub_left hF) hf.one_sub hspan h₀ hE₀₁
      hE₁₀ hF₀₀ hF₀₁ (Submodule.sub_mem _ (Submodule.subset_span (by simp)) hf₀₁) ?_)).symm
    rw [LinearMap.sub_apply, Module.End.one_apply, ← hc, sub_eq_zero.1 h, one_smul, sub_self]

end Idempotent

section Square

open TensorProduct

variable {I : Type} [Unique I] (C : CartanDatum I) (hC : C.IsFiniteType) {k : Type u} [Field k]
  (ζ : kˣ)

/-- In rank one, over any field, the only idempotent endomorphisms of the tensor square of the
Weyl module of highest weight `1` are `0` and the identity when `ζ_i ^ 2 = -1`. -/
theorem eq_zero_or_eq_id_of_idempotent_tensorSquare (hq : ((ζ ^ C.d default : kˣ) : k) ^ 2 = -1) :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ hC
    ∀ e : rankOneWeyl C ζ 1 ⊗ rankOneWeyl C ζ 1 ⟶ rankOneWeyl C ζ 1 ⊗ rankOneWeyl C ζ 1,
      e ≫ e = e → e = 0 ∨ e = 𝟙 _ := by
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ hC
  intro e he
  let x : I → ℤ := fun _ => ((1 : ℕ) : ℤ)
  let τ := Hopf.tensorRep (WeylModule.action C k ζ x) (WeylModule.action C k ζ x)
  let u : ℕ → ℕ → WeylModule C k ζ x ⊗[k] WeylModule C k ζ x := fun a b =>
    weylVec C k ζ x a ⊗ₜ[k] weylVec C k ζ x b
  have hu : ∀ p : Fin 2 × Fin 2, u p.1 p.2 ∈
      RestrictedUq.weightSpace τ (fun _ => 2 - 2 * ((p.1 : ℕ) : ℤ) - 2 * ((p.2 : ℕ) : ℤ)) := by
    intro p
    have h := tmul_mem_weightSpace hC (weylVec_mem_weightSpace C k ζ x 1 rfl p.1)
      (weylVec_mem_weightSpace C k ζ x 1 rfl p.2)
    have e : ((fun _ => ((1 : ℕ) : ℤ) - 2 * ((p.1 : ℕ) : ℤ)) +
        fun _ => ((1 : ℕ) : ℤ) - 2 * ((p.2 : ℕ) : ℤ) : I → ℤ) =
        fun _ => 2 - 2 * ((p.1 : ℕ) : ℤ) - 2 * ((p.2 : ℕ) : ℤ) := by
      funext i
      rw [Pi.add_apply]
      push_cast
      ring
    rw [e] at h
    exact h
  have hspan : Submodule.span k (Set.range fun p : Fin 2 × Fin 2 => u p.1 p.2) = ⊤ :=
    span_weylTmul_natural C ζ x rfl
  have hE₀ : RestrictedUq.E (RootDatum.rootLattice C) k ζ default 1 • weylVec C k ζ x 0 = 0 := by
    rw [E_smul_weylVec C k ζ x 1 rfl, if_neg (by omega)]
  have hE₁ : RestrictedUq.E (RootDatum.rootLattice C) k ζ default 1 • weylVec C k ζ x 1 =
      weylVec C k ζ x 0 := by
    rw [E_smul_weylVec C k ζ x 1 rfl, if_pos le_rfl, add_sub_cancel_right, qBinomialInt_natCast,
      qBinomial_self, one_smul]
  have hF₀ : RestrictedUq.F (RootDatum.rootLattice C) k ζ default 1 • weylVec C k ζ x 0 =
      weylVec C k ζ x 1 := by
    rw [F_smul_weylVec, add_zero, qBinomial_self, one_smul]
  have hF₁ : RestrictedUq.F (RootDatum.rootLattice C) k ζ default 1 • weylVec C k ζ x 1 = 0 := by
    rw [F_smul_weylVec, weylVec_eq_zero C k ζ x 1 rfl (by omega), smul_zero]
  have hK₀ := K_root_pow_smul_weylVec C k ζ x 1 rfl 1 0
  have hK₀' := K_neg_root_pow_smul_weylVec C k ζ x 1 rfl 1 0
  have hz : ((1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) = 1 := rfl
  rw [pow_one, pow_one, hz, zpow_one] at hK₀ hK₀'
  have hE := RestrictedUq.comul_E_one_ofIsFiniteType (RootDatum.rootLattice C) hC k ζ default
  have hτE : ∀ v w, τ (RestrictedUq.E (RootDatum.rootLattice C) k ζ default 1) (v ⊗ₜ[k] w) =
      (RestrictedUq.E (RootDatum.rootLattice C) k ζ default 1 • v) ⊗ₜ[k]
        (RestrictedUq.K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root default) •
          w) + v ⊗ₜ[k] (RestrictedUq.E (RootDatum.rootLattice C) k ζ default 1 • w) := by
    intro v w
    rw [Hopf.tensorRep_of_comul_eq _ _ hE]
    rfl
  have hF := RestrictedUq.comul_F_one_ofIsFiniteType (RootDatum.rootLattice C) hC k ζ default
  have hτF : ∀ v w, τ (RestrictedUq.F (RootDatum.rootLattice C) k ζ default 1) (v ⊗ₜ[k] w) =
      (RestrictedUq.F (RootDatum.rootLattice C) k ζ default 1 • v) ⊗ₜ[k] w +
      (RestrictedUq.K (RootDatum.rootLattice C) k ζ (-(RootDatum.rootLattice C).root default) • v)
        ⊗ₜ[k] (RestrictedUq.F (RootDatum.rootLattice C) k ζ default 1 • w) := by
    intro v w
    rw [Hopf.tensorRep_apply, hF, map_add, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one]
    rfl
  have key : ∀ (y : I → ℤ) (p : Fin 2 × Fin 2),
      (fun _ => 2 - 2 * ((p.1 : ℕ) : ℤ) - 2 * ((p.2 : ℕ) : ℤ)) = y →
      e.1 (u p.1 p.2) ∈ Submodule.span k ((fun p : Fin 2 × Fin 2 => u p.1 p.2) ''
        {p | (fun _ => 2 - 2 * ((p.1 : ℕ) : ℤ) - 2 * ((p.2 : ℕ) : ℤ)) = y}) := by
    rintro _ p rfl
    exact RestrictedUq.weightSpace_le_span_image τ _ _ hu hspan _
      (RestrictedUq.map_weightSpace_le e.2 _ ⟨_, hu p, rfl⟩)
  refine (eq_zero_or_eq_one_of_idempotent hq
    (E := τ (RestrictedUq.E (RootDatum.rootLattice C) k ζ default 1))
    (F := τ (RestrictedUq.F (RootDatum.rootLattice C) k ζ default 1)) (f := e.1)
    (e.2 _) (e.2 _) (congrArg Subtype.val he) (u₀₀ := u 0 0) (u₀₁ := u 0 1) (u₁₀ := u 1 0)
    (u₁₁ := u 1 1) ?_ (weylTmul_zero_zero_ne_zero C ζ x rfl) ?_ ?_ ?_ ?_ ?_ ?_).imp
    Hopf.FDRep.hom_ext Hopf.FDRep.hom_ext
  · refine top_unique (hspan.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨⟨a, b⟩, rfl⟩
    fin_cases a <;> fin_cases b <;> simp
  · rw [hτE, hE₀, hE₁, TensorProduct.zero_tmul, zero_add]
  · rw [hτE, hE₀, hE₁, TensorProduct.tmul_zero, add_zero, hK₀, TensorProduct.tmul_smul]
  · rw [hτF, hF₀, hK₀', add_comm, ← TensorProduct.smul_tmul', Units.val_inv_eq_inv_val]
  · rw [hτF, hF₀, hF₁, TensorProduct.tmul_zero, add_zero]
  · refine Submodule.span_mono ?_ (key _ (0, 1) rfl)
    rintro _ ⟨⟨a, b⟩, hp, rfl⟩
    have h0 := congrFun hp default
    fin_cases a <;> fin_cases b <;> simp at h0 ⊢
  · refine Submodule.span_mono ?_ (key _ (0, 0) rfl)
    rintro _ ⟨⟨a, b⟩, hp, rfl⟩
    have h0 := congrFun hp default
    fin_cases a <;> fin_cases b <;> simp at h0 ⊢

end Square

end FurtherTheory.TiltingRibbon
