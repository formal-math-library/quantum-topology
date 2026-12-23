/-
The isomorphism of the fractions of the balanced algebras of a diagonal exchange.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.FlipIsomorphism
import Canon.Lemmas.FurtherTheorems.SLnNaturality.GlueInvariant
import Canon.Lemmas.FurtherTheorems.SLnQuantumTrace.BalancedExponents

/-!
# Balanced fractions under a diagonal exchange

A diagonal exchange of a triangulated surface induces an isomorphism of the division algebras of
fractions of the two balanced Fock–Goncharov algebras.  It identifies the values of the arcs of the
square and of the other faces.

## Main results

* `FurtherTheorems.SLnNaturality.exists_balancedFraction_algEquiv`: the isomorphism.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Skein SLnTriangle Surface SLnQuantumTrace DiagonalExchange

variable {n : ℕ} {S : Type*} [TopologicalSpace S] {F E : Type*}
  {lam lam' : IdealTriangulation S F E}

/-- The balanced exponents of a surface, read on its faces. -/
theorem mem_range_balanced {x : F × SmallVertex n → ℤ} :
    x ∈ ((faceExponent n lam).comp (SLnQuantumTrace.balancedExponents lam n).subtype).range ↔
      IsGlueInvariant lam x ∧ ∀ f, (fun b => x (f, b)) ∈ SLnTriangle.balancedExponents n := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨isGlueInvariant_faceExponent a.1, mem_balancedExponents.1 a.2⟩
  · rintro ⟨hx, hb⟩
    obtain ⟨a, rfl⟩ := exists_faceExponent_eq lam hx
    exact ⟨⟨a, mem_balancedExponents.2 hb⟩, rfl⟩

variable {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- The balanced exponents of a surface agree along an inner edge. -/
theorem faceExponent_mem_squareLattice (hf : f₁ ≠ f₂) (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (a : SLnQuantumTrace.balancedExponents lam n) :
    faceExponent n lam a ∈ squareLattice n f₁ f₂ k₁ k₂ :=
  ⟨mem_balancedExponents.1 a.2 f₁, mem_balancedExponents.1 a.2 f₂, fun b c =>
    isGlueInvariant_faceExponent a.1 f₁ f₂ k₁ k₂ b c (fun e => hf (congrArg Prod.fst e)) hd⟩

variable [Fintype F] {R : Type*} [CommRing R]

/-- The torus of a lattice of exponents of a surface in the torus of the faces. -/
theorem toFaceTorus_latticeEquiv (w : Rˣ) {L : AddSubgroup (lam.smallVertices n → ℤ)}
    (h : ∀ a b, faceForm n F ((faceExponent n lam).comp L.subtype a)
      ((faceExponent n lam).comp L.subtype b) = ((lam.nForm n).compl₂ L.subtype).comp L.subtype a b)
    (x : QuantumTorus R w (((lam.nForm n).compl₂ L.subtype).comp L.subtype)) :
    toFaceTorus n lam w (QuantumTorus.latticeEquiv w (lam.nForm n) L x).1 =
      QuantumTorus.map ((faceExponent n lam).comp L.subtype) h x := by
  have e : ((toFaceTorus n lam w).comp (Subalgebra.val _)).comp
      (QuantumTorus.latticeEquiv (R := R) w (lam.nForm n) L).toAlgHom =
      QuantumTorus.map ((faceExponent n lam).comp L.subtype) h :=
    QuantumTorus.algHom_ext fun a => by
      rw [QuantumTorus.map_e]
      exact (congrArg _ (QuantumTorus.coe_latticeEquiv_e L a)).trans (toFaceTorus_e lam w a.1)
  exact DFunLike.congr_fun e x

variable [IsDomain R] [DecidableEq F]

/-- **The isomorphism of the balanced fractions of a diagonal exchange.** -/
theorem exists_balancedFraction_algEquiv (w : Rˣ) (hn : 2 ≤ n) (hf : f₁ ≠ f₂)
    (hd : lam.side f₁ k₁ = lam.side f₂ k₂) (h : ∀ p : F × Fin 3, lam'.side p.1 p.2 =
      lam.side (perm f₁ k₁ f₂ k₂ p).1 (perm f₁ k₁ f₂ k₂ p).2) :
    ∃ Ψ : BalancedFraction w lam' n ≃ₐ[R] BalancedFraction w lam n,
      ∀ (x : balanced w lam' n) (y : balanced w lam n),
        (toFaceTorus n lam' w x.1, toFaceTorus n lam w y.1) ∈
          Algebra.adjoin R (flipPairs n w f₁ f₂ k₁ k₂) →
        Ψ (OreLocalization.numeratorRingHom x) = OreLocalization.numeratorRingHom y := by
  have hd' : lam'.side f₁ k₁ = lam'.side f₂ k₂ := by
    rw [h (f₁, k₁), h (f₂, k₂), (perm_diagonal hf k₁ k₂).1, (perm_diagonal hf k₁ k₂).2]
    exact hd
  obtain ⟨Ψ, hΨ⟩ := exists_algEquiv_of_mem_iff (R := R) w k₁ k₂ hn hf
    (j' := (faceExponent n lam').comp (SLnQuantumTrace.balancedExponents lam' n).subtype)
    ((faceExponent_injective lam').comp Subtype.val_injective)
    (ω' := ((lam'.nForm n).compl₂ (AddSubgroup.subtype _)).comp (AddSubgroup.subtype _))
    (fun _ _ => rfl) (faceExponent_mem_squareLattice hf hd')
    (j := (faceExponent n lam).comp (SLnQuantumTrace.balancedExponents lam n).subtype)
    ((faceExponent_injective lam).comp Subtype.val_injective)
    (ω := ((lam.nForm n).compl₂ (AddSubgroup.subtype _)).comp (AddSubgroup.subtype _))
    (fun _ _ => rfl) (faceExponent_mem_squareLattice hf hd) fun x hx y hy hxy => by
      rw [mem_range_balanced, mem_range_balanced, isGlueInvariant_iff_of_rotate hf hd h hx hy hxy]
      refine and_congr_right fun _ => forall_congr' fun f => ?_
      by_cases hf : f = f₁ ∨ f = f₂
      · obtain rfl | rfl := hf
        exacts [iff_of_true hx.1 hy.1, iff_of_true hx.2.1 hy.2.1]
      · have e : ∀ b, x (f, b) = y (f, b) := fun b =>
          (if_neg hf).symm.trans ((congrFun (congrArg Prod.snd hxy) (f, b)).trans (if_neg hf))
        simp only [e]
  let e' : QuantumTorus R w _ ≃ₐ[R] balanced w lam' n := QuantumTorus.latticeEquiv w (lam'.nForm n)
    (SLnQuantumTrace.balancedExponents lam' n)
  let e : QuantumTorus R w _ ≃ₐ[R] balanced w lam n := QuantumTorus.latticeEquiv w (lam.nForm n)
    (SLnQuantumTrace.balancedExponents lam n)
  refine ⟨(OreLocalization.congrAlgEquiv e').symm.trans (Ψ.trans (OreLocalization.congrAlgEquiv e)),
    fun x y hxy => ?_⟩
  obtain ⟨x, rfl⟩ := e'.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  have h1 := hΨ x y ((congrArg (· ∈ Algebra.adjoin R (flipPairs n w f₁ f₂ k₁ k₂)) (congrArg₂ Prod.mk
    (toFaceTorus_latticeEquiv w (fun _ _ => rfl) x)
    (toFaceTorus_latticeEquiv w (fun _ _ => rfl) y))).mp hxy)
  have h2 : (OreLocalization.congrAlgEquiv e').symm (OreLocalization.numeratorRingHom (e' x)) =
      QuantumTorus.toFractionField w _ x :=
    (AlgEquiv.symm_apply_eq _).2 (OreLocalization.congrAlgEquiv_numeratorHom e' x).symm
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, h2, h1]
  exact OreLocalization.congrAlgEquiv_numeratorHom e y

end FurtherTheorems.SLnNaturality
