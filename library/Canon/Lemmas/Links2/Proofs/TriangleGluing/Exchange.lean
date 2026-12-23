/-
The coordinate change of a diagonal exchange in the two parts of the library.
-/
import Canon.Lemmas.Links2.Proofs.TriangleGluing.Basic
import Canon.Lemmas.Links2.Proofs.TriangleGluing.Surface
import Canon.Lemmas.QuantumTorus.DilogRatioProduct
import Canon.Lemmas.Skein.BalancedFraction
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.FlipMap
import Canon.QuantumTrace.ExchangeChange

/-!
# The coordinate change of a diagonal exchange

A diagonal exchange of an ideal triangulation changes the coordinates of the Chekhov–Fock algebra.
The proofs write this change as the map `Canon.TriangleGluing.exchangeHom` between the skew fields
of the algebras with a parameter `q`.  The official coordinate change
`Skein.IsDiagonalExchangeCoordinateChange` lives on the square root fraction algebras with a
parameter `ω`, which contain the skew fields with parameter `q = ω ^ 4`: the generator of an edge is
the square of the generator there.  On them the two changes are the same map.

## Main definitions

* `Published2.Links.TriangleGluing.squareFraction`: the skew field with parameter `ω ^ 4` as a part
  of the square root fraction algebra with parameter `ω`.

## Main statements

* `Published2.Links.TriangleGluing.isDiagonalExchangeCoordinateChange_apply`: the coordinate changes
  agree.
-/

noncomputable section

open Canon Canon.BasedQuantumTorus
open Canon.TriangleGluing (exchangeShift)

namespace Published2.Links.TriangleGluing

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The products of binomials in the mutations of the proofs are the official factors of the
coordinate change of Hiatt, with the degree of opposite sign. -/
theorem map_mutationProd_eq_flipFactor {ι : Type*} [Fintype ι] {u : Rˣ} {L : Matrix ι ι ℤ}
    {D : Type*} [DivisionRing D] [Algebra R D] (f : FractionRing u L →ₐ[R] D) {v : ι → ℤ}
    (hv : v ≠ 0) (n : ℤ) :
    f (mutationProd u L v n) =
      Skein.ChekhovFock.flipFactor u (f (toFractionRing u L (monomial u L v))) (-n) := by
  rw [Skein.ChekhovFock.flipFactor, ← Skein.dilogRatio_eq_prod]
  have key : ∀ m, f (toFractionRing u L (mutationFactor u L v m)) =
      Skein.dilogFactor u (f (toFractionRing u L (monomial u L v))) (-(m + 1)) := fun m => by
    rw [mutationFactor, map_add, map_add, map_one, map_one, map_smul, map_smul, Skein.dilogFactor,
      show 2 * -(m + 1) + 1 = -(2 * m + 1) by ring]
  have hx : ∀ a, Skein.dilogFactor u (f (toFractionRing u L (monomial u L v))) a ≠ 0 := fun a => by
    have := key (-(a + 1))
    rw [show -(-(a + 1) + 1) = a by ring] at this
    rw [← this, map_ne_zero]
    exact toFractionRing_ne_zero u L (mutationFactor_ne_zero u L v hv _)
  have step : ∀ m, f (mutationProd u L v (m + 1)) * Skein.dilogFactor u
      (f (toFractionRing u L (monomial u L v))) (-(m + 1)) = f (mutationProd u L v m) := fun m => by
    rw [mutationProd_add_one u L v hv, map_mul, map_inv₀, key, inv_mul_cancel_right₀ (hx _)]
  have step' : ∀ m, Skein.dilogRatio u (f (toFractionRing u L (monomial u L v))) (-m) =
      Skein.dilogRatio u (f (toFractionRing u L (monomial u L v))) (-(m + 1)) *
        Skein.dilogFactor u (f (toFractionRing u L (monomial u L v))) (-(m + 1)) := fun m => by
    rw [← Skein.dilogRatio_add_one hx, show -(m + 1) + 1 = -m by ring]
  induction n using Int.induction_on with
  | zero => simp [Skein.dilogRatio_zero]
  | succ k ih =>
    refine mul_right_cancel₀ (hx (-((k : ℤ) + 1))) ?_
    rw [step, ih, step']
  | pred k ih =>
    have h := step (-(k : ℤ) - 1)
    have h' := step' (-(k : ℤ) - 1)
    rw [sub_add_cancel] at h h'
    rw [← h, ih, h']

variable {E F : Type*} [Fintype E] [Fintype F] (G : Canon.TriangleGluing E F) (ω : Rˣ)

/-- The Chekhov–Fock algebra of a gluing with parameter `ω ^ 4` as a part of the official skew
field with parameter `ω`: monomials go to their squares. -/
def squareHom : G.ChekhovFockAlgebra (ω ^ 4) →ₐ[R]
    Skein.QuantumTorus.FractionField R ω (Surface.edgeForm G.side) :=
  (Skein.QuantumTorus.toFractionField ω (Surface.edgeForm G.side)).comp
    ((Skein.ChekhovFock.squareHom ω G.side).comp (chekhovFockEquiv G (ω ^ 4)).toAlgHom)

/-- Taking monomials to their squares is injective. -/
theorem squareHom_injective : Function.Injective (squareHom G ω) :=
  Skein.QuantumTorus.toFractionField_injective.comp
    ((Skein.ChekhovFock.squareHom_injective ω G.side).comp (chekhovFockEquiv G (ω ^ 4)).injective)

/-- The skew field of the Chekhov–Fock algebra of a gluing with parameter `ω ^ 4` as a part of the
official square root fraction algebra with parameter `ω`: the generator of an edge goes to the
square of the official generator of this edge. -/
def squareFraction :
    G.ChekhovFockField (ω ^ 4) →ₐ[R] Skein.ChekhovFock.balancedFraction ω G.side :=
  AlgHom.codRestrict (liftFraction (squareHom G ω) (squareHom_injective G ω)) _ fun x => by
    obtain ⟨r, s, -, rfl⟩ := exists_inv_mul_eq _ _ x
    rw [map_mul, map_inv₀, liftFraction_toFractionRing, liftFraction_toFractionRing]
    have h : ∀ y, squareHom G ω y ∈ Skein.ChekhovFock.balancedFraction ω G.side := fun y =>
      Skein.ChekhovFock.toFractionField_mem_balancedFraction ω G.side
        (Skein.ChekhovFock.squareHom_mem_balanced ω G.side _)
    exact mul_mem (Skein.ChekhovFock.inv_mem_balancedFraction ω G.side (h s)) (h r)

/-- The embedding into the square root fraction algebra takes a monomial to its square. -/
theorem coe_squareFraction_monomial (a : E → ℤ) :
    (squareFraction G ω (toFractionRing (ω ^ 4) _ (monomial (ω ^ 4) _ a)) :
      Skein.QuantumTorus.FractionField R ω (Surface.edgeForm G.side)) =
      Skein.QuantumTorus.toFractionField ω (Surface.edgeForm G.side)
        (Skein.ChekhovFock.monomial ω G.side (2 • a)) := by
  refine (liftFraction_toFractionRing _ _ _).trans
    (congrArg (Skein.QuantumTorus.toFractionField ω (Surface.edgeForm G.side)) ?_)
  exact (congrArg (Skein.ChekhovFock.squareHom ω G.side)
    (chekhovFockEquiv_monomial G (ω ^ 4) a)).trans (Skein.ChekhovFock.squareHom_monomial ω G.side a)

variable {G ω} [DecidableEq E] [DecidableEq F] {G' : Canon.TriangleGluing E F} {f₁ f₂ : F}
  {k₁ k₂ : Fin 3}
  {θ : Skein.ChekhovFock.balancedFraction ω G'.side ≃ₐ[R]
    Skein.ChekhovFock.balancedFraction ω G.side}

/-- The coordinate change of Hiatt restricts to the exchange map of the proofs as soon as the latter
is defined. -/
theorem hiattFlip_apply (h : Skein.ChekhovFock.IsHiattFlip ω G.side G'.side f₁ k₁ f₂ k₂ θ)
    (hsq : G.IsSquare (G.side f₁ k₁) (G.side f₂ (k₂ + 1)) (G.side f₁ (k₁ + 2))
      (G.side f₁ (k₁ + 1)) (G.side f₂ (k₂ + 2)))
    (hk : G.side f₁ (k₁ + 2) ≠ G.side f₁ k₁) (hm : G.side f₂ (k₂ + 2) ≠ G.side f₁ k₁)
    (hσ : ∀ a b, G'.skewAdjacency a b = G.skewAdjacency a b +
      exchangeShift (G.side f₁ k₁) (G.side f₁ (k₁ + 2)) (G.side f₂ (k₂ + 2)) a *
        G.skewAdjacency (G.side f₁ k₁) b -
      exchangeShift (G.side f₁ k₁) (G.side f₁ (k₁ + 2)) (G.side f₂ (k₂ + 2)) b *
        G.skewAdjacency (G.side f₁ k₁) a)
    (x : G'.ChekhovFockField (ω ^ 4)) :
    θ (squareFraction G' ω x) =
      squareFraction G ω (G.exchangeHom (ω ^ 4) G' (Equiv.refl E) hk hm hσ x) := by
  obtain ⟨-, -, -, hθ⟩ := h
  refine Subtype.ext (AlgHom.congr_fun (fractionAlgHom_ext_gen
    (f := (Subalgebra.val _).comp (θ.toAlgHom.comp (squareFraction G' ω)))
    (g := (Subalgebra.val _).comp ((squareFraction G ω).comp
      (G.exchangeHom (ω ^ 4) G' (Equiv.refl E) hk hm hσ))) fun e => ?_) x)
  refine (hθ (2 • Pi.single e 1) (Skein.ChekhovFock.two_nsmul_mem_balancedExponents _ _) _
    (coe_squareFraction_monomial G' ω _)).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => ((squareFraction G ω z :
    Skein.ChekhovFock.balancedFraction ω G.side) :
      Skein.QuantumTorus.FractionField R ω (Surface.edgeForm G.side)))
        (G.exchangeHom_fractionGen (ω ^ 4) G' (Equiv.refl E) hk hm hσ e)).symm
  have hf := map_mutationProd_eq_flipFactor ((Subalgebra.val _).comp (squareFraction G ω))
    (Pi.single_ne_zero_iff.2 one_ne_zero : (Pi.single (G.side f₁ k₁) 1 : E → ℤ) ≠ 0)
    (G.skewAdjacency (G.side f₁ k₁) e)
  simp only [AlgHom.comp_apply, Subalgebra.coe_val, coe_squareFraction_monomial] at hf
  rw [map_mul, Subalgebra.coe_mul, hf, coe_squareFraction_monomial,
    Canon.TriangleGluing.skewAdjacency_row_of_square hsq]
  have hs : ∀ a : E, (2 • Pi.single e 1 : E → ℤ) a = 2 * if a = e then 1 else 0 := fun a => by
    rw [Pi.smul_apply, Pi.single_apply, nsmul_eq_mul, Nat.cast_ofNat]
  congr 2
  · simp only [hs]
    omega
  · congr 1
    funext a
    simp only [Function.update_apply, hs, Pi.smul_apply, Pi.add_apply, Pi.single_apply,
      exchangeShift, nsmul_eq_mul, Nat.cast_ofNat]
    split_ifs <;> simp_all

variable {S : Type*} [TopologicalSpace S] {T T' : Surface.IdealTriangulation S F E} {w : ℂˣ}

/-- **The coordinate changes agree**: let the ideal triangulation `T'` be the diagonal exchange of
`T` at the common side `i` of two different faces, whose other sides are `l`, `k` and `j`, `m`
anticlockwise after `i`.  Then the exchange map of the proofs for `i`, `k`, `m` is defined on the
gluing data of `T'` and `T`, and the official coordinate change with parameter `w` restricts to it
on the skew fields with parameter `w ^ 4`. -/
theorem isDiagonalExchangeCoordinateChange_apply
    {η : Skein.ChekhovFock.balancedFraction w T'.side ≃ₐ[ℂ]
      Skein.ChekhovFock.balancedFraction w T.side}
    (h : Skein.IsDiagonalExchangeCoordinateChange w T T' f₁ k₁ f₂ k₂ η) :
    ∃ (hk : T.side f₁ (k₁ + 2) ≠ T.side f₁ k₁) (hm : T.side f₂ (k₂ + 2) ≠ T.side f₁ k₁)
      (hσ : ∀ a b, (ofSurface T').skewAdjacency a b = (ofSurface T).skewAdjacency a b +
        exchangeShift (T.side f₁ k₁) (T.side f₁ (k₁ + 2)) (T.side f₂ (k₂ + 2)) a *
          (ofSurface T).skewAdjacency (T.side f₁ k₁) b -
        exchangeShift (T.side f₁ k₁) (T.side f₁ (k₁ + 2)) (T.side f₂ (k₂ + 2)) b *
          (ofSurface T).skewAdjacency (T.side f₁ k₁) a),
      ∀ x : (ofSurface T').ChekhovFockField (w ^ 4), η (squareFraction (ofSurface T') w x) =
        squareFraction (ofSurface T) w
          ((ofSurface T).exchangeHom (w ^ 4) (ofSurface T') (Equiv.refl E) hk hm hσ x) := by
  obtain ⟨-, hθ⟩ := h
  obtain ⟨hne, h₁₂, hside, -⟩ := id hθ
  have r₁ := isRotation_from (T.side f₁) k₁
  have r₂ := isRotation_from (T.side f₂) k₂
  rw [← h₁₂] at r₂
  have hflip : (ofSurface T).IsFlip (ofSurface T') (T.side f₁ k₁) :=
    isFlip_iff.2 ⟨f₁, k₁, f₂, k₂, Equiv.refl F, hne, rfl, h₁₂.symm, fun f => ⟨0, fun n => by
      rw [add_zero, show (ofSurface T).side = T.side from rfl, ← hside]; rfl⟩⟩
  obtain ⟨π, r₁', r₂', hf⟩ := hflip.exists_faces hne r₁ r₂
  have hsq : (ofSurface T).IsSquare (T.side f₁ k₁) _ _ _ _ := ⟨f₁, f₂, hne, r₁, r₂⟩
  have hs := Canon.TriangleGluing.side_ne_of_square hsq
  exact ⟨hs.2.1, hs.2.2.2,
    Canon.TriangleGluing.skewAdjacency_of_exchange _ π hne r₁ r₂ r₁' r₂' hf,
    hiattFlip_apply (G := ofSurface T) (G' := ofSurface T') hθ hsq _ _ _⟩

end Published2.Links.TriangleGluing

end
