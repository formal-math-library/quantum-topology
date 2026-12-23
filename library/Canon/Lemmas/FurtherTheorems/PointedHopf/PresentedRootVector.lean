import Canon.Lemmas.FurtherTheorems.PointedHopf.PresentedForm
import Canon.Lemmas.FurtherTheorems.PointedHopf.RootPower

/-!
# Root vectors in the quantum group given by generators and relations

Unless the order is three at a double bond with a further neighbour, the De Concini–Kac form at a
root of unity has the presentation of the quantum group by generators and relations.  So Lusztig's
root vectors in the latter give the root vectors of `U(D, λ)`, too.

## Main statements

* `FurtherTheorems.PointedHopf.FiniteCartanDatum.lift_E_twist_eq_iff`: the two forms.
* `FurtherTheorems.PointedHopf.lift_eq_rootVector_of_lift_E_eq`: the root vectors of `U(D, λ)`.
-/

noncomputable section

open QuantumGroup QuantumGroup.Uq FreeAlgebra GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf

variable {θ : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k] {D : FiniteCartanDatum θ Γ k}
  [D.HasOddOrders] (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j →
    D.component m = D.component i → orderOf (D.χ i (D.g i)) ≠ 3)
  {w : List (Fin θ)} {r : Fin w.length} {x : FreeAlgebra k (Fin θ)}
include h3

/-- The twist of a homogeneous element has the value of Lusztig's root vector in the quantum group
given by generators and relations if it has this value in the De Concini–Kac form. -/
theorem FiniteCartanDatum.lift_E_twist_eq_iff (hx : x ∈ freePiece k (D.wordRoot w r)) {ζ : kˣ}
    (hodd : Odd (orderOf ζ))
    (hζ : ∀ i, D.component i = D.component (w.get r) → D.χ i (D.g i) = ζ ^ (2 * D.d i)) :
    lift k (Uq.E k ζ (RootDatum.rootLattice D.toCartanDatum)) (twist (D.cocycle ζ) x) =
        Uq.posRootVector k ζ D.toCartanDatum w r ↔
      toSpec D.toCartanDatum ζ (twist (D.cocycle ζ) x) =
        deConciniKacSpecialization.posRootVector k D.toCartanDatum ζ w r := by
  have hc := D.isCartanType h3
  let p := fun i => component D.toCartanDatum i = component D.toCartanDatum (w.get r)
  have hp : ∀ i j, p i → ¬p j → D.cartan i j = 0 := cartan_eq_zero_of_component
  have ho := hc.orderOf_eq_of_forall hodd fun j hj => hζ j (component_eq_component_iff.1 hj)
  obtain ⟨u, -, rfl⟩ := exists_incl_eq (p := p)
    (fun i hi => of_not_not fun h0 => hi (component_of_wordRoot_ne_zero h0)) hx
  rw [twist_incl, lift_E_incl_eq_posRootVector_iff hp ζ _ r rfl,
    lift_E_eq_posRootVector_iff (isFiniteType_restrictCartan D.toCartanDatum p D.isSemisimple.1)
      (Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨hodd.pos.ne', fun h1 =>
        D.ne_one (w.get r) (orderOf_eq_one_iff.1 (ho.symm.trans h1))⟩) hodd
      (fun j => ho ▸ hc.coprime_d j.2.symm)
      (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf ζ))
      fun h3 a b hab m hma hmb => hc.isolated a b ((hc.orderOf_eq a.2).trans (ho.symm.trans h3)) hab
        m (Subtype.coe_injective.ne hma) (Subtype.coe_injective.ne hmb),
    ← toSpec_incl_eq_posRootVector_iff hp ζ _ r rfl]

/-- **Lusztig's root vectors in the quantum group given by generators and relations** give the root
vectors of `U(D, λ)`. -/
theorem lift_eq_rootVector_of_lift_E_eq [IsAlgClosed k] [CharZero k] (lam : D.LinkingParameters)
    (hw : D.IsLongestWord w) (hx : x ∈ freePiece k (D.wordRoot w r)) {ζ : kˣ}
    (hodd : Odd (orderOf ζ))
    (hζ : ∀ i, D.component i = D.component (w.get r) → D.χ i (D.g i) = ζ ^ (2 * D.d i))
    (e : lift k (Uq.E k ζ (RootDatum.rootLattice D.toCartanDatum)) (twist (D.cocycle ζ) x) =
      Uq.posRootVector k ζ D.toCartanDatum w r) :
    lift k (LinkedHopfAlgebra.x lam) x = rootVector h3 lam hw r :=
  FiniteCartanDatum.IsRootVector.lift_eq_rootVector h3 lam hw ⟨hx, ζ, hodd, hζ,
    (D.isOddCartanType.eq_posRootVector_iff hw r hodd hζ).1
      ((D.lift_E_twist_eq_iff h3 hx hodd hζ).1 e)⟩

end FurtherTheorems.PointedHopf
