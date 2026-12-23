import Canon.Lemmas.FurtherTheorems.PointedHopf.ValueIdeal

/-!
# The monomials in the root vectors of `U(D, λ)`

The root vectors of `U(D, λ)`, in a suitable order of the positive roots, give a basis of ordered
monomials over the group.  As the powers `x_β ^ N_β` commute with the root vectors up to scalars,
the monomials with exponents below `N_β` are a basis over the algebra that these powers and the
group generate.

## Main statements

* `FurtherTheorems.PointedHopf.exists_monomialBasis`: the basis of ordered monomials.
* `FurtherTheorems.PointedHopf.exists_splitBasis`: the basis over the powers.
-/

noncomputable section

open FreeAlgebra GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf

section Split

variable {k E σ : Type*} [Field k] [Ring E] [Algebra k E] {v : σ → E} {N : σ → ℕ}

/-- An element that commutes with others up to scalars commutes so with ordered products of their
powers. -/
theorem exists_mul_prod_map_pow {z : E} (h : ∀ s, ∃ c : kˣ, z * v s = (c : k) • (v s * z))
    (α : σ → ℕ) (q : ℕ) (L : List σ) : ∃ c : kˣ, z ^ q * (L.map fun r => v r ^ α r).prod =
      (c : k) • ((L.map fun r => v r ^ α r).prod * z ^ q) := by
  have h1 : ∀ s (n : ℕ), ∃ c : kˣ, z * v s ^ n = (c : k) • (v s ^ n * z) := fun s n => by
    obtain ⟨c, hc⟩ := h s
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      exact ⟨b * c, by rw [pow_succ, ← mul_assoc, hb, smul_mul_assoc, mul_assoc, hc,
        mul_smul_comm, smul_smul, Units.val_mul, mul_assoc]⟩
  have h2 : ∃ c : kˣ, z * (L.map fun r => v r ^ α r).prod =
      (c : k) • ((L.map fun r => v r ^ α r).prod * z) := by
    induction L with
    | nil => exact ⟨1, by simp⟩
    | cons r L ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := h1 r (α r)
      exact ⟨c * b, by rw [List.map_cons, List.prod_cons, ← mul_assoc, hc, smul_mul_assoc,
        mul_assoc, hb, mul_smul_comm, smul_smul, Units.val_mul, mul_assoc]⟩
  obtain ⟨c, hc⟩ := h2
  exact ⟨c ^ q, by rw [exists_pow_mul hc, Units.val_pow_eq_pow_val]⟩

/-- An ordered monomial is a multiple of the one with the remainders of the exponents times one in
powers that commute with the factors up to scalars. -/
theorem exists_prod_map_pow_eq
    (h : ∀ r s, ∃ c : kˣ, v r ^ N r * v s = (c : k) • (v s * v r ^ N r)) (α : σ → ℕ)
    (L : List σ) : ∃ c : kˣ, (L.map fun r => v r ^ α r).prod = (c : k) •
      ((L.map fun r => v r ^ (α r % N r)).prod *
        (L.map fun r => (v r ^ N r) ^ (α r / N r)).prod) := by
  induction L with
  | nil => exact ⟨1, by simp⟩
  | cons r L ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := exists_mul_prod_map_pow (h r) (fun r => α r % N r) (α r / N r) L
    refine ⟨b * c, ?_⟩
    have e : v r ^ α r = v r ^ (α r % N r) * (v r ^ N r) ^ (α r / N r) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    simp only [List.map_cons, List.prod_cons]
    rw [e, hb, mul_smul_comm, mul_assoc, ← mul_assoc ((v r ^ N r) ^ (α r / N r)), hc,
      smul_mul_assoc, mul_smul_comm, smul_smul, Units.val_mul]
    simp only [mul_assoc]

/-- An ordered monomial in multiples of elements. -/
theorem prod_map_smul_pow (c : σ → kˣ) (v : σ → E) (α : σ → ℕ) (L : List σ) :
    (L.map fun r => ((c r : k) • v r) ^ α r).prod =
      (((L.map fun r => c r ^ α r).prod : kˣ) : k) • (L.map fun r => v r ^ α r).prod := by
  induction L with
  | nil => simp
  | cons r L ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, smul_pow, smul_mul_smul_comm, Units.val_mul, Units.val_pow_eq_pow_val]

end Split

variable {θ : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k] {D : FiniteCartanDatum θ Γ k}
  [IsAlgClosed k] [CharZero k] [D.HasOddOrders]
  (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
    orderOf (D.χ i (D.g i)) ≠ 3)
  (lam : D.LinkingParameters) {w : List (Fin θ)} (hw : D.IsLongestWord w)
include h3

/-- The root vectors are those of the positive components, up to nonzero scalars. -/
theorem exists_rootVector_eq (r : Fin w.length) : ∃ c : kˣ, rootVector h3 lam hw r =
    (c : k) • lift k (LinkedHopfAlgebra.x lam)
      ((componentsOf (D.isCartanType h3) hw).rootVec (positionEquiv h3 hw r)) := by
  obtain ⟨c, hc⟩ := FiniteCartanDatum.IsRootVector.exists_eq_smul h3 hw lam r
  exact ⟨c, hc _ (D.exists_isRootVector r h3 hw).choose_spec⟩

/-- The powers of the root vectors commute with polynomials in the generators up to scalings. -/
theorem rootPower_mul_lift (r : Fin w.length) (u : FreeAlgebra k (Fin θ)) :
    rootPower h3 lam hw r * lift k (LinkedHopfAlgebra.x lam) u = lift k (LinkedHopfAlgebra.x lam)
      (scaleHom (fun i => (D.χ i (D.powerGroup w r) : k)) u) * rootPower h3 lam hw r := by
  obtain ⟨c, hc⟩ := exists_rootPower_eq h3 lam hw r
  rw [hc, smul_mul_assoc, mul_smul_comm, PositiveComponents.rootPower_mul_lift
    (LinkedHopfAlgebra.isRealisation (D.isCartanType h3) hw lam), powerGroup_eq h3 hw]
  rfl

/-- The powers of the root vectors commute with the root vectors up to scalars. -/
theorem exists_rootPower_mul_rootVector (r s : Fin w.length) : ∃ c : kˣ,
    rootPower h3 lam hw r * rootVector h3 lam hw s =
      (c : k) • (rootVector h3 lam hw s * rootPower h3 lam hw r) := by
  let C := componentsOf (D.isCartanType h3) hw
  obtain ⟨c, hc⟩ := exists_rootVector_eq h3 lam hw s
  have h := C.scaleHom_incl_of_mem (fun i => (D.χ i (D.powerGroup w r) : k))
    ((C.part (positionEquiv h3 hw s).1).rootVector_mem (positionEquiv h3 hw s).2)
  refine ⟨∏ i, D.χ i (D.powerGroup w r) ^ C.rootDeg (positionEquiv h3 hw s) i, ?_⟩
  rw [hc, mul_smul_comm, rootPower_mul_lift h3, smul_mul_assoc, smul_comm]
  refine congrArg ((c : k) • ·) ((congrArg (fun u => lift k _ u * _) h).trans ?_)
  rw [map_smul, smul_mul_assoc, Units.coe_prod]
  simp only [Units.val_pow_eq_pow_val]
  rfl

/-- **The basis of `U(D, λ)`.**  In a suitable order of the positive roots the ordered monomials in
the root vectors, times the elements of the group, are a basis. -/
theorem exists_monomialBasis : ∃ L : List (Fin w.length), L.Nodup ∧ (∀ r, r ∈ L) ∧
    ∃ b : Module.Basis ((Fin w.length → ℕ) × Γ) k (LinkedHopfAlgebra lam), ∀ p, b p =
      (L.map fun r => rootVector h3 lam hw r ^ p.1 r).prod * LinkedHopfAlgebra.group lam p.2 := by
  let C := componentsOf (D.isCartanType h3) hw
  let σ := positionEquiv h3 hw
  have hx := LinkedHopfAlgebra.isRealisation (D.isCartanType h3) hw lam
  let P := C.componentBases lam.sorted lam.sorted_linked
  obtain ⟨L, hL, hmem, h⟩ := PositiveComponents.exists_lift_word_eq (C := C) (lam := lam.sorted)
    (hlam := lam.sorted_linked) (LinkedHopfAlgebra.x lam) le_rfl
  choose c hc using exists_rootVector_eq h3 lam hw
  let e : P.ExpBelow C.bound × Γ ≃ (Fin w.length → ℕ) × Γ :=
    ((Equiv.subtypeUnivEquiv fun _ r hr => absurd r.1.2 hr.not_gt).trans
      (σ.symm.arrowCongr (.refl ℕ))).prodCongr (.refl Γ)
  let b := ((P.linkedBasis C.bound).map (LinearEquiv.ofBijective hx.toHom.toLinearMap
    (LinkedHopfAlgebra.toHom_bijective (D.isCartanType h3) hw lam))).reindex e
  refine ⟨L.map σ.symm, hL.map σ.symm.injective, fun r => List.mem_map.2
    ⟨σ r, (hmem _).2 (σ r).1.2, σ.symm_apply_apply r⟩,
    b.unitsSMul fun p => ((L.map σ.symm).map fun r => c r ^ p.1 r).prod, fun p => ?_⟩
  have e1 : b p = lift k (LinkedHopfAlgebra.x lam) (P.word C.bound (e.symm p).1) *
      LinkedHopfAlgebra.group lam p.2 := by
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    refine (congrArg hx.toHom (P.linkedBasis_apply _ _)).trans ?_
    rw [map_mul, hx.toHom_lift_gen, hx.toHom_group]
    rfl
  have e2 : (L.map fun s => lift k (LinkedHopfAlgebra.x lam) (C.rootVec s) ^
      ((e.symm p).1 : C.Position → ℕ) s).prod = ((L.map σ.symm).map fun r =>
        lift k (LinkedHopfAlgebra.x lam) (C.rootVec (σ r)) ^ p.1 r).prod := by
    rw [List.map_map]
    refine congrArg (fun y => (L.map y).prod) (funext fun s => ?_)
    simp [e]
  simp only [hc]
  rw [prod_map_smul_pow, Module.Basis.unitsSMul_apply, e1, h, e2, smul_mul_assoc, Units.smul_def]

omit [IsAlgClosed k] [CharZero k] h3 in
/-- The orders are positive. -/
theorem rootOrder_pos (w : List (Fin θ)) (r : Fin w.length) : 0 < D.rootOrder w r :=
  (FiniteCartanDatum.HasOddOrders.odd _).pos

/-- The exponents as remainders and quotients by the orders. -/
def splitExponents {σ : Type*} {N : σ → ℕ} (hN : ∀ r, 0 < N r) :
    ((r : σ) → Fin (N r)) × (σ → ℕ) ≃ (σ → ℕ) where
  toFun p r := p.1 r + N r * p.2 r
  invFun α := (fun r => ⟨α r % N r, Nat.mod_lt _ (hN r)⟩, fun r => α r / N r)
  left_inv p := Prod.ext (funext fun r => Fin.ext (by simp [Nat.mod_eq_of_lt (p.1 r).2]))
    (funext fun r => by simp [Nat.add_mul_div_left _ _ (hN r), Nat.div_eq_of_lt (p.1 r).2])
  right_inv α := funext fun r => Nat.mod_add_div _ _

/-- **The basis of `U(D, λ)` over the powers of the root vectors.**  The ordered monomials in the
root vectors with exponents below the orders `N_β`, times the ordered monomials in the powers
`x_β ^ N_β` and the elements of the group, are a basis. -/
theorem exists_splitBasis : ∃ L : List (Fin w.length), L.Nodup ∧ (∀ r, r ∈ L) ∧
    ∃ b : Module.Basis (((r : Fin w.length) → Fin (D.rootOrder w r)) × (Fin w.length → ℕ) × Γ) k
      (LinkedHopfAlgebra lam), ∀ p, b p =
        (L.map fun r => rootVector h3 lam hw r ^ (p.1 r : ℕ)).prod *
          skewMonomial (LinkedHopfAlgebra.group lam) (rootPower h3 lam hw) p.2 := by
  obtain ⟨L, hL, hmem, b, hb⟩ := exists_monomialBasis h3 lam hw
  have hperm : L.Perm (List.finRange w.length) :=
    (List.perm_ext_iff_of_nodup hL (List.nodup_finRange _)).2 fun r => by simp [hmem]
  have hN := rootOrder_pos (D := D) w
  let e := ((Equiv.prodAssoc _ _ Γ).symm.trans ((splitExponents hN).prodCongr (.refl Γ)))
  choose c hc using fun α : Fin w.length → ℕ =>
    exists_prod_map_pow_eq (exists_rootPower_mul_rootVector h3 lam hw) α L
  choose d hd using fun q : Fin w.length → ℕ => exists_prod_map_perm (z := rootPower h3 lam hw)
    (fun r s => (exists_mul_prod_map_pow (v := rootVector h3 lam hw)
      (exists_rootPower_mul_rootVector h3 lam hw r) (fun _ => D.rootOrder w s) 1 [s]).imp
        fun c h => by simpa [rootPower] using h) q hperm
  refine ⟨L, hL, hmem, (b.reindex e.symm).unitsSMul fun p => (c (e p).1 * d p.2.1)⁻¹, fun p => ?_⟩
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj ((splitExponents hN).symm_apply_apply (p.1, p.2.1))
  have h₁' : ∀ r, (e p).1 r % D.rootOrder w r = p.1 r := fun r => congrArg Fin.val (congrFun h₁ r)
  have h₂' : ∀ r, (e p).1 r / D.rootOrder w r = p.2.1 r := congrFun h₂
  have h₃ := hc (e p).1
  simp only [h₁', h₂'] at h₃
  have h₄ : (L.map fun r => (rootVector h3 lam hw r ^ D.rootOrder w r) ^ p.2.1 r).prod = _ :=
    hd p.2.1
  rw [Module.Basis.unitsSMul_apply, inv_smul_eq_iff, Module.Basis.reindex_apply, Equiv.symm_symm,
    hb, h₃, h₄, skewMonomial, List.ofFn_eq_map, Units.smul_def, mul_smul_comm, smul_smul,
    ← Units.val_mul, smul_mul_assoc, mul_assoc]
  rfl


end FurtherTheorems.PointedHopf
