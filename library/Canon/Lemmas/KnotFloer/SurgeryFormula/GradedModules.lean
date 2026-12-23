/-
Graded modules over `F₂[U]` with `U` bijective in high degrees.
-/
import Canon.HeegaardFloer.RelativeGrading
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Field.ZMod

/-!
# Graded modules of the type of `HF⁺`

A module over `F₂[U]` that is the sum of its pieces, with `U` of degree `-2`, no pieces in low
degrees and `U` bijective in high degrees is determined by its pieces below one high degree: an
isomorphism there that commutes with `U` extends to the whole module.

## Main results

* `SurgeryFormula.hasRelativelyGradedEquiv_of_forall_le`: the extension of an isomorphism of the
  low pieces.
* `SurgeryFormula.IsPlusType.of_equiv`: the type is kept by graded isomorphisms.
-/

noncomputable section

open HeegaardFloer Polynomial
open scoped Polynomial DirectSum

namespace KnotFloer.SurgeryFormula

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2)[X] V] [AddCommGroup W]
  [Module (ZMod 2)[X] W]

/-- The pieces `P` vanish in low degrees and `U` carries those of high degrees bijectively onto
the pieces two degrees below. -/
structure IsPlusType (P : ℤ → AddSubgroup V) : Prop where
  /-- The pieces decompose the module. -/
  isInternal : DirectSum.IsInternal P
  /-- The variable lowers the degree by two. -/
  X_smul_mem : ∀ k, ∀ a ∈ P k, (X : (ZMod 2)[X]) • a ∈ P (k - 2)
  /-- The low pieces vanish. -/
  exists_bot : ∃ m, ∀ k < m, P k = ⊥
  /-- In high degrees the variable is bijective. -/
  exists_bijOn : ∃ ℓ, ∀ k ≥ ℓ,
    Set.BijOn (fun a => (X : (ZMod 2)[X]) • a) (P k : Set V) (P (k - 2) : Set V)

/-- An additive map that commutes with the variable is linear over the polynomials. -/
theorem map_smul_of_map_X_smul (φ : V →+ W)
    (h : ∀ a, φ ((X : (ZMod 2)[X]) • a) = (X : (ZMod 2)[X]) • φ a) (p : (ZMod 2)[X]) (a : V) :
    φ (p • a) = p • φ a := by
  induction p using Polynomial.induction_on generalizing a with
  | C r =>
    have hr : r = 0 ∨ r = 1 := by revert r; decide
    rcases hr with rfl | rfl <;> simp
  | add p q hp hq => rw [add_smul, map_add, hp, hq, add_smul]
  | monomial n r ih => rw [pow_succ, ← mul_assoc, mul_smul, ih, h, ← mul_smul]

omit [Module (ZMod 2)[X] W] in
/-- A family indexed by the degrees stays a decomposition when the degrees are shifted. -/
theorem isInternal_shift {Q : ℤ → AddSubgroup W} (h : DirectSum.IsInternal Q) (c : ℤ) :
    DirectSum.IsInternal fun k => Q (k + c) := by
  refine ⟨(h.addSubgroup_iSupIndep.comp (add_left_injective c)).dfinsuppSumAddHom_injective,
    fun w => ?_⟩
  obtain ⟨y, rfl⟩ := h.2 w
  suffices DirectSum.coeAddMonoidHom Q y ∈
      AddMonoidHom.range (DirectSum.coeAddMonoidHom fun k => Q (k + c)) from this
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | of j a =>
    rw [DirectSum.coeAddMonoidHom_of]
    refine ⟨DirectSum.of (fun k => Q (k + c)) (j - c) ⟨a, by simp⟩, ?_⟩
    rw [DirectSum.coeAddMonoidHom_of]
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- Compatible isomorphisms of all pieces give an isomorphism of the modules. -/
theorem exists_equiv_of_pieces {P : ℤ → AddSubgroup V} {Q : ℤ → AddSubgroup W}
    (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q)
    (hPX : ∀ k, ∀ a ∈ P k, (X : (ZMod 2)[X]) • a ∈ P (k - 2))
    (g : ∀ k, P k ≃+ Q k)
    (hg : ∀ k (a : P k),
      (g (k - 2) ⟨_, hPX k a a.2⟩ : W) = (X : (ZMod 2)[X]) • (g k a : W)) :
    ∃ φ : V ≃ₗ[(ZMod 2)[X]] W, ∀ k a, a ∈ P k ↔ φ a ∈ Q k := by
  let eP : (⨁ k, P k) ≃+ V := AddEquiv.ofBijective (DirectSum.coeAddMonoidHom P) hP
  let eQ : (⨁ k, Q k) ≃+ W := AddEquiv.ofBijective (DirectSum.coeAddMonoidHom Q) hQ
  let φ : V ≃+ W := eP.symm.trans ((DirectSum.congrAddEquiv g).trans eQ)
  have hφ : ∀ k (a : P k), φ a = (g k a : W) := by
    intro k a
    have h1 : eP.symm (a : V) = DirectSum.of (fun k => P k) k a :=
      eP.symm_apply_eq.2 (DirectSum.coeAddMonoidHom_of P k a).symm
    simp only [φ, AddEquiv.trans_apply, h1]
    change DirectSum.coeAddMonoidHom Q
      (DirectSum.map (fun k => (g k).toAddMonoidHom) (DirectSum.of (fun k => P k) k a)) = _
    rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
    rfl
  have hX : ∀ a, φ ((X : (ZMod 2)[X]) • a) = (X : (ZMod 2)[X]) • φ a := by
    intro a
    obtain ⟨y, rfl⟩ := hP.2 a
    induction y using DirectSum.induction_on with
    | zero => simp
    | of j b =>
      rw [DirectSum.coeAddMonoidHom_of]
      exact (hφ (j - 2) ⟨_, hPX j b b.2⟩).trans ((hg j b).trans (by rw [hφ]))
    | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  refine ⟨{ φ with map_smul' := map_smul_of_map_X_smul φ.toAddMonoidHom hX },
    fun k a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · change φ a ∈ Q k
    rw [show φ a = (g k ⟨a, ha⟩ : W) from hφ k ⟨a, ha⟩]
    exact (g k ⟨a, ha⟩).2
  · have h2 : φ a = φ ((g k).symm ⟨φ a, ha⟩ : V) := by
      rw [hφ, AddEquiv.apply_symm_apply]
    rw [φ.injective h2]
    exact ((g k).symm ⟨φ a, ha⟩).2

/-- The extension of isomorphisms of the pieces up to `k₀`: above, it is read two degrees below
through the variable. -/
def extendPieces {P : ℤ → AddSubgroup V} {Q : ℤ → AddSubgroup W} (k₀ : ℤ)
    (f : ∀ k ≤ k₀, P k ≃+ Q k) (eP : ∀ k, k₀ < k → P k ≃+ P (k - 2))
    (eQ : ∀ k, k₀ < k → Q k ≃+ Q (k - 2)) (k : ℤ) : P k ≃+ Q k :=
  if h : k ≤ k₀ then f k h
  else (eP k (by omega)).trans
    ((extendPieces k₀ f eP eQ (k - 2)).trans (eQ k (by omega)).symm)
termination_by (k - k₀).toNat
decreasing_by omega

omit [Module (ZMod 2)[X] V] [Module (ZMod 2)[X] W] in
/-- Up to `k₀` the extension is the given isomorphism. -/
theorem extendPieces_of_le {P : ℤ → AddSubgroup V} {Q : ℤ → AddSubgroup W} {k₀ : ℤ}
    {f : ∀ k ≤ k₀, P k ≃+ Q k} {eP : ∀ k, k₀ < k → P k ≃+ P (k - 2)}
    {eQ : ∀ k, k₀ < k → Q k ≃+ Q (k - 2)} {k : ℤ} (hk : k ≤ k₀) :
    extendPieces k₀ f eP eQ k = f k hk := by
  rw [extendPieces, dif_pos hk]

omit [Module (ZMod 2)[X] V] [Module (ZMod 2)[X] W] in
/-- Above `k₀` the extension is read two degrees below. -/
theorem extendPieces_of_lt {P : ℤ → AddSubgroup V} {Q : ℤ → AddSubgroup W} {k₀ : ℤ}
    {f : ∀ k ≤ k₀, P k ≃+ Q k} {eP : ∀ k, k₀ < k → P k ≃+ P (k - 2)}
    {eQ : ∀ k, k₀ < k → Q k ≃+ Q (k - 2)} {k : ℤ} (hk : k₀ < k) :
    extendPieces k₀ f eP eQ k =
      (eP k hk).trans ((extendPieces k₀ f eP eQ (k - 2)).trans (eQ k hk).symm) := by
  conv_lhs => rw [extendPieces, dif_neg (by omega)]

/-- **Isomorphisms of the low pieces extend.**  If `U` is bijective above `k₀ - 1` on both sides,
additive isomorphisms of the pieces up to `k₀`, shifted by `c` and commuting with `U`, extend to
an isomorphism of relatively graded modules. -/
theorem hasRelativelyGradedEquiv_of_forall_le {P : ℤ → AddSubgroup V} {Q : ℤ → AddSubgroup W}
    (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q)
    (hPX : ∀ k, ∀ a ∈ P k, (X : (ZMod 2)[X]) • a ∈ P (k - 2)) (c k₀ : ℤ)
    (f : ∀ k ≤ k₀, P k ≃+ Q (k + c))
    (hf : ∀ k (hk : k ≤ k₀) (a : P k),
      (f (k - 2) (by omega) ⟨_, hPX k a a.2⟩ : W) = (X : (ZMod 2)[X]) • (f k hk a : W))
    (hPh : ∀ k > k₀,
      Set.BijOn (fun a => (X : (ZMod 2)[X]) • a) (P k : Set V) (P (k - 2) : Set V))
    (hQh : ∀ k > k₀ + c,
      Set.BijOn (fun a => (X : (ZMod 2)[X]) • a) (Q k : Set W) (Q (k - 2) : Set W)) :
    HasRelativelyGradedEquiv (R := ZMod 2) P Q := by
  have hQh' : ∀ k > k₀,
      Set.BijOn (fun a => (X : (ZMod 2)[X]) • a) (Q (k + c) : Set W) (Q (k - 2 + c) : Set W) := by
    intro k hk
    have h := hQh (k + c) (by omega)
    rwa [show k + c - 2 = k - 2 + c by ring] at h
  let eP : ∀ k, k₀ < k → P k ≃+ P (k - 2) := fun k hk =>
    { (hPh k hk).equiv with
      map_add' := fun a b => Subtype.ext (smul_add (X : (ZMod 2)[X]) (a : V) b) }
  let eQ : ∀ k, k₀ < k → Q (k + c) ≃+ Q (k - 2 + c) := fun k hk =>
    { (hQh' k hk).equiv with
      map_add' := fun a b => Subtype.ext (smul_add (X : (ZMod 2)[X]) (a : W) b) }
  have hg : ∀ k (a : P k),
      (extendPieces (Q := fun k => Q (k + c)) k₀ f eP eQ (k - 2) ⟨_, hPX k a a.2⟩ : W) =
        (X : (ZMod 2)[X]) •
          (extendPieces (Q := fun k => Q (k + c)) k₀ f eP eQ k a : W) := by
    intro k a
    by_cases hk : k ≤ k₀
    · rw [extendPieces_of_le hk, extendPieces_of_le (show k - 2 ≤ k₀ by omega)]
      exact hf k hk a
    · conv_rhs => rw [extendPieces_of_lt (show k₀ < k by omega)]
      simp only [AddEquiv.trans_apply]
      rw [show (X : (ZMod 2)[X]) • ((eQ k (by omega)).symm
          (extendPieces (Q := fun k => Q (k + c)) k₀ f eP eQ (k - 2) (eP k (by omega) a)) : W) =
          ((eQ k (by omega)) ((eQ k (by omega)).symm
          (extendPieces (Q := fun k => Q (k + c)) k₀ f eP eQ (k - 2) (eP k (by omega) a))) : W)
        from rfl, AddEquiv.apply_symm_apply]
      rfl
  obtain ⟨φ, hφ⟩ := exists_equiv_of_pieces hP (isInternal_shift hQ c) hPX _ hg
  exact ⟨φ, c, hφ⟩

/-- A relatively graded isomorphism keeps the type. -/
theorem IsPlusType.of_equiv {P : ℤ → AddSubgroup V} {Q : ℤ → AddSubgroup W}
    (hP : IsPlusType P) (hQ : DirectSum.IsInternal Q)
    (h : HasRelativelyGradedEquiv (R := ZMod 2) P Q) : IsPlusType Q := by
  obtain ⟨φ, c, hφ⟩ := h
  have hmem : ∀ k w, w ∈ Q k ↔ φ.symm w ∈ P (k - c) := fun k w => by
    rw [hφ, LinearEquiv.apply_symm_apply, sub_add_cancel]
  obtain ⟨m, hm⟩ := hP.exists_bot
  obtain ⟨ℓ, hℓ⟩ := hP.exists_bijOn
  refine ⟨hQ, fun k a ha => ?_, ⟨m + c, fun k hk => ?_⟩, ⟨ℓ + c, fun k hk => ?_⟩⟩
  · rw [hmem, map_smul, show k - 2 - c = k - c - 2 by ring]
    exact hP.X_smul_mem _ _ ((hmem k a).1 ha)
  · refine (AddSubgroup.eq_bot_iff_forall _).2 fun w hw => ?_
    rw [hmem, hm _ (by omega), AddSubgroup.mem_bot] at hw
    simpa using congrArg φ hw
  · have h := hℓ (k - c) (by omega)
    refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_, fun b hb => ?_⟩
    · rw [SetLike.mem_coe, hmem, map_smul, show k - 2 - c = k - c - 2 by ring]
      exact h.mapsTo ((hmem k a).1 ha)
    · exact φ.symm.injective (h.injOn ((hmem k a).1 ha) ((hmem k b).1 hb)
        (by simpa only [map_smul] using congrArg φ.symm hab))
    · rw [SetLike.mem_coe, hmem, show k - 2 - c = k - c - 2 by ring] at hb
      obtain ⟨a, ha, hab⟩ := h.surjOn hb
      refine ⟨φ a, (hmem k _).2 (by simpa using ha), ?_⟩
      have := congrArg φ hab
      simpa using this

end KnotFloer.SurgeryFormula
