/-
The simple modules of the proofs and the irreducible highest weight modules of the Yangian.
-/
import Canon.Lemmas.Links2.Proofs.Yangian.RaisingRelations
import Canon.Lemmas.Links2.Proofs.Yangian.Triangular
import Canon.Lemmas.Links2.Yangian.VermaQuotient
import Canon.QuantumGroup.Yangian.Proofs

/-!
# The irreducible module of a highest weight of the Yangian

The proofs construct the irreducible module of a highest weight `c` as a quotient of the free module
on words of lowering operators, for the parameter `ħ = 1`.  The Yangian acts on this quotient for
every `c`, and in finite type the quotient is the official module `L(c)`.

## Main results

* `Published2.Links.Yangian.exists_algHom`: the action of the Yangian.
* `Published2.Links.Yangian.exists_irreducible_equiv`: the isomorphism with `L(c)`.
* `Published2.Links.Yangian.radical_eq_comap`: the radicals.
-/

open QuantumGroup QuantumGroup.Yangian

namespace Published2.Links.Yangian

variable {I : Type} (C : CartanDatum I) (c : I → ℕ → ℂ)

section Action

variable [DecidableEq I]

/-- **The Yangian acts on the simple quotient of the free lowering module**, for every highest
weight. -/
theorem exists_algHom :
    ∃ ρ : QuantumGroup.Yangian C 1 →ₐ[ℂ] Module.End ℂ (YangianWord.Irreducible (halfPairing C) c),
      (∀ i r, ρ (x C 1 true i r) = YangianWord.qraise (halfPairing C) c i r) ∧
        (∀ i r, ρ (x C 1 false i r) = YangianWord.qlower (halfPairing C) c i r) ∧
        ∀ i r, ρ (xi C 1 i r) = YangianWord.qcartan (halfPairing C) c i r := by
  suffices H : _ from ((exists_algHom_iff C (fun ε i r => genAction C c (.x ε i r))
    (YangianWord.qcartan (halfPairing C) c)).2 H).imp fun ρ h => ⟨h.1 true, h.1 false, h.2⟩
  refine ⟨YangianWord.isTriangular_irreducible _ c, fun ε i j r s => ?_, fun ε i j hij rs s => ?_⟩
  · cases ε <;> simp only [genAction, sgn, Ring.lie_def, ↓reduceIte, Bool.false_eq_true]
    · rw [YangianWord.qlower_quadratic _ c (halfPairing_comm C) i j r s, halfPairing]
      module
    · rw [qraise_quadratic _ c (halfPairing_comm C) i j r s, halfPairing]
      module
  · have hn : (C.serreExp i j : ℤ) = 1 - C.cartan i j :=
      Int.toNat_of_nonneg (by have := C.cartan_nonpos i j hij; omega)
    have hM : 0 < C.serreExp i j := by have := C.cartan_nonpos i j hij; omega
    have hB : ((C.serreExp i j : ℂ) - 1) * halfPairing C i i + 2 * halfPairing C i j = 0 := by
      rw [two_mul_halfPairing, halfPairing_self, CartanDatum.pairing]
      have := congrArg (Int.cast : ℤ → ℂ) hn
      push_cast at this ⊢
      linear_combination (C.d i : ℂ) * this
    let r : ℕ → ℕ := fun a => if ha : a < C.serreExp i j then rs ⟨a, ha⟩ else 0
    have hr : ∀ k : Fin (C.serreExp i j), r k = rs k := fun k => by simp [r, k.isLt]
    simp only [← hr]
    cases ε
    · exact sum_perm_foldr_eq_zero (fun a => genAction C c (.x false i (r a))) _
        (YangianWord.qlower_serre _ c (halfPairing_comm C) i j (halfPairing_self_ne_zero C i)
          hM hB r s)
    · exact sum_perm_foldr_eq_zero (fun a => genAction C c (.x true i (r a))) _
        (qraise_serre _ c (halfPairing_comm C) i j (halfPairing_self_ne_zero C i) hM hB r s)

end Action

variable [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)

include hC

/-- **The irreducible module of a highest weight.**  In finite type the simple quotient of the free
lowering module is the module `L(c)`; the isomorphism respects the highest weight vectors and the
operators. -/
theorem exists_irreducible_equiv :
    ∃ Φ : YangianWord.Irreducible (halfPairing C) c ≃ₗ[ℂ] YangianVerma.Irreducible C 1 c,
      Φ (YangianWord.highest (halfPairing C) c) = YangianVerma.highest C 1 c ∧
        (∀ i r y, Φ (YangianWord.qraise (halfPairing C) c i r y) =
          YangianVerma.raising C 1 c i r (Φ y)) ∧
        (∀ i r y, Φ (YangianWord.qlower (halfPairing C) c i r y) =
          YangianVerma.lowering C 1 c i r (Φ y)) ∧
        ∀ i r y, Φ (YangianWord.qcartan (halfPairing C) c i r y) =
          YangianVerma.cartan C 1 c i r (Φ y) := by
  obtain ⟨ρ, h₁, h₂, h₃⟩ := exists_algHom C c
  set L := YangianWord.Irreducible (halfPairing C) c
  set v := YangianWord.highest (halfPairing C) c
  let : Module (QuantumGroup.Yangian C 1) L := Module.compHom L ρ.toRingHom
  have : IsScalarTower ℂ (QuantumGroup.Yangian C 1) L :=
    ⟨fun a y v => show ρ (a • y) v = a • ρ y v by rw [map_smul]; rfl⟩
  have hv : v ≠ 0 := fun h =>
    YangianWord.single_nil_notMem_radical _ c ((YangianWord.mk_eq_zero _ c).1 h)
  have : Nontrivial L := ⟨v, 0, hv⟩
  have : IsSimpleModule (QuantumGroup.Yangian C 1) L := by
    refine { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩, eq_bot_or_eq_top := fun Q => ?_ }
    refine or_iff_not_imp_left.2 fun hQ => ?_
    have h := YangianWord.eq_top_of_invariant (Q.restrictScalars ℂ) (by simpa using hQ)
      (fun i r w hw => by rw [← h₁]; exact Q.smul_mem (x C 1 true i r) hw)
      (fun i r w hw => by rw [← h₂]; exact Q.smul_mem (x C 1 false i r) hw)
    simpa using h
  obtain ⟨e, he⟩ := exists_equiv (ħ := 1) rfl hC (v := v) (c := c) ⟨hv,
    fun i r => (LinearMap.congr_fun (h₁ i r) v).trans (YangianWord.qraise_highest _ c i r),
    fun i r => (LinearMap.congr_fun (h₃ i r) v).trans (YangianWord.qcartan_highest _ c i r),
    IsSimpleModule.span_singleton_eq_top _ hv⟩ rfl
  refine ⟨(e.restrictScalars ℂ).symm, e.symm_apply_eq.2 he.symm, fun i r y => ?_, fun i r y => ?_,
    fun i r y => ?_⟩
  · rw [← h₁]
    exact e.symm.map_smul (x C 1 true i r) y
  · rw [← h₂]
    exact e.symm.map_smul (x C 1 false i r) y
  · rw [← h₃]
    exact e.symm.map_smul (xi C 1 i r) y

/-- **The radicals.**  A combination of words lies in the radical of the free lowering module
exactly when the words, applied to the highest weight vector of the Verma module, give an element of
the radical of the Verma module. -/
theorem radical_eq_comap :
    YangianWord.radical (halfPairing C) c =
      ((YangianVerma.radical C 1 c).restrictScalars ℂ).comap (YangianWord.lift
        (xOp C 1 (YangianVerma.Verma C 1 c) false) (YangianVerma.generator C 1 c)) := by
  obtain ⟨Φ, h₀, -, h₁, -⟩ := exists_irreducible_equiv C c hC
  let q : YangianVerma.Verma C 1 c →ₗ[ℂ] YangianVerma.Irreducible C 1 c :=
    (YangianVerma.radical C 1 c).mkQ.restrictScalars ℂ
  have key : Φ.toLinearMap ∘ₗ YangianWord.mk (halfPairing C) c = q ∘ₗ YangianWord.lift
      (xOp C 1 (YangianVerma.Verma C 1 c) false) (YangianVerma.generator C 1 c) := by
    refine Finsupp.lhom_ext' fun w => LinearMap.ext_ring ?_
    change Φ (YangianWord.mk _ c (Finsupp.single w 1)) =
      q (YangianWord.lift _ _ (Finsupp.single w 1))
    induction w with
    | nil => exact h₀.trans (congrArg q (by simp))
    | cons a w ih =>
      rw [← YangianWord.lower_single, ← YangianWord.qlower_mk, h₁, ih, YangianWord.lift_lower]
      rfl
  ext y
  rw [← YangianWord.mk_eq_zero, ← Φ.map_eq_zero_iff]
  exact (Eq.congr_left (LinearMap.congr_fun key y)).trans (Submodule.Quotient.mk_eq_zero _)

end Published2.Links.Yangian
