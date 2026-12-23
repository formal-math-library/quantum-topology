/-
Classes of paths in a space that is cut into a simply connected piece by disjoint sheets.
-/
import Canon.Lemmas.FundamentalGroup.FreeOfSheets

/-!
# Crossings of classes of paths

If disjoint sheets cut a space into a simply connected piece, then the classes of paths between two
points are the elements of the free group on the sheets: a class gives the word of its crossings.

## Main result

* `FundamentalGroup.exists_crossings_of_sheets`
-/

open Set Topology
open Path.Homotopic (Quotient)

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {Y₀ Z : Set X} {O Sm Sp : ι → Set X}

/-- **Classes of paths are words of crossings** in a space which is cut into a simply connected
piece by disjoint sheets. -/
theorem exists_crossings_of_sheets (hZ : Y₀ ∪ ⋃ i, O i = Z) (hY₀ : IsOpen Y₀)
    (hO : ∀ i, IsOpen (O i)) (hY₀sc : IsSimplyConnected Y₀) (hOsc : ∀ i, IsSimplyConnected (O i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j)) (hSm : ∀ i, IsOpen (Sm i))
    (hSp : ∀ i, IsOpen (Sp i)) (hside : ∀ i, O i ∩ Y₀ = Sm i ∪ Sp i)
    (hSdisj : ∀ i, Disjoint (Sm i) (Sp i)) (hSmc : ∀ i, IsPathConnected (Sm i))
    (hSpc : ∀ i, IsPathConnected (Sp i)) :
    ∃ Φ : ∀ a b : Z, Quotient a b → FreeGroup ι,
      (∀ a b c (p : Quotient a b) (q : Quotient b c), Φ a c (p.trans q) = Φ a b p * Φ b c q) ∧
      (∀ a b, Function.Bijective (Φ a b)) ∧
      (∀ (a b : Z) (p : Path a b), (∀ t, (p t : X) ∈ Y₀) → Φ a b (.mk p) = 1) ∧
      ∀ i (a b : Z) (p : Path a b), (∀ t, (p t : X) ∈ O i) →
        Φ a b (.mk p) = sideValue Sp (a : X) * (sideValue Sp (b : X))⁻¹ := by
  subst hZ
  obtain ⟨y₀, hy₀⟩ := hY₀sc.nonempty
  obtain ⟨ψ, Ψ, h1, h2, h3, h4, h5⟩ := exists_mulEquiv_cocycle_of_sheets hY₀ hO hY₀sc hOsc hdisj
    hSm hSp hside hSdisj hSmc hSpc hy₀
  set Z := Y₀ ∪ ⋃ i, O i
  have hm {a b : Z} (p : Path a b) (t) : p.map continuous_subtype_val t ∈ Z := (p t).2
  let Φ (a b : Z) : Quotient a b → FreeGroup ι := _root_.Quotient.lift
    (fun p : Path a b => (Ψ a b (p.map continuous_subtype_val)).unop⁻¹)
      fun p q h => congrArg (fun x : (FreeGroup ι)ᵐᵒᵖ => x.unop⁻¹) (h2 _ _ (hm p) (hm q) h)
  have hΦ {a b : Z} (p : Path a b) : Φ a b (.mk p) =
    (Ψ a b (p.map continuous_subtype_val)).unop⁻¹ := rfl
  have hmul (a b c) (p : Quotient a b) (q : Quotient b c) :
      Φ a c (p.trans q) = Φ a b p * Φ b c q := by
    induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
    induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
    rw [← Path.Homotopic.Quotient.mk_trans, hΦ, hΦ, hΦ, Path.map_trans, h1 _ _ (hm p) (hm q),
      MulOpposite.unop_mul, mul_inv_rev]
  let y : Z := ⟨y₀, .inl hy₀⟩
  have hy : Function.Bijective (Φ y y) := by
    have h6 : Φ y y = fun p => (ψ (FundamentalGroup.fromPath p))⁻¹ := funext fun p => by
      induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
      exact congrArg (·⁻¹) (h5 (p.map continuous_subtype_val) (hm p)).symm
    rw [h6]
    exact (inv_involutive.bijective.comp ψ.bijective).comp Function.bijective_id
  have hη (a : Z) : Nonempty (Quotient y a) := by
    have h6 {x z : X} {A : Set X} (hA : A ⊆ Z) (h : IsPathConnected A) (hx : x ∈ A) (hz : z ∈ A) :
        JoinedIn Z x z := (h.joinedIn x hx z hz).mono hA
    have h7 : JoinedIn Z y₀ a := by
      rcases a.2 with ha | ha
      · exact h6 subset_union_left hY₀sc.isPathConnected hy₀ ha
      · obtain ⟨i, hi⟩ := mem_iUnion.1 ha
        obtain ⟨x, hx⟩ := (hSmc i).nonempty
        have hx' : x ∈ O i ∩ Y₀ := (hside i).symm ▸ .inl hx
        exact (h6 subset_union_left hY₀sc.isPathConnected hy₀ hx'.2).trans
          (h6 ((subset_iUnion O i).trans subset_union_right) (hOsc i).isPathConnected hx'.1 hi)
    exact h7.joined_subtype.elim fun p => ⟨.mk p⟩
  refine ⟨Φ, hmul, fun a b => ?_, fun a b p hp => ?_, fun i a b p hp => ?_⟩
  · obtain ⟨η⟩ := hη a
    obtain ⟨θ⟩ := hη b
    let e : Quotient a b ≃ Quotient y y :=
      { toFun p := (η.trans p).trans θ.symm
        invFun l := (η.symm.trans l).trans θ
        left_inv p := by
          simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.trans_refl]
          rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.refl_trans]
        right_inv l := by
          simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
            Path.Homotopic.Quotient.trans_refl]
          rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
            Path.Homotopic.Quotient.refl_trans] }
    have h6 : Equiv.mulLeft (Φ _ _ η) ∘ Equiv.mulRight (Φ _ _ θ.symm) ∘ Φ a b = Φ y y ∘ e :=
      funext fun p => by simp [e, hmul]
    have h7 := hy.comp e.bijective
    rw [← h6] at h7
    exact ((Equiv.bijective _).of_comp_iff' _).1 (((Equiv.bijective _).of_comp_iff' _).1 h7)
  · rw [hΦ, h3 _ hp, MulOpposite.unop_one, inv_one]
  · rw [hΦ, h4 i _ hp, MulOpposite.unop_op, mul_inv_rev, inv_inv]

end FundamentalGroup
