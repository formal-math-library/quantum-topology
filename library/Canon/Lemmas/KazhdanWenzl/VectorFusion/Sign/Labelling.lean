/-
Young diagrams as labels of the objects with a sign in a fusion category of type B.
-/
import Canon.Lemmas.BoxRule.Multiplicities
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ClauseOne
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Shapes
import Canon.Lemmas.KazhdanWenzl.VectorFusion.OddLabels
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Sign.Tensor

/-!
# Labels of the objects with a sign

Let the simple objects of `C` be labelled by weights of `SO(2n+1)` with the rule of the vector
representation.  The simple objects with a sign are labelled by Young diagrams with the one-box
rule: the diagram `μ` stands for the object of its weight, with the sign to the power of the number
of its boxes.

* `TubaWenzl.signLabel`: the object of a diagram.
* `TubaWenzl.IsVectorLabelling.isBoxRuleLabelling`: the one-box rule.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl Module TensorCat TensorCat.RepParity YoungDiagram

universe v u

namespace TubaWenzl

/-- The powers of the sign are the parities. -/
theorem signChar_pow_eq_iff {a b : ℕ} : signChar ℂ ^ a = signChar ℂ ^ b ↔ Even (a + b) := by
  have h : (-1 : ℂ) ≠ 1 := by norm_num
  rw [← neg_one_pow_eq_one_iff_even h, pow_add]
  have hb : ((-1 : ℂ) ^ b) * (-1) ^ b = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  constructor
  · intro e
    have := DFunLike.congr_fun e (-1)
    rw [MonoidHom.pow_apply, MonoidHom.pow_apply, signChar_neg_one] at this
    rw [this, hb]
  · intro e
    refine char_ext ?_
    rw [MonoidHom.pow_apply, MonoidHom.pow_apply, signChar_neg_one]
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hb) (e.trans hb.symm)

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C] {n : ℕ}

/-- The object with a sign of the diagram `μ`: the object of the weight of `σ μ`, with the sign to
the power of the number of boxes of `σ μ`. -/
noncomputable def signLabel (σ : Equiv.Perm YoungDiagram) (L : (Fin n → ℤ) → C) (μ : YoungDiagram) :
    Action C ℤˣ :=
  scalarAction (signChar ℂ ^ (σ μ).card) (L (oddWeight n (σ μ)))

variable {two : Bool} {M : ℕ} {S : Set YoungDiagram} {σ : Equiv.Perm YoungDiagram}
  {L : (Fin n → ℤ) → C} {X : C}

omit [MonoidalCategory C] in
/-- An object with a sign isomorphic to that of a diagram. -/
theorem nonempty_iso_signLabel {μ : YoungDiagram} (hμ : σ μ = μ) {χ : ℤˣ →* ℂ}
    (hχ : χ = signChar ℂ ^ μ.card) {Y : C} (e : Nonempty (Y ≅ L (oddWeight n μ))) :
    Nonempty (scalarAction χ Y ≅ signLabel σ L μ) := by
  rw [signLabel, hμ, ← hχ]
  exact ⟨(scalarActionFunctor χ).mapIso e.some⟩

/-- The columns are labels and their own images. -/
theorem IsLabelSetB.colDiagram (hS : IsLabelSetB n two M S σ) {j : ℕ} (hj : j ≤ 2 * n + 1) :
    colDiagram j ∈ S ∧ σ (colDiagram j) = colDiagram j := by
  obtain ⟨h1, h2, h3, h4⟩ := lengths_colDiagram j
  exact hS.small _ (by omega) (by omega) (by omega)

/-- The hooks with one box outside the first column are labels and their own images. -/
theorem IsLabelSetB.colHook (hS : IsLabelSetB n two M S σ) {j : ℕ} (hj : j + 1 ≤ 2 * n) :
    colHook j ∈ S ∧ σ (colHook j) = colHook j := by
  obtain ⟨h1, h2, h3, h4⟩ := lengths_colHook j
  exact hS.small _ (by omega) (by omega) (by omega)

/-- The weight of the empty diagram. -/
theorem oddWeight_bot : oddWeight n ⊥ = 0 := funext fun i => by
  have h : ∀ l, (⊥ : YoungDiagram).rowLen l = 0 := fun l => rowLen_eq_zero (notMem_bot _)
  rw [oddWeight, h, h]
  rfl

/-- The weight of the diagram with one box. -/
theorem oddWeight_oneBox (hn : 1 ≤ n) :
    oddWeight n (YoungDiagram.ofRowLens [1] (by decide)) = Pi.single ⟨0, hn⟩ 1 := funext fun i => by
  rw [oddWeight, rowLen_oneBox, rowLen_oneBox, single_apply_val,
    if_neg (by omega : ¬2 * n - (i : ℕ) = 0)]
  split_ifs <;> rfl

/-- The weight `0` is not a loop. -/
theorem zero_notMem_loopsB (hn : 1 ≤ n) : (0 : Fin n → ℤ) ∉ loopsB n two M :=
  fun h => h.1 ⟨0, hn⟩ rfl

variable [IsTensor ℂ C]

/-- The generator has the first unit vector as its weight. -/
theorem IsVectorLabelling.nonempty_iso_single (hn : 1 ≤ n) [Simple X]
    (hL : IsVectorLabelling (weightsB n two M) (loopsB n two M) L X) :
    Nonempty (X ≅ L (Pi.single ⟨0, hn⟩ 1)) := by
  obtain ⟨x, ⟨hx, ⟨e⟩⟩, -⟩ := hL.existsUnique X inferInstance
  have := (inferInstance : IsLocallyFinite ℂ C).finite_hom X X
  have h1 : finrank ℂ (L x ⟶ L 0 ⊗ X) = 1 := by
    rw [(Linear.homCongr ℂ e.symm (whiskerRightIso hL.unit.some.symm X ≪≫ λ_ X)).finrank_eq]
    exact finrank_endomorphism_simple_eq_one ℂ X
  rw [hL.finrank_hom 0 hL.zero_mem x hx] at h1
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [if_pos rfl, if_neg (zero_notMem_loopsB hn)] at h1
    exact zero_ne_one h1
  rw [if_neg hx0] at h1
  obtain ⟨i, hi⟩ := by_contra fun h => zero_ne_one ((if_neg h).symm.trans h1)
  have hpos := (hx.1 i i le_rfl).1
  have hdec := (hx.1 ⟨0, hn⟩ i (Nat.zero_le _)).2
  rcases hi with rfl | rfl
  · obtain rfl : i = ⟨0, hn⟩ := by
      by_contra hi
      rw [zero_add, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hi)] at hdec
      omega
    rw [zero_add] at e
    exact ⟨e⟩
  · rw [zero_sub, Pi.neg_apply, Pi.single_eq_same] at hpos
    omega

variable [IsSemisimple C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The one-box rule** for the objects with a sign. -/
theorem IsVectorLabelling.isBoxRuleLabelling (hn : 1 ≤ n) (hS : IsLabelSetB n two M S σ) [Simple X]
    (hL : IsVectorLabelling (weightsB n two M) (loopsB n two M) L X) :
    IsBoxRuleLabelling S (signLabel σ L) := by
  classical
  have := isSemisimple_action ℂ (C := C)
  have := isTensor_action ℂ (C := C)
  have hbot := hS.colDiagram (j := 0) (Nat.zero_le _)
  have hbox := hS.colDiagram (j := 1) (by omega)
  rw [colDiagram_zero] at hbot
  rw [colDiagram_one] at hbox
  obtain ⟨e⟩ := hL.nonempty_iso_single hn
  have hinj : ∀ x ∈ weightsB n two M, ∀ y ∈ weightsB n two M, Nonempty (L x ≅ L y) → x = y :=
    fun x hx y hy h => by
      obtain ⟨z, -, hz⟩ := hL.existsUnique (L x) (hL.simple x hx)
      exact (hz x ⟨hx, ⟨Iso.refl _⟩⟩).trans (hz y ⟨hy, h⟩).symm
  refine .of_finrank (k := ℂ) hbot.1 hbox.1 ?_ (fun μ hμ => ?_) (fun μ hμ ν hν h => ?_)
    (fun Z hZ => ?_) fun μ hμ ν hν => ?_
  · rw [signLabel, hbot.2, oddWeight_bot, show (⊥ : YoungDiagram).card = 0 from rfl, pow_zero]
    exact ⟨scalarActionUnitIso ℂ ≪≫ (scalarActionFunctor 1).mapIso hL.unit.some⟩
  · exact (simple_scalarAction_iff _ _).2 (hL.simple _ ((hS.mem_iff μ).1 hμ).2)
  · have hμ' := (hS.mem_iff μ).1 hμ
    have hν' := (hS.mem_iff ν).1 hν
    have := hL.simple _ hμ'.2
    obtain ⟨h1, h2⟩ := nonempty_scalarAction_iso_iff.1 h
    exact σ.injective (eq_of_oddWeight_eq hμ'.1 hν'.1 (hinj _ hμ'.2 _ hν'.2 h2)
      (signChar_pow_eq_iff.1 h1))
  · obtain ⟨χ, A, hA, ⟨i⟩⟩ := exists_iso_scalarAction ℂ Z
    obtain ⟨x, ⟨hx, ⟨j⟩⟩, -⟩ := hL.existsUnique A hA
    obtain ⟨p, rfl⟩ : ∃ p : ℕ, χ = signChar ℂ ^ p := by
      rcases eq_one_or_eq_signChar χ with rfl | rfl
      exacts [⟨0, (pow_zero _).symm⟩, ⟨1, (pow_one _).symm⟩]
    obtain ⟨μ, hμ, rfl, hp⟩ := exists_oddWeight_eq (fun i j h => (hx.1 i j h).2)
      (fun i => (hx.1 i i le_rfl).1) p
    refine ⟨σ.symm μ, (hS.mem_iff _).2 ?_, ?_⟩
    · rw [σ.apply_symm_apply]
      exact ⟨hμ, hx⟩
    · rw [signLabel, σ.apply_symm_apply, signChar_pow_eq_iff.2 hp]
      exact ⟨i ≪≫ (scalarActionFunctor _).mapIso j⟩
  · have hμ' := (hS.mem_iff μ).1 hμ
    have hν' := (hS.mem_iff ν).1 hν
    let i : signLabel σ L μ ⊗ signLabel σ L (YoungDiagram.ofRowLens [1] (by decide)) ≅
        scalarAction (signChar ℂ ^ ((σ μ).card + 1)) (L (oddWeight n (σ μ)) ⊗ X) :=
      whiskerLeftIso _ (eqToIso (by
        rw [signLabel, hbox.2, oddWeight_oneBox hn, show oneBox.card = 1 from rfl])) ≪≫
      scalarActionTensorIso (signChar ℂ ^ (σ μ).card) (signChar ℂ ^ 1) _ _ ≪≫
      (scalarActionFunctor _).mapIso (whiskerLeftIso _ e.symm) ≪≫ eqToIso (by rw [pow_add]; rfl)
    have hadj := hS.adjacent_iff μ hμ ν hν
    rw [(Linear.homCongr ℂ (Iso.refl _) i).finrank_eq]
    by_cases hp : Odd ((σ μ).card + (σ ν).card)
    · have hp' : signChar ℂ ^ (σ ν).card = signChar ℂ ^ ((σ μ).card + 1) :=
        signChar_pow_eq_iff.2 (by rw [add_comm, add_right_comm]; exact hp.add_one)
      rw [signLabel, hp', finrank_hom_scalarAction_self, hL.finrank_hom _ hμ'.2 _ hν'.2]
      by_cases hxy : oddWeight n (σ ν) = oddWeight n (σ μ)
      · rw [if_pos hxy]
        refine if_congr (Iff.trans ⟨fun h => ⟨hp, Or.inl ⟨hxy, h⟩⟩, ?_⟩ hadj.symm) rfl rfl
        rintro ⟨-, h | ⟨i, h | h⟩⟩
        · exact h.2
        · have := congrFun (hxy.symm.trans h) i
          rw [Pi.add_apply, Pi.single_eq_same] at this
          omega
        · have := congrFun (hxy.symm.trans h) i
          rw [Pi.sub_apply, Pi.single_eq_same] at this
          omega
      · rw [if_neg hxy]
        exact if_congr (Iff.trans ⟨fun h => ⟨hp, Or.inr h⟩,
          fun h => h.2.resolve_left fun h' => hxy h'.1⟩ hadj.symm) rfl rfl
    · rw [if_neg fun h => hp (hadj.1 h).1]
      exact finrank_hom_scalarAction_of_ne (fun h => hp (by
        have := signChar_pow_eq_iff.1 h
        rw [← add_assoc, Nat.even_add_one, Nat.not_even_iff_odd, add_comm] at this
        exact this)) _ _

end TubaWenzl
