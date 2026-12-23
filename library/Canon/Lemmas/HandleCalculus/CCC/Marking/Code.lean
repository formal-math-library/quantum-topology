/-
The code and the value of a marking.
-/
import Canon.Lemmas.HandleCalculus.CCC.Marking.Lists
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Logic.Equiv.Sum

/-!
# The value of a marking

A marking gives a code of three systems of curves, each curve with its crossings by increasing
position.  The value of the code does not depend on the numbering of the curves, and shifting
the colours cyclically shifts the three algebras.

## Main definitions and results

* `HandleCalculus.Marking.toCode`, `HandleCalculus.Marking.value`.
* `HandleCalculus.Marking.value_eq_of_curveList`, `HandleCalculus.Marking.value_eq_of_equiv`.
* `HandleCalculus.Marking.shift`, `HandleCalculus.Marking.value_shift`.
* `HandleCalculus.Marking.value_eq_contraction`: for a trisection datum read from the marking
  the value is the contraction.
-/

open Function

noncomputable section

namespace HandleCalculus

/-- Lists without repetitions that share no member, and between them have every element. -/
theorem once_of_existsUnique {g : ℕ} {X : Type*} {L : Fin g → List X} (hnd : ∀ i, (L i).Nodup)
    (hu : ∀ x, ∃! i, x ∈ L i) :
    (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten := by
  refine ⟨List.nodup_flatten.2 ⟨fun l hl => ?_, List.pairwise_ofFn.2 fun i j hij x hi hj => ?_⟩,
    fun x => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
    exact hnd i
  · exact hij.ne ((hu x).unique hi hj)
  · obtain ⟨i, hi, -⟩ := hu x
    exact List.mem_flatten.2 ⟨L i, List.mem_ofFn.2 ⟨i, rfl⟩, hi⟩

namespace Marking

variable {I I' : Type*} {col : I → Fin 3} {col' : I' → Fin 3} {X Y : Type}

section Code

variable [Finite X]

/-- The code of a marking for a numbering of the curves of each colour. -/
def toCode (M : Marking col X) {g : Fin 3 → ℕ} (e : ∀ c, Fin (g c) ≃ {i // col i = c}) :
    TripleCode (g 0) (g 1) (g 2) {x // M.miss x = 2} {x // M.miss x = 0} {x // M.miss x = 1} where
  curveA i := M.curveWord 2 1 (e 0 i).1
  curveB i := M.curveWord 2 0 (e 1 i).1
  curveC i := M.curveWord 0 1 (e 2 i).1
  signAB x := M.sign x.1
  signBC x := M.sign x.1
  signCA x := M.sign x.1

/-- Every crossing lies once on each of its colours. -/
theorem once_curveWord (M : Marking col X) {g : ℕ} {a b c : Fin 3} (hab : a ≠ b) (hac : c ≠ a)
    (hbc : c ≠ b) (e : Fin g ≃ {i // col i = c}) :
    (List.ofFn fun i => M.curveWord a b (e i).1).flatten.Nodup ∧
      ∀ s, s ∈ (List.ofFn fun i => M.curveWord a b (e i).1).flatten := by
  have hcol : ∀ i, col (e i).1 = c := fun i => (e i).2
  refine once_of_existsUnique (fun i => List.Nodup.of_map forget ?_) fun s => ?_
  · rw [map_forget_curveWord hab ((hcol i).symm ▸ hac) ((hcol i).symm ▸ hbc)]
    exact nodup_curveList
  · have hc : c ≠ M.miss (forget s) := by
      rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact fun h => hac (h.trans hx)
      · exact fun h => hbc (h.trans hx)
    refine ⟨e.symm ⟨M.curve (forget s) c, M.col_curve _ c hc⟩, ?_, fun i hi => ?_⟩
    · simp only [Equiv.apply_symm_apply]
      rw [mem_curveWord hab (by rw [M.col_curve _ c hc]; exact hac)
        (by rw [M.col_curve _ c hc]; exact hbc)]
      exact on_curve hc
    · have hi : s ∈ M.curveWord a b (e i).1 := hi
      rw [mem_curveWord hab ((hcol i).symm ▸ hac) ((hcol i).symm ▸ hbc)] at hi
      refine e.eq_symm_apply.2 (Subtype.ext ?_)
      exact ((hcol i) ▸ hi.2).symm

/-- The code of a marking is simple. -/
theorem isSimple_toCode (M : Marking col X) {g : Fin 3 → ℕ}
    (e : ∀ c, Fin (g c) ≃ {i // col i = c}) : (M.toCode e).IsSimple :=
  ⟨M.once_curveWord (by decide) (by decide) (by decide) (e 0),
    M.once_curveWord (by decide) (by decide) (by decide) (e 1),
    M.once_curveWord (by decide) (by decide) (by decide) (e 2)⟩

variable [Finite I] {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]

open Classical in
/-- The value of a marking: the value of its code. -/
def value (M : Marking col X) (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] A →ₗ[k] k) (ΛA : A) (ΛB : B) (ΛC : C) : k :=
  haveI := Fintype.ofFinite I
  haveI := Fintype.ofFinite X
  (M.toCode fun c => (Fintype.equivFin {i // col i = c}).symm).value P Q R ΛA ΛB ΛC

variable (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
  (ΛA : A) (ΛB : B) (ΛC : C)

/-- The value for any numbering of the curves. -/
theorem value_eq_toCode (M : Marking col X) {g : Fin 3 → ℕ}
    (e : ∀ c, Fin (g c) ≃ {i // col i = c}) [∀ c, Fintype {x // M.miss x = c}]
    [∀ c, DecidableEq {x // M.miss x = c}] :
    M.value P Q R ΛA ΛB ΛC = (M.toCode e).value P Q R ΛA ΛB ΛC := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let eI : ∀ c, Fin (Fintype.card {i // col i = c}) ≃ {i // col i = c} := fun c =>
    (Fintype.equivFin _).symm
  unfold value
  convert TripleCode.value_equiv P Q R ΛA ΛB ΛC (M.toCode e) (M.toCode eI)
    ((e 0).trans (eI 0).symm) ((e 1).trans (eI 1).symm) ((e 2).trans (eI 2).symm)
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) ?_ ?_ ?_ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)
  all_goals
    intro i
    simp only [toCode, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_refl, Sum.map_id_id,
      List.map_id]

variable [Finite I'] [Finite Y]

/-- Markings with the same colours, signs and lists have one value. -/
theorem value_eq_of_curveList {M : Marking col X} {N : Marking col' Y} (σ : I ≃ I')
    (hσ : ∀ i, col' (σ i) = col i) (e : X ≃ Y) (hmiss : ∀ x, N.miss (e x) = M.miss x)
    (hsign : ∀ x, N.sign (e x) = M.sign x)
    (hlist : ∀ i, N.curveList (σ i) = (M.curveList i).map e) :
    N.value P Q R ΛA ΛB ΛC = M.value P Q R ΛA ΛB ΛC := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let _ := Fintype.ofFinite I
  let eI : ∀ c, Fin (Fintype.card {i // col i = c}) ≃ {i // col i = c} := fun c =>
    (Fintype.equivFin _).symm
  let eI' : ∀ c, Fin (Fintype.card {i // col i = c}) ≃ {i' // col' i' = c} := fun c =>
    (eI c).trans (σ.subtypeEquiv fun i => by rw [hσ])
  let eX : ∀ c, {x // M.miss x = c} ≃ {y // N.miss y = c} := fun c =>
    e.subtypeEquiv fun x => by rw [hmiss]
  have key : ∀ (a b c : Fin 3), a ≠ b → c ≠ a → c ≠ b → ∀ i,
      N.curveWord a b (eI' c i).1 = (M.curveWord a b (eI c i).1).map (Sum.map (eX a) (eX b)) := by
    intro a b c hab hca hcb i
    have hi : col (eI c i).1 = c := (eI c i).2
    have hi' : col' (eI' c i).1 = c := (eI' c i).2
    refine List.map_injective_iff.2 (forget_injective hab) ?_
    rw [map_forget_curveWord hab (hi'.symm ▸ hca) (hi'.symm ▸ hcb), List.map_map,
      show N.curveList (eI' c i).1 = (M.curveList (eI c i).1).map e from hlist _,
      ← map_forget_curveWord hab (hi.symm ▸ hca) (hi.symm ▸ hcb), List.map_map]
    exact List.map_congr_left fun s _ => by cases s <;> rfl
  rw [value_eq_toCode P Q R ΛA ΛB ΛC M eI, value_eq_toCode P Q R ΛA ΛB ΛC N eI']
  exact TripleCode.value_equiv P Q R ΛA ΛB ΛC _ _ (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (eX 2) (eX 0) (eX 1) (key 2 1 0 (by decide) (by decide) (by decide))
    (key 2 0 1 (by decide) (by decide) (by decide)) (key 0 1 2 (by decide) (by decide) (by decide))
    (fun x => hsign x.1) (fun x => hsign x.1) (fun x => hsign x.1)

/-- Renumbering curves and crossings keeps the value. -/
theorem value_eq_of_equiv {M : Marking col X} {N : Marking col' Y} (σ : I ≃ I')
    (hσ : ∀ i, col' (σ i) = col i) (e : X ≃ Y) (hmiss : ∀ x, N.miss (e x) = M.miss x)
    (hsign : ∀ x, N.sign (e x) = M.sign x)
    (hcurve : ∀ x c, c ≠ M.miss x → N.curve (e x) c = σ (M.curve x c))
    (hpos : ∀ i x y, M.On x i → M.On y i → M.pos x i < M.pos y i →
      N.pos (e x) (σ i) < N.pos (e y) (σ i)) :
    N.value P Q R ΛA ΛB ΛC = M.value P Q R ΛA ΛB ΛC := by
  refine value_eq_of_curveList P Q R ΛA ΛB ΛC σ hσ e hmiss hsign fun i => ?_
  have hon : ∀ x, N.On (e x) (σ i) ↔ M.On x i := fun x => by
    simp only [On, hσ, hmiss]
    exact and_congr_right fun hc => by rw [hcurve x _ hc, σ.apply_eq_iff_eq]
  refine (eq_curveList (List.pairwise_map.2 (pairwise_curveList.imp_of_mem fun hx hy h =>
    hpos i _ _ (mem_curveList.1 hx) (mem_curveList.1 hy) h)) fun y => ?_).symm
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [hon, List.mem_map_of_injective e.injective, mem_curveList]

end Code

/-- The marking with the colours shifted cyclically: the colour `1` becomes `0`. -/
def shift (M : Marking col X) : Marking (fun i => col i - 1) X where
  miss x := M.miss x - 1
  curve x c := M.curve x (c + 1)
  time x c := M.time x (c + 1)
  sign := M.sign
  col_curve x c h := by
    rw [M.col_curve x (c + 1) fun e => h (eq_sub_of_add_eq e), add_sub_cancel_right]
  time_inj x y c hx hy hc ht :=
    M.time_inj x y (c + 1) (fun e => hx (eq_sub_of_add_eq e)) (fun e => hy (eq_sub_of_add_eq e))
      hc ht

/-- A shift keeps the incidences. -/
theorem on_shift {M : Marking col X} {x : X} {i : I} : M.shift.On x i ↔ M.On x i := by
  simp [On, shift, sub_left_inj]

/-- A shift keeps the positions. -/
theorem pos_shift {M : Marking col X} {x : X} {i : I} : M.shift.pos x i = M.pos x i := by
  simp [pos, shift]

section Code

variable [Finite X]

/-- A shift keeps the lists. -/
theorem curveList_shift (M : Marking col X) (i : I) : M.shift.curveList i = M.curveList i :=
  (eq_curveList (pairwise_curveList.imp fun {a b} h => by rwa [pos_shift, pos_shift])
    fun x => mem_curveList.trans on_shift.symm).symm

variable [Finite I] {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
  (ΛA : A) (ΛB : B) (ΛC : C)

/-- The shifted marking has the same value for the shifted algebras. -/
theorem value_shift (M : Marking col X) :
    M.shift.value Q R P ΛB ΛC ΛA = M.value P Q R ΛA ΛB ΛC := by
  classical
  have := Fintype.ofFinite X
  let _ := Fintype.ofFinite I
  let e : ∀ c, Fin (Fintype.card {i // col i = c}) ≃ {i // col i = c} := fun c =>
    (Fintype.equivFin _).symm
  let e' : ∀ c, Fin (Fintype.card {i // col i = c + 1}) ≃ {i // col i - 1 = c} := fun c =>
    (e (c + 1)).trans (Equiv.subtypeEquivRight fun i => sub_eq_iff_eq_add.symm)
  let eX : ∀ c, {x // M.miss x = c + 1} ≃ {x // M.shift.miss x = c} := fun c =>
    Equiv.subtypeEquivRight fun x => sub_eq_iff_eq_add.symm
  rw [value_eq_toCode Q R P ΛB ΛC ΛA M.shift e', value_eq_toCode P Q R ΛA ΛB ΛC M e,
    ← TripleCode.value_rotate P Q R ΛA ΛB ΛC (M.toCode e)]
  refine TripleCode.value_equiv Q R P ΛB ΛC ΛA (M.toCode e).rotate (M.shift.toCode e')
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (eX 2) (eX 0) (eX 1) (fun i => ?_) (fun i => ?_)
    (fun i => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · have hi : col (e 1 i).1 = 1 := (e 1 i).2
    refine List.map_injective_iff.2 (forget_injective (show (2 : Fin 3) ≠ 1 by decide)) ?_
    refine (map_forget_curveWord (M := M.shift) (show (2 : Fin 3) ≠ 1 by decide) ?_ ?_).trans ?_
    · rw [(e' 0 _).2]; decide
    · rw [(e' 0 _).2]; decide
    rw [curveList_shift, List.map_map]
    simp only [TripleCode.rotate, toCode, List.map_map]
    refine (map_forget_curveWord (show (2 : Fin 3) ≠ 0 by decide) (i := (e 1 i).1) (by rw [hi]; decide)
        (by rw [hi]; decide)).symm.trans (List.map_congr_left fun s _ => ?_)
    cases s <;> rfl
  · have hi : col (e 2 i).1 = 2 := (e 2 i).2
    refine List.map_injective_iff.2 (forget_injective (show (2 : Fin 3) ≠ 0 by decide)) ?_
    refine (map_forget_curveWord (M := M.shift) (show (2 : Fin 3) ≠ 0 by decide) ?_ ?_).trans ?_
    · rw [(e' 1 _).2]; decide
    · rw [(e' 1 _).2]; decide
    rw [curveList_shift, List.map_map]
    simp only [TripleCode.rotate, toCode]
    refine (map_forget_curveWord (show (0 : Fin 3) ≠ 1 by decide) (i := (e 2 i).1) (by rw [hi]; decide)
        (by rw [hi]; decide)).symm.trans (List.map_congr_left fun s _ => ?_)
    cases s <;> rfl
  · have hi : col (e 0 i).1 = 0 := (e 0 i).2
    refine List.map_injective_iff.2 (forget_injective (show (0 : Fin 3) ≠ 1 by decide)) ?_
    refine (map_forget_curveWord (M := M.shift) (show (0 : Fin 3) ≠ 1 by decide) ?_ ?_).trans ?_
    · rw [(e' 2 _).2]; decide
    · rw [(e' 2 _).2]; decide
    rw [curveList_shift, List.map_map]
    simp only [TripleCode.rotate, toCode, List.map_map]
    refine (map_forget_curveWord (show (2 : Fin 3) ≠ 1 by decide) (i := (e 0 i).1) (by rw [hi]; decide)
        (by rw [hi]; decide)).symm.trans (List.map_congr_left fun s _ => ?_)
    cases s <;> rfl

/-- For a trisection datum that lists the crossings of a marking by increasing position the
value is the contraction. -/
theorem value_eq_contraction {g : ℕ}
    {M : Marking (Sigma.fst : (Σ _ : Fin 3, Fin g) → Fin 3) X} (D : Trisection.Code g)
    (eAB : Fin D.numAB ≃ {x // M.miss x = 2}) (eBC : Fin D.numBC ≃ {x // M.miss x = 0})
    (eCA : Fin D.numCA ≃ {x // M.miss x = 1})
    (hA : ∀ i, (D.curveA i).map (Sum.elim (fun x => (eAB x).1) fun z => (eCA z).1) =
      M.curveList ⟨0, i⟩)
    (hB : ∀ i, (D.curveB i).map (Sum.elim (fun x => (eAB x).1) fun y => (eBC y).1) =
      M.curveList ⟨1, i⟩)
    (hC : ∀ i, (D.curveC i).map (Sum.elim (fun y => (eBC y).1) fun z => (eCA z).1) =
      M.curveList ⟨2, i⟩)
    (hAB : ∀ x, M.sign (eAB x).1 = D.signAB x) (hBC : ∀ x, M.sign (eBC x).1 = D.signBC x)
    (hCA : ∀ x, M.sign (eCA x).1 = D.signCA x) :
    M.value P Q R ΛA ΛB ΛC = D.stateSum P Q R ΛA ΛB ΛC := by
  classical
  have := Fintype.ofFinite X
  rw [← TripleCode.value_ofCode,
    value_eq_toCode P Q R ΛA ΛB ΛC M (g := fun _ => g) fun c =>
      (Equiv.sigmaSubtype (β := fun _ => Fin g) c).symm]
  refine TripleCode.value_equiv P Q R ΛA ΛB ΛC (TripleCode.ofCode D) _ (Equiv.refl _)
    (Equiv.refl _) (Equiv.refl _) eAB eBC eCA (fun i => ?_) (fun i => ?_) (fun i => ?_)
    hAB hBC hCA
  · refine List.map_injective_iff.2 (forget_injective (show (2 : Fin 3) ≠ 1 by decide)) ?_
    refine (map_forget_curveWord (by decide) (M := M) (i := ⟨0, i⟩) (fun e => absurd e (show (0 : Fin 3) ≠ 2 by decide))
      fun e => absurd e (show (0 : Fin 3) ≠ 1 by decide)).trans ?_
    rw [List.map_map]
    refine (hA i).symm.trans (List.map_congr_left fun s _ => ?_)
    cases s <;> rfl
  · refine List.map_injective_iff.2 (forget_injective (show (2 : Fin 3) ≠ 0 by decide)) ?_
    refine (map_forget_curveWord (by decide) (M := M) (i := ⟨1, i⟩) (fun e => absurd e (show (1 : Fin 3) ≠ 2 by decide))
      fun e => absurd e (show (1 : Fin 3) ≠ 0 by decide)).trans ?_
    rw [List.map_map]
    refine (hB i).symm.trans (List.map_congr_left fun s _ => ?_)
    cases s <;> rfl
  · refine List.map_injective_iff.2 (forget_injective (show (0 : Fin 3) ≠ 1 by decide)) ?_
    refine (map_forget_curveWord (by decide) (M := M) (i := ⟨2, i⟩) (fun e => absurd e (show (2 : Fin 3) ≠ 0 by decide))
      fun e => absurd e (show (2 : Fin 3) ≠ 1 by decide)).trans ?_
    rw [List.map_map]
    refine (hC i).symm.trans (List.map_congr_left fun s _ => ?_)
    cases s <;> rfl

end Code

end Marking

end HandleCalculus

end
