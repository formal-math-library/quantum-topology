/-
Idempotents split among formal sums of shifted sl_2 ladders.
-/
import Canon.Lemmas.FoamCategories.Sl2.LadderDecomposition
import Canon.Lemmas.FoamCategories.Sl2.ZeroObject
import Canon.Lemmas.FoamCategories.TriangularKaroubi

/-!
# The hom categories of `sl_2` foams are idempotent complete

The ladders between two sequences of labels are sums of shifts of conjugates of cups above caps.
Between these, foams of degree zero are the integers or nothing and there are none of negative
degree, so the category of formal sums of shifted ladders is triangular and idempotents split.

## Main results

* `FoamCat.Sl2.isIdempotentComplete_foam`: the hom categories of `Foam m` are idempotent complete.
-/

open CategoryTheory CategoryTheory.Limits PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {a b : Bicategory.Shifted (FoamDiagrams m)}
  {f g h : Bicategory.Shifted.Hom a b}

/-- The morphism of shifted ladders of a combination of foams of the degree of the shifts. -/
def shiftedHom (f g : Bicategory.Shifted.Hom a b) {c : Cell m}
    (hc : c ∈ cellsDeg a.as.as f.hom.1 g.hom.1 (f.shift - g.shift)) : f ⟶ g :=
  ⟨Hom₂.mk relations c hc.1, mk_mem_grading_deg Gen.degree
    (fun x u v ρ h _ => relations_homogeneous x u v ρ h) hc.1 hc.2⟩

/-- Morphisms of shifted ladders agree when the foams agree. -/
theorem shiftedHom_eq_iff {c c' : Cell m}
    {hc : c ∈ cellsDeg a.as.as f.hom.1 g.hom.1 (f.shift - g.shift)}
    {hc' : c' ∈ cellsDeg a.as.as f.hom.1 g.hom.1 (f.shift - g.shift)} :
    shiftedHom f g hc = shiftedHom f g hc' ↔
      c - c' ∈ foamIdeal a.as.as f.hom.1 g.hom.1 :=
  Subtype.ext_iff.trans Hom₂.mk_eq_mk_iff

/-- Every morphism of shifted ladders is that of a combination of foams. -/
theorem exists_shiftedHom (η : f ⟶ g) :
    ∃ (c : Cell m) (hc : c ∈ cellsDeg a.as.as f.hom.1 g.hom.1 (f.shift - g.shift)),
      shiftedHom f g hc = η := by
  obtain ⟨c, hc, hd, e⟩ := (mem_grading_deg_iff Gen.degree
    (fun x u v ρ h _ => relations_homogeneous x u v ρ h)).1 η.2
  exact ⟨c, ⟨hc, hd⟩, Subtype.ext e⟩

/-- Composites are products. -/
theorem shiftedHom_comp {c c' : Cell m}
    (hc : c ∈ cellsDeg a.as.as f.hom.1 g.hom.1 (f.shift - g.shift))
    (hc' : c' ∈ cellsDeg a.as.as g.hom.1 h.hom.1 (g.shift - h.shift)) :
    shiftedHom f g hc ≫ shiftedHom g h hc' =
      shiftedHom f h (cellsDeg_of_eq (mul_mem_cellsDeg hc hc') (by ring)) :=
  Subtype.ext rfl

/-- The identity is one. -/
theorem shiftedHom_one (f : Bicategory.Shifted.Hom a b) :
    shiftedHom f f (cellsDeg_of_eq (one_mem_cellsDeg _ _) (sub_self _).symm) = 𝟙 f :=
  Subtype.ext rfl

/-- Sums of morphisms are sums. -/
theorem shiftedHom_add {c c' : Cell m}
    (hc : c ∈ cellsDeg a.as.as f.hom.1 g.hom.1 (f.shift - g.shift))
    (hc' : c' ∈ cellsDeg a.as.as f.hom.1 g.hom.1 (f.shift - g.shift)) :
    shiftedHom f g hc + shiftedHom f g hc' = shiftedHom f g (add_mem hc hc') :=
  Subtype.ext rfl

/-- Multiples of morphisms are multiples. -/
theorem shiftedHom_zsmul (n : ℤ) {c : Cell m}
    (hc : c ∈ cellsDeg a.as.as f.hom.1 g.hom.1 (f.shift - g.shift)) :
    n • shiftedHom f g hc = shiftedHom f g (Submodule.smul_mem _ n hc) :=
  Subtype.ext ((AddSubgroup.coe_zsmul _ _ _).trans rfl)

/-- The identities of shifts of isomorphic ladders factor through each other. -/
theorem exists_shifted_of_ladderIso {u v : a.as ⟶ b.as} (h : LadderIso a.as.as u.1 v.1) (r : ℤ) :
    ∃ (p : Bicategory.Shifted.Hom.mk u r ⟶ Bicategory.Shifted.Hom.mk v r)
      (q : Bicategory.Shifted.Hom.mk v r ⟶ Bicategory.Shifted.Hom.mk u r), p ≫ q = 𝟙 _ := by
  obtain ⟨α, hα, β, hβ, h1, -⟩ := h
  refine ⟨shiftedHom _ _ (c := α) (cellsDeg_of_eq hα (sub_self r).symm),
    shiftedHom _ _ (c := β) (cellsDeg_of_eq hβ (sub_self r).symm), ?_⟩
  rw [shiftedHom_comp, ← shiftedHom_one, shiftedHom_eq_iff]
  exact h1

/-- A split ladder's shifts factor through two shifts of its summand. -/
theorem exists_shifted_of_splitsTwo {u v : a.as ⟶ b.as} (h : SplitsTwo a.as.as u.1 v.1) (r : ℤ) :
    ∃ (p : Bicategory.Shifted.Hom.mk u r ⟶ Bicategory.Shifted.Hom.mk v (r - 1))
      (q : Bicategory.Shifted.Hom.mk v (r - 1) ⟶ Bicategory.Shifted.Hom.mk u r)
      (p' : Bicategory.Shifted.Hom.mk u r ⟶ Bicategory.Shifted.Hom.mk v (r + 1))
      (q' : Bicategory.Shifted.Hom.mk v (r + 1) ⟶ Bicategory.Shifted.Hom.mk u r),
      p ≫ q + p' ≫ q' = 𝟙 _ := by
  obtain ⟨α, hα, β, hβ, α', hα', β', hβ', -, -, -, -, h5⟩ := h
  refine ⟨shiftedHom _ _ (c := α) (cellsDeg_of_eq hα (sub_sub_cancel r 1).symm),
    shiftedHom _ _ (c := β) (cellsDeg_of_eq hβ (sub_sub_cancel_left r 1).symm),
    shiftedHom _ _ (c := α') (cellsDeg_of_eq hα' (sub_add_cancel_left r 1).symm),
    shiftedHom _ _ (c := β') (cellsDeg_of_eq hβ' (add_sub_cancel_left r 1).symm), ?_⟩
  rw [shiftedHom_comp, shiftedHom_comp, shiftedHom_add, ← shiftedHom_one, shiftedHom_eq_iff]
  exact h5

/-- Sequences of labels as objects. -/
abbrev labelObj (x : Option (Labels m)) : Bicategory.Shifted (FoamDiagrams m) :=
  ⟨PresentedBicategory.mk x⟩

/-- Shifted ladders between two sequences of labels. -/
abbrev ShiftedLadder (x y : Option (Labels m)) : Type :=
  Bicategory.Shifted.Hom (labelObj x) (labelObj y)

/-- A ladder with a shift. -/
abbrev shiftedLadder {x y : Option (Labels m)} (w : List (Rung m))
    (hw : wordAct Rung.act w x = y) (r : ℤ) : ShiftedLadder x y :=
  Bicategory.Shifted.Hom.mk (homMk w hw) r

section Generation

variable {ℓ ℓ' s t : Labels m} {P Q : List (Rung m)}

/-- Isomorphism of ladders of cups above caps. -/
def normalSetoid (s t : Labels m) : Setoid {N : List (Rung m) // NormalLadder s t N} where
  r N N' := LadderIso (some s) N.1 N'.1
  iseqv := ⟨fun _ => LadderIso.refl _ _, LadderIso.symm, LadderIso.trans⟩

/-- The classes of ladders of cups above caps. -/
abbrev NormalClass (s t : Labels m) : Type := Quotient (normalSetoid s t)

/-- A ladder conjugated back from sorted labels. -/
abbrev conjWord (P Q w : List (Rung m)) : List (Rung m) := revWord Q ++ w ++ P

/-- Conjugation keeps isomorphisms. -/
theorem LadderIso.conj {v w : List (Rung m)} (hP : Sorting ℓ s P)
    (h : LadderIso (some s) v w) : LadderIso (some ℓ) (conjWord P Q v) (conjWord P Q w) := by
  have h' := (h.whisk_right P hP.inversePair.act).whisk_left (revWord Q)
  simp only [conjWord, List.append_assoc]
  exact h'

/-- Conjugation keeps splittings. -/
theorem SplitsTwo.conj {v w : List (Rung m)} (hP : Sorting ℓ s P)
    (h : SplitsTwo (some s) v w) : SplitsTwo (some ℓ) (conjWord P Q v) (conjWord P Q w) := by
  have h' := (h.whisk_right P hP.inversePair.act).whisk_left (revWord Q)
  simp only [conjWord, List.append_assoc]
  exact h'

/-- The ladders of a class, conjugated back. -/
theorem wordAct_conjWord (hP : Sorting ℓ s P) (hQ : Sorting ℓ' t Q) {w : List (Rung m)}
    (hw : wordAct Rung.act w (some s) = some t) :
    wordAct Rung.act (conjWord P Q w) (some ℓ) = some ℓ' :=
  wordAct_append_of_eq hP.inversePair.act (wordAct_append_of_eq hw hQ.inversePair.act')

variable (hP : Sorting ℓ s P) (hQ : Sorting ℓ' t Q)

/-- The indecomposable shifted ladders. -/
def normalObj (i : NormalClass s t × ℤ) : ShiftedLadder (some ℓ) (some ℓ') :=
  shiftedLadder (conjWord P Q (Quotient.out i.1).1)
    (wordAct_conjWord hP hQ (Quotient.out i.1).2.act) i.2

/-- The shifts of a conjugate of a ladder that reduces are sums through the indecomposables. -/
theorem one_mem_sumsThrough_of_reduces {v : List (Rung m)} (hR : Reduces s t v) :
    ∀ (hv : wordAct Rung.act (conjWord P Q v) (some ℓ) = some ℓ') (r : ℤ),
      𝟙 (shiftedLadder (conjWord P Q v) hv r) ∈
        sumsThrough (normalObj hP hQ) (shiftedLadder (conjWord P Q v) hv r) := by
  induction hR with
  | @normal v N hN hi =>
    intro hv r
    let c : NormalClass s t := Quotient.mk _ ⟨N, hN⟩
    have hrep : LadderIso (some s) v (Quotient.out c).1 :=
      hi.trans (Quotient.exact (Quotient.out_eq c)).symm
    obtain ⟨p, q, e⟩ := exists_shifted_of_ladderIso (a := labelObj (some ℓ))
      (b := labelObj (some ℓ')) (u := homMk _ hv)
      (v := homMk _ (wordAct_conjWord hP hQ (Quotient.out c).2.act)) (hrep.conj hP) r
    exact AddSubmonoid.subset_closure ⟨(c, r), p, q, e⟩
  | @split v w hsp hw ih =>
    intro hv r
    obtain ⟨p, q, p', q', e⟩ := exists_shifted_of_splitsTwo (a := labelObj (some ℓ))
      (b := labelObj (some ℓ')) (u := homMk _ hv)
      (v := homMk _ (wordAct_conjWord hP hQ hw.live.1)) (hsp.conj hP) r
    have h := add_mem (comp_mem_sumsThrough (ih _ (r - 1)) p q)
      (comp_mem_sumsThrough (ih _ (r + 1)) p' q')
    rw [Category.id_comp, Category.id_comp, e] at h
    exact h

/-- The identity of every shifted ladder is a sum through the indecomposable ones. -/
theorem one_mem_sumsThrough_normalObj (w : List (Rung m))
    (hw : wordAct Rung.act w (some ℓ) = some ℓ') (r : ℤ) :
    𝟙 (shiftedLadder w hw r) ∈ sumsThrough (normalObj hP hQ) (shiftedLadder w hw r) := by
  have hw' : wordAct Rung.act (Q ++ w ++ revWord P) (some s) = some t :=
    wordAct_append_of_eq hP.inversePair.act' (wordAct_append_of_eq hw hQ.inversePair.act)
  have hiso : LadderIso (some ℓ) w (conjWord P Q (Q ++ w ++ revWord P)) := by
    have a1 := (hQ.inversePair.iso.whisk_right (x := some ℓ) (w ++ (revWord P ++ P))
      (wordAct_append_of_eq (wordAct_append_of_eq hP.inversePair.act hP.inversePair.act') hw))
    have a2 := hP.inversePair.iso.whisk_left w
    simp only [conjWord, List.append_assoc, List.nil_append, List.append_nil] at a1 a2 ⊢
    exact (a1.trans a2).symm
  obtain ⟨p, q, e⟩ := exists_shifted_of_ladderIso (a := labelObj (some ℓ))
    (b := labelObj (some ℓ')) (u := homMk w hw)
    (v := homMk _ (wordAct_conjWord hP hQ hw')) hiso r
  have h := comp_mem_sumsThrough
    (one_mem_sumsThrough_of_reduces hP hQ (exists_reduces hw hP hQ) _ r) p q
  rw [Category.id_comp, e] at h
  exact h

include hP hQ in
/-- Conjugates of cups above caps: no negative degrees, nothing in degree zero between different
classes, the multiples of one from each to itself. -/
theorem normalObj_hom (c c' : NormalClass s t) :
    (∀ d < 0, Vanishes (some ℓ) (conjWord P Q c.out.1) (conjWord P Q c'.out.1) d) ∧
      (c ≠ c' → Vanishes (some ℓ) (conjWord P Q c.out.1) (conjWord P Q c'.out.1) 0) ∧
      EndScalar (some ℓ) (conjWord P Q c.out.1) ∧
      ∀ n : ℤ, n • (1 : Cell m) ∈ foamIdeal (some ℓ) (conjWord P Q c.out.1) (conjWord P Q c.out.1) →
        n = 0 := by
  have act : ∀ {e : NormalClass s t}, wordAct Rung.act (e.out.1 ++ P) (some ℓ) = some t :=
    fun {e} => wordAct_append_of_eq hP.inversePair.act e.out.2.act
  have conj : ∀ {e e' : NormalClass s t} {d : ℤ}, Vanishes (some s) e.out.1 e'.out.1 d →
      Vanishes (some ℓ) (conjWord P Q e.out.1) (conjWord P Q e'.out.1) d := by
    intro e e' d h
    simp only [conjWord, List.append_assoc]
    exact hQ.inversePair.symm.vanishes_whisk_left act act (hP.inversePair.vanishes_whisk_right h)
  refine ⟨fun d hd => conj ((normalLadder_hom c.out.2 c'.out.2).1 d hd), fun hne => ?_, ?_, ?_⟩
  · rcases (normalLadder_hom c.out.2 c'.out.2).2.2 with h | h
    · exact conj h
    · exact absurd (by rw [← c.out_eq, ← c'.out_eq]; exact Quotient.sound h) hne
  · simp only [conjWord, List.append_assoc]
    exact (hQ.inversePair.symm.cyclic_whisk_left act act (hP.inversePair.cyclic_whisk_right
      (normalLadder_hom c.out.2 c.out.2).2.1)).endScalar
  · intro n hn
    refine c.out.2.eq_zero_of_smul_one ?_
    refine hP.inversePair.mem_foamIdeal_of_whisk_right
      (Submodule.smul_mem _ n (one_mem_cells _ _)) ?_
    rw [map_zsmul, map_one]
    refine hQ.inversePair.symm.mem_foamIdeal_of_whisk_left act
      (Submodule.smul_mem _ n (one_mem_cells _ _)) ?_
    rw [map_zsmul, map_one]
    simpa only [conjWord, List.append_assoc] using hn

end Generation

section Triangular

variable {ℓ ℓ' s t : Labels m} {P Q : List (Rung m)} (hP : Sorting ℓ s P) (hQ : Sorting ℓ' t Q)

/-- The endomorphisms of an indecomposable are the integers. -/
theorem bijective_smul_one_normalObj (i : NormalClass s t × ℤ) :
    Function.Bijective fun n : ℤ => n • 𝟙 ((Mat_.embedding _).obj (normalObj hP hQ i)) := by
  obtain ⟨-, -, hsc, hfree⟩ := normalObj_hom hP hQ i.1 i.1
  refine ⟨fun n k e => ?_, fun g => ?_⟩
  · have e' : n • 𝟙 (normalObj hP hQ i) = k • 𝟙 (normalObj hP hQ i) := by
      apply (Mat_.embedding _).map_injective
      simpa only [Functor.map_zsmul, CategoryTheory.Functor.map_id] using e
    rw [← shiftedHom_one, shiftedHom_zsmul, shiftedHom_zsmul, shiftedHom_eq_iff,
      ← sub_smul] at e'
    exact sub_eq_zero.1 (hfree _ e')
  · obtain ⟨g, rfl⟩ := (Mat_.embedding _).map_surjective g
    obtain ⟨c, hc, rfl⟩ := exists_shiftedHom g
    obtain ⟨n, hn⟩ := hsc c (cellsDeg_of_eq hc (sub_self _))
    refine ⟨n, ?_⟩
    simp only [← CategoryTheory.Functor.map_id, ← Functor.map_zsmul]
    congr 1
    rw [← shiftedHom_one, shiftedHom_zsmul, eq_comm, shiftedHom_eq_iff]
    exact hn

/-- A nonzero morphism between different indecomposables lowers the shift. -/
theorem normalObj_triangular {i j : NormalClass s t × ℤ} (hne : i ≠ j) (hle : -j.2 ≤ -i.2)
    (g : (Mat_.embedding _).obj (normalObj hP hQ i) ⟶
      (Mat_.embedding _).obj (normalObj hP hQ j)) : g = 0 := by
  obtain ⟨c, r⟩ := i
  obtain ⟨c', r'⟩ := j
  obtain ⟨g, rfl⟩ := (Mat_.embedding _).map_surjective g
  obtain ⟨e, he, rfl⟩ := exists_shiftedHom g
  obtain ⟨hneg, hzero, -, -⟩ := normalObj_hom hP hQ c c'
  have hmem : e ∈ foamIdeal (some ℓ) (conjWord P Q c.out.1) (conjWord P Q c'.out.1) := by
    rcases (show r - r' < 0 ∨ r - r' = 0 by simp only at hle; omega) with h | h
    · exact hneg _ h he
    · exact hzero (fun e => hne (by rw [e, sub_eq_zero.1 h])) (cellsDeg_of_eq he h)
  have : shiftedHom (normalObj hP hQ (c, r)) (normalObj hP hQ (c', r')) he = 0 :=
    Subtype.ext (Hom₂.mk_eq_zero_iff.2 hmem)
  rw [this, Functor.map_zero]

end Triangular

/-- **The hom categories of `sl_2` foams are idempotent complete.** -/
theorem isIdempotentComplete_foam (a b : Foam m) : IsIdempotentComplete (a ⟶ b) := by
  obtain ⟨⟨x, -⟩⟩ := a
  obtain ⟨⟨y, -⟩⟩ := b
  have of_isZero (hz : ∀ X : Mat_ (ShiftedLadder x y), IsZero X) :
      IsIdempotentComplete (Mat_ (ShiftedLadder x y)) :=
    ⟨fun X p _ => ⟨X, 𝟙 X, 𝟙 X, by simp, (hz X).eq_of_src _ _⟩⟩
  show IsIdempotentComplete (Mat_ (ShiftedLadder x y))
  rcases y with _ | ℓ'
  · exact of_isZero fun X => isZero_formalSum_of_act_eq_none (fun _ _ _ => le_rfl) X rfl
  rcases x with _ | ℓ
  · refine of_isZero fun X => (IsZero.iff_id_eq_zero X).2 ?_
    ext i
    have h : wordAct Rung.act (X.X i).hom.1 none = some ℓ' := (X.X i).hom.2
    rw [wordAct_none] at h
    simp at h
  obtain ⟨s, P, hP⟩ := exists_sorting ℓ
  obtain ⟨t, Q, hQ⟩ := exists_sorting ℓ'
  exact isIdempotentComplete_of_triangular
    (fun i : NormalClass s t × ℤ => (Mat_.embedding _).obj (normalObj hP hQ i)) (fun i => -i.2)
    (bijective_smul_one_normalObj hP hQ)
    (fun _ _ hne hle g => normalObj_triangular hP hQ hne hle g)
    (one_mem_sumsThrough_mat fun Y =>
      one_mem_sumsThrough_normalObj hP hQ Y.hom.1 Y.hom.2 Y.shift)

end FoamCat.Sl2
