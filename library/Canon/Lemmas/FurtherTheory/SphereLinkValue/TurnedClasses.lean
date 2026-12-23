import Canon.Lemmas.FurtherTheory.SphereLinkValue.TurnedTangles
import Canon.Lemmas.Tangle.Coloured.ValueRules
import Canon.Lemmas.Tangle.FramedRelations

/-!
# Classes of framed tangles with some components run backwards

The components of a class of framed tangles without closed components are marked at their ends.
Running the marked ones backwards gives a class that does not depend on the member, compatibly with
composites and tensor products; a crossing, a cup and a cap give a crossing, a cup and a cap.

## Main definitions and results

* `FurtherTheory.IsTurned`: a class is another one with some components run backwards.
* `FurtherTheory.IsTurned.comp`, `FurtherTheory.IsTurned.tensor`: composites and tensor products.
-/

open Set TangleB

namespace FurtherTheory

variable {a : ℕ} {u v w z u' v' w' z' : List Bool}

/-- The words of the lines after components are run backwards. -/
theorem faceWord_turn {T : FramedTangleB a 0} {κ : ℝ × ℝ × ℝ → Bool}
    (hκ : T.toTangleB.IsColouring κ) (top : Bool) :
    (turn T κ).toTangleB.faceWord top =
      List.zipWith xor ((T.toTangleB.ptWord κ top).map Prod.fst) (T.toTangleB.faceWord top) := by
  rw [← T.toTangleB.ptWord_map_snd κ top, ← ptWord_map_snd _ (fun _ => ()) top, ptWord_turn hκ,
    List.map_map]
  have e := T.toTangleB.ptWord_comp κ (fun b => (b, ())) top
  rw [show (fun p => (κ p, ())) = (fun b => (b, ())) ∘ κ from rfl, e, List.map_map]
  generalize T.toTangleB.ptWord κ top = L
  induction L with
  | nil => rfl
  | cons x L ih => exact congrArg _ ih

/-- The class `f'` is the class `f`, without closed components, with the components run backwards
whose ends have the flag `true` in the lists `α` and `β` of flags of the ends on the lower and on
the upper line. -/
def IsTurned (f : FramedHom v w) (α β : List Bool) (f' : FramedHom v' w') : Prop :=
  ∃ (a : ℕ) (T : FramedTangleB a 0) (κ : ℝ × ℝ × ℝ → Bool), f.IsClassOf T ∧
    T.toTangleB.IsColouring κ ∧ (T.toTangleB.ptWord κ false).map Prod.fst = α ∧
    (T.toTangleB.ptWord κ true).map Prod.fst = β ∧ f'.IsClassOf (turn T κ)

variable {f : FramedHom u v} {g : FramedHom v w} {f' : FramedHom u' v'} {α β γ : List Bool}

/-- The directions of a turned class. -/
theorem IsTurned.words (h : IsTurned f α β f') :
    u' = List.zipWith xor α u ∧ v' = List.zipWith xor β v := by
  obtain ⟨a, T, κ, ⟨⟨hb, ht⟩, -⟩, hκ, rfl, rfl, ⟨⟨hb', ht'⟩, -⟩⟩ := h
  exact ⟨hb'.symm.trans ((faceWord_turn hκ false).trans (congrArg _ hb)),
    ht'.symm.trans ((faceWord_turn hκ true).trans (congrArg _ ht))⟩

/-- Every member of a class, with the components run backwards that have the flag `true`, is a
member of the turned class. -/
theorem IsTurned.isClassOf (h : IsTurned f α β f') {T : FramedTangleB a 0} (hT : f.IsClassOf T)
    {κ : ℝ × ℝ × ℝ → Bool} (hκ : T.toTangleB.IsColouring κ)
    (hα : (T.toTangleB.ptWord κ false).map Prod.fst = α)
    (hβ : (T.toTangleB.ptWord κ true).map Prod.fst = β) : f'.IsClassOf (turn T κ) := by
  obtain ⟨a', T', κ', hT', hκ', hα', hβ', hf'⟩ := h
  obtain ⟨rfl, -⟩ := hT.components hT'
  have e := hT'.freeEndIsotopic hT
  refine hf'.of_freeEndIsotopic (e.transfer rfl rfl (T'.pairs_reverse _ _).symm rfl rfl
    (T.pairs_reverse _ _).symm ?_ ?_)
  · refine (faceWord_turn hκ' false).trans (Eq.trans ?_ (faceWord_turn hκ false).symm)
    rw [hα, hα']
    exact congrArg _ (hT'.1.1.trans hT.1.1.symm)
  · refine (faceWord_turn hκ' true).trans (Eq.trans ?_ (faceWord_turn hκ true).symm)
    rw [hβ, hβ']
    exact congrArg _ (hT'.1.2.trans hT.1.2.symm)

/-- **Turned classes of a composite.** -/
theorem IsTurned.comp {g' : FramedHom v' w'} {h : FramedHom u w} (hf : IsTurned f α β f')
    (hg : IsTurned g β γ g') (hh : f.IsComp g h) (hN : h.NoCircles) :
    ∃ h' : FramedHom u' w', IsTurned h α γ h' ∧ f'.IsComp g' h' := by
  obtain ⟨a₁, c₁, a₂, c₂, a, c, S, T, U, hS, hT, hU, hP⟩ := hh
  obtain ⟨a', U', hU'⟩ := hN
  obtain ⟨-, rfl⟩ := hU'.components hU
  obtain ⟨rfl, rfl⟩ := hP.1.circles_eq_zero
  have hA : S.toTangleB.Admits α β := by
    obtain ⟨b, T₀, κ, h1, h2, h3, h4, -⟩ := hf
    exact hS.admits_iff.1 ⟨b, 0, T₀, h1, κ, h2, h3, h4⟩
  have hB : T.toTangleB.Admits β γ := by
    obtain ⟨b, T₀, κ, h1, h2, h3, h4, -⟩ := hg
    exact hT.admits_iff.1 ⟨b, 0, T₀, h1, κ, h2, h3, h4⟩
  obtain ⟨κ₂, hκ₂, ha, hb⟩ := hA
  obtain ⟨κ₁, hκ₁, hb', hc⟩ := hB
  obtain ⟨κ, hκ, hk2, hk1⟩ := hP.1.exists_isColouring hκ₁ hκ₂ (hb'.trans hb.symm)
  have hp := isProduct_turn hP hκ
  have h2 : f'.IsClassOf (turn S κ) := hf.isClassOf hS (hP.1.isColouring_lower hκ)
    ((congrArg _ (ptWord_congr _ hk2 _)).trans ha) ((congrArg _ (ptWord_congr _ hk2 _)).trans hb)
  have h1 : g'.IsClassOf (turn T fun p => κ (p + (0, 0, S.height))) :=
    hg.isClassOf hT (hP.1.isColouring_upper hκ)
      ((congrArg _ (ptWord_congr _ hk1 _)).trans hb') ((congrArg _ (ptWord_congr _ hk1 _)).trans hc)
  have hE : (turn U κ).HasEnds u' w' :=
    ⟨hp.1.botWord_eq.trans h2.1.1, hp.1.topWord_eq.trans h1.1.2⟩
  refine ⟨FramedHom.mk _ hE, ⟨_, U, κ, hU, hκ, ?_, ?_, FramedHom.isClassOf_mk _ _⟩,
    ⟨_, _, _, _, _, _, _, _, _, h2, h1, FramedHom.isClassOf_mk _ _, hp⟩⟩
  · rw [hP.1.ptWord_bot, ptWord_congr _ hk2, ha]
  · rw [hP.1.ptWord_top, ptWord_congr _ hk1, hc]

variable {α' β' : List Bool}

/-- **Turned classes of a tensor product.** -/
theorem IsTurned.tensor {g : FramedHom w z} {g' : FramedHom w' z'}
    {h : FramedHom (u ++ w) (v ++ z)} (hf : IsTurned f α β f')
    (hg : IsTurned g α' β' g') (hh : f.IsTensor g h) (hN : h.NoCircles) :
    ∃ h' : FramedHom (u' ++ w') (v' ++ z'),
      IsTurned h (α ++ α') (β ++ β') h' ∧ f'.IsTensor g' h' := by
  obtain ⟨a₁, c₁, a₂, c₂, a, c, S, T, U, hS, hT, hU, hP⟩ := hh
  obtain ⟨a', U', hU'⟩ := hN
  obtain ⟨-, rfl⟩ := hU'.components hU
  obtain ⟨rfl, rfl⟩ := hP.1.circles_eq_zero
  have hA : S.toTangleB.Admits α β := by
    obtain ⟨b, T₀, κ, h1, h2, h3, h4, -⟩ := hf
    exact hS.admits_iff.1 ⟨b, 0, T₀, h1, κ, h2, h3, h4⟩
  have hB : T.toTangleB.Admits α' β' := by
    obtain ⟨b, T₀, κ, h1, h2, h3, h4, -⟩ := hg
    exact hT.admits_iff.1 ⟨b, 0, T₀, h1, κ, h2, h3, h4⟩
  obtain ⟨κ₁, hκ₁, ha, hb⟩ := hA
  obtain ⟨κ₂, hκ₂, ha', hb'⟩ := hB
  obtain ⟨κ, hκ, hk1, hk2⟩ := hP.1.exists_isColouring hκ₁ hκ₂
  have hp := isTensor_turn hP hκ
  have h1 : f'.IsClassOf (turn S κ) := hf.isClassOf hS (hP.1.isColouring_left hκ)
    ((congrArg _ (ptWord_congr _ hk1 _)).trans ha) ((congrArg _ (ptWord_congr _ hk1 _)).trans hb)
  have h2 : g'.IsClassOf (turn T fun p => κ (p + (S.width, 0, 0))) :=
    hg.isClassOf hT (hP.1.isColouring_right hκ)
      ((congrArg _ (ptWord_congr _ hk2 _)).trans ha')
      ((congrArg _ (ptWord_congr _ hk2 _)).trans hb')
  have hE : (turn U κ).HasEnds (u' ++ w') (v' ++ z') :=
    ⟨hp.1.botWord_eq.trans (congrArg₂ _ h1.1.1 h2.1.1),
      hp.1.topWord_eq.trans (congrArg₂ _ h1.1.2 h2.1.2)⟩
  refine ⟨FramedHom.mk _ hE, ⟨_, U, κ, hU, hκ, ?_, ?_, FramedHom.isClassOf_mk _ _⟩,
    ⟨_, _, _, _, _, _, _, _, _, h1, h2, FramedHom.isClassOf_mk _ _, hp⟩⟩
  · rw [hP.1.ptWord_eq, ptWord_congr _ hk1, ptWord_congr _ hk2, List.map_append, ha, ha']
  · rw [hP.1.ptWord_eq, ptWord_congr _ hk1, ptWord_congr _ hk2, List.map_append, hb, hb']

/-- A class whose members have blackboard framings is turned into the class of the tangle with the
same image and the other directions. -/
theorem isTurned_of_isBlackboard {a b : ℕ} {T : FramedTangleB a 0} {T' : FramedTangleB b 0}
    (hab : a = b) (hT : T.IsBlackboard) (hT' : T'.IsBlackboard)
    (e : T.width = T'.width ∧ T.height = T'.height ∧ T.carrier = T'.carrier)
    (hf : f.IsClassOf T) (hf' : f'.IsClassOf T') (hA : f.Admits α β)
    (hu : u' = List.zipWith xor α u) (hv : v' = List.zipWith xor β v) : IsTurned f α β f' := by
  subst hab
  obtain ⟨κ, hκ, hα, hβ⟩ := hf.admits_iff.1 hA
  refine ⟨_, T, κ, hf, hκ, hα, hβ, hf'.of_freeEndIsotopic ?_⟩
  have h := FramedTangleB.isReparam_reverse_of_pairs_eq_of_words (V := T) (V' := T')
    (fun i => κ (T.arc i 0)) (fun j => κ (T.circle j 0)) e.1 e.2.1
    (FramedTangleB.pairs_eq_of_isBlackboard_of_carrier_eq hT hT' e.2.2) ?_ ?_
  · exact h.symm.fixedEndIsotopic.isotopic.freeEndIsotopic
  · refine (hf'.1.1.trans hu).trans (Eq.trans ?_ (faceWord_turn hκ false).symm)
    rw [hα]
    exact congrArg _ hf.1.1.symm
  · refine (hf'.1.2.trans hv).trans (Eq.trans ?_ (faceWord_turn hκ true).symm)
    rw [hβ]
    exact congrArg _ hf.1.2.symm

/-- A crossing turned. -/
theorem isTurned_crossing (p s t b c : Bool) :
    IsTurned (FramedHom.crossing p s t) [b, c] [c, b]
      (FramedHom.crossing p (xor b s) (xor c t)) :=
  isTurned_of_isBlackboard rfl ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
    ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩ (crossing_image_eq _ _ _ _ _) (FramedHom.isClassOf_mk _ _)
    (FramedHom.isClassOf_mk _ _) ((RibbonCat.admits_genClass_iff (.box (p, s, t))).2
      ⟨b, c, rfl, rfl⟩) rfl rfl

/-- A cup turned. -/
theorem isTurned_cup (s b : Bool) :
    IsTurned (FramedHom.cup s) [] [b, b] (FramedHom.cup (xor b s)) :=
  isTurned_of_isBlackboard rfl ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
    ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩ (cup_image_eq _ _) (FramedHom.isClassOf_mk _ _)
    (FramedHom.isClassOf_mk _ _) ((RibbonCat.admits_genClass_iff (.cup s)).2 ⟨b, rfl, rfl⟩) rfl
    (by cases b <;> cases s <;> rfl)

/-- A cap turned. -/
theorem isTurned_cap (s b : Bool) :
    IsTurned (FramedHom.cap s) [b, b] [] (FramedHom.cap (xor b s)) :=
  isTurned_of_isBlackboard rfl ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
    ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩ (cap_image_eq _ _) (FramedHom.isClassOf_mk _ _)
    (FramedHom.isClassOf_mk _ _) ((RibbonCat.admits_genClass_iff (.cap s)).2 ⟨b, rfl, rfl⟩)
    (by cases b <;> cases s <;> rfl) rfl

/-- The points of vertical strands. -/
theorem mem_carrier_strands (w : List Bool) (p : ℝ × ℝ × ℝ) :
    p ∈ (TangleB.strands w).carrier ↔
      (∃ i < w.length, p.1 = 1 / 2 + i) ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc (0 : ℝ) 1 := by
  have hc : (⋃ j, range ((TangleB.strands w).circle j)) = ∅ := iUnion_of_empty _
  rw [carrier, hc, union_empty, mem_iUnion]
  constructor
  · rintro ⟨i, t, ht, rfl⟩
    refine ⟨⟨i, i.2, rfl⟩, rfl, ?_⟩
    show (if w.get i then 1 * (1 - t) else 1 * t) ∈ _
    split_ifs <;> constructor <;> linarith [ht.1, ht.2]
  · rintro ⟨⟨i, hi, h1⟩, h2, h3⟩
    refine ⟨⟨i, hi⟩, if w.get ⟨i, hi⟩ then 1 - p.2.2 else p.2.2, ?_,
      Prod.ext h1.symm (Prod.ext h2.symm ?_)⟩
    · split_ifs <;> constructor <;> linarith [h3.1, h3.2]
    · show (if w.get ⟨i, hi⟩ then 1 * (1 - _) else 1 * _) = _
      split_ifs <;> ring

/-- Vertical strands turned. -/
theorem isTurned_strands (v : List Bool) (h : α.length = v.length) :
    IsTurned (FramedHom.strands v) α α (FramedHom.strands (List.zipWith xor α v)) := by
  have hl : (List.zipWith xor α v).length = v.length := by simp [h]
  refine isTurned_of_isBlackboard hl.symm ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
    ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩ ⟨?_, rfl, ?_⟩ (FramedHom.isClassOf_mk _ _)
    (FramedHom.isClassOf_mk _ _) ((FramedHom.admits_strands_iff v).2 ⟨rfl, h⟩) rfl rfl
  · show max 1 (v.length : ℝ) = max 1 ((List.zipWith xor α v).length : ℝ)
    rw [hl]
  · ext p
    exact (mem_carrier_strands _ p).trans ((by rw [hl]) : _ ↔ _) |>.trans
      (mem_carrier_strands _ p).symm

/-- The colours of the ends stay when components are run backwards. -/
theorem IsTurned.admits_iff {S : Type*} (h : IsTurned f α β f') {σ τ : List S} :
    f'.Admits σ τ ↔ f.Admits σ τ := by
  obtain ⟨a, T, κ, hf, hκ, -, -, hf'⟩ := h
  have e : ∀ (κ' : ℝ × ℝ × ℝ → S) (top : Bool), ((turn T κ).toTangleB.ptWord κ' top).map Prod.fst =
      (T.toTangleB.ptWord κ' top).map Prod.fst := by
    intro κ' top
    rw [ptWord_turn hκ, List.map_map]
    have e := T.toTangleB.ptWord_comp (fun p => (κ p, κ' p)) Prod.snd top
    rw [show κ' = Prod.snd ∘ fun p => (κ p, κ' p) from rfl, e, List.map_map]
    rfl
  rw [hf.admits_iff, hf'.admits_iff]
  exact exists_congr fun κ' => and_congr isColouring_turn (by rw [e, e])

/-- A class is turned back. -/
theorem IsTurned.symm (h : IsTurned f α β f') : IsTurned f' α β f := by
  obtain ⟨a, T, κ, hf, hκ, hα, hβ, hf'⟩ := h
  have e : ∀ top, ((turn T κ).toTangleB.ptWord κ top).map Prod.fst =
      (T.toTangleB.ptWord κ top).map Prod.fst := by
    intro top
    rw [ptWord_turn hκ, List.map_map]
    have e := T.toTangleB.ptWord_comp (fun p => (κ p, κ p)) Prod.snd top
    rw [show T.toTangleB.ptWord κ top = T.toTangleB.ptWord (Prod.snd ∘ fun p => (κ p, κ p)) top
      from rfl, e, List.map_map]
    rfl
  refine ⟨a, turn T κ, κ, hf', isColouring_turn.2 hκ, (e _).trans hα, (e _).trans hβ, ?_⟩
  have hi : ∀ i, κ ((turn T κ).arc i 0) = κ (T.arc i 0) := fun i =>
    hκ.1 i _ (revParam_mem_Icc _ (left_mem_Icc.2 zero_le_one))
  have ht : turn (turn T κ) κ = T := by
    refine FramedTangleB.ext_of (TangleB.ext_of rfl rfl (fun i t => ?_) fun j => j.elim0)
      (fun i t => ?_) fun j => j.elim0
    · show T.arc i (revParam (κ (T.arc i 0)) (revParam (κ ((turn T κ).arc i 0)) t)) = _
      rw [hi, revParam_revParam]
    · show T.arcFrame i (revParam (κ (T.arc i 0)) (revParam (κ ((turn T κ).arc i 0)) t)) = _
      rw [hi, revParam_revParam]
  rw [ht]
  exact hf

end FurtherTheory
