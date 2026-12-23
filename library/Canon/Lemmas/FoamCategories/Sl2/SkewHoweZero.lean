/-
Words of U-dot, their ladders and the ladders that leave the labels.
-/
import Canon.FoamCategories.Sl2.SkewHoweRepresentation
import Canon.Lemmas.KacMoody.DividedPowerObject
import Canon.Lemmas.FoamCategories.Sl2.ZeroObject

/-!
# Words in `E_i` and `F_i` and their ladders

A word in the `E_i` and `F_i` moves a weight as its ladder of rungs labelled `1` moves the labels,
as long as the ladder does not leave the labels `0`, `1`, `2`. Three rungs labelled `1` in one
direction at one node always leave them.

* `FoamCat.Sl2.wordObj`: a word with a shift as a 1-morphism of `U̇`.
* `FoamCat.Sl2.ofWeight_wordAct`: the labels that a ladder reaches.
* `FoamCat.Sl2.wordAct_replicate_eq_none`: three rungs in one direction leave the labels.
-/

open CategoryTheory Bicategory Limits PresentedBicategory Idempotents

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {N : ℕ}

/-- A weight as an object of the formal sums of shifted 1-morphisms. -/
abbrev sumsObj (lam : Fin (m - 1) → ℤ) : FormalSums (Shifted (SlDiagrams ℤ m)) :=
  (Shifted.mk (KacMoody.U.obj ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) lam) :
    Shifted (SlDiagrams ℤ m))

/-- The word `p` with the shift `t` as a 1-morphism of `U̇`. -/
def wordObj (lam mu : Fin (m - 1) → ℤ) (p : List (KacMoody.Letter (Fin (m - 1))))
    (hp : wordAct (KacMoody.act (slRoot m)) p lam = mu) (t : ℤ) :
    UdotSl.obj m lam ⟶ UdotSl.obj m mu :=
  (toKaroubi _).obj (Shifted.oneSum
    (a := sumsObj lam)
    (b := sumsObj mu)
    (Shifted.Hom.mk (homMk p hp) t))

/-- Two words compose to the concatenated word. -/
theorem nonempty_wordObj_comp (lam mu nu : Fin (m - 1) → ℤ)
    (p q : List (KacMoody.Letter (Fin (m - 1))))
    (hp : wordAct (KacMoody.act (slRoot m)) p lam = mu)
    (hq : wordAct (KacMoody.act (slRoot m)) q mu = nu) (t u : ℤ) :
    Nonempty (wordObj lam mu p hp t ≫ wordObj mu nu q hq u ≅
      wordObj lam nu (q ++ p) (wordAct_append_of_eq hp hq) (t + u)) := by
  let x := Shifted.oneSum
    (a := sumsObj lam)
    (b := sumsObj mu)
    (Shifted.Hom.mk (homMk p hp) t)
  let y := Shifted.oneSum
    (a := sumsObj mu)
    (b := sumsObj nu)
    (Shifted.Hom.mk (homMk q hq) u)
  let z := Shifted.oneSum
    (a := sumsObj lam)
    (b := sumsObj nu)
    (Shifted.Hom.mk (homMk (q ++ p) (wordAct_append_of_eq hp hq)) (t + u))
  have e : x ≫ y ≅ z := by
    refine ⟨fun _ _ => 𝟙 _, fun _ _ => 𝟙 _, ?_, ?_⟩ <;> funext i j
    · show ∑ _z : PUnit, 𝟙 _ ≫ 𝟙 _ = _
      rw [Fintype.sum_unique, Category.id_comp]
      obtain ⟨⟨⟩, ⟨⟩⟩ := i
      obtain ⟨⟨⟩, ⟨⟩⟩ := j
      exact (Mat_.id_apply_self (x ≫ y) (PUnit.unit, PUnit.unit)).symm
    · show ∑ _z : PUnit × PUnit, 𝟙 _ ≫ 𝟙 _ = _
      rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique, Category.id_comp]
      obtain ⟨⟩ := i
      obtain ⟨⟩ := j
      exact (Mat_.id_apply_self z PUnit.unit).symm
  have h : wordObj lam mu p hp t ≫ wordObj mu nu q hq u =
      ((toKaroubi _).obj (x ≫ y) : UdotSl.obj m lam ⟶ UdotSl.obj m nu) :=
    Karoubi.ext rfl (by
      simp only [LocalIdempotentCompletion.comp_p, wordObj, hcomp₂]
      erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp]
      rfl)
  exact ⟨eqToIso h ≪≫ (toKaroubi _).mapIso e⟩

/-- The idempotent of one letter with exponent `1` is the identity. -/
theorem seqIdem_single (lam : Fin (m - 1) → ℤ) (e : ℤˣ) (i : Fin (m - 1)) :
    KacMoody.seqIdem (Ex := KacMoody.LeftGen (Fin (m - 1)) (Fin (m - 1) → ℤ)) ℤ (slRoot m) lam
      [(e, i, 1)] [] = 1 := by
  simp [KacMoody.seqIdem, KacMoody.blockIdem, KacMoody.longCross, KacMoody.stairDots,
    KacMoody.plainWord, List.range_succ]
  exact one_smul _ _

/-- One letter is its first divided power. -/
theorem dividedPower_single (lam mu : Fin (m - 1) → ℤ) (e : ℤˣ) (i : Fin (m - 1))
    (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(e, i, 1)] = mu)
    (hp : wordAct (KacMoody.act (slRoot m)) [(e, i)] lam = mu) :
    Nonempty (UdotSl.dividedPower [(e, i, 1)] lam mu hw ≅ wordObj lam mu [(e, i)] hp 0) := by
  have hid : KacMoody.U.divIdem ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) [(e, i, 1)] lam
      mu hw = 𝟙 _ := cell_congr (seqIdem_single lam e i)
  refine ⟨eqToIso (Karoubi.ext ?_ ?_)⟩
  · simp only [UdotSl.dividedPower, KacMoody.U.dividedPower, karOfIdem, wordObj,
      Shifted.oneSum]
    congr 1
    exact Prod.ext rfl (by simp)
  · simp only [UdotSl.dividedPower, KacMoody.U.dividedPower, karOfIdem, wordObj, hid]
    erw [matOfMap_id, Category.id_comp, Category.comp_id]

/-- Transport along equalities of objects is additive. -/
theorem homCongr_additive {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    {a a' b b' : B} (ha : a = a') (hb : b = b') : (homCongr ha hb).Additive := by
  subst ha hb
  exact ⟨rfl⟩

variable {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)}

/-- The functors on 1-morphisms of a 2-functor with the values of the foamation are additive. -/
theorem HasFoamationValues.homImage_additive {front : Bool} (hΦ : HasFoamationValues front N Φ)
    (lam mu : Fin (m - 1) → ℤ) : (homImage Φ hΦ.obj_eq lam mu).Additive := by
  have h₁ : (Φ.mapFunctor (UdotSl.obj m lam) (UdotSl.obj m mu)).Additive :=
    ⟨fun {_ _ η θ} => hΦ.map₂_add η θ⟩
  have h₂ := homCongr_additive (hΦ.obj_eq lam) (hΦ.obj_eq mu)
  exact ⟨fun {_ _ η θ} => ((homCongr (hΦ.obj_eq lam) (hΦ.obj_eq mu)).congr_map
    (hΦ.map₂_add η θ)).trans h₂.map_add⟩

/-- The ladder of rungs labelled `1` of a word. -/
abbrev wordLadder (p : List (KacMoody.Letter (Fin (m - 1)))) : List (Rung m) :=
  p.map fun l => .single l

/-- A rung moves the weight by its label times its root. -/
theorem HasWeight.rung {lam : Fin (m - 1) → ℤ} {ℓ ℓ' : Labels m} (h : HasWeight N lam ℓ)
    {l : Rung m} (hl : l.act (some ℓ) = some ℓ') :
    HasWeight N (lam + QuantumGroup.Udot.wtDiv (slRoot m) [(l.step.1, l.step.2, l.label)]) ℓ' := by
  refine ⟨?_, fun i => ?_⟩
  · have hl' := hl
    simp only [Rung.act] at hl'
    split_ifs at hl' with hc
    obtain rfl := Option.some.inj hl'
    have hne := l.step.source_ne_target
    have key : ∀ (a b : Fin m) (_ : a ≠ b) (f : Labels m), ∑ j, (f j : ℕ) =
        (f a : ℕ) + ((f b : ℕ) + ∑ j ∈ (Finset.univ.erase a).erase b, (f j : ℕ)) :=
      fun a b hab f => by
      rw [Finset.add_sum_erase _ (fun j => (f j : ℕ)) (Finset.mem_erase.2 ⟨hab.symm, by simp⟩),
        Finset.add_sum_erase _ (fun j => (f j : ℕ)) (Finset.mem_univ a)]
    rw [← h.1, key _ _ hne, key _ _ hne ℓ, Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
        Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))]]
    rw [Function.update_self, Function.update_of_ne hne, Function.update_self]
    show ((ℓ _ : ℕ) - _) + (((ℓ _ : ℕ) + _) + _) = _
    omega
  · have e : Step.gapChange ((1, i) : Step m) l =
        (l.label : ℤ) * Step.gapChange ((1, i) : Step m) (.single l.step) := by
      cases l <;> simp [Step.gapChange, Rung.label, Rung.step] <;> rfl
    rw [Step.gap_act hl, h.2 i, e, Step.gapChange_single]
    simp [QuantumGroup.Udot.wtDiv, slRoot, QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
      QuantumGroup.CartanDatum.ofSymm, CartanMatrix.A, Fin.ext_iff]
    split_ifs <;> first | omega | ring

/-- Exchanging two neighbouring labels reflects the weight. -/
theorem HasWeight.swap {lam : Fin (m - 1) → ℤ} {ℓ : Labels m} (h : HasWeight N lam ℓ)
    (a : Step m) :
    HasWeight N (lam - slCoroot m a.2 lam • slRoot m a.2)
      (ℓ ∘ Equiv.swap a.left a.right) := by
  refine ⟨(Equiv.sum_comp (Equiv.swap a.left a.right) fun j => (ℓ j : ℕ)).trans h.1, fun i => ?_⟩
  have h1 := h.2 i
  have h2 := h.2 a.2
  simp [Step.gap, Step.left, Step.right, slCoroot, slRoot, QuantumGroup.glCartan,
    QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm, CartanMatrix.A, Fin.ext_iff,
    Equiv.swap_apply_def] at h1 h2 ⊢
  split_ifs <;> simp_all <;> omega

/-- A rung labelled `1` moves the weight by its root. -/
theorem HasWeight.single {lam : Fin (m - 1) → ℤ} {ℓ ℓ' : Labels m}
    (h : HasWeight N lam ℓ) {l : KacMoody.Letter (Fin (m - 1))}
    (hl : (Rung.single (l : Step m)).act (some ℓ) = some ℓ') :
    HasWeight N (KacMoody.act (slRoot m) l lam) ℓ' := by
  simpa [Rung.step, Rung.label, KacMoody.act, QuantumGroup.Udot.wtDiv] using h.rung hl

/-- Following the labels of a word. -/
theorem ofWeight_wordAct {lam : Fin (m - 1) → ℤ} {ℓ : Labels m} (h : ofWeight N lam = some ℓ) :
    ∀ {p : List (KacMoody.Letter (Fin (m - 1)))} {ℓ' : Labels m},
      wordAct Rung.act (wordLadder p) (some ℓ) = some ℓ' →
        ofWeight N (wordAct (KacMoody.act (slRoot m)) p lam) = some ℓ'
  | [], ℓ', hp => by
    obtain rfl := Option.some.inj hp
    exact h
  | l :: p, ℓ', hp => by
    change (Rung.single (l : Step m)).act (wordAct Rung.act (wordLadder p) (some ℓ)) = some ℓ' at hp
    rcases hv : wordAct Rung.act (wordLadder p) (some ℓ) with _ | μ
    · rw [hv, Rung.act_none] at hp
      simp at hp
    · rw [hv] at hp
      exact ofWeight_eq_some_iff.2
        (HasWeight.single (ofWeight_eq_some_iff.1 (ofWeight_wordAct h hv)) hp)

/-- Three rungs labelled `1` in one direction at one node leave the labels. -/
theorem wordAct_replicate_eq_none (ℓ : Labels m) (a : Step m) (n : ℕ) (hn : 3 ≤ n) :
    wordAct Rung.act (wordLadder (List.replicate n a)) (some ℓ) = none := by
  have step : ∀ (k : ℕ) (ℓ' : Labels m),
      wordAct Rung.act (wordLadder (List.replicate k a)) (some ℓ) = some ℓ' →
        (ℓ' a.target : ℕ) = ℓ a.target + k := by
    intro k
    induction k with
    | zero => intro ℓ' h; obtain rfl := Option.some.inj h; rfl
    | succ k ih =>
      intro ℓ' h
      change (Rung.single a).act (wordAct Rung.act (wordLadder (List.replicate k a)) (some ℓ)) =
        some ℓ' at h
      rcases hv : wordAct Rung.act (wordLadder (List.replicate k a)) (some ℓ) with _ | μ
      · rw [hv, Rung.act_none] at h
        simp at h
      · rw [hv] at h
        simp only [Rung.act] at h
        split_ifs at h with hc
        obtain rfl := Option.some.inj h
        erw [Function.update_self]
        show (μ a.target : ℕ) + 1 = _
        rw [ih μ hv]
        omega
  rcases hv : wordAct Rung.act (wordLadder (List.replicate n a)) (some ℓ) with _ | μ
  · rfl
  · have := step n μ hv
    have := (μ a.target).isLt
    omega

/-- The zero object absorbs a product of two blocks whose right block is at least `3`. -/
theorem wordAct_blocks_eq_none (ℓ : Labels m) (a b : Step m) (j n : ℕ) (hn : 3 ≤ n) :
    wordAct Rung.act (wordLadder (List.replicate j a ++ List.replicate n b)) (some ℓ) = none := by
  rw [wordLadder, List.map_append, wordAct_append]
  erw [wordAct_replicate_eq_none ℓ b n hn]
  exact wordAct_none _

end FoamCat.Sl2

end
