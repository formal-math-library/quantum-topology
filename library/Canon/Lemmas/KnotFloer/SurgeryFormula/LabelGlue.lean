/-
The middle complex of a class with the labels of a window replaced by models.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.SquareClass

/-!
# Gluing models into the labels of a window

The middle differential of a class keeps the labels.  Replacing the generators of each label of a
window by those of a model, with a chain map by counts into it, and keeping the others, gives a
complex with a chain map to it that is bijective on hat homology when each of the maps is.

## Main definitions

* `KnotFloer.SurgeryFormula.GluedLabels`, `KnotFloer.SurgeryFormula.gluedLabel`: the generators
  and their labels.
* `KnotFloer.SurgeryFormula.gluedCoeff`, `KnotFloer.SurgeryFormula.glueMap`: the counts.

## Main results

* `KnotFloer.SurgeryFormula.convolve_glueMap_comm`: the map commutes with the differentials.
* `KnotFloer.SurgeryFormula.convolve_glueMap_of_notMem`, `convolve_glueMap_of_mem`: composites
  with it.
* `KnotFloer.SurgeryFormula.isHatBijective_glueMap`: it is bijective on hat homology.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

namespace KnotFloer.SurgeryFormula

variable {X G : Type} {Z : Type*} (lab : X → ℤ) (W : Finset ℤ)

/-- The generators of the labels off the window and a model for each label of the window. -/
abbrev GluedLabels (G : Type) := {x // lab x ∉ W} ⊕ W × G

/-- The label of a glued generator. -/
def gluedLabel : GluedLabels lab W G → ℤ :=
  Sum.elim (fun x => lab x.1) fun p => (p.1 : ℤ)

/-- The differential: the old one off the window, the models' on it. -/
def gluedCoeff (b : X → X → ℤ → ZMod 2) (cA : ℤ → G → G → ℤ → ZMod 2) :
    GluedLabels lab W G → GluedLabels lab W G → ℤ → ZMod 2 :=
  Sum.elim (fun x => Sum.elim (fun y n => b x y n) fun _ _ => 0) fun p =>
    Sum.elim (fun _ _ => 0) fun q n => if p.1 = q.1 then cA p.1 p.2 q.2 n else 0

/-- The map into the glued complex: the identity off the window, the counts `g` on it. -/
def glueMap (g : X → G → ℤ → ZMod 2) : X → GluedLabels lab W G → ℤ → ZMod 2 :=
  fun x => Sum.elim (fun y => mapCoeff (ZMod 2) id x y.1) fun q n =>
    if lab x = (q.1 : ℤ) then g x q.2 n else 0

variable {lab W} {b : X → X → ℤ → ZMod 2} {cA : ℤ → G → G → ℤ → ZMod 2}
  {g : X → G → ℤ → ZMod 2}

/-- The glued differential keeps the labels. -/
theorem gluedLabel_eq_of_gluedCoeff (hb : ∀ x y n, b x y n ≠ 0 → lab x = lab y)
    (p q : GluedLabels lab W G) (n : ℤ) (h : gluedCoeff lab W b cA p q n ≠ 0) :
    gluedLabel lab W p = gluedLabel lab W q := by
  rcases p with x | ⟨k, u⟩ <;> rcases q with y | ⟨l, v⟩ <;>
    simp only [gluedCoeff, gluedLabel, Sum.elim_inl, Sum.elim_inr, ne_eq, ite_eq_right_iff,
      not_forall, not_true] at h ⊢
  · exact hb _ _ n h
  · exact congrArg Subtype.val h.1

/-- The glued map keeps the labels. -/
theorem gluedLabel_eq_of_glueMap (x : X) (q : GluedLabels lab W G) (n : ℤ)
    (h : glueMap lab W g x q n ≠ 0) : gluedLabel lab W q = lab x := by
  rcases q with y | ⟨l, v⟩ <;>
    simp only [glueMap, gluedLabel, Sum.elim_inl, Sum.elim_inr, ne_eq, ite_eq_right_iff,
      not_forall, mapCoeff, id_eq] at h ⊢
  · rw [h.1.1]
  · exact h.1.symm

/-- Nothing is counted with negative multiplicity. -/
theorem gluedCoeff_neg (hb : ∀ x y n, n < 0 → b x y n = 0)
    (hA : ∀ k ∈ W, ∀ u v n, n < 0 → cA k u v n = 0) (p q : GluedLabels lab W G) (n : ℤ)
    (hn : n < 0) : gluedCoeff lab W b cA p q n = 0 := by
  rcases p with x | ⟨k, u⟩ <;> rcases q with y | ⟨l, v⟩ <;>
    simp only [gluedCoeff, Sum.elim_inl, Sum.elim_inr]
  · exact hb _ _ n hn
  · split_ifs
    exacts [hA k k.2 u v n hn, rfl]

/-- Nor by the map. -/
theorem glueMap_neg (hg : ∀ x v n, n < 0 → g x v n = 0) (x : X) (q : GluedLabels lab W G) (n : ℤ)
    (hn : n < 0) : glueMap lab W g x q n = 0 := by
  rcases q with y | ⟨l, v⟩ <;> simp only [glueMap, Sum.elim_inl, Sum.elim_inr]
  · exact if_neg fun h => by omega
  · split_ifs
    exacts [hg x v n hn, rfl]

variable [Finite X] [Finite G] {f : GluedLabels lab W G → Z → ℤ → ZMod 2}

/-- After the map a generator off the window is itself. -/
theorem convolve_glueMap_of_notMem (x : X) (hx : lab x ∉ W) (z : Z) {n : ℤ} (hn : 0 ≤ n) :
    convolve (glueMap lab W g) f x z n = f (Sum.inl ⟨x, hx⟩) z n := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite G
  rw [convolve, finsum_eq_sum_of_fintype, Fintype.sum_sum_type,
    Finset.sum_eq_zero (fun q _ => Finset.sum_eq_zero fun k _ => ?_) (s := Finset.univ
      (α := W × G)),
    add_zero, Finset.sum_eq_single (⟨x, hx⟩ : {x // lab x ∉ W})]
  · rw [Finset.sum_eq_single 0]
    · simp [glueMap, mapCoeff]
    · intro k _ hk
      simp [glueMap, mapCoeff, hk]
    · exact fun h => absurd (Finset.mem_Icc.2 ⟨le_rfl, hn⟩) h
  · intro y _ hy
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [glueMap, mapCoeff, show x ≠ y.1 from fun e => hy (Subtype.ext e.symm)]
  · exact fun h => absurd (Finset.mem_univ _) h
  · simp only [glueMap, Sum.elim_inr]
    rw [if_neg (fun e => hx (by rw [e]; exact q.1.2)), zero_mul]

/-- After the map a generator on the window is its counts into the model. -/
theorem convolve_glueMap_of_mem (x : X) (hx : lab x ∈ W) (z : Z) (n : ℤ) :
    convolve (glueMap lab W g) f x z n =
      convolve g (fun u => f (Sum.inr (⟨lab x, hx⟩, u))) x z n := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite G
  simp only [convolve, finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero fun k _ => ?_), zero_add,
    Finset.sum_eq_single (⟨lab x, hx⟩ : W)]
  · simp [glueMap]
  · intro l _ hl
    refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun k _ => ?_
    simp [glueMap, show lab x ≠ (l : ℤ) from fun e => hl (Subtype.ext e.symm)]
  · exact fun h => absurd (Finset.mem_univ _) h
  · simp only [glueMap, Sum.elim_inl, mapCoeff, id_eq]
    rw [if_neg (fun e : x = y.1 ∧ _ => y.2 (e.1 ▸ hx)), zero_mul]

/-- **The map commutes with the differentials** when the counts do on each label of the window. -/
theorem convolve_glueMap_comm (hb : ∀ x y n, b x y n ≠ 0 → lab x = lab y)
    (hg : ∀ x, lab x ∈ W → ∀ v n, convolve b g x v n = convolve g (cA (lab x)) x v n)
    (x : X) (q : GluedLabels lab W G) (n : ℤ) :
    convolve b (glueMap lab W g) x q n =
      convolve (glueMap lab W g) (gluedCoeff lab W b cA) x q n := by
  classical
  rcases lt_or_ge n 0 with hn | hn
  · rw [convolve_of_neg _ _ _ _ hn, convolve_of_neg _ _ _ _ hn]
  by_cases hx : lab x ∈ W
  · rw [convolve_glueMap_of_mem x hx]
    rcases q with y | ⟨l, v⟩
    · refine (finsum_eq_zero_of_forall_eq_zero fun z => Finset.sum_eq_zero fun k _ => ?_).trans
        (finsum_eq_zero_of_forall_eq_zero fun u => Finset.sum_eq_zero fun k _ => ?_).symm
      · by_contra h
        have e := hb x z k (left_ne_zero_of_mul h)
        have := gluedLabel_eq_of_glueMap z (Sum.inl y) _ (right_ne_zero_of_mul h)
        simp only [gluedLabel, Sum.elim_inl] at this
        exact y.2 (this.trans e.symm ▸ hx)
      · simp [gluedCoeff]
    · by_cases hl : (⟨lab x, hx⟩ : W) = l
      · subst hl
        refine Eq.trans ?_ ((hg x hx v n).trans ?_)
        · refine finsum_congr fun z => Finset.sum_congr rfl fun k _ => ?_
          rcases eq_or_ne (b x z k) 0 with h | h
          · rw [h, zero_mul, zero_mul]
          · simp [glueMap, ← hb x z k h]
        · exact finsum_congr fun u => Finset.sum_congr rfl fun k _ => by simp [gluedCoeff]
      · refine (finsum_eq_zero_of_forall_eq_zero fun z => Finset.sum_eq_zero fun k _ => ?_).trans
          (finsum_eq_zero_of_forall_eq_zero fun u => Finset.sum_eq_zero fun k _ => ?_).symm
        · by_contra h
          have e := hb x z k (left_ne_zero_of_mul h)
          have := gluedLabel_eq_of_glueMap z (Sum.inr (l, v)) _ (right_ne_zero_of_mul h)
          exact hl (Subtype.ext (e.trans this.symm))
        · simp [gluedCoeff, hl]
  · rw [convolve_glueMap_of_notMem x hx _ hn]
    rcases q with y | ⟨l, v⟩
    · exact convolve_mapCoeff_right (Equiv.refl X) b x y.1 hn
    · refine finsum_eq_zero_of_forall_eq_zero fun z => Finset.sum_eq_zero fun k _ => ?_
      by_contra h
      have := gluedLabel_eq_of_glueMap z (Sum.inr (l, v)) _ (right_ne_zero_of_mul h)
      exact hx ((hb x z k (left_ne_zero_of_mul h)).trans this.symm ▸ l.2)

/-- **The map is bijective on hat homology** when the counts are on each label of the window. -/
theorem isHatBijective_glueMap (hb : ∀ x y n, b x y n ≠ 0 → lab x = lab y)
    (hg : ∀ k ∈ W, IsHatBijective (fun x y : {x // lab x = k} => b x y) (cA k)
      fun x : {x // lab x = k} => g x) :
    IsHatBijective b (gluedCoeff lab W b cA) (glueMap lab W g) := by
  classical
  let T : Option W → Type := fun o => Option.elim o {x // lab x ∉ W} fun k => {x // lab x = k}
  let T' : Option W → Type := fun o => Option.elim o {x // lab x ∉ W} fun _ => G
  let ι : ∀ o, T o → X := fun
    | none => fun x => x.1
    | Option.some _ => fun x => x.1
  let κ : ∀ o, T' o → GluedLabels lab W G := fun
    | none => Sum.inl
    | Option.some k => fun v => Sum.inr (k, v)
  have : ∀ o, Finite (T o) := fun
    | none => inferInstanceAs (Finite {x // lab x ∉ W})
    | Option.some k => inferInstanceAs (Finite {x // lab x = k})
  have : ∀ o, Finite (T' o) := fun
    | none => inferInstanceAs (Finite {x // lab x ∉ W})
    | Option.some _ => inferInstanceAs (Finite G)
  have hι : Function.Bijective fun p : Σ o, T o => ι p.1 p.2 := by
    refine ⟨?_, fun x => if h : lab x ∈ W then ⟨⟨Option.some ⟨lab x, h⟩, x, rfl⟩, rfl⟩
      else ⟨⟨none, x, h⟩, rfl⟩⟩
    rintro ⟨_ | k, x, hx⟩ ⟨_ | l, y, hy⟩ (rfl : x = y)
    · rfl
    · exact absurd (show lab x ∈ W by rw [hy]; exact l.2) hx
    · exact absurd (show lab x ∈ W by rw [hx]; exact k.2) hy
    · obtain rfl : k = l := Subtype.ext (hx.symm.trans hy)
      rfl
  have hκ : Function.Bijective fun p : Σ o, T' o => κ p.1 p.2 := by
    refine ⟨?_, fun
      | Sum.inl x => ⟨⟨none, x⟩, rfl⟩
      | Sum.inr (k, v) => ⟨⟨Option.some k, v⟩, rfl⟩⟩
    rintro ⟨_ | k, x⟩ ⟨_ | l, y⟩ h
    · obtain rfl := Sum.inl.inj h
      rfl
    · exact nomatch h
    · exact nomatch h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
      rfl
  refine isHatBijective_of_classes hι hκ (fun o x y n h => ?_) (fun o p q n h => ?_)
    (fun o x q n h => ?_) fun o => ?_
  · rcases o with _ | k
    · exact ⟨⟨y, hb _ y n h ▸ x.2⟩, rfl⟩
    · exact ⟨⟨y, (hb _ y n h).symm.trans x.2⟩, rfl⟩
  · rcases o with _ | k <;> rcases q with y | ⟨l, v⟩
    · exact ⟨y, rfl⟩
    · exact absurd rfl h
    · exact absurd rfl h
    · by_cases e : k = l
      · exact ⟨v, by rw [e]⟩
      · exact absurd (if_neg e) h
  · rcases o with _ | k <;> rcases q with y | ⟨l, v⟩
    · exact ⟨y, rfl⟩
    · refine absurd ?_ x.2
      rw [show lab x.1 = l from (gluedLabel_eq_of_glueMap _ _ n h).symm]
      exact l.2
    · refine absurd ?_ y.2
      rw [show lab y.1 = lab x.1 from gluedLabel_eq_of_glueMap _ _ n h, x.2]
      exact k.2
    · exact ⟨v, by rw [show k = l from
        Subtype.ext (x.2.symm.trans (gluedLabel_eq_of_glueMap _ _ n h).symm)]⟩
  · rcases o with _ | k
    · -- off the window the map is the identity
      have h := isEquivUpTo_mapCoeff (N := 0) (R := ZMod 2) (Equiv.refl (T none))
        (c := comapCoeff (ι none) (ι none) b)
        (c' := comapCoeff (κ none) (κ none) (gluedCoeff lab W b cA)) fun x y n _ _ => rfl
      refine (funext₃ fun x y n => ?_ : comapCoeff (ι none) (κ none) (glueMap lab W g) =
        mapCoeff (ZMod 2) (Equiv.refl (T none))) ▸ h.isHatBijective
      simp only [comapCoeff, glueMap, mapCoeff, ι, κ, Equiv.refl_apply]
      exact if_congr (and_congr_left fun _ => Subtype.ext_iff.symm) rfl rfl
    · -- on the window it is the map of the label
      have e₁ : comapCoeff (κ (Option.some k)) (κ (Option.some k)) (gluedCoeff lab W b cA) =
          cA k := funext₃ fun u v n => by simp [comapCoeff, gluedCoeff, κ]
      have e₂ : comapCoeff (ι (Option.some k)) (κ (Option.some k)) (glueMap lab W g) =
          fun x : {x // lab x = k} => g x :=
        funext₃ fun x v n => by
          simp only [comapCoeff, glueMap, ι, κ, Sum.elim_inr]
          exact if_pos x.2
      rw [e₁, e₂]
      exact hg k k.2

end KnotFloer.SurgeryFormula

end
