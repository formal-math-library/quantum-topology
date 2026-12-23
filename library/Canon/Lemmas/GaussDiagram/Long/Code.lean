/-
Based Gauss diagrams of families of arrow ends on the line.
-/
import Canon.GaussDiagram.Based
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Based Gauss diagrams of arrow ends on the line

A finite family of signed arrows with ends on the real line is given by the position
`w : κ × Bool → ℝ` of the tail `(k, false)` and of the head `(k, true)` of each arrow `k`, and by
the signs `ε : κ → ℤˣ`.  Its based Gauss diagram lists the ends in the order of their positions.
It depends only on this order, and any injective family has exactly one.

Crossing data on the line are two relations: `cross s t` says that `s` is the upper and `t` the
lower parameter of a crossing, and `pos s t` says that the crossing is positive.

## Main definitions

* `BasedGaussDiagram.IsCodeOf`: the based Gauss diagram of a family of arrows.
* `BasedGaussDiagram.Records`: a family lists given crossing data.
* `BasedGaussDiagram.HasCode`: the based Gauss diagram of crossing data.

## Main results

* `BasedGaussDiagram.IsCodeOf.unique`, `BasedGaussDiagram.exists_isCodeOf`.
* `BasedGaussDiagram.IsCodeOf.of_lt_iff`: only the order of the ends matters.
* `BasedGaussDiagram.HasCode.unique`, `BasedGaussDiagram.exists_hasCode`.
-/

namespace BasedGaussDiagram

variable {κ κ' : Type*} {D D' : BasedGaussDiagram} {w : κ × Bool → ℝ} {ε : κ → ℤˣ}

/-- `D` is the based Gauss diagram of the arrows with ends at the positions `w` and signs `ε`:
the ends are numbered in the order of their positions. -/
def IsCodeOf (D : BasedGaussDiagram) (w : κ × Bool → ℝ) (ε : κ → ℤˣ) : Prop :=
  ∃ f : Fin (2 * D.arrows) ≃ κ × Bool, StrictMono (w ∘ f) ∧
    ∀ i, (f i).2 = D.isHead i ∧ f (D.partner i) = ((f i).1, !(f i).2) ∧ ε (f i).1 = D.sign i

/-- The positions of the ends of a family with a based Gauss diagram are different. -/
theorem IsCodeOf.injective (h : D.IsCodeOf w ε) : Function.Injective w := by
  obtain ⟨f, hf, -⟩ := h
  intro x y hxy
  have := hf.injective (a₁ := f.symm x) (a₂ := f.symm y) (by simpa using hxy)
  simpa using congrArg f this

/-- A family with a based Gauss diagram has as many arrows as the diagram. -/
theorem IsCodeOf.card_eq [Fintype κ] (h : D.IsCodeOf w ε) : Fintype.card κ = D.arrows := by
  obtain ⟨f, -, -⟩ := h
  have h1 := Fintype.card_congr f
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at h1
  omega

/-- A family of arrows has only one based Gauss diagram. -/
theorem IsCodeOf.unique (h : D.IsCodeOf w ε) (h' : D'.IsCodeOf w ε) : D = D' := by
  have hinj := h.injective
  obtain ⟨f, hf, hD⟩ := h
  obtain ⟨f', hf', hD'⟩ := h'
  have hm : D.arrows = D'.arrows := by
    have h1 := Fin.equiv_iff_eq.1 ⟨f.trans f'.symm⟩
    omega
  obtain ⟨m, p, hd, s, hpp, hdp, hsp⟩ := D
  obtain ⟨m', p', hd', s', hpp', hdp', hsp'⟩ := D'
  dsimp only at hm f f' hf hf' hD hD'
  subst hm
  have hrange : Set.range (w ∘ f) = Set.range (w ∘ f') := by
    rw [Set.range_comp, Set.range_comp, f.range_eq_univ, f'.range_eq_univ]
  have hff : ∀ i, f i = f' i := fun i => hinj (congrFun ((hf.range_inj hf').1 hrange) i)
  have e1 : p = p' := funext fun i => f.injective (by
    rw [(hD i).2.1, hff (p' i), (hD' i).2.1, hff i])
  have e2 : hd = hd' := funext fun i => by rw [← (hD i).1, hff i, (hD' i).1]
  have e3 : s = s' := funext fun i => by rw [← (hD i).2.2, hff i, (hD' i).2.2]
  subst e1 e2 e3
  rfl

/-- Two families with the same signs whose ends are in the same order have the same based Gauss
diagram. -/
theorem IsCodeOf.of_lt_iff (h : D.IsCodeOf w ε) {w' : κ × Bool → ℝ}
    (hw : ∀ x y, w x < w y → w' x < w' y) : D.IsCodeOf w' ε := by
  obtain ⟨f, hf, hD⟩ := h
  exact ⟨f, fun i j hij => hw _ _ (hf hij), hD⟩

/-- Renaming the arrows does not change the based Gauss diagram. -/
theorem IsCodeOf.comp_equiv (h : D.IsCodeOf w ε) (σ : κ' ≃ κ) :
    D.IsCodeOf (fun x : κ' × Bool => w (σ x.1, x.2)) (fun k => ε (σ k)) := by
  obtain ⟨f, hf, hD⟩ := h
  refine ⟨f.trans (σ.symm.prodCongr (Equiv.refl Bool)), fun i j hij => ?_, fun i => ?_⟩
  · have := hf hij
    simpa using this
  · obtain ⟨h1, h2, h3⟩ := hD i
    simp [h1, h2, h3]

/-- Every finite family of arrows with different ends has a based Gauss diagram. -/
theorem exists_isCodeOf [Finite κ] {w : κ × Bool → ℝ} (hw : Function.Injective w) (ε : κ → ℤˣ) :
    ∃ D : BasedGaussDiagram, D.IsCodeOf w ε := by
  classical
  obtain ⟨_⟩ := nonempty_fintype κ
  have hcard : (Finset.univ.image w).card = 2 * Fintype.card κ := by
    rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      mul_comm]
  let o := (Finset.univ.image w).orderIsoOfFin hcard
  have hex : ∀ i, ∃ x, w x = (o i : ℝ) := fun i => by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (o i).2
    exact ⟨x, hx⟩
  choose g hg using hex
  have hginj : Function.Injective g := fun i j hij => o.injective (Subtype.ext (by
    rw [← hg i, ← hg j, hij]))
  have hgbij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).2
    ⟨hginj, by rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, mul_comm]⟩
  let f := Equiv.ofBijective g hgbij
  let D : BasedGaussDiagram :=
    { arrows := Fintype.card κ
      partner := fun i => f.symm ((f i).1, !(f i).2)
      isHead := fun i => (f i).2
      sign := fun i => ε (f i).1
      partner_partner := fun i => by simp
      isHead_partner := fun i => by simp
      sign_partner := fun i => by simp }
  refine ⟨D, f, fun i j hij => ?_, fun i => ⟨rfl, f.apply_symm_apply _, rfl⟩⟩
  show w (g i) < w (g j)
  rw [hg, hg]
  exact Subtype.coe_lt_coe.2 (o.strictMono hij)

/-- The family of arrows with ends `w` and signs `ε` lists the crossing data `cross`, `pos`: the
ends are different, each arrow runs from the upper to the lower parameter of a crossing, its sign
is `1` exactly if the crossing is positive, and every crossing has its arrow. -/
structure Records (cross pos : ℝ → ℝ → Prop) (w : κ × Bool → ℝ) (ε : κ → ℤˣ) : Prop where
  /-- The ends are different. -/
  injective : Function.Injective w
  /-- Each arrow is a crossing. -/
  isCrossing : ∀ k, cross (w (k, false)) (w (k, true))
  /-- The sign of an arrow is the sign of its crossing. -/
  sign_iff : ∀ k, ε k = 1 ↔ pos (w (k, false)) (w (k, true))
  /-- Every crossing is an arrow. -/
  exists_eq : ∀ s t, cross s t → ∃ k, w (k, false) = s ∧ w (k, true) = t

/-- Two families that list the same crossing data differ by a renaming of the arrows. -/
theorem Records.exists_equiv {cross pos : ℝ → ℝ → Prop} {w' : κ' × Bool → ℝ} {ε' : κ' → ℤˣ}
    (h : Records cross pos w ε) (h' : Records cross pos w' ε') :
    ∃ σ : κ' ≃ κ, (fun x : κ' × Bool => w (σ x.1, x.2)) = w' ∧ (fun k => ε (σ k)) = ε' := by
  choose σ hσ using fun k => h.exists_eq _ _ (h'.isCrossing k)
  choose τ hτ using fun k => h'.exists_eq _ _ (h.isCrossing k)
  refine ⟨⟨σ, τ, fun k => ?_, fun k => ?_⟩, ?_, ?_⟩
  · have := h'.injective (a₁ := (τ (σ k), false)) (a₂ := (k, false))
      (by rw [(hτ (σ k)).1, (hσ k).1])
    exact (Prod.mk.inj this).1
  · have := h.injective (a₁ := (σ (τ k), false)) (a₂ := (k, false))
      (by rw [(hσ (τ k)).1, (hτ k).1])
    exact (Prod.mk.inj this).1
  · funext ⟨k, b⟩
    cases b
    · exact (hσ k).1
    · exact (hσ k).2
  · funext k
    have e : ε (σ k) = 1 ↔ ε' k = 1 := by
      rw [h.sign_iff, h'.sign_iff, (hσ k).1, (hσ k).2]
    show ε (σ k) = ε' k
    rcases Int.units_eq_one_or (ε (σ k)) with h1 | h1 <;>
      rcases Int.units_eq_one_or (ε' k) with h2 | h2 <;> simp_all

/-- `D` is the based Gauss diagram of the crossing data `cross`, `pos`. -/
def HasCode (D : BasedGaussDiagram) (cross pos : ℝ → ℝ → Prop) : Prop :=
  ∃ (w : Fin D.arrows × Bool → ℝ) (ε : Fin D.arrows → ℤˣ),
    Records cross pos w ε ∧ D.IsCodeOf w ε

/-- The diagram of a family that lists crossing data is the diagram of the data. -/
theorem IsCodeOf.hasCode [Finite κ] {cross pos : ℝ → ℝ → Prop} (h : D.IsCodeOf w ε)
    (hr : Records cross pos w ε) : D.HasCode cross pos := by
  obtain ⟨_⟩ := nonempty_fintype κ
  let σ : Fin D.arrows ≃ κ := (Fintype.equivFinOfCardEq h.card_eq).symm
  refine ⟨_, _, ⟨fun x y hxy => ?_, fun k => hr.isCrossing _, fun k => hr.sign_iff _, fun s t hst => ?_⟩,
    h.comp_equiv σ⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (hr.injective hxy)
    exact Prod.ext (σ.injective h1) h2
  · obtain ⟨k, hk⟩ := hr.exists_eq s t hst
    exact ⟨σ.symm k, by simpa using hk⟩

/-- A diagram of crossing data is the diagram of every family that lists them. -/
theorem HasCode.isCodeOf {cross pos : ℝ → ℝ → Prop} (h : D.HasCode cross pos)
    (hr : Records cross pos w ε) : D.IsCodeOf w ε := by
  obtain ⟨w₀, ε₀, hr₀, h₀⟩ := h
  obtain ⟨σ, h1, h2⟩ := hr₀.exists_equiv hr
  exact h1 ▸ h2 ▸ h₀.comp_equiv σ

/-- Crossing data have only one based Gauss diagram. -/
theorem HasCode.unique {cross pos : ℝ → ℝ → Prop} (h : D.HasCode cross pos)
    (h' : D'.HasCode cross pos) : D = D' := by
  obtain ⟨w, ε, hr, hw⟩ := h'
  exact (h.isCodeOf hr).unique hw

/-- Crossing data with finitely many crossings, in which no parameter takes part twice, have a
based Gauss diagram. -/
theorem exists_hasCode {cross pos : ℝ → ℝ → Prop}
    (hfin : {p : ℝ × ℝ | cross p.1 p.2}.Finite)
    (hne : ∀ s t, cross s t → ∀ s' t', cross s' t' → s ≠ t')
    (hfst : ∀ s t t', cross s t → cross s t' → t = t')
    (hsnd : ∀ s s' t, cross s t → cross s' t → s = s') :
    ∃ D : BasedGaussDiagram, D.HasCode cross pos := by
  classical
  have := hfin.to_subtype
  let w : {p : ℝ × ℝ | cross p.1 p.2} × Bool → ℝ := fun x => if x.2 then x.1.1.2 else x.1.1.1
  have hw : Function.Injective w := by
    rintro ⟨⟨⟨s, t⟩, h⟩, b⟩ ⟨⟨⟨s', t'⟩, h'⟩, b'⟩ e
    cases b <;> cases b' <;> simp only [w, Bool.false_eq_true, if_false, if_true] at e
    · subst e
      obtain rfl := hfst _ _ _ h h'
      rfl
    · exact absurd e (hne s t h s' t' h')
    · exact absurd e.symm (hne s' t' h' s t h)
    · subst e
      obtain rfl := hsnd _ _ _ h h'
      rfl
  obtain ⟨D, hD⟩ := exists_isCodeOf hw
    (fun p : {p : ℝ × ℝ | cross p.1 p.2} => if pos p.1.1 p.1.2 then (1 : ℤˣ) else -1)
  refine ⟨D, hD.hasCode ⟨hw, fun k => k.2, fun k => ?_, fun s t h => ⟨⟨(s, t), h⟩, rfl, rfl⟩⟩⟩
  show (if pos k.1.1 k.1.2 then (1 : ℤˣ) else -1) = 1 ↔ pos k.1.1 k.1.2
  by_cases h : pos k.1.1 k.1.2
  · simp [h]
  · rw [if_neg h]
    exact iff_of_false (by decide) h

end BasedGaussDiagram
