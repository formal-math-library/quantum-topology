/-
Colours of a system of tetrahedra along a replacement.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.OneFour
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.FreeFaces

/-!
# Colours along a replacement

A replacement puts other tetrahedra into the place of some of a system.  Colours of the system and
matching colours of the new tetrahedra make colours of the new system, and a replacement can be read
backwards.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isReplacement_symm`: the replacement backwards.
* `FurtherTheorems.GeneralisedOrbifolds.exists_newData`: the colours of the new system.
-/

open CategoryTheory MonoidalCategory Function Set
open DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.Orbifold
open DefectTQFT.ModelBall (point)

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {W : Type} [TopologicalSpace W] {B : Set W} {Z : Type}
  {c : Fin 5 → stdSimplex ℝ (Fin 4) → Z} {F : Z → W} {T T' : TetraSystem W B}
  {P : Finset (Fin 5)} {old : Fin 5 → Fin T.card} {new : Fin 5 → Fin T'.card}
  {outside : Fin T.card → Fin T'.card}

/-- **Functions on the tetrahedra after a replacement** from functions on the new ones and on those
before. -/
theorem exists_newFunction (h : IsReplacement c F T T' P old new outside) {α : Type*}
    (f : Fin 5 → α) (f₀ : Fin T.card → α) : ∃ f' : Fin T'.card → α,
      (∀ q ∉ P, f' (new q) = f q) ∧ ∀ t, t ∉ old '' ↑P → f' (outside t) = f₀ t := by
  have hbij := h.bijOn_outside
  have hf : ∀ s, ∃ y, (∀ q ∉ P, new q = s → y = f q) ∧
      ∀ t, t ∉ old '' ↑P → outside t = s → y = f₀ t := fun s => by
    by_cases hs : s ∈ new '' ↑Pᶜ
    · obtain ⟨q, hq, rfl⟩ := hs
      exact ⟨_, fun q' hq' e => by rw [h.injOn_new (by simpa using hq') hq e],
        fun t ht e => absurd ⟨q, hq, e.symm⟩ (hbij.mapsTo ht)⟩
    · obtain ⟨t, ht, rfl⟩ := hbij.surjOn hs
      exact ⟨_, fun q hq e => absurd ⟨q, by simpa using hq, e⟩ hs,
        fun t' ht' e => by rw [hbij.injOn ht' ht e]⟩
  choose f' h₁ h₂ using hf
  exact ⟨f', fun q hq => h₁ _ q hq rfl, fun t ht => h₂ _ t ht rfl⟩

/-- **A replacement read backwards.** -/
theorem exists_isReplacement_symm (h : IsReplacement c F T T' P old new outside)
    (hold : InjOn old P)
    (hP : ∀ p ∈ P, ∀ q ∈ P, ∀ y y', c p y = c q y' → point p y = point q y') :
    ∃ back : Fin T'.card → Fin T.card, IsReplacement c F T' T Pᶜ new old back ∧
      ∀ t, t ∉ old '' ↑P → back (outside t) = t := by
  have hbij := h.bijOn_outside
  obtain ⟨back, -, hb⟩ := exists_newFunction h old fun t => t
  refine ⟨back, ⟨fun q hq => h.cell_new q (Finset.mem_compl.1 hq),
    fun p hp => h.cell_old p (by simpa using hp), h.coord_eq,
    fun p hp q hq => hP p (by simpa using hp) q (by simpa using hq), fun q hq y => ?_,
    fun p hp y => ?_, fun s hs => ?_, by simpa using hold, fun s hs => ?_, fun s hs s' hs' e => ?_,
    fun t ht => ?_⟩, hb⟩
  · obtain ⟨p, hp, y', e⟩ := h.exists_old q (Finset.mem_compl.1 hq) y
    exact ⟨p, by simpa using hp, y', e⟩
  · obtain ⟨q, hq, y', e⟩ := h.exists_new p (by simpa using hp) y
    exact ⟨q, by simpa using hq, y', e⟩
  · obtain ⟨t, ht, rfl⟩ := hbij.surjOn hs
    rw [hb t ht, h.cell_outside t ht]
  · obtain ⟨t, ht, rfl⟩ := hbij.surjOn hs
    rw [hb t ht, compl_compl]
    exact ht
  · obtain ⟨t, ht, rfl⟩ := hbij.surjOn hs
    obtain ⟨t', ht', rfl⟩ := hbij.surjOn hs'
    rw [hb t ht, hb t' ht'] at e
    rw [e]
  · rw [compl_compl] at ht
    exact ⟨_, hbij.mapsTo ht, hb t ht⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The colours of a system after a replacement**: those before and matching ones of the new
tetrahedra. -/
theorem exists_newData (h : IsReplacement c F T T' P old new outside) (d : T.DualData C)
    {X : Fin 5 → Fin 4 → C} (hX : IsMatching X) (hold : ∀ p ∈ P, ∀ j, d.obj (old p, j) = X p j)
    {g : Fin 5 → Arrow C} (hg : ∀ q ∉ P, HasEnds (T'.positive (new q)) (X q) (g q))
    (hpos : ∀ t, t ∉ old '' ↑P → T'.positive (outside t) = T.positive t) :
    ∃ d' : T'.DualData C,
      (∀ q ∉ P, (∀ j, d'.obj (new q, j) = X q j) ∧ Arrow.mk (d'.coupon (new q)) = g q) ∧
      ∀ t, t ∉ old '' ↑P → (∀ j, d'.obj (outside t, j) = d.obj (t, j)) ∧
        Arrow.mk (d'.coupon (outside t)) = Arrow.mk (d.coupon t) := by
  classical
  have hbij := h.bijOn_outside
  obtain ⟨Y, hYn, hYo⟩ := exists_newFunction h (fun q => (X q, g q))
    fun t => (fun j => d.obj (t, j), Arrow.mk (d.coupon t))
  -- a face is one between new tetrahedra or one of the old system
  have hface : ∀ a : Fin T'.card × Fin 4,
      (∃ q ∉ P, ∃ p ∉ P, p ≠ q ∧ a = (new q, place q p)) ∨
        ∃ α : Fin T.card × Fin 4, faceMapping T α = faceMapping T' a ∧
          (Y a.1).1 a.2 = d.obj α := by
    rintro ⟨s, j⟩
    by_cases hs : s ∈ new '' ↑Pᶜ
    · obtain ⟨q, hq, rfl⟩ := hs
      replace hq : q ∉ P := by simpa using hq
      by_cases hp : q.succAbove j ∈ P
      · have hne : q.succAbove j ≠ q := Fin.succAbove_ne q j
        refine Or.inr ⟨(old (q.succAbove j), place (q.succAbove j) q), ?_, ?_⟩
        · rw [faceMapping_new h hp hq, place_succAbove]
        · rw [hold _ hp, hYn q hq]
          simpa [place_succAbove] using hX q (q.succAbove j) hne.symm
      · exact Or.inl ⟨q, hq, _, hp, Fin.succAbove_ne q j, by rw [place_succAbove]⟩
    · obtain ⟨t, ht, rfl⟩ := hbij.surjOn hs
      exact Or.inr ⟨(t, j), faceMapping_outside h ht j, by rw [hYo t ht]⟩
  have hinner : ∀ {q p : Fin 5}, q ∉ P → p ∉ P → p ≠ q → ∀ {b},
      T'.mate (new q, place q p) = some b → b = (new p, place p q) := fun hq hp hne b hb =>
    Option.some.inj (hb.symm.trans (h.exchange.mate_new _ hq _ hp hne.symm))
  have hmate : ∀ a b, T'.mate a = some b → (Y a.1).1 a.2 = (Y b.1).1 b.2 := fun a b hab => by
    rcases hface a with ⟨q, hq, p, hp, hne, rfl⟩ | ⟨α, hα, ha⟩
    · rw [hinner hq hp hne hab, hYn q hq, hYn p hp]
      exact hX q p hne.symm
    rcases hface b with ⟨q, hq, p, hp, hne, rfl⟩ | ⟨β, hβ, hb⟩
    · rw [hinner hq hp hne (T'.mate_symm _ _ hab), hYn q hq, hYn p hp]
      exact (hX q p hne.symm).symm
    rw [ha, hb]
    by_cases e : α = β
    · rw [e]
    obtain ⟨w, hw, -⟩ := exists_card_zero_le_one α.2
    refine d.obj_mate _ _ (T.mate_eq_some_of_cell_eq hw e ?_)
    exact (congrFun hα w).trans ((T'.cell_face _ _ hab w).trans (congrFun hβ w).symm)
  have hends : ∀ s, HasEnds (T'.positive s) (Y s).1 (Y s).2 := fun s => by
    by_cases hs : s ∈ new '' ↑Pᶜ
    · obtain ⟨q, hq, rfl⟩ := hs
      replace hq : q ∉ P := by simpa using hq
      rw [hYn q hq]
      exact hg q hq
    · obtain ⟨t, ht, rfl⟩ := hbij.surjOn hs
      rw [hYo t ht, hpos t ht]
      exact ⟨rfl, rfl⟩
  obtain ⟨d', hobj, hcoupon⟩ := exists_dualData T' (fun a => (Y a.1).1 a.2) hmate
    (fun s => (Y s).2) (fun s => (hends s).1) fun s => (hends s).2
  exact ⟨d', fun q hq => ⟨fun j => by simp only [hobj, hYn q hq], by rw [hcoupon, hYn q hq]⟩,
    fun t ht => ⟨fun j => by simp only [hobj, hYo t ht], by rw [hcoupon, hYo t ht]⟩⟩

end FurtherTheorems.GeneralisedOrbifolds

end
