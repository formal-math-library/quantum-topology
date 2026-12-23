/-
Framed tangles drawn by undotted tangles.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.Undirected
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnErased

/-!
# Framed tangles and undotted tangles

An undotted tangle draws a framed tangle when it draws its class.  Every undotted tangle draws some
framed tangle, and every framed tangle is drawn by exactly one undotted tangle.  The framed tangles
drawn by one undotted tangle are isotopic up to the directions of their components.

## Main definitions

* `FurtherNotions.KirbyHandles.Undotted.Draws`: an undotted tangle draws a framed tangle.

## Main results

* `FurtherNotions.KirbyHandles.Undotted.exists_draws`, `FurtherNotions.KirbyHandles.Undotted.Draws.eq`: the
  undotted tangle of a framed tangle.
* `FurtherNotions.KirbyHandles.Undotted.Draws.exists_reverse`,
  `FurtherNotions.KirbyHandles.Undotted.Draws.reverse`: the framed tangles of an undotted tangle.
* `FurtherNotions.KirbyHandles.Undotted.Draws.comp`, `FurtherNotions.KirbyHandles.Undotted.Draws.tensor`:
  composites and juxtapositions.
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
open TangleB (RibbonCat FT FramedHom)
open TangleB.RibbonCat (ofList ofWord)

noncomputable section

namespace FurtherNotions.KirbyHandles.Undotted

variable {A B V A' B' : Undotted} {T : A ⟶ B} {v w v' w' : List Bool} {F : FT.of v ⟶ FT.of w}
  {a c a' c' a'' c'' : ℕ}

/-- The undotted tangle `T` draws the framed tangle `S`: it draws the class of `S`. -/
def Draws (T : A ⟶ B) (S : FramedTangleB a c) : Prop :=
  ∃ (v w : FT) (F : v ⟶ w), DrawsClass T F ∧ FT.IsMember F S

/-- The undotted tangle of a class draws its members. -/
theorem DrawsClass.draws (h : DrawsClass T F) {S : FramedTangleB a c} (hS : FT.IsMember F S) :
    Draws T S :=
  ⟨_, _, _, h, hS⟩

/-- Every undotted tangle draws some framed tangle. -/
theorem exists_draws_of (T : A ⟶ B) : ∃ (a c : ℕ) (S : FramedTangleB a c), Draws T S := by
  obtain ⟨v, w, F, h⟩ := exists_drawsClass_of T
  obtain ⟨a, c, S, hS⟩ := FramedHom.exists_isClassOf F
  exact ⟨a, c, S, v, w, F, h, hS⟩

/-- **Every framed tangle is drawn by an undotted tangle.** -/
theorem exists_draws (S : FramedTangleB a c) :
    ∃ T : bundle S.botWord.length ⟶ bundle S.topWord.length, Draws T S := by
  obtain ⟨T, h⟩ := exists_drawsClass (FramedHom.mk S ⟨rfl, rfl⟩ : FT.of S.botWord ⟶ FT.of S.topWord)
  exact ⟨T, h.draws (FramedHom.isClassOf_mk S ⟨rfl, rfl⟩)⟩

namespace Draws

variable {S S' : FramedTangleB a c}

/-- The undotted tangle of a framed tangle draws its class. -/
theorem drawsClass (h : Draws T S) (hS : FT.IsMember F S) : DrawsClass T F := by
  obtain ⟨v', w', F', h, hS'⟩ := h
  obtain rfl : v = v' := hS.1.1.symm.trans hS'.1.1
  obtain rfl : w = w' := hS.1.2.symm.trans hS'.1.2
  obtain rfl : F = F' := FramedHom.IsClassOf.eq hS hS'
  exact h

/-- The lower ends of a drawn framed tangle. -/
theorem length_botWord (h : Draws T S) : S.botWord.length = A.rank := by
  obtain ⟨v, w, F, h, hS⟩ := h
  exact (congrArg List.length hS.1.1).trans h.length_eq.1

/-- The upper ends of a drawn framed tangle. -/
theorem length_topWord (h : Draws T S) : S.topWord.length = B.rank := by
  obtain ⟨v, w, F, h, hS⟩ := h
  exact (congrArg List.length hS.1.2).trans h.length_eq.2

/-- **A framed tangle is drawn by one undotted tangle only.** -/
theorem eq {T' : A ⟶ B} (h : Draws T S) (h' : Draws T' S) : T = T' := by
  obtain ⟨v, w, F, h, hS⟩ := h
  exact h.eq (h'.drawsClass hS)

/-- What is drawn depends on the isotopy class only. -/
theorem of_freeEndIsotopic (h : Draws T S) (hS : S.FreeEndIsotopic S') : Draws T S' := by
  obtain ⟨v, w, F, h, hF⟩ := h
  exact h.draws (FramedHom.IsClassOf.of_freeEndIsotopic hF hS)

/-- Framed tangles drawn by one undotted tangle have the same numbers of components. -/
theorem components (h : Draws T S) {S' : FramedTangleB a' c'} (h' : Draws T S') :
    a = a' ∧ c = c' := by
  obtain ⟨v, w, F, h, hS⟩ := h
  obtain ⟨v', w', F', h', hS'⟩ := h'
  obtain ⟨s, r, hr⟩ := (h.hasSameFraming h').exists_isClassOf_reverse hS
  exact hr.components hS'

/-- **Framed tangles drawn by one undotted tangle are isotopic** after some components of one are
reversed. -/
theorem exists_reverse (h : Draws T S) (h' : Draws T S') :
    ∃ (s : Fin a → Bool) (r : Fin c → Bool), (S.reverse s r).FreeEndIsotopic S' := by
  obtain ⟨v, w, F, h, hS⟩ := h
  obtain ⟨v', w', F', h', hS'⟩ := h'
  obtain ⟨s, r, hr⟩ := (h.hasSameFraming h').exists_isClassOf_reverse hS
  exact ⟨s, r, hr.freeEndIsotopic hS'⟩

/-- **The directions of the components do not matter.** -/
theorem reverse (h : Draws T S) (σ : Fin a → Bool) (ρ : Fin c → Bool) :
    Draws T (S.reverse σ ρ) := by
  obtain ⟨v, w, F, h, hS⟩ := h
  obtain ⟨f, rfl⟩ := FT.exists_classFunctor_map_eq (v := ofList v) (w := ofList w) F
  obtain ⟨W, hp, rfl⟩ : ∃ (W : List (Slab RibbonCat.sig)) (hp : IsPath (S := RibbonCat.sig) v W w),
      f = ofWord W hp := by
    clear h hS
    induction f using MonoidalQuotient.hom_induction with | _ f =>
    induction f using Autonomous.WordCat.hom_induction with | _ a =>
    exact ⟨a.slabs, a.isPath, rfl⟩
  obtain ⟨a', c', S₀, hb, hv, ⟨rfl, rfl⟩, hW⟩ := TangleB.exists_isMorseWord_of_isPath W hp
  have hS₀ : (FramedHom.stacking.real (ofWord W hp)).IsClassOf S₀ := by
    rw [FramedHom.stacking.real_ofWord]
    exact FramedHom.stacking.isClassOf_wordClass_of_isBlackboard hb hv hW
  obtain ⟨rfl, rfl⟩ := FramedHom.IsClassOf.components hS hS₀
  obtain ⟨σ', ρ', hiso⟩ := (FramedHom.IsClassOf.freeEndIsotopic hS hS₀).exists_reverse σ ρ
  obtain ⟨W', hW', e⟩ := hW.exists_reverse σ' ρ'
  have hb' : (S₀.reverse σ' ρ').IsBlackboard :=
    ⟨fun i t ht => hb.1 i _ (TangleB.revParam_mem_Icc _ ht), fun j t => hb.2 j _⟩
  have hcl := FramedHom.stacking.isClassOf_wordClass_of_isBlackboard hb' (hv.reverse σ' ρ') hW'
  rw [← FramedHom.stacking.real_ofWord] at hcl
  obtain ⟨A', B', T', h₁, h₂⟩ := exists_drawsClass_ofWord W' W hW'.isPath hp
    (hW.length_botWord_reverse σ' ρ') (e true)
  obtain rfl : A' = A := PROB.Presented.ext (h₂.length_eq.1.symm.trans h.length_eq.1)
  obtain rfl : B' = B := PROB.Presented.ext (h₂.length_eq.2.symm.trans h.length_eq.2)
  obtain rfl := h.eq h₂
  exact ⟨_, _, _, h₁, hcl.of_freeEndIsotopic hiso.symm⟩

/-- A framed tangle on top of another one. -/
theorem comp {T' : B ⟶ V} {S : FramedTangleB a c} {S' : FramedTangleB a' c'}
    {S'' : FramedTangleB a'' c''} (h : Draws T S) (h' : Draws T' S') (hP : S'.IsProduct S S'') :
    Draws (T ≫ T') S'' := by
  obtain ⟨v, w, F, h, hS⟩ := h
  obtain ⟨v', w', F', h', hS'⟩ := h'
  obtain rfl : v' = w := hS'.1.1.symm.trans (hP.1.botWord_eq_topWord.trans hS.1.2)
  exact ⟨_, _, _, h.comp h', StatementNotions.isMember_comp hS hS' hP⟩

/-- Framed tangles side by side. -/
theorem tensor {T' : A' ⟶ B'} {S : FramedTangleB a c} {S' : FramedTangleB a' c'}
    {S'' : FramedTangleB a'' c''} (h : Draws T S) (h' : Draws T' S') (hP : S.IsTensor S' S'') :
    Draws (T ⊗ₘ T') S'' := by
  obtain ⟨v, w, F, h, hS⟩ := h
  obtain ⟨v', w', F', h', hS'⟩ := h'
  exact ⟨_, _, _, h.tensor h', StatementNotions.isMember_tensor hS hS' hP⟩

end Draws

end FurtherNotions.KirbyHandles.Undotted

end
