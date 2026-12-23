/-
Functors on the shifted dotted Temperley–Lieb category with equal ranks have equal traces.
-/
import Canon.Lemmas.FurtherNotions.UnknotRigidity
import Mathlib.LinearAlgebra.Trace

/-!
# Ranks determine traces

A morphism of degree zero between shifted tensor powers of the essential circle is a combination of
diagrams of caps followed by cups.  So an endomorphism of `n` strands is a multiple of the identity
up to morphisms that pass through fewer strands, and traces of the latter are traces on fewer
strands.  Hence the ranks of a functor at the tensor powers determine the traces of all
endomorphisms, and the ranks at all direct summands.

## Main results

* `FurtherNotions.KirbyColour.isTurned`: morphisms as caps followed by cups.
* `FurtherNotions.KirbyColour.traceOn_eq`: equal ranks give equal traces.
* `FurtherNotions.KirbyColour.finrank_range_eq`: equal ranks at the images of idempotents.
-/

noncomputable section

open CategoryTheory

namespace FurtherNotions.KirbyColour

open FoamCat FoamCat.ShiftedDottedTL

variable {k : Type} [Field k]

/-- **Caps before cups**: combinations of diagrams of caps followed by cups. -/
inductive IsTurned : ∀ {t s : ℤ} {n m : ℕ}, (obj k t n ⟶ obj k s m) → Prop
  | id (t : ℤ) (n : ℕ) : IsTurned (𝟙 (obj k t n))
  | zero (t s : ℤ) (n m : ℕ) : IsTurned (0 : obj k t n ⟶ obj k s m)
  | add {t s : ℤ} {n m : ℕ} {f g : obj k t n ⟶ obj k s m} :
      IsTurned f → IsTurned g → IsTurned (f + g)
  | smul {t s : ℤ} {n m : ℕ} (c : k) {f : obj k t n ⟶ obj k s m} : IsTurned f → IsTurned (c • f)
  | cap {t u s : ℤ} {n n' m a b : ℕ} (h : a + DottedTLGen.cap.dom + b = n)
      (h' : a + DottedTLGen.cap.cod + b = n') (hd : DottedTLGen.cap.degree = t - u)
      {f : obj k u n' ⟶ obj k s m} : IsTurned f → IsTurned (gen .cap a b h h' hd ≫ f)
  | cup {t u s : ℤ} {n m m' a b : ℕ} (h : a + DottedTLGen.cup.dom + b = m)
      (h' : a + DottedTLGen.cup.cod + b = m') (hd : DottedTLGen.cup.degree = u - s)
      {f : obj k t n ⟶ obj k u m} : IsTurned f → IsTurned (f ≫ gen .cup a b h h' hd)

/-- A cup before a combination of caps followed by cups. -/
theorem IsTurned.cup_comp {t s : ℤ} {n m : ℕ} {f : obj k t n ⟶ obj k s m} (hf : IsTurned f) :
    ∀ {u : ℤ} {l a b : ℕ} (h : a + DottedTLGen.cup.dom + b = l)
      (h' : a + DottedTLGen.cup.cod + b = n) (hd : DottedTLGen.cup.degree = u - t),
      IsTurned (gen .cup a b h h' hd ≫ f) := by
  induction hf with
  | id t n =>
    intro u l a b h h' hd
    rw [Category.comp_id, ← Category.id_comp (gen _ _ _ _ _ _)]
    exact .cup h h' hd (.id _ _)
  | zero t s n m => intros; rw [Limits.comp_zero]; exact .zero _ _ _ _
  | add _ _ ihf ihg => intros; rw [Preadditive.comp_add]; exact (ihf _ _ _).add (ihg _ _ _)
  | smul c _ ih => intros; rw [Linear.comp_smul]; exact (ih _ _ _).smul c
  | @cap t u s n n' m c d h₁ h₁' hd₁ f hf ih =>
    intro u' l a b h h' hd
    obtain rfl : t = u := by simp only [DottedTLGen.degree] at hd₁; omega
    obtain rfl : u' = t := by simp only [DottedTLGen.degree] at hd; omega
    have q := h
    have q' := h'
    have q₁ := h₁
    have q₁' := h₁'
    simp only [DottedTLGen.dom, DottedTLGen.cod] at q q' q₁ q₁'
    obtain rfl : l = n' := by omega
    rw [← Category.assoc]
    rcases lt_or_ge (c + 1) a with hc | hc
    · rw [← gen_exchange .cap .cup (b := d - 2) (a' := a - 2) (b' := b) (m := l - 2)
        (h₁ := by simp only [DottedTLGen.dom]; omega) (h₂ := by simp only [DottedTLGen.cod]; omega)
        (h₃ := by simp only [DottedTLGen.dom]; omega) (h₄ := by simp only [DottedTLGen.cod]; omega)
        (e₁ := degree_cap _) (e₂ := degree_cup _) (by simp only [DottedTLGen.dom]; omega) rfl rfl,
        Category.assoc]
      exact .cap _ _ _ (ih _ _ _)
    rcases lt_or_ge (a + 1) c with hc' | hc'
    · rw [gen_exchange .cup .cap (c := c - 2) (d := d) (m' := l - 2) (c' := a) (d' := b - 2)
        (h₅ := by simp only [DottedTLGen.dom]; omega) (h₆ := by simp only [DottedTLGen.cod]; omega)
        (h₇ := by simp only [DottedTLGen.dom]; omega) (h₈ := by simp only [DottedTLGen.cod]; omega)
        (e₃ := degree_cap _) (e₄ := degree_cup _) (by simp only [DottedTLGen.dom]; omega) rfl rfl,
        Category.assoc]
      exact .cap _ _ _ (ih _ _ _)
    obtain rfl | rfl | rfl : a = c + 1 ∨ a = c ∨ c = a + 1 := by omega
    · rw [show gen (k := k) .cup (c + 1) b h h' hd ≫ gen .cap c d h₁ h₁' hd₁ = 𝟙 _ from
        Subtype.ext (DottedTL.cup_cap_right rfl (by omega) h h' h₁ h₁'), Category.id_comp]
      exact hf
    · rw [show gen (k := k) .cup a b h h' hd ≫ gen .cap a d h₁ h₁' hd₁ = (2 : k) • 𝟙 _ from
        Subtype.ext (DottedTL.cup_cap_self rfl (by omega) h h' h₁ h₁'), Linear.smul_comp,
        Category.id_comp]
      exact hf.smul 2
    · rw [show gen (k := k) .cup a b h h' hd ≫ gen .cap (a + 1) d h₁ h₁' hd₁ = 𝟙 _ from
        Subtype.ext (DottedTL.cup_cap_left rfl (by omega) h h' h₁ h₁'), Category.id_comp]
      exact hf
  | cup h₁ h₁' hd₁ _ ih =>
    intros
    rw [← Category.assoc]
    exact .cup h₁ h₁' hd₁ (ih _ _ _)

/-- **Every morphism of degree zero is a combination of caps followed by cups.** -/
theorem isTurned {t s : ℤ} {n m : ℕ} (f : obj k t n ⟶ obj k s m) (hts : t = s) : IsTurned f := by
  induction f using hom_induction with
  | id t n => exact .id t n
  | zero t s n m => exact .zero t s n m
  | add t s n m f g hf hg => exact (hf hts).add (hg hts)
  | smul t s n m c f hf => exact (hf hts).smul c
  | gen t u s n n' m g a b hn hn' hd f hf =>
    rcases g with ⟨⟩ | (_ | _)
    · rw [eq_zero_of_degree (Or.inr (by simp only [DottedTLGen.degree] at hd; omega)) f,
        Limits.comp_zero]
      exact .zero _ _ _ _
    · exact (hf (by simp only [DottedTLGen.degree] at hd; omega)).cup_comp _ _ _
    · exact .cap _ _ _ (hf (by simp only [DottedTLGen.degree] at hd; omega))

variable {G G' : ShiftedDottedTL k ⥤ ModuleCat.{0} k}

/-- The trace of an endomorphism. -/
abbrev traceOn (G : ShiftedDottedTL k ⥤ ModuleCat.{0} k) {X : ShiftedDottedTL k} (f : X ⟶ X) : k :=
  LinearMap.trace k _ (G.map f).hom

/-- The trace of a composition of two morphisms does not depend on their order. -/
theorem traceOn_comm (hG : ∀ X, Module.Finite k (G.obj X)) {X Y : ShiftedDottedTL k} (f : X ⟶ Y)
    (g : Y ⟶ X) : traceOn G (f ≫ g) = traceOn G (g ≫ f) := by
  have := hG X
  have := hG Y
  rw [traceOn, traceOn, G.map_comp, G.map_comp, ModuleCat.hom_comp, ModuleCat.hom_comp]
  exact LinearMap.trace_comp_comm' _ _

variable [G.Additive] [G'.Additive] [Functor.Linear k G] [Functor.Linear k G']

/-- **Equal ranks give equal traces.** -/
theorem traceOn_eq (hG : ∀ X, Module.Finite k (G.obj X)) (hG' : ∀ X, Module.Finite k (G'.obj X))
    (hrank : ∀ t n, Module.finrank k (G.obj (obj k t n)) = Module.finrank k (G'.obj (obj k t n)))
    (n : ℕ) : ∀ (t : ℤ) (f : obj k t n ⟶ obj k t n), traceOn G f = traceOn G' f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have key : ∀ {t s : ℤ} {n' m : ℕ} {f : obj k t n' ⟶ obj k s m}, IsTurned f → n' = n →
        ∀ h : obj k s m = obj k t n', traceOn G (f ≫ eqToHom h) = traceOn G' (f ≫ eqToHom h) := by
      intro t s n' m f hf
      induction hf with
      | id t n' =>
        rintro rfl h
        have := hG (obj k t n')
        have := hG' (obj k t n')
        rw [eqToHom_refl, Category.comp_id, traceOn, traceOn, G.map_id, G'.map_id, ModuleCat.hom_id,
          ModuleCat.hom_id, LinearMap.trace_id, LinearMap.trace_id, hrank]
      | zero =>
        intro _ h
        rw [Limits.zero_comp, traceOn, traceOn, G.map_zero, G'.map_zero, ModuleCat.hom_zero,
          ModuleCat.hom_zero, map_zero, map_zero]
      | add _ _ ihf ihg =>
        intro hn h
        simp only [traceOn, Preadditive.add_comp, G.map_add, G'.map_add, ModuleCat.hom_add, map_add]
        exact congrArg₂ (· + ·) (ihf hn h) (ihg hn h)
      | smul c _ ihf =>
        intro hn h
        simp only [traceOn, Linear.smul_comp, Functor.map_smul, ModuleCat.hom_smul, map_smul]
        exact congrArg (c • ·) (ihf hn h)
      | @cap t u s n' n'' m a b h₁ h₁' hd f hf =>
        rintro rfl h
        rw [Category.assoc, traceOn_comm hG, traceOn_comm hG']
        exact ih n'' (by simp only [DottedTLGen.dom, DottedTLGen.cod] at h₁ h₁'; omega) _ _
      | @cup t u s n' m m' a b h₁ h₁' hd f hf =>
        rintro rfl h
        rw [Category.assoc, traceOn_comm hG, traceOn_comm hG']
        have := (obj_inj h).2
        exact ih m (by simp only [DottedTLGen.dom, DottedTLGen.cod] at h₁ h₁'; omega) _ _
    intro t f
    simpa using key (isTurned f rfl) rfl rfl

/-- **Equal ranks at tensor powers give equal ranks at their direct summands.** -/
theorem finrank_range_eq [CharZero k] (hG : ∀ X, Module.Finite k (G.obj X))
    (hG' : ∀ X, Module.Finite k (G'.obj X))
    (hrank : ∀ t n, Module.finrank k (G.obj (obj k t n)) = Module.finrank k (G'.obj (obj k t n)))
    {t : ℤ} {n : ℕ} {e : obj k t n ⟶ obj k t n} (he : e ≫ e = e) :
    Module.finrank k (LinearMap.range (G.map e).hom) =
      Module.finrank k (LinearMap.range (G'.map e).hom) := by
  have key : ∀ (F : ShiftedDottedTL k ⥤ ModuleCat.{0} k), (∀ X, Module.Finite k (F.obj X)) →
      (Module.finrank k (LinearMap.range (F.map e).hom) : k) = traceOn F e := fun F hF => by
    have := hF (obj k t n)
    have h : IsIdempotentElem (F.map e).hom := by
      have := congrArg (fun f => (F.map f).hom) he
      rwa [F.map_comp, ModuleCat.hom_comp] at this
    exact (LinearMap.IsIdempotentElem.isProj_range _ h).trace.symm
  exact Nat.cast_injective (R := k)
    ((key G hG).trans ((traceOn_eq hG hG' hrank n t e).trans (key G' hG').symm))

end FurtherNotions.KirbyColour

end
