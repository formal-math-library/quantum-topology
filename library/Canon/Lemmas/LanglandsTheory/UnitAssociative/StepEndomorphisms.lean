import Canon.Lemmas.LanglandsTheory.Translations.StepOperation

/-!
# Successive steps have no other endomorphisms

An endomorphism of the convolution of steps with one label, or of its part at the output, is the
identity: every step comes from a step, so the map of positions is a bijection, and it keeps the
order of the steps, as the composite is the convolution again.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.UnitAssociative.eq_id_outputPart`: the part at the output.
* `LanglandsTheory.UnitAssociative.eq_id_stepsOperation`: the steps.
-/

noncomputable section

universe u

open CategoryTheory InfinityCat LanglandsStatement

namespace LanglandsTheory.UnitAssociative

/-- A map of steps that moves no position is the identity. -/
theorem eq_id_of_index_eq {p : ℕ} (g : steps.{u + 1} p ⟶ steps p)
    (h : ∀ a : Fin p, g.index a = some a) : g = 𝟙 _ := by
  refine FactorisationOperad.Hom.ext_of (funext h)
    (fun a b _ _ i => Subsingleton.elim (α := Fin 1) _ _) fun b j a a' => iff_of_false ?_ id
  intro hb
  obtain ⟨⟨-, ha, -⟩, -, ha', -⟩ := g.meets_of_before b j a a' hb
  obtain rfl : a = b := Option.some_injective _ ((h a).symm.trans ha)
  obtain rfl : a' = a := Option.some_injective _ ((h a').symm.trans ha')
  exact g.before_irrefl _ _ _ hb

/-- One step has no other endomorphism. -/
theorem eq_id_steps_one (g : steps.{u + 1} 1 ⟶ steps 1) : g = 𝟙 _ :=
  eq_id_of_index_eq g fun a => by
    obtain ⟨a', h, -⟩ := g.exists_eq_label a rfl (0 : Fin 1)
    obtain rfl : a' = a := Subsingleton.elim (α := Fin 1) _ _
    exact h

variable {p : ℕ}

/-- **The part at the output has no other endomorphism.** -/
theorem eq_id_outputPart
    (f : Hecke.outputPart (Translations.stepsOperation.{u} p) ⟶
      Hecke.outputPart (Translations.stepsOperation p)) : f = 𝟙 _ :=
  Operation.Hom.ext (eq_id_steps_one f.pre) (eq_id_steps_one f.post)

/-- **The convolution of steps has no other endomorphism.** -/
theorem eq_id_stepsOperation
    (f : Translations.stepsOperation.{u} p ⟶ Translations.stepsOperation p) : f = 𝟙 _ := by
  have hpost : f.post = 𝟙 (steps 1) := eq_id_steps_one f.post
  have hfac : f.pre ≫ stepsMap (all (p + 1)) (surjective_all p) =
      stepsMap (all (p + 1)) (surjective_all p) := by
    refine Eq.trans (congrArg (f.pre ≫ ·) ?_) f.fac
    rw [hpost]
    exact (Category.comp_id _).symm
  refine Operation.Hom.ext (eq_id_of_index_eq f.pre ?_) hpost
  choose s hs _ using fun b : Fin (p + 1) => f.pre.exists_eq_label b rfl (0 : Fin 1)
  have hmono : StrictMono s := by
    intro b b' hbb
    have hm : ∀ c : Fin (p + 1), FactorisationOperad.Meets
        (f.pre.index ≫ (stepsMap.{u + 1} (all (p + 1)) (surjective_all p)).index)
        (FactorisationOperad.compLabel f.pre (stepsMap (all (p + 1)) (surjective_all p)))
        (0 : Fin 1) (0 : Fin 1) (s c) := fun c =>
      (FactorisationOperad.meets_comp_iff f.pre (stepsMap (all (p + 1)) (surjective_all p))).2
        ⟨rfl, c, hs c, rfl, (0 : Fin 1), trivial⟩
    have key : (f.pre.comp (stepsMap (all (p + 1)) (surjective_all p))).before (0 : Fin 1)
        (0 : Fin 1) (s b) (s b') :=
      ⟨hm b, hm b', Or.inr ⟨b, b', hs b, hs b', rfl, rfl, hbb⟩⟩
    rw [show f.pre.comp (stepsMap (all (p + 1)) (surjective_all p)) = _ from hfac] at key
    exact key.2.2
  have hid : s = id := StrictMono.range_inj hmono strictMono_id |>.1
    (by rw [Set.range_id, (Finite.injective_iff_surjective.1 hmono.injective).range_eq])
  intro a
  simpa [hid] using hs a

end LanglandsTheory.UnitAssociative

end
