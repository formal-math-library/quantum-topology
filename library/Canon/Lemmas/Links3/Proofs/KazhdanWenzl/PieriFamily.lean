/-
The objects of the Pieri system of a Hecke tower obey the Pieri rule.
-/
import Canon.Lemmas.KazhdanWenzl.HeckeTowerPieri
import Canon.Lemmas.Links3.KazhdanWenzl.PieriRule
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Pieri systems and Pieri families

A Hecke tower gives a Pieri system: objects with scalar endomorphisms, labelled by the Young
diagrams with at most `n` rows, and decompositions of their products with the object `X`.  When
monomorphisms split, these objects are simple and obey the Pieri rule for `X`.  When Schur's lemma
holds, conversely every family of objects that obeys this rule is that of a Pieri system.

## Main results

* `Published3.Links.PieriFamily.isPieriFamily_pieri`
* `Published3.Links.PieriFamily.isPieriFamily_iff`
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl HeckeAlgebraB.ContentRep

universe v u

namespace Published3.Links.PieriFamily

variable {C : Type u} [Category.{v} C] [Preadditive C] {n : ℕ}

/-- An object that is not zero and has only scalar endomorphisms is simple when monomorphisms
split. -/
theorem simple_of_scalar {k : Type*} [Field k] [Linear k C] [SplitMonoCategory C] {A : C}
    (h : ∀ f : A ⟶ A, ∃ c : k, f = c • 𝟙 A) (h0 : 𝟙 A ≠ 0) : Simple A where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · rintro _ rfl
      exact h0 (by rw [← IsIso.inv_hom_id (0 : Y ⟶ A), comp_zero])
    · intro hf
      have := isSplitMono_of_mono f
      obtain ⟨c, hc⟩ := h (retraction f ≫ f)
      have h1 : f = c • f := by
        have h2 : f ≫ retraction f ≫ f = f := by rw [IsSplitMono.id_assoc]
        rw [hc, Linear.comp_smul, Category.comp_id] at h2
        exact h2.symm
      have hc1 : c = 1 := by
        by_contra hne
        have h3 : (1 - c) • f = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
        exact hf ((smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (Ne.symm hne)))
      exact ⟨retraction f, IsSplitMono.id f, by rw [hc, hc1, one_smul]⟩

/-- A direct sum over the diagrams with one box more, by inclusions and projections for all diagrams
of the next level. -/
theorem exists_incl_proj {T : YoungDiagram → C} {m : ℕ} (l : YDn n m) {A : C}
    [HasBiproduct fun ν : {ν // AddsBox n l.1 ν} => T ν]
    (e : A ≅ ⨁ fun ν : {ν // AddsBox n l.1 ν} => T ν) :
    ∃ (incl : ∀ j : YDn n (m + 1), T j.1 ⟶ A) (proj : ∀ j : YDn n (m + 1), A ⟶ T j.1),
      (∀ j, YDn.edge n m l j → incl j ≫ proj j = 𝟙 _) ∧ (∀ j, ¬ YDn.edge n m l j → incl j = 0) ∧
        (∀ j, ¬ YDn.edge n m l j → proj j = 0) ∧ ∑ j, proj j ≫ incl j = 𝟙 A := by
  classical
  obtain ⟨μ, rfl, hμ⟩ := l
  have := Fintype.ofFinite {ν // AddsBox n μ ν}
  let F : {ν // AddsBox n μ ν} → C := fun ν => T ν
  let E : YDn n (μ.card + 1) → Prop := YDn.edge n _ ⟨μ, rfl, hμ⟩
  let v : ∀ j, E j → {ν // AddsBox n μ ν} := fun j h => ⟨j.1, j.2.2, h, j.2.1⟩
  let incl : ∀ j : YDn n (μ.card + 1), T j.1 ⟶ A := fun j =>
    if he : E j then biproduct.ι F (v j he) ≫ e.inv else 0
  let proj : ∀ j : YDn n (μ.card + 1), A ⟶ T j.1 := fun j =>
    if he : E j then e.hom ≫ biproduct.π F (v j he) else 0
  have hi : ∀ j he, incl j = biproduct.ι F (v j he) ≫ e.inv := fun j he => dif_pos he
  have hp : ∀ j he, proj j = e.hom ≫ biproduct.π F (v j he) := fun j he => dif_pos he
  refine ⟨incl, proj, fun j he => ?_, fun j he => dif_neg he, fun j he => dif_neg he, ?_⟩
  · rw [hi j he, hp j he, Category.assoc, Iso.inv_hom_id_assoc]
    exact biproduct.ι_π_self F _
  · refine (Fintype.sum_of_injective PieriRule.label (PieriRule.label_injective μ)
      (fun ν => e.hom ≫ (biproduct.π F ν ≫ biproduct.ι F ν) ≫ e.inv) _ (fun j hj => ?_)
      fun ν => ?_).symm.trans ?_
    · rw [show incl j = 0 from dif_neg fun he => hj ⟨v j he, rfl⟩, comp_zero]
    · rw [hi (PieriRule.label ν) ν.2.2.1, hp (PieriRule.label ν) ν.2.2.1, Category.assoc,
        Category.assoc]
      rfl
    · rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total, Category.id_comp,
        Iso.hom_inv_id]

variable [MonoidalCategory C] {X : C}

/-- The rule only depends on the objects of the diagrams with at most `n` rows. -/
theorem isPieriFamily_congr {T T' : YoungDiagram → C} (h : ∀ μ, μ.colLen 0 ≤ n → T μ = T' μ)
    (hT : IsPieriFamily n X T) : IsPieriFamily n X T' where
  unit := by
    rw [← h ⊥ (by rw [YoungDiagram.colLen_bot]; exact n.zero_le)]
    exact hT.unit
  simple μ hμ := h μ hμ ▸ hT.simple μ hμ
  eq_of_iso μ ν hμ hν := h μ hμ ▸ h ν hν ▸ hT.eq_of_iso μ ν hμ hν
  tensor μ hμ := by
    have h1 : (fun ν : {ν // AddsBox n μ ν} => T ν) = fun ν : {ν // AddsBox n μ ν} => T' ν :=
      funext fun ν => h ν ν.2.1
    have h2 := hT.tensor μ hμ
    rw [h μ hμ, h1] at h2
    exact h2

variable {k : Type*} [Field k] [Linear k C]

/-- **The objects of a Hecke tower obey the Pieri rule.** -/
theorem isPieriFamily_pieri [IsIdempotentComplete C] [MonoidalPreadditive C] [SplitMonoCategory C]
    {t : kˣ} {ht : Admissible t} (W : HeckeTower ht n X) :
    IsPieriFamily n X (PieriRule.obj W.pieri) :=
  PieriRule.isPieriFamily _ fun m l => simple_of_scalar (W.pieri.scalar m l) (W.pieri.ne_zero m l)

/-- **Pieri systems are Pieri families.**  Let monomorphisms split and Schur's lemma hold.  A family
of objects obeys the Pieri rule exactly when it is the family of objects of a Pieri system. -/
theorem isPieriFamily_iff [SplitMonoCategory C] [HasKernels C] [IsAlgClosed k]
    [∀ A B : C, FiniteDimensional k (A ⟶ B)] (T : YoungDiagram → C) : IsPieriFamily n X T ↔
      ∃ P : PieriSystem k X (YDn n) (YDn.edge n), ∀ m l, P.T m l = T l.1 := by
  constructor
  · intro h
    have hs : ∀ {m} (l : YDn n m), Simple (T l.1) := fun l => h.simple l.1 l.2.2
    have hR : ∀ {m} (l : YDn n m), _ := fun {m} l =>
      let ⟨_, ⟨e⟩, _⟩ := h.tensor l.1 l.2.2
      exists_incl_proj l e
    have hL : ∀ {m} (l : YDn n m), _ := fun {m} l =>
      let ⟨_, _, ⟨e⟩⟩ := h.tensor l.1 l.2.2
      exists_incl_proj l e
    choose inclR projR hR1 hR2 hR3 hR4 using @hR
    choose inclL projL hL1 hL2 hL3 hL4 using @hL
    refine ⟨{
      T := fun m l => T l.1
      orth := fun m l l' hne => ?_
      scalar := fun m l f => ?_
      ne_zero := fun m l => ?_
      root := YDn.bot n
      root_unique := YDn.eq_bot
      unitIso := h.unit.some
      inclR := fun {m} => inclR
      projR := fun {m} => projR
      inclR_projR := fun {m} => hR1
      inclR_eq_zero := fun {m} => hR2
      projR_eq_zero := fun {m} => hR3
      sum_projR_inclR := fun {m} => hR4
      inclL := fun {m} => inclL
      projL := fun {m} => projL
      inclL_projL := fun {m} => hL1
      inclL_eq_zero := fun {m} => hL2
      projL_eq_zero := fun {m} => hL3
      sum_projL_inclL := fun {m} => hL4 }, fun m l => rfl⟩
    · have := hs l
      have := hs l'
      have h0 : ∀ f : T l.1 ⟶ T l'.1, f = 0 := fun f => by
        by_contra hf
        have := isIso_of_hom_simple hf
        exact hne (Subtype.ext (h.eq_of_iso _ _ l.2.2 l'.2.2 (l.2.1.trans l'.2.1.symm) ⟨asIso f⟩))
      exact ⟨fun f g => (h0 f).trans (h0 g).symm⟩
    · have := hs l
      obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
      exact ⟨c, hc.symm⟩
    · have := hs l
      exact id_nonzero _
  · rintro ⟨P, hP⟩
    refine isPieriFamily_congr (fun μ hμ => ?_) (PieriRule.isPieriFamily P fun m l =>
      simple_of_scalar (P.scalar m l) (P.ne_zero m l))
    exact (dif_pos hμ).trans (hP _ _)

end Published3.Links.PieriFamily
