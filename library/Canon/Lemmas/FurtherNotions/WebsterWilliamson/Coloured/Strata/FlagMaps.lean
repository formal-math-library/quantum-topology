import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.SheafClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.LevelSteps

/-!
# Maps to the pieces for all levels after all strands are divided

Let all letters of a coloured diagram have supports. The maps to the pieces of the weight filtration
have inverse images where all strands are divided, without a condition on the support. So they can
be compared for different levels.

## Main definitions

* `FurtherNotions.WebsterWilliamson.ClosedOver.whole hf`: a smooth quotient stack without conditions on
  the sections.
* `FurtherNotions.WebsterWilliamson.flagsToLevel hκ hσ`: the map that merges the strands.
* `FurtherNotions.WebsterWilliamson.flagsToCorrespondence hκ hσ h`: the map to a correspondence of
  neighbouring levels.
-/

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack Web
open _root_.StatementNotions.WebsterWilliamson

universe w

noncomputable section

/-- The points over the zero ring lie in every open substack. -/
theorem WebsterWilliamson.QuotientStack.OpenPart.mem_of_subsingleton {k : Type} [CommRing k]
    {S : QuotientStack k} (U : OpenPart S) {A : Type} [CommRing A] [Algebra k A] [Subsingleton A]
    (x : S.Points A) : x ∈ U.1 A := by
  obtain ⟨I, hI⟩ := U.2 A x
  simpa using (hI A (.id k A)).2 (Subsingleton.elim _ _)

namespace FurtherNotions.WebsterWilliamson

open ClosedOver

section Whole

variable {k : Type} [CommRing k] {S T : QuotientStack k} {f : Map T S} (hf : f.IsSmooth)

variable (S) in
/-- The open substack with no points over nonzero algebras. -/
def emptyPart : OpenPart S :=
  ⟨fun A _ _ ↦ ⟨{_x | Subsingleton A}, fun _ _ h ↦ h⟩, fun A _ _ _ ↦ ⟨⊥, fun B _ _ _ ↦ by
    rw [Ideal.map_bot, Ideal.eq_top_iff_one, Ideal.mem_bot]
    exact subsingleton_iff_zero_eq_one.symm.trans eq_comm⟩⟩

/-- A smooth quotient stack over `S`, without conditions on the sections. -/
def ClosedOver.whole : ClosedOver S where
  source := T
  map := f
  isSmooth := hf
  support := emptyPart T
  closed := emptyPart T

/-- The maps from a smooth quotient stack without conditions on the sections. -/
def ClosedOver.wholeHom {Q : ClosedOver S} (hQ : ∀ (A : Type) [CommRing A] [Algebra k A]
    (x : Q.source.Points A), x ∈ Q.closed.1 A → Subsingleton A) {g : Map T Q.source}
    (hg : g.IsSmooth) (h : Q.map.comp g = f) : (whole hf).Hom Q where
  toMap := g
  isSmooth := hg
  comp_toMap := h
  mem_support A _ _ x hx := by
    have : Subsingleton A := hx
    exact OpenPart.mem_of_subsingleton _ _
  mem_closed A _ _ x hx := hQ A _ hx

end Whole

/-- There are no conditions on the sections. -/
theorem ClosedOver.isWhole_whole {k : Type} [Field k] {S T : QuotientStack k} {f : Map T S}
    (hf : f.IsSmooth) : (whole hf).IsWhole :=
  ⟨fun _ _ _ _ h ↦ h, fun _ _ _ _ h ↦ h⟩

section Correspondence

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {S : QuotientStack k} {X : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))}
  {c : ChernClasses.{w} k F ℓ} {P Q : ClosedOver S}

/-- The inverse image of the product of an inverse image with a power of a Chern class. -/
theorem pullMaps_mulMaps_pullMaps {M : ClosedOver S} {l : M.Hom Q} {g : P.Hom M} {f : P.Hom Q}
    (h : l.toMap.comp g.toMap = f.toMap) {χ : Character M.source} {χ' : Character P.source}
    (hχ : χ.pullback g.toMap = χ') (i : ℕ) (u : Maps F ℓ X Q) :
    g.pullMaps (mulMaps c χ i (l.pullMaps u)) = mulMaps c χ' i (f.pullMaps u) := by
  rw [g.pullMaps_mulMaps c hχ, g.pullMaps_pullMaps l h]

end Correspondence

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)}
  (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) {σ : ι → ℤˣ} {k : Type} [Field k]
  {A B : ι → ℕ} {t : ι} {n : Fin (m t)} (hσ : ∀ t, σ t = -1)

include hσ in
/-- If all letters have supports, then no columns have to vanish. -/
theorem subsingleton_of_mem_closed {R : Type} [CommRing R] [Algebra k R]
    {x : (kernelOver k hκ σ A).source.Points R} (h : x ∈ (kernelOver k hκ σ A).closed.1 R) :
    Subsingleton R := by
  refine subsingleton_of_zero_eq_one (Ideal.mem_bot.1 ((Ideal.eq_top_iff_one _).1
    (Eq.trans (.symm (Ideal.span_eq_bot.2 ?_)) h))).symm
  rintro _ ⟨_, _, ⟨t, -, -, j, hj, -⟩, -⟩
  simp [Set.indicator, hσ t] at hj

variable (W k) in
/-- The quotient stack where all strands are divided, without conditions on the sections. -/
def flagsOver : ClosedOver (W.stack k) :=
  whole W.isFlag_fromFlags.isSmooth

/-- The map to the quotient stack of a level. -/
def flagsToLevel : (flagsOver W k).Hom (kernelOver k hκ σ A) :=
  wholeHom W.isFlag_fromFlags.isSmooth (fun _ _ _ _ ↦ subsingleton_of_mem_closed hκ hσ)
    (isSmooth_flagsToKernel κ A k)
    (Web.Hom.map_comp (W.fromRefined (kernelColumns κ A)) (flagsToKernel κ A))

section Step

variable (h : IsStep σ t n A B)

/-- The map to a correspondence of neighbouring levels. -/
def flagsToCorrespondence : (flagsOver W k).Hom (levelCorrespondence hκ h).middle :=
  (flagsToLevel hκ hσ).toPullback
    ((kernelWeb κ B).isSmooth_fromRefined (kernelColumns (W := W) κ A) k)
    ((flagsToMiddle κ A B).isSmooth_map k Function.injective_id fun _ _ _ ↦ id)
    (Web.Hom.map_comp ((kernelWeb κ B).fromRefined (kernelColumns (W := W) κ A))
      (flagsToMiddle κ A B))

theorem left_comp_flagsToCorrespondence : (levelCorrespondence (k := k) hκ h).left.toMap.comp
    (flagsToCorrespondence hκ hσ h).toMap = (flagsToLevel hκ hσ).toMap :=
  Web.Hom.map_comp fromMiddleWeb (flagsToMiddle κ A B)

theorem right_comp_flagsToCorrespondence : (levelCorrespondence (k := k) hκ h).right.toMap.comp
    (flagsToCorrespondence hκ hσ h).toMap = (flagsToLevel hκ hσ).toMap :=
  Web.Hom.map_comp ((kernelWeb κ B).fromRefined (kernelColumns (W := W) κ A)) (flagsToMiddle κ A B)

end Step

end FurtherNotions.WebsterWilliamson
