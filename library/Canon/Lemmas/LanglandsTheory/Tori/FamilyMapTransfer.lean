import Canon.Lemmas.LanglandsTheory.Tori.SourceTwist

/-!
# Moving a map of families from one Satake functor to another

For two maps of colours of which one is naturally equivalent to a twist followed by the other, an
equivalence onto the source of the second, after an automorphism of its domain that twists the
colours, gives an equivalence onto the source of the first.  It keeps the structure strictly and
colours up to natural equivalence, as a Langlands functor asks (Gaitsgory–Raskin, *Proof of the
geometric Langlands conjecture I*, 1.5).

## Main results

* `LanglandsTheory.exists_equivalenceOnto_twistedSource`: the equivalence.
-/

universe u

open CategoryTheory SSet Simplicial Limits InfinityCat LanglandsSpectral

namespace LanglandsTheory

variable {A B K Q R T : SSet.{u}} {qK : K ⟶ T} {qQ : Q ⟶ T} {qR : R ⟶ T} {a : A ⟶ K}
  {colours : A ⟶ Q} {S S' : R ⟶ Q} {b : B ⟶ K} {coloursB : B ⟶ R}

/-- An equivalence over a base is one over any base below it. -/
theorem isEquivalenceOver_compBase {X Y W : SSet.{u}} {p : X ⟶ K} {q : Y ⟶ K} {m : K ⟶ W}
    [InnerFibration (p ≫ m)] [InnerFibration (q ≫ m)] {e : X ⟶ Y}
    (h : IsEquivalenceOver p q e) : IsEquivalenceOver (p ≫ m) (q ≫ m) e := by
  obtain ⟨he, g, hg, h₁, h₂⟩ := h
  refine ⟨by rw [reassoc_of% he], g, by rw [reassoc_of% hg], ?_, ?_⟩
  · simpa using areNaturallyEquivalentOver_comp_base (r := p ≫ m) (m := m) (𝟙 X)
      (Category.id_comp _) h₁
  · simpa using areNaturallyEquivalentOver_comp_base (r := q ≫ m) (m := m) (𝟙 Y)
      (Category.id_comp _) h₂

/-- **Transfer along a twist.**  An equivalence onto the source of `S` that keeps the structure,
and colours up to equivalence, gives one onto the source of a map naturally equivalent to `t`
followed by `S`, if an automorphism `Θ` of the domain twists its colours by `t`; on the family it
is `Θ` followed by the given one, up to equivalence over the structure. -/
theorem exists_equivalenceOnto_twistedSource [InnerFibration qQ]
    (hR : InfinityCat.IsIsofibration qR) [Quasicategory K] (w : a ≫ qK = colours ≫ qQ)
    (hr : InfinityCat.IsIsofibration (pullback.lift a colours w : A ⟶ pullback qK qQ))
    (hS : S ≫ qQ = qR) {t : R ⟶ R} (ht : IsEquivalenceOver qR qR t)
    (h : AreNaturallyEquivalentOver qQ S' (t ≫ S)) [InnerFibration b]
    {Ψ : B ⟶ pullback colours S} (hΨ : IsEquivalenceOver b (pullback.fst colours S ≫ a) Ψ)
    (hΨc : AreNaturallyEquivalentOver qR (Ψ ≫ pullback.snd colours S) coloursB)
    {Θ : B ⟶ B} (hΘ : IsEquivalenceOver b b Θ)
    (hΘc : AreNaturallyEquivalentOver qR (Θ ≫ coloursB) (coloursB ≫ t)) :
    ∃ Ψ' : B ⟶ pullback colours S',
      IsEquivalenceOver b (pullback.fst colours S' ≫ a) Ψ' ∧
        AreNaturallyEquivalentOver qR (Ψ' ≫ pullback.snd colours S') coloursB ∧
          AreNaturallyEquivalentOver a (Ψ' ≫ pullback.fst colours S')
            (Θ ≫ Ψ ≫ pullback.fst colours S) := by
  obtain ⟨E, ⟨hE, D, hD, hED, hDE⟩, hEa, hEs⟩ :=
    exists_isEquivalenceOver_twistedSource hR w hr hS ht h
  obtain ⟨htq, t', ht', htt', -⟩ := ht
  have := hR.1
  have := hR.2.1
  have := hR.2.2.1
  have := hr.1
  have := quasicategory_of_innerFibration b
  have := hEa.innerFibration
  have := hED.innerFibration
  have := hDE.innerFibration
  have := quasicategory_of_innerFibration (pullback.fst colours S ≫ a)
  have := quasicategory_of_innerFibration (pullback.fst colours S' ≫ a)
  have hDf : AreNaturallyEquivalentOver a (D ≫ pullback.fst colours S')
      (pullback.fst colours S) := by
    refine areNaturallyEquivalentOver_trans (areNaturallyEquivalentOver_symm
      (CatTransfer.areNaturallyEquivalentOver_comp_left D hEa)) ?_
    simpa using areNaturallyEquivalentOver_comp_base (r := a) (m := 𝟙 K)
      (pullback.fst colours S) (Category.comp_id _).symm hDE
  have hDs : AreNaturallyEquivalentOver qR ((D ≫ pullback.snd colours S') ≫ t)
      (pullback.snd colours S) := by
    have hw : pullback.snd colours S ≫ qR = (pullback.fst colours S ≫ a) ≫ qK := by
      rw [Category.assoc, w, pullback.condition_assoc, hS]
    simpa [hEs] using areNaturallyEquivalentOver_comp_base (r := qR) (m := qK)
      (pullback.snd colours S) hw hDE
  let X := (Θ ≫ Ψ ≫ D) ≫ pullback.snd colours S'
  have hX : AreNaturallyEquivalentOver qR (X ≫ t) (coloursB ≫ t) := by
    refine areNaturallyEquivalentOver_trans ?_ (areNaturallyEquivalentOver_trans
      (CatTransfer.areNaturallyEquivalentOver_comp_left Θ hΨc) hΘc)
    simpa [X] using CatTransfer.areNaturallyEquivalentOver_comp_left (Θ ≫ Ψ) hDs
  have hcancel : ∀ Y : B ⟶ R, AreNaturallyEquivalentOver qR Y ((Y ≫ t) ≫ t') := fun Y => by
    simpa using CatTransfer.areNaturallyEquivalentOver_comp_left Y htt'
  refine ⟨Θ ≫ Ψ ≫ D, isEquivalenceOver_comp hΘ (isEquivalenceOver_comp hΨ
    ⟨hD, E, hE, areNaturallyEquivalentOver_symm hDE, areNaturallyEquivalentOver_symm hED⟩),
    areNaturallyEquivalentOver_trans (hcancel X) (areNaturallyEquivalentOver_trans
      (CatTransfer.areNaturallyEquivalentOver_comp_right (r := qR) t' ht' hX)
      (areNaturallyEquivalentOver_symm (hcancel coloursB))), ?_⟩
  simpa using CatTransfer.areNaturallyEquivalentOver_comp_left (Θ ≫ Ψ) hDf

end LanglandsTheory
