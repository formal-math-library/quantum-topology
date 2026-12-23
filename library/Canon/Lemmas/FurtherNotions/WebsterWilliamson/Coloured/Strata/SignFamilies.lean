import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.LetterMaps

/-!
# Exactness of the maps of a letter for other signs

Isomorphisms that commute with maps up to sign take exact families to exact families. The pieces of
the weight filtration for two families of signs of the letters are isomorphic up to twists. If the
sign of a letter does not change, then the isomorphisms commute with the maps of this letter up to
sign. So it is enough to prove exactness for one choice of the signs of the other letters.

## Main results

* `FurtherNotions.WebsterWilliamson.IsExactFamily.of_iso_smul`
* `FurtherNotions.WebsterWilliamson.isExactFamily_letterArrow_of_iso`
-/

universe w

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack Web
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {C A : Type*} [Category* C] [Preadditive C] [Category* A] [Abelian A] {H : C ⥤ A}
  [H.Additive] {Λ : Type} {X Y : Λ → C} {f : ∀ I J, X I ⟶ X J} {g : ∀ I J, Y I ⟶ Y J}

/-- The image of an exact family under isomorphisms that commute with the maps up to sign. -/
theorem IsExactFamily.of_iso_smul (h : IsExactFamily H f) (e : ∀ I, X I ≅ Y I)
    (he : ∀ I J, ∃ ε : ℤˣ, f I J ≫ (e J).hom = ε • (e I).hom ≫ g I J) : IsExactFamily H g := by
  choose ε he using he
  have key (I J) {T : A} (x : T ⟶ H.obj (X I)) : (x ≫ H.map (f I J)) ≫ H.map (e J).hom =
      (ε I J • x ≫ H.map (e I).hom) ≫ H.map (g I J) := by
    rw [Category.assoc, ← H.map_comp, he]
    simp [Units.smul_def, H.map_zsmul]
  refine fun J T x hx ↦ ?_
  have hJ : (x ≫ H.map (e J).inv) ≫ H.map (e J).hom = x := by simp [← H.map_comp]
  obtain ⟨T', π, _, I, y, hy⟩ := h J (x ≫ H.map (e J).inv) fun L ↦ by
    rw [← cancel_mono (H.map (e L).hom), key, hJ, Units.smul_def, Preadditive.zsmul_comp, hx,
      smul_zero, zero_comp]
  exact ⟨T', π, inferInstance, I, _, by rw [← key, ← hy, Category.assoc, hJ]⟩

end

section

variable {ι : Type} {m : ι → ℕ} {σ σ' : ι → ℤˣ} {t : ι} {n : Fin (m t)} {A B : ι → ℕ}

/-- The steps of a letter only depend on its own sign. -/
theorem IsStep.of_eq (h : IsStep σ t n A B) (hσ : σ t = σ' t) : IsStep σ' t n A B :=
  ⟨hσ ▸ h.eq_or, h.eq_of_ne⟩

end

variable {N : ℕ} {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) [IsAlgClosed F] {W : Web N} [Finite W.Vertex] [Finite W.Edge]
  {ι : Type} {m M : ι → ℕ} {κ : ∀ t, W.Corner (m t)}
  (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) {σ σ' : ι → ℤˣ}
  (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j)) (hN : ClosedBaseChange N k F ℓ) {t : ι}
  {b : (∀ t, Fin (M t + 1)) → ℤ}
  (hb : ∀ {n : Fin (m t)} {I J : ∀ t, Fin (M t + 1)}, IsStep σ t n (fun t ↦ I t) (fun t ↦ J t) →
    b J + stepDegree σ n = b I)

open scoped Classical in
/-- The maps of a letter for given twists of the pieces. -/
def twistedArrow (I J : ∀ t, Fin (M t + 1)) : (kernelOver k hκ σ fun t ↦ I t).image F ℓ (b I) ⟶
    (kernelOver k hκ σ fun t ↦ J t).image F ℓ (b J) :=
  if h : ∃ n : Fin (m t), IsStep σ t n (fun t ↦ I t) (fun t ↦ J t) then
    stepArrow c hκ hs hN h.choose_spec (hb h.choose_spec) else 0

/-- The maps of a letter for neighbouring levels. -/
theorem twistedArrow_eq {n : Fin (m t)} {I J : ∀ t, Fin (M t + 1)}
    (h : IsStep σ t n (fun t ↦ I t) (fun t ↦ J t)) :
    twistedArrow c hκ hs hN hb I J = stepArrow c hκ hs hN h (hb h) := by
  have h' : ∃ n : Fin (m t), IsStep σ t n (fun t ↦ I t) (fun t ↦ J t) := ⟨n, h⟩
  obtain rfl : n = h'.choose := h.unique h'.choose_spec
  exact dif_pos h'

/-- The maps of a letter for other levels are zero. -/
theorem twistedArrow_eq_zero {I J : ∀ t, Fin (M t + 1)}
    (h : ¬ ∃ n : Fin (m t), IsStep σ t n (fun t ↦ I t) (fun t ↦ J t)) :
    twistedArrow c hκ hs hN hb I J = 0 :=
  dif_neg h

variable [Fintype ι] [DecidableEq ι]

/-- The maps of a letter are exact, if they are for other signs of the other letters. -/
theorem isExactFamily_letterArrow_of_iso {A : Type*} [Category* A] [Abelian A]
    {H : Plus (Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])) ⥤ A} [H.Additive]
    (hσ : σ t = σ' t) (θ : ∀ I : ∀ t, Fin (M t + 1), (kernelOver k hκ σ fun t ↦ I t).image F ℓ
      (b I) ≅ levelImage k F ℓ hκ σ' fun t ↦ I t)
    (hθ : ∀ {n : Fin (m t)} {I J : ∀ t, Fin (M t + 1)}
      (h : IsStep σ t n (fun t ↦ I t) (fun t ↦ J t)), ∃ ε : ℤˣ,
        stepArrow c hκ hs hN h (hb h) ≫ (θ J).hom =
          ε • (θ I).hom ≫ stepArrow c hκ hs hN (h.of_eq hσ) (levelTwist_add (h.of_eq hσ)))
    (h : IsExactFamily H (twistedArrow c hκ hs hN hb)) :
    IsExactFamily H fun I J : ∀ t, Fin (M t + 1) ↦
      letterArrow hκ σ' c hs hN t (fun t ↦ I t) fun t ↦ J t := by
  refine h.of_iso_smul θ fun I J ↦ ?_
  by_cases h : ∃ n : Fin (m t), IsStep σ t n (fun t ↦ I t) (fun t ↦ J t)
  · obtain ⟨n, h⟩ := h
    rw [twistedArrow_eq c hκ hs hN hb h, letterArrow_eq hκ c hs hN (h.of_eq hσ)]
    exact hθ h
  · refine ⟨1, ?_⟩
    rw [twistedArrow_eq_zero c hκ hs hN hb h, letterArrow_eq_zero hκ c hs hN fun ⟨n, h'⟩ ↦
      h ⟨n, h'.of_eq hσ.symm⟩, zero_comp, comp_zero, smul_zero]

end FurtherNotions.WebsterWilliamson
