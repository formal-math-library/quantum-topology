import Canon.Lemmas.GeometricCanonicalBasis.FlagComplex
import Canon.Lemmas.GeometricCanonicalBasis.FlagDimension
import Canon.Lemmas.GeometricCanonicalBasis.FlagGood
import Canon.Lemmas.GeometricCanonicalBasis.FlagSorted
import Canon.Lemmas.GeometricCanonicalBasis.SequenceSmooth
import Canon.Lemmas.GeometricCanonicalBasis.Sink.FlagSquare

/-!
# Complete flags of a subrepresentation

Let `Y` be the scheme of the representations `V` of dimension vector `t + d` with a
subrepresentation `W` of dimension vector `d`. The complexes `L_w` of complete flags on the space
`E_d` of the representations `W` come from `Y`: there are complexes on `Y`, defined by the complete
flags of `W`, whose inverse images along the extension by zero `E_d ⟶ Y` are the `L_w`, up to a
shift.

## Main definitions

* `wordType t w`: the type of the flags of `V` that begin with `W` and go on with a complete flag.
* `IsWordMap q`: the morphism `q` to `Y` forgets the complete flag.
* `wordComplex ℓ q`: the complex on `Y`.

## Main results

* `exists_isWordMap`: the morphism exists.
* `exists_isPullback_flagMap`: the complete flags over `E_d` are the pull-back of those over `Y`.
* `exists_pullback_wordComplex`: the inverse images of the complexes.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {N t d : I → ℕ} {n : ℕ}

omit [Finite I] in
/-- The type of the flags whose first proper step has the quotient `t` and that go on with lines at
the vertices `w 0`, `w 1`, and so on. -/
noncomputable def wordType (t : I → ℕ) {n : ℕ} (w : Fin n → I) : Fin (n + 1) → I → ℕ :=
  Fin.cons t (flagType fun r => (w r, 1))

variable {w : Fin n → I}
  {q : flagScheme out inn k N (wordType t w) ⟶ flagScheme out inn k N ![t, d]}

variable (q) in
/-- The morphism `q` keeps only the first proper step of the flags. -/
structure IsWordMap : Prop where
  comp_flagMap : q ≫ flagMap out inn k N ![t, d] = flagMap out inn k N (wordType t w)
  sub_one ⦃T : Scheme.{u}⦄ (g : T ⟶ flagScheme out inn k N (wordType t w)) (i : I) (x : T) :
    (flagPoint (g ≫ q) i).sub x 1 = (flagPoint g i).sub x 1

/-- The morphism exists. -/
theorem exists_isWordMap (hw : ∑ r, flagType (fun r => (w r, 1)) r = d) :
    ∃ q : flagScheme out inn k N (wordType t w) ⟶ flagScheme out inn k N ![t, d], IsWordMap q := by
  let s : Fin 3 → Fin (n + 1 + 1) := ![0, 1, Fin.last _]
  let π : Fin (n + 1) → Fin 2 := Fin.cons 0 fun _ => 1
  have h (r : Fin 2) : ∑ j with π j = r, wordType t w j = ![t, d] r := by
    rw [Finset.sum_filter, Fin.sum_univ_succ]
    fin_cases r <;> simp [π, wordType, ← hw]
  have hs (r : Fin 3) (j : Fin (n + 1)) : (s r).1 ≤ j.1 ↔ r.1 ≤ (π j).1 := by
    induction j using Fin.cases <;> fin_cases r <;> simp [s, π]
  obtain ⟨q, hq, hq'⟩ := exists_hom_flagScheme_of_step (out := out) (inn := inn) (k := k) (d := N) h
    hs
  exact ⟨q, hq, fun T g i x => hq' g i x 1⟩

omit [Finite I] in
/-- Adding one member at the front. -/
theorem heq_cons_append (t : I → ℕ) {m : ℕ} (ν : Fin m → I → ℕ) :
    HEq (Fin.cons t ν : Fin (m + 1) → I → ℕ) (Fin.append ![t] ν) := by
  have h {a b : ℕ} (h : a = b) (f : Fin b → I → ℕ) : HEq f (f ∘ Fin.cast h) := by
    subst h
    rfl
  rw [Fin.append_left_eq_cons]
  exact h _ _

/-- The dimension of the scheme of the complete flags of a subrepresentation. -/
theorem card_chartIndex_wordType [Finite Ω] (hw : ∑ r, flagType (fun r => (w r, 1)) r = d) :
    Nat.card (ChartIndex out inn (wordType t w)) = Nat.card (ChartIndex out inn ![t]) +
      Nat.card (ChartIndex out inn (flagType fun r => (w r, 1))) + inductionShift out inn t d := by
  have key {m : ℕ} (hm : m = 1 + n) {κ : Fin m → I → ℕ}
      (hκ : HEq κ (Fin.append ![t] (flagType fun r => (w r, 1)))) :
      Nat.card (ChartIndex out inn κ) = Nat.card (ChartIndex out inn ![t]) +
        Nat.card (ChartIndex out inn (flagType fun r => (w r, 1))) +
          inductionShift out inn t d := by
    subst hm
    obtain rfl := eq_of_heq hκ
    exact card_chartIndex_append out inn (Fin.sum_univ_one _) hw
  exact key (add_comm _ _) (heq_cons_append _ _)

/-- The direct image of the constant sheaf, shifted by the dimension. -/
noncomputable def wordComplex (ℓ : ℕ) [Fact ℓ.Prime]
    (q : flagScheme out inn k N (wordType t w) ⟶ flagScheme out inn k N ![t, d]) :
    AdicComplex ℓ (flagScheme out inn k N ![t, d]) :=
  ((AdicComplex.pushforward ℓ q).obj (AdicComplex.constant ℓ _))⟦(Nat.card
    (ChartIndex out inn (wordType t w)) : ℤ)⟧

variable (out inn k) in
/-- Representations `W` can be extended by zero to representations `V` with the subrepresentation
`W`, such that the flags of `V` that begin with `W` are the flags of `W`. -/
theorem exists_isPullback_flagMap (t w : I → ℕ) :
    ∃ f : repSpace out inn k w ⟶ flagScheme out inn k (t + w) ![t, w],
      (f ≫ flagMap out inn k (t + w) ![t, w]) ≫ repSpace out inn k (t + w) ↘ Spec (.of k) =
        repSpace out inn k w ↘ Spec (.of k) ∧
      ∀ {m : ℕ} {ν : Fin m → I → ℕ}
        {ρ : flagScheme out inn k (t + w) (Fin.cons t ν : Fin (m + 1) → I → ℕ) ⟶
          flagScheme out inn k (t + w) ![t, w]},
        ρ ≫ flagMap out inn k (t + w) ![t, w] = flagMap out inn k (t + w) _ →
        (∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ flagScheme out inn k (t + w) _) (i : I) (s : T),
          (flagPoint (g ≫ ρ) i).sub s 1 = (flagPoint g i).sub s 1) →
        ∃ e, IsPullback e (flagMap out inn k w ν) ρ f := by
  obtain ⟨q, -, hq, -⟩ := exists_repSequence (out := out) (inn := inn) (t := t)
    (y := (repSpace out inn k w ↘ Spec (.of k)) ≫ zeroSection out inn k)
    (z := 𝟙 (repSpace out inn k w)) (by simp [zeroSection])
    (fun i => isSplitting_submatrix (n := Fin ((t + w) i)) (finSumFinEquiv (m := t i) (n := w i))
      (M := 1) (M' := 1) (mul_one _) (mul_one _)) 0
  obtain ⟨s, hs⟩ := (pullback_universalSequence_bijective _).surjective q
  have hs' : s ≫ subMap out inn k t w = 𝟙 _ := (congrArg RepSequence.sub hs).trans hq
  refine ⟨s ≫ imageMap out inn k t w, ?_, fun {m ν} ρ hρ hρ' => ?_⟩
  · rw [Category.assoc s, imageMap_comp_flagMap]
    refine (congrArg (· ≫ _) (congrArg RepSequence.mid hs)).trans (q.sub_over.symm.trans ?_)
    rw [hq, Category.id_comp]
  have key {m' : ℕ} (hm : m' = 1 + m) {κ : Fin m' → I → ℕ} (hκ : HEq κ (Fin.append ![t] ν))
      {ρ : flagScheme out inn k (t + w) κ ⟶ flagScheme out inn k (t + w) ![t, w]}
      (hρ : ρ ≫ flagMap out inn k (t + w) ![t, w] = flagMap out inn k (t + w) κ)
      (hρ' : ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ flagScheme out inn k (t + w) κ) (i : I) (s : T),
        (flagPoint (g ≫ ρ) i).sub s 1 = (flagPoint g i).sub s ⟨1, by omega⟩) :
      ∃ (Q : Scheme.{u}) (e : Q ⟶ _) (e' : Q ⟶ flagScheme out inn k w ν) (q : Q ⟶ _),
        IsPullback e q ρ (s ≫ imageMap out inn k t w) ∧
          IsPullback e' q (flagMap out inn k w ν) (s ≫ subMap out inn k t w) := by
    subst hm
    obtain rfl := eq_of_heq hκ
    exact exists_isPullback_subMap (t := t) (ν := ![t]) rfl hρ hρ' s
  obtain ⟨Q, e, e', q, h, h'⟩ := key (add_comm _ _) (heq_cons_append t ν) hρ
    fun T g i s => (hρ' g i s).trans (congrArg _ (Fin.ext (by simp)))
  have : IsIso (s ≫ subMap out inn k t w) := hs' ▸ inferInstance
  have : IsIso e' := h'.isIso_fst_of_isIso
  exact ⟨inv e' ≫ e, h.of_iso (asIso e') (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp)
    (by simp [h'.w, hs']) (by simp) (by simp)⟩

variable {ℓ : ℕ} [Fact ℓ.Prime]

section Good

variable {X Y S X' S' : Scheme.{u}}

/-- A morphism `f` is good if `f ≫ g` is good for a separated morphism `g`. -/
theorem IsGood.of_comp (f : X ⟶ Y) (g : Y ⟶ S) [IsSeparated g] (h : IsGood ℓ k (f ≫ g)) :
    IsGood ℓ k f :=
  have : MorphismProperty.IsMultiplicative (@IsGood ℓ _ k _) :=
    { id_mem := fun _ => IsGood.of_isClosedImmersion _ }
  have : MorphismProperty.HasOfPostcompProperty (@IsGood ℓ _ k _) @IsSeparated :=
    MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.2 fun _ _ g _ =>
      IsGood.of_isClosedImmersion (pullback.diagonal g)
  MorphismProperty.of_postcomp (W := @IsGood ℓ _ k _) (W' := @IsSeparated) f g ‹_› h

/-- The direct image of the constant sheaf under a good morphism commutes with base change. -/
theorem IsGood.nonempty_pullback_iso {p : X ⟶ S} (hp : IsGood ℓ k p) {g' : X' ⟶ X} {p' : X' ⟶ S'}
    {g : S' ⟶ S} (sq : IsPullback g' p' p g) (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    [QuasiCompact s] [LocallyOfFiniteType g] [QuasiCompact g] :
    Nonempty ((AdicComplex.pullback ℓ g).obj ((AdicComplex.pushforward ℓ p).obj
      (AdicComplex.constant ℓ X)) ≅ (AdicComplex.pushforward ℓ p').obj
        (AdicComplex.constant ℓ X')) := by
  have := hp.isIso_baseChange (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 X) p p (𝟙 S)) sq
    s (K := AdicComplex.constant ℓ X) (isConstructible_single
      (isConstructible_of_iso unitIsoFree.symm (isConstructible_free _)) 0)
  exact ⟨(asIso ((AdicComplex.baseChange sq.w).app (AdicComplex.constant ℓ X))) ≪≫
    (AdicComplex.pushforward ℓ p').mapIso (AdicComplex.pullbackConstantIso ℓ g')⟩

end Good

/-- The complexes `L_w` of complete flags, for all sequences `w` of the same weight, are shifted
inverse images of the corresponding complexes on the scheme of representations with a
subrepresentation. -/
theorem exists_pullback_wordComplex [Finite Ω] [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0)
    (hN : t + d = N) :
    ∃ (f : repSpace out inn k d ⟶ flagScheme out inn k N ![t, d]) (c : ℤ), ∀ {n : ℕ} {w : Fin n → I}
      (_ : ∑ r, flagType (fun r => (w r, 1)) r = d)
      {q : flagScheme out inn k N (wordType t w) ⟶ flagScheme out inn k N ![t, d]}
      (_ : IsWordMap q), Nonempty (((AdicComplex.pullback ℓ f).obj (wordComplex ℓ q))⟦c⟧ ≅
        flagComplex out inn k ℓ d fun r => (w r, 1)) := by
  subst hN
  obtain ⟨f, hf₁, hf⟩ := exists_isPullback_flagMap out inn k t d
  refine ⟨f, -(Nat.card (ChartIndex out inn ![t]) + inductionShift out inn t d : ℤ),
    fun {n w} hw {q} hq => ?_⟩
  obtain ⟨e, he⟩ := hf hq.comp_flagMap hq.sub_one
  have : IsProper (flagMap out inn k (t + d) ![t, d]) := isProper_flagMap ..
  have : IsNoetherian (repSpace out inn k d) :=
    isNoetherian_of_finiteType (repSpace out inn k d ↘ Spec (.of k))
  have : LocallyOfFiniteType f := by
    have : LocallyOfFiniteType ((f ≫ flagMap out inn k (t + d) ![t, d]) ≫
      repSpace out inn k (t + d) ↘ Spec (.of k)) := hf₁ ▸ inferInstance
    have := locallyOfFiniteType_of_comp (f ≫ flagMap out inn k (t + d) ![t, d])
      (repSpace out inn k (t + d) ↘ Spec (.of k))
    exact locallyOfFiniteType_of_comp f (flagMap out inn k (t + d) ![t, d])
  obtain ⟨h⟩ := (IsGood.of_comp q (flagMap out inn k (t + d) ![t, d])
    (hq.comp_flagMap ▸ isGood_flagMap hℓ _)).nonempty_pullback_iso he
      (flagMap out inn k (t + d) ![t, d] ≫ (repSpace out inn k (t + d) ↘ Spec (.of k)))
  have hdim := topologicalKrullDim_flagScheme (out := out) (inn := inn) (k := k)
    (ν := flagType fun r => (w r, 1)) (d := d) fun i => by rw [← hw, Finset.sum_apply]
  refine ⟨(shiftFunctor _ _).mapIso (((AdicComplex.pullback ℓ f).commShiftIso _).app _ ≪≫
    (shiftFunctor _ _).mapIso h) ≪≫ (shiftAdd _ _ _).symm ≪≫
      eqToIso (congrArg (fun m : ℤ => _⟦m⟧) ?_)⟩
  rw [hdim, card_chartIndex_wordType hw]
  generalize Nat.card (ChartIndex out inn (flagType fun r => (w r, 1))) = a
  generalize Nat.card (ChartIndex out inn ![t]) = b
  have ha : ((a : WithBot ℕ∞).unbotD 0).toNat = a := rfl
  rw [ha]
  push_cast
  ring

end ComparisonTheorems.GeometricCanonicalBasis
