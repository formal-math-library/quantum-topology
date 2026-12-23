import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.ChainRestrictions
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepPositions
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TranslationSeparation
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepRoots

/-!
# Three translations by one cocharacter and their two bracketings

Over a local algebra the chain of three translations by `a` has roots.  Its restrictions to the
second operators of the two bracketings are the translations by `2 a, a` and by `a, 2 a` over the
translation by `3 a`, and these are not isomorphic over it when `a` is not zero.  The steps of a
translation chain are translations.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.UnitAssociative.exists_threeTranslations`
* `LanglandsTheory.UnitAssociative.exists_translationsRestriction`
* `LanglandsTheory.UnitAssociative.exists_isStep_translations`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsStatement.FactorisationOperation
open LanglandsTheory.Hecke (IsMapOver)
open LanglandsTheory.Translations (stepsOperation isHecke_stepsOperation isHecke_outputPart
  translationsAt translationsHom partCocharacters)
open scoped TensorProduct

namespace LanglandsTheory.UnitAssociative

instance (p : ℕ) (i : Fin (p + 1)) : Subsingleton (Label (stepPart.{u} i)) :=
  inferInstanceAs (Subsingleton (Fin 1))

instance (p : ℕ) (i : Fin (p + 1)) : Subsingleton (Label (stepSpan.{u} i)) :=
  inferInstanceAs (Subsingleton (Fin 1))

instance : Subsingleton (Label (identity (FactorisationColour.whole.{u + 1} 0 true))) :=
  inferInstanceAs (Subsingleton (Fin 1))

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))}

section Restrictions

variable [IsProper X.hom]
  {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  {ρ₀ : FactorisationOperation.{u + 1}} {h₀ : (colour ρ₀).isHecke = true}
  [Subsingleton (Label ρ₀)]
  {v : (PuncturedDiscData.functionsFunctor.obj
    ((Translations.offNode h₀).disc fun _ => x) : Type u)ˣ}
  (hinv : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet P.operation),
    Module.Invertible P.algebra (P.RunDet D))
  (hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D : RootSet P.operation} {E : RootSet Q.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
      Submodule.span Q.algebra (Set.range p) = ⊤ ∧
        ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
  (hmul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
      ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
  (hcomp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
    ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
      ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
        Q.IsRunComposite h' b₁ b₂ b₃)

variable {ρ ρ' : FactorisationOperation.{u + 1}} [Subsingleton (Label ρ)]
  [Subsingleton (Label ρ')] {hρ : (colour ρ).isHecke = true}

include hinv hpush hmul hcomp in
omit [Subsingleton (Label ρ₀)] in
/-- **A translation chain with roots restricts to translation chains with roots** along every map
of operations with one label, by the sums over the steps below. -/
theorem exists_translationsRestriction (hρ' : (colour ρ').isHecke = true) (f : ρ ⟶ ρ')
    {l : Fin ρ.src.index.card → (Λ →+ ℤ)} {l' : Fin ρ'.src.index.card → (Λ →+ ℤ)}
    (hl : partCocharacters f l = l') {Y : RootedChainPoint.{u, u + 1} k H X}
    (hY : Y.chain = translationsAt P hρ v l) :
    ∃ (Z : RootedChainPoint.{u, u + 1} k H X) (m : Y ⟶ Z)
      (hZ : Z.chain = translationsAt P hρ' v l'),
      IsMapOver (RootedChainPoint.toBase k H X) f m ∧
        (RootedChainPoint.Hom.chain m : Y.chain ⟶ Z.chain) ≫ eqToHom hZ =
          eqToHom hY ≫ translationsHom P hρ hρ' v f hl :=
  (exists_rootedRestriction hinv hpush hmul hcomp hY (translationsHom P hρ hρ' v f hl)
    ((Translations.translationsAt_algebra P hρ v l).trans
      (Translations.translationsAt_algebra P hρ' v l').symm)
    (Translations.translationsHom_map P hρ hρ' v f hl)).imp fun _ h => h.imp fun _ h => h.imp
      fun _ h => ⟨IsMapOver.congr (Translations.translationsHom_operation P hρ hρ' v f hl) h.1, h.2⟩

omit [Subsingleton (Label ρ₀)] in
include hinv hpush hmul hcomp in
/-- **The steps of a translation chain with roots are translations.** -/
theorem exists_isStep_translations {p : ℕ} (l : Fin (p + 1) → (Λ →+ ℤ))
    {Y : RootedChainPoint.{u, u + 1} k H X}
    (hY : Y.chain = translationsAt P (isHecke_stepsOperation p) v l) (i : Fin (p + 1)) :
    ∃ Q : RootedChainPoint.{u, u + 1} k H X, IsStep i Y Q ∧
      Q.chain = translationsAt (ρ := identity (FactorisationColour.whole 0 true)) P rfl v
        fun _ => l i := by
  obtain ⟨Q, q, hQ, hq, -⟩ := exists_translationsRestriction (ρ' := stepPart.{u} i) hinv hpush hmul
    hcomp rfl (toStepPart i) rfl hY
  have hl : partCocharacters (spanToPart.{u} i) l = partCocharacters (toStepPart.{u} i) l := by
    funext b
    change Translations.stepsSum l (inputsOver (spanToPart.{u} i) {b}) =
      Translations.stepsSum l (inputsOver (toStepPart.{u} i) {b})
    refine congrArg _ (Set.ext fun a => ⟨fun ⟨hk, a', hb, ha, hr⟩ => ⟨hk, a', hb, ha, hr⟩,
      fun ⟨hk, a', hb, ha, hr⟩ => ⟨hk, a', hb, ha, hr⟩⟩)
  let t := translationsHom P (ρ := stepSpan.{u} i) (ρ' := stepPart.{u} i) rfl rfl v (spanToPart i) hl
  have ht : t.operation = spanToPart i := Translations.translationsHom_operation ..
  obtain ⟨S, m, hS, hm⟩ := exists_rootedPoint_backLift hinv hpush hmul hcomp hQ t
    (ht.symm ▸ isBijectivePart_spanToPart i) _ (Translations.translationsHom_map ..)
  have hli : partCocharacters (spanToIdentity.{u} i) l = fun _ => l i := by
    funext b
    change Translations.stepsSum l (inputsOver (spanToIdentity.{u} i) {b}) = _
    rw [Translations.stepsSum, Finset.sum_eq_single i]
    · exact if_pos ⟨rfl, b, rfl, (stepInert_index_eq_some.{u} i).2 rfl,
        congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
    · exact fun a _ hne => if_neg fun ⟨_, z, _, ha, _⟩ =>
        hne ((stepInert_index_eq_some.{u} i).1 ha)
    · exact fun h => absurd (Finset.mem_univ _) h
  obtain ⟨G, g, hG, hg, -⟩ := exists_translationsRestriction (ρ := stepSpan.{u} i)
    (ρ' := identity (FactorisationColour.whole 0 true)) hinv hpush hmul hcomp rfl
    (spanToIdentity i) hli hS
  exact ⟨G, ⟨Q, S, q, m, g, hq, IsMapOver.congr ht hm, hg⟩, hG⟩

end Restrictions

variable [IsSmoothProjectiveCurve X.hom]
  {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  {ρ₀ : FactorisationOperation.{u + 1}} {h₀ : (colour ρ₀).isHecke = true}
  [Subsingleton (Label ρ₀)]
  {v : (PuncturedDiscData.functionsFunctor.obj
    ((Translations.offNode h₀).disc fun _ => x) : Type u)ˣ}
  (hinv : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet P.operation),
    Module.Invertible P.algebra (P.RunDet D))
  (hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D : RootSet P.operation} {E : RootSet Q.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
      Submodule.span Q.algebra (Set.range p) = ⊤ ∧
        ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
  (hmul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
      Function.Bijective c ∧ ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
  (hcomp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
    ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
      ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
        Q.IsRunComposite h' b₁ b₂ b₃)
  (hassoc : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H))
    {D₁ D₂ D₃ D₁₂ D₂₃ D : RootSet P.operation} (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂)
    (h : RootSet.IsSplit D₁₂ D₃ D) (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃)
    (h' : RootSet.IsSplit D₁ D₂₃ D) {a₁ a₂ a₃ a₁₂ a₂₃ a},
    P.IsRunComposite h₁₂ a₁ a₂ a₁₂ → P.IsRunComposite h a₁₂ a₃ a →
      P.IsRunComposite h₂₃ a₂ a₃ a₂₃ → P.IsRunComposite h' a₁ a₂₃ a)
  {ϖ : discRing ((Translations.offNode h₀).disc fun _ => x).tuple}
  (hgen : ∀ i, pointDiscIdeal ((Translations.offNode h₀).disc fun _ => x).tuple i = Ideal.span {ϖ})
  (hv : v.val = (toPuncturedAt ((Translations.offNode h₀).disc fun _ => x).tuple
    ((Translations.offNode h₀).disc fun _ => x).puncturedLabels).hom ϖ)

omit [Subsingleton (Label ρ₀)] in
variable (P) in
include hinv hpush hmul hcomp hassoc hgen hv in
/-- **Three translations by one cocharacter and their two bracketings**: over a local algebra there
are chains with roots on the translations by `a, a, a`, by `2 a, a`, by `a, 2 a` and by `3 a`,
forming the two bracketings, and for `a ≠ 0` the middle two are not isomorphic over the last. -/
theorem exists_threeTranslations [IsLocalRing (R : Type u)] (a : Λ →+ ℤ) :
    ∃ (Y Z₁ Z₂ W : RootedChainPoint.{u, u + 1} k H X) (m₁ : Y ⟶ Z₁) (m₂ : Y ⟶ Z₂) (n₁ : Z₁ ⟶ W)
      (n₂ : Z₂ ⟶ W),
      Y.chain = translationsAt P (isHecke_stepsOperation 2) v ![a, a, a] ∧
      Z₁.chain = translationsAt P (isHecke_stepsOperation 1) v ![a + a, a] ∧
      Z₂.chain = translationsAt P (isHecke_stepsOperation 1) v ![a, a + a] ∧
      W.chain = translationsAt P (isHecke_outputPart 1) v (fun _ => a + a + a) ∧
      IsMapOver (RootedChainPoint.toBase k H X) (regroup joinFirst surjective_joinFirst) m₁ ∧
      IsMapOver (RootedChainPoint.toBase k H X) (regroup joinLast surjective_joinLast) m₂ ∧
      IsMapOver (RootedChainPoint.toBase k H X) (Hecke.toOutputPart (stepsOperation 1)) n₁ ∧
      IsMapOver (RootedChainPoint.toBase k H X) (Hecke.toOutputPart (stepsOperation 1)) n₂ ∧
      m₁ ≫ n₁ = m₂ ≫ n₂ ∧
      (a ≠ 0 → ∀ χ : Z₁ ⟶ Z₂,
        IsMapOver (RootedChainPoint.toBase k H X) (𝟙 (stepsOperation 1)) χ → χ ≫ n₂ ≠ n₁) := by
  have hmul' := fun (Q : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet Q.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) =>
      (hmul Q h).imp fun c hc => hc.2
  have : IsLocalRing
      (translationsAt P (isHecke_stepsOperation 2) v ![a, a, a]).algebra := ‹IsLocalRing R›
  obtain ⟨Y, hY⟩ := exists_rootedPoint_of_steps hinv hmul hassoc
    (translationsAt P (isHecke_stepsOperation 2) v ![a, a, a]) rfl
  have e₁ : partCocharacters (Hecke.toOutputPart (stepsOperation.{u} 1)) ![a + a, a] =
      fun _ => a + a + a := by
    rw [partCocharacters_toOutputPart]
    funext _
    simp [Fin.sum_univ_two]
  have e₂ : partCocharacters (Hecke.toOutputPart (stepsOperation.{u} 1)) ![a, a + a] =
      fun _ => a + a + a := by
    rw [partCocharacters_toOutputPart]
    funext _
    simp [Fin.sum_univ_two, add_assoc]
  have e₃ : partCocharacters (Hecke.toOutputPart (stepsOperation.{u} 2)) ![a, a, a] =
      fun _ => a + a + a := by
    rw [partCocharacters_toOutputPart]
    funext _
    simp [Fin.sum_univ_three]
  have c : ∀ (j : Fin 3 →o Fin 2) (hj : Function.Surjective j) (L : Fin 2 → (Λ →+ ℤ))
      (hL : partCocharacters (regroup.{u} j hj) ![a, a, a] = L)
      (e : partCocharacters (Hecke.toOutputPart (stepsOperation.{u} 1)) L = fun _ => a + a + a),
      ChainPoint.Hom.comp (translationsHom P (isHecke_stepsOperation 2) (isHecke_stepsOperation 1) v
          (regroup j hj) hL) (translationsHom P (isHecke_stepsOperation 1) (isHecke_outputPart 1) v
          (Hecke.toOutputPart (stepsOperation 1)) e) =
        translationsHom P (isHecke_stepsOperation 2) (isHecke_outputPart 2) v
          (Hecke.toOutputPart (stepsOperation 2)) e₃ := fun j hj L hL e =>
    (Translations.translationsHom_comp P _ _ v _ (regroup j hj) _ hL e
      (by rw [regroup_toOutputPart]; exact e₃) (lift_inputs_regroup_toOutputPart j hj)).trans
      (by congr 1; exact regroup_toOutputPart j hj)
  obtain ⟨Z₁, m₁, hZ₁, hm₁, hc₁⟩ := exists_translationsRestriction hinv hpush hmul' hcomp
    (isHecke_stepsOperation 1) (regroup joinFirst surjective_joinFirst)
    (partCocharacters_joinFirst a) hY
  obtain ⟨Z₂, m₂, hZ₂, hm₂, hc₂⟩ := exists_translationsRestriction hinv hpush hmul' hcomp
    (isHecke_stepsOperation 1) (regroup joinLast surjective_joinLast)
    (partCocharacters_joinLast a) hY
  obtain ⟨W, n₁, hW, hn₁, hd₁⟩ := exists_translationsRestriction hinv hpush hmul' hcomp
    (isHecke_outputPart 1) (Hecke.toOutputPart (stepsOperation 1)) e₁ hZ₁
  have hl : (RootedChainPoint.Hom.chain (m₁ ≫ n₁) : Y.chain ⟶ W.chain) ≫ eqToHom hW =
      eqToHom hY ≫ translationsHom P (isHecke_stepsOperation 2) (isHecke_outputPart 2) v
          (Hecke.toOutputPart (stepsOperation 2)) e₃ := by
    change ((RootedChainPoint.Hom.chain m₁ : Y.chain ⟶ Z₁.chain) ≫
      (RootedChainPoint.Hom.chain n₁ : Z₁.chain ⟶ W.chain)) ≫ eqToHom hW = _
    rw [Category.assoc, hd₁, ← Category.assoc, hc₁, Category.assoc]
    exact congrArg (eqToHom hY ≫ ·) (c _ _ _ (partCocharacters_joinFirst a) e₁)
  obtain ⟨n₂, hn₂', hn, hd₂⟩ := exists_rootedSquare hpush hY hZ₂ hW hc₂ hl
    (translationsHom P (isHecke_stepsOperation 1) (isHecke_outputPart 1) v
      (Hecke.toOutputPart (stepsOperation 1)) e₂) _ (Translations.translationsHom_map ..)
    (c _ _ _ (partCocharacters_joinLast a) e₂)
  have hn₂ := IsMapOver.congr (Translations.translationsHom_operation ..) hn₂'
  refine ⟨Y, Z₁, Z₂, W, m₁, m₂, n₁, n₂, hY, hZ₁, hZ₂, hW, hm₁, hm₂, hn₁, hn₂, hn.symm,
    fun ha χ hχ e => ha ?_⟩
  obtain ⟨g, _, hg₁, hg₂, hg⟩ := exists_chain_of_isMapOver hZ₁ hZ₂ (f := 𝟙 (stepsOperation 1)) hχ
  have := eq_of_translationsHom_comp (q := 1) hgen hv e₁ e₂ g hg₁ (hg₂.trans rfl) (by
    refine (cancel_epi (eqToHom hZ₁)).1 ?_
    change eqToHom hZ₁ ≫ g ≫ _ = _
    rw [← Category.assoc, ← hg, Category.assoc, ← hd₂, ← Category.assoc, ← hd₁]
    exact congrArg (fun m => (RootedChainPoint.Hom.chain m : Z₁.chain ⟶ W.chain) ≫ eqToHom hW) e)
  exact add_right_cancel (this.trans (zero_add a).symm)

end LanglandsTheory.UnitAssociative

end
