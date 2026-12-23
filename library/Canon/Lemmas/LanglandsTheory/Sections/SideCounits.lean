import Canon.Lemmas.LanglandsTheory.Sections.PositionCounits
import Canon.Lemmas.LanglandsTheory.Sections.SquareSides

/-!
# Counits along the sides of constant level

A side of constant level of a simplex, whose edge is a counit of pullback of sections over its
tuple, gives at a position a counit between colours where sections descend along the points of a
family, and an invertible arrow where pullback is an equivalence.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main results

* `LanglandsTheory.Sections.UnderFamily.isCounitAt_of_side`: the counit.
* `LanglandsTheory.Sections.UnderFamily.isIso_of_side`: the invertible case.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory.Sections

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {B E W W' K : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {ρ₀ : Operation π} {σ₀ : ComposableArrows O 0}

/-- The base is a trivial space of points at a position when the points are pairs. -/
theorem isIso_positionLift [IsIso (lift ω' β')] {r : Fin (π.obj (σ₀.obj 0)).card} (h : B ⟶ W')
    (hω : h ≫ ω' = SSet.const (nerveEquiv.symm (positionOperation σ₀ r))) (hβ : h ≫ β' = 𝟙 B) :
    IsIso (positionLift h hω) := by
  refine ⟨pullback.snd _ _ ≫ β', ?_, ?_⟩
  · rw [positionLift, pullback.lift_snd_assoc, hβ]
  · refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, Category.assoc, positionLift, pullback.lift_snd, Category.id_comp,
      ← cancel_mono (lift ω' β')]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, hω]
      refine Eq.trans ?_ pullback.condition
      exact ((congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)).trans
        (SSet.comp_const _ _).symm
    · simp only [Category.assoc, lift_snd, hβ, Category.comp_id]

namespace UnderFamily

variable (P : UnderFamily ω β a ρ₀) [Quasicategory B] [InnerFibration p] (g : W ⟶ W')
  (hgω : g ≫ ω' = ω) (hgβ : g ≫ β' = β) {σ : ComposableArrows O n} {s : partPoints ω σ ⟶ E}
  (hs : IsCorrespondenceSection ω β p σ s) {s₁ : partPoints ω (constantChain σ₀ 1) ⟶ E}
  (hs₁ : IsCorrespondenceSection ω β p (constantChain σ₀ 1) s₁) (τ : Fin 2 →o Fin (n + 1))
  (hside : (⟨_, _, hs.restrict ω β p τ⟩ : (correspondenceFamily ω β p).obj (op ⦋1⦌)) =
    ⟨constantChain σ₀ 1, s₁, hs₁⟩)
  {w' : SubOperation π σ} (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj w')
  {r : Fin (π.obj ((σ.whiskerLeft τ.monotone.functor).obj 1)).card}
  {r₀ : Fin (π.obj ((σ.whiskerLeft τ.monotone.functor).obj 0)).card}
  {b : Fin (π.obj (σ₀.obj 0)).card} (hr : r.val = b.val) (hr₀ : r₀.val = b.val)
  (q₁ : w' ⟶ (SubOperation.restrict σ τ).obj ⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩)
  (q₀ : w' ⟶ (SubOperation.restrict σ τ).obj ⟨0, 0, 0, le_rfl, le_rfl, r₀⟩)
  (q : w' ⟶ (SubOperation.restrict σ τ).obj ⟨1, 1, 1, le_rfl, le_rfl, r⟩)
  (k₀ : (⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩ : SubOperation π (σ.whiskerLeft τ.monotone.functor))
    ⟶ ⟨0, 0, 0, le_rfl, le_rfl, r₀⟩)
  (k : (⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩ : SubOperation π (σ.whiskerLeft τ.monotone.functor))
    ⟶ ⟨1, 1, 1, le_rfl, le_rfl, r⟩)
  (φ : (P.values hs u).obj (Under.mk q₀) ⟶ (P.values hs u).obj (Under.mk q))
  (hφ : P.valueStep hs u q₁ q₀ ((SubOperation.restrict σ τ).map k₀) ≫ φ =
    P.valueStep hs u q₁ q ((SubOperation.restrict σ τ).map k))
  {m : ((truncation 2).obj (vertexSections ω' β' p σ₀)).HomotopyCategory}
  (hm : (mapHomotopyCategory ((truncation 2).map (pullbackSections p σ₀ g hgω hgβ))).obj m =
    (LanglandsSpectral.valueFunctor hs₁).obj (mkTriple 0 0 0))

include hside hr hr₀ hφ in
/-- **A counit along a side of constant level** is one between colours. -/
theorem isCounitAt_of_side [Quasicategory (B ⊗ NFin.{w})] [IsIso (lift ω' β')]
    (hq : IsCoCartesianFamily p)
    (hf : ∀ v, Function.Bijective fun t : v ⟶ m =>
      (mapHomotopyCategory ((truncation 2).map (pullbackSections p σ₀ g hgω hgβ))).map t ≫
        eqToHom hm ≫ stepClass hs₁)
    (hd : ∀ u₁ : ρ₀ ⟶ positionOperation σ₀ b, MarkedPair.Descends p (positionBase ω β σ₀ b)
      (positionLift (P.pointsAt u₁) (P.pointsAt_toOperation u₁)))
    {ρ' : Operation π} (u' : ρ' ⟶ positionOperation σ₀ b)
    (z : Operators.Colour (sectionsIndex p (𝟙 B)))
    (hz : z.1 = (readingFunctor ((pairFamily ω' β' ρ').pointsAt u')
      ((pairFamily ω' β' ρ').pointsAt_toOperation u')
      ((pairFamily ω' β' ρ').pointsAt_base u')).obj m)
    (h : (sectionsOperatorMap hq a (Category.comp_id a)).functor.obj z.1 =
      (P.values hs u).obj (Under.mk q₀)) :
    IsCounitAt (sectionsOperatorMap hq a (Category.comp_id a)) z (eqToHom h ≫ φ) := by
  obtain ⟨u₁, h₀, h₁, hφ'⟩ := P.exists_eq_reading_of_side hs hs₁ τ hside u hr hr₀ q₁ q₀ q k₀ k φ hφ
  let h' := (pairFamily ω' β' ρ').pointsAt u'
  have hh : P.pointsAt u₁ ≫ g = a ≫ h' := by
    rw [← cancel_mono (lift ω' β')]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, hgω]
      exact (P.pointsAt_toOperation u₁).trans ((congrArg (a ≫ ·)
        ((pairFamily ω' β' ρ').pointsAt_toOperation u')).trans (SSet.comp_const _ _)).symm
    · simp only [Category.assoc, lift_snd, hgβ]
      exact (P.pointsAt_base u₁).trans ((congrArg (a ≫ ·)
        ((pairFamily ω' β' ρ').pointsAt_base u')).trans (Category.comp_id a)).symm
  have := isIso_positionLift h' ((pairFamily ω' β' ρ').pointsAt_toOperation u')
    ((pairFamily ω' β' ρ').pointsAt_base u')
  let Rd := readingFunctor (p := p) (P.pointsAt u₁) (P.pointsAt_toOperation u₁) (P.pointsAt_base u₁)
  have hc := isCounitAt_readingFunctor (P.pointsAt u₁) (P.pointsAt_toOperation u₁)
    (P.pointsAt_base u₁) g hgω hgβ h' ((pairFamily ω' β' ρ').pointsAt_toOperation u')
    ((pairFamily ω' β' ρ').pointsAt_base u') hq hh (hd u₁)
    (MarkedPair.descends_of_isIso inferInstance _) (eqToHom hm ≫ stepClass hs₁)
    (fun v h₀ => bijective_position_of_sections g hgω hgβ _ hf b v h₀) z hz
    ((h.trans h₀).trans (congrArg Rd.obj hm).symm)
  have key : ∀ {X Y : SectionsHo p a} (j : X = Y) (χ : (sectionsOperatorMap hq a
      (Category.comp_id a)).functor.obj z.1 ⟶ X),
      IsCounitAt (sectionsOperatorMap hq a (Category.comp_id a)) z χ →
        IsCounitAt (sectionsOperatorMap hq a (Category.comp_id a)) z (χ ≫ eqToHom j) := by
    rintro X _ rfl χ hχ
    simpa using hχ
  have hc' := key h₁ _ hc
  have conj : ∀ {C D : Type w} [Category.{w} C] [Category.{w} D] (F : C ⥤ D) {c c' d : C}
      (e : c = c') (f : c' ⟶ d) {x y : D} {j₀ : x = F.obj c} {j₁ : F.obj d = y}
      (j₂ : x = F.obj c'),
      (eqToHom j₀ ≫ F.map (eqToHom e ≫ f)) ≫ eqToHom j₁ =
        eqToHom j₂ ≫ F.map f ≫ eqToHom j₁ := by
    rintro C D _ _ F c _ d rfl f x y rfl rfl j₂
    simp
  rw [conj Rd hm (stepClass hs₁) (h.trans h₀)] at hc'
  refine (congrArg (IsCounitAt _ z) ?_).mpr hc'
  rw [hφ', ← Category.assoc, eqToHom_trans]

omit [Quasicategory B] in
include hside hr hr₀ hφ in
/-- **A counit along a side of constant level is invertible** where pullback is an equivalence. -/
theorem isIso_of_side [Quasicategory (B ⊗ NFin.{w})]
    (hf : ∀ v, Function.Bijective fun t : v ⟶ m =>
      (mapHomotopyCategory ((truncation 2).map (pullbackSections p σ₀ g hgω hgβ))).map t ≫
        eqToHom hm ≫ stepClass hs₁)
    (hd : MarkedPair.Descends p (positionBase ω' β' σ₀ b) (mapPosition σ₀ g hgω b)) :
    IsIso φ := by
  obtain ⟨u₁, h₀, h₁, hφ'⟩ := P.exists_eq_reading_of_side hs hs₁ τ hside u hr hr₀ q₁ q₀ q k₀ k φ hφ
  let Rd := readingFunctor (p := p) (P.pointsAt u₁) (P.pointsAt_toOperation u₁) (P.pointsAt_base u₁)
  have := isIso_readingFunctor_map (P.pointsAt u₁) (P.pointsAt_toOperation u₁)
    (P.pointsAt_base u₁) g hgω hgβ hd (eqToHom hm ≫ stepClass hs₁)
    fun v h₀ => bijective_position_of_sections g hgω hgβ _ hf b v h₀
  have : IsIso (Rd.map (stepClass hs₁)) := by
    have e : stepClass hs₁ = eqToHom hm.symm ≫ eqToHom hm ≫ stepClass hs₁ := by simp
    rw [e, Rd.map_comp]
    infer_instance
  rw [hφ']
  infer_instance

end UnderFamily

end LanglandsTheory.Sections

end
