import Canon.Lemmas.LanglandsTheory.Sections.Fibres.PositionClasses
import Canon.Lemmas.LanglandsTheory.Sections.PositionValues

/-!
# Sides of a triangle of constant level

When a side of a simplex of a family is a section over a constant chain, a comparison between its
values at the two ends of the side at a position is the reading, at that position, of the arrow
between the values at the two middle levels of that section.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 7, §1.

## Main results

* `LanglandsTheory.Sections.UnderFamily.exists_eq_reading_of_side`: the comparisons.
* `LanglandsTheory.Sections.pairFamily`: the family given by the base.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Sections.UnderFamily

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {B E W K : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B}
  {ρ₀ : Operation π} {σ : ComposableArrows O n} {σ₀ : ComposableArrows O 0}
  (P : UnderFamily ω β a ρ₀) {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)
  {s₁ : partPoints ω (constantChain σ₀ 1) ⟶ E}
  (hs₁ : IsCorrespondenceSection ω β p (constantChain σ₀ 1) s₁)

/-- **Comparisons along a side of constant level** are readings of the arrow of its section. -/
theorem exists_eq_reading_of_side [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p]
    (τ : Fin 2 →o Fin (n + 1))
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
      P.valueStep hs u q₁ q ((SubOperation.restrict σ τ).map k)) :
    ∃ (u₁ : ρ₀ ⟶ positionOperation σ₀ b) (h₀ : _) (h₁ : _), φ = eqToHom h₀ ≫
      (readingFunctor (P.pointsAt u₁) (P.pointsAt_toOperation u₁) (P.pointsAt_base u₁)).map
        (stepClass hs₁) ≫ eqToHom h₁ := by
  have hσ : σ.whiskerLeft τ.monotone.functor = constantChain σ₀ 1 := congrArg Sigma.fst hside
  let x : SubOperation π (constantChain σ₀ 1) := ⟨0, 0, 1, le_rfl, Fin.zero_le _, b⟩
  let y : SubOperation π (constantChain σ₀ 1) := ⟨0, 0, 0, le_rfl, le_rfl, b⟩
  let z : SubOperation π (constantChain σ₀ 1) := ⟨1, 1, 1, le_rfl, le_rfl, b⟩
  let g₀ : x ⟶ y := ⟨le_rfl, le_rfl, Fin.zero_le _, positionMap_map_self (σ := σ₀) (l := 0) b⟩
  let g₁ : x ⟶ z :=
    ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self (σ := σ₀) (l := 0) b⟩
  let u' := u ≫ (SubOperation.toOperation σ).map q₁
  have hcast : ∀ {σ' : ComposableArrows O 1} (h : σ.whiskerLeft τ.monotone.functor = σ')
      {x' : SubOperation π σ'}, HEq (⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩ :
        SubOperation π (σ.whiskerLeft τ.monotone.functor)) x' →
      ∃ u₁ : ρ₀ ⟶ (SubOperation.toOperation σ').obj x', HEq u'.pre u₁.pre ∧ HEq u'.post u₁.post := by
    rintro _ rfl x' e
    obtain rfl := eq_of_heq e
    exact ⟨u', HEq.rfl, HEq.rfl⟩
  obtain ⟨u₁, hpre, hpost⟩ := hcast hσ (x' := x) (heq_part hσ hr)
  obtain ⟨a₀, a₁, ea⟩ := P.valueHom_step hs q₁ q₀ ((SubOperation.restrict σ τ).map k₀) u u' rfl
  obtain ⟨b₀, b₁, eb⟩ := P.valueHom_step hs q₁ q ((SubOperation.restrict σ τ).map k) u u' rfl
  obtain ⟨c₀, c₁, ec⟩ := P.valueHom_restrict hs τ k₀ u'
  obtain ⟨d₀, d₁, ed⟩ := P.valueHom_restrict hs τ k u'
  obtain ⟨e₀, e₁, ee⟩ := P.valueHom_congr (hs.restrict ω β p τ) hs₁ hside (x' := x) (y' := y)
    (heq_part hσ hr) (heq_part hσ hr₀) k₀ g₀ u' u₁ hpre hpost
  obtain ⟨f₀, f₁, ef⟩ := P.valueHom_congr (hs.restrict ω β p τ) hs₁ hside (x' := x) (y' := z)
    (heq_part hσ hr) (heq_part hσ hr) k g₁ u' u₁ hpre hpost
  let ψ : (P.values hs₁ u₁).obj (Under.mk g₀) ⟶ (P.values hs₁ u₁).obj (Under.mk g₁) :=
    eqToHom ((e₁.trans c₁.symm).trans a₁.symm) ≫ φ ≫
      eqToHom ((f₁.trans d₁.symm).trans b₁.symm).symm
  have hψ : P.valueHom hs₁ u₁ g₀ ≫ ψ = P.valueHom hs₁ u₁ g₁ := by
    rw [eq_eqToHom_conj ee, eq_eqToHom_conj ef, ec, ed, ea, eb]
    simp [ψ, reassoc_of% hφ]
  obtain ⟨_, h₀, h₁, hφ'⟩ := P.exists_eq_map_of_valueStep hs₁ (x := x) u₁ (𝟙 x) g₀ g₁ g₀ g₁ rfl ψ
    hψ
  refine ⟨u₁, ((e₁.trans c₁.symm).trans a₁.symm).symm.trans h₀,
    h₁.trans ((f₁.trans d₁.symm).trans b₁.symm), ?_⟩
  have key : ∀ {C : Type w} [Category.{w} C] {x₀ x₁ x₂ y₀ y₁ y₂ : C} (e : x₁ = x₀) (e' : y₁ = y₀)
      (h : x₁ = x₂) (h' : y₂ = y₁) (φ : x₀ ⟶ y₀) (χ : x₂ ⟶ y₂),
      eqToHom e ≫ φ ≫ eqToHom e'.symm = eqToHom h ≫ χ ≫ eqToHom h' →
        φ = eqToHom (e.symm.trans h) ≫ χ ≫ eqToHom (h'.trans e') := by
    rintro C _ x₀ x₁ x₂ y₀ y₁ y₂ rfl rfl rfl rfl φ χ he
    simpa using he
  exact key ((e₁.trans c₁.symm).trans a₁.symm) ((f₁.trans d₁.symm).trans b₁.symm) h₀ h₁ φ _ hφ'

omit hs₁ in
/-- **A value at a vertex of constant level** is a reading of the value of its section. -/
theorem exists_obj_eq_reading_of_vertex {s₀ : partPoints ω (constantChain σ₀ 0) ⟶ E}
    (hs₀ : IsCorrespondenceSection ω β p (constantChain σ₀ 0) s₀) (τ : Fin 1 →o Fin (n + 1))
    (hvertex : (⟨_, _, hs.restrict ω β p τ⟩ : (correspondenceFamily ω β p).obj (op ⦋0⦌)) =
      ⟨constantChain σ₀ 0, s₀, hs₀⟩)
    {w' : SubOperation π σ} (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj w')
    {r : Fin (π.obj ((σ.whiskerLeft τ.monotone.functor).obj 0)).card}
    {b : Fin (π.obj (σ₀.obj 0)).card} (hr : r.val = b.val)
    (q : w' ⟶ (SubOperation.restrict σ τ).obj ⟨0, 0, 0, le_rfl, le_rfl, r⟩) :
    ∃ u₁ : ρ₀ ⟶ positionOperation σ₀ b, (P.values hs u).obj (Under.mk q) =
      (readingFunctor (P.pointsAt u₁) (P.pointsAt_toOperation u₁) (P.pointsAt_base u₁)).obj
        ((LanglandsSpectral.valueFunctor hs₀).obj (mkTriple 0 0 0)) := by
  have hσ : σ.whiskerLeft τ.monotone.functor = constantChain σ₀ 0 := congrArg Sigma.fst hvertex
  let x : SubOperation π (constantChain σ₀ 0) := ⟨0, 0, 0, le_rfl, le_rfl, b⟩
  let x' : SubOperation π (σ.whiskerLeft τ.monotone.functor) := ⟨0, 0, 0, le_rfl, le_rfl, r⟩
  let u' := u ≫ (SubOperation.toOperation σ).map q
  have hcast : ∀ {σ' : ComposableArrows O 0} (h : σ.whiskerLeft τ.monotone.functor = σ')
      {y : SubOperation π σ'}, HEq x' y →
      ∃ u₁ : ρ₀ ⟶ (SubOperation.toOperation σ').obj y, HEq u'.pre u₁.pre ∧ HEq u'.post u₁.post := by
    rintro _ rfl y e
    obtain rfl := eq_of_heq e
    exact ⟨u', HEq.rfl, HEq.rfl⟩
  obtain ⟨u₁, hpre, hpost⟩ := hcast hσ (y := x) (heq_part hσ hr)
  refine ⟨u₁, ?_⟩
  obtain ⟨a₀, -, -⟩ := P.valueHom_step hs q q (𝟙 _) u u' rfl
  obtain ⟨c₀, -, -⟩ := P.valueHom_restrict hs τ (𝟙 x') u'
  obtain ⟨e₀, -, -⟩ := P.valueHom_congr (hs.restrict ω β p τ) hs₀ hvertex (x' := x) (y' := x)
    (heq_part hσ hr) (heq_part hσ hr) (𝟙 x') (𝟙 x) u' u₁ hpre hpost
  refine (a₀.symm.trans (c₀.symm.trans e₀)).trans ?_
  exact Functor.congr_obj (P.values_constantChain hs₀ (x := x) u₁) (Under.mk (𝟙 x))

end LanglandsTheory.Sections.UnderFamily

namespace LanglandsTheory.Sections

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {B E W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) [IsIso (lift ω β)] {p : E ⟶ B ⊗ NFin.{w}}
  {σ : ComposableArrows O n}

/-- The points given by the base, as a family under an operation. -/
def pairFamily (ρ : Operation π) : UnderFamily ω β (𝟙 B) ρ where
  path := pairPoints ω β (nerveMap (Under.forget ρ))
  path_toOperation := pairPoints_toOperation _
  path_base := pairPoints_base _

variable {ω β}

/-- Its values are those on the base. -/
theorem pairFamily_values {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)
    {ρ : Operation π} {x : SubOperation π σ} (u : ρ ⟶ (SubOperation.toOperation σ).obj x) :
    (pairFamily ω β ρ).values hs u = baseValues hs (Under.forget x) := by
  have h : (pairFamily ω β ρ).partPath u =
      pairPoints ω β (nerveMap (Under.forget x) ≫ nerveMap (SubOperation.toOperation σ)) := by
    have e : ∀ T : nerve (Under x) ⟶ nerve (Operation π),
        pairPoints ω β T ≫ lift ω β = lift (snd _ _ ≫ T) (fst _ _) := fun T => by
      rw [pairPoints, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← cancel_mono (lift ω β), e]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst ω β)).trans
        ((pairFamily ω β ρ).partPath_toOperation u))
    · rw [lift_snd]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd ω β)).trans
        (((pairFamily ω β ρ).partPath_base u).trans (Category.comp_id _)))
  simp only [UnderFamily.values, h, baseValues]

end LanglandsTheory.Sections

end
