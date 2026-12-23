import Canon.Lemmas.HigherCat.ConnectedFibreComponents
import Canon.Lemmas.HigherCat.LoopCriterion
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# Kan fibrations with connected fibres and maps injective on components

A Kan fibration with connected fibres is injective on components, and so are its base changes.
Conversely two criteria make the fibres connected from injectivity on components alone: of the
projection of the fibre product of the fibration with itself, and of the fibration when it has a
section up to weak equivalence.

## Main results

* `LanglandsSpectral.injective_mapπ₀_of_isPullback`: base changes are injective on components.
* `LanglandsSpectral.subsingleton_π₀_fibre_of_diagonal`: the criterion of the fibre product.
* `LanglandsSpectral.subsingleton_π₀_fibre_of_section`: the criterion of a section.
* `LanglandsSpectral.subsingleton_π₀_fibre_of_comparison`: the criterion of two equivalent models.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat (IsWeakEquivalence)

noncomputable section

namespace LanglandsSpectral

variable {E B : SSet.{u}} [SSet.KanComplex E] [SSet.KanComplex B] {p : E ⟶ B} [Fibration p]

omit [SSet.KanComplex E] [SSet.KanComplex B] in
/-- Two edges out of one vertex with one image have an edge between their ends over a degenerate
edge. -/
theorem exists_vertical_edge {a a' c : E _⦋0⦌} (α : SSet.Edge c a) (β : SSet.Edge c a')
    (h : p.app _ α.edge = p.app _ β.edge) :
    ∃ γ : SSet.Edge a a', p.app _ γ.edge = B.σ 0 (p.app _ a) := by
  obtain ⟨τ, h₂, h₁, hτ⟩ := (HigherCat.leftFibrations_of_fibration p).exists_triangle α.edge β.edge
    (B.σ 1 (p.app _ α.edge)) (α.src_eq.trans β.src_eq.symm)
    (SSet.δ_comp_σ_succ_apply (i := (1 : Fin 2)) _)
    ((SSet.δ_comp_σ_self_apply (i := (1 : Fin 2)) _).trans h)
  refine ⟨SSet.Edge.mk (E.δ 0 τ) ?_ ?_, ?_⟩
  · rw [← α.tgt_eq, ← h₂]
    exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm
  · rw [← β.tgt_eq, ← h₁]
    exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm
  · show p.app _ (E.δ 0 τ) = _
    rw [SSet.δ_naturality_apply, hτ]
    exact (SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
      (congrArg (B.σ 0) ((SSet.δ_naturality_apply p 0 _).symm.trans (congrArg _ α.tgt_eq)))

omit [SSet.KanComplex E] [SSet.KanComplex B] [Fibration p] in
/-- The point has one simplex in each degree. -/
private theorem subsingleton_point (n : ℕ) : Subsingleton ((Δ[0] : SSet.{u}) _⦋n⦌) :=
  SSet.stdSimplex.objEquiv.injective.subsingleton

omit [SSet.KanComplex E] [SSet.KanComplex B] [Fibration p] in
/-- Vertices of a fibre are equal when their images in the total space are. -/
theorem fibre_ext {b : Δ[0] ⟶ B} {x y : (pullback p b) _⦋0⦌}
    (h : (pullback.fst p b).app _ x = (pullback.fst p b).app _ y) : x = y :=
  SSet.yonedaEquiv.symm.injective (pullback.hom_ext
    ((SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg _ h).trans (SSet.yonedaEquiv_symm_comp _ _).symm))
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

omit [SSet.KanComplex E] [SSet.KanComplex B] [Fibration p] in
/-- The fibres of a map are connected when any two vertices of one fibre have an edge over
a degenerate edge between them. -/
theorem subsingleton_π₀_fibre_of_edges (b : Δ[0] ⟶ B)
    (h : ∀ a a' : E _⦋0⦌, p.app _ a = SSet.yonedaEquiv b → p.app _ a' = SSet.yonedaEquiv b →
      ∃ γ : SSet.Edge a a', p.app _ γ.edge = B.σ 0 (p.app _ a)) :
    Subsingleton (SSet.π₀ (pullback p b)) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
  let i : pullback p b ⟶ E := pullback.fst _ _
  have hi : ∀ z : (pullback p b) _⦋0⦌, p.app _ (i.app _ z) = SSet.yonedaEquiv b := fun z => by
    have h := congrArg (fun f : pullback p b ⟶ B => f.app _ z)
        (pullback.condition (f := p) (g := b))
    have := subsingleton_point 0
    refine (h :).trans ?_
    show b.app _ _ = b.app _ _
    exact congrArg _ (Subsingleton.elim _ _)
  obtain ⟨γ, hγ⟩ := h _ _ (hi x) (hi y)
  have := subsingleton_point 1
  let e : Δ[1] ⟶ pullback p b := pullback.lift (SSet.yonedaEquiv.symm γ.edge)
    (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hγ, hi x]
      exact (SSet.σ_naturality_apply b 0 _).symm.trans
        (congrArg (b.app _) (Subsingleton.elim _ _))))
  have he : i.app _ (SSet.yonedaEquiv e) = γ.edge := by
    rw [← SSet.yonedaEquiv_comp]
    exact (congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans
      (Equiv.apply_symm_apply _ _)
  exact SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv e)
    (fibre_ext ((SSet.δ_naturality_apply i 1 _).trans
      ((congrArg (E.δ 1) he).trans γ.src_eq)))
    (fibre_ext ((SSet.δ_naturality_apply i 0 _).trans
      ((congrArg (E.δ 0) he).trans γ.tgt_eq))))

omit [SSet.KanComplex E] [SSet.KanComplex B] in
/-- **Base changes of fibrations with connected fibres are injective on components.** -/
theorem injective_mapπ₀_of_isPullback {P E₁ : SSet.{u}} [SSet.KanComplex P] [SSet.KanComplex E₁]
    {a : P ⟶ E₁} {c : P ⟶ E} {q : E₁ ⟶ B} (sq : IsPullback a c q p)
    (h : ∀ b : Δ[0] ⟶ B, Subsingleton (SSet.π₀ (pullback p b))) :
    Function.Injective (SSet.mapπ₀ a) := by
  intro v v' e
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective v
  obtain ⟨v', rfl⟩ := SSet.π₀.mk_surjective v'
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  obtain ⟨ℓ⟩ := SSet.exists_edge_of_π₀_eq e
  have : Fibration a := HigherCat.fibration_of_isPullback sq.flip
  obtain ⟨l, hl₁, hl⟩ := SSet.leftFibrations.exists_lift_edge
    (HigherCat.leftFibrations_of_fibration a) v ℓ.edge ℓ.src_eq
  refine (SSet.π₀.sound (SSet.Edge.mk l hl₁ rfl)).trans ?_
  let w := P.δ 0 l
  have hw : a.app _ w = a.app _ v' := by
    rw [SSet.δ_naturality_apply, hl]
    exact ℓ.tgt_eq
  let b : Δ[0] ⟶ B := SSet.yonedaEquiv.symm (q.app _ (a.app _ v'))
  have hc : ∀ z : P _⦋0⦌, a.app _ z = a.app _ v' → p.app _ (c.app _ z) = SSet.yonedaEquiv b :=
    fun z hz => by
      rw [Equiv.apply_symm_apply, ← hz]
      exact (congrArg (fun f : P ⟶ B => f.app _ z) sq.w).symm
  have hpb : ∀ z : P _⦋0⦌, a.app _ z = a.app _ v' →
      SSet.yonedaEquiv.symm (c.app _ z) ≫ p = 𝟙 _ ≫ b := fun z hz => by
    rw [SSet.yonedaEquiv_symm_comp, hc z hz, Equiv.symm_apply_apply, Category.id_comp]
  let inc : pullback p b ⟶ P := sq.lift (pullback.snd _ _ ≫ SSet.yonedaEquiv.symm (a.app _ v'))
    (pullback.fst _ _) (by rw [Category.assoc, SSet.yonedaEquiv_symm_comp, pullback.condition])
  let pt := fun z (hz : a.app _ z = a.app _ v') =>
    SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm (c.app _ z)) (𝟙 _) (hpb z hz))
  have hinc : ∀ z hz, inc.app _ (pt z hz) = z := fun z hz => by
    rw [← SSet.yonedaEquiv_comp]
    refine SSet.yonedaEquiv.symm.injective ((Equiv.symm_apply_apply _ _).trans (sq.hom_ext ?_ ?_))
    · rw [Category.assoc, sq.lift_fst, pullback.lift_snd_assoc, Category.id_comp,
        SSet.yonedaEquiv_symm_comp, hz]
    · rw [Category.assoc, sq.lift_snd, pullback.lift_fst, SSet.yonedaEquiv_symm_comp]
  have := h b
  have e₂ := congrArg (SSet.mapπ₀ inc)
    (Subsingleton.elim (SSet.π₀.mk (pt w hw)) (SSet.π₀.mk (pt v' rfl)))
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hinc w hw, hinc v' rfl] at e₂

omit [SSet.KanComplex B] in
/-- **Fibres are connected when the projection of the fibre product with itself is injective on
components.** -/
theorem subsingleton_π₀_fibre_of_diagonal
    (h : Function.Injective (SSet.mapπ₀ (pullback.snd p p))) (b : Δ[0] ⟶ B) :
    Subsingleton (SSet.π₀ (pullback p b)) := by
  refine subsingleton_π₀_fibre_of_edges b fun a a' ha ha' => ?_
  let u : Δ[0] ⟶ E := SSet.yonedaEquiv.symm a
  let u' : Δ[0] ⟶ E := SSet.yonedaEquiv.symm a'
  have hu : u ≫ p = b := by rw [SSet.yonedaEquiv_symm_comp, ha, Equiv.symm_apply_apply]
  have hu' : u' ≫ p = b := by rw [SSet.yonedaEquiv_symm_comp, ha', Equiv.symm_apply_apply]
  let v := SSet.yonedaEquiv (pullback.lift u u rfl : Δ[0] ⟶ pullback p p)
  let v' := SSet.yonedaEquiv (pullback.lift u' u (hu'.trans hu.symm) : Δ[0] ⟶ pullback p p)
  have hfst : ∀ (x y : Δ[0] ⟶ E) (e : x ≫ p = y ≫ p),
      (pullback.fst p p).app _ (SSet.yonedaEquiv (pullback.lift x y e)) = SSet.yonedaEquiv x ∧
      (pullback.snd p p).app _ (SSet.yonedaEquiv (pullback.lift x y e)) = SSet.yonedaEquiv y :=
    fun x y e => by
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, pullback.lift_fst, pullback.lift_snd]
      exact ⟨rfl, rfl⟩
  obtain ⟨hv₁, hv₂⟩ := hfst u u rfl
  obtain ⟨hv₁', hv₂'⟩ := hfst u' u (hu'.trans hu.symm)
  rw [Equiv.apply_symm_apply] at hv₁ hv₂ hv₁' hv₂'
  have hvv : SSet.π₀.mk v = SSet.π₀.mk v' := h (by
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hv₂, hv₂'])
  have : Fibration (pullback.snd p p) :=
    HigherCat.fibration_of_isPullback (IsPullback.of_hasPullback p p)
  have := CobordismProgram.kanComplex_of_fibration (pullback.snd p p)
  obtain ⟨ε⟩ := SSet.exists_edge_of_π₀_eq hvv
  let α : SSet.Edge a a' := SSet.Edge.mk ((ε.map (pullback.fst p p)).edge)
    ((ε.map (pullback.fst p p)).src_eq.trans hv₁) ((ε.map (pullback.fst p p)).tgt_eq.trans hv₁')
  let β : SSet.Edge a a := SSet.Edge.mk ((ε.map (pullback.snd p p)).edge)
    ((ε.map (pullback.snd p p)).src_eq.trans hv₂) ((ε.map (pullback.snd p p)).tgt_eq.trans hv₂')
  exact exists_vertical_edge β α
    (congrArg (fun f : pullback p p ⟶ B => f.app _ ε.edge) pullback.condition).symm

/-- **Fibres are connected when the map is injective on components and has a section up to weak
equivalence.** -/
theorem subsingleton_π₀_fibre_of_section {E' : SSet.{u}} [SSet.KanComplex E'] (f : E' ⟶ E)
    [Fibration (f ≫ p)] (hf : IsWeakEquivalence (f ≫ p))
    (h : Function.Injective (SSet.mapπ₀ p)) (b : Δ[0] ⟶ B) :
    Subsingleton (SSet.π₀ (pullback p b)) := by
  -- the base change along `f ≫ p` has a strict section
  let q : pullback p (f ≫ p) ⟶ E' := pullback.snd _ _
  let s : E' ⟶ pullback p (f ≫ p) := pullback.lift f (𝟙 _) (Category.id_comp _).symm
  have hsq : s ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have : Fibration q := HigherCat.fibration_of_isPullback (IsPullback.of_hasPullback p (f ≫ p))
  have : SSet.KanComplex (pullback p (f ≫ p)) := CobordismProgram.kanComplex_of_fibration q
  have hw : IsWeakEquivalence (pullback.fst p (f ≫ p)) :=
    Export.isWeakEquivalence_of_isPullback_cospan (f := p) (g := f ≫ p) (f' := p) (g' := 𝟙 B)
      (α := 𝟙 E) (β := f ≫ p) (γ := 𝟙 B) (HigherCat.isWeakEquivalence_id _) hf
      (HigherCat.isWeakEquivalence_id _) (by simp) (by simp) (IsPullback.of_hasPullback p (f ≫ p))
      (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 E) p p (𝟙 B))
      (by simp) pullback.condition
  have hq : Function.Injective (SSet.mapπ₀ q) := fun x y e => hw.bijective_mapπ₀.1 (h (by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
    simp only [SSet.mapπ₀_mk] at e ⊢
    have hxy := congrArg (SSet.mapπ₀ (f ≫ p)) e
    simp only [SSet.mapπ₀_mk] at hxy
    have hc : ∀ z : (pullback p (f ≫ p)) _⦋0⦌,
        p.app _ ((pullback.fst p (f ≫ p)).app _ z) = (f ≫ p).app _ (q.app _ z) :=
      fun z => congrArg (fun g : pullback p (f ≫ p) ⟶ B => g.app _ z) pullback.condition
    rw [hc, hc]
    exact hxy))
  obtain ⟨e', he'⟩ := hf.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv b))
  obtain ⟨e', rfl⟩ := SSet.π₀.mk_surjective e'
  have : Subsingleton (SSet.π₀ (pullback q (SSet.yonedaEquiv.symm e'))) := by
    refine subsingleton_π₀_fibre_of_edges _ fun a a' ha ha' => ?_
    rw [Equiv.apply_symm_apply] at ha ha'
    -- every vertex over `e'` is joined to its value of the section
    have key : ∀ z, q.app _ z = e' → ∃ γ : SSet.Edge (s.app _ e') z,
        q.app _ γ.edge = E'.σ 0 e' := fun z hz => by
      have hs : q.app _ (s.app _ e') = e' := congrArg (fun g : E' ⟶ E' => g.app _ e') hsq
      obtain ⟨γ⟩ := SSet.exists_edge_of_π₀_eq (X := pullback p (f ≫ p))
        (hq (by rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hs, hz]) :
          SSet.π₀.mk (s.app _ e') = SSet.π₀.mk z)
      let δ : SSet.Edge (s.app _ e') (s.app _ e') := SSet.Edge.mk (s.app _ (q.app _ γ.edge))
        (by rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, γ.src_eq, hs])
        (by rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, γ.tgt_eq, hz])
      obtain ⟨η, hη⟩ := exists_vertical_edge δ γ
        (congrArg (fun g : E' ⟶ E' => g.app _ (q.app _ γ.edge)) hsq)
      exact ⟨η, hη.trans (congrArg _ hs)⟩
    obtain ⟨γ, hγ⟩ := key a ha
    obtain ⟨γ', hγ'⟩ := key a' ha'
    exact exists_vertical_edge γ γ' (hγ.trans hγ'.symm)
  have := HigherCat.subsingleton_π₀_fibre_map hw hf (pullback.condition (f := p) (g := f ≫ p)).symm
    (SSet.yonedaEquiv.symm e')
  refine HigherCat.subsingleton_π₀_fibre_of_π₀_eq (b := SSet.yonedaEquiv.symm e' ≫ f ≫ p) ?_
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← SSet.mapπ₀_mk, he']

/-- **Fibres are connected when two equivalent fibrations over the base have a fibre product
injective on components over one of them.** -/
theorem subsingleton_π₀_fibre_of_comparison {E₁ E₂ P : SSet.{u}} [SSet.KanComplex E₁]
    [SSet.KanComplex E₂] [SSet.KanComplex P] {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B} [Fibration p₁]
    [Fibration p₂] {g₁ : E ⟶ E₁} {g₂ : E ⟶ E₂} (hg₁ : IsWeakEquivalence g₁)
    (hg₂ : IsWeakEquivalence g₂) (e₁ : g₁ ≫ p₁ = p) (e₂ : g₂ ≫ p₂ = p) {c : P ⟶ E₁} {a : P ⟶ E₂}
    (sq : IsPullback c a p₁ p₂) (h : Function.Injective (SSet.mapπ₀ a)) (b : Δ[0] ⟶ B) :
    Subsingleton (SSet.π₀ (pullback p b)) := by
  have : Fibration (pullback.snd p p) :=
    HigherCat.fibration_of_isPullback (IsPullback.of_hasPullback p p)
  have := CobordismProgram.kanComplex_of_fibration (pullback.snd p p)
  let ω : pullback p p ⟶ P := sq.lift (pullback.fst p p ≫ g₁) (pullback.snd p p ≫ g₂)
    (by rw [Category.assoc, Category.assoc, e₁, e₂, pullback.condition])
  have hω : IsWeakEquivalence ω :=
    Export.isWeakEquivalence_of_isPullback_cospan (f := p) (g := p) (f' := p₁) (g' := p₂)
      (α := g₁) (β := g₂) (γ := 𝟙 B) hg₁ hg₂ (HigherCat.isWeakEquivalence_id _)
      ((Category.comp_id _).trans e₁.symm) ((Category.comp_id _).trans e₂.symm)
      (IsPullback.of_hasPullback p p) sq (sq.lift_fst _ _ _) (sq.lift_snd _ _ _)
  refine subsingleton_π₀_fibre_of_diagonal (fun x y e => hω.bijective_mapπ₀.1 (h ?_)) b
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, sq.lift_snd, SSet.mapπ₀_comp_apply,
    SSet.mapπ₀_comp_apply, e]

end LanglandsSpectral

end
