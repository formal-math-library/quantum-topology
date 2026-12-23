import Canon.Lemmas.CobordismLow.Equivariant.FibreLiftEquivalence
import Canon.Lemmas.InfinityCat.LeftStraighten.ContractibleFibres
import Canon.Lemmas.InfinityCat.LeftStraighten.VerticalPaths
import Canon.Lemmas.TangleGeneral.Fibration.Trivial
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.InfinityCat.StronglyInitial

/-!
# Initial vertices along fibrewise equivalences of left fibrations

A map `Φ` of left fibrations over one base factors as a section of a trivial fibration, given by
the constant vertical paths, followed by a left fibration, the paths ending in a given simplex.
If `Φ` is a weak equivalence on the fibres the second map is a trivial fibration, so `Φ` preserves
and reflects strongly initial vertices, and every strongly initial vertex of the target is joined
to one of the source over the same vertex of the base.

See more: Lurie, *Higher topos theory*, Proposition 2.2.3.1 and Corollary 1.2.12.5.

## Main results

* `SSet.leftFibrations.exists_factorisation`: the factorisation.
* `SSet.leftFibrations.isStronglyInitial_app_iff`, `SSet.leftFibrations.exists_isStronglyInitial`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace SSet.leftFibrations

variable {A B T : SSet.{u}} {pA : A ⟶ T} {pB : B ⟶ T}

/-- The map on fibres over a vertex induced by a map over the base. -/
abbrev onFibre (Φ : A ⟶ B) (w : Φ ≫ pB = pA) (s : (Δ[0] : SSet.{u}) ⟶ T) :
    pullback pA s ⟶ pullback pB s :=
  pullback.map _ _ _ _ Φ (𝟙 _) (𝟙 T) (by rw [Category.comp_id, w])
    (by rw [Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)]
theorem onFibre_fst (Φ : A ⟶ B) (w : Φ ≫ pB = pA) (s : (Δ[0] : SSet.{u}) ⟶ T) :
    onFibre Φ w s ≫ pullback.fst pB s = pullback.fst pA s ≫ Φ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem onFibre_snd (Φ : A ⟶ B) (w : Φ ≫ pB = pA) (s : (Δ[0] : SSet.{u}) ⟶ T) :
    onFibre Φ w s ≫ pullback.snd pB s = pullback.snd pA s :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The maps induced on fibres inherit the right lifting properties of a map over the base. -/
theorem rlp_onFibre {W : MorphismProperty SSet.{u}} (Φ : A ⟶ B) (w : Φ ≫ pB = pA)
    (hΦ : W.rlp Φ) (s : (Δ[0] : SSet.{u}) ⟶ T) : W.rlp (onFibre Φ w s) := by
  intro X Y j hj
  refine ⟨fun {top bot} sq ↦ ?_⟩
  have := hΦ j hj
  have sq' : CommSq (top ≫ pullback.fst _ _) j Φ (bot ≫ pullback.fst _ _) := ⟨by
    simpa using congrArg (· ≫ pullback.fst pB s) sq.w⟩
  refine ⟨⟨⟨pullback.lift sq'.lift (bot ≫ pullback.snd _ _) ?_, pullback.hom_ext ?_ ?_,
    pullback.hom_ext ?_ ?_⟩⟩⟩
  · calc sq'.lift ≫ pA = (sq'.lift ≫ Φ) ≫ pB := by rw [Category.assoc, w]
      _ = _ := by rw [sq'.fac_right, Category.assoc, pullback.condition, Category.assoc]
  · rw [Category.assoc, pullback.lift_fst, sq'.fac_left]
  · rw [Category.assoc, pullback.lift_snd]
    simpa using (congrArg (· ≫ pullback.snd pB s) sq.w).symm
  · rw [Category.assoc, onFibre_fst, pullback.lift_fst_assoc, sq'.fac_right]
  · rw [Category.assoc, onFibre_snd, pullback.lift_snd]

/-- A fibrewise weak equivalence of left fibrations is a section of a trivial fibration followed
by a trivial fibration. -/
theorem exists_factorisation (hA : leftFibrations pA) (hB : leftFibrations pB) (Φ : A ⟶ B)
    (w : Φ ≫ pB = pA)
    (h : ∀ s, HigherCat.IsWeakEquivalence (onFibre Φ w s)) :
    ∃ (P : SSet.{u}) (σ : A ⟶ P) (ρ : P ⟶ A) (π : P ⟶ B), σ ≫ ρ = 𝟙 A ∧ σ ≫ π = Φ ∧
      π ≫ pB = ρ ≫ pA ∧ (MorphismProperty.monomorphisms SSet.{u}).rlp ρ ∧
      (MorphismProperty.monomorphisms SSet.{u}).rlp π := by
  let P := pullback Φ (VerticalPath.source pB)
  let ρ : P ⟶ A := pullback.fst _ _
  let π : P ⟶ B := pullback.snd _ _ ≫ VerticalPath.target pB
  let σ : A ⟶ P := pullback.lift (𝟙 A) (Φ ≫ VerticalPath.refl pB) (by simp)
  have hσρ : σ ≫ ρ = 𝟙 A := pullback.lift_fst _ _ _
  have hσπ : σ ≫ π = Φ := by
    show pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ _ = _
    rw [pullback.lift_snd_assoc, Category.assoc, VerticalPath.refl_target, Category.comp_id]
  have hπ : π ≫ pB = ρ ≫ pA := by
    rw [Category.assoc, VerticalPath.target_comp, ← w, ← VerticalPath.source_comp,
      ← Category.assoc, ← Category.assoc, ← pullback.condition]
  have hρ : (MorphismProperty.monomorphisms SSet.{u}).rlp ρ :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip
      hB.rlp_monomorphisms_source
  have hπL : leftFibrations π := by
    intro Z W j hj
    refine ⟨fun {top bot} sq ↦ ?_⟩
    have := hA j hj
    have sqA : CommSq (top ≫ ρ) j pA (bot ≫ pB) :=
      ⟨by rw [Category.assoc, ← hπ, ← Category.assoc, sq.w, Category.assoc]⟩
    have hb : (sqA.lift ≫ Φ) ≫ pB = bot ≫ pB := by
      rw [Category.assoc, w, sqA.fac_right]
    have := hB.leftFibrations_ends j hj
    have sqP : CommSq (top ≫ pullback.snd _ _) j (VerticalPath.ends pB)
        (pullback.lift (sqA.lift ≫ Φ) bot hb) := ⟨pullback.hom_ext
      (by simp only [Category.assoc, VerticalPath.ends_fst, pullback.lift_fst]
          rw [← pullback.condition, reassoc_of% sqA.fac_left])
      (by
          simp only [Category.assoc, VerticalPath.ends_snd, pullback.lift_snd]
          exact sq.w)⟩
    have hs : sqA.lift ≫ Φ = sqP.lift ≫ VerticalPath.source pB := by
      have e := congrArg (· ≫ pullback.fst pB pB) sqP.fac_right
      simp only [Category.assoc, VerticalPath.ends_fst, pullback.lift_fst] at e
      exact e.symm
    refine ⟨⟨⟨pullback.lift sqA.lift sqP.lift hs, pullback.hom_ext ?_ ?_, ?_⟩⟩⟩
    · rw [Category.assoc, pullback.lift_fst, sqA.fac_left]
    · rw [Category.assoc, pullback.lift_snd, sqP.fac_left]
    · show pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ _ = _
      rw [pullback.lift_snd_assoc]
      have e := congrArg (· ≫ pullback.snd pB pB) sqP.fac_right
      simp only [Category.assoc, VerticalPath.ends_snd, pullback.lift_snd] at e
      exact e
  refine ⟨P, σ, ρ, π, hσρ, hσπ, hπ, hρ, hπL.rlp_monomorphisms_of_fibres fun b n u hu ↦ ?_⟩
  let s : (Δ[0] : SSet.{u}) ⟶ T := SSet.const (pB.app _ b)
  let πs : pullback (π ≫ pB) s ⟶ pullback pB s := onFibre π rfl s
  have eρ : π ≫ pB = ρ ≫ pA := hπ
  let ρs : pullback (π ≫ pB) s ⟶ pullback pA s := onFibre ρ eρ.symm s
  let σs : pullback pA s ⟶ pullback (π ≫ pB) s :=
    onFibre σ (by rw [← Category.assoc, hσπ, w]) s
  have hρs : (MorphismProperty.monomorphisms SSet.{u}).rlp ρs := rlp_onFibre ρ eρ.symm hρ s
  have hσρs : σs ≫ ρs = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [σs, ρs, hσρ]
  have hσπs : σs ≫ πs = onFibre Φ w s := by
    apply pullback.hom_ext <;> simp [σs, πs, hσπ]
  have hWσ : HigherCat.IsWeakEquivalence σs :=
    (CobordismLow.isWeakEquivalence_of_rlp fun j _ ↦ hρs j ‹_›).of_comp_right
      (by rw [hσρs]; exact HigherCat.isWeakEquivalence_of_isIso _)
  have hWπ : HigherCat.IsWeakEquivalence πs :=
    hWσ.of_comp_left (by rw [hσπs]; exact h s)
  have hBs : leftFibrations (pullback.snd pB s) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _) hB
  have : KanComplex (Δ[0] : SSet.{u}) :=
    (isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 inferInstance
  have := hBs.fibration_of_kanComplex
  have : KanComplex (pullback pB s) :=
    (isFibrant_iff_of_isTerminal (pullback.snd pB s) stdSimplex.isTerminalObj₀).2 inferInstance
  have hπs : leftFibrations πs := rlp_onFibre π rfl hπL s
  have := hπs.fibration_of_kanComplex
  have hlift := TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence hWπ
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  let pt : ∀ Z : SSet.{u}, Z ⟶ Δ[0] := fun Z ↦ stdSimplex.isTerminalObj₀.from Z
  have sq : CommSq (pullback.lift u (pt _) (by
        rw [← Category.assoc, hu, const_comp, comp_const]) : (∂Δ[n] : SSet.{u}) ⟶ pullback _ s)
      (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι πs
      (pullback.lift (SSet.const b) (pt _) (by rw [const_comp, comp_const])) := ⟨by
    apply pullback.hom_ext
    · simp only [πs, pt, Category.assoc, pullback.lift_fst, comp_const]
      rw [pullback.lift_fst_assoc, hu]
    · simp only [πs, pt, Category.assoc, pullback.lift_snd]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨sq.lift ≫ pullback.fst _ _, ?_, ?_⟩
  · rw [← Category.assoc, sq.fac_left, pullback.lift_fst]
  · have e := congrArg (· ≫ pullback.fst pB s) sq.fac_right
    simp only [πs, Category.assoc, pullback.lift_fst] at e
    rw [Category.assoc, e]

/-- A trivial fibration preserves and reflects strongly initial vertices. -/
theorem isStronglyInitial_app_iff_of_rlp {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) (x : X _⦋0⦌) :
    IsStronglyInitial (p.app _ x) ↔ IsStronglyInitial x := by
  constructor
  · intro h n φ hφ
    obtain ⟨τ, hτ⟩ := h n (φ ≫ p) (congrArg (p.app _) hφ)
    have := hp (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
      (MorphismProperty.monomorphisms.infer_property _)
    have sq : CommSq φ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι p τ := ⟨hτ.symm⟩
    exact ⟨sq.lift, sq.fac_left⟩
  · intro h n φ hφ
    let a : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) :=
      yonedaEquiv.symm (boundaryVertex n 0)
    have : IsSplitMono a :=
      ⟨⟨⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
    have := hp a (MorphismProperty.monomorphisms.infer_property _)
    have sq : CommSq (yonedaEquiv.symm x) a p φ := ⟨by
      rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hφ]⟩
    have hl : sq.lift.app _ (boundaryVertex n 0) = x := yonedaEquiv.symm.injective (by
      rw [← yonedaEquiv_symm_comp, sq.fac_left])
    obtain ⟨τ, hτ⟩ := h n sq.lift hl
    exact ⟨τ ≫ p, by rw [← Category.assoc, hτ, sq.fac_right]⟩

/-- A fibrewise weak equivalence of left fibrations preserves and reflects strongly initial
vertices. -/
theorem isStronglyInitial_app_iff (hA : leftFibrations pA) (hB : leftFibrations pB)
    (Φ : A ⟶ B) (w : Φ ≫ pB = pA)
    (h : ∀ s, HigherCat.IsWeakEquivalence (onFibre Φ w s)) (a : A _⦋0⦌) :
    IsStronglyInitial (Φ.app _ a) ↔ IsStronglyInitial a := by
  obtain ⟨P, σ, ρ, π, hσρ, hσπ, -, hρ, hπ⟩ := exists_factorisation hA hB Φ w h
  have e₁ : ρ.app _ (σ.app _ a) = a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hσρ _) a
  have e₂ : π.app _ (σ.app _ a) = Φ.app _ a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hσπ _) a
  rw [← e₂, isStronglyInitial_app_iff_of_rlp hπ, ← isStronglyInitial_app_iff_of_rlp hρ, e₁]

/-- Along a fibrewise weak equivalence of left fibrations a strongly initial vertex of the target
gives one of the source over the same vertex of the base. -/
theorem exists_isStronglyInitial (hA : leftFibrations pA) (hB : leftFibrations pB)
    (Φ : A ⟶ B) (w : Φ ≫ pB = pA)
    (h : ∀ s, HigherCat.IsWeakEquivalence (onFibre Φ w s)) {b : B _⦋0⦌}
    (hb : IsStronglyInitial b) : ∃ a : A _⦋0⦌, IsStronglyInitial a ∧ pA.app _ a = pB.app _ b := by
  obtain ⟨P, σ, ρ, π, -, -, hρπ, hρ, hπ⟩ := exists_factorisation hA hB Φ w h
  obtain ⟨y, rfl⟩ := exists_vertex_app_eq_of_rlp hπ b
  exact ⟨ρ.app _ y, (isStronglyInitial_app_iff_of_rlp hρ y).2
    ((isStronglyInitial_app_iff_of_rlp hπ y).1 hb),
    (ConcreteCategory.congr_hom (NatTrans.congr_app hρπ _) y).symm⟩

end SSet.leftFibrations

end
