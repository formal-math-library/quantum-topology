import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.LocallyCoCartesianSections
import Canon.Lemmas.LanglandsTheory.Family.LocallyCoCartesianOfFills

/-!
# Locally coCartesian edges and base change

An edge is locally coCartesian exactly when it fills the horns over its collapsed image, a
condition in which the base change no longer occurs.  So in a pullback square an edge is locally
coCartesian exactly when its image is.

See more: Lurie, *Higher topos theory*, Section 2.4.1.

## Main results

* `FurtherTheory.LocallyCoCartesian.iff_fillsHornsOverEdge`
* `FurtherTheory.LocallyCoCartesian.iff_of_isPullback`
* `FurtherTheory.LocallyCoCartesian.tfae_isCoCartesianFibration`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat

namespace FurtherTheory.LocallyCoCartesian

variable {X S X' S' : SSet.{u}} {p : X ⟶ S}

/-- An edge is locally coCartesian exactly when it fills the horns over its image. -/
theorem iff_fillsHornsOverEdge {e : X _⦋1⦌} :
    IsLocallyCoCartesianEdge p e ↔ FillsHornsOverEdge p e := by
  refine ⟨fun h => fillsHornsOverEdge_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_ h,
    LanglandsTheory.isLocallyCoCartesianEdge_of_fillsHornsOverEdge⟩
  · rw [edgeOverImage, ← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [edgeOverImage, ← SSet.yonedaEquiv_comp, pullback.lift_snd]

/-- **Base change**: in a pullback square an edge is locally coCartesian exactly when its image
is. -/
theorem iff_of_isPullback {f : X' ⟶ X} {p' : X' ⟶ S'} {g : S' ⟶ S} (sq : IsPullback f p' p g)
    (e : X' _⦋1⦌) :
    IsLocallyCoCartesianEdge p' e ↔ IsLocallyCoCartesianEdge p (f.app _ e) := by
  have hb : SSet.yonedaEquiv.symm (p.app _ (f.app _ e)) =
      SSet.yonedaEquiv.symm (p'.app _ e) ≫ g := by
    rw [SSet.yonedaEquiv_symm_comp]
    exact congrArg _ (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) e)
  rw [iff_fillsHornsOverEdge, iff_fillsHornsOverEdge]
  constructor
  · intro h n σ₀ hσ₀ hd
    rw [hb] at hσ₀ ⊢
    have hw : σ₀ ≫ p = (Λ[n + 2, 0].ι ≫ stdSimplex.map (collapseFirst n) ≫
        SSet.yonedaEquiv.symm (p'.app _ e)) ≫ g := by rw [hσ₀]; simp only [Category.assoc]
    have he : (sq.lift σ₀ _ hw).app _ (hornInitialEdge n) = e := by
      refine app_ext_of_isPullback sq
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_fst _ _ hw) _) _).trans hd) ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_snd _ _ hw) _) _).trans ?_
      refine (congrArg ((SSet.yonedaEquiv.symm (p'.app _ e)).app _) (CoCartesianCancel.edge_ext
        (a := (Λ[n + 2, 0].ι ≫ stdSimplex.map (collapseFirst n)).app _ (hornInitialEdge n))
        (b := SSet.yonedaEquiv (𝟙 Δ[1])) rfl rfl)).trans ?_
      rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    obtain ⟨σ, h₁, h₂⟩ := h n (sq.lift σ₀ _ hw) (sq.lift_snd _ _ _) he
    refine ⟨σ ≫ f, by rw [← Category.assoc, h₁, sq.lift_fst], ?_⟩
    rw [Category.assoc, sq.w, ← Category.assoc, h₂, Category.assoc]
  · intro h n σ₀ hσ₀ hd
    obtain ⟨σ, h₁, h₂⟩ := h n (σ₀ ≫ f)
      (by rw [Category.assoc, sq.w, ← Category.assoc, hσ₀, hb]; simp only [Category.assoc])
      (congrArg (f.app _) hd)
    rw [hb, ← Category.assoc] at h₂
    refine ⟨sq.lift σ _ h₂, sq.hom_ext ?_ ?_, sq.lift_snd _ _ _⟩
    · rw [Category.assoc, sq.lift_fst, h₁]
    · rw [Category.assoc, sq.lift_snd, hσ₀]

/-- For a coCartesian fibration over any simplicial set a composite of coCartesian edges is
coCartesian. -/
theorem isCoCartesianEdge_long (hp : IsCoCartesianFibration p) (t : X _⦋2⦌)
    (h₂ : IsCoCartesianEdge p (X.δ 2 t)) (h₀ : IsCoCartesianEdge p (X.δ 0 t)) :
    IsCoCartesianEdge p (X.δ 1 t) := by
  let a := SSet.yonedaEquiv.symm (p.app _ t)
  let s : (pullback p a) _⦋2⦌ := SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm t) (𝟙 _)
    (by rw [Category.id_comp, SSet.yonedaEquiv_symm_comp]))
  have hs : (pullback.fst p a).app _ s = t := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have key : ∀ i, IsCoCartesianEdge p (X.δ i t) ↔
      IsCoCartesianEdge (pullback.snd p a) ((pullback p a).δ i s) := fun i => by
    rw [← Straightening.isCoCartesianEdge_app_iff_of_isPullback hp
      (IsPullback.of_hasPullback p a), δ_naturality_apply, hs]
  have := ChainColimit.quasicategory_stdSimplex.{u} 2
  exact (key 1).2 (IsCoCartesianEdge.long_of_triangle
    ⟨innerHornInclusions.rlp.pullback_snd p a hp.1.mem⟩ s ((key 2).1 h₂) ((key 0).1 h₀))

/-- **Locally coCartesian fibrations** (Lurie, *Higher topos theory*, Proposition 2.4.2.8): an
inner fibration with enough locally coCartesian edges is a coCartesian fibration exactly when
these edges are closed under composition, and exactly when all of them are coCartesian. -/
theorem tfae_isCoCartesianFibration (hp : InnerFibration p)
    (lift : ∀ (x : X _⦋0⦌) (f : S _⦋1⦌), S.δ 1 f = p.app _ x →
      ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ p.app _ e = f ∧ IsLocallyCoCartesianEdge p e) :
    List.TFAE [IsCoCartesianFibration p,
      ∀ t : X _⦋2⦌, IsLocallyCoCartesianEdge p (X.δ 2 t) → IsLocallyCoCartesianEdge p (X.δ 0 t) →
        IsLocallyCoCartesianEdge p (X.δ 1 t),
      ∀ e, IsLocallyCoCartesianEdge p e → IsCoCartesianEdge p e] := by
  tfae_have 1 → 2 := fun h t h₂ h₀ => by
    rw [← isCoCartesianEdge_iff_isLocallyCoCartesianEdge h] at h₂ h₀ ⊢
    exact isCoCartesianEdge_long h t h₂ h₀
  tfae_have 2 → 3 := fun h e he =>
    isCoCartesianEdge_of_locally hp (fun _ => iff_fillsHornsOverEdge.1) lift h he
  tfae_have 3 → 1 := fun h => ⟨hp, fun x f hf =>
    let ⟨e, h₁, h₂, h₃⟩ := lift x f hf
    ⟨e, h₁, h₂, h e h₃⟩⟩
  tfae_finish

end FurtherTheory.LocallyCoCartesian
