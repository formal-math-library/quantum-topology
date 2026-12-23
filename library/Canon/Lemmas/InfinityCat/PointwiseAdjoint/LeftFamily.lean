import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftExtension
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftSection
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Families in the pushforward of the arrows out of a coCartesian section

A family over `T` in the pushforward of the arrows out of a coCartesian section `F` restricts,
along the constant triples, to a family of arrows from `F` to the restriction of its family of
sections. Over sections that are coCartesian, every such family of arrows is a restriction, and
two families with the same restriction have invertible edges between their values.

## Main results

* `InfinityCat.arrowsPushforward.restrict`: the restriction, with `restrict_comp`.
* `InfinityCat.arrowsPushforward.exists_family`: existence.
* `InfinityCat.arrowsPushforward.exists_invertible_edge`: uniqueness.
-/

universe u

open CategoryTheory SSet SSet.ArrowRetraction Simplicial MonoidalCategory
open CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.arrowsPushforward

variable {A B N T T' : SSet.{u}} {p : N ⟶ B} {h : A ⟶ B} {F : A ⟶ N} {Φ : B ⊗ T ⟶ N}

/-- The arrows at the constant triples of a family in the pushforward. -/
def restrict (hΦ : Φ ≫ p = fst B T) (f : Over.mk Φ ⟶ arrowsPushforward p h F) :
    A ⊗ T ⟶ arrowsFromSection p h F :=
  sectionComma.constPoint p h Φ hΦ ≫ endsPushforward.adjunctMap f

/-- The arrows lie over the values of the family of sections. -/
theorem restrict_proj (hΦ : Φ ≫ p = fst B T) (f : Over.mk Φ ⟶ arrowsPushforward p h F) :
    restrict hΦ f ≫ sectionArrows.proj p (pullback.snd p h ≫ F) (pullback.fst p h) =
      sectionComma.endPoint p h Φ hΦ :=
  ((Category.assoc _ _ _).trans (congrArg (sectionComma.constPoint p h Φ hΦ ≫ ·)
    (endsPushforward.adjunctMap_comp f))).trans (triplesLift_end _ _ _ _ _ _ _)

/-- A restricted family restricts to the restricted arrows. -/
theorem restrict_comp (k : T' ⟶ T) {Φ' : B ⊗ T' ⟶ N} (e : B ◁ k ≫ Φ = Φ')
    (hΦ : Φ ≫ p = fst B T) (hΦ' : Φ' ≫ p = fst B T')
    (f : Over.mk Φ ⟶ arrowsPushforward p h F) (f' : Over.mk Φ' ⟶ arrowsPushforward p h F)
    (he : B ◁ k ≫ f.left = f'.left) : restrict hΦ' f' = A ◁ k ≫ restrict hΦ f := by
  let k' : Over.mk Φ' ⟶ Over.mk Φ := Over.homMk (B ◁ k) e
  obtain rfl : f' = k' ≫ f := Over.OverMorphism.ext he.symm
  refine (congrArg (sectionComma.constPoint p h Φ' hΦ' ≫ ·)
    (endsPushforward.adjunctMap_naturality k' f)).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ endsPushforward.adjunctMap f)
    (sectionComma.constPoint_naturality k e hΦ' hΦ)).trans (Category.assoc _ _ _))

/-- **Every family of arrows out of `F` into coCartesian sections is a restriction.** -/
theorem exists_family (hp : IsCoCartesianFibration p) (hF : F ≫ p = h)
    (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e)) (hΦ : Φ ≫ p = fst B T)
    (hΦe : ∀ (e : B _⦋1⦌) (τ : T _⦋0⦌), IsCoCartesianEdge p (Φ.app _ (e, T.σ 0 τ)))
    (w : A ⊗ T ⟶ arrowsFromSection p h F)
    (hw : w ≫ sectionArrows.proj p (pullback.snd p h ≫ F) (pullback.fst p h) =
      sectionComma.endPoint p h Φ hΦ) :
    ∃ f : Over.mk Φ ⟶ arrowsPushforward p h F, restrict hΦ f = w := by
  have := hp.1
  obtain ⟨D, hD, hDw⟩ := sectionComma.exists_extension (π := sectionArrows.proj p
    (pullback.snd p h ≫ F) (pullback.fst p h)) hp (sectionArrows.leftFibrations_proj_of_source
      (by rw [Category.assoc, hF, ← pullback.condition]) fun e => hFe _) hΦ hΦe w hw
  obtain ⟨f, hf⟩ : ∃ f : Over.mk Φ ⟶ arrowsPushforward p h F,
      endsPushforward.adjunctMap f = D :=
    ⟨endsPushforward.lift (Over.mk Φ) D hD, endsPushforward.adjunctMap_lift (Over.mk Φ) D hD⟩
  exact ⟨f, (congrArg (sectionComma.constPoint p h Φ hΦ ≫ ·) hf).trans hDw⟩

/-- An end of a family over a cylinder, from its map out of triples. -/
theorem end_left_eq {Φ₁ : (B ⊗ T) ⊗ Δ[1] ⟶ N}
    (G : arrowTriples Φ (pullback.fst p h) ⊗ Δ[1] ⟶ arrowsFromSection p h F)
    (L : Over.mk Φ₁ ⟶ arrowsPushforward p h F)
    (m : arrowTriples Φ₁ (pullback.fst p h) ⟶ arrowTriples Φ (pullback.fst p h) ⊗ Δ[1])
    (hL : endsPushforward.adjunctMap L = m ≫ G) (ι : B ⊗ T ⟶ (B ⊗ T) ⊗ Δ[1])
    (hι : ι ≫ Φ₁ = Φ) (ι' : arrowTriples Φ (pullback.fst p h) ⟶ _)
    (hm : arrowTriplesMap ι hι _ ≫ m = ι') (g : Over.mk Φ ⟶ arrowsPushforward p h F)
    (hg : endsPushforward.adjunctMap g = ι' ≫ G) : ι ≫ L.left = g.left := by
  let k : Over.mk Φ ⟶ Over.mk Φ₁ := Over.homMk ι hι
  refine congrArg CommaMorphism.left (endsPushforward.hom_ext ?_ : k ≫ L = g)
  refine (endsPushforward.adjunctMap_naturality k L).trans ?_
  rw [hL, hg, ← hm]
  exact (Category.assoc _ _ _).symm

/-- **Families with the same restriction are homotopic over their sections.** -/
theorem exists_homotopy (hp : IsCoCartesianFibration p) (hF : F ≫ p = h)
    (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e)) (hΦ : Φ ≫ p = fst B T)
    (hΦe : ∀ (e : B _⦋1⦌) (τ : T _⦋0⦌), IsCoCartesianEdge p (Φ.app _ (e, T.σ 0 τ)))
    (f f' : Over.mk Φ ⟶ arrowsPushforward p h F) (hw : restrict hΦ f = restrict hΦ f') :
    ∃ L : (B ⊗ T) ⊗ Δ[1] ⟶ (arrowsPushforward p h F).left,
      L ≫ (arrowsPushforward p h F).hom = fst _ _ ≫ Φ ∧ ι₀ ≫ L = f.left ∧ ι₁ ≫ L = f'.left := by
  have := hp.1
  obtain ⟨G, hGπ, hG₀, hG₁⟩ := sectionComma.exists_homotopy hp
    (sectionArrows.leftFibrations_proj_of_source (q := p)
      (by rw [Category.assoc, hF, ← pullback.condition]) fun e => hFe _) hΦ hΦe
    (endsPushforward.adjunctMap f) (endsPushforward.adjunctMap f')
    (endsPushforward.adjunctMap_comp f) (endsPushforward.adjunctMap_comp f') hw
  let m : arrowTriples (fst (B ⊗ T) Δ[1] ≫ Φ) (pullback.fst p h) ⟶
      arrowTriples Φ (pullback.fst p h) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (arrowTriplesMap (fst _ _) rfl _)
      (triplePoint (fst (B ⊗ T) Δ[1] ≫ Φ) _ ≫ snd _ _)
  obtain ⟨L, hL⟩ : ∃ L : Over.mk (fst (B ⊗ T) Δ[1] ≫ Φ) ⟶ arrowsPushforward p h F,
      endsPushforward.adjunctMap L = m ≫ G :=
    ⟨endsPushforward.lift (Over.mk (fst (B ⊗ T) Δ[1] ≫ Φ)) (m ≫ G) (by
      rw [Category.assoc, hGπ]
      exact (lift_fst_assoc _ _ _).trans (arrowTriplesMap_end _ _ _)),
      endsPushforward.adjunctMap_lift _ _ _⟩
  have hm : ∀ (ι : B ⊗ T ⟶ (B ⊗ T) ⊗ Δ[1]) (hι : ι ≫ fst _ _ ≫ Φ = Φ)
      (ι' : arrowTriples Φ (pullback.fst p h) ⟶ arrowTriples Φ (pullback.fst p h) ⊗ Δ[1]),
      ι ≫ fst _ _ = 𝟙 _ → ι' ≫ fst _ _ = 𝟙 _ →
      triplePoint Φ (pullback.fst p h) ≫ ι ≫ snd _ _ = ι' ≫ snd _ _ →
        arrowTriplesMap ι hι _ ≫ m = ι' := by
    intro ι hι ι' h₁ h₂ h₃
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [m, Category.assoc, lift_fst]
      rw [h₂]
      refine triples_ext ?_ ?_ ?_
      · rw [Category.assoc, arrowTriplesMap_point, ← Category.assoc, arrowTriplesMap_point,
          Category.assoc, h₁, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, arrowTriplesMap_arrow, arrowTriplesMap_arrow, Category.id_comp]
      · rw [Category.assoc, arrowTriplesMap_end, arrowTriplesMap_end, Category.id_comp]
    · simp only [m, Category.assoc, lift_snd]
      refine Eq.trans ?_ h₃
      refine Eq.trans (Category.assoc _ _ _).symm
        ((congrArg (· ≫ snd (B ⊗ T) Δ[1]) (arrowTriplesMap_point _ _ _)).trans
          (Category.assoc _ _ _))
  refine ⟨L.left, Over.w L,
    end_left_eq G L m hL ι₀ (ι₀_fst_assoc _ _) ι₀ (hm ι₀ _ ι₀ (ι₀_fst _) (ι₀_fst _) ?_) f hG₀.symm,
    end_left_eq G L m hL ι₁ (ι₁_fst_assoc _ _) ι₁ (hm ι₁ _ ι₁ (ι₁_fst _) (ι₁_fst _) ?_) f' hG₁.symm⟩
  · rw [ι₀_snd, ι₀_snd, comp_const]
  · rw [ι₁_snd, ι₁_snd, comp_const]

/-- **Families with the same restriction have invertible edges between their values.** -/
theorem exists_invertible_edge [Quasicategory N] (hp : IsCoCartesianFibration p) (hF : F ≫ p = h)
    (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e)) (hΦ : Φ ≫ p = fst B T)
    (hΦe : ∀ (e : B _⦋1⦌) (τ : T _⦋0⦌), IsCoCartesianEdge p (Φ.app _ (e, T.σ 0 τ)))
    (f f' : Over.mk Φ ⟶ arrowsPushforward p h F) (hw : restrict hΦ f = restrict hΦ f')
    (v : (B ⊗ T : SSet.{u}) _⦋0⦌) :
    ∃ e : Edge (f.left.app _ v) (f'.left.app _ v), IsInvertibleEdge e := by
  obtain ⟨L, hLr, hL₀, hL₁⟩ := exists_homotopy hp hF hFe hΦ hΦe f f' hw
  have := hp.1
  have hr : SSet.leftFibrations (arrowsPushforward p h F).hom :=
    leftFibrations_arrowsPushforward hF hFe
  have := hr.innerFibration
  have : Quasicategory (arrowsPushforward p h F).left :=
    quasicategory_of_innerFibration (arrowsPushforward p h F).hom
  let d : ((B ⊗ T) ⊗ Δ[1] : SSet.{u}) _⦋1⦌ :=
    ((B ⊗ T : SSet.{u}).σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1]))
  have hd₁ : ((B ⊗ T) ⊗ Δ[1] : SSet.{u}).δ 1 d = (v, stdSimplex.obj₀Equiv.symm 0) :=
    Prod.ext (δ_comp_σ_succ_apply (i := 0) v)
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun l => by fin_cases l; rfl))))
  have hd₀ : ((B ⊗ T) ⊗ Δ[1] : SSet.{u}).δ 0 d = (v, stdSimplex.obj₀Equiv.symm 1) :=
    Prod.ext (δ_comp_σ_self_apply (i := 0) v)
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun l => by fin_cases l; rfl))))
  let E : Edge (f.left.app _ v) (f'.left.app _ v) := Edge.mk (L.app _ d)
    (by rw [← δ_naturality_apply, hd₁, ← hL₀]; rfl)
    (by rw [← δ_naturality_apply, hd₀, ← hL₁]; rfl)
  have hE : (arrowsPushforward p h F).hom.app _ (L.app _ d) = N.σ 0 (Φ.app _ v) :=
    (congrArg (fun φ => φ.app _ d) hLr).trans (σ_naturality_apply Φ 0 v)
  refine ⟨E, (isInvertibleEdge_iff_edge E).2 (hr.isInvertibleEdge_of_map ?_)⟩
  change N.IsInvertibleEdge ((arrowsPushforward p h F).hom.app _ (L.app _ d))
  rw [hE]
  exact (isInvertibleEdge_iff_edge (Edge.id (Φ.app _ v))).1 (isInvertibleEdge_id _)

end InfinityCat.arrowsPushforward
