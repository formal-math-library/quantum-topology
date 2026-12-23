import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialAtInitial
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PulledFamilies

/-!
# The pointwise criterion along left fibrations of the base

Let `b : B' ⟶ B` be a left fibration, `y'` a strongly initial vertex of `B'` and `F` a coCartesian
section of `p` over `h`. If a family over a section of the pullback of `p` to `B'` has fibrewise
initial values at all vertices, there is a fibrewise initial vertex over `b y'` and it moves to
fibrewise initial vertices along coCartesian edges. The values are fibrewise initial where, pulled
back along a left fibration to a strongly initial vertex, boundaries under the family fill.

## Main results

* `InfinityCat.arrowsPushforward.restrict_pulled`: the arrows of a pulled back family.
* `InfinityCat.arrowsPushforward.isFibrewiseInitialOver_app_of_pulled`.
* `InfinityCat.arrowsPushforward.exists_isFibrewiseInitialOver_of_values`: existence and
  stability along coCartesian edges.
-/

universe u

open CategoryTheory SSet SSet.ArrowRetraction Simplicial MonoidalCategory
open CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.arrowsPushforward

variable {A B B' N T : SSet.{u}} {p : N ⟶ B} {h : A ⟶ B} {b : B' ⟶ B} {F : A ⟶ N}
  {hF : F ≫ p = h}
  {ω : arrowsFromSection (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF) ⟶
    arrowsFromSection p h F}

/-- The arrows of a pulled back family map to those of the family. -/
theorem restrict_pulled {Φ : B ⊗ T ⟶ N} (hΦ : Φ ≫ p = fst B T)
    (fz₀ : Over.mk Φ ⟶ arrowsPushforward p h F) {Φ' : B' ⊗ T ⟶ pullback p b}
    (hΦ' : Φ' ≫ pullback.snd p b = fst B' T) (he : Φ' ≫ pullback.fst p b = b ▷ T ≫ Φ)
    {fz : Over.mk (Φ' ≫ pullback.fst p b) ⟶ arrowsPushforward p h F}
    (hfz : fz.left = b ▷ T ≫ fz₀.left)
    {f₁ : Over.mk Φ' ⟶
      arrowsPushforward (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF)}
    (hf₁ : endsPushforward.adjunctMap f₁ ≫ ω =
      triplesBaseMap p h b Φ' ≫ endsPushforward.adjunctMap (T := Over.mk _) fz) :
    restrict hΦ' f₁ ≫ ω = pullback.fst h b ▷ T ≫ restrict hΦ fz₀ := by
  let k : Over.mk (Φ' ≫ pullback.fst p b) ⟶ Over.mk Φ := Over.homMk (b ▷ T) he.symm
  obtain rfl : fz = k ≫ fz₀ := Over.OverMorphism.ext hfz
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hf₁).trans ?_)
  rw [endsPushforward.adjunctMap_naturality, restrict, ← Category.assoc, ← Category.assoc,
    ← Category.assoc]
  refine congrArg (· ≫ endsPushforward.adjunctMap fz₀) ?_
  have hc : ArrowRetraction.constArrow (pullback p b) ≫ (ihom Δ[1]).map (pullback.fst p b) =
      pullback.fst p b ≫ ArrowRetraction.constArrow N := MonoidalClosed.uncurry_injective (by
    rw [← Category.id_comp (ArrowRetraction.constArrow (pullback p b)),
      MonoidalClosed.uncurry_natural_right, uncurry_comp_constArrow, uncurry_comp_constArrow,
      Category.comp_id])
  have hfst : pullback.snd h b ▷ T ≫ b ▷ T = pullback.fst h b ▷ T ≫ h ▷ T := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, pullback.condition]
  refine triples_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (arrowTriplesMap_point _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k.left) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (triplesLift_point ..)).trans (triplesLift_point ..)))).trans ?_)
    exact hfst.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (triplesLift_point ..))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (arrowTriplesMap_arrow _ _ _)).trans ?_)
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (triplesLift_arrow ..)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (triplesLift_arrow ..))))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (triplesLift_arrow ..))).symm
    simp only [Category.assoc, hc]
    rw [reassoc_of% he, reassoc_of% hfst]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (arrowTriplesMap_end _ _ _)).trans ?_)
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (triplesLift_end ..)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (triplesLift_end ..))))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (triplesLift_end ..))).symm
    refine pullback.hom_ext ?_ ?_
    · simp only [sectionComma.endPoint, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        he, reassoc_of% hfst]
    · simp only [sectionComma.endPoint, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        whiskerRight_fst]

/-- **A value of a family is fibrewise initial if, pulled back to a strongly initial vertex,
boundaries under the family fill.** -/
theorem isFibrewiseInitialOver_app_of_pulled [Quasicategory B] (hb : SSet.leftFibrations b)
    (hp : IsCoCartesianFibration p) (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e))
    (hω : ω ≫ sectionArrows.proj p (pullback.snd p h ≫ F) (pullback.fst p h) =
      sectionArrows.proj _ _ _ ≫ pairsMap p h b)
    (hωa : sectionArrows.arrow ω = sectionArrows.arrow (𝟙 _) ≫ pullback.fst p b)
    {Φ : B ⊗ Δ[0] ⟶ N} (hΦ : Φ ≫ p = fst B Δ[0])
    (hΦe : ∀ (e : B _⦋1⦌) (τ : (Δ[0] : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge p (Φ.app _ (e, (Δ[0] : SSet.{u}).σ 0 τ)))
    (fz₀ : Over.mk Φ ⟶ arrowsPushforward p h F)
    {y' : B' _⦋0⦌} (hy : IsStronglyInitial y')
    {Φ' : B' ⊗ Δ[0] ⟶ pullback p b} (hΦ' : Φ' ≫ pullback.snd p b = fst B' Δ[0])
    (he : Φ' ≫ pullback.fst p b = b ▷ Δ[0] ≫ Φ)
    (hfill : ∀ w₀ : pullback h b ⊗ Δ[0] ⟶
        arrowsFromSection (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF),
      w₀ ≫ ω = pullback.fst h b ▷ Δ[0] ≫ restrict hΦ fz₀ →
      w₀ ≫ sectionArrows.proj (pullback.snd p b) (pullback.snd (pullback.snd p b)
          (pullback.snd h b) ≫ pulledSection p h b F hF) (pullback.fst _ _) =
        sectionComma.endPoint (pullback.snd p b) (pullback.snd h b) Φ' hΦ' →
      ∀ (n : ℕ) (Ψ : B' ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ pullback p b)
        (hΨ : Ψ ≫ pullback.snd p b = fst B' _)
        (w : pullback h b ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶
          arrowsFromSection (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF)),
        (∀ (e : B' _⦋1⦌) τ,
          IsCoCartesianEdge (pullback.snd p b) (Ψ.app _ (e, (∂Δ[n + 1] : SSet.{u}).σ 0 τ))) →
        w ≫ sectionArrows.proj (pullback.snd p b) (pullback.snd (pullback.snd p b)
            (pullback.snd h b) ≫ pulledSection p h b F hF) (pullback.fst _ _) =
          sectionComma.endPoint (pullback.snd p b) (pullback.snd h b) Ψ hΨ →
        B' ◁ (SSet.const (boundaryVertex n 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫ Ψ = Φ' →
        pullback h b ◁ (SSet.const (boundaryVertex n 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫ w = w₀ →
        ∃ (Ψ' : B' ⊗ Δ[n + 1] ⟶ pullback p b) (hΨ' : Ψ' ≫ pullback.snd p b = fst B' _)
          (w' : pullback h b ⊗ Δ[n + 1] ⟶
            arrowsFromSection (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF)),
          (∀ (e : B' _⦋1⦌) τ,
            IsCoCartesianEdge (pullback.snd p b) (Ψ'.app _ (e, (Δ[n + 1] : SSet.{u}).σ 0 τ))) ∧
          w' ≫ sectionArrows.proj (pullback.snd p b) (pullback.snd (pullback.snd p b)
              (pullback.snd h b) ≫ pulledSection p h b F hF) (pullback.fst _ _) =
            sectionComma.endPoint (pullback.snd p b) (pullback.snd h b) Ψ' hΨ' ∧
          B' ◁ ∂Δ[n + 1].ι ≫ Ψ' = Ψ ∧ pullback h b ◁ ∂Δ[n + 1].ι ≫ w' = w) :
    IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 B)
      (fz₀.left.app _ ((b.app _ y', stdSimplex.obj₀Equiv.symm 0) : (B ⊗ Δ[0] : SSet.{u}) _⦋0⦌)) := by
  have := hb.innerFibration
  have : Quasicategory B' := quasicategory_of_innerFibration b
  have hp' : IsCoCartesianFibration (pullback.snd p b) :=
    hp.of_isPullback (IsPullback.of_hasPullback p b)
  have hpe : ∀ x, IsCoCartesianEdge p ((pullback.fst p b).app _ x) ↔
      IsCoCartesianEdge (pullback.snd p b) x := fun x =>
    Straightening.isCoCartesianEdge_app_iff_of_isPullback hp (IsPullback.of_hasPullback p b) x
  let fz : Over.mk (Φ' ≫ pullback.fst p b) ⟶ arrowsPushforward p h F :=
    Over.homMk (b ▷ Δ[0] ≫ fz₀.left) (by
      rw [Category.assoc, Over.w fz₀]
      exact he.symm)
  obtain ⟨f₁, hf₁⟩ := exists_pulled hω hωa Φ' fz
  refine (isPulled_app hω hωa hf₁ ((y', stdSimplex.obj₀Equiv.symm 0) :
    (B' ⊗ Δ[0] : SSet.{u}) _⦋0⦌)).isFibrewiseInitialOver hω hωa hb ?_
  refine isFibrewiseInitialOver_family hp' (pulledSection_snd hF) (fun e => (hpe _).1 ?_) hy Φ' hΦ'
    (fun e τ => (hpe _).1 ?_) _ f₁ rfl
    (hfill _ (restrict_pulled hΦ fz₀ hΦ' he rfl hf₁) (restrict_proj hΦ' f₁))
  · rw [← NatTrans.comp_app_apply, pulledSection_fst, NatTrans.comp_app_apply]
    exact hFe _
  · change IsCoCartesianEdge p ((Φ' ≫ pullback.fst p b).app _ _)
    rw [he]
    exact hΦe _ _

/-- **The pointwise criterion from a family with fibrewise initial values.** -/
theorem exists_isFibrewiseInitialOver_of_values [Quasicategory B] (hb : SSet.leftFibrations b)
    (hp : IsCoCartesianFibration p) (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e))
    (hω : ω ≫ sectionArrows.proj p (pullback.snd p h ≫ F) (pullback.fst p h) =
      sectionArrows.proj _ _ _ ≫ pairsMap p h b)
    (hωa : sectionArrows.arrow ω = sectionArrows.arrow (𝟙 _) ≫ pullback.fst p b)
    {Φ : B' ⊗ Δ[0] ⟶ pullback p b} (hΦ : Φ ≫ pullback.snd p b = fst B' Δ[0])
    (hΦe : ∀ (e : B' _⦋1⦌) (τ : (Δ[0] : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge (pullback.snd p b) (Φ.app _ (e, (Δ[0] : SSet.{u}).σ 0 τ)))
    (f : Over.mk Φ ⟶
      arrowsPushforward (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF))
    (hf : ∀ w : B' _⦋0⦌, IsFibrewiseInitialOver (arrowsPushforwardProj (pullback.snd p b)
      (pullback.snd h b) (pulledSection p h b F hF)) (𝟙 B')
        (f.left.app _ ((w, stdSimplex.obj₀Equiv.symm 0) : (B' ⊗ Δ[0] : SSet.{u}) _⦋0⦌)))
    (y' : B' _⦋0⦌) :
    (∃ z, (arrowsPushforwardProj p h F).app _ z = b.app _ y' ∧
      IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 B) z) ∧
    ∀ (z z' : (arrowsPushforward p h F).left _⦋0⦌) (e : Edge z z'),
      (arrowsPushforwardProj p h F).app _ z = b.app _ y' →
      IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 B) z →
      IsCoCartesianEdge p ((arrowsPushforward p h F).hom.app _ e.edge) →
      IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 B) z' := by
  let π' := arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF)
  let r' := (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
    (pulledSection p h b F hF)).hom
  let P' := (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
    (pulledSection p h b F hF)).left
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hfπ : ∀ {n : SimplexCategoryᵒᵖ} (x : (B' ⊗ Δ[0] : SSet.{u}).obj n),
      π'.app n (f.left.app n x) = x.1 := fun x => by
    change (pullback.snd p b).app _ ((f.left ≫ r').app _ x) = _
    rw [show f.left ≫ r' = Φ from Over.w f]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hΦ _) x
  refine ⟨?_, fun z z' e hzy hz he => ?_⟩
  · obtain ⟨z, hz, hzi⟩ := exists_isFibrewiseInitialOver_of_leftFibration hb hp hF hFe _ (hf y')
    exact ⟨z, hz.trans (congrArg (b.app _) (hfπ _)), hzi⟩
  have := hb.innerFibration
  have : Quasicategory B' := quasicategory_of_innerFibration b
  have hp' : IsCoCartesianFibration (pullback.snd p b) :=
    hp.of_isPullback (IsPullback.of_hasPullback p b)
  have := hp.1
  have := hp'.1
  have : Quasicategory N := quasicategory_of_innerFibration p
  have : Quasicategory (pullback p b) := quasicategory_of_innerFibration (pullback.snd p b)
  have hr' : SSet.leftFibrations r' := leftFibrations_arrowsPushforward (pulledSection_snd hF)
    fun e => (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp
      (IsPullback.of_hasPullback p b) _).1 (by
        rw [← NatTrans.comp_app_apply, pulledSection_fst, NatTrans.comp_app_apply]
        exact hFe _)
  have := hr'.innerFibration
  have : InnerFibration π' :=
    ⟨innerFibrations.comp_mem _ _ hr'.innerFibration.mem hp'.1.mem⟩
  have : Quasicategory P' := quasicategory_of_innerFibration r'
  -- lift the edge and pull it back
  obtain ⟨e', he₁, he'⟩ := exists_edge_from hb y' ((arrowsPushforwardProj p h F).app _ e.edge)
    (by rw [← SSet.δ_naturality_apply, e.src_eq, hzy])
  obtain ⟨x₁, hx₁, hx₁p, hx₁c⟩ := exists_pulled_edge hω hωa hp e.edge e' he'
  have hsrc : π'.app _ (P'.δ 1 x₁) = y' := by
    rw [SSet.δ_naturality_apply, hx₁, he₁]
  have hp₁ : IsPulled ω z (P'.δ 1 x₁) := by
    have := hx₁p 1
    rwa [e.src_eq] at this
  have hi₁ := hp₁.isFibrewiseInitialOver_pulled hω hωa hb hp hFe hz (hf y')
    ((hfπ _).trans hsrc.symm)
  obtain ⟨ε, hε, hεπ⟩ := (hf y').exists_edge hi₁ (y := y') (hfπ _) hsrc
  -- compare with the edge of the family
  obtain ⟨T, hT₂, hT₀, hTπ⟩ := exists_triangle_over (q := π') ε.edge x₁ ε.tgt_eq (B'.σ 0 e')
    (by
      rw [hεπ, ← he₁]
      exact δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) e')
    (by rw [hx₁]; exact δ_comp_σ_self_apply (i := (0 : Fin 2)) e')
  let d : P' _⦋1⦌ := f.left.app _ ((e', (Δ[0] : SSet.{u}).σ 0 pt) : (B' ⊗ Δ[0] : SSet.{u}) _⦋1⦌)
  have hd : ∀ i, P'.δ i d = f.left.app _ ((B'.δ i e', pt) : (B' ⊗ Δ[0] : SSet.{u}) _⦋0⦌) := fun i => by
    refine (SSet.δ_naturality_apply f.left i _).symm.trans (congrArg (f.left.app _) (Prod.ext rfl ?_))
    exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  have hεc : IsCoCartesianEdge (pullback.snd p b) (r'.app _ ε.edge) := by
    obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct hε
    exact isCoCartesianEdge_of_isInvertibleEdge hp'.1 (ε.map r') ⟨(I.map r').ofEq rfl⟩
  have hlong := IsCoCartesianEdge.long_of_triangle hp'.1 (r'.app _ T)
    (by rw [← SSet.δ_naturality_apply, hT₂]; exact hεc)
    (by rw [← SSet.δ_naturality_apply, hT₀]; exact hx₁c he)
  rw [← SSet.δ_naturality_apply] at hlong
  obtain ⟨c, hc, hcπ⟩ := exists_invertible_edge_of_lifts hp'.1 hr' d (P'.δ 1 T)
    (by
      rw [hd, he₁, ← ε.src_eq, ← hT₂]
      exact δ_comp_δ_self_apply (i := (1 : Fin 2)) T)
    (by
      change π'.app _ (P'.δ 1 T) = π'.app _ d
      rw [SSet.δ_naturality_apply, hTπ]
      refine Eq.trans ?_ (hfπ _).symm
      exact δ_comp_σ_succ_apply (i := (0 : Fin 2)) e')
    (by
      change IsCoCartesianEdge _ ((f.left ≫ r').app _ _)
      rw [show f.left ≫ r' = Φ from Over.w f]
      exact hΦe _ _)
    hlong
  have hi' := ((hd 0).symm ▸ hf (B'.δ 0 e') : IsFibrewiseInitialOver π' (𝟙 B') (P'.δ 0 d)).of_edge c hc hcπ
  rw [show P'.δ 0 (P'.δ 1 T) = P'.δ 0 x₁ by
    rw [← hT₀]; exact (δ_comp_δ_self_apply (i := (0 : Fin 2)) T).symm] at hi'
  have hp₀ := hx₁p 0
  rw [e.tgt_eq] at hp₀
  exact hp₀.isFibrewiseInitialOver hω hωa hb hi'

end InfinityCat.arrowsPushforward
