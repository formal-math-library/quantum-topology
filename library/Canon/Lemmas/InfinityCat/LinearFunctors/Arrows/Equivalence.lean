import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.LinearFunctors.Arrows.Inverse
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus

/-!
# Functors on a cylinder and functors of its coCartesian arrows

Let `X` and `Y` be coCartesian fibrations over the nerve of a category, and `ψ` a functor between
their parts over the ends of a family of arrows of this category.  A functor to `Y` from the part of
`X` over the cylinder of these arrows, given by `ψ` at the end, restricts to a functor between the
coCartesian arrows of `X` and of `Y` over the family, given by `ψ` on the ends.  This restriction is
an equivalence.

## Main results

* `InfinityCat.coCartesianArrowsOver.exists_isEquivalence_sectionsWith_target`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityCat

/-- The supremum of a coordinate and its infimum with another is the coordinate. -/
theorem lift_infSquare_supSquare {Z : SSet.{u}} (s t : Z ⟶ Δ[1]) :
    lift (lift s t ≫ infSquare) s ≫ supSquare = s := by
  ext m z
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  exact sup_eq_right.2 (inf_le_left (α := Fin 2))

/-- The supremum of a coordinate and its infimum with another is the coordinate. -/
theorem lift_supSquare_infSquare {Z : SSet.{u}} (s t : Z ⟶ Δ[1]) :
    lift s (lift s t ≫ infSquare) ≫ supSquare = s := by
  ext m z
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  exact sup_eq_left.2 (inf_le_left (α := Fin 2))

/-- The infimum with the vertex `0` in the second coordinate is the vertex `0`. -/
theorem lift_const_zero_infSquare {Z : SSet.{u}} (s : Z ⟶ Δ[1]) :
    lift s (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ infSquare =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  ext m z
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  exact inf_bot_eq (α := Fin 2) _

namespace coCartesianArrowsOver

section

variable {X Y S W K : SSet.{u}} {p : X ⟶ S} {p' : Y ⟶ S}
  {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S} {ψ : last p g ⟶ last p' g}
  {h : Δ[1] ⊗ coCartesianArrowsOver p g ⟶ toEnd p g} {σ : cylinder p g ⟶ toEnd p g}
  {F : Δ[1] ⊗ (toEnd p g ⊗ K) ⟶ Y}

/-- The points of the coCartesian arrows moved along the interval. -/
theorem lift_shift {Z : SSet.{u}} (hh : Δ[1] ◁ h ≫ toEndPoint p g = supMap _ ≫ evaluation p g)
    (r s : Z ⟶ Δ[1]) (t : Z ⟶ coCartesianArrowsOver p g) :
    lift r (lift s t ≫ h) ≫ toEndPoint p g = lift (lift r s ≫ supSquare) t ≫ evaluation p g := by
  have h₁ := congrArg (lift r (lift s t) ≫ ·) hh
  exact (by rw [lift_whiskerLeft_assoc] : _ = _).trans h₁

/-- The arrows to the end start at the points of the coCartesian arrows. -/
theorem shift_start (hh : Δ[1] ◁ h ≫ toEndPoint p g = supMap _ ≫ evaluation p g) :
    h ≫ start _ _ = evaluation p g := by
  refine (lift_const_toEndPoint h 0).symm.trans ?_
  rw [hh, ← Category.assoc, lift_zero_supMap, Category.id_comp]

/-- **The values of an extended family at the points of the coCartesian arrows.** -/
theorem areNaturallyEquivalentOver_extended [Quasicategory S] [Quasicategory W]
    (hp : IsCoCartesianFibration p) (hp' : IsCoCartesianFibration p')
    (hψ : ψ ≫ pullback.snd _ _ = pullback.snd _ _)
    (hh : Δ[1] ◁ h ≫ toEndPoint p g = supMap _ ≫ evaluation p g) (hσ : σ ≫ start _ _ = 𝟙 _)
    (hF : ExtendsLast p' (ψ ≫ pullback.fst _ _) (Δ[1] ◁ fst _ _ ≫ toEndPoint p g) F)
    {a a' : coCartesianArrowsOver p g ⊗ K ⟶ coCartesianArrowsOver p' g}
    (ha : uncurry (a ≫ arrow p' g) = (α_ _ _ _).inv ≫ (evaluation p g ≫ σ) ▷ K ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ F)
    (ha' : uncurry (a' ≫ arrow p' g) =
      Δ[1] ◁ (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h) ▷ K ≫ F)
    (hat : a ≫ target p' g = fst _ _ ≫ target p g ≫ ψ)
    (hat' : a' ≫ target p' g = fst _ _ ≫ target p g ≫ ψ) :
    AreNaturallyEquivalentOver (target p' g) a a' := by
  obtain ⟨κ, hκ₀, hκ₁, hκ, hκi⟩ := exists_invertibleTransformation_of_comp_eq
    (trivialFibrations_toEnd_start hp) (f := start _ _ ≫ σ) (g := 𝟙 (toEnd p g)) (by
      rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])
  let Z : SSet.{u} := Δ[1] ⊗ ((coCartesianArrowsOver p g ⊗ K) ⊗ Δ[1])
  let s : Z ⟶ Δ[1] := fst _ _
  let t : Z ⟶ coCartesianArrowsOver p g := snd _ _ ≫ fst _ _ ≫ fst _ _
  let b : Z ⟶ K := snd _ _ ≫ fst _ _ ≫ snd _ _
  let u : Z ⟶ Δ[1] := snd _ _ ≫ snd _ _
  have hext {r : Z ⟶ Δ[1]} {x : Z ⟶ toEnd p g}
      (hx : lift r x ≫ toEndPoint p g = lift s t ≫ evaluation p g) :
      ExtendsLast p' (ψ ≫ pullback.fst _ _) (Δ[1] ◁ (fst _ _ ≫ fst _ _) ≫ evaluation p g)
        (lift r (lift x b) ≫ F) := by
    have h₁ := hF.precomp (lift r (lift x b))
    rw [lift_whiskerLeft_assoc, lift_fst, hx] at h₁
    exact h₁
  obtain ⟨b₁, hb₁, e₁⟩ := exists_equivalence_of_transformation hp' hψ hat (hext
    (r := SSet.const (stdSimplex.obj₀Equiv.symm 0)) (x := lift (lift s t ≫ h) u ≫ κ) (by
      have h₁ := (lift_const_toEndPoint (lift (lift s t ≫ h) u ≫ κ) 0).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hκ).trans (lift_fst_assoc _ _ _)))
      rw [lift_whiskerLeft_assoc, Category.id_comp] at h₁
      rw [h₁, Category.assoc (start _ _), hσ, Category.comp_id, Category.assoc,
        shift_start hh])) (by
      rw [ha]
      ext d ⟨s, ⟨t, k⟩⟩
      refine congrArg (fun x => F.app d (_, (x, k))) ?_
      exact (congrArg (fun χ => χ.app d (h.app d (s, t))) hκ₀).trans
        (congrArg (fun χ => σ.app d (χ.app d (s, t))) (shift_start hh))) (by
      intro k
      have h₁ := isInvertibleEdge_map (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (lift (snd _ _) (fst _ _)) ≫ F) (((hκi.restrict (fst _ _ ≫
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h)).lift (snd _ K)) k)
      rw [← SSet.yonedaEquiv_comp] at h₁
      exact h₁)
  have ht {b' c : coCartesianArrowsOver p g ⊗ K ⟶ coCartesianArrowsOver p' g}
      (e : AreNaturallyEquivalentOver (target p' g) b' c)
      (hb : b' ≫ target p' g = fst _ _ ≫ target p g ≫ ψ) :
      c ≫ target p' g = fst _ _ ≫ target p g ≫ ψ := by
    obtain ⟨-, H, -, h₁, h₂, -⟩ := e
    rw [← h₁, Category.assoc, h₂, ι₁_fst_assoc, hb]
  obtain ⟨b₂, hb₂, e₂⟩ := exists_equivalence_of_transformation hp' hψ (ht e₁ hat) (hext
    (r := lift s u ≫ infSquare) (x := lift s t ≫ h) (by
      rw [lift_shift hh, lift_infSquare_supSquare])) (by
      rw [hb₁]
      ext d ⟨s, ⟨t, k⟩⟩
      refine congrArg₂ (fun r x => F.app d (r, (x, k))) ?_ ?_
      · exact congrArg (fun χ => χ.app d s) (lift_const_zero_infSquare (𝟙 _))
      · exact (congrArg (fun χ => χ.app d (h.app d (s, t))) hκ₁).symm) (fun k => by
      refine isInvertibleEdge_of_eq_const (c := ((lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (𝟙 _) ≫ h) ▷ K ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ F).app _ k) ?_
      rw [← const_comp]
      ext d r
      refine congrArg (fun r => F.app d (r, _)) ?_
      exact congrArg (fun χ => χ.app d r) (lift_zero_const_infSquare (𝟙 _)))
  obtain ⟨b₃, hb₃, e₃⟩ := exists_equivalence_of_transformation hp' hψ hat' (hext
    (r := s) (x := lift (lift s u ≫ infSquare) t ≫ h) (by
      rw [lift_shift hh, lift_supSquare_infSquare])) (by
      rw [ha']
      ext d ⟨s, ⟨t, k⟩⟩
      refine congrArg (fun r => F.app d (s, (h.app d (r, t), k))) ?_
      exact congrArg (fun χ => χ.app d s) (lift_const_zero_infSquare (𝟙 _))) (fun k => by
      refine isInvertibleEdge_of_eq_const (c := ((lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (𝟙 _) ≫ h) ▷ K ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ F).app _ k) ?_
      rw [← const_comp]
      ext d r
      refine congrArg (fun r => F.app d (_, (h.app d (r, _), _))) ?_
      exact congrArg (fun χ => χ.app d r) (lift_zero_const_infSquare (𝟙 _)))
  obtain rfl : b₂ = b₃ := hom_ext ((proj_eq_of_target hψ (ht e₂ (ht e₁ hat))).trans
    (proj_eq_of_target hψ (ht e₃ hat')).symm) (by
      rw [hb₂, hb₃]
      ext d ⟨s, ⟨t, k⟩⟩
      have h₁ := congrArg (fun χ => χ.app d s) (lift_const_one_infSquare (𝟙 _))
      exact congrArg₂ (fun r r' => F.app d (r, (h.app d (r', t), k))) h₁ h₁.symm)
  have := (isCoCartesianFibration_proj (g := g) hp').1
  have := quasicategory_of_innerFibration (proj p' g)
  exact LanglandsSpectral.areNaturallyEquivalentOver_trans e₁
    (LanglandsSpectral.areNaturallyEquivalentOver_trans e₂
      (LanglandsSpectral.areNaturallyEquivalentOver_symm e₃))

end

section

variable {D : Type u} [Category.{0} D] {X Y W : SSet.{u}} {p : X ⟶ nerve D} {p' : Y ⟶ nerve D}
  {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D)} {ψ : last p g ⟶ last p' g}
  {h : Δ[1] ⊗ coCartesianArrowsOver p g ⟶ toEnd p g} {σ : cylinder p g ⟶ toEnd p g}
  {F : Δ[1] ⊗ (toEnd p g ⊗ (arrowFunctors p p' g ψ : SSet.{u})) ⟶ Y}

/-- **The inverse of restriction followed by restriction.** -/
theorem areNaturallyEquivalent_inverse_comp [Quasicategory W] (hp : IsCoCartesianFibration p)
    (hp' : IsCoCartesianFibration p') (hψ : ψ ≫ pullback.snd _ _ = pullback.snd _ _)
    (hh : Δ[1] ◁ h ≫ toEndPoint p g = supMap _ ≫ evaluation p g) (hσ : σ ≫ start _ _ = 𝟙 _)
    (hF : ExtendsLast p' (ψ ≫ pullback.fst _ _) (Δ[1] ◁ fst _ _ ≫ toEndPoint p g) F)
    (hFa : Δ[1] ◁ (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h) ▷ _ ≫ F =
      uncurry (uncurry (arrowFunctors p p' g ψ).ι ≫ arrow p' g))
    {R : (cylinderFunctors p p' g ψ : SSet.{u}) ⟶ arrowFunctors p p' g ψ}
    (hR : uncurry (uncurry (R ≫ (arrowFunctors p p' g ψ).ι) ≫ arrow p' g) =
      (α_ _ _ _).inv ≫ evaluation p g ▷ _ ≫ uncurry (cylinderFunctors p p' g ψ).ι)
    {Ψ : (arrowFunctors p p' g ψ : SSet.{u}) ⟶ cylinderFunctors p p' g ψ}
    (hΨ : uncurry (Ψ ≫ (cylinderFunctors p p' g ψ).ι) =
      σ ▷ _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ F) :
    AreNaturallyEquivalent (Ψ ≫ R) (𝟙 _) := by
  have := (isCoCartesianFibration_proj (g := g) hp').1
  have := quasicategory_of_innerFibration (proj p' g)
  have := innerFibration_target (g := g) hp'
  refine FurtherNotions.areNaturallyEquivalent_of_uncurry (F := ![Ψ ≫ R, 𝟙 _])
    (areNaturallyEquivalentOver_extended hp hp' hψ hh hσ hF ?_ hFa.symm
      (uncurry_sections_comp ((Ψ ≫ R) ≫ Subcomplex.homOfLE inf_le_left))
      (uncurry_sections_comp (Subcomplex.homOfLE inf_le_left)))
  refine (congrArg uncurry ((congrArg (· ≫ arrow p' g) (MonoidalClosed.uncurry_natural_left Ψ
    (R ≫ (arrowFunctors p p' g ψ).ι))).trans (Category.assoc _ _ _))).trans ?_
  rw [MonoidalClosed.uncurry_natural_left, hR, MonoidalCategory.comp_whiskerRight_assoc, ← hΨ,
    MonoidalClosed.uncurry_natural_left]
  rfl

/-- **Restriction to the coCartesian arrows is an equivalence.** -/
theorem exists_isEquivalence_sectionsWith_target [Quasicategory W] (hp : IsCoCartesianFibration p)
    (hp' : IsCoCartesianFibration p') (hψ : ψ ≫ pullback.snd _ _ = pullback.snd _ _)
    (hψ' : ∀ e, IsCoCartesianEdge (pullback.snd p (g ≫ arrowEnd _ 1)) e →
      IsCoCartesianEdge (pullback.snd p' (g ≫ arrowEnd _ 1)) (ψ.app _ e)) :
    ∃ R : (cylinderFunctors p p' g ψ : SSet.{u}) ⟶ arrowFunctors p p' g ψ,
      uncurry (uncurry (R ≫ (arrowFunctors p p' g ψ).ι) ≫ arrow p' g) =
        (α_ _ _ _).inv ≫ evaluation p g ▷ _ ≫ uncurry (cylinderFunctors p p' g ψ).ι ∧
      IsEquivalence R := by
  have := hp'.1
  have hφ : (ψ ≫ pullback.fst _ _) ≫ p' = pullback.fst _ _ ≫ p := by
    rw [Category.assoc, pullback.condition, reassoc_of% hψ, pullback.condition]
  obtain ⟨h, hh⟩ := exists_shift (g := g) hp
  obtain ⟨F, hF, hFa⟩ := exists_toEnd_family hp hφ hh
    (uncurry (uncurry (arrowFunctors p p' g ψ).ι ≫ arrow p' g))
    (extendsLast_of_target hψ (uncurry_sections_comp (Subcomplex.homOfLE inf_le_left)))
  have hσ := trivialFibrationSection_comp (trivialFibrations_toEnd_start (g := g) hp)
  obtain ⟨R, hR⟩ := exists_restriction (g := g) hp hp' hψ
  obtain ⟨Ψ, hΨ⟩ := exists_inverse hp hp' hψ' hh hσ hF hFa
  have : Quasicategory (cylinderFunctors p p' g ψ : SSet.{u}) := quasicategory_sectionsExtending (by
    rw [hφ, lastInclusion, pullback.lift_fst_assoc])
  have := innerFibration_target (g := g) hp'
  exact ⟨R, hR, inferInstance, inferInstance, Ψ,
    (areNaturallyEquivalent_comp_inverse hp hp' hψ hh hσ hF hFa hR hΨ).symm,
    areNaturallyEquivalent_inverse_comp hp hp' hψ hh hσ hF hFa hR hΨ⟩

end

end coCartesianArrowsOver

end InfinityCat
