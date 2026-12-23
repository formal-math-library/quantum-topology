import Canon.InfinityCat.FibrewisePaths
import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.InfinityCat.PathFibreProductComparison
import Canon.Lemmas.InfinityCat.Transport.TrivialFibrationLift

/-!
# Fibre products by paths with discrete restrictions

Suppose that, after pulling back along `j : N ⟶ B`, two maps over `B` with a common target are
compared by trivial fibrations with maps `F`, `G` between simplicial sets over `N`, the common
target being a discrete left fibration.  A path over a constant path then has constant image, so
the pullback of the fibre product by paths maps to the strict fibre product of `F` and `G`, and it
does so by a trivial fibration, as paths lift along the trivial fibration of the target.

## Main results

* `InfinityCat.pathFibreProduct.comp_eq_of_discrete`: the square commutes strictly.
* `InfinityCat.pathFibreProduct.rlp_monomorphisms_of_discrete`: the trivial fibration.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet Opposite
open SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {X U V : Over B} {f : X ⟶ V} {g : U ⟶ V} {N : SSet.{u}} {j : N ⟶ B}
  {P' X' U' V' : SSet.{u}}
  {πP : P' ⟶ (pathFibreProduct f g).left} {qP : P' ⟶ N}
  {πX : X' ⟶ X.left} {qX : X' ⟶ N} {πU : U' ⟶ U.left} {qU : U' ⟶ N}
  {πV : V' ⟶ V.left} {qV : V' ⟶ N} (hV : IsPullback πV qV V.hom j)
  {f' : X' ⟶ V'} {g' : U' ⟶ V'} (hf : f' ≫ πV = πX ≫ f.left) (hf' : f' ≫ qV = qX)
  (hg : g' ≫ πV = πU ≫ g.left) (hg' : g' ≫ qV = qU)
  (hP : IsPullback πP qP (pathFibreProduct f g).hom j)
  {pX : P' ⟶ X'} {pU : P' ⟶ U'}
  (hpX : pX ≫ πX = πP ≫ (fst f g).left) (hpX' : pX ≫ qX = qP)
  (hpU : pU ≫ πU = πP ≫ (snd f g).left) (hpU' : pU ≫ qU = qP)

include hV hf hf' hg hg' hP hpX hpX' hpU hpU'

/-- The paths of the pulled back points, in the pullback of the target. -/
theorem exists_restricted_homotopy {Z : SSet.{u}} (t : Z ⟶ P') :
    ∃ Φ : Z ⊗ Δ[1] ⟶ V', ι₀ ≫ Φ = t ≫ pX ≫ f' ∧ ι₁ ≫ Φ = t ≫ pU ≫ g' ∧
      Φ ≫ qV = CartesianMonoidalCategory.fst Z Δ[1] ≫ t ≫ qP ∧
      Φ ≫ πV = ((t ≫ πP) ▷ Δ[1]) ≫ homotopy f g := by
  have h : (((t ≫ πP) ▷ Δ[1]) ≫ homotopy f g) ≫ V.hom =
      (CartesianMonoidalCategory.fst Z Δ[1] ≫ t ≫ qP) ≫ j := by
    rw [Category.assoc, homotopy_hom, whiskerRight_fst_assoc, Category.assoc, hP.w]
    simp only [Category.assoc]
  refine ⟨hV.lift _ _ h, hV.hom_ext ?_ ?_, hV.hom_ext ?_ ?_, hV.lift_snd _ _ h, hV.lift_fst _ _ h⟩
  · rw [Category.assoc, hV.lift_fst, ι₀_comp_assoc, ι₀_homotopy]
    simp only [Category.assoc, hf]
    rw [reassoc_of% hpX]
  · rw [Category.assoc, hV.lift_snd, ι₀_fst_assoc]
    simp only [Category.assoc, hf', hpX']
  · rw [Category.assoc, hV.lift_fst, ι₁_comp_assoc, ι₁_homotopy]
    simp only [Category.assoc, hg]
    rw [reassoc_of% hpU]
  · rw [Category.assoc, hV.lift_snd, ι₁_fst_assoc]
    simp only [Category.assoc, hg', hpU']

variable {DX DU DV : SSet.{u}} {F : DX ⟶ DV} {G : DU ⟶ DV} {dV : DV ⟶ N}
  {eX : X' ⟶ DX} {eU : U' ⟶ DU} {eV : V' ⟶ DV} (hd : IsDiscreteLeftFibration dV)
  (hF : eX ≫ F = f' ≫ eV) (hG : eU ≫ G = g' ≫ eV) (hdV : eV ≫ dV = qV)

include hd hF hG hdV

/-- The two images in the discrete target agree. -/
theorem comp_eq_of_discrete : pX ≫ eX ≫ F = pU ≫ eU ≫ G := by
  obtain ⟨Φ, h₀, h₁, hq, -⟩ :=
    exists_restricted_homotopy hV hf hf' hg hg' hP hpX hpX' hpU hpU' (𝟙 P')
  have h := hd.cylinder_eq (Φ ≫ eV) (by rw [Category.assoc, hdV, hq, Category.id_comp])
  rw [hF, hG, ← Category.id_comp (pX ≫ f' ≫ eV), ← Category.id_comp (pU ≫ g' ≫ eV)]
  simp only [← Category.assoc] at h₀ h₁ ⊢
  rw [← h₀, ← h₁, Category.assoc ι₁, h, ι₁_fst_assoc, Category.assoc]

/-- **The pullback of a fibre product by paths over a discrete target is, up to a trivial
fibration, the strict fibre product.** -/
theorem rlp_monomorphisms_of_discrete
    (hX : (MorphismProperty.monomorphisms SSet.{u}).rlp eX)
    (hU : (MorphismProperty.monomorphisms SSet.{u}).rlp eU)
    (hV' : trivialFibrations eV)
    (hX' : IsPullback πX qX X.hom j) (hU' : IsPullback πU qU U.hom j)
    {D : SSet.{u}} {a : D ⟶ DX} {b : D ⟶ DU} (hD : IsPullback a b F G) {e : P' ⟶ D}
    (ha : e ≫ a = pX ≫ eX) (hb : e ≫ b = pU ≫ eU) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp e := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {top bot} sq => ?_⟩
  have := hX ∂Δ[n].ι (MorphismProperty.monomorphisms.infer_property _)
  have := hU ∂Δ[n].ι (MorphismProperty.monomorphisms.infer_property _)
  have sX : CommSq (top ≫ pX) ∂Δ[n].ι eX (bot ≫ a) :=
    ⟨by rw [Category.assoc, ← ha, reassoc_of% sq.w]⟩
  have sU : CommSq (top ≫ pU) ∂Δ[n].ι eU (bot ≫ b) :=
    ⟨by rw [Category.assoc, ← hb, reassoc_of% sq.w]⟩
  obtain ⟨x, hx, hxe⟩ : ∃ x, ∂Δ[n].ι ≫ x = top ≫ pX ∧ x ≫ eX = bot ≫ a :=
    ⟨sX.lift, sX.fac_left, sX.fac_right⟩
  obtain ⟨y, hy, hye⟩ : ∃ y, ∂Δ[n].ι ≫ y = top ≫ pU ∧ y ≫ eU = bot ≫ b :=
    ⟨sU.lift, sU.fac_left, sU.fac_right⟩
  -- the path over the boundary, extended over the simplex
  obtain ⟨Φ₀, hΦ₀₀, hΦ₀₁, hΦ₀q, hΦ₀π⟩ :=
    exists_restricted_homotopy hV hf hf' hg hg' hP hpX hpX' hpU hpU' top
  have hxy : (y ≫ g') ≫ eV = (x ≫ f') ≫ eV := by
    rw [Category.assoc, Category.assoc, ← hF, ← hG, reassoc_of% hxe, reassoc_of% hye, hD.w]
  have hx' : ∂Δ[n].ι ≫ x ≫ f' = top ≫ pX ≫ f' := by rw [reassoc_of% hx]
  have hΦ₀e : Φ₀ ≫ eV =
      (∂Δ[n].ι ▷ Δ[1]) ≫ CartesianMonoidalCategory.fst _ _ ≫ (x ≫ f') ≫ eV := by
    rw [hd.cylinder_eq (Φ₀ ≫ eV) (by rw [Category.assoc, hdV, hΦ₀q]), ← Category.assoc ι₀,
      hΦ₀₀, whiskerRight_fst_assoc, ← hx']
    simp only [Category.assoc]
  obtain ⟨Φ, hΦe, hΦ₀, hΦ₁, hΦr⟩ := exists_cylinder_lift_of_trivialFibrations hV' ∂Δ[n] Φ₀
    (x ≫ f') (y ≫ g') (CartesianMonoidalCategory.fst _ _ ≫ (x ≫ f') ≫ eV)
    (by rw [hΦ₀₀, hx']) (by rw [hΦ₀₁, reassoc_of% hy]) hΦ₀e (by rw [ι₀_fst_assoc])
    (by rw [ι₁_fst_assoc, hxy])
  have hΦq : Φ ≫ qV = CartesianMonoidalCategory.fst _ _ ≫ x ≫ qX := by
    rw [← hdV, reassoc_of% hΦe, hdV, hf']
  have hyx : y ≫ qU = x ≫ qX := by
    have := congrArg (· ≫ dV) hxy
    simpa only [Category.assoc, hdV, hg', hf'] using this
  have hΦh : (Φ ≫ πV) ≫ V.hom = CartesianMonoidalCategory.fst _ _ ≫ x ≫ qX ≫ j := by
    rw [Category.assoc, hV.w, reassoc_of% hΦq]
  let z : (Δ[n] : SSet.{u}) ⟶ (pathFibreProduct f g).left :=
    pullback.lift
      (pullback.lift (x ≫ πX) (y ≫ πU)
        (by rw [Category.assoc, Category.assoc, hX'.w, hU'.w, reassoc_of% hyx]))
      (VerticalPath.curry V.hom (Φ ≫ πV) hΦh) (by
        apply pullback.hom_ext
        · refine (Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
          rw [pullback.lift_fst_assoc, Category.assoc (VerticalPath.curry _ _ _),
            VerticalPath.ends_fst, VerticalPath.comp_source, VerticalPath.whiskerRight_curry_ev,
            reassoc_of% hΦ₀]
          simp only [Category.assoc, hf]
        · refine (Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
          rw [pullback.lift_snd_assoc, Category.assoc (VerticalPath.curry _ _ _),
            VerticalPath.ends_snd, VerticalPath.comp_target, VerticalPath.whiskerRight_curry_ev,
            reassoc_of% hΦ₁]
          simp only [Category.assoc, hg])
  have hzX : z ≫ (fst f g).left = x ≫ πX :=
    (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
  have hzU : z ≫ (snd f g).left = y ≫ πU :=
    (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
  have hzh : (z ▷ Δ[1]) ≫ homotopy f g = Φ ≫ πV := by
    unfold homotopy
    erw [← comp_whiskerRight_assoc, pullback.lift_snd]
    exact VerticalPath.whiskerRight_curry_ev _ _ _
  have hzj : z ≫ (pathFibreProduct f g).hom = (x ≫ qX) ≫ j := by
    rw [← Over.w (fst f g), reassoc_of% hzX, hX'.w, Category.assoc]
  refine ⟨⟨⟨hP.lift z (x ≫ qX) hzj, hP.hom_ext ?_ ?_, hD.hom_ext ?_ ?_⟩⟩⟩
  · rw [Category.assoc, hP.lift_fst]
    refine hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hzX, reassoc_of% hx, hpX, Category.assoc]
    · rw [Category.assoc, hzU, reassoc_of% hy, hpU, Category.assoc]
    · rw [comp_whiskerRight_assoc, hzh, reassoc_of% hΦr, hΦ₀π]
  · rw [Category.assoc, hP.lift_snd, reassoc_of% hx, hpX']
  · rw [Category.assoc, ha, ← hxe, ← Category.assoc]
    congr 1
    refine hX'.hom_ext ?_ ?_
    · rw [Category.assoc, hpX, hP.lift_fst_assoc, hzX]
    · rw [Category.assoc, hpX', hP.lift_snd]
  · rw [Category.assoc, hb, ← hye, ← Category.assoc]
    congr 1
    refine hU'.hom_ext ?_ ?_
    · rw [Category.assoc, hpU, hP.lift_fst_assoc, hzU]
    · rw [Category.assoc, hpU', hP.lift_snd, hyx]

end InfinityCat.pathFibreProduct

end
