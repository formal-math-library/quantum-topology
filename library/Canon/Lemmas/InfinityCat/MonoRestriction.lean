import Canon.Lemmas.HigherCat.BoundaryLifting
import Canon.Lemmas.InfinityCat.LeftStraighten.VerticalPaths
import Canon.Lemmas.InfinityCat.LocalAlongLifts

/-!
# Restrictions which are monomorphisms of spaces

Let `q` be a left fibration whose vertical paths, over the pairs of their ends, are local along
every lift of a map over the base.  Then restriction of maps into `q` along that map lifts
against the pushout-product of any monomorphism with the boundary of the interval: maps with
equal restrictions are joined by a contractible space of paths over the restricted one.

## Main results

* `InfinityCat.LeftLocalization.hasLiftingProperty_restr_of_ends`: the lifting.
* `InfinityCat.LeftLocalization.hasLiftingProperty_restr_boundary_of_ends`: at the boundaries of
  the interval and of the square.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.LeftLocalization

variable {C : SSet.{u}} {K K' Z : Over C} {g : K ⟶ K'} [Mono g.left]

/-- **Restriction is a monomorphism of spaces** when the vertical paths are local along every
lift: it lifts against pushout-products of monomorphisms with the boundary of the interval. -/
theorem hasLiftingProperty_restr_of_ends (hZ : SSet.leftFibrations Z.hom)
    (h : ∀ b : K'.left ⟶ pullback Z.hom Z.hom, b ≫ pullback.fst Z.hom Z.hom ≫ Z.hom = K'.hom →
      Restricts (Over.homMk g.left rfl : Over.mk (g.left ≫ b) ⟶ Over.mk b)
        (Over.mk (VerticalPath.ends Z.hom)))
    {B : SSet.{u}} (A : B.Subcomplex) :
    HasLiftingProperty (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι (restr g Z) := by
  refine hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_
  let i : (A : SSet.{u}) ⟶ B := A.ι
  let e₁ := SSet.Subcomplex.unionProd.ι₁ A (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let e₂ := SSet.Subcomplex.unionProd.ι₂ A (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let W : Over C := Over.mk (pullback.fst Z.hom Z.hom ≫ Z.hom)
  let V : Over C := Over.mk (VerticalPath.proj Z.hom)
  let f : V ⟶ W := Over.homMk (VerticalPath.ends Z.hom) (by
    change VerticalPath.ends Z.hom ≫ pullback.fst _ _ ≫ Z.hom = VerticalPath.proj Z.hom
    rw [VerticalPath.ends_fst_assoc, VerticalPath.source_comp])
  -- the ends, and the paths given on the subobjects
  let p : Fin 2 → (K'.left ⊗ B ⟶ Z.left) := fun ε =>
    (K'.left ◁ (Eventual.endIncl B ε ≫ e₁)) ≫ u
  have hp : ∀ ε, p ε ≫ Z.hom = fst _ _ ≫ K'.hom := fun ε => by
    rw [Category.assoc, hu, whiskerLeft_fst_assoc]
  let w₀ : K'.left ⊗ B ⟶ W.left := pullback.lift (p 0) (p 1) ((hp 0).trans (hp 1).symm)
  let Φa : (K'.left ⊗ (A : SSet.{u})) ⊗ Δ[1] ⟶ Z.left := (α_ _ _ _).hom ≫ (K'.left ◁ e₂) ≫ u
  have hΦa : Φa ≫ Z.hom = fst _ _ ≫ fst _ _ ≫ K'.hom := by
    rw [Category.assoc, Category.assoc, hu, whiskerLeft_fst_assoc]
    rfl
  let a : K'.left ⊗ (A : SSet.{u}) ⟶ V.left := VerticalPath.curry Z.hom Φa hΦa
  let Φk : (K.left ⊗ B) ⊗ Δ[1] ⟶ Z.left := (α_ _ _ _).hom ≫ v
  have hΦk : Φk ≫ Z.hom = fst _ _ ≫ fst _ _ ≫ K.hom := by
    rw [Category.assoc, hv]
    rfl
  let k : K.left ⊗ B ⟶ V.left := VerticalPath.curry Z.hom Φk hΦk
  have hend : ∀ {X : SSet.{u}} (j : X ⟶ VerticalPath Z.hom),
      j ≫ VerticalPath.ends Z.hom = pullback.lift (SSet.ι₀ ≫ (j ▷ Δ[1]) ≫ VerticalPath.ev Z.hom)
        (SSet.ι₁ ≫ (j ▷ Δ[1]) ≫ VerticalPath.ev Z.hom) (by
          rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
            VerticalPath.ev_comp, whiskerRight_fst_assoc, SSet.ι₀_fst_assoc,
            SSet.ι₁_fst_assoc]) := fun j => by
    apply pullback.hom_ext
    · rw [Category.assoc, VerticalPath.ends_fst, VerticalPath.comp_source, pullback.lift_fst]
    · rw [Category.assoc, VerticalPath.ends_snd, VerticalPath.comp_target, pullback.lift_snd]
  have haV : a ≫ V.hom = fst _ _ ≫ K'.hom := by
    change a ≫ VerticalPath.proj Z.hom = _
    rw [← VerticalPath.source_comp, VerticalPath.comp_source_assoc]
    simp only [a, reassoc_of% (VerticalPath.whiskerRight_curry_ev Z.hom Φa hΦa)]
    rw [hΦa, SSet.ι₀_fst_assoc]
  have hkV : k ≫ V.hom = fst _ _ ≫ K.hom := by
    change k ≫ VerticalPath.proj Z.hom = _
    rw [← VerticalPath.source_comp, VerticalPath.comp_source_assoc]
    simp only [k, reassoc_of% (VerticalPath.whiskerRight_curry_ev Z.hom Φk hΦk)]
    rw [hΦk, SSet.ι₀_fst_assoc]
  have hwW : w₀ ≫ W.hom = fst _ _ ≫ K'.hom := by
    change w₀ ≫ pullback.fst _ _ ≫ _ = _
    rw [pullback.lift_fst_assoc, hp]
  -- compatibility on `K' ⊗ A`, on `K ⊗ B` and on `K ⊗ A`
  have hends : ∀ {X : SSet.{u}} (ψ : X ⊗ Δ[1] ⟶ Z.left) {t : X ⟶ C} (hψ : ψ ≫ Z.hom = fst _ _ ≫ t),
      VerticalPath.curry Z.hom ψ hψ ≫ VerticalPath.ends Z.hom =
        pullback.lift (SSet.ι₀ ≫ ψ) (SSet.ι₁ ≫ ψ) (by
          rw [Category.assoc, Category.assoc, hψ, SSet.ι₀_fst_assoc, SSet.ι₁_fst_assoc]) :=
    fun ψ t hψ => by
      rw [hend]
      apply pullback.hom_ext <;>
        simp only [pullback.lift_fst, pullback.lift_snd, VerticalPath.whiskerRight_curry_ev]
  have hA : a ≫ f.left = (K'.left ◁ i) ≫ w₀ := by
    refine (hends Φa hΦa).trans (pullback.hom_ext ?_ ?_)
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
      rfl
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
      rfl
  have hB : (g.left ▷ B) ≫ w₀ = k ≫ f.left := by
    refine (pullback.hom_ext ?_ ?_).trans (hends Φk hΦk).symm
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      refine (congrArg ((K.left ◁ Eventual.endIncl B 0 ≫ (_ ◁ e₁)) ≫ ·) huv).trans ?_
      rfl
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      refine (congrArg ((K.left ◁ Eventual.endIncl B 1 ≫ (_ ◁ e₁)) ≫ ·) huv).trans ?_
      rfl
  have hAB : (g.left ▷ (A : SSet.{u})) ≫ a = (K.left ◁ i) ≫ k := by
    apply VerticalPath.hom_ext
    rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, VerticalPath.whiskerRight_curry_ev,
      VerticalPath.whiskerRight_curry_ev]
    refine Eq.trans ?_ ((congrArg (((α_ _ _ _).hom ≫ (K.left ◁ e₂)) ≫ ·) huv).trans ?_) <;> rfl
  -- lift against the comparison of the paths
  have hG := rlp_pullback_lift_of_lifts (g := g) f (leftFibrations.leftFibrations_ends hZ)
    fun b => h b.left (Over.w b)
  have := hG i (MorphismProperty.monomorphisms.infer_property i)
  have sq : CommSq (mapOver.curry K'.hom V.hom a haV) i
      (pullback.lift (mapOver.postcomp K'.hom f.left (Over.w f)) (restr g V)
        (mapOver.postcomp_precomp g.left (Over.w g) f.left (Over.w f)))
      (pullback.lift (mapOver.curry K'.hom W.hom w₀ hwW) (mapOver.curry K.hom V.hom k hkV)
        (mapOver.hom_ext _ _ (by
          rw [MonoidalCategory.whiskerLeft_comp_assoc, mapOver.whiskerLeft_precomp_ev,
            whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev,
            MonoidalCategory.whiskerLeft_comp_assoc, mapOver.whiskerLeft_postcomp_ev,
            ← Category.assoc (K.left ◁ mapOver.curry _ _ _ hkV), mapOver.whiskerLeft_curry_ev]
          exact hB))) := ⟨pullback.hom_ext
    (by
      rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst]
      apply mapOver.hom_ext
      rw [MonoidalCategory.whiskerLeft_comp_assoc, mapOver.whiskerLeft_postcomp_ev,
        ← Category.assoc, mapOver.whiskerLeft_curry_ev, MonoidalCategory.whiskerLeft_comp_assoc,
        mapOver.whiskerLeft_curry_ev]
      exact hA)
    (by
      rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd]
      apply mapOver.hom_ext
      rw [MonoidalCategory.whiskerLeft_comp_assoc, mapOver.whiskerLeft_precomp_ev,
        whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev,
        MonoidalCategory.whiskerLeft_comp_assoc, mapOver.whiskerLeft_curry_ev]
      exact hAB)⟩
  let l : K'.left ⊗ B ⟶ VerticalPath Z.hom := (K'.left ◁ sq.lift) ≫ mapOver.ev K'.hom V.hom
  have hlf : l ≫ f.left = w₀ := by
    have e := congrArg (· ≫ pullback.fst _ _) sq.fac_right
    simp only [Category.assoc, pullback.lift_fst] at e
    rw [Category.assoc, ← mapOver.whiskerLeft_postcomp_ev K'.hom f.left (Over.w f),
      ← MonoidalCategory.whiskerLeft_comp_assoc, e, mapOver.whiskerLeft_curry_ev]
  have hlk : (g.left ▷ B) ≫ l = k := by
    have e := congrArg (· ≫ pullback.snd _ _) sq.fac_right
    simp only [Category.assoc, pullback.lift_snd] at e
    have e' := congrArg (fun x => (K.left ◁ x) ≫ mapOver.ev K.hom V.hom) e
    simp only [MonoidalCategory.whiskerLeft_comp_assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev] at e'
    exact e'
  have hla : (K'.left ◁ i) ≫ l = a := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, sq.fac_left, mapOver.whiskerLeft_curry_ev]
  let ψ : (K'.left ⊗ B) ⊗ Δ[1] ⟶ Z.left := (l ▷ Δ[1]) ≫ VerticalPath.ev Z.hom
  refine ⟨(α_ _ _ _).inv ≫ ψ, ?_, ?_, ?_⟩
  · have e : ψ ≫ Z.hom = fst _ _ ≫ fst _ _ ≫ K'.hom := by
      rw [Category.assoc, VerticalPath.ev_comp, whiskerRight_fst_assoc]
      refine congrArg (fst _ _ ≫ ·) ?_
      change ((K'.left ◁ sq.lift) ≫ mapOver.ev K'.hom V.hom) ≫ V.hom = _
      rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]
    rw [Category.assoc, e]
    rfl
  · refine ((SSet.Subcomplex.unionProd.isPushout A _).map (tensorLeft K'.left)).hom_ext ?_ ?_
    · change (K'.left ◁ e₁) ≫ _ ≫ (α_ _ _ _).inv ≫ ψ = (K'.left ◁ e₁) ≫ u
      rw [← cancel_epi (α_ K'.left B (∂Δ[1] : SSet.{u})).hom]
      apply Eventual.ends_hom_ext'
      intro ε
      have h₀ := congrArg (· ≫ pullback.fst _ _) hlf
      have h₁ := congrArg (· ≫ pullback.snd _ _) hlf
      change (l ≫ VerticalPath.ends _) ≫ _ = _ at h₀ h₁
      rw [Category.assoc, VerticalPath.ends_fst, VerticalPath.comp_source, pullback.lift_fst] at h₀
      rw [Category.assoc, VerticalPath.ends_snd, VerticalPath.comp_target, pullback.lift_snd] at h₁
      fin_cases ε
      · exact h₀
      · exact h₁
    · change (K'.left ◁ e₂) ≫ _ ≫ (α_ _ _ _).inv ≫ ψ = (K'.left ◁ e₂) ≫ u
      rw [← cancel_epi (α_ K'.left (A : SSet.{u}) Δ[1]).hom]
      have e := congrArg (fun x => (x ▷ Δ[1]) ≫ VerticalPath.ev Z.hom) hla
      simp only [comp_whiskerRight_assoc, a, VerticalPath.whiskerRight_curry_ev] at e
      exact e
  · rw [← cancel_epi (α_ K.left B Δ[1]).hom]
    have e := congrArg (fun x => (x ▷ Δ[1]) ≫ VerticalPath.ev Z.hom) hlk
    simp only [comp_whiskerRight_assoc, k, VerticalPath.whiskerRight_curry_ev] at e
    exact e

/-- Then restriction lifts against the boundaries of the interval and of the square. -/
theorem hasLiftingProperty_restr_boundary_of_ends (hZ : SSet.leftFibrations Z.hom)
    (h : ∀ b : K'.left ⟶ pullback Z.hom Z.hom, b ≫ pullback.fst Z.hom Z.hom ≫ Z.hom = K'.hom →
      Restricts (Over.homMk g.left rfl : Over.mk (g.left ≫ b) ⟶ Over.mk b)
        (Over.mk (VerticalPath.ends Z.hom))) :
    HasLiftingProperty (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (restr g Z) ∧
      HasLiftingProperty
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd ∂Δ[1]).ι (restr g Z) := by
  refine ⟨⟨fun {u v} sq => ?_⟩, hasLiftingProperty_restr_of_ends hZ h _⟩
  let P := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have := hasLiftingProperty_restr_of_ends hZ h (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  let φ : (P : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u}) := SSet.Subcomplex.lift (P.ι ≫ snd _ _) (by
    rintro n _ ⟨⟨⟨x, s⟩, hx⟩, rfl⟩
    exact ((SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hx).resolve_right fun h => h)
  have sq' : CommSq (φ ≫ u) P.ι (restr g Z) (snd _ _ ≫ v) := ⟨by
    rw [Category.assoc, sq.w]
    rfl⟩
  let t : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)
  refine ⟨⟨⟨t ≫ sq'.lift, ?_, ?_⟩⟩⟩
  · let t' : (∂Δ[1] : SSet.{u}) ⟶ (P : SSet.{u}) :=
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        SSet.Subcomplex.unionProd.ι₁ _ _
    have ht : t' ≫ P.ι = (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ t := rfl
    rw [← Category.assoc, ← ht, Category.assoc, sq'.fac_left]
    rfl
  · rw [Category.assoc, sq'.fac_right, lift_snd_assoc, Category.id_comp]

end InfinityCat.LeftLocalization

end
