import Canon.InfinityCat.GoodDeltaMonoidal
import Canon.Lemmas.FoundationalLemmas.GoodDelta.InterchangeLaw
import Canon.Lemmas.FoundationalLemmas.GoodDelta.RestrictedAxes
import Canon.Lemmas.FoundationalLemmas.GoodTypes.PreservationEquivalence
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.GoodMonoidalIso

/-!
# One good axis makes all axes good

The tensor products of an infinity-category with several compatible tensor products are all
equivalent, by the interchange law, so the monoidal infinity-category of one axis is good exactly
when that of any other is: the definition of a good `E_n`-monoidal infinity-category does not
depend on the tensor product that is kept.

## Main results

* `FoundationalLemmas.GoodDelta.isGoodMonoidal_of_other_axis`
* `FoundationalLemmas.GoodDelta.isGoodDeltaMonoidal_iff_one_axis`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat

namespace FoundationalLemmas.GoodDelta

/-- A functor of two variables that is read through an isomorphism preserves the colimits that
the functor preserves. -/
theorem preservesColimitsOfShape_conj {A B K : SSet.{u}} (φ : A ≅ B) {T : B ⊗ B ⟶ B}
    (h : PreservesColimitsOfShape K T) :
    PreservesColimitsOfShape K ((φ.hom ⊗ₘ φ.hom) ≫ T ≫ φ.inv) := fun c x hc => by
  have k := (h _ _ (hc.comp_iso (φ ⊗ᵢ φ))).comp_iso φ.symm
  rw [tensorIso_hom, Category.assoc, Category.assoc, Iso.symm_hom] at k
  exact k

/-- The inverse reading. -/
theorem preservesColimitsOfShape_of_conj {A B K : SSet.{u}} (φ : A ≅ B) {T : B ⊗ B ⟶ B}
    (h : PreservesColimitsOfShape K ((φ.hom ⊗ₘ φ.hom) ≫ T ≫ φ.inv)) :
    PreservesColimitsOfShape K T := by
  have k := preservesColimitsOfShape_conj φ.symm h
  simp only [Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id] at k
  rwa [tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp] at k

/-- A morphism between identified objects gives the same edge of the nerve of the opposite. -/
theorem mk₁_op_eqToHom {D : Type*} [Category D] {X X' Y Y' : D} (hX : X' = X) (hY : Y' = Y)
    (f : X' ⟶ Y') :
    (ComposableArrows.mk₁ (eqToHom hX.symm ≫ f ≫ eqToHom hY).op : ComposableArrows Dᵒᵖ 1) =
      ComposableArrows.mk₁ f.op := by
  subst hX hY
  simp

section Two

variable {V W W' : SSet.{u + 1}} {p : V ⟶ NDelta.{u + 1} 2} {q : W ⟶ NDelta.{u + 1} 1}
  {r : W' ⟶ NDelta.{u + 1} 1} {σ τ : Fin 1 ↪ Fin 2}

/-- A pullback along a functor of pairs has the product of the images of the cells, with a unit. -/
theorem exists_pairProduct (F : DeltaN.{u + 1} 1 ⥤ DeltaN.{u + 1} 2)
    (I₂ I₁ : Fin 2 → SimplexCategory) (h₂ : F.obj (DeltaN.of fun _ => ⦋2⦌) = DeltaN.of I₂)
    (h₁ : F.obj (DeltaN.of fun _ => ⦋1⦌) = DeltaN.of I₁) (hp : IsDeltaMonoidal 2 p)
    {t : W ⟶ V} (sq : IsPullback t q p (nerveMap F.op)) (hq : IsDeltaMonoidal 1 q) :
    ∃ (φ : (deltaUnderlying 1 q : SSet.{u + 1}) ≅ (fibre p (NDelta.pt I₁) : SSet.{u + 1}))
      (T : (fibre p (NDelta.pt I₁) : SSet.{u + 1}) ⊗ (fibre p (NDelta.pt I₁) : SSet.{u + 1}) ⟶
        (fibre p (NDelta.pt I₁) : SSet.{u + 1}))
      (e : (fibre p (NDelta.pt I₁) : SSet.{u + 1}) _⦋0⦌),
      IsMonoidalProduct q ((φ.hom ⊗ₘ φ.hom) ≫ T ≫ φ.inv) ∧ HasUnit T e ∧
        ∀ (c₀ c₁ d : DeltaN.of.{u + 1} I₁ ⟶ DeltaN.of I₂),
          c₀ = eqToHom h₁.symm ≫ F.map (fun _ => SimplexCategory.mkOfSucc (0 : Fin 2)) ≫
            eqToHom h₂ →
          c₁ = eqToHom h₁.symm ≫ F.map (fun _ => SimplexCategory.mkOfSucc (1 : Fin 2)) ≫
            eqToHom h₂ →
          d = eqToHom h₁.symm ≫ F.map (fun _ => SimplexCategory.δ (1 : Fin 3)) ≫ eqToHom h₂ →
          IsProductOf p (arrowEdge c₀) (arrowEdge c₁) (arrowEdge d) T := by
  have hv : ∀ (J : Fin 1 → SimplexCategory) (I : Fin 2 → SimplexCategory),
      F.obj (DeltaN.of J) = DeltaN.of I →
        (nerveMap F.op).app _ (NDelta.pt J) = NDelta.pt I := fun J I h => by
    unfold NDelta.pt
    erw [nerveMap_app_mk₀]
    exact congrArg (fun X => nerveEquiv.symm (op X)) h
  have he : ∀ (φ : DeltaN.of.{u + 1} (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of fun _ => ⦋2⦌),
      (arrowEdge (eqToHom h₁.symm ≫ F.map φ ≫ eqToHom h₂)).edge =
        (nerveMap F.op).app _ (arrowEdge φ).edge := fun φ => by
    refine Eq.trans ?_ (nerveMap_app_mk₁ F.op φ.op).symm
    exact mk₁_op_eqToHom h₁ h₂ (F.map φ)
  obtain ⟨φ, T, e, hT, hu, hprod⟩ := exists_axisProduct sq hp.isCoCartesianFibration hq
    (hv _ _ h₂) (hv _ _ h₁) _ _ _ (he fun _ => SimplexCategory.mkOfSucc (0 : Fin 2))
    (he fun _ => SimplexCategory.mkOfSucc (1 : Fin 2)) (he fun _ => SimplexCategory.δ (1 : Fin 3))
  exact ⟨φ, T, e, hT, hu, fun c₀ c₁ d e₀ e₁ ed => e₀ ▸ e₁ ▸ ed ▸ hprod⟩

/-- For the two axes of a `Δ²`-monoidal infinity-category the tensor products, read in one fibre,
are naturally equivalent. -/
theorem exists_equivalent_products (hp : IsDeltaMonoidal 2 p) (hσ : σ 0 = 0) (hτ : τ 0 = 1)
    (hq : IsDeltaRestriction σ p q) (hr : IsDeltaRestriction τ p r) :
    ∃ (A : SSet.{u + 1}) (_ : Quasicategory A) (φ : (deltaUnderlying 1 q : SSet.{u + 1}) ≅ A)
      (ψ : (deltaUnderlying 1 r : SSet.{u + 1}) ≅ A) (T T' : A ⊗ A ⟶ A),
      IsMonoidalProduct q ((φ.hom ⊗ₘ φ.hom) ≫ T ≫ φ.inv) ∧
        IsMonoidalProduct r ((ψ.hom ⊗ₘ ψ.hom) ≫ T' ≫ ψ.inv) ∧ AreNaturallyEquivalent T T' := by
  have hq' := isDeltaMonoidal_restriction hp hq
  have hr' := isDeltaMonoidal_restriction hp hr
  obtain ⟨t, sq⟩ := hq
  obtain ⟨t', sq'⟩ := hr
  simp only [NDelta.axes, ← leftAxis_eq.{u + 1} hσ] at sq
  simp only [NDelta.axes, ← rightAxis_eq.{u + 1} hτ] at sq'
  obtain ⟨φ, T, e, hT, hu, h₁⟩ := exists_pairProduct leftAxis.{u + 1} ![⦋2⦌, ⦋1⦌] ![⦋1⦌, ⦋1⦌]
    rfl rfl hp sq hq'
  obtain ⟨ψ, T', e', hT', hu', h₂⟩ := exists_pairProduct rightAxis.{u + 1} ![⦋1⦌, ⦋2⦌] ![⦋1⦌, ⦋1⦌]
    rfl rfl hp sq' hr'
  have := hp.isCoCartesianFibration.1
  refine ⟨_, inferInstance, φ, ψ, T, T', hT, hT',
    areNaturallyEquivalent_axisProducts hp (h₁ _ _ _ ?_ ?_ ?_) (h₂ _ _ _ ?_ ?_ ?_) hu hu'⟩ <;>
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Of two tensor products, equivalent when read in one fibre, one preserves the small sifted
colimits if the other does. -/
theorem isGoodMonoidal_of_products {A : SSet.{u + 1}} [Quasicategory A]
    (φ : (deltaUnderlying 1 q : SSet.{u + 1}) ≅ A) (ψ : (deltaUnderlying 1 r : SSet.{u + 1}) ≅ A)
    {T T' : A ⊗ A ⟶ A} (hT : IsMonoidalProduct q ((φ.hom ⊗ₘ φ.hom) ≫ T ≫ φ.inv))
    (hT' : IsMonoidalProduct r ((ψ.hom ⊗ₘ ψ.hom) ≫ T' ≫ ψ.inv))
    (e : AreNaturallyEquivalent T T') (hgood : IsGoodMonoidal q) : IsGoodMonoidal r :=
  GoodTypes.isGoodMonoidal_iff_exists_isMonoidalProduct.2
    ⟨hT'.1, fun K hK hs => ((hgood.2 K hK hs).1).of_iso (φ ≪≫ ψ.symm), _, hT', fun K hK hs =>
      preservesColimitsOfShape_conj ψ
        ((GoodTypes.preservesColimitsOfShape_iff_of_areNaturallyEquivalent e).1
          (preservesColimitsOfShape_of_conj φ ((hgood.2 K hK hs).2 _ hT)))⟩

end Two

variable {n : ℕ} {V W W' : SSet.{u + 1}} {p : V ⟶ NDelta.{u + 1} n} {q : W ⟶ NDelta.{u + 1} 1}
  {r : W' ⟶ NDelta.{u + 1} 1} {σ τ : Fin 1 ↪ Fin n}

/-- **The kept tensor product does not matter**: if the monoidal infinity-category of one axis
is good, that of every axis is. -/
theorem isGoodMonoidal_of_other_axis (hp : IsDeltaMonoidal n p) (hq : IsDeltaRestriction σ p q)
    (hr : IsDeltaRestriction τ p r) (hgood : IsGoodMonoidal q) : IsGoodMonoidal r := by
  by_cases h : σ 0 = τ 0
  · obtain rfl : σ = τ := Function.Embedding.ext fun i => by rwa [Subsingleton.elim i 0]
    obtain ⟨t, sq⟩ := hq
    obtain ⟨t', sq'⟩ := hr
    exact hgood.of_iso_over (sq.isoIsPullback _ _ sq') (sq.isoIsPullback_hom_snd _ _ sq')
  let ρ : Fin 2 ↪ Fin n := ⟨![σ 0, τ 0], fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩
  have hpull : IsDeltaRestriction ρ p (pullback.snd p (NDelta.axes.{u + 1} ρ)) :=
    ⟨pullback.fst _ _, IsPullback.of_hasPullback _ _⟩
  have hp' := isDeltaMonoidal_restriction hp hpull
  let s := pullback.snd p (NDelta.axes.{u + 1} ρ)
  let a : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun i j _ => Subsingleton.elim i j⟩
  let b : Fin 1 ↪ Fin 2 := ⟨fun _ => 1, fun i j _ => Subsingleton.elim i j⟩
  have ha : IsDeltaRestriction a s (pullback.snd s (NDelta.axes.{u + 1} a)) :=
    ⟨pullback.fst _ _, IsPullback.of_hasPullback _ _⟩
  have hb : IsDeltaRestriction b s (pullback.snd s (NDelta.axes.{u + 1} b)) :=
    ⟨pullback.fst _ _, IsPullback.of_hasPullback _ _⟩
  obtain ⟨A, hA, φ, ψ, T, T', hT, hT', e⟩ :=
    exists_equivalent_products hp' rfl rfl ha hb
  obtain ⟨ta, sa⟩ := hq
  obtain ⟨ta', sa'⟩ : IsDeltaRestriction σ p (pullback.snd s (NDelta.axes.{u + 1} a)) := by
    have := isDeltaRestriction_comp hpull ha
    rwa [show a.trans ρ = σ from Function.Embedding.ext fun i => by
      rw [Subsingleton.elim i 0]; rfl] at this
  obtain ⟨tb, sb⟩ := hr
  obtain ⟨tb', sb'⟩ : IsDeltaRestriction τ p (pullback.snd s (NDelta.axes.{u + 1} b)) := by
    have := isDeltaRestriction_comp hpull hb
    rwa [show b.trans ρ = τ from Function.Embedding.ext fun i => by
      rw [Subsingleton.elim i 0]; rfl] at this
  exact (isGoodMonoidal_of_products φ ψ hT hT' e
    (hgood.of_iso_over (sa.isoIsPullback _ _ sa') (sa.isoIsPullback_hom_snd _ _ sa'))).of_iso_over
    (sb'.isoIsPullback _ _ sb) (sb'.isoIsPullback_hom_snd _ _ sb)

/-- An infinity-category with `n > 0` compatible tensor products is good exactly when it stays
good on keeping one chosen tensor product. -/
theorem isGoodDeltaMonoidal_iff_one_axis (hn : 0 < n) (hq : IsDeltaRestriction σ p q) :
    IsGoodDeltaMonoidal n p ↔ IsDeltaMonoidal n p ∧ IsGoodMonoidal q :=
  ⟨fun h => ⟨h.1, h.2.1 σ W q hq⟩, fun h => ⟨h.1, fun _ _ _ hr =>
    isGoodMonoidal_of_other_axis h.1 hq hr h.2, fun h0 => absurd h0 hn.ne'⟩⟩

end FoundationalLemmas.GoodDelta
