import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsMap
import Canon.Lemmas.InfinityCat.ReflectiveRestriction

/-!
# Sections of a left fibration over a reflective part of the base

Let `A` be a simplicial subset of a quasicategory `S` with a deformation `H` of `S` into `A`,
stationary on `A`, whose end inverts every track. If transport of a left fibration `p` over `S`
along every track is a weak equivalence, then restriction of its sections to `A` is one: `p` is
then the base change of its part over `A`, so its sections are maps from that part, as for the
right Kan extension from a reflective subcategory.

Applied to the arrows between two coCartesian sections this says that restriction to `A` is
bijective on morphisms into a section that is extended from `A`.

## Main results

* `InfinityCat.LeftLocalization.isWeakEquivalence_restrict_of_transport`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

noncomputable section

namespace InfinityCat.LeftLocalization

open SSet

variable {S : SSet.{u}} [Quasicategory S] (A : S.Subcomplex) (r : S ⟶ (A : SSet.{u}))
  (H : Δ[1] ⊗ S ⟶ S)
  (h₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H = 𝟙 _)
  (h₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H = r ≫ A.ι)
  (hA : Δ[1] ◁ A.ι ≫ H = snd _ _ ≫ A.ι)
  (hinv : ∀ s : S _⦋0⦌, S.IsInvertibleEdge
    (yonedaEquiv (lift (𝟙 Δ[1]) (const s) ≫ H ≫ r ≫ A.ι)))

include h₀ h₁ hA hinv in
/-- **Restriction of sections to a reflective part of the base** is a weak equivalence for a left
fibration whose transports along the tracks of the reflection are. -/
theorem isWeakEquivalence_restrict_of_transport {P : SSet.{u}} (p : P ⟶ S)
    (hp : leftFibrations p)
    (htr : ∀ s : S _⦋0⦌, HigherCat.IsWeakEquivalence
      (mapOver.precomp (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
        (rfl : _ ≫ (lift (𝟙 Δ[1]) (const s) ≫ H) = _) p)) :
    HigherCat.IsWeakEquivalence (mapOver.restrict A.ι p) := by
  let W₀ := A.preimage p
  obtain ⟨L, hLq, hLu, hL₀⟩ := hp.exists_homotopy_lift W₀.ι
    ((β_ P Δ[1]).hom ≫ Δ[1] ◁ p ≫ H) (fst _ _ ≫ W₀.ι) (𝟙 P)
    (by
      rw [Category.assoc, ← Subcomplex.fromPreimage_ι A p,
        BraidedCategory.braiding_naturality_left_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← Subcomplex.fromPreimage_ι A p, MonoidalCategory.whiskerLeft_comp_assoc, hA,
        whiskerLeft_snd_assoc, braiding_hom_snd_assoc])
    (by
      have e : (ι₀ : P ⟶ P ⊗ Δ[1]) ≫ (β_ P Δ[1]).hom ≫ Δ[1] ◁ p =
          p ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 S) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp
      rw [Category.id_comp, reassoc_of% e, h₀, Category.comp_id])
    (by rw [Category.comp_id, ι₀_fst_assoc])
  let K : Δ[1] ⊗ P ⟶ P := (β_ Δ[1] P).hom ≫ L
  have hK : K ≫ p = Δ[1] ◁ p ≫ H := by
    rw [Category.assoc, hLq, SymmetricCategory.symmetry_assoc]
  have hK₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 P) ≫ K = 𝟙 P := by
    refine Eq.trans ?_ hL₀
    rw [← Category.assoc]
    congr 1
  let k₁ := lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 P) ≫ K
  have hk₁p : k₁ ≫ p = p ≫ r ≫ A.ι := by
    rw [Category.assoc, hK, lift_whiskerLeft_assoc, Category.id_comp, ← h₁, ← Category.assoc p,
      comp_lift, comp_const, Category.comp_id]
  have hk₁A : W₀.ι ≫ k₁ = W₀.ι := by
    have e : W₀.ι ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 P) =
        lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (W₀ : SSet.{u})) ≫ Δ[1] ◁ W₀.ι := by
      rw [comp_lift, lift_whiskerLeft, comp_const, Category.comp_id, Category.id_comp]
    rw [reassoc_of% e, BraidedCategory.braiding_naturality_right_assoc, hLu,
      braiding_hom_fst_assoc, lift_snd_assoc, Category.id_comp]
  let π := pullback.snd p (r ≫ A.ι)
  have hπ : leftFibrations π :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _) hp
  let θ : P ⟶ pullback p (r ≫ A.ι) := pullback.lift k₁ p hk₁p
  have hθ : θ ≫ π = p := pullback.lift_snd _ _ _
  have hθfib : ∀ s : S _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map p (const (X := Δ[0]) s) π (const s) θ (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hθ.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
    intro s
    let τ : Δ[1] ⟶ S := lift (𝟙 Δ[1]) (const s) ≫ H
    let t : S _⦋0⦌ := (r ≫ A.ι).app _ s
    let o : Fin 2 → ((Δ[0] : SSet.{u}) ⟶ Δ[1]) := fun i => const (stdSimplex.obj₀Equiv.symm i)
    have ho : ∀ i : Fin 2, o i ≫ lift (𝟙 Δ[1]) (const s) =
        const s ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 S) := fun i => by
      simp only [o, comp_lift, comp_const, Category.comp_id]
    have hτ₀ : o 0 ≫ τ = const s := by
      rw [← Category.assoc, ho, Category.assoc, h₀, Category.comp_id]
    have hτ₁ : o 1 ≫ τ = const t := by
      rw [← Category.assoc, ho, Category.assoc, h₁, const_comp]
    let X := pullback p (const (X := Δ[0]) s)
    let σ : X ⟶ mapOver τ p := mapOver.curry τ p (Δ[1] ◁ pullback.fst _ _ ≫ K) (by
      have e : Δ[1] ◁ (pullback.fst p (const (X := Δ[0]) s)) ≫ Δ[1] ◁ p =
          fst _ _ ≫ lift (𝟙 Δ[1]) (const s) := by
        rw [← MonoidalCategory.whiskerLeft_comp, pullback.condition, comp_const]
        ext <;> simp
      rw [Category.assoc, hK, reassoc_of% e])
    have hσ : ∀ i : Fin 2, Δ[0] ◁ σ ≫ o i ▷ _ ≫ mapOver.ev τ p =
        snd _ _ ≫ pullback.fst _ _ ≫
          lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 P) ≫ K := fun i => by
      rw [whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, ← whisker_exchange_assoc]
      simp only [← Category.assoc]
      refine congrArg (· ≫ K) ?_
      ext <;> simp [o, X, comp_const]
    have hstart : σ ≫ mapOver.precomp (o 0) hτ₀ p ≫ (mapOver.pointIso p s).hom = 𝟙 X := by
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      simp only [mapOver.pointIso, Category.assoc, Category.id_comp, pullback.lift_fst]
      rw [comp_lift_assoc, comp_lift_assoc]
      have e : lift (σ ≫ mapOver.precomp (o 0) hτ₀ p ≫ stdSimplex.isTerminalObj₀.from _)
          (σ ≫ mapOver.precomp (o 0) hτ₀ p ≫ 𝟙 _) =
          lift (stdSimplex.isTerminalObj₀.from X) (𝟙 X) ≫ Δ[0] ◁ σ ≫
            Δ[0] ◁ mapOver.precomp (o 0) hτ₀ p := by
        refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
        simp
      simp only [Category.comp_id] at e ⊢
      rw [reassoc_of% e, mapOver.whiskerLeft_precomp_ev, hσ 0, hK₀, Category.comp_id,
        lift_snd_assoc, Category.id_comp]
    have hw₀ : HigherCat.IsWeakEquivalence (mapOver.precomp (o 0) hτ₀ p) :=
      have : Mono (o 0) := stdSimplex.isTerminalObj₀.mono_from _
      hp.isWeakEquivalence_precomp (o 0) (leftAnodyne_vertexZero 1) hτ₀
    have hσw : HigherCat.IsWeakEquivalence σ := by
      refine (hw₀.comp (HigherCat.isWeakEquivalence_of_isIso
        (mapOver.pointIso p s).hom)).of_comp_right ?_
      rw [hstart]
      exact HigherCat.isWeakEquivalence_of_isIso _
    have hw₁ : HigherCat.IsWeakEquivalence (mapOver.precomp (o 1) hτ₁ p) := by
      suffices ∀ {c : Δ[0] ⟶ S} (e : o 1 ≫ τ = c),
          HigherCat.IsWeakEquivalence (mapOver.precomp (o 1) e p) from this hτ₁
      rintro _ rfl
      exact htr s
    have hst : const (X := Δ[0]) s ≫ r ≫ A.ι = const t := const_comp _ _
    let j : pullback π (const (X := Δ[0]) s) ≅ pullback p (const (X := Δ[0]) t) :=
      pullbackLeftPullbackSndIso p (r ≫ A.ι) _ ≪≫ pullback.congrHom rfl hst
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (HigherCat.isWeakEquivalence_of_isIso j.hom) ?_
    convert hσw.comp (hw₁.comp (HigherCat.isWeakEquivalence_of_isIso (mapOver.pointIso p t).hom))
      using 1
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [mapOver.pointIso, Category.assoc, pullback.lift_fst, j, Iso.trans_hom,
      pullback.congrHom_hom, pullbackLeftPullbackSndIso_hom_fst, Category.comp_id]
    rw [comp_lift_assoc, comp_lift_assoc]
    have e : lift (σ ≫ mapOver.precomp (o 1) hτ₁ p ≫ stdSimplex.isTerminalObj₀.from _)
        (σ ≫ mapOver.precomp (o 1) hτ₁ p ≫ 𝟙 _) =
        lift (stdSimplex.isTerminalObj₀.from X) (𝟙 X) ≫ Δ[0] ◁ σ ≫
          Δ[0] ◁ mapOver.precomp (o 1) hτ₁ p := by
      refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      simp
    simp only [Category.comp_id] at e ⊢
    rw [reassoc_of% e, mapOver.whiskerLeft_precomp_ev, hσ 1, lift_snd_assoc]
    simp only [Category.id_comp, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, θ, π, k₁]
  have hθ' := mapOver.isWeakEquivalence_postcomp_of_fibrewise (𝟙 S) hp hπ θ hθ fun s =>
    hθfib ((𝟙 S : S ⟶ S).app _ s)
  let e := mapOverIsoOfIsPullback (IsPullback.of_hasPullback p (r ≫ A.ι)) (𝟙 S)
  have hj : A.ι ≫ 𝟙 S ≫ r ≫ A.ι = A.ι := by
    rw [Category.id_comp, ← Category.assoc]
    refine (congrArg (· ≫ A.ι) ?_).trans (Category.id_comp _)
    rw [← cancel_mono A.ι, Category.assoc, ← h₁, Category.id_comp]
    have e' : A.ι ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 S) =
        lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (A : SSet.{u})) ≫ Δ[1] ◁ A.ι := by
      rw [comp_lift, lift_whiskerLeft, comp_const, Category.comp_id, Category.id_comp]
    rw [reassoc_of% e', hA, lift_snd_assoc, Category.id_comp]
  have hres : HigherCat.IsWeakEquivalence (mapOver.precomp A.ι hj p) := by
    refine CobordismLow.isWeakEquivalence_of_rlp fun {X Y} i hi => ?_
    suffices ∀ {c : (A : SSet.{u}) ⟶ S} (e : A.ι ≫ 𝟙 S ≫ r ≫ A.ι = c),
        HasLiftingProperty i (mapOver.precomp A.ι e p) from this hj
    rintro _ rfl
    exact restricts_of_deformation (Y := Over.mk (𝟙 S ≫ r ≫ A.ι)) A r H h₀ h₁ hA
      (fun y => by simpa only [Over.mk_hom, Category.id_comp] using hinv y) (V := Over.mk p) hp _
      (MorphismProperty.monomorphisms.infer_property _)
  have hM : HigherCat.IsWeakEquivalence
      (mapOver.postcomp (𝟙 S) θ hθ ≫ e.hom ≫ mapOver.precomp A.ι hj p) :=
    hθ'.comp ((HigherCat.isWeakEquivalence_of_isIso e.hom).comp hres)
  convert hM using 1
  refine mapOver.hom_ext _ _ ?_
  let x : (A : SSet.{u}) ⊗ mapOver (𝟙 S) p ⟶ P := A.ι ▷ _ ≫ mapOver.ev (𝟙 S) p
  have hx : Subcomplex.range x ≤ W₀ := by
    rintro m _ ⟨w, rfl⟩
    change p.app m (x.app m w) ∈ A.obj m
    have hxp : x ≫ p = fst _ _ ≫ A.ι := by
      rw [Category.assoc, mapOver.ev_comp, Category.comp_id, whiskerRight_fst]
    rw [← NatTrans.comp_app_apply, hxp]
    exact w.1.2
  simp only [e, mapOverIsoOfIsPullback, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev,
    mapOver.whiskerLeft_restrict_ev]
  rw [reassoc_of% mapOver.whiskerLeft_postcomp_ev, pullback.lift_fst, ← Category.assoc]
  change x = x ≫ k₁
  rw [← Subcomplex.lift_ι x hx, Category.assoc, hk₁A]

end InfinityCat.LeftLocalization
