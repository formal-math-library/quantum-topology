import Canon.Lemmas.InfinityCat.ArrowLifting
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.LinearTransform.Spans
import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport

/-!
# Spans of coCartesian edges are determined by their ends

Let `p` be a coCartesian fibration over an infinity-category `S`, and let `u, v : T ⟶ S^Δ[1]` be
two families of edges of `S` with the same starts.  A span over `(u, v)` is a pair of coCartesian
edges over them with a common start.  If at each vertex of `T` the functors associated to the two
edges make the fibre over the common start equivalent to the product of the fibres over the ends,
then a span is determined by its ends: the spans are trivially fibred over the pairs of ends.

## Main definitions

* `FurtherTheory.IntegralTransform.SplitsStarts p u v t`: the fibre over the common start of the
  two edges at `t` is equivalent to the product of the fibres over their ends.

## Main results

* `FurtherTheory.IntegralTransform.exists_lift_ends`: an invertible edge between pairs of ends
  lifts to an edge between spans.
* `FurtherTheory.IntegralTransform.trivialFibrations_toEnds`: the spans are trivially fibred over
  the pairs of their ends.
* `FurtherTheory.IntegralTransform.exists_span_extension`: so spans extend with given ends.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat
open MonoidalClosed (curry uncurry curry_uncurry uncurry_curry curry_natural_left
  curry_natural_right uncurry_natural_left uncurry_natural_right uncurry_injective)

namespace FurtherTheory.IntegralTransform

variable {X S T : SSet.{u}} {p : X ⟶ S}

/-- An arrow moves along edges out of its ends, an invertible one out of its start, over an edge of
arrows of the base. -/
theorem exists_moved_arrow [InnerFibration p] [Quasicategory S]
    {a : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌} (H : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj S)
    (ω ε : Δ[1] ⟶ X)
    (hH : H.app _ (stdSimplex.obj₀Equiv.symm 0) = ((ihom (Δ[1] : SSet.{u})).map p).app _ a)
    (hω₀ : ω.app _ (stdSimplex.obj₀Equiv.symm 0) = (arrowEnd X 0).app _ a)
    (hε₀ : ε.app _ (stdSimplex.obj₀Equiv.symm 0) = (arrowEnd X 1).app _ a)
    (hω : ω ≫ p = H ≫ arrowEnd S 0) (hε : ε ≫ p = H ≫ arrowEnd S 1)
    (hinv : X.IsInvertibleEdge (SSet.yonedaEquiv ω)) :
    ∃ σ : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      σ.app _ (stdSimplex.obj₀Equiv.symm 0) = a ∧ σ ≫ (ihom (Δ[1] : SSet.{u})).map p = H ∧
        σ ≫ arrowEnd X 0 = ω ∧ σ ≫ arrowEnd X 1 = ε := by
  let v : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun i => stdSimplex.obj₀Equiv.symm i
  let sw : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] := lift (snd _ _) (fst _ _)
  have hsw₁ : ∀ i, lift (SSet.const (v i)) (𝟙 Δ[1]) ≫ sw = lift (𝟙 _) (SSet.const (v i)) :=
    fun i => by rw [comp_lift, lift_fst, lift_snd]
  have hsw₂ : ∀ i, lift (𝟙 Δ[1]) (SSet.const (v i)) ≫ sw = lift (SSet.const (v i)) (𝟙 _) :=
    fun i => by rw [comp_lift, lift_fst, lift_snd]
  have hsw : sw ≫ sw = 𝟙 _ := by rw [comp_lift, lift_fst, lift_snd, lift_fst_snd]
  let α : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm (ihomEdge a)
  obtain ⟨l, hlp, hl₀, hlω, hlε⟩ := exists_lift_arrow_square (q := p) α (sw ≫ uncurry H) ω ε
    (by
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← Category.assoc, hsw₁, ← ihomEdge_app,
        hH, ihomEdge_ihomMap])
    (by rw [hω₀, yonedaEquiv_symm_app_zero, ihomEdge_δ_one_eq]; rfl)
    (by rw [hε₀, yonedaEquiv_symm_app_one, ihomEdge_δ_zero_eq]; rfl)
    (by rw [← Category.assoc, hsw₂, InfinityCat.lift_const_uncurry, hω])
    (by rw [← Category.assoc, hsw₂, InfinityCat.lift_const_uncurry, hε]) hinv
  refine ⟨curry (sw ≫ l), ihomEdge_injective ?_, ?_, ?_, ?_⟩
  · rw [ihomEdge_app, uncurry_curry, ← Category.assoc, hsw₂, hl₀, Equiv.apply_symm_apply]
  · rw [← curry_natural_right, Category.assoc, hlp, ← Category.assoc, hsw, Category.id_comp,
      curry_uncurry]
  · rw [curry_arrowEnd, ← Category.assoc, hsw₁, hlω]
  · rw [curry_arrowEnd, ← Category.assoc, hsw₁, hlε]

/-- A family of arrows over an edge has coCartesian values if its first value and the edges of its
ends are coCartesian. -/
theorem isCoCartesianEdge_values [Quasicategory S] (hp : InnerFibration p)
    {σ : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X}
    (h₀ : IsCoCartesianEdge p (ihomEdge (σ.app _ (stdSimplex.obj₀Equiv.symm 0))))
    (h : ∀ i, IsCoCartesianEdge p (SSet.yonedaEquiv (σ ≫ arrowEnd X i)))
    (z : (Δ[1] : SSet.{u}) _⦋0⦌) : IsCoCartesianEdge p (ihomEdge (σ.app _ z)) := by
  let sw : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] := lift (snd _ _) (fst _ _)
  have hsw₁ : ∀ i : Fin 2, lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ sw =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) :=
    fun i => by rw [comp_lift, lift_fst, lift_snd]
  have hsw₂ : ∀ i : Fin 2, lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ sw =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) :=
    fun i => by rw [comp_lift, lift_fst, lift_snd]
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
  match i with
  | 0 => exact h₀
  | 1 =>
    rw [ihomEdge_app, ← hsw₁, Category.assoc]
    refine isCoCartesianEdge_square hp _ ?_ ?_ ?_
    · rw [← Category.assoc, hsw₁, ← ihomEdge_app]
      exact h₀
    · rw [← Category.assoc, hsw₂, InfinityCat.lift_const_uncurry]
      exact h 0
    · rw [← Category.assoc, hsw₂, InfinityCat.lift_const_uncurry]
      exact h 1

open edgeSpans

variable {u v : T ⟶ (ihom (Δ[1] : SSet.{u})).obj S}

/-- An invertible edge between pairs of ends lifts to an edge of spans. -/
theorem exists_lift_ends [Quasicategory S] (h : u ≫ arrowEnd S 0 = v ≫ arrowEnd S 0)
    (hp : IsCoCartesianFibration p) (x : (edgeSpans p u v) _⦋0⦌) (e : (spanEnds p u v) _⦋1⦌)
    (he : (spanEnds p u v).δ 1 e = (toEnds p u v).app _ x)
    (hi : (spanEnds p u v).IsInvertibleEdge e) :
    ∃ e' : (edgeSpans p u v) _⦋1⦌, (edgeSpans p u v).δ 1 e' = x ∧ (toEnds p u v).app _ e' = e := by
  have := hp.1
  let b : spanEnds p u v ⟶ T := pullback.snd _ _
  let τ : Δ[1] ⟶ T := SSet.yonedaEquiv.symm (b.app _ e)
  have hτ : τ.app _ (stdSimplex.obj₀Equiv.symm 0) = (base p u v).app _ x := by
    rw [yonedaEquiv_symm_app_zero, ← δ_naturality_apply, he, ← NatTrans.comp_app_apply,
      toEnds_base]
  have hτe : τ = SSet.yonedaEquiv.symm e ≫ b := (SSet.yonedaEquiv_symm_comp _ _).symm
  -- the edge between the starts
  obtain ⟨w, hw₁, hw₂, hwc⟩ := hp.2 ((left p u v ≫ arrowEnd X 0).app _ x)
    ((b ≫ u ≫ arrowEnd S 0).app _ e) (by
      rw [← δ_naturality_apply, he, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
      refine congrArg (fun φ : edgeSpans p u v ⟶ S => φ.app _ x) ?_
      rw [toEnds_base_assoc, Category.assoc, ← map_arrowEnd, left_map_assoc])
  have hwi : X.IsInvertibleEdge w :=
    IsCoCartesianEdge.isInvertibleEdge_of_base hp.1 (Edge.mk' w) hwc
      (hw₂ ▸ LocalizationExistence.isInvertibleEdge_app _ hi)
  -- the two sides
  have hside : ∀ (k : edgeSpans p u v ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
      (g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj S) (q : spanEnds p u v ⟶ X),
      k ≫ (ihom (Δ[1] : SSet.{u})).map p = base p u v ≫ g →
      k ≫ arrowEnd X 0 = left p u v ≫ arrowEnd X 0 → toEnds p u v ≫ q = k ≫ arrowEnd X 1 →
      g ≫ arrowEnd S 0 = u ≫ arrowEnd S 0 → q ≫ p = b ≫ g ≫ arrowEnd S 1 →
      (∀ z, IsCoCartesianEdge p (ihomEdge (k.app _ z))) →
      ∃ σ : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
        σ.app _ (stdSimplex.obj₀Equiv.symm 0) = k.app _ x ∧
        σ ≫ (ihom (Δ[1] : SSet.{u})).map p = τ ≫ g ∧
        σ ≫ arrowEnd X 0 = SSet.yonedaEquiv.symm w ∧
        σ ≫ arrowEnd X 1 = SSet.yonedaEquiv.symm (q.app _ e) ∧
        ∀ z, IsCoCartesianEdge p (ihomEdge (σ.app _ z)) := by
    intro k g q hkp hk₀ hk₁ hg hq hkc
    obtain ⟨σ, hσ, hσp, hσ₀, hσ₁⟩ := exists_moved_arrow (a := k.app _ x) (τ ≫ g)
      (SSet.yonedaEquiv.symm w) (SSet.yonedaEquiv.symm (q.app _ e))
      (by
        rw [NatTrans.comp_app_apply, hτ, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
          hkp])
      (by rw [yonedaEquiv_symm_app_zero, hw₁, ← hk₀, NatTrans.comp_app_apply])
      (by
        rw [yonedaEquiv_symm_app_zero, ← δ_naturality_apply, he, ← NatTrans.comp_app_apply, hk₁,
          NatTrans.comp_app_apply])
      (by
        rw [SSet.yonedaEquiv_symm_comp, hw₂, Category.assoc, hg, hτe, Category.assoc,
          SSet.yonedaEquiv_symm_comp])
      (by
        rw [SSet.yonedaEquiv_symm_comp, ← NatTrans.comp_app_apply, hq, Category.assoc, hτe,
          Category.assoc, SSet.yonedaEquiv_symm_comp])
      (by rwa [Equiv.apply_symm_apply])
    refine ⟨σ, hσ, hσp, hσ₀, hσ₁, isCoCartesianEdge_values hp.1 (hσ ▸ hkc x) fun i => ?_⟩
    match i with
    | 0 => rw [hσ₀, Equiv.apply_symm_apply]; exact hwc
    | 1 =>
      rw [hσ₁, Equiv.apply_symm_apply]
      exact isCoCartesianEdge_of_isInvertibleEdge hp.1 (Edge.mk' _)
        (LocalizationExistence.isInvertibleEdge_app q hi)
  have hcond := pullback.condition (f := p ⊗ₘ p)
    (g := CartesianMonoidalCategory.lift (u ≫ arrowEnd S 1) (v ≫ arrowEnd S 1))
  obtain ⟨l, hl, hlp, hl₀, hl₁, hlc⟩ := hside (left p u v) u (pullback.fst _ _ ≫ fst X X)
    (left_map p u v) rfl (toEnds_left p u v) rfl
    (by rw [Category.assoc, ← tensorHom_fst p p, reassoc_of% hcond, lift_fst])
    (isCoCartesianEdge_left p u v)
  obtain ⟨r, hr, hrp, hr₀, hr₁, hrc⟩ := hside (right p u v) v (pullback.fst _ _ ≫ snd X X)
    (right_map p u v) (left_start p u v).symm (toEnds_right p u v) h.symm
    (by rw [Category.assoc, ← tensorHom_snd p p, reassoc_of% hcond, lift_snd])
    (isCoCartesianEdge_right p u v)
  obtain ⟨σ, hσl, hσr, hσb⟩ := exists_lift p u v τ l r hlp hrp (hl₀.trans hr₀.symm) hlc hrc
  have hpt : ∀ {Z : SSet.{u}} (q : edgeSpans p u v ⟶ Z) (ρ : Δ[1] ⟶ Z), σ ≫ q = ρ →
      ρ.app _ (stdSimplex.obj₀Equiv.symm 0) = q.app _ x →
      q.app _ (σ.app _ (stdSimplex.obj₀Equiv.symm 0)) = q.app _ x := fun q ρ h₁ h₂ => by
    rw [← NatTrans.comp_app_apply, h₁, h₂]
  refine ⟨SSet.yonedaEquiv σ, ?_, ?_⟩
  · rw [← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
    refine SSet.yonedaEquiv.symm.injective (hom_ext p u v ?_ ?_ ?_) <;>
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    · rw [hpt _ _ hσl hl]
    · rw [hpt _ _ hσr hr]
    · rw [hpt _ _ hσb hτ]
  · rw [← SSet.yonedaEquiv_comp]
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [Equiv.symm_apply_apply]
    refine pullback.hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
    · rw [Category.assoc, Category.assoc, toEnds_left, reassoc_of% hσl, hl₁, Category.assoc,
        SSet.yonedaEquiv_symm_comp]
    · rw [Category.assoc, Category.assoc, toEnds_right, reassoc_of% hσr, hr₁, Category.assoc,
        SSet.yonedaEquiv_symm_comp]
    · rw [Category.assoc, toEnds_base, hσb, SSet.yonedaEquiv_symm_comp]

/-- The pairs of ends over one value of the families are the pairs of objects of two fibres. -/
theorem isEquivalence_endsFibre [InnerFibration p] (t : T _⦋0⦌)
    {Φ : (fibre (pullback.snd _ _ : spanEnds p u v ⟶ T) t : SSet.{u}) ⟶
      (fibre p ((u ≫ arrowEnd S 1).app _ t) : SSet.{u}) ⊗ fibre p ((v ≫ arrowEnd S 1).app _ t)}
    (h₁ : Φ ≫ fst _ _ ≫ (fibre p _).ι = (fibre _ t).ι ≫ pullback.fst _ _ ≫ fst X X)
    (h₂ : Φ ≫ snd _ _ ≫ (fibre p _).ι = (fibre _ t).ι ≫ pullback.fst _ _ ≫ snd X X) :
    InfinityCat.IsEquivalence Φ := by
  let A : SSet.{u} := fibre p ((u ≫ arrowEnd S 1).app _ t)
  let B : SSet.{u} := fibre p ((v ≫ arrowEnd S 1).app _ t)
  have := quasicategory_fibre p ((u ≫ arrowEnd S 1).app _ t)
  have := quasicategory_fibre p ((v ≫ arrowEnd S 1).app _ t)
  let Ψ₀ : A ⊗ B ⟶ spanEnds p u v := pullback.lift ((fibre p _).ι ⊗ₘ (fibre p _).ι) (SSet.const t)
    (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, tensorHom_fst, tensorHom_fst_assoc, fibre_ι_comp,
          lift_fst, comp_const, SSet.const_comp]
      · rw [Category.assoc, Category.assoc, tensorHom_snd, tensorHom_snd_assoc, fibre_ι_comp,
          lift_snd, comp_const, SSet.const_comp])
  let Ψ : A ⊗ B ⟶ (fibre (pullback.snd _ _ : spanEnds p u v ⟶ T) t : SSet.{u}) :=
    Subcomplex.lift Ψ₀ (range_le_fibre _ _ _ (pullback.lift_snd _ _ _))
  have hΨ : Ψ ≫ (fibre _ t).ι = Ψ₀ := Subcomplex.lift_ι _ _
  have hΦΨ : Φ ≫ Ψ = 𝟙 _ := by
    rw [← cancel_mono (fibre _ t).ι, Category.assoc, hΨ, Category.id_comp]
    refine pullback.hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, tensorHom_fst, h₁,
        Category.assoc]
    · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, tensorHom_snd, h₂,
        Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, comp_const, fibre_ι_comp]
  have hΨΦ : Ψ ≫ Φ = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [← cancel_mono (fibre p _).ι, Category.assoc, Category.assoc, h₁, reassoc_of% hΨ,
        pullback.lift_fst_assoc, tensorHom_fst, Category.id_comp]
    · rw [← cancel_mono (fibre p _).ι, Category.assoc, Category.assoc, h₂, reassoc_of% hΨ,
        pullback.lift_fst_assoc, tensorHom_snd, Category.id_comp]
  have : IsIso Φ := ⟨Ψ, hΦΨ, hΨΦ⟩
  have := quasicategory_tensorObj A B
  have : Quasicategory (fibre (pullback.snd _ _ : spanEnds p u v ⟶ T) t : SSet.{u}) :=
    quasicategory_of_iso (asIso Φ).symm
  exact isEquivalence_of_isIso_map Φ

/-- The functors associated to the values of two families of edges with the same starts split the
fibre over the common start. -/
def SplitsStarts (p : X ⟶ S) (u v : T ⟶ (ihom (Δ[1] : SSet.{u})).obj S) (t : T _⦋0⦌) : Prop :=
  ∃ (s : S _⦋0⦌) (e : Edge s ((u ≫ arrowEnd S 1).app _ t))
    (e' : Edge s ((v ≫ arrowEnd S 1).app _ t))
    (F : (fibre p s : SSet.{u}) ⟶ fibre p ((u ≫ arrowEnd S 1).app _ t))
    (G : (fibre p s : SSet.{u}) ⟶ fibre p ((v ≫ arrowEnd S 1).app _ t)),
    e.edge = ihomEdge (u.app _ t) ∧ e'.edge = ihomEdge (v.app _ t) ∧
      IsAssociatedFunctor p e F ∧ IsAssociatedFunctor p e' G ∧ InfinityCat.IsEquivalence (lift F G)

/-- If the associated functors split the fibre over the start, the spans over a value of the
families are equivalent to the pairs of their ends. -/
theorem isEquivalence_fibreMap_toEnds [Quasicategory S] [Quasicategory T]
    (h : u ≫ arrowEnd S 0 = v ≫ arrowEnd S 0) (hp : IsCoCartesianFibration p) (t : T _⦋0⦌)
    (ht : SplitsStarts p u v t) :
    InfinityCat.IsEquivalence (fibreMap (toEnds p u v)
      (rfl : toEnds p u v ≫ pullback.snd _ _ = toEnds p u v ≫ pullback.snd _ _) t) := by
  obtain ⟨s, e, e', F, G, he, he', hF, hG, hFG⟩ := ht
  have := hp.1
  have hb : IsCoCartesianFibration (toEnds p u v ≫ pullback.snd _ _) := by
    rw [toEnds_base]
    exact isCoCartesianFibration_base h hp
  have := hb.1
  let P : SSet.{u} := fibre (toEnds p u v ≫ pullback.snd _ _) t
  let i : P ⟶ edgeSpans p u v := (fibre (toEnds p u v ≫ pullback.snd _ _) t).ι
  have hi : i ≫ base p u v = SSet.const t := by
    rw [← toEnds_base]
    exact fibre_ι_comp _ _
  -- the starts
  have hs : (i ≫ left p u v ≫ arrowEnd X 0) ≫ p = SSet.const s := by
    rw [Category.assoc, Category.assoc, ← map_arrowEnd, left_map_assoc, reassoc_of% hi,
      SSet.const_comp, ← e.src_eq, he, ihomEdge_δ_one_eq]
    rfl
  let π : P ⟶ (fibre p s : SSet.{u}) := Subcomplex.lift _ (range_le_fibre p s _ hs)
  have hπι : π ≫ (fibre p s).ι = i ≫ left p u v ≫ arrowEnd X 0 := Subcomplex.lift_ι _ _
  have hsu : s = (u ≫ arrowEnd S 0).app _ t := by
    rw [← e.src_eq, he, ihomEdge_δ_one_eq]
    rfl
  have := quasicategory_fibre p s
  have := quasicategory_fibre (toEnds p u v ≫ pullback.snd _ _) t
  have hπ : InfinityCat.IsEquivalence π := isEquivalence_of_trivialFibration π fun n => by
    refine ⟨fun {a b} sq => ?_⟩
    have hw := congrArg (· ≫ (fibre p s).ι) sq.w
    simp only [Category.assoc, hπι] at hw
    have hl := rlp_start h hp _
      (MorphismProperty.monomorphisms.infer_property (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι)
    have sq' : CommSq (a ≫ i) (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (start p u v)
        (pullback.lift (b ≫ (fibre p s).ι) (SSet.const t) (by
          rw [Category.assoc, fibre_ι_comp, comp_const, SSet.const_comp, hsu])) := ⟨by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, start_fst, hw, Category.assoc, pullback.lift_fst]
      · rw [Category.assoc, Category.assoc, start_snd, hi, comp_const, Category.assoc,
          pullback.lift_snd, comp_const]⟩
    have hσ : sq'.lift ≫ toEnds p u v ≫ pullback.snd _ _ = SSet.const t := by
      rw [toEnds_base, ← start_snd, reassoc_of% sq'.fac_right, pullback.lift_snd]
    refine ⟨⟨⟨Subcomplex.lift sq'.lift (range_le_fibre _ t _ hσ), ?_, ?_⟩⟩⟩
    · rw [← cancel_mono (fibre _ t).ι, Category.assoc, Subcomplex.lift_ι, sq'.fac_left]
    · rw [← cancel_mono (fibre p s).ι, Category.assoc, hπι, ← Category.assoc, Subcomplex.lift_ι,
        ← start_fst, reassoc_of% sq'.fac_right, pullback.lift_fst]
  -- the ends
  have hside : ∀ (k : edgeSpans p u v ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
      (g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj S),
      k ≫ (ihom (Δ[1] : SSet.{u})).map p = base p u v ≫ g →
      k ≫ arrowEnd X 0 = left p u v ≫ arrowEnd X 0 →
      (∀ z, IsCoCartesianEdge p (ihomEdge (k.app _ z))) →
      ∀ (e : Edge s ((g ≫ arrowEnd S 1).app _ t)) (F : (fibre p s : SSet.{u}) ⟶ fibre p _),
      e.edge = ihomEdge (g.app _ t) → IsAssociatedFunctor p e F →
      ∃ E : P ⟶ (fibre p ((g ≫ arrowEnd S 1).app _ t) : SSet.{u}),
        E ≫ (fibre p _).ι = i ≫ k ≫ arrowEnd X 1 ∧ AreNaturallyEquivalent (π ≫ F) E := by
    intro k g hkp hk₀ hkc e F he hF
    have hE : (i ≫ k ≫ arrowEnd X 1) ≫ p = SSet.const ((g ≫ arrowEnd S 1).app _ t) := by
      rw [Category.assoc, Category.assoc, ← map_arrowEnd, reassoc_of% hkp, reassoc_of% hi,
        SSet.const_comp]
    refine ⟨Subcomplex.lift _ (range_le_fibre p _ _ hE), Subcomplex.lift_ι _ _,
      hF.areNaturallyEquivalent_comp_of_transformation hp
        (h := lift (snd _ _) (fst _ _) ≫ uncurry (i ≫ k)) ⟨?_, fun z => ?_⟩ ?_ ?_⟩
    · rw [Category.assoc, ← uncurry_natural_right, Category.assoc, hkp, reassoc_of% hi,
        SSet.const_comp, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, comp_const, he,
        ihomEdge, Equiv.symm_apply_apply, comp_lift_assoc, Category.comp_id, comp_const]
    · rw [← Category.assoc, comp_lift, lift_snd, lift_fst, ← ihomEdge_app]
      exact hkc _
    · rw [← Category.assoc, comp_lift, ι₀_snd, ι₀_fst, InfinityCat.lift_const_uncurry,
        Category.assoc, hk₀, hπι]
    · rw [← Category.assoc, comp_lift, ι₁_snd, ι₁_fst, InfinityCat.lift_const_uncurry,
        Category.assoc, Subcomplex.lift_ι]
  obtain ⟨L, hL, hFL⟩ := hside (left p u v) u (left_map p u v) rfl (isCoCartesianEdge_left p u v)
    e F he hF
  obtain ⟨R, hR, hGR⟩ := hside (right p u v) v (right_map p u v) (left_start p u v).symm
    (isCoCartesianEdge_right p u v) e' G he' hG
  have := quasicategory_fibre p ((u ≫ arrowEnd S 1).app _ t)
  have := quasicategory_fibre p ((v ≫ arrowEnd S 1).app _ t)
  have := quasicategory_tensorObj (fibre p ((u ≫ arrowEnd S 1).app _ t) : SSet.{u})
    (fibre p ((v ≫ arrowEnd S 1).app _ t))
  have hLR : InfinityCat.IsEquivalence (lift L R) := (hπ.comp hFG).of_areNaturallyEquivalent (by
    rw [comp_lift]
    exact (hFL.lift_left _).trans (hGR.lift _))
  have hcond := pullback.condition (f := p ⊗ₘ p)
    (g := CartesianMonoidalCategory.lift (u ≫ arrowEnd S 1) (v ≫ arrowEnd S 1))
  have hl : ((fibre (pullback.snd _ _ : spanEnds p u v ⟶ T) t).ι ≫ pullback.fst _ _ ≫ fst X X) ≫
      p = SSet.const ((u ≫ arrowEnd S 1).app _ t) := by
    rw [Category.assoc, Category.assoc, ← tensorHom_fst p p, reassoc_of% hcond, lift_fst,
      ← Category.assoc, fibre_ι_comp, SSet.const_comp]
  have hr : ((fibre (pullback.snd _ _ : spanEnds p u v ⟶ T) t).ι ≫ pullback.fst _ _ ≫ snd X X) ≫
      p = SSet.const ((v ≫ arrowEnd S 1).app _ t) := by
    rw [Category.assoc, Category.assoc, ← tensorHom_snd p p, reassoc_of% hcond, lift_snd,
      ← Category.assoc, fibre_ι_comp, SSet.const_comp]
  have hΦ := isEquivalence_endsFibre (p := p) (u := u) (v := v) t
    (Φ := lift (Subcomplex.lift _ (range_le_fibre p _ _ hl))
      (Subcomplex.lift _ (range_le_fibre p _ _ hr)))
    (by rw [lift_fst_assoc, Subcomplex.lift_ι]) (by rw [lift_snd_assoc, Subcomplex.lift_ι])
  refine hΦ.of_comp_right ?_
  convert hLR using 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [← cancel_mono (fibre p _).ι, Category.assoc, Category.assoc, lift_fst_assoc,
      Subcomplex.lift_ι, lift_fst, hL, ← toEnds_left, fibreMap, ← Category.assoc, Subcomplex.lift_ι,
      Category.assoc]
  · rw [← cancel_mono (fibre p _).ι, Category.assoc, Category.assoc, lift_snd_assoc,
      Subcomplex.lift_ι, lift_snd, hR, ← toEnds_right, fibreMap, ← Category.assoc,
      Subcomplex.lift_ι, Category.assoc]

/-- **Spans are determined by their ends.**  If the associated functors split the fibres over the
starts, the spans of coCartesian edges are trivially fibred over the pairs of their ends. -/
theorem trivialFibrations_toEnds [Quasicategory S] [Quasicategory T]
    (h : u ≫ arrowEnd S 0 = v ≫ arrowEnd S 0) (hp : IsCoCartesianFibration p)
    (hsplit : ∀ t, SplitsStarts p u v t) : trivialFibrations (toEnds p u v) := by
  have := innerFibration_toEnds h hp
  have hE : InfinityCat.IsEquivalence (toEnds p u v) := isEquivalence_of_fibrewise
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) (hp.tensorHom hp))
    (by rw [toEnds_base]; exact isCoCartesianFibration_base h hp)
    (fun e he => isCoCartesianEdge_toEnds h hp (by rwa [toEnds_base] at he))
    fun t => isEquivalence_fibreMap_toEnds h hp t (hsplit t)
  rw [trivialFibrations, rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨σ, h₁, h₂⟩ := hE.exists_lift_boundary (exists_lift_ends h hp) a b sq.w
  exact ⟨⟨⟨σ, h₁, h₂⟩⟩⟩

/-- When spans are trivially fibred over the pairs of their ends, a family of spans extends with
given ends. -/
theorem exists_span_extension (hsp : trivialFibrations (toEnds p u v)) {A K : SSet.{u}} (i : A ⟶ K)
    [Mono i] (s : A ⟶ edgeSpans p u v) {τ : K ⟶ T} {x y : K ⟶ X}
    (hx : x ≫ p = τ ≫ u ≫ arrowEnd S 1) (hy : y ≫ p = τ ≫ v ≫ arrowEnd S 1)
    (hs : s ≫ base p u v = i ≫ τ) (hsx : s ≫ left p u v ≫ arrowEnd X 1 = i ≫ x)
    (hsy : s ≫ right p u v ≫ arrowEnd X 1 = i ≫ y) :
    ∃ σ : K ⟶ edgeSpans p u v, i ≫ σ = s ∧ σ ≫ base p u v = τ ∧
      σ ≫ left p u v ≫ arrowEnd X 1 = x ∧ σ ≫ right p u v ≫ arrowEnd X 1 = y := by
  have := hsp i (MorphismProperty.monomorphisms.infer_property i)
  have sq : CommSq s i (toEnds p u v)
      (pullback.lift (lift x y) τ (by rw [lift_map, hx, hy, comp_lift])) := ⟨by
    refine pullback.hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
    · rw [Category.assoc, Category.assoc, toEnds_left, hsx, Category.assoc, Category.assoc,
        pullback.lift_fst_assoc, lift_fst]
    · rw [Category.assoc, Category.assoc, toEnds_right, hsy, Category.assoc, Category.assoc,
        pullback.lift_fst_assoc, lift_snd]
    · rw [Category.assoc, toEnds_base, hs, Category.assoc, pullback.lift_snd]⟩
  refine ⟨sq.lift, sq.fac_left, ?_, ?_, ?_⟩
  · rw [← toEnds_base, sq.fac_right_assoc, pullback.lift_snd]
  · rw [← toEnds_left, sq.fac_right_assoc, pullback.lift_fst_assoc, lift_fst]
  · rw [← toEnds_right, sq.fac_right_assoc, pullback.lift_fst_assoc, lift_snd]

end FurtherTheory.IntegralTransform
