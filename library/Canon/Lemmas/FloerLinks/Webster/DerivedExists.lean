/-
Existence of left derived functors on the complexes of C↑ of a block.
-/
import Canon.Lemmas.FloerLinks.Homology.BoundedResolution
import Canon.Lemmas.FloerLinks.Homology.ResolvedDerived
import Canon.Lemmas.FloerLinks.Webster.ModAbelian

/-!
# Left derived functors on `C↑`

If every module of a block that vanishes up to degree `m` has a projective resolution whose
`p`-th term vanishes up to degree `m - c + p D`, every complex of `C↑` has a quasi-isomorphism
from a complex of projectives of `C↑`. Then every additive functor with bounded degrees has a
left derived functor on `C↑`, with counit invertible at the complexes of projectives.

## Main definitions

* `FloerLinks.Webster.HasUpperResolutions`: the hypothesis on resolutions of modules.
* `FloerLinks.Webster.IsProjectiveCplx`: the complexes of `C↑` with projective terms.

## Main results

* `FloerLinks.Webster.exists_resolution_cplx`: resolutions of complexes of `C↑`.
* `FloerLinks.Webster.exists_isLeftDerived`: left derived functors exist.
* `FloerLinks.Webster.isIso_counit_app`: every counit is invertible at complexes of projectives.
* `FloerLinks.Webster.exists_map_eq_of_isProjectiveCplx`: the localisation is full on maps out
  of complexes of projectives.
-/

universe u v

open CategoryTheory Limits

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I) {ls' : Fin l' → I → ℕ} {ν' : Multiset I}

/-- The modules that vanish in all degrees up to `m`. -/
def IsLow (m : ℤ) : ObjectProperty (Mod C Q D ls ν) := fun M => ∀ j ≤ m, M.obj.deg j = ⊥

/-- Every module that vanishes up to degree `m` has a projective resolution whose `p`-th term
vanishes up to degree `m - c + p D`, with `c` the same for all modules. -/
def HasUpperResolutions : Prop :=
  ∃ c : ℤ, ∀ (m : ℤ) (M : Mod C Q D ls ν), IsLow C Q D ls ν m M →
    FloerLinks.IsResolvable (IsLow C Q D ls ν) D (m - c) M

/-- The sum of two modules that vanish up to `m` does. -/
theorem isLow_biprod (m : ℤ) (X Y : Mod C Q D ls ν) (hX : IsLow C Q D ls ν m X)
    (hY : IsLow C Q D ls ν m Y) : IsLow C Q D ls ν m (X ⊞ Y) := fun j hj =>
  deg_eq_bot_of_total C Q D ls ν biprod.fst biprod.inl biprod.snd biprod.inr biprod.total
    (hX j hj) (hY j hj)

/-- A module vanishing in all degrees is a zero object. -/
theorem isZero_of_deg_eq_bot (X : Mod C Q D ls ν) (h : ∀ j, X.obj.deg j = ⊥) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  refine ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun x => ?_)
  obtain ⟨s, hs⟩ := GradedModule.exists_sum_component X.obj.isInternal x
  show x = 0
  rw [← hs]
  exact Finset.sum_eq_zero fun n _ =>
    (AddSubgroup.eq_bot_iff_forall _).1 (h n) _ (GradedModule.component_mem _ n x)

/-- A zero object vanishes in all degrees. -/
theorem deg_eq_bot_of_isZero {X : Mod C Q D ls ν} (h : IsZero X) (j : ℤ) : X.obj.deg j = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall _).2 fun x _ =>
    congrArg (fun f : X ⟶ X => f.hom.1 x) (h.eq_of_src (𝟙 X) 0)

/-- Zero modules vanish up to every degree. -/
theorem isLow_of_isZero (m : ℤ) (X : Mod C Q D ls ν) (h : IsZero X) : IsLow C Q D ls ν m X :=
  fun j _ => deg_eq_bot_of_isZero C Q D ls ν h j

variable {C Q D ls ν} in
/-- The terms of the complex are projective modules. -/
def IsProjectiveCplx (R : Cplx C Q D ls ν) : Prop := ∀ i, Projective (R.obj.X i)

variable {C Q D ls ν} in
/-- A complex of projectives of `C↑` is K-projective, being bounded above. -/
theorem IsProjectiveCplx.isKProjective {R : Cplx C Q D ls ν} (h : IsProjectiveCplx R) :
    R.obj.IsKProjective := by
  obtain ⟨M, N, hR⟩ := R.property
  have : ∀ i, Projective (R.obj.X i) := h
  have : R.obj.IsStrictlyLE N := (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi =>
    isZero_of_deg_eq_bot C Q D ls ν _ fun j => hR i j (Or.inl (le_of_lt hi))
  exact CochainComplex.isKProjective_of_projective R.obj N

/-- Every complex of `C↑` has a quasi-isomorphism from a complex of projectives of `C↑`. -/
theorem exists_resolution_cplx (h : HasUpperResolutions C Q D ls ν) (K : Cplx C Q D ls ν) :
    ∃ (R : Cplx C Q D ls ν) (ε : R ⟶ K), IsProjectiveCplx R ∧ QuasiIso ε.hom := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨M, N, hK⟩ := K.property
  obtain ⟨R, ε, hε, -, hP, hN, hlow⟩ :=
    FloerLinks.exists_projective_resolution_bounded (D := (D : ℤ)) (isLow_biprod C Q D ls ν)
      (isLow_of_isZero C Q D ls ν) K.obj (M - c) N
      (fun i hi => isZero_of_deg_eq_bot C Q D ls ν _ fun j => hK i j (Or.inl hi))
      (fun i => by
        rw [show M - c - D * i = M - D * i - c by ring]
        exact hc _ _ fun j hj => hK i j (Or.inr (by omega)))
  exact ⟨⟨R, M - c, N, fun i j hij => hij.elim
    (fun hi => deg_eq_bot_of_isZero C Q D ls ν (hN i hi) j)
    (fun hj => hlow i j (by omega))⟩, ObjectProperty.homMk ε, hP, hε⟩

/-- Every complex of `C↑` has a quasi-isomorphism from a K-projective one. -/
theorem exists_kProjective_resolution (h : HasUpperResolutions C Q D ls ν) (K : Cplx C Q D ls ν) :
    ∃ (R : Cplx C Q D ls ν) (ε : R ⟶ K), R.obj.IsKProjective ∧ QuasiIso ε.hom := by
  obtain ⟨R, ε, hR, hε⟩ := exists_resolution_cplx C Q D ls ν h K
  exact ⟨R, ε, hR.isKProjective, hε⟩

variable {ls ν} in
/-- Termwise application followed by the localisation does not see homotopies. -/
theorem termwise_Q_map_eq_of_homotopy (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν') [F.Additive]
    (hF : IsDegreeBounded C Q D F) {K L : Cplx C Q D ls ν} (f g : K ⟶ L)
    (h : Homotopy f.hom g.hom) :
    (termwise F hF ⋙ (scaledQuasiIso C Q D ls' ν').Q).map f =
      (termwise F hF ⋙ (scaledQuasiIso C Q D ls' ν').Q).map g :=
  Q_map_eq_of_homotopy C Q D ls' ν' _ _ (F.mapHomotopy h)

variable {ls ν} in
/-- Left derived functors exist on `C↑`, and a counit is invertible at complexes of projectives. -/
theorem exists_isLeftDerivedFunctor (h : HasUpperResolutions C Q D ls ν)
    (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν') [F.Additive] (hF : IsDegreeBounded C Q D F) :
    ∃ (Φ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν')
      (α : (scaledQuasiIso C Q D ls ν).Q ⋙ Φ ⟶
        termwise F hF ⋙ (scaledQuasiIso C Q D ls' ν').Q),
      Φ.IsLeftDerivedFunctor α (scaledQuasiIso C Q D ls ν) ∧
        ∀ R : Cplx C Q D ls ν, IsProjectiveCplx R → IsIso (α.app R) := by
  obtain ⟨Φ, α, hα, hiso⟩ := FloerLinks.exists_leftDerivedFunctor_of_resolutions
    (L := (scaledQuasiIso C Q D ls ν).Q) (G := termwise F hF ⋙ (scaledQuasiIso C Q D ls' ν').Q)
    (fun f => scaledQuasiIso_iff C Q D ls ν f) (Q_map_eq_of_homotopy C Q D ls ν)
    (exists_kProjective_resolution C Q D ls ν h) (termwise_Q_map_eq_of_homotopy C Q D F hF)
  exact ⟨Φ, α, hα, fun R hR => hiso R hR.isKProjective⟩

variable {ls ν} in
/-- Left derived functors exist on `C↑`. -/
theorem exists_isLeftDerived (h : HasUpperResolutions C Q D ls ν)
    (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν') [F.Additive] (hF : IsDegreeBounded C Q D F) :
    ∃ Φ, IsLeftDerived F hF Φ := by
  obtain ⟨Φ, α, hα, -⟩ := exists_isLeftDerivedFunctor C Q D h F hF
  exact ⟨Φ, α, hα⟩

variable {C Q D ls ν} in
/-- The counit of every left derived functor is invertible at complexes of projectives. -/
theorem isIso_counit_app (h : HasUpperResolutions C Q D ls ν)
    {F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν'} [F.Additive] {hF : IsDegreeBounded C Q D F}
    {Φ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (α : (scaledQuasiIso C Q D ls ν).Q ⋙ Φ ⟶ termwise F hF ⋙ (scaledQuasiIso C Q D ls' ν').Q)
    [Φ.IsLeftDerivedFunctor α (scaledQuasiIso C Q D ls ν)]
    (R : Cplx C Q D ls ν) (hR : IsProjectiveCplx R) : IsIso (α.app R) := by
  obtain ⟨Φ₀, α₀, hα₀, hiso⟩ := exists_isLeftDerivedFunctor C Q D h F hF
  have := hiso R hR
  have hγ : IsIso (Φ.leftDerivedLift α (scaledQuasiIso C Q D ls ν) Φ₀ α₀) :=
    (Φ.isLeftDerivedFunctor_iff_isIso_leftDerivedLift α (scaledQuasiIso C Q D ls ν) Φ₀ α₀).1 hα₀
  have := Φ.leftDerived_fac_app α (scaledQuasiIso C Q D ls ν) Φ₀ α₀ R
  exact IsIso.of_isIso_fac_left this

variable {C Q D ls ν} in
/-- The localisation is full on maps out of a complex of projectives. -/
theorem exists_map_eq_of_isProjectiveCplx {R K : Cplx C Q D ls ν} (hR : IsProjectiveCplx R)
    (φ : (scaledQuasiIso C Q D ls ν).Q.obj R ⟶ (scaledQuasiIso C Q D ls ν).Q.obj K) :
    ∃ a : R ⟶ K, (scaledQuasiIso C Q D ls ν).Q.map a = φ := by
  let S : MorphismProperty (ScaledDerivedCategory C Q D ls ν) := fun X Y f =>
    ∀ (a : R ⟶ X.as.obj), ∃ b : R ⟶ Y.as.obj,
      (scaledQuasiIso C Q D ls ν).Q.map a ≫ f = (scaledQuasiIso C Q D ls ν).Q.map b
  have : S.IsStableUnderComposition := ⟨fun f g hf hg a => by
    obtain ⟨b, hb⟩ := hf a
    obtain ⟨c, hc⟩ := hg b
    exact ⟨c, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hb).trans hc)⟩⟩
  have hS : S = ⊤ := Localization.Construction.morphismProperty_eq_top S
    (fun {X Y} f a => ⟨a ≫ f, ((scaledQuasiIso C Q D ls ν).Q.map_comp a f).symm⟩)
    (fun {X Y} w hw a => by
      have := hR.isKProjective
      have := (scaledQuasiIso_iff C Q D ls ν w).1 hw
      obtain ⟨g, ⟨hg⟩⟩ := FloerLinks.exists_lift_up_to_homotopy w.hom a.hom
      refine ⟨ObjectProperty.homMk g, ?_⟩
      have h1 : (scaledQuasiIso C Q D ls ν).Q.map (ObjectProperty.homMk g ≫ w) =
          (scaledQuasiIso C Q D ls ν).Q.map a := Q_map_eq_of_homotopy C Q D ls ν _ _ hg
      refine (congrArg (· ≫ _) (h1.symm.trans (Functor.map_comp _ _ _))).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      exact (congrArg (_ ≫ ·) (Localization.Construction.wIso w hw).hom_inv_id).trans
        (Category.comp_id _))
  have h : S φ := hS ▸ trivial
  obtain ⟨b, hb⟩ := h (𝟙 R)
  refine ⟨b, hb.symm.trans ?_⟩
  exact (congrArg (· ≫ φ) ((scaledQuasiIso C Q D ls ν).Q.map_id R)).trans (Category.id_comp φ)

end FloerLinks.Webster
