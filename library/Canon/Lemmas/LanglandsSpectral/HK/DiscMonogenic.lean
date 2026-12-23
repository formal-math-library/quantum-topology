import Canon.Lemmas.LanglandsSpectral.HK.Lattice.RankVolume
import Canon.Lemmas.LanglandsStatement.Hecke.DiscBand
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The ideal of the graphs in the disc is monogenic of their number

Locally on the parameters the quotients of the functions on the disc of a tuple by the powers of
the ideal of the graphs are free on powers of the coordinate of a chart.  So their rank over the
parameters is the number of points times the exponent and modulo every maximal ideal of the
parameters one function generates them.

## Main results

* `LanglandsSpectral.exists_chart_cover`
* `LanglandsSpectral.isMonogenicOfDegree_discKer`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.BeilinsonDrinfeld Polynomial
open BeilinsonDrinfeldGrassmannian (IsBandIdeal IsPowerCompletion)
open ClassicalLanglands (discRing discKer discParamMap IsDiscInclusion graphsIdeal testMap)

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {i : Spec (discRing x) ⟶ pullback X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom}

/-- Locally on the parameters an affine open of the disc around the graphs is the completion of a
chart, in which the quotients by the powers of the equation are free on powers of a coordinate. -/
theorem exists_chart_cover (hi : IsDiscInclusion x i) :
    ∃ (N : ℕ) (g : Fin N → R), Ideal.span (Set.range g) = ⊤ ∧
      ∀ j, ∃ (V : (Spec (discRing x)).Opens) (A : Type u) (_ : CommRing A)
        (_ : Algebra (Localization.Away (g j)) A) (f t : A)
        (ψ : A →+* Γ(Spec (discRing x), V)), IsAffineOpen V ∧
        (ψ.comp (algebraMap (Localization.Away (g j)) A)).comp
            (algebraMap R (Localization.Away (g j))) =
          (algebraMap (discRing x) Γ(Spec (discRing x), V)).comp (discParamMap i) ∧
        (∀ p : Spec (discRing x), discKer x 0 ≤ p.asIdeal →
          discParamMap i (g j) ∉ p.asIdeal → p ∈ V) ∧
        (discKer x 0).map (algebraMap (discRing x) Γ(Spec (discRing x), V)) =
          Ideal.span {ψ f} ∧
        (letI := ψ.toAlgebra; IsPowerCompletion f Γ(Spec (discRing x), V)) ∧
        ∀ e : ℕ, Function.Bijective
          ((Ideal.Quotient.mkₐ (Localization.Away (g j)) (Ideal.span {f ^ e})).toLinearMap ∘ₗ
            (aeval t).toLinearMap ∘ₗ
            (degreeLT (Localization.Away (g j)) (e * Fintype.card I)).subtype) := by
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : ConnectedSpace X.left := IsSmoothProjectiveCurve.connectedSpace (f := X.hom)
  obtain ⟨𝒲, -, h𝒲⟩ := exists_curveChartFamily (X := X) I
  obtain ⟨N, g, hg, hC⟩ := exists_chart_away h𝒲 (tuple x)
  refine ⟨N, g, hg, fun j => ?_⟩
  obtain ⟨C⟩ := hC j
  let a := awayMap (k := k) (g j)
  have hx : (fun l => a ≫ x l) = coord (basePoint (Localization.Away (g j)) (tuple x)) :=
    funext fun l => by
      show a ≫ x l = (_ ≫ tuple x) ≫ Pi.π (fun _ : I => X) l
      exact (congrArg (a ≫ ·) (coord_tuple x l).symm).trans (Category.assoc _ _ _).symm
  have ht : testMap (X := X) a = (X ◁ a).left := by
    apply pullback.hom_ext
    · exact ((pullback.lift_fst _ _ _).trans (Category.comp_id _)).trans
        (Over.whiskerLeft_left_fst a).symm
    · exact (pullback.lift_snd _ _ _).trans (Over.whiskerLeft_left_snd a).symm
  have := (isOpenFamily_whiskerLeft_awayMap (X := X) hg).isOpenImmersion j
  let c : Spec (.of C.S) ⟶ pullback X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom :=
    C.map ≫ (X ◁ a).left
  have : IsOpenImmersion c := inferInstanceAs (IsOpenImmersion (C.map ≫ (X ◁ a).left))
  have hideal : ((graphsIdeal x).comap c).ideal ⟨⊤, isAffineOpen_top (Spec (.of C.S))⟩ =
      (Ideal.span {C.eqn}).map (Scheme.ΓSpecIso (.of C.S)).inv.hom := by
    rw [Scheme.IdealSheafData.comap_comp, ← ht, ClassicalLanglands.comap_graphsIdeal a x, hx]
    exact C.comap_graphsIdeal
  have hsnd : c ≫ pullback.snd X.hom _ = Spec.map (CommRingCat.ofHom
      ((algebraMap (Localization.Away (g j)) C.S).comp
        (algebraMap R (Localization.Away (g j))))) := by
    have h1 : C.map ≫ pullback.snd X.hom _ =
        Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (g j)) C.S)) :=
      congrArg CommaMorphism.left (lift_snd (algHomEquivSpec C.a ≫ 𝒲.w C.h)
        (algHomEquivSpec (IsScalarTower.toAlgHom k (Localization.Away (g j)) C.S)))
    rw [Category.assoc]
    refine (congrArg (C.map ≫ ·) (Over.whiskerLeft_left_snd a)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.left) h1).trans ?_)
    rw [algHomEquivSpec_left]
    exact (Spec.map_comp _ _).symm
  have hsupp : ∀ y ∈ (graphsIdeal x).support,
      g j ∉ (pullback.snd X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom y :
        Spec (.of R)).asIdeal → y ∈ c.opensRange := by
    intro y hy hgy
    have hp : pullback.snd X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom y ∈
        Set.range a.left := by
      rw [algHomEquivSpec_left]
      exact (PrimeSpectrum.localization_away_comap_range (Localization.Away (g j)) (g j)).ge hgy
    obtain ⟨p, hp⟩ := hp
    have hpb : IsPullback (X ◁ a).left (pullback.snd X.hom _) (pullback.snd X.hom _) a.left :=
      (isPullback_whiskerLeft_snd X a).map (Over.forget _)
    obtain ⟨y', hy', -⟩ := Scheme.exists_preimage_of_isPullback hpb y p hp.symm
    have hs : y' ∈
        (graphsIdeal (coord (basePoint (Localization.Away (g j)) (tuple x)))).support := by
      rw [← hx, ← ClassicalLanglands.comap_graphsIdeal a x, Scheme.IdealSheafData.support_comap,
        ht]
      show (X ◁ a).left y' ∈ (graphsIdeal x).support
      rwa [hy']
    obtain ⟨z, hz⟩ := C.support_subset hs
    exact ⟨z, (congrArg (X ◁ a).left hz).trans hy'⟩
  obtain ⟨φ, hφc, hφI⟩ := Scheme.IdealSheafData.exists_ringEquiv_opensRange c
  let W : (pullback X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom).affineOpens :=
    ⟨c.opensRange, isAffineOpen_opensRange c⟩
  have := ClassicalLanglands.isSeparated_pullback (X := X)
    (S := (Spec (.of R)).asOver (Spec (.of k)))
  have : IsAffineHom i :=
    MorphismProperty.of_postcomp (W' := @IsSeparated) _ i (terminal.from _) inferInstance
      inferInstance
  have hV : IsAffineOpen (i ⁻¹ᵁ W.1) := W.2.preimage i
  let ψ : C.S →+* Γ(Spec (discRing x), i ⁻¹ᵁ W.1) := (i.app W.1).hom.comp φ.toRingHom
  have hWI : (graphsIdeal x).ideal W = Ideal.span {φ C.eqn} := hφI _ _ hideal
  refine ⟨i ⁻¹ᵁ W.1, C.S, inferInstance, inferInstance, C.eqn, C.coordinate, ψ, hV, ?_,
    fun p hp hgp => ?_, ?_, ?_, fun e => ?_⟩
  · have h : CommRingCat.ofHom (algebraMap R (Localization.Away (g j))) ≫
        CommRingCat.ofHom (algebraMap (Localization.Away (g j)) C.S) ≫
          CommRingCat.ofHom φ.toRingHom ≫ i.app W.1 =
        CommRingCat.ofHom (discParamMap i) ≫
          CommRingCat.ofHom (algebraMap (discRing x) Γ(Spec (discRing x), i ⁻¹ᵁ W.1)) := by
      apply Spec.map_injective
      simp only [Spec.map_comp, ClassicalLanglands.SpecMap_discParamMap, Category.assoc]
      rw [← hV.fromSpec_eq_SpecMap_algebraMap, ← Spec.map_comp,
        show Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (g j))) ≫
          CommRingCat.ofHom (algebraMap (Localization.Away (g j)) C.S)) = _ from hsnd.symm,
        Scheme.Hom.app_eq_appLE]
      refine (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hφc))).trans ?_
      exact IsAffineOpen.SpecMap_appLE_fromSpec_assoc i W.2 hV le_rfl _
    exact congrArg CommRingCat.Hom.hom h
  · have hs : i p ∈ (graphsIdeal x).support := by
      by_contra h
      exact (show p ∈ (show (Spec (discRing x)).Opens from ClassicalLanglands.puncturedDisc x) from
        hi.preimage_compl_support.le h) hp
    refine hsupp _ hs fun hmem => hgp ?_
    rw [← Scheme.Hom.comp_apply, ← ClassicalLanglands.SpecMap_discParamMap i] at hmem
    exact hmem
  · have e : (algebraMap (discRing x) Γ(Spec (discRing x), i ⁻¹ᵁ W.1)).comp
          (Scheme.ΓSpecIso (discRing x)).hom.hom =
        ((Spec (discRing x)).presheaf.map (homOfLE le_top).op).hom := by
      rw [IsAffineOpen.algebraMap_Spec_obj, ← CommRingCat.hom_comp, Iso.hom_inv_id_assoc]
    rw [← hi.map_ideal_comap, Ideal.map_map, e]
    refine (Scheme.IdealSheafData.map_ideal _ (U := ⟨_, hV⟩)
      (V := ⟨⊤, isAffineOpen_top (Spec (discRing x))⟩) (fun _ _ => trivial)).trans ?_
    rw [Scheme.IdealSheafData.ideal_comap_eq_map _ _ W ⟨_, hV⟩ le_rfl, hWI,
      ← Scheme.Hom.app_eq_appLE, Ideal.map_span, Set.image_singleton]
    rfl
  · let _ := ψ.toAlgebra
    let _ := (i.app W.1).hom.toAlgebra
    exact (hi.isPowerCompletion_app W hV hWI
      (ClassicalLanglands.exists_regular_equation x)).of_ringEquiv φ fun _ => rfl
  · have hlen : (List.replicate e C.sections).flatten.length = e * Fintype.card I := by
      rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, Chart.sections,
        List.length_map, Finset.length_toList, @Finset.card_univ I (Fintype.ofFinite I)]
      exact congrArg (e * ·) (@Fintype.card_congr I I (Fintype.ofFinite I) _ (Equiv.refl I))
    have h := C.isGraphChart_coordinate.quotient_pow_bijective e
    rw [hlen] at h
    exact h

section Generated

variable {S : Type u} [CommRing S] [Algebra R S] {J : Ideal S}
  {T : Type u} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] {f : T} {g : R}

/-- The map of quotients to a localisation of them. -/
def quotientToChart (hf : J.map (algebraMap S T) = Ideal.span {f}) (e : ℕ) :
    (S ⧸ J ^ e) →ₗ[R] T ⧸ Ideal.span {f ^ e} :=
  (Ideal.Quotient.liftₐ (J ^ e)
    ((Ideal.Quotient.mkₐ R (Ideal.span {f ^ e})).comp (IsScalarTower.toAlgHom R S T))
    fun s hs => Ideal.Quotient.eq_zero_iff_mem.2 <| by
      rw [← Ideal.span_singleton_pow, ← hf, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hs).toLinearMap

/-- Quotients seen up to powers of a unit of the chart are localisations. -/
theorem isLocalizedModule_quotientToChart (hf : J.map (algebraMap S T) = Ideal.span {f})
    (hg : IsUnit (algebraMap R T g)) (e : ℕ)
    (hsurj : ∀ t : T, ∃ (N : ℕ) (s : S),
      algebraMap R T (g ^ N) * t - algebraMap S T s ∈ Ideal.span {f ^ e})
    (hker : ∀ s : S, algebraMap S T s ∈ Ideal.span {f ^ e} →
      ∃ N : ℕ, algebraMap R S (g ^ N) * s ∈ J ^ e) :
    IsLocalizedModule (Submonoid.powers g) (quotientToChart (R := R) hf e) where
  map_units := by
    rintro ⟨_, N, rfl⟩
    refine (Module.End.isUnit_iff _).2 ?_
    obtain ⟨v, hv⟩ : IsUnit (algebraMap R (T ⧸ Ideal.span {f ^ e}) (g ^ N)) := by
      rw [IsScalarTower.algebraMap_apply R T (T ⧸ Ideal.span {f ^ e}), map_pow]
      exact (hg.pow N).map _
    refine Function.bijective_iff_has_inverse.2 ⟨fun y => ↑v⁻¹ * y, fun y => ?_, fun y => ?_⟩
    · change ↑v⁻¹ * ((g ^ N) • y) = y
      rw [Algebra.smul_def, ← hv, Units.inv_mul_cancel_left]
    · change (g ^ N) • (↑v⁻¹ * y) = y
      rw [Algebra.smul_def, ← hv, Units.mul_inv_cancel_left]
  surj y := by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨N, s, hs⟩ := hsurj t
    refine ⟨⟨Ideal.Quotient.mk _ s, ⟨g ^ N, N, rfl⟩⟩, ?_⟩
    change (g ^ N) • Ideal.Quotient.mk (Ideal.span {f ^ e}) t =
      Ideal.Quotient.mk (Ideal.span {f ^ e}) (algebraMap S T s)
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R T (T ⧸ Ideal.span {f ^ e})]
    exact ((map_mul _ _ _).symm.trans (Ideal.Quotient.eq.2 hs))
  exists_of_eq := by
    intro y y' h
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective y'
    have h' := Ideal.Quotient.eq.1
      (show Ideal.Quotient.mk (Ideal.span {f ^ e}) (algebraMap S T s) =
        Ideal.Quotient.mk (Ideal.span {f ^ e}) (algebraMap S T s') from h)
    rw [← map_sub] at h'
    obtain ⟨N, hN⟩ := hker _ h'
    refine ⟨⟨g ^ N, N, rfl⟩, ?_⟩
    change (g ^ N) • Ideal.Quotient.mk (J ^ e) s = (g ^ N) • Ideal.Quotient.mk (J ^ e) s'
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply R S (S ⧸ J ^ e)]
    refine ((map_mul _ _ _).symm.trans (Ideal.Quotient.eq.2 ?_)).trans (map_mul _ _ _)
    rwa [← mul_sub]

end Generated

/-- **The ideal of the graphs in the disc is monogenic of degree the number of points.** -/
theorem isMonogenicOfDegree_discKer (hi : IsDiscInclusion x i) :
    let _ := (discParamMap i).toAlgebra
    IsMonogenicOfDegree R (discKer x 0) (Fintype.card I) := by
  classical
  let _ := (discParamMap i).toAlgebra
  set J := discKer x 0
  obtain ⟨N, g, hg, hc⟩ := exists_chart_cover hi
  choose V A hAr hAa f t ψ hV hρ hmem hf hcompl hbij using hc
  have hmem' : ∀ j e (p : Spec (discRing x)), J ^ e ≤ p.asIdeal →
      discParamMap i (g j) ∉ p.asIdeal → p ∈ V j := fun j e p hp hgp =>
    hmem j p (p.isPrime.le_of_pow_le hp) hgp
  have hband : IsBandIdeal R
      Γ(Spec (discRing x), show (Spec (discRing x)).Opens from ClassicalLanglands.puncturedDisc x)
      J := hi.isBandIdeal
  have hexists : ∀ m : Ideal R, m ≠ ⊤ → ∃ j, g j ∉ m := fun m hm => by
    by_contra hne
    push Not at hne
    exact hm (top_unique (hg.ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 hne))))
  refine ⟨hband.finite_quotient, hband.projective_quotient, fun e p => ?_, fun m hm E => ?_⟩
  · obtain ⟨j, hj⟩ := hexists p.asIdeal p.isPrime.ne_top
    let := hAr j
    let := hAa j
    let Rg := Localization.Away (g j)
    let T := Γ(Spec (discRing x), V j)
    let : Algebra (A j) T := (ψ j).toAlgebra
    let : Algebra Rg T := ((ψ j).comp (algebraMap Rg (A j))).toAlgebra
    let : Algebra R T := ((algebraMap (discRing x) T).comp (discParamMap i)).toAlgebra
    have : IsScalarTower R (discRing x) T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower R Rg T :=
      IsScalarTower.of_algebraMap_eq fun r => (DFunLike.congr_fun (hρ j) r).symm
    have : IsScalarTower Rg (A j) T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hu : IsUnit (algebraMap R T (g j)) := by
      rw [IsScalarTower.algebraMap_apply R Rg T]
      exact (IsLocalization.Away.algebraMap_isUnit (g j)).map _
    have hloc : IsLocalizedModule (Submonoid.powers (g j))
        (quotientToChart (R := R) (hf j) e) := by
      refine isLocalizedModule_quotientToChart (hf j) hu e (fun y => ?_) fun s hs => ?_
      · obtain ⟨M, s, hs⟩ := (hV j).exists_pow_mul_sub_mem (hmem' j e) y
        refine ⟨M, s, ?_⟩
        rw [← Ideal.span_singleton_pow, ← hf j, ← Ideal.map_pow, map_pow,
          IsScalarTower.algebraMap_apply R (discRing x) T]
        exact hs
      · rw [← Ideal.span_singleton_pow, ← hf j, ← Ideal.map_pow] at hs
        obtain ⟨M, hM⟩ := IsAffineOpen.exists_pow_mul_mem (hmem' j e) hs
        exact ⟨M, by rw [map_pow]; exact hM⟩
    have hbc := IsLocalizedModule.isBaseChange (Submonoid.powers (g j)) Rg
      (quotientToChart (R := R) (hf j) e)
    obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R Rg)) := by
      rw [PrimeSpectrum.localization_away_comap_range Rg (g j)]
      exact hj
    have : Nontrivial Rg := q.nontrivial
    obtain ⟨ε⟩ := (hcompl j).nonempty_quotientEquiv (R := Rg) e
    let σ := hbc.equiv ≪≫ₗ ε.symm ≪≫ₗ (LinearEquiv.ofBijective _ (hbij j e)).symm ≪≫ₗ
      degreeLTEquiv Rg (e * Fintype.card I)
    have := hband.finite_quotient e
    have := hband.projective_quotient e
    rw [← hq, ← Module.rankAtStalk_baseChange, Module.rankAtStalk_eq_of_equiv σ,
      Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id,
      Module.finrank_fin_fun]
  · obtain ⟨j, hj⟩ := hexists m hm.ne_top
    let := hAr j
    let := hAa j
    let Rg := Localization.Away (g j)
    let T := Γ(Spec (discRing x), V j)
    let : Algebra (A j) T := (ψ j).toAlgebra
    let : Algebra R (A j) := ((algebraMap Rg (A j)).comp (algebraMap R Rg)).toAlgebra
    let : Algebra R T := ((algebraMap (discRing x) T).comp (discParamMap i)).toAlgebra
    have : IsScalarTower R (discRing x) T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower R Rg (A j) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower R (A j) T :=
      IsScalarTower.of_algebraMap_eq fun r => (DFunLike.congr_fun (hρ j) r).symm
    obtain ⟨M, x₀, hx₀⟩ := (hV j).exists_pow_mul_sub_mem (hmem' j E) (ψ j (t j))
    have hJT : (J ^ E).map (algebraMap (discRing x) T) = Ideal.span {ψ j (f j) ^ E} := by
      rw [Ideal.map_pow, hf j, Ideal.span_singleton_pow]
    rw [hJT] at hx₀
    change algebraMap R T (g j) ^ M * _ - _ ∈ _ at hx₀
    refine ⟨x₀, fun s => ?_⟩
    -- on the chart `s` is a polynomial in the coordinate over the localised parameters
    obtain ⟨a, ha⟩ := (hcompl j).surjective E (algebraMap (discRing x) T s)
    obtain ⟨⟨p, _⟩, hp⟩ := (hbij j E).2 (Ideal.Quotient.mk _ a)
    obtain ⟨_, ⟨M', rfl⟩, hint⟩ :=
      IsLocalization.integerNormalization_spec (Submonoid.powers (g j)) p
    set p' := IsLocalization.integerNormalization (Submonoid.powers (g j)) p
    let π := Ideal.Quotient.mk (Ideal.span {ψ j (f j) ^ E})
    let G := π (algebraMap R T (g j))
    let τ := π (ψ j (t j))
    have hy : π (ψ j (aeval (t j) p)) = π (algebraMap (discRing x) T s) := by
      refine Eq.trans ?_ (Ideal.Quotient.eq.2 ha).symm
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hp)
      refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2 ⟨ψ j b, ?_⟩)
      rw [← map_pow, ← map_mul, hb]
      exact map_sub _ _ _
    have hp' : aeval τ p' = G ^ M' * π (algebraMap (discRing x) T s) := by
      have h := congrArg (aeval (t j)) hint
      rw [aeval_map_algebraMap, ← algebraMap_smul Rg, map_smul, algebraMap_smul,
        Algebra.smul_def] at h
      have hG : G ^ M' = π (ψ j (algebraMap R (A j) (g j ^ M'))) :=
        (map_pow π _ _).symm.trans (congrArg π
          ((map_pow (algebraMap R T) _ _).symm.trans (DFunLike.congr_fun (hρ j) _).symm))
      rw [hG, ← hy, ← map_mul π, ← map_mul (ψ j), ← h]
      exact aeval_algHom_apply ((Ideal.Quotient.mkₐ R (Ideal.span {ψ j (f j) ^ E})).comp
        (IsScalarTower.toAlgHom R (A j) T)) (t j) p'
    have hx : π (algebraMap (discRing x) T x₀) =
        algebraMap R (T ⧸ Ideal.span {ψ j (f j) ^ E}) (g j ^ M) * τ := by
      refine (Ideal.Quotient.eq.2 ?_).symm.trans (map_mul π _ _)
      rw [map_pow]
      exact hx₀
    let n := M' + M * p'.natDegree
    -- so a multiple of `s` by a power of `g j` is one in `x₀`
    have hz : π (algebraMap (discRing x) T (algebraMap R (discRing x) (g j ^ n) * s -
        aeval x₀ (p'.scaleRoots (g j ^ M)))) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero, map_mul, map_mul,
        ← IsScalarTower.algebraMap_apply R (discRing x) T]
      refine Eq.trans ?_ (aeval_algHom_apply ((Ideal.Quotient.mkₐ R _).comp
        (IsScalarTower.toAlgHom R (discRing x) T)) x₀ _)
      change _ = aeval (π (algebraMap (discRing x) T x₀)) _
      rw [hx, aeval_def, scaleRoots_eval₂_mul, ← aeval_def, hp']
      change π (algebraMap R T (g j ^ n)) * _ = π (algebraMap R T (g j ^ M)) ^ p'.natDegree * _
      simp only [map_pow, map_mul, n, G, pow_add, pow_mul]
      ring
    -- and powers of `g j` are invertible modulo `m`
    obtain ⟨v, hv⟩ : ∃ v, v * g j - 1 ∈ m := by
      obtain ⟨v, b, hb, hvb⟩ := hm.exists_inv (show g j ∉ m from hj)
      exact ⟨v, by rw [show v * g j - 1 = -b by linear_combination hvb]; exact neg_mem hb⟩
    let ρ := Ideal.Quotient.mk (J ^ E ⊔ m.map (algebraMap R (discRing x)))
    have hone : ∀ l : ℕ, ρ (algebraMap R (discRing x) (v ^ l * g j ^ l)) = 1 := fun l => by
      rw [← map_one ρ, ← map_one (algebraMap R (discRing x)), ← mul_pow]
      refine Ideal.Quotient.eq.2 (Ideal.mem_sup_right ?_)
      rw [← map_sub]
      refine Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.1 ?_)
      rw [map_pow, Ideal.Quotient.eq.2 hv, map_one, one_pow]
    refine ⟨C (v ^ n) * p'.scaleRoots (g j ^ M), Ideal.Quotient.eq.1 ?_⟩
    obtain ⟨L, hL⟩ := IsAffineOpen.exists_pow_mul_mem (hmem' j E)
      (hJT ▸ Ideal.Quotient.eq_zero_iff_mem.1 hz)
    rw [map_mul, aeval_C]
    change ρ s = ρ (algebraMap R (discRing x) (v ^ n) * _)
    have h0 : ρ (algebraMap R (discRing x) (g j ^ L)) *
        ρ (algebraMap R (discRing x) (g j ^ n) * s - aeval x₀ (p'.scaleRoots (g j ^ M))) = 0 := by
      rw [← map_mul, map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left hL)
    have h1 := congrArg (ρ (algebraMap R (discRing x) (v ^ L)) * ·) h0
    simp only [mul_zero, ← mul_assoc, ← map_mul, hone, one_mul, map_sub, sub_eq_zero] at h1
    rw [← one_mul (ρ s), ← hone n, ← map_mul, map_mul ρ (algebraMap R (discRing x) (v ^ n)), ← h1]
    simp only [map_mul, mul_assoc]

end LanglandsSpectral

end
