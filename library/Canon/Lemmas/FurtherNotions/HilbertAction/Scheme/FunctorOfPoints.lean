import Canon.Lemmas.AlgebraicGeometry.AlgebraPoints
import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.PointFlags

/-!
# The functor of points of the spaces of flags

The morphisms from the spectrum of an algebra `A` to the space of flags are the flags of ideals of
`A[y, x]` with locally free quotients.  So the space for `s = {n}` is the Hilbert scheme of `n`
points of the plane, and that for `s = {n, n + 1}` is the nested Hilbert scheme.

## Main definitions and results

* `Supplements.HilbertKTheory.flagEquiv`: the flag of a morphism.
* `Supplements.HilbertKTheory.flagEquiv_specMap_comp`: it is natural in the algebra.
* `Supplements.HilbertKTheory.flagEquiv_chartPoint`: the flags of the points of the charts.
* `Supplements.HilbertKTheory.hilbertEquiv`: the case of one ideal.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Supplements.HilbertKTheory

open ComplementaryLemmas ComplementaryLemmas.CameralPresentation Functions SpecAction

attribute [local instance] semilatticeSupChartSet

variable {s : Finset ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  {M N : ChartSet s}

/-! ### Points of charts -/

/-- The point of the space of flags given by a point of a chart. -/
def chartPoint (g : Functions M.1 →ₐ[ℂ] A) : specOver ℂ A ⟶ flagOver s :=
  specMap (A := (chartRings s).obj M) g ≫ GluedSpectra.inclOver (chartRings s) ℂ M

theorem specMap_comp_chartPoint (φ : A →ₐ[ℂ] B) (g : Functions M.1 →ₐ[ℂ] A) :
    specMap φ ≫ chartPoint g = chartPoint (φ.comp g) :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (specMap_comp _ _).symm)

theorem chartPoint_comp_res (h : M ≤ N) (g : Functions N.1 →ₐ[ℂ] A) :
    chartPoint (M := M) (g.comp (res h)) = chartPoint g :=
  (congrArg (· ≫ _) (specMap_comp _ _)).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (GluedSpectra.specMap_inclOver (chartRings s) ℂ h)))

/-- Points of charts agree exactly if they have the same flag of ideals. -/
theorem chartPoint_eq_iff {g : Functions M.1 →ₐ[ℂ] A} {g' : Functions N.1 →ₐ[ℂ] A} :
    chartPoint g = chartPoint g' ↔ pointFlag g = pointFlag g' := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨c, h1, h2⟩ := GluedSpectra.exists_point_sup (chartRings s) ℂ h
    obtain ⟨k, rfl⟩ := specMap_bijective.2 c
    rw [← specMap_comp] at h1 h2
    rw [← specMap_bijective.1 h1, ← specMap_bijective.1 h2]
    exact (pointFlag_comp_res le_sup_left k).trans (pointFlag_comp_res le_sup_right k).symm
  · obtain ⟨k, hk⟩ := exists_pointFlag_eq (M := M ⊔ N) (I := pointFlag g) fun C n hC => by
      rcases Finset.mem_union.1 C.2 with hM | hN
      · exact hasMonomialBasis_pointFlag g ⟨C.1, hM⟩ hC
      · exact h ▸ hasMonomialBasis_pointFlag g' ⟨C.1, hN⟩ hC
    have h1 := pointFlag_injective ((pointFlag_comp_res le_sup_left k).trans hk)
    have h2 := pointFlag_injective ((pointFlag_comp_res le_sup_right k).trans (hk.trans h))
    rw [← h1, ← h2, chartPoint_comp_res, chartPoint_comp_res]

/-- Near every point of the spectrum a morphism to the space of flags lands in a chart. -/
theorem exists_chartPoint_away (f : specOver ℂ A ⟶ flagOver s) (p : PrimeSpectrum A) :
    ∃ a ∉ p.asIdeal, ∃ (M : ChartSet s) (g : Functions M.1 →ₐ[ℂ] Localization.Away a),
      chartPoint g = specMap (IsScalarTower.toAlgHom ℂ A (Localization.Away a)) ≫ f := by
  obtain ⟨a, ha, M, c, hc⟩ :=
    exists_away_comp_eq (GluedSpectra.isOverCover_inclOver (chartRings s) ℂ) f p
  obtain ⟨g, rfl⟩ := specMap_bijective.2 c
  exact ⟨a, ha, M, g, hc⟩

/-! ### The flag of a morphism -/

/-- The flag `I` is that of the morphism `f`: over every algebra the points of charts that agree
with `f` are those with the flag `I`. -/
def IsFlagOf (I : IdealFlag s A) (f : specOver ℂ A ⟶ flagOver s) : Prop :=
  ∀ ⦃B : Type⦄ [CommRing B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (M : ChartSet s)
    (g : Functions M.1 →ₐ[ℂ] B), chartPoint g = specMap φ ≫ f ↔ pointFlag g = I.map φ

/-- It suffices that the flag and the morphism agree on a cover. -/
theorem isFlagOf_of_cover {f : specOver ℂ A ⟶ flagOver s} {I : IdealFlag s A} {t : Set A}
    (ht : Ideal.span t = ⊤) (h : ∀ a ∈ t, ∃ (N : ChartSet s)
      (g : Functions N.1 →ₐ[ℂ] Localization.Away a),
        chartPoint g = specMap (IsScalarTower.toAlgHom ℂ A (Localization.Away a)) ≫ f ∧
          pointFlag g = I.map (algebraMap A (Localization.Away a))) :
    IsFlagOf I f := fun B _ _ φ M g => by
  have ht' : Ideal.span (φ '' t) = ⊤ := by
    rw [← Ideal.map_span, ht, Ideal.map_top]
  rw [hom_eq_iff_of_cover ht', IdealFlag.eq_iff_of_cover ht', Set.forall_mem_image,
    Set.forall_mem_image]
  refine forall₂_congr fun a ha => ?_
  obtain ⟨N, g', h3, h4⟩ := h a ha
  let r : B →ₐ[ℂ] Localization.Away (φ a) := IsScalarTower.toAlgHom ℂ B (Localization.Away (φ a))
  let ψ : Localization.Away a →ₐ[ℂ] Localization.Away (φ a) := IsLocalization.Away.mapₐ _ _ φ a
  have hψ : ψ.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away a)) = r.comp φ :=
    AlgHom.ext fun x => by simp [ψ, r, IsLocalization.Away.mapₐ_apply, IsLocalization.Away.map]
  have e1 : specMap r ≫ specMap φ ≫ f = chartPoint (ψ.comp g') := by
    rw [← specMap_comp_chartPoint, h3, ← Category.assoc, ← Category.assoc, ← specMap_comp,
      ← specMap_comp, hψ]
  have e2 : (I.map φ).map (algebraMap B (Localization.Away (φ a))) = pointFlag (ψ.comp g') := by
    refine Eq.trans ?_ (map_pointFlag ψ g')
    rw [h4, IdealFlag.map_map, IdealFlag.map_map]
    exact congrArg (I.map ·) (congrArg AlgHom.toRingHom hψ).symm
  exact (Eq.congr (specMap_comp_chartPoint r g) e1).trans
    (chartPoint_eq_iff.trans (Eq.congr (map_pointFlag r g) e2).symm)

theorem IsFlagOf.flag_unique {f : specOver ℂ A ⟶ flagOver s} {I J : IdealFlag s A}
    (hI : IsFlagOf I f) (hJ : IsFlagOf J f) : I = J := by
  obtain ⟨t, ht, h⟩ := exists_finset_span_eq_top (exists_chartPoint_away f)
  refine (IdealFlag.eq_iff_of_cover ht).2 fun a ha => ?_
  obtain ⟨M, g, hg⟩ := h a ha
  have h1 := (hI (IsScalarTower.toAlgHom ℂ A (Localization.Away a)) M g).1 hg
  have h2 := (hJ (IsScalarTower.toAlgHom ℂ A (Localization.Away a)) M g).1 hg
  rw [IsScalarTower.coe_toAlgHom] at h1 h2
  exact h1.symm.trans h2

theorem IsFlagOf.hom_unique {f f' : specOver ℂ A ⟶ flagOver s} {I : IdealFlag s A}
    (hf : IsFlagOf I f) (hf' : IsFlagOf I f') : f = f' := by
  obtain ⟨t, ht, h⟩ := exists_finset_span_eq_top (exists_pointFlag_away I)
  refine (hom_eq_iff_of_cover ht).2 fun a ha => ?_
  obtain ⟨M, g, hg⟩ := h a ha
  rw [← IsScalarTower.coe_toAlgHom ℂ] at hg
  exact ((hf _ M g).2 hg).symm.trans ((hf' _ M g).2 hg)

/-- Every flag of ideals is that of a morphism. -/
theorem exists_hom_isFlagOf (I : IdealFlag s A) : ∃ f, IsFlagOf I f := by
  obtain ⟨t, ht, h⟩ := exists_finset_span_eq_top (exists_pointFlag_away I)
  choose M g hg using fun a : (t : Set A) => h a.1 a.2
  obtain ⟨f, hf⟩ := (isOverCover_specMap (k := ℂ) ht).exists_desc (fun a => chartPoint (g a))
    fun a b T x y hxy => hom_ext_of_points fun R _ _ z => by
      obtain ⟨α, hα⟩ := specMap_bijective.2 (z ≫ x)
      obtain ⟨β, hβ⟩ := specMap_bijective.2 (z ≫ y)
      have h1 : α.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away a.1)) =
          β.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away b.1)) := specMap_bijective.1 (by
        rw [specMap_comp, specMap_comp, hα, hβ, Category.assoc, hxy, Category.assoc])
      rw [← Category.assoc, ← Category.assoc, ← hα, ← hβ, specMap_comp_chartPoint,
        specMap_comp_chartPoint, chartPoint_eq_iff]
      refine (map_pointFlag α (g a)).symm.trans (Eq.trans ?_ (map_pointFlag β (g b)))
      rw [hg, hg, IdealFlag.map_map, IdealFlag.map_map]
      exact congrArg (I.map ·) (congrArg AlgHom.toRingHom h1)
  exact ⟨f, isFlagOf_of_cover ht fun a ha =>
    ⟨M ⟨a, ha⟩, g ⟨a, ha⟩, (hf ⟨a, ha⟩).symm, hg ⟨a, ha⟩⟩⟩

/-- The flags of a morphism on two open sets agree on the intersection. -/
theorem map_pointFlag_eq {f : specOver ℂ A ⟶ flagOver s} {a b : A}
    {g : Functions M.1 →ₐ[ℂ] Localization.Away a} {g' : Functions N.1 →ₐ[ℂ] Localization.Away b}
    (hg : chartPoint g = specMap (IsScalarTower.toAlgHom ℂ A (Localization.Away a)) ≫ f)
    (hg' : chartPoint g' = specMap (IsScalarTower.toAlgHom ℂ A (Localization.Away b)) ≫ f)
    {R : Type} [CommRing R] {α : Localization.Away a →+* R} {β : Localization.Away b →+* R}
    (h : α.comp (algebraMap A _) = β.comp (algebraMap A _)) :
    (pointFlag g).map α = (pointFlag g').map β := by
  let _ : Algebra ℂ R := (α.comp (algebraMap ℂ _)).toAlgebra
  let α' : Localization.Away a →ₐ[ℂ] R := ⟨α, fun _ => rfl⟩
  let β' : Localization.Away b →ₐ[ℂ] R := ⟨β, fun c => by
    have h1 := RingHom.congr_fun h (algebraMap ℂ A c)
    rw [RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply] at h1
    exact h1.symm⟩
  refine (map_pointFlag α' g).trans (Eq.trans (chartPoint_eq_iff.1 ?_) (map_pointFlag β' g').symm)
  rw [← specMap_comp_chartPoint, ← specMap_comp_chartPoint, hg, hg', ← Category.assoc,
    ← Category.assoc, ← specMap_comp, ← specMap_comp]
  exact congrArg (specMap · ≫ f) (AlgHom.ext fun x => RingHom.congr_fun h x)

/-- Every morphism to the space of flags has a flag of ideals. -/
theorem exists_isFlagOf (f : specOver ℂ A ⟶ flagOver s) : ∃ I, IsFlagOf I f := by
  obtain ⟨t, ht, h⟩ := exists_finset_span_eq_top (exists_chartPoint_away f)
  choose M g hg using fun a : t => h a.1 a.2
  choose I hI using fun n : s => exists_ideal_map_eq (fun a : t => (pointFlag (g a)).1 n)
    fun a b B _ α β hαβ => congrFun (congrArg Subtype.val (map_pointFlag_eq (hg a) (hg b) hαβ)) n
  have hcol (n : s) : IsOfColength n (I n) := isOfColength_iff.2 fun p => by
    obtain ⟨a, ha, hp⟩ := exists_notMem_of_span_eq_top ht p
    obtain ⟨C, hC⟩ := exists_card_eq (M ⟨a, ha⟩) n
    refine ⟨a, hp, C.1, hC, ?_⟩
    rw [hI n ⟨a, ha⟩]
    exact hasMonomialBasis_pointFlag _ C hC
  have hle : Antitone I := fun n n' h1 => le_of_map_le ht fun a ha => by
    rw [hI n ⟨a, ha⟩, hI n' ⟨a, ha⟩]
    exact (pointFlag (g ⟨a, ha⟩)).2.1 h1
  let J : IdealFlag s A := ⟨I, hle, hcol⟩
  have hmap (a : t) : pointFlag (g a) = J.map (algebraMap A (Localization.Away a.1)) :=
    Subtype.ext (funext fun n => (hI n a).symm)
  exact ⟨J, isFlagOf_of_cover ht fun a ha =>
    ⟨M ⟨a, ha⟩, g ⟨a, ha⟩, hg ⟨a, ha⟩, hmap ⟨a, ha⟩⟩⟩

/-- **The space of flags represents the flags of ideals**: the morphisms from the spectrum of an
algebra `A` are the flags of ideals of `A[y, x]` with locally free quotients. -/
def flagEquiv : (specOver ℂ A ⟶ flagOver s) ≃ IdealFlag s A where
  toFun f := (exists_isFlagOf f).choose
  invFun I := (exists_hom_isFlagOf I).choose
  left_inv f := (exists_hom_isFlagOf _).choose_spec.hom_unique (exists_isFlagOf f).choose_spec
  right_inv I := (exists_isFlagOf _).choose_spec.flag_unique (exists_hom_isFlagOf I).choose_spec

theorem isFlagOf_flagEquiv (f : specOver ℂ A ⟶ flagOver s) : IsFlagOf (flagEquiv f) f :=
  (exists_isFlagOf f).choose_spec

/-- The flag of a morphism is natural in the algebra. -/
theorem flagEquiv_specMap_comp (φ : A →ₐ[ℂ] B) (f : specOver ℂ A ⟶ flagOver s) :
    flagEquiv (specMap φ ≫ f) = (flagEquiv f).map φ :=
  (isFlagOf_flagEquiv _).flag_unique fun C _ _ ψ M g => by
    have h := isFlagOf_flagEquiv f (ψ.comp φ) M g
    rw [specMap_comp, Category.assoc] at h
    exact h.trans (Eq.congr_right (IdealFlag.map_map (φ : A →+* B) (ψ : B →+* C) _).symm)

/-- The flag of a point of a chart has the members of the chart as bases. -/
theorem flagEquiv_chartPoint (g : Functions M.1 →ₐ[ℂ] A) :
    flagEquiv (chartPoint g) = pointFlag g :=
  (isFlagOf_flagEquiv _).flag_unique fun _ _ _ φ _ _ =>
    (Eq.congr_right (specMap_comp_chartPoint φ g)).trans
      (chartPoint_eq_iff.trans (Eq.congr_right (map_pointFlag φ g).symm))

/-- **The Hilbert scheme of `n` points of the plane**: the morphisms from the spectrum of an algebra
`A` are the ideals of `A[y, x]` with a locally free quotient of rank `n`. -/
def hilbertEquiv (n : ℕ) : (specOver ℂ A ⟶ flagOver {n}) ≃
    {I : Ideal (MvPolynomial (Fin 2) A) // IsOfColength n I} :=
  flagEquiv.trans
    { toFun I := ⟨I.1 ⟨n, Finset.mem_singleton_self n⟩, I.2.2 _⟩
      invFun I := ⟨fun _ => I.1, fun _ _ _ => le_rfl, fun m => by
        rw [Finset.mem_singleton.1 m.2]
        exact I.2⟩
      left_inv I := Subtype.ext (funext fun m => congrArg I.1
        (Subtype.ext (Finset.mem_singleton.1 m.2).symm))
      right_inv _ := rfl }

end Supplements.HilbertKTheory

end
