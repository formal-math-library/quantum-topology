import Canon.AlgebraicGeometry.GromovWitten.StableMap
import Canon.Lemmas.GromovWitten.BehrendFantechi.CurveCoordinates
import Canon.Lemmas.GromovWitten.BehrendFantechi.NodeFrame
import Canon.Lemmas.FurtherNotions.StableMap.ChartJets
import Canon.Lemmas.RingTheory.OpenOrbit
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Coordinates at the points of a family of stable maps

Each point of the total space of a family of curves with nodes is a smooth point of its fibre or a
node, and has coordinates accordingly: the fibre has an étale chart to the union of two axes there.

## Main results

* `GromovWitten.hasAxesChart_of_isPullback`: the charts of the fibre in an affine open part.
* `GromovWitten.exists_frame`: the coordinates.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits FurtherNotions.StableMap EtalePoint

namespace GromovWitten

/-- A point with an étale chart to the axes is below one of an algebra étale over both. -/
theorem exists_etale_point {F : Type} [CommRing F] [Algebra ℂ F] (x : F →ₐ[ℂ] ℂ)
    {y : Spec (.of F)} (hy : y.asIdeal = RingHom.ker x)
    (h : HasAxesChart (Spec.map (CommRingCat.ofHom (algebraMap ℂ F))) y) :
    ∃ (E : Type) (_ : CommRing E) (_ : Algebra ℂ E) (f : F →ₐ[ℂ] E) (g : AxesRing →ₐ[ℂ] E)
      (e : E →ₐ[ℂ] ℂ), f.toRingHom.Etale ∧ g.toRingHom.Etale ∧ e.comp f = x := by
  obtain ⟨E, _, _, f, g, q, hf, hg, hq, hqx⟩ := exists_etale_of_chart h
  have : Algebra.FiniteType ℂ E := by
    have h1 : (algebraMap ℂ E).FiniteType := by
      rw [← g.comp_algebraMap]
      exact RingHom.FiniteType.comp (.of_finitePresentation hg.finitePresentation)
        (RingHom.finiteType_algebraMap.2 inferInstance)
    exact RingHom.finiteType_algebraMap.1 h1
  obtain ⟨e, he⟩ := OpenOrbit.exists_eq_comp_of_mem_range_comap f x
    ⟨⟨q, hq⟩, PrimeSpectrum.ext (hqx.trans hy)⟩
  exact ⟨E, inferInstance, inferInstance, f, g, e, hf, hg, he.symm⟩

section Frame

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R] [Algebra ℂ R]

/-- A point of a fibre with an étale chart to the union of two axes has coordinates. -/
theorem exists_frame_of_etale (x : R →ₐ[ℂ] ℂ) {E : Type} [CommRing E] [Algebra ℂ E]
    {f : R ⧸ fibreIdeal A x →ₐ[ℂ] E} {g : AxesRing →ₐ[ℂ] E} {e : E →ₐ[ℂ] ℂ}
    (hf : f.toRingHom.Etale) (hg : g.toRingHom.Etale)
    (he : ∀ r, e (f (Ideal.Quotient.mk _ r)) = x r) :
    (∃ s, IsFibreCoordinate A x s) ∨ ∃ s w, IsNodeFrame A x s w := by
  let _ := f.toRingHom.toAlgebra
  let _ := g.toRingHom.toAlgebra
  have : IsScalarTower ℂ (R ⧸ fibreIdeal A x) E := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : IsScalarTower ℂ AxesRing E := .of_algebraMap_eq' g.comp_algebraMap.symm
  have : Algebra.Etale (R ⧸ fibreIdeal A x) E := hf
  have : Algebra.Etale AxesRing E := hg
  have hm : idealBelow (R ⧸ fibreIdeal A x) e = (RingHom.ker x).map (Ideal.Quotient.mk _) := by
    refine le_antisymm (fun q hq => ?_) (Ideal.map_le_iff_le_comap.2 fun r hr => (he r).trans hr)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Ideal.mem_map_of_mem _ ((he r).symm.trans hq)
  have hmem {r : R} (n : ℕ) : Ideal.Quotient.mk (fibreIdeal A x) r ∈ idealBelow _ e ^ n ↔
      r ∈ RingHom.ker x ^ n ⊔ fibreIdeal A x := by
    rw [hm, ← Ideal.map_pow, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' _
      Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  have hsub (r : R) :
      Ideal.Quotient.mk (fibreIdeal A x) (r - algebraMap ℂ R (x r)) ∈ idealBelow _ e :=
    (he _).trans (by simp)
  have hu {s : R} (h : ∀ z : R ⧸ fibreIdeal A x, Ideal.Quotient.mk _ s * z = 0 →
      ∃ g ∉ idealBelow _ e, g * z = 0) (r : R) (hr : s * r ∈ fibreIdeal A x) :
      ∃ u, x u ≠ 0 ∧ u * r ∈ fibreIdeal A x := by
    obtain ⟨g, hg, h⟩ := h (Ideal.Quotient.mk _ r)
      (by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.2 hr)
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
    exact ⟨g, fun h => hg ((he g).trans h),
      Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_mul]; exact h)⟩
  by_cases h0 : ∀ i, e (g (axesCoord i)) = 0
  · obtain ⟨s, hs, w, hw, h1, h2, h3, h4⟩ := exists_nodeFunctions (O := R ⧸ fibreIdeal A x) h0
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    refine .inr ⟨s, w, (he s).symm.trans hs, (he w).symm.trans hw, fun r => ?_, fun a b hab => ?_,
      (hmem 3).1 h3, hu h4⟩
    · obtain ⟨a, b, h⟩ := h1 _ (hsub r)
      exact ⟨a, b, (hmem 2).1 h⟩
    · exact h2 a b ((hmem 2).2 hab)
  · obtain ⟨i, hi⟩ := not_forall.1 h0
    obtain ⟨t, ht, h1, -, h4⟩ := exists_coordinate (O := R ⧸ fibreIdeal A x) e hi
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    refine .inl ⟨t, (he t).symm.trans ht, fun r => ?_, hu h4⟩
    obtain ⟨a, h⟩ := h1 _ (hsub r)
    exact ⟨a, (hmem 2).1 h⟩

end Frame

variable {A R : Type} [CommRing A] [CommRing R] [Algebra ℂ A] [Algebra A R] [Algebra ℂ R]
  [IsScalarTower ℂ A R] (x : R →ₐ[ℂ] ℂ)

/-- The functions on the fibre through a point are the base change. -/
theorem isPushout_fibreIdeal :
    IsPushout (CommRingCat.ofHom (algebraMap A R))
      (CommRingCat.ofHom (x.toRingHom.comp (algebraMap A R)))
      (CommRingCat.ofHom (Ideal.Quotient.mk (fibreIdeal A x)))
      (CommRingCat.ofHom (algebraMap ℂ (R ⧸ fibreIdeal A x))) := by
  have hmem (a : A) (ha : x (algebraMap A R a) = 0) : algebraMap A R a ∈ fibreIdeal A x :=
    Ideal.mem_map_of_mem _ ha
  refine ⟨⟨CommRingCat.hom_ext (RingHom.ext fun a => ?_)⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => CommRingCat.ofHom (Ideal.Quotient.lift _ s.inl.hom fun r hr => ?_))
    (fun s => rfl) (fun s => ?_) fun s m h₁ h₂ => ?_⟩⟩
  · refine Ideal.Quotient.eq.2 ?_
    have := hmem (a - algebraMap ℂ A (x (algebraMap A R a))) (by
      rw [map_sub, ← IsScalarTower.algebraMap_apply, map_sub, AlgHom.commutes]
      exact sub_self _)
    rw [map_sub, ← IsScalarTower.algebraMap_apply] at this
    exact this
  · have : fibreIdeal A x ≤ RingHom.ker s.inl.hom := by
      refine Ideal.map_le_iff_le_comap.2 fun a ha => ?_
      have h := congr($(s.condition) a)
      refine h.trans ?_
      change s.inr.hom (x (algebraMap A R a)) = 0
      rw [show x (algebraMap A R a) = 0 from ha, map_zero]
    exact this hr
  · refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    have h := congr($(s.condition) (algebraMap ℂ A c))
    change s.inl.hom (algebraMap ℂ R c) = s.inr.hom c
    rw [IsScalarTower.algebraMap_apply ℂ A R]
    refine h.trans ?_
    change s.inr.hom (x (algebraMap A R (algebraMap ℂ A c))) = _
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    rfl
  · refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext ?_)
    exact congrArg CommRingCat.Hom.hom h₁

/-- The points of the fibre of a family of curves in an affine open part. -/
theorem hasAxesChart_of_isPullback {C C₀ : Scheme.{0}} {π : C ⟶ Spec (.of A)} {i : C₀ ⟶ C}
    {r : C₀ ⟶ Spec (.of ℂ)} (h : IsPullback i r π
      (Spec.map (CommRingCat.ofHom (x.toRingHom.comp (algebraMap A R)))))
    (hC : ∀ c, HasAxesChart r c) (j : Spec (.of R) ⟶ C) [IsOpenImmersion j]
    (hj : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A R)))
    (y : Spec (.of (R ⧸ fibreIdeal A x))) :
    HasAxesChart (Spec.map (CommRingCat.ofHom (algebraMap ℂ (R ⧸ fibreIdeal A x)))) y := by
  have h₁ := isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_fibreIdeal (A := A) x)
  rw [← hj] at h₁
  let k := h.lift (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (fibreIdeal A x))) ≫ j)
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ (R ⧸ fibreIdeal A x))))
    ((Category.assoc _ _ _).trans h₁.w)
  have hk : k ≫ r = Spec.map (CommRingCat.ofHom (algebraMap ℂ (R ⧸ fibreIdeal A x))) :=
    h.lift_snd _ _ _
  have h₂ : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (fibreIdeal A x)))) k j i :=
    IsPullback.of_bot' h₁ h
  have : IsOpenImmersion k := MorphismProperty.of_isPullback h₂ ‹_›
  rw [← hk]
  exact HasAxesChart.comap k (hC _)

/-- **Coordinates at the points of a family of stable maps.**  A point of the total space over which
the fibre is a stable map is a smooth point of the fibre or a node. -/
theorem exists_frame {C C₀ : Scheme.{0}} {φ : C₀ ⟶ (projectiveLine ℂ).left} {g d : ℕ}
    (hφ : StatementNotions.GromovWitten.IsStableMap φ g d) {π : C ⟶ Spec (.of A)} {i : C₀ ⟶ C}
    (h : IsPullback i (φ ≫ (projectiveLine ℂ).hom) π
      (Spec.map (CommRingCat.ofHom (x.toRingHom.comp (algebraMap A R)))))
    (j : Spec (.of R) ⟶ C) [IsOpenImmersion j]
    (hj : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A R))) :
    (∃ s, IsFibreCoordinate A x s) ∨ ∃ s w, IsNodeFrame A x s w := by
  have hI : ∀ r ∈ fibreIdeal A x, x r = 0 := fun r hr =>
    (Ideal.map_le_iff_le_comap.2 fun a ha => ha : fibreIdeal A x ≤ RingHom.ker x) hr
  let y : R ⧸ fibreIdeal A x →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ _ x hI
  obtain ⟨E, _, _, f, g, e, hf, hg, he⟩ := exists_etale_point y
    (y := ⟨RingHom.ker y, RingHom.ker_isPrime _⟩) rfl
    (hasAxesChart_of_isPullback x h (fun c => hφ.exists_etale c) j hj _)
  exact exists_frame_of_etale x hf hg fun r => DFunLike.congr_fun he (Ideal.Quotient.mk _ r)

end GromovWitten
