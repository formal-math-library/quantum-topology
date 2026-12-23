import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.ChartTransport
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Coordinate charts of a smooth curve

A smooth curve over a ring is covered by affine opens with an étale coordinate. Two transports in
two charts that extend the same first order data agree on pairs of points lying in both.

## Main results

* `DeRhamCrystal.exists_coordinateChart`: the charts cover.
* `DeRhamCrystal.exists_away`: localisations of the values land in a given open.
* `DeRhamCrystal.Transport.map_eq_of_extends`: agreement of the transports of two charts.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag)

namespace DeRhamCrystal

variable {k : Type u} [CommRing k] {X Z Z' : Over (Spec (CommRingCat.of k))}

/-- An affine open subscheme of `X` with an étale coordinate. -/
def IsCoordinateChart {S : Type u} [CommRing S] [Algebra k S]
    (j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X) : Prop :=
  IsOpenImmersion j.left ∧ ∃ φ : Polynomial k →ₐ[k] S, φ.toRingHom.Etale

/-- **Every point of a smooth curve lies in a chart with an étale coordinate.** -/
theorem exists_coordinateChart [SmoothOfRelativeDimension 1 X.hom] (x : X.left) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S)
      (j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X),
      IsCoordinateChart j ∧ x ∈ Set.range j.left := by
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (TopologicalSpace.Opens.mem_top x)
  let g : CommRingCat.of k ⟶ Γ(X.left, V) :=
    (Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appLE ⊤ V (fun _ _ => trivial)
  let _ : Algebra k Γ(X.left, V) := g.hom.toAlgebra
  have hι : hV.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, V))) := by
    change _ = Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appLE ⊤ V _)
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
    exact (IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top _) hV _).symm
  obtain ⟨s, hs, hsm⟩ := HasRingHomProperty.appLE (P := @SmoothOfRelativeDimension 1) X.hom
    inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ (fun _ _ => trivial)
  obtain ⟨y, hy⟩ : x ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hxV
  obtain ⟨t, ht, hty⟩ : ∃ t ∈ s, t ∉ y.asIdeal := by
    by_contra! h
    exact y.isPrime.ne_top (top_le_iff.1 (hs ▸ Ideal.span_le.2 h))
  let ι : (Spec (.of Γ(X.left, V))).asOver (Spec (.of k)) ⟶ X := Over.homMk hV.fromSpec hι
  let loc := algHomEquivSpec (IsScalarTower.toAlgHom k Γ(X.left, V) (Localization.Away t))
  have : IsOpenImmersion ι.left := inferInstanceAs (IsOpenImmersion hV.fromSpec)
  have := isOpenImmersion_algHomEquivSpec_away (k := k) t
  refine ⟨Localization.Away t, inferInstance, inferInstance, loc ≫ ι,
    ⟨inferInstanceAs (IsOpenImmersion (loc.left ≫ ι.left)), ?_⟩, ?_⟩
  · have h₁ : (((algebraMap Γ(X.left, V) (Localization.Away t)).comp
        (X.hom.appLE ⊤ V fun _ _ => trivial).hom).comp
          (Scheme.ΓSpecIso (.of k)).inv.hom).IsStandardSmoothOfRelativeDimension (1 + 0) :=
      RingHom.IsStandardSmoothOfRelativeDimension.comp (hsm t ht)
        (RingHom.IsStandardSmoothOfRelativeDimension.equiv
          (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv)
    rw [RingHom.comp_assoc, show (algebraMap Γ(X.left, V) (Localization.Away t)).comp
        ((X.hom.appLE ⊤ V fun _ _ => trivial).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom) =
        algebraMap k (Localization.Away t) from
          (IsScalarTower.algebraMap_eq k Γ(X.left, V) (Localization.Away t)).symm,
      RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at h₁
    obtain ⟨ψ, hψ⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 k
      (Localization.Away t)
    let e₁ : Polynomial k ≃ₐ[k] MvPolynomial (Fin 1) k :=
      ((MvPolynomial.renameEquiv k (Equiv.ofUnique (Fin 1) PUnit.{1})).trans
        (MvPolynomial.uniqueAlgEquiv k PUnit.{1})).symm
    exact ⟨ψ.comp e₁.toAlgHom,
      RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective e₁.bijective) hψ⟩
  · obtain ⟨z, hz⟩ : y ∈ Set.range
        (PrimeSpectrum.comap (algebraMap Γ(X.left, V) (Localization.Away t))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away t) t]
      exact hty
    exact ⟨z, (congrArg hV.fromSpec hz).trans hy⟩

variable {S : Type u} [CommRing S] [Algebra k S]

/-- **Near every point of the spectrum of the values a point lands in a given chart.** -/
theorem exists_away (j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X) [IsOpenImmersion j.left]
    {T : Type u} [CommRing T] [Algebra k T] (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X)
    (x : PrimeSpectrum T) (hx : a.left x ∈ Set.range j.left) :
    ∃ r : T, r ∉ x.asIdeal ∧ ∃ f : S →ₐ[k] Localization.Away r, algHomEquivSpec f ≫ j =
      algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r)) ≫ a := by
  obtain ⟨_, ⟨r, rfl⟩, hxr, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show x ∈ a.left ⁻¹' Set.range j.left from hx)
      (j.left.isOpenEmbedding.isOpen_range.preimage a.left.continuous)
  refine ⟨r, hxr, exists_algHom_comp_eq j _ ?_⟩
  rintro _ ⟨z, rfl⟩
  refine hsub ?_
  have hz : PrimeSpectrum.comap (algebraMap T (Localization.Away r)) z ∈
      Set.range (PrimeSpectrum.comap (algebraMap T (Localization.Away r))) := ⟨z, rfl⟩
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r] at hz
  exact hz

/-- Rigidity in a coordinate chart, for restrictions of transports. -/
theorem Transport.map_comp_of_firstOrder_chart [Algebra ℚ k] [IsSeparated X.hom]
    {π : Z ⟶ X} {π' : Z' ⟶ X} [IsAffineHom π.left] [IsAffineHom π'.left]
    {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X} (hj : IsCoordinateChart j)
    (τ : Transport π (IsCloseIn j)) (τ' : Transport π' (IsCloseIn j)) (f : Z ⟶ Z')
    (hf : f ≫ π' = π)
    (h₁ : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X) (p),
      p ≫ π = c ≫ firstSnd X → ∀ h h', τ'.map (p ≫ f) (c ≫ firstFst X) h' =
        τ.map p (c ≫ firstFst X) h ≫ f)
    {T : Type u} [CommRing T] [Algebra k T] (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z) (b)
    (h : IsCloseIn j T (p ≫ π) b) (h') :
    τ'.map (p ≫ f) b h' = τ.map p b h ≫ f := by
  obtain ⟨hopen, φ, hφ⟩ := hj
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k (Polynomial k) S := .of_algebraMap_eq fun r => (φ.commutes r).symm
  have : Algebra.Etale (Polynomial k) S := hφ
  have : Algebra.FiniteType k S := Algebra.FiniteType.trans (S := Polynomial k) inferInstance
    inferInstance
  exact τ.map_comp_of_firstOrder τ' f hf h₁ p b h h'

/-- Existence in a coordinate chart. -/
theorem FirstTransport.exists_transport_chart [Algebra ℚ k] [IsSeparated X.hom] {π : Z ⟶ X}
    [IsAffineHom π.left] (τ₁ : FirstTransport π)
    {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X} (hj : IsCoordinateChart j) :
    ∃ τ : Transport π (IsCloseIn j), τ.Extends τ₁ := by
  obtain ⟨hopen, φ, hφ⟩ := hj
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k (Polynomial k) S := .of_algebraMap_eq fun r => (φ.commutes r).symm
  have : Algebra.Etale (Polynomial k) S := hφ
  have : Algebra.FiniteType k S := Algebra.FiniteType.trans (S := Polynomial k) inferInstance
    inferInstance
  exact τ₁.exists_transport

/-- **The transports of two charts agree where both are defined.** -/
theorem Transport.map_eq_of_extends [Algebra ℚ k] [IsSeparated X.hom] {π : Z ⟶ X}
    [IsAffineHom π.left] {τ₁ : FirstTransport π} {S' : Type u} [CommRing S'] [Algebra k S']
    {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X} (hj : IsCoordinateChart j)
    {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ X} (hj' : IsCoordinateChart j')
    (τ : Transport π (IsCloseIn j)) (hτ : τ.Extends τ₁)
    (τ' : Transport π (IsCloseIn j')) (hτ' : τ'.Extends τ₁)
    {T : Type u} [CommRing T] [Algebra k T] (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z) (b)
    (h : IsCloseIn j T (p ≫ π) b) (h' : IsCloseIn j' T (p ≫ π) b) :
    τ.map p b h = τ'.map p b h' := by
  have := hj.1
  have := hj'.1
  obtain ⟨hc, f, hf⟩ := h
  obtain ⟨-, f', hf'⟩ := h'
  refine hom_ext_away fun x => ?_
  let y : PrimeSpectrum S := (algHomEquivSpec f).left x
  have hy : j.left y ∈ Set.range j'.left := by
    change (algHomEquivSpec f ≫ j).left x ∈ _
    rw [hf, ← hf']
    exact ⟨(algHomEquivSpec f').left x, rfl⟩
  obtain ⟨s, hsy, ψ, hψ⟩ := exists_away j' j y hy
  let loc := IsScalarTower.toAlgHom k S (Localization.Away s)
  let j'' := algHomEquivSpec loc ≫ j
  have := isOpenImmersion_algHomEquivSpec_away (k := k) s
  have hj'' : IsCoordinateChart j'' := by
    obtain ⟨hopen, φ, hφ⟩ := hj
    refine ⟨inferInstanceAs (IsOpenImmersion ((algHomEquivSpec loc).left ≫ j.left)), loc.comp φ,
      RingHom.Etale.stableUnderComposition _ _ hφ ?_⟩
    exact (RingHom.etale_algebraMap.2 inferInstance :
      (algebraMap S (Localization.Away s)).Etale)
  refine ⟨f s, hsy, ?_⟩
  let ι := IsScalarTower.toAlgHom k T (Localization.Away (f s))
  let g : Localization.Away s →ₐ[k] Localization.Away (f s) :=
    IsLocalization.liftAlgHom (M := Submonoid.powers s) (f := ι.comp f) (by
      rintro ⟨_, n, rfl⟩
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (f s)).pow n)
  have hg : algHomEquivSpec g ≫ j'' = (algHomEquivSpec ι ≫ p) ≫ π := by
    have hgl : g.comp loc = ι.comp f := AlgHom.ext fun z => IsLocalization.lift_eq _ z
    rw [← algHomEquivSpec_comp_assoc, hgl, algHomEquivSpec_comp_assoc, hf, Category.assoc]
  have h'' : IsCloseIn j'' _ ((algHomEquivSpec ι ≫ p) ≫ π) (algHomEquivSpec ι ≫ b) :=
    ⟨by rw [Category.assoc]; exact hc.comp ι, g, hg⟩
  have hle : ∀ (T : Type u) [CommRing T] [Algebra k T] a b,
      IsCloseIn j'' T a b → IsCloseIn j T a b := fun T _ _ a b h => by
    obtain ⟨hc, g, rfl⟩ := h
    exact ⟨hc, g.comp loc, algHomEquivSpec_comp_assoc _ _ _⟩
  have hle' : ∀ (T : Type u) [CommRing T] [Algebra k T] a b,
      IsCloseIn j'' T a b → IsCloseIn j' T a b := fun T _ _ a b h => by
    obtain ⟨hc, g, rfl⟩ := h
    exact ⟨hc, g.comp ψ, by rw [algHomEquivSpec_comp_assoc, hψ]⟩
  change algHomEquivSpec ι ≫ _ = algHomEquivSpec ι ≫ _
  refine (τ.comp_map ι p b _ (hle _ _ _ h'')).trans
    (Eq.trans ?_ (τ'.comp_map ι p b _ (hle' _ _ _ h'')).symm)
  have key := (τ.restrict hle).map_comp_of_firstOrder_chart hj'' (τ'.restrict hle') (𝟙 Z)
    (Category.id_comp π) (fun c q hq k₁ k₂ => by
      refine Eq.trans ?_ (Category.comp_id _).symm
      refine ((τ'.restrict hle').map_congr (Category.comp_id q) rfl
        (h' := by simpa using k₂)).trans ?_
      exact (hτ' c q hq (hle' _ _ _ k₁)).trans (hτ c q hq (hle _ _ _ k₁)).symm)
    _ _ h'' (by rwa [Category.comp_id])
  exact (Category.comp_id _).symm.trans
    (key.symm.trans (τ'.map_congr (Category.comp_id _) rfl))

end DeRhamCrystal
