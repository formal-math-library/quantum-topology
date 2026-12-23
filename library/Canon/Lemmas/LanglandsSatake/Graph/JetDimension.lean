/-
The dimension of the schemes of jets.
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.ArcDensity
import Canon.Lemmas.LanglandsSatake.Graph.JetDifferentials
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree

/-!
# The dimension of the schemes of jets

The jets of a principal open `D(f)` are the principal open of the constant term of `f` in the
jets.  Hence for `Spec H` smooth of relative dimension `d` over a field the scheme of jets of
order `m` is smooth of relative dimension `m * d`; for a group this is the dimension of the group
`Lᵐ G` through which the arc group acts on the bounded part of the affine Grassmannian.

## Main results

* `LanglandsSatake.nonempty_algEquiv_jetAlgebra_away`: jets of a principal open.
* `LanglandsSatake.smoothOfRelativeDimension_affineJetScheme`: the dimension.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.JetAlgebra
open scoped PowerSeries

namespace LanglandsSatake

/-- **The jets of a principal open are a principal open of the jets.** -/
theorem nonempty_algEquiv_jetAlgebra_away {k H : Type u} [CommRing k] [CommRing H] [Algebra k H]
    {m : ℕ} (hm : 0 < m) (f : H) :
    Nonempty (Localization.Away (coordinate f 0 : JetAlgebra k H m) ≃ₐ[k]
      JetAlgebra k (Localization.Away f) m) := by
  let H' := Localization.Away f
  let C := Localization.Away (coordinate f 0 : JetAlgebra k H m)
  let ι : H →ₐ[k] H' := IsScalarTower.toAlgHom k H H'
  obtain ⟨F, hF⟩ := JetAlgebra.exists_algHom (k := k) (H := H) (m := m)
    (fun a n => (coordinate (ι a) n : JetAlgebra k H' m))
    (fun a b n _ => by simp only [map_add, coordinate_add])
    (fun c a n _ => by simp only [map_smul, coordinate_smul])
    (fun n hn => by rw [map_one, coordinate_one hn])
    (fun a b n hn => by rw [map_mul, coordinate_mul _ _ hn])
  have hunit : IsUnit (F (coordinate f 0)) := by
    have h := coordinate_mul (k := k) (m := m) (algebraMap H H' f)
      (IsLocalization.Away.invSelf f) hm
    rw [IsLocalization.Away.mul_invSelf, coordinate_one hm, if_pos rfl,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h
    rw [hF f 0 hm]
    exact IsUnit.of_mul_eq_one _ h.symm
  let F' : C →ₐ[k] JetAlgebra k H' m :=
    IsLocalization.Away.liftAlgHom (coordinate f 0) (f := F) hunit
  have hF' : ∀ x, F' (algebraMap _ C x) = F x := fun x =>
    IsLocalization.Away.lift_eq (coordinate f 0) hunit x
  -- the universal jet over the localisation is a point of `H'`
  let I : Ideal C⟦X⟧ := Ideal.span {PowerSeries.X ^ m}
  have htrunc : ∀ {P Q : C⟦X⟧}, Ideal.Quotient.mk I P = Ideal.Quotient.mk I Q ↔
      ∀ n < m, PowerSeries.coeff n P = PowerSeries.coeff n Q := fun {P Q} => by
    rw [Ideal.Quotient.eq]
    change P - Q ∈ Ideal.span {_} ↔ _
    rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    simp only [map_sub, sub_eq_zero]
  let A : H → C⟦X⟧ := fun a => PowerSeries.mk fun n =>
    algebraMap (JetAlgebra k H m) C (coordinate a n)
  let ψ₀ : H →ₗ[k] C⟦X⟧ ⧸ I :=
    { toFun := fun a => Ideal.Quotient.mk I (A a)
      map_add' := fun a b => by
        rw [← map_add, htrunc]
        exact fun n _ => by simp [A, coordinate_add]
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← Ideal.Quotient.mkₐ_eq_mk k, ← map_smul,
          Ideal.Quotient.mkₐ_eq_mk, htrunc]
        exact fun n _ => by
          simp only [A, PowerSeries.coeff_mk, coordinate_smul, LinearMap.map_smul_of_tower]
          exact (IsScalarTower.toAlgHom k (JetAlgebra k H m) C).toLinearMap.map_smul c _ }
  let ψ : H →ₐ[k] C⟦X⟧ ⧸ I := AlgHom.ofLinearMap ψ₀
    (by
      change Ideal.Quotient.mk I (A 1) = _
      rw [← map_one (Ideal.Quotient.mk I), htrunc]
      exact fun n hn => by
        simp [A, coordinate_one hn, PowerSeries.coeff_one, apply_ite (algebraMap _ C)])
    fun a b => by
      change Ideal.Quotient.mk I (A (a * b)) = Ideal.Quotient.mk I (A a) * Ideal.Quotient.mk I (A b)
      rw [← map_mul, htrunc]
      exact fun n hn => by simp [A, coordinate_mul a b hn, PowerSeries.coeff_mul]
  have hψu : IsUnit (ψ f) := by
    refine IsUnit.map (Ideal.Quotient.mk I) (PowerSeries.isUnit_iff_constantCoeff.2 ?_)
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact IsLocalization.Away.algebraMap_isUnit _
  let ψ' : H' →ₐ[k] C⟦X⟧ ⧸ I := IsLocalization.Away.liftAlgHom f (f := ψ) hψu
  choose Ψ hΨ using fun a => Ideal.Quotient.mk_surjective (ψ' a)
  obtain ⟨G, hG⟩ := JetAlgebra.exists_of_truncated (k := k) (H := H') (m := m) Ψ
    (fun a b n hn => by
      rw [← map_add]
      exact htrunc.1 (by rw [map_add, hΨ, hΨ, hΨ, map_add]) n hn)
    (fun c a n hn => by
      rw [← LinearMap.map_smul_of_tower]
      refine htrunc.1 ?_ n hn
      rw [hΨ, map_smul, ← hΨ a]
      exact (map_smul (Ideal.Quotient.mkₐ k I) c (Ψ a)).symm)
    (fun n hn => htrunc.1 (by rw [hΨ, map_one, map_one]) n hn)
    (fun a b n hn => htrunc.1 (by rw [hΨ, map_mul, map_mul, hΨ, hΨ]) n hn)
  have hGF : ∀ a, ∀ n < m, G (coordinate (ι a) n) = algebraMap _ C (coordinate a n) :=
    fun a n hn => by
      rw [hG _ n hn, htrunc.1 ((hΨ (ι a)).trans (IsLocalization.Away.lift_eq f hψu a)) n hn]
      exact PowerSeries.coeff_mk _ _
  have h1 : G.comp F' = AlgHom.id k C := by
    refine AlgHom.coe_ringHom_injective
      (IsLocalization.ringHom_ext (Submonoid.powers (coordinate f 0 : JetAlgebra k H m))
        (RingHom.ext fun x => ?_))
    refine DFunLike.congr_fun (?_ : (G.comp F').comp (IsScalarTower.toAlgHom k _ C) =
      IsScalarTower.toAlgHom k _ C) x
    exact JetAlgebra.algHom_ext fun a n hn => by
      simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', hF', hF a n hn]
      exact hGF a n hn
  have h2 : F'.comp G = AlgHom.id k _ := by
    -- both sides give points of `H'` in truncated series that agree on `H`
    let I' : Ideal (JetAlgebra k H' m)⟦X⟧ := Ideal.span {PowerSeries.X ^ m}
    have htrunc' : ∀ {P Q : (JetAlgebra k H' m)⟦X⟧},
        Ideal.Quotient.mk I' P = Ideal.Quotient.mk I' Q ↔
          ∀ n < m, PowerSeries.coeff n P = PowerSeries.coeff n Q := fun {P Q} => by
      rw [Ideal.Quotient.eq]
      change P - Q ∈ Ideal.span {_} ↔ _
      rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
      simp only [map_sub, sub_eq_zero]
    let point : (JetAlgebra k H' m →ₐ[k] JetAlgebra k H' m) → H' →+*
        (JetAlgebra k H' m)⟦X⟧ ⧸ I' := fun φ =>
      { toFun := fun a => Ideal.Quotient.mk I' (PowerSeries.mk fun n => φ (coordinate a n))
        map_one' := by
          rw [← map_one (Ideal.Quotient.mk I'), htrunc']
          exact fun n hn => by simp [coordinate_one hn, PowerSeries.coeff_one, apply_ite φ]
        map_mul' := fun a b => by
          rw [← map_mul, htrunc']
          exact fun n hn => by simp [coordinate_mul a b hn, PowerSeries.coeff_mul]
        map_zero' := by
          rw [← map_zero (Ideal.Quotient.mk I'), htrunc']
          exact fun n _ => by
            simpa using congrArg φ (coordinate_smul (k := k) (m := m) (0 : k) (0 : H') n)
        map_add' := fun a b => by
          rw [← map_add, htrunc']
          exact fun n _ => by simp [coordinate_add] }
    have h : point (F'.comp G) = point (AlgHom.id k _) :=
      IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun a => htrunc'.2 fun n hn => by
        simp only [PowerSeries.coeff_mk, AlgHom.comp_apply, AlgHom.id_apply]
        change F' (G (coordinate (ι a) n)) = coordinate (ι a) n
        rw [hGF a n hn, hF', hF a n hn])
    refine JetAlgebra.algHom_ext fun a n hn => ?_
    have h' := htrunc'.1 (DFunLike.congr_fun h a) n hn
    simpa using h'
  exact ⟨AlgEquiv.ofAlgHom F' G h2 h1⟩

/-- A smooth algebra with a basis of `n` differentials is smooth of relative dimension `n`. -/
theorem locally_isStandardSmoothOfRelativeDimension_of_basis {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.Smooth R S] {ι : Type*} [Fintype ι] {n : ℕ}
    (hn : Fintype.card ι = n) (b : Module.Basis ι S (Ω[S⁄R])) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) (algebraMap R S) := by
  obtain ⟨s, hs, hstd⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth R S
  refine ⟨{x ∈ s | ¬IsNilpotent x}, ?_, fun x hx => ?_⟩
  · have hle : Ideal.span s ≤ (Ideal.span {x ∈ s | ¬IsNilpotent x}).radical :=
      Ideal.span_le.2 fun x hx => by
        by_cases hnil : IsNilpotent x
        · exact Ideal.radical_mono bot_le hnil
        · exact Ideal.le_radical (Ideal.subset_span ⟨hx, hnil⟩)
    rwa [hs, top_le_iff, Ideal.radical_eq_top] at hle
  · have := hstd x hx.1
    have : Nontrivial (Localization.Away x) :=
      (subsingleton_or_nontrivial (Localization.Away x)).resolve_left fun h => hx.2 <| by
        obtain ⟨e, he⟩ := (IsLocalization.subsingleton_iff (M := Submonoid.powers x)
          (S := Localization.Away x)).1 h
        exact ⟨e, he⟩
    change RingHom.IsStandardSmoothOfRelativeDimension n _
    rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap,
      Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth,
      rank_eq_card_basis (b.ofIsLocalizedModule (Localization.Away x) (Submonoid.powers x)
        (KaehlerDifferential.map R R S (Localization.Away x))), hn]

variable {k H : Type u} [Field k] [CommRing H] [Algebra k H]

/-- The jets of an algebra with `d` differentials in a basis have `m * d`. -/
theorem locally_jetAlgebra_of_basis [Algebra.Smooth k H] {m d : ℕ} (hm : 0 < m)
    (b : Module.Basis (Fin d) H (Ω[H⁄k])) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (m * d))
      (algebraMap k (JetAlgebra k H m)) := by
  have := JetAlgebra.finiteType (k := k) (H := H) (m := m)
  have := JetAlgebra.formallySmooth (k := k) (H := H) hm
  have : Algebra.Smooth k (JetAlgebra k H m) :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  obtain ⟨B⟩ := nonempty_basis_kaehlerDifferential_jetAlgebra k H m b
  exact locally_isStandardSmoothOfRelativeDimension_of_basis (by simp) B

/-- **The scheme of jets of order `m` of a smooth affine scheme of dimension `d` is smooth of
dimension `m * d`.** -/
theorem smoothOfRelativeDimension_affineJetScheme {d : ℕ}
    (h : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k H)))) (m : ℕ) :
    SmoothOfRelativeDimension (m * d) (affineJetScheme k H m).hom := by
  change SmoothOfRelativeDimension (m * d)
    (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H m))))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (m * d)), CommRingCat.hom_ofHom]
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d), CommRingCat.hom_ofHom] at h
  have hi : RingHom.RespectsIso (RingHom.IsStandardSmoothOfRelativeDimension (m * d)) :=
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.zero_mul] at hi ⊢
    have hb : Function.Bijective (algebraMap k (JetAlgebra k H 0)) := by
      refine ⟨?_, fun x => ?_⟩
      · obtain ⟨φ, -⟩ := JetAlgebra.exists_algHom (k := k) (H := H) (m := 0) (A := k)
          (fun _ _ => 0) (by omega) (by omega) (by omega) (by omega)
        exact fun x y hxy => by simpa using congrArg φ hxy
      · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        refine ⟨MvPolynomial.coeff 0 p, ?_⟩
        rw [IsScalarTower.algebraMap_apply k (MvPolynomial (H × Fin 0) k) _,
          MvPolynomial.algebraMap_eq]
        exact congrArg _ (MvPolynomial.eq_C_of_isEmpty p).symm
    exact RingHom.locally_of hi _
      (RingHom.IsStandardSmoothOfRelativeDimension.equiv (RingEquiv.ofBijective _ hb))
  obtain ⟨s, hs, hstd⟩ := h
  refine RingHom.locally_ofLocalizationSpanTarget hi (algebraMap k (JetAlgebra k H m))
    ((fun f => (coordinate f 0 : JetAlgebra k H m)) '' s) ?_ ?_
  · obtain ⟨σ, hσ⟩ : ∃ σ : H →+* JetAlgebra k H m, ∀ f, σ f = coordinate f 0 :=
      ⟨{ toFun := fun f => coordinate f 0
         map_one' := by rw [coordinate_one hm, if_pos rfl]
         map_mul' := fun a b => by
          rw [coordinate_mul a b hm, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
         map_zero' := by simpa using coordinate_smul (k := k) (m := m) (0 : k) (0 : H) 0
         map_add' := fun a b => coordinate_add a b 0 }, fun _ => rfl⟩
    rw [show ((fun f => (coordinate f 0 : JetAlgebra k H m)) '' s) = σ '' s from
      Set.image_congr fun f _ => (hσ f).symm, ← Ideal.map_span, hs, Ideal.map_top]
  · rintro ⟨_, f, hf, rfl⟩
    have hd : Algebra.IsStandardSmoothOfRelativeDimension d k (Localization.Away f) :=
      (RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).1
        (by rw [IsScalarTower.algebraMap_eq k H]; exact hstd f hf)
    have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d (R := k)
      (S := Localization.Away f)
    obtain ⟨e⟩ := nonempty_algEquiv_jetAlgebra_away (k := k) hm f
    have hL : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (m * d))
        (algebraMap k (JetAlgebra k (Localization.Away f) m)) := by
      rcases subsingleton_or_nontrivial (Localization.Away f) with hsub | hnt
      · refine ⟨∅, ?_, by simp⟩
        have : Subsingleton (JetAlgebra k (Localization.Away f) m) := by
          refine subsingleton_of_zero_eq_one ?_
          have h0 := coordinate_smul (k := k) (m := m) (0 : k) (0 : Localization.Away f) 0
          have h1 := coordinate_one (k := k) (H := Localization.Away f) hm
          rw [Subsingleton.elim (1 : Localization.Away f) 0, if_pos rfl] at h1
          simpa [h1] using h0.symm
        exact Subsingleton.elim _ _
      · have : Module.Free (Localization.Away f) (Ω[Localization.Away f⁄k]) := inferInstance
        have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
          (R := k) (S := Localization.Away f) d
        have hfr : Module.finrank (Localization.Away f) (Ω[Localization.Away f⁄k]) = d := by
          rw [Module.finrank, hr, Cardinal.toNat_natCast]
        exact locally_jetAlgebra_of_basis hm (Module.finBasisOfFinrankEq _ _ hfr)
    have h' := (RingHom.locally_respectsIso hi).left _ e.symm.toRingEquiv hL
    change RingHom.Locally _ _ at h' ⊢
    rw [show e.symm.toRingEquiv.toRingHom.comp
        (algebraMap k (JetAlgebra k (Localization.Away f) m)) =
          algebraMap k (Localization.Away (coordinate f 0 : JetAlgebra k H m)) from
      RingHom.ext e.symm.commutes,
      IsScalarTower.algebraMap_eq k (JetAlgebra k H m)] at h'
    exact h'

end LanglandsSatake

end
