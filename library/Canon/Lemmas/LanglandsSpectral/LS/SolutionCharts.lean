import Canon.Lemmas.LanglandsSpectral.LS.SolutionScheme
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.FirstOrder.ChartDerivation
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.Charts
import Mathlib.RingTheory.FinitePresentation

/-!
# The subscheme of solutions over affine charts of the base

Over an affine open `Spec S` of the base, over which the torsor is the spectrum of a torsor
algebra `T`, the subscheme where a coadjoint vector kills a set of vectors is the spectrum of the
quotient of `T` by the values on the set.  So it is flat, surjective and of finite presentation
when the quotients are, and translations are detected in the charts.

## Main definitions

* `LanglandsSpectral.solutionsIdeal`: the ideal of the equations in a chart.
* `LanglandsSpectral.IsSolutionChart`: what is needed of a chart.

## Main results

* `LanglandsSpectral.isPullback_solutions`: the subscheme over a chart.
* `LanglandsSpectral.exists_solutionTorsor`: the torsor of the subgroup from a cover by charts.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  TopologicalSpace HopfAlgebra ClassicalLanglands WithConv
open scoped TensorProduct

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  (s : totalSections Y.hom P.proj.left ⊤ ⊗[k] coadjointComodule k H)
  (W : Set (PointDerivation k H))

section Chart

variable {S : Type u} [CommRing S] [Algebra k S]
  {b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y} (r : SchemeTorsor.AffineRestriction P b)

/-- The ideal of the equations in the functions on the torsor over a chart. -/
def solutionsIdeal : Ideal r.torsor.A :=
  Ideal.span (pointValue s r.point '' W)

/-- The equations hold on the spectrum of the quotient. -/
theorem exists_quotientPoint :
    ∃ q : (Spec (.of (r.torsor.A ⧸ solutionsIdeal s W r))).asOver (Spec (.of k)) ⟶ solutions s W,
      q ≫ solutionsι s W =
        algHomEquivSpec (Ideal.Quotient.mkₐ k (solutionsIdeal s W r)) ≫ r.point := by
  refine exists_lift_solutions _ fun B _ _ x ξ hξ => ?_
  rw [← Category.assoc, ← algHomEquivSpec.apply_symm_apply x, ← algHomEquivSpec_comp,
    pointValue_comp]
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.2
      (show pointValue s r.point ξ ∈ solutionsIdeal s W r from Ideal.subset_span ⟨ξ, hξ, rfl⟩),
    map_zero]

/-- The inclusion of the spectrum of the quotient is the inverse image of the inclusion of the
subscheme. -/
theorem isPullback_solutionsι {q : (Spec (.of (r.torsor.A ⧸ solutionsIdeal s W r))).asOver
      (Spec (.of k)) ⟶ solutions s W}
    (hq : q ≫ solutionsι s W =
      algHomEquivSpec (Ideal.Quotient.mkₐ k (solutionsIdeal s W r)) ≫ r.point) :
    IsPullback q (algHomEquivSpec (Ideal.Quotient.mkₐ k (solutionsIdeal s W r)))
      (solutionsι s W) r.point := by
  let mk := Ideal.Quotient.mkₐ k (solutionsIdeal s W r)
  have : Mono (algHomEquivSpec mk) :=
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom mk.toRingHom)) :=
      IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mkₐ_surjective k _)
    have : Mono ((Over.forget _).map (algHomEquivSpec mk)) :=
      inferInstanceAs (Mono (Spec.map (CommRingCat.ofHom mk.toRingHom)))
    (Over.forget _).mono_of_mono_map this
  have key : ∀ c : Limits.PullbackCone (solutionsι s W) r.point,
      ∃ m, m ≫ q = c.fst ∧ m ≫ algHomEquivSpec mk = c.snd := fun c => by
    obtain ⟨m, hm⟩ := exists_lift_of_surjective mk (Ideal.Quotient.mkₐ_surjective k _) c.snd
      fun B _ _ x a ha => by
        refine RingHom.mem_ker.1 ((show solutionsIdeal s W r ≤
          RingHom.ker (algHomEquivSpec.symm (x ≫ c.snd)) from Ideal.span_le.2 ?_)
            (Ideal.Quotient.eq_zero_iff_mem.1 ha))
        rintro _ ⟨ξ, hξ, rfl⟩
        refine RingHom.mem_ker.2 ?_
        rw [← pointValue_comp, Equiv.apply_symm_apply, Category.assoc, ← c.condition,
          ← Category.assoc]
        exact pointValue_solutionsι s W hξ _
    refine ⟨m, (cancel_mono (solutionsι s W)).1 ?_, hm⟩
    rw [Category.assoc, hq, ← Category.assoc, hm, c.condition]
  choose m hm₁ hm₂ using key
  exact ⟨⟨hq⟩, ⟨Limits.PullbackCone.IsLimit.mk _ m hm₁ hm₂
    fun c n _ h₂ => (cancel_mono (algHomEquivSpec mk)).1 (h₂.trans (hm₂ c).symm)⟩⟩

/-- **The subscheme over a chart is the spectrum of the quotient.** -/
theorem isPullback_solutions :
    ∃ q, IsPullback q
      (algHomEquivSpec ((Ideal.Quotient.mkₐ k (solutionsIdeal s W r)).comp
        (IsScalarTower.toAlgHom k S r.torsor.A)))
      (solutionsι s W ≫ P.proj) b := by
  obtain ⟨q, hq⟩ := exists_quotientPoint s W r
  refine ⟨q, ?_⟩
  have h : IsPullback r.point (algHomEquivSpec (IsScalarTower.toAlgHom k S r.torsor.A))
      P.proj b := by
    refine (P.isPullback_pullbackFst b).of_iso r.iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · simp [SchemeTorsor.AffineRestriction.point]
    · simp [← r.isModel.inv_proj]
    · simp
    · simp
  rw [algHomEquivSpec_comp]
  exact (isPullback_solutionsι s W r hq).paste_vert h

variable {H' : Type u} [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H')

/-- What is needed of a chart for the solutions to form a torsor of the subgroup: the quotient is
flat of finite type with a point over every point, and translations between solutions over one
point of the chart are points of the subgroup. -/
structure IsSolutionChart : Prop where
  /-- The quotient is flat. -/
  flat : Module.Flat S (r.torsor.A ⧸ solutionsIdeal s W r)
  /-- The quotient is of finite presentation. -/
  finitePresentation : Algebra.FinitePresentation S (r.torsor.A ⧸ solutionsIdeal s W r)
  /-- There is a solution over every point. -/
  exists_point : ∀ {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] (ψ : S →ₐ[k] K),
    ∃ x : r.torsor.A →ₐ[k] K, (∀ a, x (algebraMap S r.torsor.A a) = ψ a) ∧
      ∀ ξ ∈ W, x (pointValue s r.point ξ) = 0
  /-- Translations between solutions lie in the subgroup. -/
  apply_eq_zero : ∀ {B : Type u} [CommRing B] [Algebra k B] (x y : r.torsor.A →ₐ[k] B),
    (∀ ξ ∈ W, x (pointValue s r.point ξ) = 0) → (∀ ξ ∈ W, y (pointValue s r.point ξ) = 0) →
    (∀ a, x (algebraMap S r.torsor.A a) = y (algebraMap S r.torsor.A a)) →
    ∀ g : WithConv (H →ₐ[k] B), r.torsor.isAlgebraCoaction.act x g = y →
      ∀ a, π a = 0 → g.ofConv a = 0

variable {s W r π} (hr : IsSolutionChart s W r π)

include hr in
/-- The quotient has points over all primes of the chart. -/
theorem IsSolutionChart.surjective_comap :
    Function.Surjective (PrimeSpectrum.comap
      (algebraMap S (r.torsor.A ⧸ solutionsIdeal s W r))) := fun p => by
  let K := AlgebraicClosure p.asIdeal.ResidueField
  obtain ⟨x, hx, hxW⟩ := hr.exists_point (IsScalarTower.toAlgHom k S K)
  let x' : r.torsor.A ⧸ solutionsIdeal s W r →ₐ[k] K := Ideal.Quotient.liftₐ _ x fun a ha =>
    RingHom.mem_ker.1 ((Ideal.span_le (I := RingHom.ker x)).2
      (by rintro _ ⟨ξ, hξ, rfl⟩; exact RingHom.mem_ker.2 (hxW ξ hξ)) ha)
  refine ⟨PrimeSpectrum.comap x'.toRingHom ⊥, PrimeSpectrum.ext (Ideal.ext fun a => ?_)⟩
  change x (algebraMap S r.torsor.A a) = 0 ↔ _
  rw [hx, IsScalarTower.toAlgHom_apply,
    IsScalarTower.algebraMap_apply S p.asIdeal.ResidueField K, map_eq_zero,
    Ideal.algebraMap_residueField_eq_zero]

end Chart

variable {s W} {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}
  (hcharts : ∀ y : Y.left, ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S)
    (b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y) (r : SchemeTorsor.AffineRestriction P b),
    IsOpenImmersion b.left ∧ y ∈ Set.range b.left ∧ IsSolutionChart s W r π)

include hcharts in
/-- A property of morphisms local on the target holds of the projection of the solutions if it
does in the charts. -/
theorem solutions_property (Q : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget Q]
    (hQ : ∀ (S : Type u) [CommRing S] [Algebra k S]
      (b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y) (r : SchemeTorsor.AffineRestriction P b),
      IsSolutionChart s W r π →
        Q (Spec.map (CommRingCat.ofHom (algebraMap S (r.torsor.A ⧸ solutionsIdeal s W r))))) :
    Q (solutionsι s W ≫ P.proj).left := by
  choose S hc ha b r hb hmem hr using hcharts
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun y => Scheme.Hom.opensRange (b y).left)
    (top_le_iff.1 fun y _ => Opens.mem_iSup.2 ⟨y, hmem y⟩) fun y => ?_
  refine (Q.arrow_mk_iso_iff (morphismRestrictOpensRange _ (b y).left)).2 ?_
  obtain ⟨q, hq⟩ := isPullback_solutions s W (r y)
  have h := hq.map (Over.forget _)
  refine (Q.cancel_left_of_respectsIso h.isoPullback.hom _).1 ?_
  exact cast (congrArg (fun f => Q f) h.isoPullback_hom_snd).symm (hQ _ (b y) (r y) (hr y))

include hcharts in
/-- Translations between solutions are points of the subgroup. -/
theorem translation_eq_zero (B : Type u) [CommRing B] [Algebra k B]
    (x y : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot)
    (hx : ∀ ξ ∈ W, pointValue s x ξ = 0) (hy : ∀ ξ ∈ W, pointValue s y ξ = 0) (g : H →ₐ[k] B)
    (hg : lift x (algHomEquivSpec g) ≫ P.act = y) (a : H) (ha : π a = 0) : g a = 0 := by
  by_contra hne
  let J : Ideal B := LinearMap.ker (LinearMap.toSpanSingleton B B (g a))
  obtain ⟨m, hm, hJm⟩ := J.exists_le_maximal fun h => hne <| by
    have h1 : (1 : B) ∈ J := h ▸ trivial
    simpa [J] using h1
  obtain ⟨S, _, _, b, r, hb, hmem, hr⟩ := hcharts ((x ≫ P.proj).left ⟨m, hm.isPrime⟩)
  obtain ⟨t, ht, f, hf⟩ := DeRhamCrystal.exists_away b (x ≫ P.proj) ⟨m, hm.isPrime⟩ hmem
  let ψ : B →ₐ[k] Localization.Away t := IsScalarTower.toAlgHom k B (Localization.Away t)
  have hproj : y ≫ P.proj = x ≫ P.proj := by rw [← hg, Category.assoc, P.act_proj, lift_fst_assoc]
  obtain ⟨F, hF, hFS⟩ := r.exists_algHom (algHomEquivSpec ψ ≫ x) f
    (by rw [Category.assoc, ← hf])
  obtain ⟨G, hG, hGS⟩ := r.exists_algHom (algHomEquivSpec ψ ≫ y) f
    (by rw [Category.assoc, hproj, ← hf])
  have hkill : ∀ {E : r.torsor.A →ₐ[k] Localization.Away t} {z},
      algHomEquivSpec E ≫ r.point = algHomEquivSpec ψ ≫ z →
      (∀ ξ ∈ W, pointValue s z ξ = 0) → ∀ ξ ∈ W, E (pointValue s r.point ξ) = 0 :=
    fun hE hz ξ hξ => by
      rw [← pointValue_comp, hE, pointValue_comp, hz ξ hξ, map_zero]
  have hact : r.torsor.isAlgebraCoaction.act F (toConv (ψ.comp g)) = G := by
    refine r.algHom_ext ?_ (AlgHom.ext fun z => ?_)
    · rw [← r.lift_act, hF, hG, WithConv.ofConv_toConv, algHomEquivSpec_comp, ← comp_lift_assoc,
        hg]
    · exact
      (r.torsor.isAlgebraCoaction.act_algebraMap r.torsor.isTorsor.isInvariantOver F _ z).trans
        ((DFunLike.congr_fun hFS z).trans (DFunLike.congr_fun hGS z).symm)
  have h0 : ψ (g a) = 0 := hr.apply_eq_zero F G (hkill hF hx) (hkill hG hy)
    (fun z => (DFunLike.congr_fun hFS z).trans (DFunLike.congr_fun hGS z).symm) _ hact a ha
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers t)
    (Localization.Away t) (g a)).1 h0
  exact ht (hm.isPrime.mem_of_pow_mem n (hJm (LinearMap.mem_ker.2 (by simpa using hn))))

variable (π) in
include hcharts in
/-- **The solutions form a torsor of the subgroup.** -/
theorem exists_solutionTorsor (hπ : Function.Surjective π)
    (hs : s ∈ equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj
      (coadjointComodule k H) ⊤)
    (hW : ∀ {B : Type u} [CommRing B] [Algebra k B] (χ : PointDerivation k H →ₗ[k] B),
      (∀ ξ ∈ W, χ ξ = 0) → ∀ (u : H' →ₐ[k] B), ∀ ξ ∈ W,
        TensorProduct.lift ((LinearMap.mul k B).compl₁₂ χ (u.comp (π : H →ₐ[k] H')).toLinearMap)
          (show PointDerivation k H ⊗[k] H from
            (adjointComodule k H).toRightComodule.coact ξ) = 0) :
    ∃ (Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y)
      (j : Q.tot ⟶ P.tot), Mono j ∧ j ≫ P.proj = Q.proj ∧
      Q.act ≫ j = lift (fst _ _ ≫ j)
        (snd _ _ ≫ algHomEquivSpec (π : H →ₐ[k] H')) ≫ P.act ∧
      (∀ {B : Type u} [CommRing B] [Algebra k B]
        (x : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Q.tot), ∀ ξ ∈ W,
          pointValue s (x ≫ j) ξ = 0) ∧
      ∀ {Z : Over (Spec (CommRingCat.of k))} (z : Z ⟶ P.tot),
        (∀ (B : Type u) [CommRing B] [Algebra k B]
          (x : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Z), ∀ ξ ∈ W,
            pointValue s (x ≫ z) ξ = 0) → ∃ w, w ≫ j = z := by
  have : IsZariskiLocalAtTarget (@Flat : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Flat)
  have : IsZariskiLocalAtTarget (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyOfFinitePresentation)
  have hflat := solutions_property hcharts (@Flat : MorphismProperty Scheme.{u}) fun S _ _ b r hr =>
    (HasRingHomProperty.Spec_iff (P := @Flat)).2 (RingHom.flat_algebraMap_iff.2 hr.flat)
  have hlfp := solutions_property hcharts
    (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) fun S _ _ b r hr =>
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (RingHom.finitePresentation_algebraMap.2 hr.finitePresentation)
  have hsurj := solutions_property hcharts (@Surjective : MorphismProperty Scheme.{u})
    fun S _ _ b r hr =>
    ⟨hr.surjective_comap⟩
  exact ⟨solutionTorsor π hs hW hπ (translation_eq_zero hcharts) hflat hsurj hlfp, solutionsι s W,
    inferInstanceAs (Mono (solutionsι s W)), rfl, solutionsAction_comp π hs hW,
    fun x ξ hξ => pointValue_solutionsι s W hξ x, fun z hz => exists_lift_solutions z hz⟩

end LanglandsSpectral
