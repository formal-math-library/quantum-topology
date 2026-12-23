/-
Points over the function field reduce bundles to parabolic subgroups.
-/
import Canon.Lemmas.FurtherProofs.CurveTorsor.CommonDenominator
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.SectionReduction
import Canon.Lemmas.SatakeTheory.Parabolic.Triangular

/-!
# Points over the function field reduce bundles to parabolic subgroups

Let `G` be a connected reductive group and let `E` be a `G`-bundle on a smooth projective curve over
an algebraically closed field.  A point of `E` over the function field of the curve spreads out to a
section over an open subset, which gives a reduction of `E` to every parabolic subgroup there.  The
reduction extends to the curve.

## Main result

* `FurtherNotions.Ramanathan.exists_reduction_of_point`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsSpectral (TorsorMapAlong)
open SatakeTheory.CoarseFunctor SatakeTheory.Parabolic

namespace FurtherNotions.Ramanathan

variable {k K H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K]
  [IsAlgClosed K] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- **Sections off finitely many points reduce bundles to parabolic subgroups.** -/
theorem exists_reduction_attractor {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H) (P : BorelTorus k H Λ) (l : Λ →+ ℤ)
    {J : Type u} [Fintype J] {z : J → ((Spec (.of K)).asOver (Spec (.of k)) ⟶ X)}
    {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))}
    {t : graphsComplement z ⟶ E.tot} (ht : t ≫ E.proj = graphsComplementι z) :
    ∃ (Z : SchemeTorsor ((Spec (.of (H ⧸ attractorIdeal (innerAction P.torus) l))).asOver
          (Spec (.of k))) (X ⊗ (Spec (.of K)).asOver (Spec (.of k))))
      (w : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction P.torus) l)) Z E)
      (τ : graphsComplement z ⟶ Z.tot), τ ≫ w.hom = t := by
  obtain ⟨ι, _, D, -, F, hD, -, -, _, hev, -⟩ := P.exists_cellDatum hH
  obtain ⟨b, hb⟩ := exists_base_nonneg (R := D.P) l
  obtain ⟨n, -, M, hM⟩ := exists_weightRep D.torus
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  -- the attractor of `l` contains that of the regular coweight `r`
  have hr' {i} (hi : b.IsPos i) : 0 < r (D.P.root i) := (hr i hi).trans_eq (hev _ _)
  have hle : attractorIdeal (innerAction P.torus) l ≤ attractorIdeal (innerAction D.torus) r := by
    let := D.P.indexNeg
    refine ((attractorIdeal_le_borelIdeal_iff F l b).2 hb).trans_eq ?_
    rw [hD]
    refine (attractorIdeal_eq_borelIdeal F r fun i ↦ ⟨fun hi ↦ (hr' hi).le, fun hi ↦ ?_⟩).symm
    by_contra h
    have h1 := hr' ((RootPairing.Base.IsPos.neg_iff_not b i).2 h)
    rw [show D.P.root (-i) = -D.P.root i by simp, map_neg] at h1
    omega
  have : Algebra.FiniteType k (H ⧸ attractorIdeal (innerAction P.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  refine exists_reduction_of_section M hr (fun g hg ↦ ?_) ht
  have h1 := (forall_attractorIdeal_iff_mat M r (Points.ofAlgHom k H g)).2 fun i j hij ↦
    hg i j (by simpa only [WeightRep.exps, hev] using hij)
  exact ⟨Ideal.Quotient.liftₐ _ g fun a ha ↦ h1 a (hle ha), AlgHom.ext fun a ↦ rfl⟩

omit [CharZero k] [IsAlgClosed k] [IsAlgClosed K] in
/-- The generic point of an affine part of the curve lies off finitely many points. -/
theorem generic_mem_graphsComplementOpens {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {J : Type u} [Fintype J]
    (z : J → ((Spec (.of K)).asOver (Spec (.of k)) ⟶ X)) {A F : Type u} [CommRing A] [IsDomain A]
    [Algebra k A] (hA : ¬ IsField A) [Field F] [Algebra k F] [Algebra A F] [IsScalarTower k A F]
    [FaithfulSMul A F]
    (i : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X ⊗ (Spec (.of K)).asOver (Spec (.of k)))
    [IsOpenImmersion i.left] (p : ((Spec (.of F)).asOver (Spec (.of k))).left) :
    (algHomEquivSpec (IsScalarTower.toAlgHom k A F) ≫ i).left p ∈ graphsComplementOpens z := by
  refine (mem_graphsComplementOpens _ _).2 fun m ⟨a, ha⟩ ↦ hA ?_
  let S := (Spec (.of K)).asOver (Spec (.of k))
  have : Subsingleton S.left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  let g : S.left ⟶ (X ⊗ S).left := (lift (z m) (𝟙 S)).left
  have hg : g ≫ (snd X S).left = 𝟙 S.left := congrArg CommaMorphism.left (lift_snd (z m) (𝟙 S))
  have := isClosedImmersion_of_comp_eq_id _ _ hg
  let η : PrimeSpectrum A := (algHomEquivSpec (IsScalarTower.toAlgHom k A F)).left p
  have hη : η.asIdeal = ⊥ := by
    let p' : PrimeSpectrum F := p
    have hp : p'.asIdeal = ⊥ := p'.asIdeal.eq_bot_of_prime
    refine Eq.trans (congrArg (Ideal.comap (algebraMap A F)) hp) ?_
    exact (RingHom.ker_eq_comap_bot _).symm.trans
      ((RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective A F))
  have h1 : IsClosed ({i.left η} : Set (X ⊗ S).left) := by
    have h2 : Set.range g = {i.left η} := Set.eq_singleton_iff_unique_mem.2
      ⟨⟨a, ha⟩, fun _ ⟨b, hb⟩ ↦ hb ▸ Subsingleton.elim a b ▸ ha⟩
    exact h2 ▸ g.isClosedEmbedding.isClosed_range
  have h3 : IsClosed ({η} : Set (PrimeSpectrum A)) := by
    have h4 : i.left ⁻¹' {i.left η} = {η} := Set.ext fun _ ↦ i.left.injective.eq_iff
    exact h4 ▸ h1.preimage i.left.continuous
  rw [Ring.isField_iff_maximal_bot, ← hη]
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal η).1 h3

/-- **Points over the function field reduce bundles to parabolic subgroups.** The functions on an
affine part of the curve are `A`, and `B` are those on the bundle there. -/
theorem exists_reduction_of_point {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H) (P : BorelTorus k H Λ) (l : Λ →+ ℤ)
    {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))}
    {A B F : Type u} [CommRing A] [IsDomain A] [Algebra k A] (hA : ¬ IsField A) [CommRing B]
    [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.FiniteType A B] [Field F]
    [Algebra k F] [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]
    {i : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X ⊗ (Spec (.of K)).asOver (Spec (.of k))}
    [IsOpenImmersion i.left] {q : (Spec (.of B)).asOver (Spec (.of k)) ⟶ E.tot}
    (hq : q ≫ E.proj = algHomEquivSpec (IsScalarTower.toAlgHom k A B) ≫ i) (p : B →ₐ[A] F) :
    ∃ (Z : SchemeTorsor ((Spec (.of (H ⧸ attractorIdeal (innerAction P.torus) l))).asOver
          (Spec (.of k))) (X ⊗ (Spec (.of K)).asOver (Spec (.of k))))
      (w : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction P.torus) l)) Z E)
      (z : (Spec (.of F)).asOver (Spec (.of k)) ⟶ Z.tot),
      z ≫ w.hom = algHomEquivSpec (p.restrictScalars k) ≫ q := by
  classical
  have : FaithfulSMul A F :=
    (faithfulSMul_iff_algebraMap_injective A F).2 (IsFractionRing.injective A F)
  -- the values of the point have a common denominator
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType A B›.out
  obtain ⟨⟨b, hb⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
    (s.image p)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨g, j, -, hj⟩ := CurveTorsor.exists_algHom_away_of_mul p hs hb0 fun x hx ↦ by
    obtain ⟨a, ha⟩ := h (p x) (Finset.mem_image_of_mem p hx)
    exact ⟨a, ha.trans (Algebra.smul_def b (p x))⟩
  have : IsDomain (Localization.Away b) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hb0)
  let i' := algHomEquivSpec (IsScalarTower.toAlgHom k A (Localization.Away b)) ≫ i
  have : IsOpenImmersion i'.left := by
    have : IsOpenImmersion (algHomEquivSpec (IsScalarTower.toAlgHom k A
      (Localization.Away b))).left := isOpenImmersion_localization (B := .of k A) b
    rw [Over.comp_left]
    infer_instance
  obtain ⟨J, _, z, hz⟩ := exists_graphsComplementOpens_le i'.left.opensRange
    ⟨i'.left (⊥ : PrimeSpectrum (Localization.Away b)), ⟨_, rfl⟩⟩
  obtain ⟨m, hm⟩ := exists_lift_open i' (graphsComplementι z) fun y ↦ hz y.2
  -- the section off finitely many points
  have hg : algHomEquivSpec (g.restrictScalars k) ≫ q ≫ E.proj = i' := by
    rw [hq, ← algHomEquivSpec_comp_assoc]
    exact congrArg (algHomEquivSpec · ≫ i) (AlgHom.ext g.commutes)
  obtain ⟨Z, w, τ, hτ⟩ := exists_reduction_attractor hH P l
    (t := m ≫ algHomEquivSpec (g.restrictScalars k) ≫ q)
    (by rw [Category.assoc, Category.assoc, hg, hm])
  obtain ⟨e, he⟩ := exists_lift_graphsComplement (x := z)
    (algHomEquivSpec (IsScalarTower.toAlgHom k A F) ≫ i)
    (generic_mem_graphsComplementOpens z hA (F := F) i)
  have : Mono i' := Over.mono_of_mono_left _
  have hem : e ≫ m = algHomEquivSpec (j.restrictScalars k) := by
    rw [← cancel_mono i', Category.assoc, hm, he, ← algHomEquivSpec_comp_assoc]
    exact congrArg (algHomEquivSpec · ≫ i) (AlgHom.ext j.commutes).symm
  refine ⟨Z, w, e ≫ τ, ?_⟩
  rw [Category.assoc, hτ, reassoc_of% hem, ← algHomEquivSpec_comp_assoc]
  exact congrArg (algHomEquivSpec · ≫ q) (AlgHom.ext hj)

end FurtherNotions.Ramanathan
