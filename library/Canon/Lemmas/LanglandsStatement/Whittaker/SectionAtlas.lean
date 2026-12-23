import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffine
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.TriangularAtlas
import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasPoint

/-!
# Atlases of bundles with fixed torus bundle with small fibres

The bundles of a Borel subgroup with fixed torus bundle have an atlas by an affine space, with
parameters a basis of the first cohomology of the lines of the positive roots. Its fibres are affine
spaces of the dimension of the space of sections of these lines.

## Main results

* `HopfAlgebra.BorelTorus.exists_hasAtlas`: double cosets of the unipotent radical.
* `LanglandsStatement.BunUnipotentPoint.exists_sectionAtlas`: the atlas of bundles.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus
open AlgebraicGeometry.SplitTorus BunUnipotent Module

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {L : X.Modules}
  {U₀ U₁ : X.Opens} {e₀ : Γ(L, U₀)} {e₁ : Γ(L, U₁)} {t : Γ(X, U₀ ⊓ U₁)}

/-- **The sections of a line with frames on two open subsets** are the pairs of functions that agree
up to the transition of the frames. -/
theorem nonempty_kerLineDifference_equiv (hcov : U₀ ⊔ U₁ = ⊤) (he₀ : L.IsTrivializingSection e₀)
    (he₁ : L.IsTrivializingSection e₁) (ht : L.presheaf.map (homOfLE inf_le_right).op e₁ =
      t • L.presheaf.map (homOfLE inf_le_left).op e₀) :
    Nonempty (LinearMap.ker (lineDifference (R₀ := chartAlg f U₀) (R₁ := chartAlg f U₁)
      (R := chartAlg f (U₀ ⊓ U₁)) (chartAlgRes f inf_le_left) (chartAlgRes f inf_le_right) t) ≃ₗ[k]
        (Scheme.Modules.sectionsFunctor f).obj L) := by
  let _ := Scheme.Modules.sectionsModuleOver f L
  have hb {V : X.Opens} {e : Γ(L, V)} (he : L.IsTrivializingSection e) :
      Function.Bijective fun a : Γ(X, V) => a • e := by
    convert he V le_rfl with a
    exact (Scheme.Modules.res_self e).symm
  let ψ {V : X.Opens} (e : Γ(L, V)) : chartAlg f V →ₗ[k] Γ(L, V) :=
    { toFun a := (show Γ(X, V) from a) • e
      map_add' a b := add_smul (show Γ(X, V) from a) (show Γ(X, V) from b) e
      map_smul' c a := by exact mul_smul (constants f V c) (show Γ(X, V) from a) e }
  let φ {V : X.Opens} {e : Γ(L, V)} (he : L.IsTrivializingSection e) :
      chartAlg f V ≃ₗ[k] Γ(L, V) := .ofBijective (ψ e) (hb he)
  let E := (φ he₀).prodCongr (φ he₁)
  have hE : LinearMap.ker (lineDifference (R₀ := chartAlg f U₀) (R₁ := chartAlg f U₁)
      (R := chartAlg f (U₀ ⊓ U₁)) (chartAlgRes f inf_le_left) (chartAlgRes f inf_le_right) t) =
        (LinearMap.ker (Scheme.Modules.twoCechDiff f L U₀ U₁)).comap E.toLinearMap := by
    ext p
    let a : Γ(X, U₀) := p.1
    let b : Γ(X, U₁) := p.2
    let d : Γ(X, U₀ ⊓ U₁) :=
      X.presheaf.map (homOfLE inf_le_left).op a + -(t * X.presheaf.map (homOfLE inf_le_right).op b)
    have h : Scheme.Modules.twoCechDiff f L U₀ U₁ (E p) =
        d • L.presheaf.map (homOfLE inf_le_left).op e₀ := by
      refine (congrArg₂ (· - ·) (Scheme.Modules.res_smul _ _ _)
        (Scheme.Modules.res_smul _ _ _)).trans ?_
      rw [add_smul, neg_smul, ← sub_eq_add_neg, mul_comm, mul_smul, ← ht]
    rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker]
    refine Iff.trans ?_ (Eq.congr_left h).symm
    exact ⟨fun hd : d = 0 => by rw [hd, zero_smul], fun hd =>
      (he₀ _ inf_le_left).1 (hd.trans (zero_smul _ _).symm)⟩
  exact ⟨(LinearEquiv.ofEq _ _ hE).trans ((E.ofSubmodule' _).trans
    (Scheme.Modules.sectionsEquivKerTwoCech f L hcov).symm)⟩

end ClassicalLanglands.CurveBridge

namespace HopfAlgebra.BorelTorus

open PositiveGradedBialgebra TensorProduct

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (P : BorelTorus k H X) [P.radical.IsHopfIdeal k]

/-- **The double cosets of the radical on two charts have an atlas** whose fibres have the dimension
of the space of sections of the lines of the positive roots. -/
theorem exists_hasAtlas (hH : IsReductive k H) {R₀ R₁ R : CommAlgCat.{u} k} (a₀ : R₀ ⟶ R)
    (a₁ : R₁ ⟶ R) (t : Multiplicative X →* R) (hker : ∀ α ∈ P.positiveRoots, FiniteDimensional k
      (LinearMap.ker (lineDifference a₀ a₁ (t (Multiplicative.ofAdd α)))))
    (hcoker : ∀ α ∈ P.positiveRoots, FiniteDimensional k
      (R ⧸ LinearMap.range (lineDifference a₀ a₁ (t (Multiplicative.ofAdd α))))) :
    ∃ n, (P.radicalCospan a₀ a₁ t).HasAtlas n (∑ᶠ α ∈ P.positiveRoots, finrank k
      (LinearMap.ker (lineDifference a₀ a₁ (t (Multiplicative.ofAdd α))))) := by
  classical
  obtain ⟨deg, I, _, G, hA, hmem⟩ := P.exists_generators_radical hH
  have hk i := hker _ (hmem i)
  have (i : I) : ∃ (n : ℕ) (b : Fin n → R), n = finrank k (R ⧸ LinearMap.range (lineDifference a₀ a₁
      (t (Multiplicative.ofAdd (G.degree i))))) ∧ Submodule.span k (Set.range fun l =>
        (LinearMap.range (lineDifference a₀ a₁ (t (Multiplicative.ofAdd (G.degree i))))).mkQ
          (b l)) = ⊤ := by
    have := hcoker _ (hmem i)
    let b := finBasis k (R ⧸ LinearMap.range (lineDifference a₀ a₁
      (t (Multiplicative.ofAdd (G.degree i)))))
    choose e he using fun l => Submodule.mkQ_surjective _ (b l)
    exact ⟨_, e, rfl, by simp only [he, b.span_eq]⟩
  choose n b hn hb using this
  let ε := Fintype.equivFin (Σ i, Fin (n i))
  rw [← P.sum_degree_eq_finsum_positiveRoots hH hA G fun α => finrank k
    (LinearMap.ker (lineDifference a₀ a₁ (t (Multiplicative.ofAdd α))))]
  refine (P.exists_isAtlas_of_triangular G hA a₀ a₁ t (fun j => (ε.symm j).1)
    (fun j => b _ (ε.symm j).2) (fun i => ?_) (fun A v => (G.pointsEquiv (R := R ⊗[k] A) hA).symm
      fun i => ∑ j with (ε.symm j).1 = i, b _ (ε.symm j).2 ⊗ₜ[k] v j) (fun f v => ?_)
      fun A v v' i _ => ?_).elim fun N h => ?_
  · refine eq_top_iff.2 ((hb i).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨l, rfl⟩
    exact ⟨⟨ε ⟨i, l⟩, by simp⟩, congrArg (fun j : Σ i, Fin (n i) => Submodule.mkQ _ (b _ j.2))
      (ε.symm_apply_apply _)⟩
  · refine G.ext_coord hA fun i => (G.coord_pointsMap _ _ _).trans ?_
    rw [G.coord_pointsEquiv_symm, G.coord_pointsEquiv_symm]
    exact map_sum _ _ _
  · rw [G.coord_pointsEquiv_symm, G.coord_pointsEquiv_symm, ← Finset.sum_sub_distrib]
    simp only [tmul_sub]
  · have hN := h.1
    simp only [← hn, Fintype.card_sigma, Fintype.card_fin] at hN
    rw [← Nat.add_left_cancel ((Nat.add_comm _ _).trans hN)]
    exact ⟨_, _, h.2⟩

end HopfAlgebra.BorelTorus

namespace BunUnipotent.TwoCharts

open CartesianMonoidalCategory CurveBridge

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor (scheme k M) C}

/-- **The frames of the line of a character** on two charts given by affine opens. -/
theorem exists_characterFrames {U₀ U₁ : C.left.Opens} (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
    (h₀₁ : IsAffineOpen (U₀ ⊓ U₁))
    (c : TwoCharts M C F (chartAlg C.hom U₀) (chartAlg C.hom U₁) (chartAlg C.hom (U₀ ⊓ U₁))
      (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right))
    (hc₀ : c.chart₀ = chartι h₀) (hc₁ : c.chart₁ = chartι h₁) (χ : M) :
    let L := F.associatedBundle (FDComod.character k χ)
    let t : Γ(C.left, U₀ ⊓ U₁) := c.point (Multiplicative.ofAdd χ)
    ∃ (e₀ : Γ(L, U₀)) (e₁ : Γ(L, U₁)), L.IsTrivializingSection e₀ ∧ L.IsTrivializingSection e₁ ∧
      L.presheaf.map (homOfLE inf_le_right).op e₁ =
        t • L.presheaf.map (homOfLE inf_le_left).op e₀ := by
  have h := SplitTorus.exists_characterFrames F (openToChart h₀ ≫ c.sect₀)
    (openToChart h₁ ≫ c.sect₁)
    (by exact (Category.assoc _ _ _).trans ((congrArg (openToChart h₀ ≫ ·)
      (c.sect₀_proj.trans hc₀)).trans (openToChart_chartι h₀)))
    (by exact (Category.assoc _ _ _).trans ((congrArg (openToChart h₁ ≫ ·)
      (c.sect₁_proj.trans hc₁)).trans (openToChart_chartι h₁)))
    (openToChart h₀₁ ≫ charPoint c.point) (by
      have h := openToChart h₀₁ ≫= c.transition
      exact (openToChart_chartRes_assoc h₁ h₀₁ inf_le_right c.sect₁).symm.trans (h.trans
        ((comp_lift_assoc _ _ _ _).trans (congrArg (fun z ↦ lift z _ ≫ F.act)
          (openToChart_chartRes_assoc h₀ h₀₁ inf_le_left c.sect₀))))) χ
  rwa [charFun_openToChart h₀₁] at h

/-- **A torsor of a split torus on a curve on two affine charts**, with the sections of the lines of
characters. -/
theorem exists_sectionCharts [IsAlgClosed k] [Module.Free ℤ M] [Module.Finite ℤ M]
    [IsSmoothProjectiveCurve C.hom] (F : SchemeTorsor (scheme k M) C) :
    ∃ (U₀ U₁ : C.left.Opens) (c : TwoCharts M C F (chartAlg C.hom U₀) (chartAlg C.hom U₁)
      (chartAlg C.hom (U₀ ⊓ U₁)) (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right)),
      ∀ χ : M,
        let D := lineDifference (chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀))
          (chartAlgRes C.hom (inf_le_right : U₀ ⊓ U₁ ≤ U₁)) (c.point (Multiplicative.ofAdd χ))
        FiniteDimensional k (LinearMap.ker D) ∧
        FiniteDimensional k (chartAlg C.hom (U₀ ⊓ U₁) ⧸ LinearMap.range D) ∧
        Nonempty (LinearMap.ker D ≃ₗ[k] (Scheme.Modules.sectionsFunctor C.hom).obj
          (F.associatedBundle (FDComod.character k χ))) := by
  have : IsIntegral C.left := CurveBridge.isIntegral C.hom
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  let _ := HasDerivedCategory.standard C.left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  obtain ⟨U₀, U₁, h₀, h₁, hcov, h₀₁, _, c, hc₀, hc₁⟩ := exists_curveTwoCharts (k := k) (C := C) F
  obtain ⟨δ, hδ⟩ := TwoCharts.exists_characterDegree h₀ h₁ h₀₁ hcov c hc₀ hc₁
  refine ⟨U₀, U₁, c, fun χ => ⟨(hδ χ).2.2.1, (hδ χ).2.2.2.1, ?_⟩⟩
  obtain ⟨e₀, e₁, he₀, he₁, ht⟩ := c.exists_characterFrames h₀ h₁ h₀₁ hc₀ hc₁ χ
  exact nonempty_kerLineDifference_equiv C.hom hcov he₀ he₁ ht

end BunUnipotent.TwoCharts

namespace LanglandsStatement.BunUnipotentPoint

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **The bundles with fixed torus bundle have an atlas** by an affine space whose fibres are affine
spaces of the dimension of the space of sections of the lines of the positive roots. -/
theorem exists_sectionAtlas (hG : IsReductive k H) (F : SchemeTorsor P.torusGroup X) :
    ∃ (n N : ℕ) (a₀ : BunUnipotentPoint P X F), N = ∑ᶠ β ∈ P.positiveRoots, finrank k
        ((Scheme.Modules.sectionsFunctor X.hom).obj
          (F.associatedBundle (FDComod.character k β))) ∧
      a₀.borel.algebra = CommAlgCat.of k (MvPolynomial (Fin n) k) ∧
        ∀ a : BunUnipotentPoint P X F, ∃ (b : BunUnipotentPoint P X F) (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b)
          (x : Fin N → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
          ∀ {y : BunUnipotentPoint P X F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
            ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀ := by
  classical
  obtain ⟨U₀, U₁, c, hc⟩ := TwoCharts.exists_sectionCharts F
  obtain ⟨n, hn⟩ := P.exists_hasAtlas hG _ _ c.point (fun α _ => (hc α).1) fun α _ => (hc α).2.1
  obtain ⟨π⟩ := P.nonempty_presentation_of_twoCharts hG c
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨a₀, ha₀, hpairs⟩ := exists_atlas hA hinj hr c π hn
  exact ⟨n, _, a₀, finsum_mem_congr rfl fun β _ => (hc β).2.2.some.finrank_eq, ha₀, hpairs⟩

end LanglandsStatement.BunUnipotentPoint

end
