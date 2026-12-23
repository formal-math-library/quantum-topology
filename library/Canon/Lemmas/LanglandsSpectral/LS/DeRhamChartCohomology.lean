import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffine
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Proper
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Coordinates
import Canon.Lemmas.LanglandsSpectral.LS.TwoChartHypercohomology
import Canon.ClassicalLanglands.Curve.CupProduct
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.ChartHypercohomology
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.CurveDuality
import Canon.ClassicalLanglands.CoadjointComodule

/-!
# De Rham cohomology of a bundle with connection on two charts

For a bundle with connection on `X × S`, `X` smooth of dimension one, the de Rham cohomology of
an associated bundle is the cohomology of the complex of its sections and one-forms on two affine
charts and their intersection.  When `X` is proper and `S` is the spectrum of a field it is
finite-dimensional.

## Main results

* `LanglandsSpectral.finite_ker_chartDiff`, `LanglandsSpectral.finite_cokernel_chartDiff`:
  coherent modules on two charts of a proper scheme.
* `LanglandsSpectral.splitsOnAffines_deRhamTerms`: both terms split on affine opens.
* `LanglandsSpectral.finite_deRhamHypercohomology`, `LanglandsSpectral.finite_deRhamCohomology`.
* `LanglandsSpectral.finite_horizontalSections`: so are the horizontal sections.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle

namespace LanglandsSpectral

section Coherent

variable {A : CommRingCat.{u}} {Y : Scheme.{u}} (f : Y ⟶ Spec A) (N : Y.Modules)

/-- The sections over the constants are the sections with the scalars of the base. -/
def constantSectionsEquiv (W : Y.Opens) :
    letI := Scheme.Modules.sectionsModuleOver f N
    ((Scheme.Modules.toConstantScalars f).obj N).obj.obj (op W) ≃ₗ[A] Γ(N, W) :=
  letI := Scheme.Modules.sectionsModuleOver f N
  { toFun := fun s => s
    invFun := fun s => s
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

variable {U₀ U₁ : Y.Opens}

/-- The difference of the restrictions is the Čech difference. -/
theorem constantSectionsEquiv_chartDiff
    (p : ((Scheme.Modules.toConstantScalars f).obj N).obj.obj (op U₀) ×
      ((Scheme.Modules.toConstantScalars f).obj N).obj.obj (op U₁)) :
    letI := Scheme.Modules.sectionsModuleOver f N
    constantSectionsEquiv f N (U₀ ⊓ U₁)
        (chartDiff U₀ U₁ ((Scheme.Modules.toConstantScalars f).obj N) p) =
      Scheme.Modules.twoCechDiff f N U₀ U₁
        (constantSectionsEquiv f N U₀ p.1, constantSectionsEquiv f N U₁ p.2) :=
  chartDiff_apply U₀ U₁ _ p.1 p.2

variable [IsNoetherianRing A] [IsProper f]

/-- **The kernel of the difference of two charts is finitely generated.** -/
theorem finite_ker_chartDiff (hN : Scheme.Modules.coherent N) (hcov : U₀ ⊔ U₁ = ⊤) :
    Module.Finite A
      (LinearMap.ker (chartDiff U₀ U₁ ((Scheme.Modules.toConstantScalars f).obj N))) := by
  let _ := Scheme.Modules.sectionsModuleOver f N
  let _ := HasDerivedCategory.standard Y.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} A)
  have := Scheme.Modules.finite_cohomology_of_coherent f hN 0
  have := Module.Finite.equiv ((Scheme.Modules.cohomologyZeroEquiv f N).symm.trans
    (Scheme.Modules.sectionsEquivKerTwoCech f N hcov))
  obtain ⟨e⟩ := nonempty_ker_equiv_of_conj
    (f := chartDiff U₀ U₁ ((Scheme.Modules.toConstantScalars f).obj N))
    (f' := Scheme.Modules.twoCechDiff f N U₀ U₁)
    ((constantSectionsEquiv f N U₀).prodCongr (constantSectionsEquiv f N U₁))
    (constantSectionsEquiv f N (U₀ ⊓ U₁)) (constantSectionsEquiv_chartDiff f N)
  exact Module.Finite.equiv e.symm

/-- **The cokernel of the difference of two affine charts is finitely generated.** -/
theorem finite_cokernel_chartDiff (hN : Scheme.Modules.coherent N) (hU₀ : IsAffineOpen U₀)
    (hU₁ : IsAffineOpen U₁) (hcov : U₀ ⊔ U₁ = ⊤) :
    Module.Finite A (((Scheme.Modules.toConstantScalars f).obj N).obj.obj (op (U₀ ⊓ U₁)) ⧸
      LinearMap.range (chartDiff U₀ U₁ ((Scheme.Modules.toConstantScalars f).obj N))) := by
  let _ := Scheme.Modules.sectionsModuleOver f N
  let _ := HasDerivedCategory.standard Y.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} A)
  have : Y.IsSeparated := Scheme.Modules.isSeparated_of_spec f
  have : N.IsQuasicoherent := hN.1
  have := Scheme.Modules.finite_cohomology_of_coherent f hN 1
  have := Module.Finite.equiv (Scheme.Modules.cohomologyOneEquivTwoCech f N hU₀ hU₁ hcov).symm
  refine Module.Finite.equiv (M := Γ(N, U₀ ⊓ U₁) ⧸
      LinearMap.range (Scheme.Modules.twoCechDiff f N U₀ U₁))
    (Submodule.Quotient.equiv _ _ (constantSectionsEquiv f N (U₀ ⊓ U₁)) ?_).symm
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨_, (constantSectionsEquiv_chartDiff f N p).symm⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, ⟨((constantSectionsEquiv f N U₀).symm p.1, (constantSectionsEquiv f N U₁).symm p.2),
      rfl⟩, constantSectionsEquiv_chartDiff f N _⟩

/-- **The global sections are finitely generated.** -/
theorem finite_constantSections_top (hN : Scheme.Modules.coherent N) :
    Module.Finite A (((Scheme.Modules.toConstantScalars f).obj N).obj.obj (op (⊤ : Y.Opens))) := by
  let _ := Scheme.Modules.sectionsModuleOver f N
  let _ := HasDerivedCategory.standard Y.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} A)
  have := Scheme.Modules.finite_cohomology_of_coherent f hN 0
  have := Module.Finite.equiv (Scheme.Modules.cohomologyZeroEquiv f N).symm
  let e : (Scheme.Modules.sectionsFunctor f).obj N ≃ₗ[A] Γ(N, ⊤) :=
    (Scheme.Modules.sectionsFunctorEquiv f N).toLinearEquiv
      (Scheme.Modules.sectionsFunctorEquiv_smul f N)
  exact Module.Finite.equiv (e.trans (constantSectionsEquiv f N ⊤).symm)

end Coherent

section Family

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]

/-- With frames of the forms the module of one-forms is a vector bundle. -/
theorem isVectorBundle_formsModule
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
    {V : FDComod.{u, u} k H} (hgood : ConnectionAlongFst.HasFormFrames P V) :
    (ConnectionAlongFst.formsModule P V).IsVectorBundle :=
  (Scheme.Modules.isLocallyFreeOfRank_of_frames (n := Module.finrank k V) fun y => by
    obtain ⟨U, hy, ⟨e, he⟩, g, hg⟩ := hgood y
    obtain ⟨ε, hε, -⟩ := exists_frame_bundleKernel (MapOver.ofPullback P (firstFst X ▷ S))
      (ConnectionAlongFst.onDiagonal P) firstDiag_whisker_fst
      (ConnectionAlongFst.onDiagonal_ofPullback P) g hg he
    exact ⟨U, ε, hy, hε⟩).isVectorBundle

/-- **Both terms of the de Rham complex split on affine opens.** -/
theorem splitsOnAffines_deRhamTerms [(X ⊗ S).left.IsSeparated]
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
    {V : FDComod.{u, u} k H} (hgood : ConnectionAlongFst.HasFormFrames P V) {A : CommRingCat.{u}}
    (sA : S.left ⟶ Spec A) :
    SplitsOnAffines (𝟙 (X ⊗ S).left)
        (TwoChart.underlying ((ConnectionAlongFst.scalars (X := X) sA).obj (P.associatedBundle V)))
            ∧
      SplitsOnAffines (𝟙 (X ⊗ S).left)
        (TwoChart.underlying (ConnectionAlongFst.oneForms P sA V)) := by
  have := (isVectorBundle_formsModule hgood).isQuasicoherent
  have : (P.associatedBundle V).IsQuasicoherent :=
    P.isTorsorAction.isQuasicoherent_associatedBundle V
  have hM : SplitsOnAffines (𝟙 (X ⊗ S).left) (TwoChart.underlying
      ((ConnectionAlongFst.scalars (X := X) sA).obj (ConnectionAlongFst.formsModule P V))) :=
    splitsOnAffines_of_isQuasicoherent _
  exact ⟨splitsOnAffines_of_isQuasicoherent (P.associatedBundle V),
    hM.of_iso ((toAbelianSheaf _ _).mapIso (ConnectionAlongFst.formsIso P sA V))⟩

/-- **De Rham cohomology over a Noetherian base is finitely generated**, given frames of the
forms and two affine charts of a proper family. -/
theorem finite_deRhamHypercohomology
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
    (c : P.ConnectionAlongFst) {V : FDComod.{u, u} k H}
    (hgood : ConnectionAlongFst.HasFormFrames P V) {A : CommRingCat.{u}} [IsNoetherianRing A]
    (sA : S.left ⟶ Spec A) [IsProper ((CartesianMonoidalCategory.snd X S).left ≫ sA)]
    {U₀ U₁ : (X ⊗ S).left.Opens} (hU₀ : IsAffineOpen U₀) (hU₁ : IsAffineOpen U₁)
    (hcov : U₀ ⊔ U₁ = ⊤)
    (hplus : CochainComplex.IsStrictlyGE (HomologicalComplex.double (c.covariantDerivative sA V)
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) 0) (n : ℤ) :
    Module.Finite A (doubleHypercohomology (c.covariantDerivative sA V) hplus n) := by
  let f := (CartesianMonoidalCategory.snd X S).left ≫ sA
  have : (X ⊗ S).left.IsSeparated := Scheme.Modules.isSeparated_of_spec f
  have hv := isVectorBundle_formsModule hgood
  have hw := (P.isTorsorAction.isLocallyFreeOfRank_associatedBundle V).isVectorBundle
  have hF : Scheme.Modules.coherent (ConnectionAlongFst.formsModule P V) :=
    ⟨hv.isQuasicoherent, fun U hU => hv.moduleFinite hU⟩
  have hE : Scheme.Modules.coherent (P.associatedBundle V) :=
    ⟨hw.isQuasicoherent, fun U hU => hw.moduleFinite hU⟩
  obtain ⟨h₀, h₁⟩ := splitsOnAffines_deRhamTerms hgood sA
  let M' := (ConnectionAlongFst.scalars (X := X) sA).obj (ConnectionAlongFst.formsModule P V)
  let i := (sheafToPresheaf _ _).mapIso (ConnectionAlongFst.formsIso P sA V)
  let a₀ := (i.app (op U₀)).toLinearEquiv.prodCongr (i.app (op U₁)).toLinearEquiv
  let a := (i.app (op (U₀ ⊓ U₁))).toLinearEquiv
  have hcomm : ∀ p, a (chartDiff U₀ U₁ M' p) =
      chartDiff U₀ U₁ (ConnectionAlongFst.oneForms P sA V) (a₀ p) := fun p =>
    LinearMap.congr_fun (chartDiff_comp_twoChartMap (ConnectionAlongFst.formsIso P sA V).hom
        U₀ U₁) p
  let E' := (ConnectionAlongFst.scalars (X := X) sA).obj (P.associatedBundle V)
  have : Module.Finite A (LinearMap.ker (chartDiff U₀ U₁ E')) :=
    finite_ker_chartDiff f (P.associatedBundle V) hE hcov
  have : Module.Finite A (E'.obj.obj (op (U₀ ⊓ U₁)) ⧸ LinearMap.range (chartDiff U₀ U₁ E')) :=
    finite_cokernel_chartDiff f (P.associatedBundle V) hE hU₀ hU₁ hcov
  have : Module.Finite A (LinearMap.ker (chartDiff U₀ U₁ M')) :=
    finite_ker_chartDiff f (ConnectionAlongFst.formsModule P V) hF hcov
  have : Module.Finite A (M'.obj.obj (op (U₀ ⊓ U₁)) ⧸ LinearMap.range (chartDiff U₀ U₁ M')) :=
    finite_cokernel_chartDiff f (ConnectionAlongFst.formsModule P V) hF hU₀ hU₁ hcov
  obtain ⟨e⟩ := nonempty_ker_equiv_of_conj (f := chartDiff U₀ U₁ M') a₀ a hcomm
  have : Module.Finite A
      (LinearMap.ker (chartDiff U₀ U₁ (ConnectionAlongFst.oneForms P sA V))) :=
    Module.Finite.equiv e
  have : Module.Finite A ((ConnectionAlongFst.oneForms P sA V).obj.obj (op (U₀ ⊓ U₁)) ⧸
      LinearMap.range (chartDiff U₀ U₁ (ConnectionAlongFst.oneForms P sA V))) := by
    refine Module.Finite.equiv (M := M'.obj.obj (op (U₀ ⊓ U₁)) ⧸
      LinearMap.range (chartDiff U₀ U₁ M')) (Submodule.Quotient.equiv _ _ a ?_)
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨a₀ p, (hcomm p).symm⟩
    · rintro _ ⟨p, rfl⟩
      refine ⟨_, ⟨a₀.symm p, rfl⟩, (hcomm _).trans ?_⟩
      rw [a₀.apply_symm_apply]
  exact finite_hypercohomology_chart (c.covariantDerivative sA V) hU₀ hU₁
    (fun y => (hcov.ge (Opens.mem_top y))) (fun _ _ h h' => h.inf h') h₀ h₁ hplus n

/-- **The horizontal sections over a Noetherian base are finitely generated.** -/
theorem finite_ker_covariantDerivative
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
    (c : P.ConnectionAlongFst) (V : FDComod.{u, u} k H) {A : CommRingCat.{u}} [IsNoetherianRing A]
    (sA : S.left ⟶ Spec A) [IsProper ((CartesianMonoidalCategory.snd X S).left ≫ sA)] :
    Module.Finite A
      (LinearMap.ker ((c.covariantDerivative sA V).hom.app (op ⊤)).hom) := by
  have hw := (P.isTorsorAction.isLocallyFreeOfRank_associatedBundle V).isVectorBundle
  have : Module.Finite A
      (((ConnectionAlongFst.scalars (X := X) sA).obj (P.associatedBundle V)).obj.obj
        (op (⊤ : (X ⊗ S).left.Opens))) :=
    finite_constantSections_top ((CartesianMonoidalCategory.snd X S).left ≫ sA)
      (P.associatedBundle V) ⟨hw.isQuasicoherent, fun U hU => hw.moduleFinite hU⟩
  exact Module.Finite.of_injective
    (LinearMap.ker ((c.covariantDerivative sA V).hom.app (op ⊤)).hom).subtype Subtype.val_injective

end Family

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The product of a projective curve with a scheme is proper over it. -/
theorem isProper_snd_comp (S : Over (Spec (CommRingCat.of k))) :
    IsProper ((CartesianMonoidalCategory.snd X S).left ≫ 𝟙 S.left) := by
  have : IsProper (CartesianMonoidalCategory.snd X S).left :=
    MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback X.hom S.hom)
      (inferInstance : IsProper X.hom)
  rw [Category.comp_id]
  exact this

variable [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- On the product of a curve with the spectrum of a field the hypercohomology of a covariant
derivative is finite-dimensional. -/
theorem finite_deRhamHypercohomology_of_field {K : Type u} [Field K] [Algebra k K]
    {t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)}
    (ht : t = Spec.map (CommRingCat.ofHom (algebraMap k K)))
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (X ⊗ Over.mk t)}
    (c : P.ConnectionAlongFst) (V : FDComod.{u, u} k H) (C : Picard.TwoChartCover X.hom)
    (hplus : CochainComplex.IsStrictlyGE (HomologicalComplex.double
      (c.covariantDerivative (A := CommRingCat.of K) (𝟙 _) V)
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) 0) (n : ℤ) :
    Module.Finite (CommRingCat.of K)
      (doubleHypercohomology (c.covariantDerivative (A := CommRingCat.of K) (𝟙 _) V) hplus n) := by
  subst ht
  let S := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  obtain ⟨hU₀, hU₁, -, -, -⟩ := ConnectionAlongFst.preimage_twoChartCover
    (Y := Over.mk (CartesianMonoidalCategory.snd X S).left)
    (CartesianMonoidalCategory.fst X S).left (IsPullback.of_hasPullback _ _) C
  have hcov : (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₀ ⊔
      (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₁ = ⊤ := by
    rw [← Scheme.Hom.preimage_sup, C.sup_eq_top, Scheme.Hom.preimage_top]
  exact @finite_deRhamHypercohomology k _ H _ _ X S _ P c V
    (ConnectionAlongFst.hasFormFrames _ P V) (CommRingCat.of K) _ (𝟙 _)
    (isProper_snd_comp (X := X) S) _ _ hU₀ hU₁ hcov hplus n

/-- The same for a ring that is a field. -/
theorem finite_deRhamHypercohomology_of_isField {K : Type u} [CommRing K] (hK : IsField K)
    [Algebra k K]
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))}
    (c : P.ConnectionAlongFst) (V : FDComod.{u, u} k H)
    (hplus : CochainComplex.IsStrictlyGE (HomologicalComplex.double
      (c.covariantDerivative (A := CommRingCat.of K) (𝟙 _) V)
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) 0) (n : ℤ) :
    Module.Finite (CommRingCat.of K)
      (doubleHypercohomology (c.covariantDerivative (A := CommRingCat.of K) (𝟙 _) V) hplus n) := by
  obtain ⟨F, rfl⟩ : ∃ F : Field K, F.toCommRing = ‹CommRing K› := ⟨hK.toField, rfl⟩
  exact (ClassicalLanglands.Picard.exists_twoChartCover_etale X.hom).elim fun C _ =>
    finite_deRhamHypercohomology_of_field rfl c V C hplus n

/-- **At a field point the de Rham cohomology of an associated bundle is finite-dimensional.** -/
theorem finite_deRhamCohomology
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hA : IsField A.toBunPoint.algebra) (V : FDComod.{u, u} k H) (n : ℤ) :
    Module.Finite A.toBunPoint.algebra (A.deRhamCohomology V n) :=
  finite_deRhamHypercohomology_of_isField hA A.connection V
    ((CochainComplex.isStrictlyGE_iff _ _).2 fun _ hi =>
      HomologicalComplex.isZero_double_X _ _ _ (by omega) (by omega)) n

omit [IsAlgClosed k] in
/-- The horizontal sections over a ring that is a field. -/
theorem finite_ker_covariantDerivative_of_isField {K : Type u} [CommRing K] (hK : IsField K)
    [Algebra k K]
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))}
    (c : P.ConnectionAlongFst) (V : FDComod.{u, u} k H) :
    Module.Finite (CommRingCat.of K) (LinearMap.ker
      ((c.covariantDerivative (A := CommRingCat.of K) (𝟙 _) V).hom.app (op ⊤)).hom) := by
  obtain ⟨F, rfl⟩ : ∃ F : Field K, F.toCommRing = ‹CommRing K› := ⟨hK.toField, rfl⟩
  have : IsNoetherianRing (CommRingCat.of K) := inferInstanceAs (IsNoetherianRing K)
  let S := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  exact @finite_ker_covariantDerivative k _ H _ _ X S _ P c V (CommRingCat.of K) _ (𝟙 _)
    (isProper_snd_comp (X := X) S)

omit [IsAlgClosed k] in
/-- **At a field point the horizontal sections of an associated bundle are finite-dimensional.** -/
theorem finite_horizontalSections
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hA : IsField A.toBunPoint.algebra) (V : FDComod.{u, u} k H) :
    Module.Finite A.toBunPoint.algebra (A.horizontalSections V) :=
  finite_ker_covariantDerivative_of_isField hA A.connection V

end LanglandsSpectral
