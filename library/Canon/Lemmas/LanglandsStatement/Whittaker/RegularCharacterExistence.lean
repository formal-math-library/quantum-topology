import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Scale
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.CanonicalDuality
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularCharacter

/-!
# Maps to the canonical bundle have characters of `Bun_{N,F}`

On two affine charts with sections of `F` the crossed functions of a point differ by a tensor times
a frame of `L_α`. A functional that is zero on the Čech differences has one value at this tensor,
natural in the point. So every family of maps `L_α → ω` has a character.

## Main results

* `LanglandsStatement.exists_isCechTrace`: traces on the first cohomology of `ω`.
* `LanglandsStatement.exists_isCharacterOf`: the character.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry ClassicalLanglands HopfAlgebra PositiveGradedBialgebra BunUnipotent.Cospan
open AlgebraicGeometry.Scheme.Modules (sectionRes)
open scoped TensorProduct

namespace LanglandsStatement

section Values

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.torusGroup C} {α : X} {ξ a : H ⧸ P.borel} {U₀ U₁ : C.left.Opens}
  {l : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁) → k}

/-- The values at the points are natural. -/
theorem HasClassValue.map {A A' : BunUnipotentPoint P C F} (m : A ⟶ A') {s : A.borel.algebra}
    (hs : HasClassValue ξ a U₀ U₁ l A s) : HasClassValue ξ a U₀ U₁ l A' (m.borel.map.hom s) := by
  obtain ⟨f₀, f₁, n, c, r, hf₀, hf₁, hf, rfl⟩ := hs
  refine ⟨pullHom m U₀ f₀, pullHom m U₁ f₁, n, c, fun j ↦ m.borel.map.hom (r j),
    isCrossed_pullHom m hf₀, isCrossed_pullHom m hf₁, ?_, by simp only [map_sum, map_smul]⟩
  rw [← pullHom_totalRes m (inf_le_left : U₀ ⊓ U₁ ≤ U₀),
    ← pullHom_totalRes m (inf_le_right : U₀ ⊓ U₁ ≤ U₁), ← map_sub, hf, map_sum]
  simp only [map_mul, pullHom_scalarFunctions, pullHom_pullFixed]

/-- On an open with a section of `F` the line of a character has a frame without zeros. -/
private theorem exists_lineFrame {U : C.left.Opens} {σ : openOver U ⟶ F.tot}
    (hσ : σ ≫ F.proj = openι U) (α : X) :
    ∃ e : Γ(F.associatedBundle (FDComod.character k α), U),
      (F.associatedBundle (FDComod.character k α)).IsTrivializingSection e ∧
        IsUnit (lineFunction e) := by
  obtain ⟨g, hg, -⟩ := SplitTorus.existsUnique_translation_section F _ hσ
  let e : Γ(F.associatedBundle (FDComod.character k α), U) :=
    ⟨_, SplitTorus.frameFun_tmul_mem F hσ hg α⟩
  refine ⟨e, SplitTorus.isTrivializingSection_frame F hσ hg α, ?_⟩
  rw [lineFunction_eq (s := e) (a := SplitTorus.frameFun F g (-α)) rfl]
  exact IsUnit.of_mul_eq_one (SplitTorus.frameFun F g α)
    ((mul_comm _ _).trans (SplitTorus.charFun_mul_neg g α))

variable [CharZero k] [Algebra.FiniteType k H] [DecidableEq X] {deg : X →+ ℤ}
  (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
  {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel} (hinj : Function.Injective P.productHom)
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)

include hA hinj hr in
/-- **Every point has one value** if the functional is zero on the Čech differences. -/
theorem existsUnique_hasClassValue (ha : Coalgebra.comul (R := k) a =
      r (AddMonoidAlgebra.single α 1) ⊗ₜ[k] a + a ⊗ₜ[k] 1)
    (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (h₀₁ : IsAffineOpen (U₀ ⊓ U₁))
    {σ₀ : openOver U₀ ⟶ F.tot} (hσ₀ : σ₀ ≫ F.proj = openι U₀)
    {σ₁ : openOver U₁ ⟶ F.tot} (hσ₁ : σ₁ ≫ F.proj = openι U₁)
    (hadd : ∀ x y, l (x + y) = l x + l y)
    (hsmul : ∀ (b : k) x, l ((show Γ(C.left, U₀ ⊓ U₁) from
      algebraMap k (overSections C.hom (U₀ ⊓ U₁)) b) • x) = b * l x)
    (hzero : ∀ p q, l (sectionRes _ inf_le_left p - sectionRes _ inf_le_right q) = 0)
    (A : BunUnipotentPoint P C F) :
    ∃! s, HasClassValue (r (AddMonoidAlgebra.single α 1)) a U₀ U₁ l A s := by
  let L := F.associatedBundle (FDComod.character k α)
  obtain ⟨e₀, ht₀, he₀⟩ := exists_lineFrame hσ₀ α
  obtain ⟨e₁, ht₁, he₁⟩ := exists_lineFrame hσ₁ α
  let res₀ := sectionRes L (inf_le_left : U₀ ⊓ U₁ ≤ U₀)
  let res₁ := sectionRes L (inf_le_right : U₀ ⊓ U₁ ≤ U₁)
  have hframe : ∀ x : Γ(L, U₀ ⊓ U₁), ∃ o : Γ(C.left, U₀ ⊓ U₁), o • res₀ e₀ = x :=
    (ht₀ (U₀ ⊓ U₁) inf_le_left).2
  obtain ⟨v, hv⟩ := hframe (res₁ e₁)
  let ℓ : overSections C.hom (U₀ ⊓ U₁) →ₗ[k] k :=
    { toFun := fun o => l ((show Γ(C.left, U₀ ⊓ U₁) from o) • res₀ e₀)
      map_add' := fun o o' => (congrArg l (add_smul (R := Γ(C.left, U₀ ⊓ U₁)) _ _ _)).trans
        (hadd _ _)
      map_smul' := fun b o => by
        rw [Algebra.smul_def]
        exact (congrArg l (mul_smul (α := Γ(C.left, U₀ ⊓ U₁)) _ _ _)).trans (hsmul b _) }
  have hres : ∀ {V : C.left.Opens} (h : U₀ ⊓ U₁ ≤ V) (o : overSections C.hom V) (e : Γ(L, V)),
      sectionRes L h ((show Γ(C.left, V) from o) • e) =
        (show Γ(C.left, U₀ ⊓ U₁) from curveRes h o) • sectionRes L h e := fun h o e =>
    (Scheme.Modules.sectionRes_smul L h _ e).trans
      (congrArg (· • sectionRes L h e) (overMap_res h o).symm)
  have hℓ₀ : ∀ o, ℓ (curveRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) o) = 0 := fun o => by
    have h := hzero ((show Γ(C.left, U₀) from o) • e₀) 0
    rwa [map_zero, sub_zero, hres inf_le_left o e₀] at h
  have hℓ₁ : ∀ o, ℓ ((show overSections C.hom (U₀ ⊓ U₁) from v) *
      curveRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) o) = 0 := fun o => by
    have h := hzero 0 (-((show Γ(C.left, U₁) from o) • e₁))
    rw [map_zero, map_neg, zero_sub, neg_neg, hres inf_le_right o e₁] at h
    refine (congrArg l ?_).trans h
    refine Eq.trans ?_ (congrArg (_ • ·) hv)
    exact (congrArg (· • res₀ e₀) (mul_comm _ _)).trans
      (smul_smul (α := L.presheaf.obj (op (U₀ ⊓ U₁))) _ _ _).symm
  have htensor {s : A.borel.algebra}
      (hs : HasClassValue (r (AddMonoidAlgebra.single α 1)) a U₀ U₁ l A s) :
      ∃ (f₀ : borelFunctions A U₀) (f₁ : borelFunctions A U₁)
        (Q : overSections C.hom (U₀ ⊓ U₁) ⊗[k] A.borel.algebra),
        A.borel.torsor.IsCrossed (r (AddMonoidAlgebra.single α 1)) a (preimageOpen A U₀) f₀ ∧
          A.borel.torsor.IsCrossed (r (AddMonoidAlgebra.single α 1)) a (preimageOpen A U₁) f₁ ∧
          totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_left) f₀ -
              totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_right) f₁ =
            baseFunctions A (U₀ ⊓ U₁) Q * totalRes _ A.borel.torsor.proj.left
              (preimageOpen_mono A inf_le_left) (pullFixed A U₀ (lineFunction e₀)) ∧
          s = TensorProduct.lid k A.borel.algebra (ℓ.rTensor A.borel.algebra Q) := by
    obtain ⟨f₀, f₁, n, c, t, hf₀, hf₁, hf, rfl⟩ := hs
    choose o ho using fun j ↦ hframe (c j)
    refine ⟨f₀, f₁, ∑ j, (show overSections C.hom (U₀ ⊓ U₁) from o j) ⊗ₜ t j, hf₀, hf₁, ?_, ?_⟩
    · rw [hf, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ ho j ▸ scalarFunctions_mul_pullFixed A (o j) (t j)
    · rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ ho j ▸ rfl
  obtain ⟨f₀, f₁, Q, hf₀, hf₁, hf⟩ :=
    exists_isCrossed_sub_eq he₀ A hinj hr hA ha h₀ h₁ h₀₁ σ₀ hσ₀ σ₁ hσ₁
  obtain ⟨n, o, t, rfl⟩ := TensorProduct.exists_sum_tmul_eq Q
  refine ⟨∑ j, ℓ (o j) • t j, ⟨f₀, f₁, n, fun j ↦ (show Γ(C.left, U₀ ⊓ U₁) from o j) • res₀ e₀, t,
    hf₀, hf₁, ?_, rfl⟩, fun s hs ↦ ?_⟩
  · rw [hf, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ (scalarFunctions_mul_pullFixed A (o j) (t j)).symm
  · obtain ⟨g₀, g₁, Q', hg₀, hg₁, hg, rfl⟩ := htensor hs
    refine (lid_rTensor_eq_of_isCrossed hv.symm he₀ he₁ A hinj hr h₀ h₁ h₀₁ hℓ₀ hℓ₁ hg₀ hg₁ hf₀ hf₁
      hg hf).trans ?_
    simp

end Values

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom]

/-- The canonical bundle has a trace on every two charts. -/
theorem exists_isCechTrace {U₀ U₁ : C.left.Opens} (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
    (h : U₀ ⊔ U₁ = ⊤) : ∃ t, IsCechTrace (C := C) U₀ U₁ t := by
  have := (Scheme.isVectorBundle_canonicalBundle C.hom).isQuasicoherent
  obtain ⟨t, h₂, h₃, h₄, h₅⟩ := exists_cechFunctional (Scheme.canonicalBundle C.hom) ⟨Iso.refl _⟩
    h₀ h₁ h
  exact ⟨t, h₀, h₁, h, h₂, h₃, h₄, h₅⟩

omit [IsAlgClosed k] [CharZero k] in
/-- The trace of a multiple. -/
theorem IsCechTrace.app_scale {U₀ U₁ : C.left.Opens}
    {t : Γ(Scheme.canonicalBundle C.hom, U₀ ⊓ U₁) → k} (ht : IsCechTrace U₀ U₁ t) (b : k)
    (c : Γ(Scheme.canonicalBundle C.hom, U₀ ⊓ U₁)) :
    t ((Scheme.Modules.scale _ (algebraMap k (overSections C.hom ⊤) b)).app _ c) = b * t c := by
  refine (congrArg t (congrArg (· • c) ?_)).trans (ht.map_smul b c)
  exact (overMap_res le_top _).symm.trans
    ((overMap (𝟙 C.left) (Category.id_comp C.hom) le_top).commutes b)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : IsReductive k H) {P : Pinning k H X}
  {F : SchemeTorsor P.toBorelTorus.torusGroup C}

include hG in
/-- **Every family of maps `L_α → ω` has a character of `Bun_{N,F}`.** -/
theorem exists_isCharacterOf (f : ∀ α : P.simpleRoots,
    F.associatedBundle (FDComod.character k α.1) ⟶ Scheme.canonicalBundle C.hom) :
    ∃ χ, IsCharacterOf P f χ := by
  classical
  have : IsIntegral C.left := CurveBridge.isIntegral C.hom
  obtain ⟨deg, hA, -⟩ := P.toBorelTorus.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  let _ : RightActObj (SplitTorus.scheme k X) F.tot :=
    { act := F.act, act_one := F.action.act_one_point, act_mul := F.action.act_mul }
  have := F.flat
  have := F.surjective
  have := F.locallyOfFinitePresentation
  obtain ⟨U₀, U₁, h₀, h₁, t₀, t₁, ht₀, ht₁, hcov, h₀₁, -⟩ :=
    SplitTorus.exists_twoCharts (C := C) (M := X) (π := F.proj) F.isPullback
  have hσ₀ : (SplitTorus.openToChart h₀ ≫ t₀) ≫ F.proj = openι U₀ := by
    rw [Category.assoc, ht₀, SplitTorus.openToChart_chartι]
  have hσ₁ : (SplitTorus.openToChart h₁ ≫ t₁) ≫ F.proj = openι U₁ := by
    rw [Category.assoc, ht₁, SplitTorus.openToChart_chartι]
  obtain ⟨t, ht⟩ := exists_isCechTrace (C := C) h₀ h₁ hcov
  choose ξ a hcoord r hr hξ using fun α : P.simpleRoots ↦ exists_isSimpleRootCoordinate P hG α.2
  choose s hs huniq using fun α : P.simpleRoots ↦ existsUnique_hasClassValue
    (l := fun c ↦ t ((f α).app (U₀ ⊓ U₁) c)) hA hinj (hr α) (hξ α ▸ (hcoord α).comul_coordinate)
    h₀ h₁ h₀₁ hσ₀ hσ₁ (fun x y ↦ by rw [map_add, ht.map_add])
    (fun b x ↦ by rw [Scheme.Modules.Hom.app_smul, ht.map_smul])
    (fun p q ↦ (ht.eq_zero_iff _).2 ⟨(f α).app U₀ p, (f α).app U₁ q, by
      rw [map_sub, Scheme.Modules.app_sectionRes, Scheme.Modules.app_sectionRes]⟩)
  obtain ⟨χ, hχ⟩ := exists_lineValue_eq_finsum hG P s fun α A A' m ↦
    huniq α A' _ ((hs α A).map m)
  exact ⟨χ, U₀, U₁, t, ht, s, fun α ↦ ⟨ξ α, a α, hcoord α, hξ α ▸ hs α⟩, hχ⟩

end LanglandsStatement
