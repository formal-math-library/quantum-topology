import Canon.ClassicalLanglands.Curve.CupProduct
import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffine
import Canon.Lemmas.ClassicalLanglands.Mukai.Seesaw
import Canon.Lemmas.FurtherNotions.IntegralCurve.Chart

/-!
# The theorem of Riemann and Roch on singular curves

On a proper integral curve over a field that is covered by two affine open sets, the degree of a
line bundle is its Euler characteristic less that of the structure sheaf. The curve may be singular,
and the field need not be algebraically closed.

## Main results

* `FurtherNotions.IntegralCurve.sectionDegree_eq_eulerCharacteristic_sub`: for a rational section.
* `FurtherNotions.IntegralCurve.hasLineDegree_iff_eulerCharacteristic`: for a line bundle.
-/

universe w w' u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
open ClassicalLanglands.Picard

noncomputable section

namespace FurtherNotions.IntegralCurve

variable {K : Type u} [Field K] {Y : Scheme.{u}} {q : Y ⟶ Spec (.of K)} [IsIntegral Y]
  {L : Y.Modules}

section TwoCharts

variable {U₀ U₁ : Y.Opens} (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (hcov : U₀ ⊔ U₁ = ⊤)
  [IsProper q] (hdim : ∀ y : Y, Order.coheight y ≤ 1)

include h₀ h₁ hcov in
omit [IsIntegral Y] in
/-- The Čech difference of a coherent module on two affine open sets has finite dimensional kernel
and cokernel. -/
theorem finite_twoCechDiff {M : Y.Modules} (hM : coherent M) :
    letI := sectionsModuleOver q M
    Module.Finite K (LinearMap.ker (twoCechDiff q M U₀ U₁)) ∧
      Module.Finite K (Γ(M, U₀ ⊓ U₁) ⧸ LinearMap.range (twoCechDiff q M U₀ U₁)) := by
  let := sectionsModuleOver q M
  have : M.IsQuasicoherent := hM.1
  have : Y.IsSeparated := isSeparated_of_spec q
  let := HasDerivedCategory.standard Y.Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of K))
  have : IsNoetherianRing (CommRingCat.of K) := inferInstanceAs (IsNoetherianRing K)
  have h0 := finite_cohomology_of_coherent q hM 0
  have h1 := finite_cohomology_of_coherent q hM 1
  exact ⟨Module.Finite.equiv ((cohomologyZeroEquiv q M).symm.trans
    (sectionsEquivKerTwoCech q M hcov)), Module.Finite.equiv
      (cohomologyOneEquivTwoCech q M h₀ h₁ hcov).symm⟩

include h₀ h₁ hcov hdim in
/-- The divisor of a section on the overlap of two affine open sets has the degree by which the
indices of the Čech differences differ. -/
theorem index_twoCechDiff_sub (hL : L.IsInvertible) [IsLocallyNoetherian Y] {p : Γ(L, U₀ ⊓ U₁)}
    (hp : p ≠ 0) :
    letI := sectionsModuleOver q L
    letI := sectionsModuleOver q (structureModule Y)
    (twoCechDiff q L U₀ U₁).index - (twoCechDiff q (structureModule Y) U₀ U₁).index =
        ∑ᶠ x, L.orderAt p x * q.residueDegree x ∧
      (Function.support fun x ↦ L.orderAt p x * q.residueDegree x).Finite := by
  let iL := sectionsModuleOver q L
  let iO := sectionsModuleOver q (structureModule Y)
  let alg (W : Y.Opens) : Algebra K Γ(Y, W) := (baseFunctions q W).toAlgebra
  have tow (W : Y.Opens) : IsScalarTower K Γ(Y, W) Γ(L, W) :=
    .of_algebraMap_smul fun r x ↦ rfl
  have : Y.IsSeparated := isSeparated_of_spec q
  have h₀₁ : IsAffineOpen (U₀ ⊓ U₁) := h₀.inf h₁
  obtain ⟨a₀, m₀, ha₀, hm₀, e₀⟩ := exists_multiple hL h₀ inf_le_left hp
  obtain ⟨a₁, m₁, ha₁, hm₁, e₁⟩ := exists_multiple hL h₁ inf_le_right hp
  let D : Γ(Y, U₀) × Γ(Y, U₁) →ₗ[K] Γ(Y, U₀ ⊓ U₁) := twoCechDiff q (structureModule Y) U₀ U₁
  have hf₀ (a : Γ(Y, U₀)) (ha : a ≠ 0) := finite_quotient_span (q := q) h₀ hdim ha
  have hf₁ (a : Γ(Y, U₁)) (ha : a ≠ 0) := finite_quotient_span (q := q) h₁ hdim ha
  have hf₀₁ (a : Γ(Y, U₀ ⊓ U₁)) (ha : a ≠ 0) := finite_quotient_span (q := q) h₀₁ hdim ha
  obtain ⟨s₀, t₀⟩ := finsum_mem_eq_index_sub hL h₀ rfl hf₀ inf_le_left hp ha₀ hm₀ e₀
  obtain ⟨s₁, t₁⟩ := finsum_mem_eq_index_sub hL h₁ rfl hf₁ inf_le_right hp ha₁ hm₁ e₁
  obtain ⟨s₀₁, t₀₁⟩ := hL.finrank_quotient_span_singleton_and_finite h₀₁ rfl hf₀₁ hp
  have hcomm : twoCechDiff q L U₀ U₁ ∘ₗ
      (multiples K (R := Γ(Y, U₀)) m₀).prodMap (multiples K (R := Γ(Y, U₁)) m₁) =
      multiples K (R := Γ(Y, U₀ ⊓ U₁)) p ∘ₗ D ∘ₗ
        (multiples K (R := Γ(Y, U₀)) a₀).prodMap (multiples K (R := Γ(Y, U₁)) a₁) := by
    refine LinearMap.ext fun ⟨r₀, r₁⟩ ↦ ?_
    change L.res _ (r₀ • m₀) - L.res _ (r₁ • m₁) =
      (Y.presheaf.map (homOfLE inf_le_left).op (r₀ * a₀) -
        Y.presheaf.map (homOfLE inf_le_right).op (r₁ * a₁)) • p
    rw [res_smul, res_smul, e₀, e₁, smul_smul, smul_smul, map_mul, map_mul, sub_smul]
  have hO := finite_twoCechDiff h₀ h₁ hcov (q := q) (isInvertible_unit Y).coherent
  have hM := finite_twoCechDiff h₀ h₁ hcov (q := q) hL.coherent
  have : Module.Finite K (LinearMap.ker D) := hO.1
  have : Module.Finite K (Γ(Y, U₀ ⊓ U₁) ⧸ LinearMap.range D) := hO.2
  have := hM.1
  have := hM.2
  have := finite_coker_multiples hL h₀ hf₀ hm₀
  have := finite_coker_multiples hL h₁ hf₁ hm₁
  have := finite_coker_multiples hL h₀₁ hf₀₁ hp
  have hν₀ : Module.Finite K (Γ(Y, U₀) ⧸ LinearMap.range (multiples K (R := Γ(Y, U₀)) a₀)) :=
    have := hf₀ a₀ ha₀
    .equiv (cokerMultiples K Γ(Y, U₀) a₀).symm
  have hν₁ : Module.Finite K (Γ(Y, U₁) ⧸ LinearMap.range (multiples K (R := Γ(Y, U₁)) a₁)) :=
    have := hf₁ a₁ ha₁
    .equiv (cokerMultiples K Γ(Y, U₁) a₁).symm
  have i₀ := smul_left_injective hL hm₀
  have i₁ := smul_left_injective hL hm₁
  have := nonempty_of_ne_zero hm₀
  have := nonempty_of_ne_zero hm₁
  have j₀ : Function.Injective (multiples K (R := Γ(Y, U₀)) a₀) := fun r r' h ↦
    mul_right_cancel₀ ha₀ h
  have j₁ : Function.Injective (multiples K (R := Γ(Y, U₁)) a₁) := fun r r' h ↦
    mul_right_cancel₀ ha₁ h
  obtain ⟨fμ, iμ⟩ := index_prodMap (f := multiples K (R := Γ(Y, U₀)) m₀)
    (g := multiples K (R := Γ(Y, U₁)) m₁) i₀ i₁
  obtain ⟨fν, iν⟩ := index_prodMap j₀ j₁
  have h := index_sub_eq_of_comp_eq (i₀.prodMap i₁) (j₀.prodMap j₁) (smul_left_injective hL hp)
    hcomm
  have hx (x : Y) : x ∈ U₀ ∨ x ∈ U₁ := hcov.ge (Set.mem_univ x)
  have hfin : (Function.support fun x ↦ L.orderAt p x * q.residueDegree x).Finite :=
    (t₀.union t₁).subset fun x h ↦ (hx x).imp (⟨·, h⟩) (⟨·, h⟩)
  refine ⟨?_, hfin⟩
  have hu := finsum_mem_union_inter' t₀ t₁
  rw [show (U₀ : Set Y) ∪ U₁ = Set.univ from Set.eq_univ_of_forall hx, finsum_mem_univ,
    ← TopologicalSpace.Opens.coe_inf, ← s₀₁] at hu
  have hip : (multiples K (R := Γ(Y, U₀ ⊓ U₁)) p).index =
      -Module.finrank K (Γ(L, U₀ ⊓ U₁) ⧸ Submodule.span Γ(Y, U₀ ⊓ U₁) {p}) := by
    rw [LinearMap.index_of_injective (smul_left_injective hL hp),
      (cokerMultiples K Γ(Y, U₀ ⊓ U₁) p).finrank_eq]
  change (twoCechDiff q L U₀ U₁).index - D.index = _
  rw [h, iμ, iν, hip]
  linarith

include h₀ h₁ hcov hdim in
/-- The degree of the divisor of a non-zero rational section is the difference of the indices of
the Čech differences. -/
theorem sectionDegree_eq_index_sub (hL : L.IsInvertible) [IsLocallyNoetherian Y]
    [Nonempty (U₀ ⊓ U₁ : Y.Opens)] {V : Y.Opens} {s : Γ(L, V)} (hs : s ≠ 0) :
    letI := sectionsModuleOver q L
    letI := sectionsModuleOver q (structureModule Y)
    L.sectionDegree q s =
      (twoCechDiff q L U₀ U₁).index - (twoCechDiff q (structureModule Y) U₀ U₁).index := by
  let := sectionsModuleOver q L
  let := sectionsModuleOver q (structureModule Y)
  have : Y.IsSeparated := isSeparated_of_spec q
  have h₀₁ : IsAffineOpen (U₀ ⊓ U₁) := h₀.inf h₁
  have := nonempty_of_ne_zero hs
  obtain ⟨x, hxV, hxU⟩ := nonempty_preirreducible_inter V.2 (U₀ ⊓ U₁).2
    (Set.nonempty_coe_sort.1 ‹_›) (Set.nonempty_coe_sort.1 ‹_›)
  have hVW : V ⊓ (U₀ ⊓ U₁) ≤ V := inf_le_left
  have : Nonempty (V ⊓ (U₀ ⊓ U₁) : Y.Opens) := ⟨⟨x, hxV, hxU⟩⟩
  have hs' : L.res hVW s ≠ 0 := hL.map_ne_zero hVW hs
  obtain ⟨a, m, ha, hm, e⟩ := exists_multiple hL h₀₁ (V := V ⊓ (U₀ ⊓ U₁)) inf_le_right hs'
  obtain ⟨e₁, f₁⟩ := index_twoCechDiff_sub h₀ h₁ hcov (q := q) hdim hL hm
  obtain ⟨e₂, f₂⟩ := index_twoCechDiff_sub h₀ h₁ hcov (q := q) hdim hL (hL.smul_ne_zero ha hm)
  rw [← finsum_mem_univ] at e₁ e₂
  have key := (two_mul_sub_eq_finsum_mem (F := fun x ↦ L.orderAt s x * q.residueDegree x)
    ⟨e₁, f₁.subset Set.inter_subset_right⟩ ⟨e₂, f₂.subset Set.inter_subset_right⟩ fun x ↦ by
      rw [hL.orderAt_smul ha hm, orderAt_eq_add hL inf_le_right hs' ha hm e,
        show L.orderAt (L.res hVW s) x = L.orderAt s x from hL.orderAt_map hVW hs x]
      ring).1
  rw [finsum_mem_univ] at key
  rw [sectionDegree, ← key]
  ring

include h₀ h₁ hcov hdim in
/-- The degree of a line bundle is the difference of the indices of the Čech differences. -/
theorem hasLineDegree_iff_index [Nonempty (U₀ ⊓ U₁ : Y.Opens)] {d : ℤ} :
    letI := sectionsModuleOver q L
    letI := sectionsModuleOver q (structureModule Y)
    L.HasLineDegree q d ↔ L.IsInvertible ∧
      (twoCechDiff q L U₀ U₁).index = d + (twoCechDiff q (structureModule Y) U₀ U₁).index := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  constructor
  · rintro ⟨_, _, hL, h⟩
    obtain ⟨V, hV, s, hs⟩ := hL.exists_isGenerator (genericPoint Y)
    have : Nonempty V := ⟨⟨_, hV⟩⟩
    have hs₀ : s ≠ 0 := fun h0 ↦ one_ne_zero (α := Γ(Y, V)) ((hs V le_rfl).1 (by
      simp only [h0, res, map_zero, smul_zero]))
    refine ⟨hL, ?_⟩
    rw [← h V s hs₀, sectionDegree_eq_index_sub h₀ h₁ hcov hdim hL hs₀, sub_add_cancel]
  · rintro ⟨hL, h⟩
    refine ⟨inferInstance, inferInstance, hL, fun V s hs ↦ ?_⟩
    rw [sectionDegree_eq_index_sub h₀ h₁ hcov hdim hL hs, h, add_sub_cancel_right]

include h₀ h₁ hcov in
omit [IsIntegral Y] [IsProper q] in
/-- The index of the Čech difference is the Euler characteristic. -/
theorem index_twoCechDiff [HasDerivedCategory.{w} Y.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of K))] [IsSeparated q]
    {M : Y.Modules} [M.IsQuasicoherent] :
    letI := sectionsModuleOver q M
    (twoCechDiff q M U₀ U₁).index = (Module.finrank K (cohomologyModule q M 0) : ℤ) -
      Module.finrank K (cohomologyModule q M 1) := by
  let := sectionsModuleOver q M
  have : Y.IsSeparated := isSeparated_of_spec q
  rw [LinearMap.index_eq_finrank_sub, ← (cohomologyOneEquivTwoCech q M h₀ h₁ hcov).finrank_eq,
    ← ((cohomologyZeroEquiv q M).symm.trans (sectionsEquivKerTwoCech q M hcov)).finrank_eq]

include h₀ h₁ hcov hdim in
/-- **The theorem of Riemann and Roch** for the divisor of a non-zero rational section of a line
bundle: its degree is the Euler characteristic of the line bundle less that of the structure
sheaf. -/
theorem sectionDegree_eq_eulerCharacteristic_sub [HasDerivedCategory.{w} Y.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of K))] [IsLocallyNoetherian Y]
    [Nonempty (U₀ ⊓ U₁ : Y.Opens)] (hL : L.IsInvertible) {V : Y.Opens} {s : Γ(L, V)} (hs : s ≠ 0) :
    L.sectionDegree q s = ((Module.finrank K (cohomologyModule q L 0) : ℤ) -
        Module.finrank K (cohomologyModule q L 1)) -
      (Module.finrank K (cohomologyModule q (structureModule Y) 0) -
        Module.finrank K (cohomologyModule q (structureModule Y) 1)) := by
  have := hL.isQuasicoherent
  have := isQuasicoherent_unit Y
  rw [sectionDegree_eq_index_sub h₀ h₁ hcov hdim hL hs, index_twoCechDiff h₀ h₁ hcov,
    index_twoCechDiff h₀ h₁ hcov]

include h₀ h₁ hcov hdim in
/-- **The theorem of Riemann and Roch** for a proper curve over a field, which may be singular. -/
theorem hasLineDegree_iff_eulerCharacteristic [HasDerivedCategory.{w} Y.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of K))]
    [Nonempty (U₀ ⊓ U₁ : Y.Opens)] {d : ℤ} :
    L.HasLineDegree q d ↔ L.IsInvertible ∧
      (Module.finrank K (cohomologyModule q L 0) : ℤ) - Module.finrank K (cohomologyModule q L 1) =
        d + (Module.finrank K (cohomologyModule q (structureModule Y) 0) -
          Module.finrank K (cohomologyModule q (structureModule Y) 1)) := by
  rw [hasLineDegree_iff_index h₀ h₁ hcov hdim]
  refine and_congr_right fun hL ↦ ?_
  have := hL.isQuasicoherent
  have := isQuasicoherent_unit Y
  rw [index_twoCechDiff h₀ h₁ hcov, index_twoCechDiff h₀ h₁ hcov]

end TwoCharts

end FurtherNotions.IntegralCurve
