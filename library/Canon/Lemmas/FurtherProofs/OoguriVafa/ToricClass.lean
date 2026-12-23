/-
The classes of the curves with boundary on the toric brane of ℂ³.
-/
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.FurtherProofs.OoguriVafa.PlaneDisc
import Canon.Lemmas.FurtherProofs.SkeinCount.ClassArea
import Canon.Lemmas.FurtherProofs.SkeinCount.ExactPair
import Canon.Lemmas.FurtherProofs.SkeinCount.SmallPerturbations
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Curve
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.MaslovZero

/-!
# Classes of curves on the toric brane

The first coordinate of a curve in `ℂ³` with boundary on the toric brane is a curve in the plane
with boundary away from zero.  Its class determines the class of the curve, and for a holomorphic
curve it is a positive multiple of the class of the disc.

## Main definitions and results

* `FurtherProofs.OoguriVafa.planeClass`: the class of the first coordinate.
* `FurtherProofs.OoguriVafa.bijective_planeClass`: it determines the class of the curve.
* `FurtherProofs.OoguriVafa.exists_pos_planeClass`: holomorphic curves.
* `FurtherProofs.OoguriVafa.isCount_zero_of_planeClass_neg`: the count of the other classes.
-/

open AlgebraicTopology CategoryTheory JHolomorphic Set SkeinCount SkeinCount.ToricDisc
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- The plane without zero has the homotopy type of the circle, by the direction. -/
theorem exists_planeHomotopyEquiv : ∃ h : ContinuousMap.HomotopyEquiv ({0}ᶜ : Set ℂ) Circle,
    ∀ z, (h.toFun z : ℂ) = z / ‖(z : ℂ)‖ :=
  ⟨(unitsHomeomorphNeZero (G₀ := ℂ)).symm.toHomotopyEquiv.trans
    Manifold.PuncturedTangentBundle.unitsDirectionHomotopyEquiv, fun z =>
    (Circle.coe_unitDirection _ (fun u => u.ne_zero) _).trans (congrArg (fun z : ℂ => z / ‖z‖)
      (congrArg Subtype.val (unitsHomeomorphNeZero.apply_symm_apply z)))⟩

/-- The toric brane has the homotopy type of the circle, by the direction around the axis. -/
theorem exists_toricHomotopyEquiv :
    ∃ h : ContinuousMap.HomotopyEquiv (thickening punctured) Circle,
      ∀ m, (h.toFun m : ℂ) = horizontal m.1 / ‖horizontal m.1‖ := by
  let f : C(thickening punctured, ({0}ᶜ : Set ℂ)) :=
    ⟨fun m => ⟨horizontal m.1, mem_thickening_punctured.1 m.2⟩,
      (horizontal.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let g : C(({0}ᶜ : Set ℂ), thickening punctured) :=
    ⟨fun z => ⟨lift z, mem_thickening_punctured.2 ((horizontal_lift _).trans_ne z.2)⟩, by
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
      fin_cases k
      exacts [Complex.continuous_re.comp continuous_subtype_val,
        Complex.continuous_im.comp continuous_subtype_val, continuous_const]⟩
  have hf : f.comp g = ContinuousMap.id _ :=
    ContinuousMap.ext fun z => Subtype.ext (horizontal_lift z)
  have hm : ∀ q : unitInterval × thickening punctured,
      !₂[q.2.1 0, q.2.1 1, q.1 * q.2.1 2] ∈ thickening punctured := fun q => by
    have h := mem_thickening_punctured.1 q.2.2
    rw [horizontal_apply] at h
    exact mem_thickening_punctured.2 ((horizontal_apply _).trans_ne h)
  obtain ⟨h, hh⟩ := exists_planeHomotopyEquiv
  refine ⟨ContinuousMap.HomotopyEquiv.trans
    ⟨f, g, ⟨⟨⟨fun q => ⟨_, hm q⟩, by fun_prop⟩, fun m => Subtype.ext (by
      show !₂[m.1 0, m.1 1, ((0 : unitInterval) : ℝ) * m.1 2] = lift (horizontal m.1)
      rw [Icc.coe_zero, zero_mul, horizontal_apply]
      rfl), fun m => Subtype.ext (by
      show !₂[m.1 0, m.1 1, ((1 : unitInterval) : ℝ) * m.1 2] = m.1
      rw [Icc.coe_one, one_mul]
      ext k
      fin_cases k <;> rfl)⟩⟩, hf ▸ .refl _⟩ h, fun m => hh _⟩

/-- The first coordinate is not zero on the toric brane. -/
theorem mapsTo_fst_torus : MapsTo (ContinuousMap.fst : C(ℂ × ℂ × ℂ, ℂ)) (range torus) {0}ᶜ := by
  rintro _ ⟨m, rfl⟩ h
  have h0 := mem_thickening_punctured.1 m.2
  have h1 : horizontal m.1 / ‖horizontal m.1‖ * √(1 + ‖level m.1‖ ^ 2) = 0 := h
  have h2 : 0 < √(1 + ‖level m.1‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  simp [h0, h2.ne'] at h1

/-- The class of the first coordinate. -/
def planeClass : relativeHomology ℤ (univ : Set (ℂ × ℂ × ℂ)) (range torus) (subset_univ _) 2 →+
    relativeHomology ℤ (univ : Set ℂ) {0}ᶜ (subset_univ _) 2 :=
  (relativeHomology.map ℤ (ContinuousMap.fst : C(ℂ × ℂ × ℂ, ℂ)) (subset_univ _) (subset_univ _)
    (mapsTo_univ _ _) mapsTo_fst_torus 2).hom.toAddMonoidHom

/-- **The class of the first coordinate** determines the class of a curve on the toric brane. -/
theorem bijective_planeClass : Function.Bijective planeClass := by
  obtain ⟨h, hh⟩ := exists_toricHomotopyEquiv
  obtain ⟨k, hk⟩ := exists_planeHomotopyEquiv
  have hT := (isLagrangianEmbedding_brane isTube_punctured).1.isEmbedding
  have hcomp : k.toFun.comp (restrictPair _ mapsTo_fst_torus) =
      (hT.toHomeomorph.symm.toHomotopyEquiv.trans h).toFun := by
    refine ContinuousMap.ext fun x => ?_
    obtain ⟨m, rfl⟩ := hT.toHomeomorph.surjective x
    have h0 := norm_ne_zero_iff.2 (mem_thickening_punctured.1 m.2)
    have h1 : 0 < √(1 + ‖level m.1‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h2 : (h.toFun (hT.toHomeomorph.symm (hT.toHomeomorph m)) : ℂ) =
        horizontal m.1 / ‖horizontal m.1‖ := by rw [Homeomorph.symm_apply_apply, hh]
    refine Circle.ext ((hk _).trans (Eq.trans ?_ h2.symm))
    show horizontal m.1 / ‖horizontal m.1‖ * √(1 + ‖level m.1‖ ^ 2) /
      (‖horizontal m.1 / ‖horizontal m.1‖ * √(1 + ‖level m.1‖ ^ 2)‖ : ℂ) = _
    rw [norm_mul, norm_div, Complex.norm_real, norm_norm, div_self h0, one_mul, Complex.norm_real,
      Real.norm_of_nonneg h1.le, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 h1.ne')]
  have h1 := quasiIso_singularChainMap_of_homotopyEquiv ℤ _ k fun _ => rfl
  have h2 := quasiIso_singularChainMap_of_homotopyEquiv ℤ _
    (hT.toHomeomorph.symm.toHomotopyEquiv.trans h) fun _ => rfl
  rw [← hcomp, singularChainMap_comp] at h2
  have := (Homeomorph.Set.univ ℂ).contractibleSpace
  have := (Homeomorph.Set.univ (ℂ × ℂ × ℂ)).contractibleSpace
  have := relativeHomology.isIso_map_of_quasiIso ℤ (ContinuousMap.fst : C(ℂ × ℂ × ℂ, ℂ))
    (subset_univ (range torus)) (subset_univ {0}ᶜ) (mapsTo_univ _ _) mapsTo_fst_torus
    (quasiIso_singularChainMap_of_contractibleSpace ℤ _)
    (quasiIso_of_comp_right _ (singularChainMap ℤ k.toFun)) 2
  exact ConcreteCategory.bijective_of_isIso (relativeHomology.map ℤ
    (ContinuousMap.fst : C(ℂ × ℂ × ℂ, ℂ)) (subset_univ (range torus)) (subset_univ {0}ᶜ)
    (mapsTo_univ _ _) mapsTo_fst_torus 2)

/-- An integer that is `1` on the class of the disc determines the class of the first coordinate. -/
theorem planeClass_eq_zsmul {δ : relativeHomology ℤ (univ : Set ℂ) {0}ᶜ (subset_univ _) 2 →+ ℤ × ℤ}
    (hδ : δ (discClass {0}ᶜ fun z => z) = (1, 0))
    {A : relativeHomology ℤ (univ : Set (ℂ × ℂ × ℂ)) (range torus) (subset_univ _) 2} {k : ℤ}
    (h : δ (planeClass A) = (k, 0)) : planeClass A = k • discClass {0}ᶜ fun z => z := by
  obtain ⟨l, hl⟩ := bijective_zsmul_discClass.2 (planeClass A)
  have h1 : l • ((1, 0) : ℤ × ℤ) = (k, 0) := by
    rw [← hδ, ← map_zsmul, ← h]
    exact congrArg δ hl
  have h2 : l = k := by simpa using congrArg Prod.fst h1
  exact h2 ▸ hl.symm

/-- The area of a curve on the toric brane is determined by its class. -/
theorem exists_toricArea : ∃ a : relativeHomology ℤ (univ : Set (ℂ × ℂ × ℂ)) (range torus)
    (subset_univ _) 2 →+ ℝ, ∀ (S : Type) [TopologicalSpace S]
      [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S]
      (u : S → ℂ × ℂ × ℂ) (A), ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ u → HasClass (range torus) u A →
        Manifold.integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
          (Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) u symplectic.toFun) = a A := by
  obtain ⟨h, -⟩ := exists_toricHomotopyEquiv
  have hT := isLagrangianEmbedding_brane isTube_punctured
  have : Nonempty (thickening punctured) := ⟨h.invFun 1⟩
  have hM : IsSmoothRetract (𝓡 3) (thickening punctured) := isSmoothRetract_opens
  refine exists_area_hom symplectic isSmoothRetract_self hM hT.1 ?_ rfl
  funext m
  ext v
  refine (congrArg (symplectic.toFun (torus m)) (funext fun k => ?_)).trans
    (hT.2.2 m (v 0) (v 1))
  fin_cases k <;> rfl

/-- The standard complex structure of `ℂ³`. -/
theorem acs_zero_apply (x v : ℂ × ℂ × ℂ) : acs 0 x v = Complex.I • v := by
  refine (structureMap_apply _ _ _).trans ?_
  simp
  rfl

/-- It is compatible with the standard form. -/
theorem symplectic_acs_zero (x v w : ℂ × ℂ × ℂ) :
    symplectic.toFun x ![acs 0 x v, acs 0 x w] = symplectic.toFun x ![v, w] := by
  refine (congrArg₂ (fun a b => form ![a, b]) (acs_zero_apply x v) (acs_zero_apply x w)).trans
    (Eq.trans ?_ (form_apply v w).symm)
  simp [form_apply, Complex.mul_im]

/-- The first coordinate of the disc. -/
theorem planeClass_of_bareDisc {D} (hD : HasClass (range torus) bareDisc.toFun D) :
    planeClass D = discClass {0}ᶜ fun z => z :=
  hasClass_planeDisc_iff.1 (hD.map ContinuousMap.fst mapsTo_fst_torus)

/-- **Holomorphic curves on the toric brane** wind around the axis in the direction of the disc,
also for structures close to the standard one. -/
theorem exists_pos_planeClass {u : BareMap (range torus)} [Nonempty u.carrier] {ε : ℝ}
    (hε : ε ^ 2 < 1) {J' : u.carrier → ∀ x : ℂ × ℂ × ℂ,
      TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x}
    (hJ' : ∀ p x, IsWithin symplectic (acs 0) ε x (J' p x) (acs 0 x)) (hu : u.IsHolomorphic J')
    {A} (hA : HasClass (range torus) u.toFun A) :
    ∃ k : ℤ, 0 < k ∧ planeClass A = k • discClass {0}ᶜ fun z => z := by
  obtain ⟨a, ha⟩ := exists_toricArea
  obtain ⟨D, hD, -⟩ := existsUnique_hasClass bareDisc.continuous_toFun bareDisc.mapsTo_boundary
  obtain ⟨k, hk⟩ := bijective_zsmul_discClass.2 (planeClass A)
  have h1 : 0 < a A := ha _ _ _ hu.1 hA ▸ integral_pos_of_isHolomorphic
    (isAlmostComplexStructure_acs 0) isTamed_acs_zero symplectic_acs_zero hε hJ' hu
      (Classical.arbitrary _)
  have h2 : 0 < a D := ha _ _ _ (isHolomorphic_bareDisc 0).1 hD ▸ integral_pos_of_isHolomorphic
    (isAlmostComplexStructure_acs 0) isTamed_acs_zero symplectic_acs_zero hε
      (fun _ x => isWithin_self isTamed_acs_zero ε x _) (isHolomorphic_bareDisc 0)
      (Canon.Models.CayleyDisc.pole true)
  have h3 : A = k • D := bijective_planeClass.1 (by
    rw [map_zsmul, planeClass_of_bareDisc hD]
    exact hk.symm)
  rw [h3, map_zsmul, zsmul_eq_mul] at h1
  exact ⟨k, Int.cast_pos.1 ((pos_iff_pos_of_mul_pos h1).2 h2), hk.symm⟩

/-- **Curves that wind in the other direction** do not count. -/
theorem isCount_zero_of_planeClass_neg
    {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation punctured)}
    {𝔰 : Manifold.SpinStructureB _ p₀} (B : Brane (acs 0) torus 𝔰) {S : Set (BareMap (range torus))}
    {A} (hS : ∀ u ∈ S, HasClass (range torus) u.toFun A) {k : ℤ} (hk : k < 0)
    (hA : planeClass A = k • discClass {0}ᶜ fun z => z) :
    IsCount B symplectic (isAlmostComplexStructure_acs 0) S (0 : CompletedSkein punctured) := by
  have h0 {Λ : Perturbation symplectic (acs 0) (range torus)} (hΛ : Λ.IsSmall (1 / 2)) (u) :
      u ∉ moduli Λ A := by
    rintro ⟨⟨l, hl⟩, hu⟩
    rcases isEmpty_or_nonempty u.carrier with h | h
    · have h1 := (existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary).unique hu
        (hasClass_zero u.continuous_toFun fun p => isEmptyElim p)
      rw [h1, map_zero] at hA
      exact hk.ne (bijective_zsmul_discClass.1 (hA.symm.trans (zero_zsmul _).symm))
    · obtain ⟨m, hm, h'⟩ := exists_pos_planeClass (by norm_num) (hΛ u l) hl hu
      exact (hk.trans hm).ne (bijective_zsmul_discClass.1 (hA.symm.trans h'))
  refine isCount_coe_iff.2 ⟨isMaslovZero_torus, A, hS, fun n =>
    ⟨frequently_of_apply_copies (hJ := isAlmostComplexStructure_acs 0) (ht := isTamed_acs_zero)
      (hN := one_pos) ?_, hasBasis_smallPerturbations.eventually_iff.2
        ⟨1 / 2, one_half_pos, fun Λ hΛ _ => ⟨0, Fin.elim0, Fin.elim0, ⟨fun k => k.elim0,
          fun v ⟨hv, ⟨_, hk, _⟩, _⟩ => (h0 hΛ v ⟨hk, hS v hv⟩).elim⟩, fun k => k.elim0, rfl⟩⟩⟩⟩
  have h1 := h0 (Perturbation.isSmall_copies _ (isAlmostComplexStructure_acs 0) isTamed_acs_zero
    one_pos _)
  exact ⟨⟨0, Fin.elim0, fun k => k.elim0, fun v ⟨hv, ⟨_, hk, _⟩, _⟩ => (h1 v ⟨hk, hv⟩).elim⟩,
    fun v ⟨hv, ⟨_, hk, _⟩, _⟩ => (h1 v ⟨hk, hv⟩).elim⟩

end FurtherProofs.OoguriVafa
