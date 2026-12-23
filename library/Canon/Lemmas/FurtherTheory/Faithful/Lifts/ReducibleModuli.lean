/-
Lifts of the mapping classes and of the twists where the moduli space has reducible classes.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Reducible
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Twist
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Action

/-!
# Mapping classes and twists over a moduli space with reducible classes

## Main results

* `FurtherTheory.Faithful.HasPhaseFunctions.nonempty_bundleLift_smul`: the mapping classes lift to
  the prequantum line bundle.
* `FurtherTheory.Faithful.HasPhaseFunctions.nonempty_bundleLift_isTwist`: so do the twists by
  characters.
-/

open FlatConnection Matrix QuantumRep.SUn Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- The mapping classes take smooth curves of representations to smooth curves. -/
theorem IsSmoothCurve.smul {γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)}
    (hγ : IsSmoothCurve γ) (α : SurfaceGroupExtension.centreAut g) :
    IsSmoothCurve fun t => α • γ t := fun x i j => by
  obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ ((α⁻¹).1 (PresentedGroup.of (some x)))
  convert hγ.contDiff_lift w i j using 2 with t
  show (PresentedGroup.toGroup (γ t).2.1 ((α⁻¹).1 (PresentedGroup.of (some x)))).1 i j = _
  rw [← hw]
  rfl

variable {Q : QuantumModuli g n d} (h : HasPhaseFunctions g n d)
include h

/-- **The mapping classes lift to the prequantum line bundle.** -/
theorem HasPhaseFunctions.nonempty_bundleLift_smul (α : SurfaceGroupExtension.centreAut g) :
    Nonempty (Q.BundleLift fun m m' => m' = α • m) := by
  let _ := Q.charted
  have := Q.isManifold
  have hg := zero_lt_two.trans_le Q.two_le_genus
  obtain ⟨F, hF⟩ := IsModuliAtlas.exists_diffeomorph Q.smooth_iff hg α⁻¹
  refine Nonempty.map BundleIso.toBundleLift (h.nonempty_bundleIso Q (f := fun ρ => α • ρ)
    (fun γ hγ => hγ.smul α) (MulAction.toPerm α) (isHomeomorph_smul α).continuous (fun ρ => rfl)
    F.toEquiv (fun m => ?_) F.contMDiff F.symm.contMDiff (fun m v w => ?_) fun m => rfl)
  · show (F m).1 = _
    rw [hF]
    show (α⁻¹)⁻¹ • m.1 = _
    rw [inv_inv]
    rfl
  · have h := IsAtiyahBottForm.apply_mfderiv_precompModuli Q.symplecticForm_eq Q.smooth_iff hg α⁻¹
      m v w
    rwa [← hF] at h

omit h in
/-- The tensor product with a character acts on the representations and on the moduli space,
reducible ones included. -/
theorem exists_twist [NeZero n] (χ : Fin g × Fin 2 → ZMod n) :
    ∃ (f : centralHolonomyVariety g _ (specialUnitaryCentre n d) →
        centralHolonomyVariety g _ (specialUnitaryCentre n d))
      (φ : SpecialUnitaryModuli g n d ≃ SpecialUnitaryModuli g n d),
      (∀ ρ x, (f ρ).1 (some x) = (specialUnitaryCentre n (χ x)).1 * ρ.1 (some x)) ∧
        Continuous φ ∧ ∀ ρ, φ (Quotient.mk'' ρ) = Quotient.mk'' (f ρ) := by
  have hinj := (isEmbedding_generators (g := g) (n := n) (d := d)).injective
  have hex : ∀ (χ : Fin g × Fin 2 → ZMod n)
      (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)),
      ∃ ρ' : centralHolonomyVariety g _ (specialUnitaryCentre n d),
        (fun x => ρ'.1 (some x)) = fun x => (specialUnitaryCentre n (χ x)).1 * ρ.1 (some x) := by
    intro χ ρ
    rw [← mem_range, range_generators, mem_ofPred_eq, lift_centre_mul,
      lift_surfaceWord_comm fun a b => Subtype.ext (Subgroup.mem_center_iff.1 b.2 a.1),
      OneMemClass.coe_one, one_mul]
    exact range_generators.subset ⟨ρ, rfl⟩
  choose F hF using hex
  have hconj : ∀ χ (k : ConjAct (specialUnitaryGroup (Fin n) ℂ)) ρ, F χ (k • ρ) = k • F χ ρ := by
    intro χ k ρ
    refine hinj (funext fun x => (congrFun (hF χ _) x).trans ?_)
    show _ * (ConjAct.ofConjAct k * ρ.1 (some x) * (ConjAct.ofConjAct k)⁻¹) =
      ConjAct.ofConjAct k * (F χ ρ).1 (some x) * (ConjAct.ofConjAct k)⁻¹
    rw [congrFun (hF χ ρ) x, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      Subgroup.mem_center_iff.1 (specialUnitaryCentre n (χ x)).2]
  let Φ : (Fin g × Fin 2 → ZMod n) → SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n d :=
    fun χ => Quotient.map' (F χ) (by
      rintro _ ρ ⟨k, rfl⟩
      exact ⟨k, (hconj χ k ρ).symm⟩)
  have h0 : specialUnitaryCentre n 0 = 1 := by
    have := specialUnitaryCentre_add (n := n) 0 0
    rw [add_zero] at this
    exact left_eq_mul.1 this
  have hΦ : ∀ χ χ' m, χ + χ' = 0 → Φ χ (Φ χ' m) = m := fun χ χ' m h =>
    Quotient.inductionOn' m fun ρ => congrArg Quotient.mk'' (hinj (funext fun x => by
      refine (congrFun (hF χ _) x).trans ((congrArg _ (congrFun (hF χ' ρ) x)).trans ?_)
      rw [← mul_assoc, ← Subgroup.coe_mul, ← specialUnitaryCentre_add, ← Pi.add_apply, h,
        Pi.zero_apply, h0, OneMemClass.coe_one, one_mul]))
  refine ⟨F χ, ⟨Φ χ, Φ (-χ), fun m => hΦ _ _ m (neg_add_cancel χ), fun m =>
    hΦ _ _ m (add_neg_cancel χ)⟩, fun ρ x => congrFun (hF χ ρ) x, ?_, fun ρ => rfl⟩
  have := isTopologicalGroup_su (n := n)
  refine isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 (isOpenQuotientMap_mk.continuous.comp
    (isEmbedding_generators.isInducing.continuous_iff.2 (continuous_pi fun x => ?_)))
  refine (continuous_const.mul ((continuous_apply (some x)).comp continuous_subtype_val)).congr
    fun ρ => (congrFun (hF χ ρ) x).symm

/-- **The twists lift to the prequantum line bundle.** -/
theorem HasPhaseFunctions.nonempty_bundleLift_isTwist (χ : Fin g × Fin 2 → ZMod n) :
    Nonempty (Q.BundleLift (QuantumModuli.IsTwist χ)) := by
  let _ := Q.charted
  have := Q.isManifold
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  have hg := zero_lt_two.trans_le Q.two_le_genus
  obtain ⟨f, φ, hf, hφ, hfφ⟩ := exists_twist (d := d) χ
  have hφχ : ∀ m, QuantumModuli.IsTwist χ m (φ m) := fun m =>
    Quotient.inductionOn' m fun ρ => ⟨ρ, f ρ, rfl, (hfφ ρ).symm, hf ρ⟩
  refine Nonempty.map BundleIso.toBundleLift (h.nonempty_bundleIso Q (f := f)
    (fun γ hγ x i j => ?_) φ hφ hfφ (twistEquiv χ) (fun m => (eq_twistModuli χ (hφχ m.1)).symm)
    (IsModuliAtlas.contMDiff_twistModuli χ Q.smooth_iff hg)
    (IsModuliAtlas.contMDiff_twistModuli (-χ) Q.smooth_iff hg)
    (IsAtiyahBottForm.apply_mfderiv_twistModuli χ Q.symplecticForm_eq Q.smooth_iff hg) hφχ)
  obtain ⟨e, -, he⟩ := exists_centre_eq_smul (χ x)
  simp only [hf, Submonoid.coe_mul, he, smul_mul, one_mul, Matrix.smul_apply, smul_eq_mul]
  exact contDiff_const.mul (hγ x i j)

end FurtherTheory.Faithful
