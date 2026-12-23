/-
The maps of the moduli space over one mapping class of the closed surface.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Automorphism
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Push
import Canon.Lemmas.QuantisationTheory.HyperellipticKernel.Extension

/-!
# The maps of the moduli space over one class of the closed surface

Mapping classes that fix the puncture and give one class of the closed surface act on the moduli
space by maps that differ by the tensor products with finitely many characters, and they move the
points of Teichmüller space to the same points.  So among the maps given by an infinite sequence
of such classes infinitely many agree.

## Main results

* `FurtherTheory.Faithful.exists_liesOver`: from genus two on every marking of the extension lies
  over one of the fundamental group.
* `FurtherTheory.Faithful.exists_infinite_smul_eq`: infinitely many of the maps agree.
-/

open FurtherTheory.Faithful.Marking FlatConnection QuantumRep.SUn
open QuantisationTheory.HyperellipticKernel (exists_centre_zpow_eq_symm_centre
  surjective_toSurfaceGroup)
open Surface.PunctureMarking (LiesOver)
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- From genus two on an automorphism of the extension keeps the kernel of the projection to the
surface group. -/
theorem map_ker_toSurfaceGroup (hg : 2 ≤ g) (τ : MulAut (SurfaceGroupExtension g)) :
    (SurfaceGroupExtension.toSurfaceGroup g).ker.map (τ : _ →* SurfaceGroupExtension g) =
      (SurfaceGroupExtension.toSurfaceGroup g).ker := by
  have hc : SurfaceGroupExtension.toSurfaceGroup g (SurfaceGroupExtension.centre g) = 1 := by
    simp [SurfaceGroupExtension.toSurfaceGroup, SurfaceGroupExtension.centre]
  have key : ∀ (σ : MulAut (SurfaceGroupExtension g)) {y},
      y ∈ (SurfaceGroupExtension.toSurfaceGroup g).ker →
        σ y ∈ (SurfaceGroupExtension.toSurfaceGroup g).ker := by
    intro σ y hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 ((ker_toSurfaceGroup g).le hy)
    obtain ⟨i, hi⟩ := exists_centre_zpow_eq_symm_centre hg σ.symm
    rw [MulEquiv.symm_symm] at hi
    rw [MonoidHom.mem_ker, map_zpow, ← hi, map_zpow, map_zpow, hc, one_zpow, one_zpow]
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 fun y hy => key τ hy) fun y hy =>
    ⟨τ.symm y, key τ.symm hy, τ.apply_symm_apply y⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (Sg : Surface.ClosedOriented S g) {p : S} {q : ({p}ᶜ : Set S)}

include Sg in
/-- From genus two on every marking of the extension lies over one of the fundamental group. -/
theorem exists_liesOver (hg : 2 ≤ g)
    (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g) :
    ∃ m : FundamentalGroup.Concat S q ≃* PresentedGroup {FreeGroup.mk (surfaceWord g)},
      LiesOver μ m := by
  have : T2Space S := Sg.isOfType.isTopologicalManifold.t2Space
  obtain ⟨μ₀, m₀, hl⟩ :=
    Surface.PunctureMarking.exists_liesOver (two_pos.trans_le hg) Sg.isOfType p q
  let τ : MulAut (SurfaceGroupExtension g) := μ₀.symm.trans μ
  let e := QuotientGroup.quotientKerEquivOfSurjective (SurfaceGroupExtension.toSurfaceGroup g)
    (surjective_toSurfaceGroup g)
  let σ := (e.symm.trans (QuotientGroup.congr _ _ τ (map_ker_toSurfaceGroup hg τ))).trans e
  have hσ : ∀ y, σ (SurfaceGroupExtension.toSurfaceGroup g y) =
      SurfaceGroupExtension.toSurfaceGroup g (τ y) := fun y => by
    have h : e.symm (SurfaceGroupExtension.toSurfaceGroup g y) = QuotientGroup.mk y :=
      (MulEquiv.symm_apply_eq _).2 rfl
    simp only [σ, MulEquiv.trans_apply, h]
    rfl
  refine ⟨m₀.trans σ, fun y => ?_⟩
  refine Eq.trans ?_ ((congrArg σ (hl y)).symm.trans (hσ _)).symm
  exact congrArg (fun z => SurfaceGroupExtension.toSurfaceGroup g (μ z))
    (μ₀.symm_apply_apply _).symm

variable {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}

/-- Two classes over one class of the closed surface differ by a class over the trivial one. -/
theorem forgetsTo_mul_inv {φ φ' : Surface.Mod Sg.orientation ({p} : Set S)}
    {a : Surface.Mod Sg.orientation (∅ : Set S)} (hφ : ForgetsTo φ a) (hφ' : ForgetsTo φ' a) :
    ForgetsTo (φ * φ'⁻¹) (1 : Surface.Mod Sg.orientation (∅ : Set S)) := by
  obtain ⟨f, f₀, hf, rfl, rfl⟩ := hφ
  obtain ⟨f', f₀', hf', rfl, e⟩ := hφ'
  exact ⟨f * f'⁻¹, f₀ * f₀'⁻¹, by simp [hf, hf'], rfl, by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, e, mul_inv_cancel]⟩

/-- Two classes over one class of the closed surface move the points of Teichmüller space to the
same points. -/
theorem sameMarkedStructure_of_forgetsTo (hg : 2 ≤ g)
    {φ φ' : Surface.Mod Sg.orientation ({p} : Set S)}
    {a : Surface.Mod Sg.orientation (∅ : Set S)} (hφ : ForgetsTo φ a) (hφ' : ForgetsTo φ' a)
    {α α' : SurfaceGroupExtension.centreAut g} (hα : Surface.Mod.InducesExtensionAut Sg μ φ α)
    (hα' : Surface.Mod.InducesExtensionAut Sg μ φ' α')
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    SameMarkedStructure (h.comp α.1.toMonoidHom) (h.comp α'.1.toMonoidHom) := by
  obtain ⟨m, hl⟩ := exists_liesOver Sg hg μ
  obtain ⟨b, hb⟩ := exists_conj_mul_centre_zpow hl (forgetsTo_mul_inv Sg hφ' hφ)
    (inducesExtensionAut_mul hα' (inducesExtensionAut_inv hα))
  refine ⟨isTeichmullerPoint_comp hh α, isTeichmullerPoint_comp hh α', projectiveHom h b,
    fun y => ?_⟩
  obtain ⟨i, hi⟩ := hb (α.1 y)
  have e : ((α' * α⁻¹ : SurfaceGroupExtension.centreAut g) : MulAut (SurfaceGroupExtension g))
      (α.1 y) = α'.1 y := congrArg α'.1 (α.1.symm_apply_apply y)
  rw [e] at hi
  change projectiveHom h (α'.1 y) = projectiveHom h b * projectiveHom h (α.1 y) *
    (projectiveHom h b)⁻¹
  have hz : projectiveHom h (SurfaceGroupExtension.centre g) = 1 := by
    rw [projectiveHom, MonoidHom.comp_apply, hh.1, map_one]
  rw [hi, map_mul, map_mul, map_mul, map_inv, map_zpow, hz, one_zpow, mul_one]

/-- **Over one class of the closed surface there are finitely many maps of the moduli space.**
Among infinitely many classes over it, infinitely many act by one map on the moduli space, and
they move each point of Teichmüller space to one point. -/
theorem exists_infinite_smul_eq (hg : 2 ≤ g) [NeZero n]
    {φ₀ : Surface.Mod Sg.orientation (∅ : Set S)}
    {φ : ℕ+ → Surface.Mod Sg.orientation ({p} : Set S)} (hφ : ∀ k, ForgetsTo (φ k) φ₀)
    {α : ℕ+ → SurfaceGroupExtension.centreAut g}
    (hα : ∀ k, Surface.Mod.InducesExtensionAut Sg μ (φ k) (α k)) :
    ∃ K : Set ℕ+, K.Infinite ∧ ∀ k ∈ K, ∀ k' ∈ K,
      (∀ x : SpecialUnitaryModuli g n d, α k • x = α k' • x) ∧
        ∀ h, IsTeichmullerPoint h →
          SameMarkedStructure (h.comp (α k).1.toMonoidHom) (h.comp (α k').1.toMonoidHom) := by
  obtain ⟨m, hl⟩ := exists_liesOver Sg hg μ
  have hχ : ∀ k, ∃ χ : Fin g × Fin 2 → ZMod n, ∀ x : SpecialUnitaryModuli g n d,
      QuantumModuli.IsTwist χ x ((α k * (α 1)⁻¹) • x) := fun k =>
    exists_isTwist_of_forgetsTo_one hl (forgetsTo_mul_inv Sg (hφ k) (hφ 1))
      (inducesExtensionAut_mul (hα k) (inducesExtensionAut_inv (hα 1)))
  choose χ hχ using hχ
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber χ
  refine ⟨χ ⁻¹' {c}, Set.infinite_coe_iff.1 hc, fun k hk k' hk' => ⟨fun x => ?_, fun h hh =>
    sameMarkedStructure_of_forgetsTo Sg hg (hφ k) (hφ k') (hα k) (hα k') hh⟩⟩
  have e := hχ k (α 1 • x)
  have e' := hχ k' (α 1 • x)
  rw [show χ k = c from hk, mul_smul, inv_smul_smul] at e
  rw [show χ k' = c from hk', mul_smul, inv_smul_smul] at e'
  exact isTwist_unique e e'

end FurtherTheory.Faithful

end
