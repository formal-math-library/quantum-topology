/-
Simply connected regions with geometrically finite stabilisers are Jordan discs.
-/
import Canon.Lemmas.Kleinian.Jordan.Component
import Canon.Lemmas.Kleinian.Jordan.DomainCover
import Canon.Lemmas.Kleinian.Jordan.ModelCover
import Canon.Lemmas.Kleinian.Jordan.Stabilisers

/-!
# Regions with geometrically finite stabilisers are Jordan discs

A discrete group preserves a simply connected region `U`, every point of the frontier is radial or
bounded parabolic for the group, and no parabolic element is hyperbolic in the model.  The group
and its model on the half-plane then both have small segments and only conical or parabolic limit
points, so Floyd's maps in the two directions are inverse, and the Riemann map extends to the
completed line by the first.

## Main results

* `Kleinian.Jordan.exists_fixed_of_isParabolic`: the fixed point of a parabolic matrix.
* `Kleinian.Jordan.exists_parabolic_modelLeft`: parabolic elements of the region in the model.
* `Kleinian.Jordan.isJordanDisc_of_modelCover`: the disc, given the cusped cover of the model.
* `Kleinian.Jordan.isJordanDisc_of_radial_or_bounded`: the disc.
-/

open Filter Topology Set Complex Hyperbolic
open Kleinian.Uniformisation
open scoped MatrixGroups OnePoint UpperHalfPlane

noncomputable section

namespace Kleinian.Jordan

/-- A parabolic matrix fixes a point, a real one a point of the completed line. -/
theorem exists_fixed_of_isParabolic {M : SL(2, ℂ)}
    (hM : (M : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) :
    ∃ x, moebiusAtInfinity M x = x ∧
      ∀ a : SL(2, ℝ), complexMatrix a = M → x ∈ realCircle := by
  by_cases hc : M 1 0 = 0
  · exact ⟨∞, (moebiusAtInfinity_infty_iff M).2 hc, fun _ _ => infty_mem_realCircle⟩
  · have hdet := M.det_coe
    rw [Matrix.det_fin_two] at hdet
    have hdisc := hM.2
    rw [Matrix.discr_fin_two, Matrix.trace_fin_two, M.det_coe] at hdisc
    set w := (M 0 0 - M 1 1) / (2 * M 1 0) with hw
    have hw2 : 2 * M 1 0 * w = M 0 0 - M 1 1 := by rw [hw]; field_simp
    refine ⟨(w : OnePoint ℂ), ?_, fun a ha => ?_⟩
    · have hden : M 1 0 * w + M 1 1 ≠ 0 := fun e => by
        have : M 0 0 + M 1 1 = 0 := by linear_combination 2 * e - hw2
        rw [this] at hdisc
        norm_num at hdisc
      rw [moebiusAtInfinity_coe_div hden, OnePoint.coe_eq_coe, div_eq_iff hden]
      refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hc) ?_
      linear_combination ((M 0 0 - M 1 1) - 2 * M 1 0 * w) * hw2 + hdisc - 4 * hdet
    · subst ha
      simp [hw, complexMatrix_apply, div_im]

variable {U : Set (OnePoint ℂ)} {φ : OnePoint ℂ → OnePoint ℂ} {h : ℂ → ℂ} {m : SL(2, ℂ)}
  {H : Subgroup SL(2, ℂ)}

/-- An element acting trivially on the region acts trivially in the model. -/
theorem modelLeft_apply_of_modelRight_apply (hi : InjOn h {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z) {p : modelGroup φ H}
    (hp : ∀ x, moebiusAtInfinity (modelRight φ H p) x = x) (x : OnePoint ℂ) :
    moebiusAtInfinity (modelLeft φ H p) x = x := by
  rw [modelLeft_apply, moebiusAtInfinity_complexMatrix_congr (B := 1)
    (fun u => by rw [smul_eq_of_mem_modelGroup hi hφ p.2 hp, one_smul]) x,
    show complexMatrix 1 = 1 from map_one _, moebiusAtInfinity_one]

/-- A parabolic matrix moves every finite point in its coordinates, so no power is trivial. -/
theorem zpow_apply_ne {τ : SL(2, ℂ)} (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) {n : ℤ}
    (hn : n ≠ 0) : ∃ y, moebiusAtInfinity (τ ^ n) y ≠ y := by
  obtain ⟨x, hx, -⟩ := exists_fixed_of_isParabolic hpar
  obtain ⟨g, rfl⟩ := exists_moebiusAtInfinity_infty_eq x
  obtain ⟨v, hv, hτ⟩ := exists_zpow_apply_eq_add hpar hx
  refine ⟨moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ), fun e => ?_⟩
  rw [hτ] at e
  have e : ((0 + n * v : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) :=
    (moebiusHomeomorph g).injective e
  rw [OnePoint.coe_eq_coe, zero_add] at e
  exact mul_ne_zero (Int.cast_ne_zero.2 hn) hv e

/-- **Parabolic elements in the model**: an element parabolic on the region which is not
hyperbolic in the model is parabolic there. -/
theorem exists_parabolic_modelLeft [DiscreteTopology (modelLeft φ H).range]
    (hi : InjOn h {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z) {p : modelGroup φ H}
    (hp : (modelRight φ H p : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (htr : (p.1.1 0 0 + p.1.1 1 1) ^ 2 ≤ 4) :
    (modelLeft φ H p : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
      ∃ ξ ∈ realCircle, moebiusAtInfinity (modelLeft φ H p) ξ = ξ := by
  have hne : ∀ n : ℕ, 0 < n → ¬∀ z : ℍ, p.1.1 ^ n • z = z := fun n hn htriv => by
    obtain ⟨y, hy⟩ := zpow_apply_ne hp (Int.natCast_ne_zero.2 hn.ne')
    refine hy ?_
    rw [zpow_natCast, ← map_pow]
    rcases eq_one_or_eq_neg_one_of_mem_modelGroup hi hφ (p ^ n).2
        (fun z => by simpa using htriv z) with e | e <;>
      rw [modelRight_apply, e]
    · exact moebiusAtInfinity_one y
    · exact moebiusAtInfinity_neg_one y
  have heq : (p.1.1 0 0 + p.1.1 1 1) ^ 2 = 4 := htr.antisymm (not_lt.1 fun hlt => by
    obtain ⟨n, hn, e⟩ := exists_pow_eq_one (Γ := (modelLeft φ H).range) (a := p.1.1) ⟨p, rfl⟩ hlt
    exact hne n hn fun z => by rw [e, one_smul])
  have hpar := isParabolic_complexMatrix heq (by simpa using hne 1 one_pos)
  obtain ⟨ξ, hξ, hreal⟩ := exists_fixed_of_isParabolic hpar
  exact ⟨hpar, ξ, hreal _ rfl, hξ⟩

/-- **The Jordan disc**, given the cusped cover of the model. -/
theorem isJordanDisc_of_modelCover [DiscreteTopology H] (hfg : H.FG)
    (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) (hi : InjOn h {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z) (himg : φ '' upperSphere = U)
    (hU : IsOpen U) (hnt : (frontier U).Nontrivial)
    (hinv : ∀ b ∈ H, ∀ x ∈ U, moebiusAtInfinity b x ∈ U)
    (hfr : ∀ x ∈ frontier U, IsRadialPoint H x ∨ IsBoundedParabolicPoint H (frontier U) x)
    (hacc : ∀ p : modelGroup φ H, (modelRight φ H p : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic →
      (p.1.1 0 0 + p.1.1 1 1) ^ 2 ≤ 4)
    {K : Set ℍ} (hK : IsCompact K) {κ : Type*} [Finite κ] (M : κ → SL(2, ℝ))
    (t : κ → modelGroup φ H) {Y : ℝ} (hY : 0 < Y)
    (ht : ∀ j, (modelLeft φ H (t j) : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
      moebiusAtInfinity (modelLeft φ H (t j)) (moebiusAtInfinity (complexMatrix (M j)) ∞) =
        moebiusAtInfinity (complexMatrix (M j)) ∞ ∧
      (modelRight φ H (t j) : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
      ∀ z : ℂ, moebiusAtInfinity (modelLeft φ H (t j))
          (moebiusAtInfinity (complexMatrix (M j)) z) =
        moebiusAtInfinity (complexMatrix (M j)) ((z + 1 : ℂ) : OnePoint ℂ))
    (hcov : ∀ w : ℍ, ∃ p : modelGroup φ H,
      p.1.1 • w ∈ K ∨ ∃ j, Y ≤ ((M j)⁻¹ • p.1.1 • w).im)
    (hdata : ∀ z₀ : ℍ, ∃ (K' : Set (OnePoint ℂ)) (D C : κ → Set (OnePoint ℂ))
        (c P : κ → OnePoint ℂ),
      HasCuspData (modelLeft φ H) (modelRight φ H) φ ((z₀ : ℂ) : OnePoint ℂ) K' D C c P) :
    Gluing.IsJordanDisc U := by
  set A := modelLeft φ H
  set B := modelRight φ H
  have hkA := finite_ker_modelLeft (H := H) hi hφ
  have hkB := finite_ker_modelRight (H := H) hi hφ
  have hdA : DiscreteTopology A.range :=
    discreteTopology_range_of_tendsto (tendsto_modelLeft hd hi hφ)
  have hrange : B.range = H := range_modelRight hd hi hφ himg hinv
  have hdB : DiscreteTopology B.range := by rw [hrange]; infer_instance
  obtain ⟨S, hSfin, hS⟩ := fg_modelGroup hd hi hφ himg hinv hfg
  have hD := isWordDistance_dist hS hSfin
  have : FirstCountableTopology (OnePoint ℂ) := ⟨OnePoint.isCountablyGenerated_nhds⟩
  have hmemH : ∀ p, B p ∈ H := fun p => p.2.1
  have hiff : ∀ b ∈ H, ∀ x, moebiusAtInfinity b x ∈ U ↔ x ∈ U := fun b hb x =>
    ⟨fun hx => moebiusAtInfinity_inv_apply b x ▸ hinv _ (inv_mem hb) _ hx, hinv b hb x⟩
  have hUout : Uᶜ.Nontrivial := hnt.mono fun x hx hxU => by
    rw [hU.frontier_eq] at hx
    exact hx.2 hxU
  have hfrinv : ∀ p, ∀ x ∈ frontier U, moebiusAtInfinity (B p) x ∈ frontier U := fun p x hx => by
    have e : moebiusHomeomorph (B p) '' U = U := Subset.antisymm
      (image_subset_iff.2 (hinv _ (hmemH p))) fun y hy =>
        ⟨_, hinv _ (inv_mem (hmemH p)) _ hy, moebiusAtInfinity_apply_inv _ y⟩
    rw [← e, ← (moebiusHomeomorph (B p)).image_frontier]
    exact ⟨x, hx, rfl⟩
  have hcirc : ∀ p, ∀ x ∈ realCircle, moebiusAtInfinity (A p) x ∈ realCircle := fun p _ hx =>
    mapsTo_complexMatrix_realCircle p.1.1 hx
  have hhalf : ∀ p, ∀ x ∈ upperSphere, moebiusAtInfinity (A p) x ∈ upperSphere := fun p _ hx =>
    mapsTo_complexMatrix_upper p.1.1 hx
  have hcircle2 : realCircle.Nontrivial :=
    ⟨∞, infty_mem_realCircle, ((0 : ℂ) : OnePoint ℂ), by simp, OnePoint.infty_ne_coe 0⟩
  have hdisjA : Disjoint upperSphere realCircle :=
    disjoint_left.2 fun x hx hx' => notMem_upperSphere_of_mem_realCircle hx' hx
  have hhout : upperSphereᶜ.Nontrivial :=
    hcircle2.mono fun x hx => notMem_upperSphere_of_mem_realCircle hx
  have hcl : IsClosed realCircle := (OnePoint.isClosed_iff_of_mem infty_mem_realCircle).2 (by
    rw [show ((↑) : ℂ → OnePoint ℂ) ⁻¹' realCircle = {z : ℂ | z.im = 0} from
      Set.ext fun z => coe_mem_realCircle]
    exact isClosed_eq Complex.continuous_im continuous_const)
  have hopen : IsOpen upperSphere := isOpen_upperSphere
  -- the limit points of the model
  have hreal : ∀ γ ∈ A.range, ∃ a : SL(2, ℝ), complexMatrix a = γ := by
    rintro _ ⟨p, rfl⟩; exact ⟨p.1.1, rfl⟩
  have hτA : ∀ j, A (t j) ∈ A.range ∧ (A (t j) : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
      moebiusAtInfinity (A (t j)) (moebiusAtInfinity (complexMatrix (M j)) ∞) =
        moebiusAtInfinity (complexMatrix (M j)) ∞ ∧
      ∀ z : ℂ, moebiusAtInfinity (A (t j)) (moebiusAtInfinity (complexMatrix (M j)) z) =
        moebiusAtInfinity (complexMatrix (M j)) ((z + 1 : ℂ) : OnePoint ℂ) := fun j =>
    ⟨⟨t j, rfl⟩, (ht j).1, (ht j).2.1, (ht j).2.2.2⟩
  have hcov' : ∀ w : ℍ, ∃ a : SL(2, ℝ), complexMatrix a ∈ A.range ∧
      (a • w ∈ K ∨ ∃ j, Y ≤ ((M j)⁻¹ • a • w).im) := fun w => by
    obtain ⟨p, hp⟩ := hcov w
    exact ⟨p.1.1, ⟨p, rfl⟩, hp⟩
  have hA : ∀ x ∈ realCircle,
      IsRadialPoint A.range x ∨ IsBoundedParabolicPoint A.range realCircle x := fun x hx =>
    isRadialPoint_or_isBoundedParabolicPoint_of_cover hreal hK M (fun j => A (t j)) hY hτA hcov' hx
  have hB : ∀ x ∈ frontier U,
      IsRadialPoint B.range x ∨ IsBoundedParabolicPoint B.range (frontier U) x := by
    rw [hrange]; exact hfr
  -- parabolic stabilisers on both sides
  have hpair : ∀ (τ : modelGroup φ H) (x x' : OnePoint ℂ), x ∈ realCircle →
      (A τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic → moebiusAtInfinity (A τ) x = x →
      (B τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic → moebiusAtInfinity (B τ) x' = x' →
      ∃ R : Set (modelGroup φ H), R.Finite ∧ ∀ k,
        (moebiusAtInfinity (A k) x = x ∨ moebiusAtInfinity (B k) x' = x') →
          ∃ n : ℤ, ∃ r ∈ R, k = τ ^ n * r := fun τ x x' hx h1 h2 h3 h4 =>
    exists_finite_stabiliser_pair hkA (fun p => ⟨p.1.1, rfl⟩)
      (fun g hg => modelLeft_apply_of_modelRight_apply hi hφ hg) hx h1 h2 h3 h4
  have hstabA : ∀ x ∈ realCircle, IsBoundedParabolicPoint A.range realCircle x →
      ∃ τ : modelGroup φ H, (A τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
        moebiusAtInfinity (A τ) x = x ∧ (B τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
        ∃ R : Set (modelGroup φ H), R.Finite ∧
          ∀ k, moebiusAtInfinity (A k) x = x → ∃ n : ℤ, ∃ r ∈ R, k = τ ^ n * r := by
    intro x hx ⟨⟨σ, hσ, hσp, hσf⟩, _⟩
    obtain ⟨j, _, ⟨q, rfl⟩, hq⟩ := (exists_cusp_or_isRadialPoint_of_cover hreal hK M
      (fun j => A (t j)) hY hτA hcov' hx).resolve_right
        (not_isRadialPoint_of_isParabolic hσ hσp hσf)
    obtain ⟨hAp, hAf, hBp, -⟩ := ht j
    have hA' : (A (q * t j * q⁻¹) : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
      simpa [mul_assoc] using (isParabolic_conj_iff' (A q)⁻¹ (A (t j))).2 hAp
    have hB' : (B (q * t j * q⁻¹) : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
      simpa [mul_assoc] using (isParabolic_conj_iff' (B q)⁻¹ (B (t j))).2 hBp
    have hAf' : moebiusAtInfinity (A (q * t j * q⁻¹)) x = x := by
      rw [← hq, map_mul, map_mul, map_inv, moebiusAtInfinity_mul, moebiusAtInfinity_mul,
        moebiusAtInfinity_inv_apply, hAf]
    obtain ⟨x', hx', -⟩ := exists_fixed_of_isParabolic hB'
    obtain ⟨R, hR, hRk⟩ := hpair _ x x' hx hA' hAf' hB' hx'
    exact ⟨_, hA', hAf', hB', R, hR, fun k hk => hRk k (Or.inl hk)⟩
  have hstabB : ∀ x ∈ frontier U, IsBoundedParabolicPoint B.range (frontier U) x →
      ∃ τ : modelGroup φ H, (B τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
        moebiusAtInfinity (B τ) x = x ∧ (A τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
        ∃ R : Set (modelGroup φ H), R.Finite ∧
          ∀ k, moebiusAtInfinity (B k) x = x → ∃ n : ℤ, ∃ r ∈ R, k = τ ^ n * r := by
    intro x _ ⟨⟨_, ⟨p, rfl⟩, hp, hfix⟩, _⟩
    obtain ⟨hAp, ξ, hξ, hAf⟩ := exists_parabolic_modelLeft hi hφ hp (hacc p hp)
    obtain ⟨R, hR, hRk⟩ := hpair p ξ x hξ hAp hAf hp hfix
    exact ⟨p, hp, hfix, hAp, R, hR, fun k hk => hRk k (Or.inr hk)⟩
  -- a base point off infinity on both sides
  obtain ⟨z₀, w₀, hw₀⟩ : ∃ (z₀ : ℍ) (w₀ : ℂ), φ ((z₀ : ℂ) : OnePoint ℂ) = w₀ := by
    by_contra hcon
    push Not at hcon
    have hinf : ∀ z : ℍ, φ ((z : ℂ) : OnePoint ℂ) = ∞ := fun z => by
      by_contra hne
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hne
      exact hcon z w hw.symm
    have e := injective_of_univalent hi hφ
      ((hinf UpperHalfPlane.I).trans (hinf ⟨2 * I, by simp⟩).symm)
    simpa using congrArg (fun u : ℍ => (u : ℂ).im) e
  have hzU : (w₀ : OnePoint ℂ) ∈ U := by
    rw [← hw₀, ← himg]
    exact mem_image_of_mem φ (coe_mem_upperSphere.2 z₀.im_pos)
  have hz₀ : ((z₀ : ℂ) : OnePoint ℂ) ∈ upperSphere := coe_mem_upperSphere.2 z₀.im_pos
  have hBU : ∀ g, ∀ x ∈ U, moebiusAtInfinity (B g) x ∈ U := fun g => hinv _ (hmemH g)
  have hdisjB : Disjoint U (frontier U) := (disjoint_frontier_iff_isOpen.2 hU).symm
  -- small segments and limit points
  have hsegA := hasSmallSegments_of_radial_or_bounded hS hSfin hkA hcl hcirc hcircle2 hA
    (fun x hx hbp => by
      obtain ⟨τ, h1, h2, -, h3⟩ := hstabA x hx hbp
      exact ⟨τ, h1, h2, h3⟩) hopen hhout hhalf (z := (z₀ : ℂ)) hz₀
  have hsegB := hasSmallSegments_of_radial_or_bounded hS hSfin hkB isClosed_frontier hfrinv hnt hB
    (fun x hx hbp => by
      obtain ⟨τ, h1, h2, -, h3⟩ := hstabB x hx hbp
      exact ⟨τ, h1, h2, h3⟩) hU hUout hBU hzU
  have hlimA := limitPoints_orbit_subset hkA hcl hcirc hcircle2 hopen hhout hhalf hz₀
  have hlimB := limitPoints_orbit_subset hkB isClosed_frontier hfrinv hnt hU hUout hBU hzU
  have hequiv : ∀ (C : modelGroup φ H →* SL(2, ℂ)) g g' x, moebiusAtInfinity (C (g * g')) x =
      moebiusAtInfinity (C g) (moebiusAtInfinity (C g') x) := fun C g g' x => by
    rw [map_mul, moebiusAtInfinity_mul]
  obtain ⟨f, hfc, -, hf⟩ := exists_limitMap (act := fun g => moebiusAtInfinity (A g)) hD
    (fun g => continuous_moebiusAtInfinity _) (fun g g' => hequiv A g g' _) hsegA hsegB
    fun x hx => isConicalLimit_or_isParabolicLimit hcirc hA hstabA hopen hhout hhalf hdisjA hz₀ _
      (hlimA hx)
  obtain ⟨k, -, -, hk⟩ := exists_limitMap (act := fun g => moebiusAtInfinity (B g)) hD
    (fun g => continuous_moebiusAtInfinity _) (fun g g' => hequiv B g g' _) hsegB hsegA
    fun x hx => isConicalLimit_or_isParabolicLimit hfrinv hB hstabB hU hUout hBU hdisjB hzU _
      (hlimB hx)
  obtain ⟨K', D, C, c, P, hdat⟩ := hdata z₀
  rw [← hw₀] at hf hk
  have hinjφ : InjOn φ upperSphere := fun x hx y hy e => by
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact congrArg (fun u : ℍ => ((u : ℂ) : OnePoint ℂ))
      (injective_of_univalent hi hφ (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) e)
  exact himg ▸ hdat.isJordanDisc_of_limitMap hinjφ hfc hf hk

/-- The inverse of a parabolic matrix is parabolic. -/
theorem isParabolic_inv {τ : SL(2, ℂ)} (hτ : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) :
    ((τ⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
  obtain ⟨x, hx, -⟩ := exists_fixed_of_isParabolic hτ
  obtain ⟨⟨y, hy⟩, huniq⟩ := (isParabolic_and_fixed_iff τ x).1 ⟨hτ, hx⟩
  have hfix : ∀ z, moebiusAtInfinity τ⁻¹ z = z ↔ moebiusAtInfinity τ z = z := fun z =>
    ⟨fun e => by conv_lhs => rw [← e, moebiusAtInfinity_apply_inv],
      moebiusAtInfinity_inv_eq_self⟩
  exact ((isParabolic_and_fixed_iff τ⁻¹ x).2
    ⟨⟨y, fun e => hy ((hfix y).1 e)⟩, fun z => (hfix z).trans (huniq z)⟩).1

/-- **Regions with geometrically finite stabilisers are Jordan discs**: a simply connected region
with an exterior point, preserved by a finitely generated discrete group for which every frontier
point is radial or bounded parabolic, and with no parabolic element hyperbolic in a Riemann map's
model. -/
theorem isJordanDisc_of_radial_or_bounded [DiscreteTopology H] (hfg : H.FG) (hU : IsOpen U)
    [SimplyConnectedSpace U] (hext : (closure U)ᶜ.Nonempty) (hnt : (frontier U).Nontrivial)
    (hinv : ∀ b ∈ H, ∀ x ∈ U, moebiusAtInfinity b x ∈ U)
    (hfr : ∀ x ∈ frontier U, IsRadialPoint H x ∨ IsBoundedParabolicPoint H (frontier U) x)
    (hacc : ∀ (φ : OnePoint ℂ → OnePoint ℂ) (h : ℂ → ℂ) (m : SL(2, ℂ)),
      φ '' upperSphere = U → DifferentiableOn ℂ h {z : ℂ | 0 < z.im} →
      InjOn h {z : ℂ | 0 < z.im} → (∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z) →
      ∀ p : modelGroup φ H, (modelRight φ H p : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic →
        (p.1.1 0 0 + p.1.1 1 1) ^ 2 ≤ 4) :
    Gluing.IsJordanDisc U := by
  obtain ⟨φ, h, m, himg, hd, hi, hφ⟩ := exists_riemannMap hU hext
  obtain ⟨K, hK, hKU, n, M, τ, hτ, hMU, hcov⟩ :=
    exists_isCompact_halfPlanes_cover hU hinv hnt hfr
  obtain ⟨K', N, p, hK', hp, hcov'⟩ := exists_model_cover hd hi hφ himg hinv hK hKU M τ
    (fun j => (hτ j).1) (fun j => (hτ j).2.2.2) hMU hcov
  refine isJordanDisc_of_modelCover hfg hd hi hφ himg hU hnt hinv hfr
    (hacc φ h m himg hd hi hφ) hK' N p one_pos
    (fun j => ⟨(hp j).2.1, (hp j).2.2.1, ?_, (hp j).2.2.2⟩) hcov' fun z₀ => ?_
  · rcases (hp j).1 with e | e <;> rw [e]
    exacts [(hτ j).2.1, isParabolic_inv (hτ j).2.1]
  · have hout : (φ '' upperSphere)ᶜ.Nontrivial := hnt.mono fun x hx => by
      rw [himg]
      rw [hU.frontier_eq] at hx
      exact hx.2
    obtain ⟨C, P, hdata⟩ :=
      exists_hasCuspData_model hd hi hφ hout hK' N p (fun j => (hp j).2.2.2) hcov' z₀
    exact ⟨_, _, C, _, P, hdata⟩

end Kleinian.Jordan
