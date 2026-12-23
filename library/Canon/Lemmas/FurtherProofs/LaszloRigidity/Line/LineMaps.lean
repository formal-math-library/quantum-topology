/-
Maps from flat unitary bundles to the bundles of a line.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Moduli
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HeisenbergPoint
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.Gluings
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.HeckeMaps
import Canon.Lemmas.FurtherProofs.LaszloRigidity.LineEndomorphism
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Heisenberg.Endomorphism

/-!
# Maps to the bundles of a line

The modifications of a flat bundle by the loops `1 + b s⁻¹ E_p` form a line.  A map from another
flat bundle to one of them is a matrix of functions on the half-plane.

## Main definitions

* `LaszloRigidity.IsLineMap`: maps to the bundles of a line.

## Main results

* `LaszloRigidity.IsLineMap.isHeckeMap`: maps to the lines through induced bundles.
-/

open Complex Set Filter Topology Matrix FlatConnection QuantumRep.SUn LaszloRoute
open LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful FurtherProofs.LaszloSection LaszloVacuum
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace LaszloRigidity

variable {g N : ℕ}

/-- A map from the flat bundle with the multipliers `R'` to the modification of the flat bundle with
the multipliers `R` by the loop `1 + b s⁻¹ E_p` at the marked point of the curve of `h`. -/
structure IsLineMap (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (R R' : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) (p : {p : Fin N × Fin N // p.1 ≠ p.2}) (b : ℂ)
    (ψ : ℂ → Matrix (Fin N) (Fin N) ℂ) : Prop where
  isHolomorphicOffOrbit : ∀ i j, IsHolomorphicOffOrbit h fun z => ψ z i j
  map_generator : ∀ (x : Fin g × Fin 2) (z : UpperHalfPlane), (z : ℂ) ∉ markedOrbit h →
    ψ ((markedGenerator h x • z : UpperHalfPlane) : ℂ) * R' x = R x * ψ z
  isRegular : IsRegular fun s => loopMatrix [(p, -1, -b)] s * ψ (Complex.I + s)

/-- The points off the orbit of `i`. -/
theorem mem_offOrbits_singleton {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) {z : ℂ} : z ∈ offOrbits (mirrorHom h) {I} ↔
      z ∈ upperHalfPlaneSet ∧ z ∉ markedOrbit (mirrorMarking h) := by
  refine and_congr_right fun hz => ?_
  rw [show z = ((⟨z, hz⟩ : UpperHalfPlane) : ℂ) from rfl, notMem_markedOrbit_iff hg hh]
  simp

/-- The rows of the matrices, counted from the row of the root. -/
def lineSheet [NeZero N] (p : {p : Fin N × Fin N // p.1 ≠ p.2}) (c : ZMod N) : Fin N :=
  (ZMod.finEquiv N).symm (ZMod.finEquiv N p.1.1 - c)

/-- The rotation of the sheets. -/
theorem rotationHom_lineSheet [NeZero N] {x : Fin g × Fin 2}
    (p : {p : Fin N × Fin N // p.1 ≠ p.2}) (γ : RelatorGroup g) (c : ZMod N) :
    rotationHom N x γ (lineSheet p (c + (exponentSum N x γ).toAdd)) = lineSheet p c :=
  (ZMod.finEquiv N).injective (by
    rw [finEquiv_rotationHom, lineSheet, lineSheet, RingEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply]
    ring)

namespace IsLineMap

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {a a' : Tuple g N}
  {p : {p : Fin N × Fin N // p.1 ≠ p.2}} {b : ℂ} {ψ : ℂ → Matrix (Fin N) (Fin N) ℂ}

/-- The whole group acts, by the values at words. -/
theorem apply_moebius (hψ : IsLineMap (mirrorMarking h) (values a) (values a') p b ψ) (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (w : FreeGroup (Fin g × Fin 2)) {z : ℂ}
    (hz : z ∈ offOrbits (mirrorHom h) {I}) :
    ψ (moebius (mirrorHom h (PresentedGroup.mk _ w)) z) * (FreeGroup.lift a' w).1 =
      (FreeGroup.lift a w).1 * ψ z := by
  have hP : ({I} : Set ℂ) ⊆ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hx : ∀ x, ∀ z ∈ offOrbits (mirrorHom h) {I},
      ψ (moebius (mirrorHom h (PresentedGroup.of x)) z) * (a' x).1 = (a x).1 * ψ z :=
    fun x z hz => by
      have h1 := (mem_offOrbits_singleton hg hh).1 hz
      have h2 := hψ.map_generator x ⟨z, h1.1⟩ h1.2
      rwa [← moebius_coe, ← mirrorHom_of hg hh] at h2
  induction w using FreeGroup.induction_on generalizing z with
  | C1 => simp [moebius_one hz.1]
  | of x =>
    rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact hx x z hz
  | inv_of x _ =>
    have h1 := hx x _ (moebius_mem_offOrbits hP (PresentedGroup.of x)⁻¹ hz)
    rw [map_inv, moebius_moebius_inv _ hz.1] at h1
    rw [map_inv, map_inv, map_inv, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    have h2 : ∀ k : specialUnitaryGroup (Fin N) ℂ, k.1 * (k⁻¹).1 = 1 ∧ (k⁻¹).1 * k.1 = 1 :=
      fun k => ⟨congrArg Subtype.val (mul_inv_cancel k), congrArg Subtype.val (inv_mul_cancel k)⟩
    calc _ = (a x)⁻¹.1 * ((a x).1 * ψ (moebius (mirrorHom h (PresentedGroup.of x))⁻¹ z)) *
          (a' x)⁻¹.1 := by
          rw [← mul_assoc, (h2 _).2, one_mul]
          rfl
      _ = _ := by rw [← h1, mul_assoc, mul_assoc, (h2 _).1, mul_one]
  | mul v w hv hw =>
    rw [map_mul, map_mul, map_mul, map_mul, moebius_mul _ _ hz.1, Submonoid.coe_mul,
      Submonoid.coe_mul, ← mul_assoc, hv (moebius_mem_offOrbits hP _ hz), mul_assoc, hw hz,
      mul_assoc]

/-- The rows of a map near the marked point. -/
theorem exists_rows (hψ : IsLineMap h (values a) (values a') p b ψ) :
    ∃ Z : ℂ → Matrix (Fin N) (Fin N) ℂ, (∀ i j, AnalyticAt ℂ (fun w => Z w i j) I) ∧
      ∀ᶠ w in 𝓝[≠] I, (∀ j ≠ p.1.1, ∀ l, ψ w j l = Z w j l) ∧
        ∀ l, ψ w p.1.1 l - b / (w - I) * ψ w p.1.2 l = Z w p.1.1 l := by
  obtain ⟨Z, hZ, he⟩ := hψ.isRegular
  refine ⟨fun w => Z (w - I), fun i j => (hZ i j).comp_of_eq (by fun_prop) (sub_self _), ?_⟩
  rw [← map_I_add_nhdsNE, eventually_map]
  filter_upwards [he] with s hs
  rw [add_sub_cancel_left, ← hs, loopMatrix_line, add_mul, one_mul, smul_mul_assoc]
  refine ⟨fun j hj l => ?_, fun l => ?_⟩
  · rw [Matrix.add_apply, Matrix.smul_apply, single_mul_apply_of_ne _ _ _ _ _ hj, smul_zero,
      add_zero]
  · rw [Matrix.add_apply, Matrix.smul_apply, single_mul_apply_same, one_mul, smul_eq_mul, neg_mul,
      neg_mul, sub_eq_add_neg, div_eq_mul_inv]

/-- The entries of a map are meromorphic. -/
theorem meromorphicAt (hψ : IsLineMap (mirrorMarking h) (values a) (values a') p b ψ) (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) (i j : Fin N) :
    MeromorphicAt (fun w => ψ w i j) z := by
  have hP : ({I} : Set ℂ) ⊆ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hι := isProperCocompact_mirrorHom hg hh
  by_cases hz' : z ∈ offOrbits (mirrorHom h) {I}
  · exact (DifferentiableOn.analyticAt (hψ.isHolomorphicOffOrbit i j) (by
      filter_upwards [eventually_nhds_mem_offOrbits hι (finite_singleton I) hP hz'] with w hw
        using (mem_offOrbits_singleton hg hh).1 hw)).meromorphicAt
  obtain ⟨v, hv⟩ : ∃ v, moebius (mirrorHom h (PresentedGroup.mk _ v)) I = z := by
    by_contra! h0
    refine hz' ⟨hz, ?_⟩
    rintro _ rfl γ hγ
    obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ γ
    exact h0 v hγ
  set γ : RelatorGroup g := PresentedGroup.mk _ v with hγv
  have hI : ∀ i j, MeromorphicAt (fun w => ψ w i j) I := fun i j => by
    obtain ⟨Z, hZ, he⟩ := hψ.exists_rows
    by_cases hi : i = p.1.1
    · subst hi
      have h1 : MeromorphicAt (fun w => Z w p.1.1 j + b / (w - I) * Z w p.1.2 j) I :=
        (hZ _ _).meromorphicAt.add ((by fun_prop : MeromorphicAt (fun w => b / (w - I)) I).mul
          (hZ _ _).meromorphicAt)
      refine h1.congr ?_
      filter_upwards [he] with w hw
      rw [← hw.2, ← hw.1 _ p.2.symm, sub_add_cancel]
    · refine (hZ i j).meromorphicAt.congr ?_
      filter_upwards [he] with w hw using (hw.1 i hi j).symm
  have h1 := analyticAt_moebius (mirrorHom h γ⁻¹) hz
  have h2 : moebius (mirrorHom h γ⁻¹) z = I := by
    rw [← hv, map_inv, moebius_inv_moebius _ (hP rfl)]
  have h3 : ∀ k l, MeromorphicAt (fun w => ψ (moebius (mirrorHom h γ⁻¹) w) k l) z := fun k l =>
    MeromorphicAt.comp_analyticAt (f := fun w => ψ w k l) (by rw [h2]; exact hI k l) h1.1
  have h4 : MeromorphicAt (fun w => ((FreeGroup.lift a v).1 * ψ (moebius (mirrorHom h γ⁻¹) w) *
      (FreeGroup.lift a' v)⁻¹.1) i j) z := by
    simp only [Matrix.mul_apply]
    exact MeromorphicAt.fun_sum fun l _ => (MeromorphicAt.fun_sum fun k _ =>
      (MeromorphicAt.const _ _).fun_mul (h3 k l)).fun_mul (MeromorphicAt.const _ _)
  refine h4.congr ?_
  filter_upwards [eventually_mem_offOrbits hι (finite_singleton I) hP hz] with w hw
  rw [← hψ.apply_moebius hg hh v (moebius_mem_offOrbits hP γ⁻¹ hw), map_inv (mirrorHom h),
    moebius_moebius_inv _ hw.1, mul_assoc, ← Submonoid.coe_mul, mul_inv_cancel,
    OneMemClass.coe_one, mul_one]

/-- **Maps to the lines through induced bundles** are maps to modifications at one point, when the
matrices of the group are divided by their entries on one sheet. -/
theorem isHeckeMap [NeZero N] {d : ZMod N} {ρ : IrreducibleRep g N d} {x : Fin g × Fin 2}
    (hψ : IsLineMap (mirrorMarking h) (values (tuple ρ)) (values a') p b ψ) (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (hρ : IsMonomial ρ (rotationHom N x)) :
    ∃ T : RelatorGroup g → Matrix (Fin N) (Fin N) ℂ, (∀ γ, T γ ∈ unitaryGroup (Fin N) ℂ) ∧
      IsHeckeMap (mirrorHom h) (exponentSum N x)
        (fun γ c => entryFactor ρ (rotationHom N x) γ (lineSheet p (c + (exponentSum N x γ).toAdd))
          (lineSheet p (exponentSum N x γ).toAdd))
        T (ZMod.finEquiv N p.1.1 - ZMod.finEquiv N p.1.2) I b
        fun w => Matrix.of fun c l => ψ w (lineSheet p c) l := by
  have hP : ({I} : Set ℂ) ⊆ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hι := isProperCocompact_mirrorHom hg hh
  have h0 : lineSheet p 0 = p.1.1 := by simp [lineSheet]
  have hk : lineSheet p (ZMod.finEquiv N p.1.1 - ZMod.finEquiv N p.1.2) = p.1.2 := by
    simp [lineSheet]
  obtain ⟨Z, hZ, he⟩ := hψ.exists_rows
  choose v hv using fun γ : RelatorGroup g => PresentedGroup.mk_surjective _ γ
  let κ (γ : RelatorGroup g) : ℂ := ρ.holonomy (v γ)
    (rotationHom N x γ (lineSheet p (exponentSum N x γ).toAdd))
      (lineSheet p (exponentSum N x γ).toAdd)
  have hκ : ∀ γ, κ γ * conj (κ γ) = 1 := fun γ => by
    have h1 := holonomy_mul_conj_self hρ (v γ) (lineSheet p (exponentSum N x γ).toAdd)
    rwa [hv] at h1
  refine ⟨fun γ => conj (κ γ) • (FreeGroup.lift a' (v γ)).1, fun γ => ?_,
    fun j l z hz => hψ.meromorphicAt hg hh hz _ l, fun γ z hz => ?_, fun z hz hne j l => ?_,
    fun j hj l => ?_, fun l => ?_⟩
  · rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul, su_mul_star, RCLike.star_def, conj_conj,
      mul_comm, hκ, one_smul]
  · filter_upwards [eventually_mem_offOrbits hι (finite_singleton I) hP hz] with w hw c l
    set s := lineSheet p (c + (exponentSum N x γ).toAdd)
    have h1 := congrFun (congrFun (hψ.apply_moebius hg hh (v γ) hw) (lineSheet p c)) l
    rw [hv, Matrix.mul_apply (M := (FreeGroup.lift (tuple ρ) (v γ)).1),
      Finset.sum_eq_single s] at h1
    · have h2 : entryFactor ρ (rotationHom N x) γ s (lineSheet p (exponentSum N x γ).toAdd) =
          ρ.holonomy (v γ) (lineSheet p c) s * conj (κ γ) := by
        have h3 := entryFactor_mk hρ (v γ) s (lineSheet p (exponentSum N x γ).toAdd)
        rwa [hv, rotationHom_lineSheet] at h3
      rw [h2, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_right_comm]
      exact (congrArg (conj (κ γ) * ·) h1).trans (mul_comm _ _)
    · refine fun j _ hj => mul_eq_zero_of_left (hρ (v γ) _ _ fun h2 => hj ?_) _
      rw [hv, ← rotationHom_lineSheet (x := x) p γ c] at h2
      exact ((rotationHom N x γ).injective h2).symm
    · exact fun h => (h (Finset.mem_univ _)).elim
  · have hz' : z ∈ offOrbits (mirrorHom h) {I} := ⟨hz, by simpa using hne⟩
    exact (DifferentiableOn.analyticAt (hψ.isHolomorphicOffOrbit _ l) (by
      filter_upwards [eventually_nhds_mem_offOrbits hι (finite_singleton I) hP hz'] with w hw
        using (mem_offOrbits_singleton hg hh).1 hw)).meromorphicOrderAt_nonneg
  · simp only [Matrix.of_apply]
    rw [meromorphicOrderAt_congr (f₂ := fun w => Z w (lineSheet p j) l)
      (he.mono fun w hw => hw.1 _ ?_ l)]
    · exact (hZ _ _).meromorphicOrderAt_nonneg
    · rw [← h0]
      exact fun h => hj (by simpa [lineSheet] using h)
  · simp only [Matrix.of_apply, h0, hk]
    rw [meromorphicOrderAt_congr (f₂ := fun w => Z w p.1.1 l) (he.mono fun w hw => hw.2 l)]
    exact (hZ _ _).meromorphicOrderAt_nonneg

end IsLineMap

end LaszloRigidity

end
