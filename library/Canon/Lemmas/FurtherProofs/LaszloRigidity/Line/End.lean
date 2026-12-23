/-
The bundle at the end of a line through a monomial flat bundle.
-/
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.Gluings
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.SheetFunctions
import Canon.Lemmas.FurtherProofs.LaszloRigidity.LineEndomorphism
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Reducible
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Heisenberg.Endomorphism

/-!
# The end of a line through a monomial bundle

The modification at infinity of a monomial flat bundle is again a monomial flat bundle.  The
isomorphism off the marked point is diagonal, with multiplicative functions on the sheets of a
covering as its entries.

## Main results

* `LaszloRigidity.exists_finite_isModification_endWord`: for general monomial representations the
  modification at infinity is an irreducible monomial representation.
-/

open Complex Set Filter Topology FlatConnection Matrix QuantumRep.SUn
open UpperHalfPlane (upperHalfPlaneSet)
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge LaszloRoute LaszloVacuum
open FurtherProofs.LaszloSection
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace LaszloRigidity

variable {g N : ℕ} {d : ZMod N} {ρ : IrreducibleRep g N d}
  {σ : RelatorGroup g →* Equiv.Perm (Fin N)} {u : RelatorGroup g → Fin N → Circle}

/-- A monomial representation multiplied by a cocycle of phases. -/
theorem exists_tuple_phase (hρ : IsMonomial ρ σ)
    (hu : ∀ γ δ j, u (γ * δ) j = u γ (σ δ j) * u δ j) (hu1 : ∀ γ, ∏ j, (u γ j : ℂ) = 1) :
    ∃ a : Tuple g N, ∀ w, (FreeGroup.lift a w).1 =
      diagonal (fun i => (u (PresentedGroup.mk _ w) ((σ (PresentedGroup.mk _ w))⁻¹ i) : ℂ)) *
        ρ.holonomy w := by
  have hd : ∀ γ, diagonal (fun i => (u γ ((σ γ)⁻¹ i) : ℂ)) ∈ specialUnitaryGroup (Fin N) ℂ :=
    fun γ => by
      refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 ?_, ?_⟩
      · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
        congr 1
        funext i
        rw [Pi.star_apply, RCLike.star_def, conj_mul', Circle.norm_coe]
        simp
      · rw [det_diagonal, Equiv.prod_comp (σ γ)⁻¹ fun j => (u γ j : ℂ), hu1]
  have hu2 : ∀ j, u 1 j = 1 := fun j => by
    have h1 := hu 1 1 j
    rw [map_one, Equiv.Perm.one_apply, mul_one, left_eq_mul] at h1
    exact h1
  let φ : FreeGroup (Fin g × Fin 2) →* Matrix (Fin N) (Fin N) ℂ := {
    toFun w := diagonal (fun i => (u (PresentedGroup.mk _ w)
      ((σ (PresentedGroup.mk _ w))⁻¹ i) : ℂ)) * ρ.holonomy w
    map_one' := by simp [hu2, IrreducibleRep.holonomy]
    map_mul' v w := by
      rw [ρ.holonomy_mul, mul_assoc, ← mul_assoc (ρ.holonomy v), hρ.mul_diagonal, ← mul_assoc,
        ← mul_assoc, ← mul_assoc, diagonal_mul_diagonal]
      congr 3
      funext i
      rw [map_mul, hu, map_mul, _root_.mul_inv_rev, Equiv.Perm.mul_apply,
        ← Equiv.Perm.mul_apply (σ (PresentedGroup.mk _ w)), mul_inv_cancel, Equiv.Perm.one_apply,
        Circle.coe_mul] }
  refine ⟨fun y => ⟨_, hd (PresentedGroup.of y)⟩ * tuple ρ y, fun w => ?_⟩
  refine DFunLike.congr_fun (FreeGroup.ext_hom ((specialUnitaryGroup (Fin N) ℂ).subtype.comp
    (FreeGroup.lift _)) φ fun y => ?_) w
  rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
  change _ * (tuple ρ y).1 = _ * ρ.holonomy (FreeGroup.of y)
  rw [IrreducibleRep.holonomy, FreeGroup.lift_apply_of]
  rfl

/-- The powers of `s` on the diagonal that clear the loop at the end of a line. -/
theorem diagonal_mul_loopMatrix_endWord (p : {p : Fin N × Fin N // p.1 ≠ p.2}) {s : ℂ}
    (hs : s ≠ 0) : diagonal (fun a => s ^ (Pi.single p.1.1 1 - Pi.single p.1.2 1 : Fin N → ℤ) a) *
      loopMatrix (endWord p) s = loopMatrix (endWord p) 1 := by
  obtain ⟨⟨i, k⟩, hik⟩ := p
  have hki : k ≠ i := Ne.symm hik
  have hik' : i ≠ k := hik
  rw [loopMatrix_endWord _ hs, loopMatrix_endWord _ one_ne_zero]
  ext a b
  rw [diagonal_mul]
  simp only [Matrix.sub_apply, Matrix.add_apply, single_apply, Matrix.one_apply, Pi.sub_apply,
    Pi.single_apply]
  rcases eq_or_ne a i with rfl | hai
  · rcases eq_or_ne b a with rfl | hba
    · simp [hki, hik']
    · rcases eq_or_ne b k with rfl | hbk <;> simp [*, hba.symm]
  · rcases eq_or_ne a k with rfl | hak
    · rcases eq_or_ne b a with rfl | hba
      · simp [*]
      · rcases eq_or_ne b i with rfl | hbi <;> simp [*, hba.symm]
    · simp [hai, hak, hai.symm, hak.symm]

/-- Multiplicative functions on the sheets with one zero and one pole over the marked point clear
the loop at the end of a line. -/
theorem IsSheetFunction.isRegular {ι : RelatorGroup g →* SL(2, ℝ)} {f : Fin N → ℂ → ℂ}
    {p : {p : Fin N × Fin N // p.1 ≠ p.2}}
    (hf : IsSheetFunction ι σ I (Pi.single p.1.1 1 - Pi.single p.1.2 1) u f) :
    IsRegular fun s => diagonal (fun j => f j (I + s)) * loopMatrix (endWord p) s := by
  have h1 : ∀ j, ∃ G : ℂ → ℂ, AnalyticAt ℂ G I ∧ ∀ᶠ z in 𝓝[≠] I, f j z =
      (z - I) ^ (Pi.single p.1.1 1 - Pi.single p.1.2 1 : Fin N → ℤ) j * G z := fun j => by
    obtain ⟨G, hG, -, he⟩ := (meromorphicOrderAt_eq_int_iff (hf.meromorphicAt j)).1 (hf.order_eq j)
    exact ⟨G, hG, he⟩
  choose G hG he using h1
  refine ⟨fun s => diagonal (fun j => G j (I + s)) * loopMatrix (endWord p) 1, fun a b => ?_, ?_⟩
  · simp only [diagonal_mul]
    refine AnalyticAt.mul ?_ analyticAt_const
    exact AnalyticAt.comp (by rw [add_zero]; exact hG a) (by fun_prop)
  · have h2 : Tendsto (fun s : ℂ => I + s) (𝓝[≠] 0) (𝓝[≠] I) := map_I_add_nhdsNE.le
    filter_upwards [h2.eventually (eventually_all.2 he), self_mem_nhdsWithin] with s hs hs0
    rw [← diagonal_mul_loopMatrix_endWord p hs0, ← mul_assoc, diagonal_mul_diagonal]
    congr 2
    funext j
    rw [hs j, add_sub_cancel_left, mul_comm]

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **The end of a line.**  For general monomial representations the modification at infinity is an
irreducible monomial representation. -/
theorem exists_finite_isModification_endWord [NeZero N] (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (x : Fin g × Fin 2) (p : {p : Fin N × Fin N // p.1 ≠ p.2}) :
    ∃ S : Set ((rotationHom N x).ker →* Circle), S.Finite ∧
      ∀ (ρ : IrreducibleRep g N d) (hρ : IsMonomial ρ (rotationHom N x)),
        (∀ i j, i ≠ j → kerPhase hρ i j ∉ S) →
          ∃ ρ' : IrreducibleRep g N d, IsMonomial ρ' (rotationHom N x) ∧
            ∃ A, IsModification (mirrorMarking h) (values (tuple ρ)) (values (tuple ρ'))
              (loopMatrix (endWord p)) A := by
  have hc := isProperCocompact_mirrorHom hg hh
  have hI : I ∈ upperHalfPlaneSet := by simp [UpperHalfPlane.upperHalfPlaneSet]
  have htr : ∀ i j : Fin N, ∃ γ, rotationHom N x γ i = j := fun i j => by
    obtain ⟨w, hw⟩ := exists_word_rotation x i j
    exact ⟨_, hw⟩
  have hσ : ∀ γ (i : Fin N), rotationHom N x γ i = i → rotationHom N x γ = 1 := fun γ i hi => by
    have h1 := finEquiv_rotationHom x γ i
    rw [hi, left_eq_add] at h1
    refine Equiv.ext fun j => (ZMod.finEquiv N).injective ?_
    rw [finEquiv_rotationHom, h1, add_zero, Equiv.Perm.one_apply]
  have hoff : ∀ z : UpperHalfPlane, (z : ℂ) ∉ markedOrbit (mirrorMarking h) →
      (z : ℂ) ∈ offOrbits (mirrorHom h) {I} := fun z hz =>
    ⟨z.im_pos, by rintro _ rfl; exact (notMem_markedOrbit_iff hg hh z).1 hz⟩
  obtain ⟨u, f, hf⟩ := exists_isSheetFunction hc (fun γ z hz => eq_one_of_moebius_eq_self hc
    (fun _ => isOfFinOrder_relatorGroup hg) hz) htr hσ hI p.1.1 p.1.2
  let G : Fin N → (rotationHom N x).ker →* Circle := fun i => MonoidHom.mk' (fun γ => u γ i)
    fun γ δ => by
      rw [Subgroup.coe_mul, hf.phase_mul hc hI, MonoidHom.mem_ker.1 δ.2, Equiv.Perm.one_apply]
  refine ⟨range fun q : Fin N × Fin N => G q.2 / G q.1, finite_range _, fun ρ hρ hS => ?_⟩
  obtain ⟨a, ha⟩ := exists_tuple_phase hρ (hf.phase_mul hc hI) (hf.prod_phase hc hI)
  have hirr : IsIrreducible a := by
    refine isIrreducible_of_rotation (x := x) (fun w i j hij => ?_) fun i j hij => ?_
    · rw [ha, diagonal_mul, hρ w i j hij, mul_zero]
    · by_contra! hcon
      refine hS i j hij ⟨(i, j), MonoidHom.ext fun γ => Circle.ext ?_⟩
      obtain ⟨γ, hγ⟩ := γ
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
      have h1 := hcon w hγ
      have h2 := holonomy_mul_conj_self hρ w j
      have h3 : (u (PresentedGroup.mk _ w) i : ℂ) ≠ 0 := Circle.coe_ne_zero _
      rw [MonoidHom.mem_ker] at hγ
      rw [ha, diagonal_mul, diagonal_mul, hγ, inv_one, Equiv.Perm.one_apply,
        Equiv.Perm.one_apply] at h1
      rw [hγ, Equiv.Perm.one_apply] at h2
      rw [coe_kerPhase, entryFactor_mk hρ, hγ, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
      change ((u _ j / u _ i : Circle) : ℂ) = _
      rw [Circle.coe_div, div_eq_iff h3]
      linear_combination (-conj (ρ.holonomy w j j)) * h1 - (u (PresentedGroup.mk _ w) j : ℂ) * h2
  have hu1 : ∀ j, u 1 j = 1 := fun j => by
    have h1 := hf.phase_mul hc hI 1 1 j
    rwa [map_one, Equiv.Perm.one_apply, mul_one, left_eq_mul] at h1
  obtain ⟨ρ', hρ'⟩ := exists_tuple_eq (d := d) hirr (Subtype.ext (by
    rw [ha, PresentedGroup.one_of_mem (mem_singleton (FreeGroup.mk (surfaceWord g))),
      ← ρ.holonomy_relator]
    simp [hu1]))
  have hw : ∀ w, ρ'.holonomy w = (FreeGroup.lift a w).1 := fun w => by
    rw [← hρ']
    rfl
  refine ⟨ρ', fun w i j hij => by rw [hw, ha, diagonal_mul, hρ w i j hij, mul_zero],
    fun z => diagonal fun j => f j z, fun i j => ?_, fun z hz => ?_, fun y z hz => ?_,
    hf.isRegular⟩
  · refine fun z hz => DifferentiableAt.differentiableWithinAt ?_
    have h1 := (hf.analyticAt z (hoff ⟨z, hz.1⟩ hz.2) i).differentiableAt
    rcases eq_or_ne i j with rfl | hij
    · simpa using h1
    · simp [hij]
  · rw [det_diagonal, hf.prod_eq_one _ (hoff z hz)]
  · rw [← mirrorHom_of hg hh, ← moebius_coe]
    ext i j
    rw [diagonal_mul, mul_diagonal, values_tuple, values_tuple, hw, ha, diagonal_mul]
    by_cases hij : i = rotationHom N x (PresentedGroup.of y) j
    · subst hij
      have h1 : (rotationHom N x (PresentedGroup.mk _ (FreeGroup.of y)))⁻¹
          (rotationHom N x (PresentedGroup.of y) j) = j :=
        Equiv.symm_apply_apply (rotationHom N x (PresentedGroup.of y)) j
      rw [hf.apply_moebius _ _ (hoff z hz), h1, mul_right_comm]
      rfl
    · rw [hρ _ i j hij]
      ring

end LaszloRigidity
