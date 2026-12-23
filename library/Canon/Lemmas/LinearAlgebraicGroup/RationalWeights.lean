import Canon.Lemmas.LinearAlgebraicGroup.CharacterLattice
import Canon.LinearAlgebraicGroup.Representation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# The weights of a rational representation

A rational representation of a complex linear algebraic group restricts to a diagonalisable
subgroup as a sum of characters.  Consequently, the Lie algebra of a torus acts diagonally in
the differential of such a representation, with weights in the character lattice.

## Main results

* `LinearAlgebraicGroup.IsRational.iSup_iInf_eigenspace_torusMonomial`: the torus acts by
  monomial characters on subspaces that span.
* `LinearAlgebraicGroup.IsDifferential.iSup_iInf_eigenspace_characterLattice`: the weights of
  the differential lie in the character lattice and their spaces span.
-/

noncomputable section

open scoped Matrix.Norms.L2Operator Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {P : GL n ℂ}

/-- A rational representation is a sum of monomial characters on a diagonalised subgroup. -/
theorem IsRational.iSup_iInf_eigenspace_torusMonomial {R : Representation ℂ G V}
    (hR : IsRational G R) (hTG : T ≤ G)
    (hP : ∀ t ∈ T, ((P * t * P⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag) :
    ⨆ k : n → ℤ, ⨅ t : T,
      Module.End.eigenspace (R ⟨t, hTG t.2⟩) (torusMonomial P k t) = ⊤ := by
  classical
  refine eq_top_iff.2 fun v _ => ?_
  let b := Module.Free.chooseBasis ℂ V
  choose f hf hfg using fun i => hR v (b.coord i)
  choose c hc using fun i => exists_sum_torusMonomial P (hf i)
  let S : Finset (n → ℤ) := Finset.univ.biUnion fun i => (c i).support
  let u : (n → ℤ) → V := fun k => ∑ i, c i k • b i
  have hRv : ∀ t : T, R ⟨t, hTG t.2⟩ v = ∑ k ∈ S, torusCharacter hP k t • u k := by
    intro t
    rw [← b.sum_repr (R ⟨t, hTG t.2⟩ v)]
    simp only [u, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    calc b.repr (R ⟨t, hTG t.2⟩ v) i = f i t := hfg i ⟨t, hTG t.2⟩
      _ = ∑ k ∈ (c i).support, c i k * torusMonomial P k t := hc i t (hP t t.2)
      _ = ∑ k ∈ S, c i k * torusMonomial P k t :=
        Finset.sum_subset (Finset.subset_biUnion_of_mem (fun i => (c i).support)
          (Finset.mem_univ i)) fun k _ hk => by rw [Finsupp.notMem_support_iff.1 hk, zero_mul]
      _ = ∑ k ∈ S, torusCharacter hP k t * c i k :=
        Finset.sum_congr rfl fun k _ => by rw [torusCharacter_apply, mul_comm]
  have hv : v = ∑ k ∈ S, u k := by
    have h1 := hRv 1
    rw [show (⟨((1 : T) : GL n ℂ), hTG (1 : T).2⟩ : G) = 1 from rfl, map_one] at h1
    simpa using h1
  rw [hv, ← Finset.sum_fiberwise_of_maps_to (g := torusCharacter hP)
    fun k hk => Finset.mem_image_of_mem _ hk]
  refine Submodule.sum_mem _ fun χ hχ => ?_
  obtain ⟨k₀, -, rfl⟩ := Finset.mem_image.1 hχ
  refine Submodule.mem_iSup_of_mem k₀ (Submodule.mem_iInf _ |>.2 fun s => ?_)
  rw [Module.End.mem_eigenspace_iff, ← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  have key := sum_mul_eq_zero_of_forall_sum_mul_eq_zero (torusCharacter hP) S
    (fun k => φ (R ⟨s, hTG s.2⟩ (u k)) - torusCharacter hP k s * φ (u k))
    (fun t => by
      have hst : R ⟨s, hTG s.2⟩ (R ⟨t, hTG t.2⟩ v) =
          R ⟨((s * t : T) : GL n ℂ), hTG (s * t).2⟩ v := by
        rw [← Module.End.mul_apply, ← map_mul]
        rfl
      have h := congrArg φ hst
      rw [hRv t, hRv (s * t), map_sum, map_sum, map_sum] at h
      simp only [map_smul, map_mul, smul_eq_mul] at h
      simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      simpa [mul_comm, mul_left_comm, mul_assoc] using h)
    (fun k => if torusCharacter hP k = torusCharacter hP k₀ then 1 else 0)
    fun k k' e => by rw [e]
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at key
  simp only [map_sum, map_sub, map_smul, smul_eq_mul, Finset.mul_sum]
  rw [← key, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← torusCharacter_apply hP k₀ s, (Finset.mem_filter.1 hk).2]

/-- **The weights of a rational representation lie in the character lattice**, and the Lie
algebra of the torus acts diagonally in its differential. -/
theorem IsDifferential.iSup_iInf_eigenspace_characterLattice {R : Representation ℂ G V}
    {r : lieAlgebra G → Module.End ℂ V} (hr : IsDifferential G R r) (hR : IsRational G R)
    (hTG : T ≤ G) (hT : IsClosed[zariskiTopology n ℂ] (T : Set (GL n ℂ)))
    (hP : ∀ t ∈ T, ((P * t * P⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag) :
    ⨆ l : characterLattice G T, ⨅ x : lieSubalgebra G T,
      Module.End.eigenspace (r x) ((l : Module.Dual ℂ (lieSubalgebra G T)) x) = ⊤ := by
  rw [eq_top_iff, ← hR.iSup_iInf_eigenspace_torusMonomial hTG hP]
  refine iSup_le fun k => ?_
  have hl : ∑ a, (k a : ℂ) • torusWeight G T P a ∈ characterLattice G T :=
    sum_mem fun a _ => by
      rw [Int.cast_smul_eq_zsmul]
      exact zsmul_mem (torusWeight_mem_characterLattice G hP hT a) (k a)
  refine le_iSup_of_le ⟨_, hl⟩ (le_iInf fun x => fun w hw => ?_)
  rw [Submodule.mem_iInf] at hw
  rw [Module.End.mem_eigenspace_iff, ← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  let X : Matrix n n ℂ := ((x : lieAlgebra G) : Matrix n n ℂ)
  have hmem : ∀ t : ℝ, expUnit (t • X) ∈ T := fun t => expUnit_mem_of_mem_lieAlgebra hT
    ((lieAlgebra T).smul_mem (t : ℂ) (coe_mem_lieAlgebra x))
  have hd := hr (x : lieAlgebra G) (fun t => ⟨expUnit (t • X), hTG (hmem t)⟩)
    (fun t => val_expUnit _) w φ
  let C : ℂ := ∑ a, (k a : ℂ) * diagEntry P a X
  have he : ∀ t : ℝ, φ (R ⟨expUnit (t • X), hTG (hmem t)⟩ w) =
      Complex.exp ((t : ℂ) * C) * φ w := by
    intro t
    rw [Module.End.mem_eigenspace_iff.1 (hw ⟨_, hmem t⟩), map_smul, smul_eq_mul,
      torusMonomial_expUnit hP hT k (X := t • X)
        ((lieAlgebra T).smul_mem (t : ℂ) (coe_mem_lieAlgebra x))]
    congr 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LinearMap.map_smul_of_tower, Complex.real_smul]
    ring
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * C) * φ w) (C * φ w) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).mul_const C).cexp.comp_ofReal (z := 0)).mul_const (φ w)
  have h := (h1.congr_of_eventuallyEq (.of_forall he)).unique hd
  rw [map_sub, map_smul, ← h, sub_eq_zero, smul_eq_mul]
  simp [C, X]

end LinearAlgebraicGroup

end
