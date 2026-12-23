import Canon.Lemmas.FoamCategories.KRSS.BlockInvariance
import Canon.Soergel.TwistedAction

/-!
# Vanishing of the variables on reduced block homology

An endomorphism of a complex that is the commutator of the differential with a map of bimodules
carries the cycles of the block into the boundaries. For a tensor product of a complex with a
twisted action, whose permutation reaches every variable from the block, and a complex in which
the variables of the block have homotopic right actions and the others act alike on both sides,
the right action of every variable does so.

## Main results

* `FoamCat.hochschildEnd_mem_blockBoundaries_of_htpy`.
* `FoamCat.hochschildEnd_xr_mem_blockBoundaries`.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex Soergel.TwistedAction KnotsQuivers

variable {k : Type} [CommRing k] {n : ℕ}

section Cycles

variable (M : BimoduleComplex k n) (r : ℕ)

/-- The invariant classes that are cycles modulo the multiples of the first variable. -/
def totalBlockCycles : Submodule k (M.HochschildTotal (outsideBlock n r)) :=
  blockInvariants M r ⊓ (blockMultiples M r).comap (M.hochschildDifferential (outsideBlock n r))

variable {M r}

/-- The operators that commute with both actions preserve the invariant classes. -/
theorem hochschildEnd_mem_blockInvariants (f : M.biCentralizer)
    {z : M.HochschildTotal (outsideBlock n r)} (hz : z ∈ blockInvariants M r) :
    M.hochschildEnd (outsideBlock n r) f z ∈ blockInvariants M r := by
  rw [← hochschildHom_eq_hochschildEnd]
  exact blockInvariants_map_le r (mem_biHom_of_mem_biCentralizer f.2) ⟨z, hz, rfl⟩

/-- The operators that commute with both actions preserve the multiples of the first
variable. -/
theorem hochschildEnd_mem_blockMultiples (f : M.biCentralizer)
    {z : M.HochschildTotal (outsideBlock n r)} (hz : z ∈ blockMultiples M r) :
    M.hochschildEnd (outsideBlock n r) f z ∈ blockMultiples M r := by
  rw [← hochschildHom_eq_hochschildEnd]
  exact blockMultiples_map_le r (mem_biHom_of_mem_biCentralizer f.2) ⟨z, hz, rfl⟩

/-- The commutator of the differential with an operator that commutes with both actions carries
cycles to boundaries. -/
theorem hochschildEnd_mem_blockBoundaries_of_htpy (f h : M.biCentralizer)
    (hf : ∀ m, f.1 m = M.d (h.1 m) + h.1 (M.d m)) {z : M.HochschildTotal (outsideBlock n r)}
    (hz : z ∈ totalBlockCycles M r) :
    M.hochschildEnd (outsideBlock n r) f z ∈ blockBoundaries M r := by
  have hf' : f = ⟨M.d, d_mem_biCentralizer M⟩ * h + h * ⟨M.d, d_mem_biCentralizer M⟩ :=
    Subtype.ext (LinearMap.ext hf)
  rw [hf', map_add, map_mul, map_mul]
  exact Submodule.add_mem_sup ⟨_, hochschildEnd_mem_blockInvariants h hz.1, rfl⟩
    (hochschildEnd_mem_blockMultiples h hz.2)

end Cycles

section Tensor

variable {R K : BimoduleComplex k n}

/-- An operator on the first factor that commutes with both of its actions acts on the tensor
product as such an operator. -/
theorem tensorLeftEnd_mem_biCentralizer {f : Module.End k R.carrier} (hf : f ∈ R.biCentralizer) :
    tensorLeftEnd R K ⟨f, hf.2⟩ ∈ (R.tensor K).biCentralizer :=
  ⟨mem_leftCentralizer.mpr fun i => tensor_ext R K fun m m' => by
      have h := LinearMap.congr_fun (mem_leftCentralizer.mp hf.1 i).eq m
      simp only [Module.End.mul_apply] at h
      change tmul R K (f (R.xl i m)) m' = tmul R K (R.xl i (f m)) m'
      rw [h],
    mem_rightCentralizer.mpr fun i => tensor_ext R K fun m m' => rfl⟩

/-- An operator on the second factor that commutes with both of its actions acts on the tensor
product as such an operator. -/
theorem tensorRightEnd_mem_biCentralizer {g : Module.End k K.carrier} (hg : g ∈ K.biCentralizer) :
    tensorRightEnd R K ⟨g, hg.1⟩ ∈ (R.tensor K).biCentralizer :=
  ⟨mem_leftCentralizer.mpr fun i => tensor_ext R K fun m m' => rfl,
    mem_rightCentralizer.mpr fun i => tensor_ext R K fun m m' => by
      have h := LinearMap.congr_fun (mem_rightCentralizer.mp hg.2 i).eq m'
      simp only [Module.End.mul_apply] at h
      change tmul R K m (g (K.xr i m')) = tmul R K m (K.xr i (g m'))
      rw [h]⟩

variable {r : ℕ} {σ : Equiv.Perm (Fin n)}

/-- The left action of `x i` and the right action of `x (σ i)` on the first factor differ by a
map that carries cycles to boundaries. -/
theorem xl_sub_middle_mem_blockBoundaries (T : TwistedAction R σ) (i : Fin n)
    {z : (R.tensor K).HochschildTotal (outsideBlock n r)}
    (hz : z ∈ totalBlockCycles (R.tensor K) r) :
    (R.tensor K).hochschildEnd (outsideBlock n r) ⟨(R.tensor K).xl i, xl_mem_biCentralizer _ i⟩ z -
      (R.tensor K).hochschildEnd (outsideBlock n r)
        ⟨_, tensorLeftEnd_mem_biCentralizer (xr_mem_biCentralizer R (σ i))⟩ z ∈
      blockBoundaries (R.tensor K) r := by
  rw [← LinearMap.sub_apply, ← map_sub]
  refine hochschildEnd_mem_blockBoundaries_of_htpy _
    ⟨_, tensorLeftEnd_mem_biCentralizer (T.xi_mem_biCentralizer i)⟩ (fun t => ?_) hz
  induction t using tensor_induction with
  | tmul m y =>
    have h1 := LinearMap.congr_fun (T.isTwistedAction.d_ξ i) m
    have h2 := LinearMap.congr_fun ((T.hasBidegree_ξ i).sign_anticomm (by decide)) m
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.sub_apply,
      LinearMap.neg_apply] at h1 h2
    change tmul R K (R.xl i m) y - tmul R K (R.xr (σ i) m) y = _
    simp only [tensor_d_tmul, map_add, tensorLeftEnd_tmul, h2]
    rw [← sub_tmul, ← h1, add_tmul, neg_tmul]
    abel
  | add x y hx hy => simp only [map_add, hx, hy]; abel

/-- A null-homotopic operator of homological degree zero on the second factor carries cycles to
boundaries. -/
theorem tensorRightEnd_mem_blockBoundaries {g : Module.End k K.carrier} (hg : g ∈ K.biCentralizer)
    {a : ℤ} (hnull : IsNullHtpy K K a 0 g)
    {z : (R.tensor K).HochschildTotal (outsideBlock n r)}
    (hz : z ∈ totalBlockCycles (R.tensor K) r) :
    (R.tensor K).hochschildEnd (outsideBlock n r) ⟨_, tensorRightEnd_mem_biCentralizer hg⟩ z ∈
      blockBoundaries (R.tensor K) r := by
  obtain ⟨η, hη, heq⟩ := hnull
  have hS : R.sign ∈ R.biCentralizer :=
    ⟨mem_leftCentralizer.mpr R.sign_comp_xl, R.sign_mem_rightCentralizer⟩
  refine hochschildEnd_mem_blockBoundaries_of_htpy _
    (⟨_, tensorLeftEnd_mem_biCentralizer hS⟩ *
      ⟨_, tensorRightEnd_mem_biCentralizer (mem_biCentralizer_of_mem_biHom hη.mem_biHom)⟩)
    (fun t => ?_) hz
  induction t using tensor_induction with
  | tmul m y =>
    simp only [MulMemClass.coe_mul, Module.End.mul_apply, tensor_d_tmul, map_add]
    have h := heq y
    simp only [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul] at h
    change tmul R K m (g y) = (R.tensor K).d (tmul R K (R.sign m) (η y)) +
      (tmul R K (R.sign (R.d m)) (η y) + tmul R K (R.sign (R.sign m)) (η (K.d y)))
    rw [tensor_d_tmul, sign_sign_apply, sign_d_apply, neg_tmul, h, tmul_add]
    abel
  | add x y hx hy => simp only [map_add, hx, hy]; abel

/-- The middle action of a variable on a tensor product, in two ways. -/
theorem tensorLeftEnd_xr_eq (i : Fin n) :
    (⟨_, tensorLeftEnd_mem_biCentralizer (xr_mem_biCentralizer R i)⟩ :
        (R.tensor K).biCentralizer) =
      ⟨_, tensorRightEnd_mem_biCentralizer (xl_mem_biCentralizer K i)⟩ :=
  Subtype.ext (tensor_ext R K fun m m' => xr_tmul R K i m m')

/-- The right actions of all the variables on the tensor product carry cycles to boundaries, if
every variable is reached from the block, the right actions of the variables of the block on the
second factor are homotopic and the other variables act alike on both sides of it. -/
theorem hochschildEnd_xr_mem_blockBoundaries (T : TwistedAction R σ)
    (hblock : ∀ i j : Fin n, i.val < r → j.val < r → IsNullHtpy K K 2 0 (K.xr i - K.xr j))
    (hout : ∀ j : Fin n, r ≤ j.val → K.xl j = K.xr j)
    (hreach : ∀ j : Fin n, ∃ (t : ℕ) (i : Fin n), i.val < r ∧ (σ ^ t) i = j) (j : Fin n)
    {z : (R.tensor K).HochschildTotal (outsideBlock n r)}
    (hz : z ∈ totalBlockCycles (R.tensor K) r) :
    (R.tensor K).hochschildEnd (outsideBlock n r) ⟨(R.tensor K).xr j, xr_mem_biCentralizer _ j⟩ z ∈
      blockBoundaries (R.tensor K) r := by
  let M := R.tensor K
  let X : Fin n → M.HochschildTotal (outsideBlock n r) := fun i =>
    M.hochschildEnd (outsideBlock n r) ⟨M.xl i, xl_mem_biCentralizer M i⟩ z
  let Y : Fin n → M.HochschildTotal (outsideBlock n r) := fun i =>
    M.hochschildEnd (outsideBlock n r) ⟨M.xr i, xr_mem_biCentralizer M i⟩ z
  have hθ : ∀ i, X i = Y i := fun i => sub_eq_zero.mp (by
    change M.hochschildEnd (outsideBlock n r) _ z - M.hochschildEnd (outsideBlock n r) _ z = 0
    rw [← LinearMap.sub_apply, ← map_sub]
    change M.hochschildEnd (outsideBlock n r) ⟨M.theta i, M.theta_mem_biCentralizer i⟩ z = 0
    rcases Nat.lt_or_ge i.val r with hi | hi
    · exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hz.1 i) hi)
    · rw [M.hochschildEnd_theta _ (by simp [outsideBlock, hi]), LinearMap.zero_apply])
  have hbase : ∀ i : Fin n, i.val < r → Y i ∈ blockBoundaries M r := fun i hi => by
    have h0 : Y ⟨0, i.pos⟩ ∈ blockBoundaries M r := by
      rw [← hθ]
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨0, i.pos⟩
        (Submodule.mem_iSup_of_mem rfl ⟨z, hz.1, rfl⟩))
    have hg : K.xr i - K.xr ⟨0, i.pos⟩ ∈ K.biCentralizer :=
      sub_mem (xr_mem_biCentralizer K i) (xr_mem_biCentralizer K _)
    have h := tensorRightEnd_mem_blockBoundaries (R := R) hg
      (hblock i ⟨0, i.pos⟩ hi (by change 0 < r; omega)) hz
    rw [show (⟨_, tensorRightEnd_mem_biCentralizer (R := R) hg⟩ : M.biCentralizer) =
        ⟨M.xr i, xr_mem_biCentralizer M i⟩ -
          ⟨M.xr ⟨0, i.pos⟩, xr_mem_biCentralizer M _⟩ from
        Subtype.ext (tensor_ext R K fun m m' => tmul_sub R K _ _ _), map_sub,
      LinearMap.sub_apply] at h
    have h' := add_mem h h0
    rwa [sub_add_cancel] at h'
  suffices h : ∀ (t : ℕ) (i : Fin n), i.val < r → Y ((σ ^ t) i) ∈ blockBoundaries M r by
    obtain ⟨t, i, hi, rfl⟩ := hreach j
    exact h t i hi
  intro t
  induction t with
  | zero => exact hbase
  | succ t ih =>
    intro i hi
    rcases Nat.lt_or_ge ((σ ^ (t + 1)) i).val r with hlt | hge
    · exact hbase _ hlt
    · rw [pow_succ', Equiv.Perm.mul_apply] at hge ⊢
      have h := xl_sub_middle_mem_blockBoundaries (K := K) T ((σ ^ t) i) hz
      rw [tensorLeftEnd_xr_eq, show (⟨_, tensorRightEnd_mem_biCentralizer (R := R)
            (xl_mem_biCentralizer K (σ ((σ ^ t) i)))⟩ : M.biCentralizer) =
          ⟨M.xr (σ ((σ ^ t) i)), xr_mem_biCentralizer M _⟩ from
        Subtype.ext (tensor_ext R K fun m m' => by
          change tmul R K m (K.xl _ m') = tmul R K m (K.xr _ m')
          rw [hout _ hge])] at h
      change X ((σ ^ t) i) - Y (σ ((σ ^ t) i)) ∈ blockBoundaries M r at h
      rw [hθ] at h
      have h' := sub_mem (ih i hi) h
      rwa [sub_sub_cancel] at h'

end Tensor

end FoamCat
