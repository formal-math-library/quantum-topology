import Canon.Lemmas.Links.Proofs.Hecke.WordTensor
import Canon.Lemmas.QuantumSchurWeyl.BlockSymmetric

/-!
# Tensors that are symmetric in blocks

The factors of a tensor power are coloured, and a tensor is `q`-symmetric in the blocks of
neighbouring factors of one colour if the exchange of two neighbours in a block multiplies it by
`q`. These tensors form the subspace `Published.Hecke.blockSymmetric` of the tensor power. In the
basis of words it is the subspace `QuantumSchurWeyl.blockSymmetric`, where the colours are letters.

## Main results

* `Published.Links.BlockSymmetric.map_blockSymmetric`: the two subspaces agree.
* `Published.Links.BlockSymmetric.exists_blockSymmetric`: letters are enough as colours.
-/

namespace Published.Links.BlockSymmetric

open HeckeAlgebraB HeckeAlgebraB.TensorRep WordTensor
open QuantumSchurWeyl (toWords wordEquiv)

variable {K : Type*} [Field K] {N n : ℕ} (q : Kˣ)

/-- A tensor is symmetric in the blocks of a colouring `c` exactly when, in the basis of words, the
exchanges of two neighbouring positions of one colour multiply it by `q`. -/
theorem mem_map_iff {κ : Type*} (c : Fin n → κ) (y : (Fin n → Fin N) →₀ K) :
    y ∈ (Hecke.blockSymmetric q N c).map (wordEquiv K N n).toLinearMap ↔
      ∀ i : Fin (n - 1), c (posL i) = c (posR i) →
        QuantumSchurWeyl.exchange (q : K) (posL i) (posR i) y = (q : K) • y := by
  obtain ⟨x, rfl⟩ := (wordEquiv K N n).surjective y
  have h (i : Fin (n - 1)) : QuantumSchurWeyl.exchange (q : K) (posL i) (posR i)
      (wordEquiv K N n x) = (q : K) • wordEquiv K N n x ↔
        Hecke.tensorRep q N n (T _ _ i) x = (q : K) • x := by
    rw [← toWords_tensorRep_T, toWords, LinearEquiv.conjAlgEquiv_apply]
    simp [← map_smul]
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Hecke.blockSymmetric]
  simp only [h, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  rfl

/-- A vector is in `QuantumSchurWeyl.blockSymmetric` exactly when the exchanges of two neighbouring
positions of one colour multiply it by `q`. -/
theorem mem_blockSymmetric_iff (r : Fin n → Fin N) (y : (Fin n → Fin N) →₀ K) :
    y ∈ QuantumSchurWeyl.blockSymmetric (q : K) r ↔
      ∀ i : Fin (n - 1), r (posL i) = r (posR i) →
        QuantumSchurWeyl.exchange (q : K) (posL i) (posR i) y = (q : K) • y := by
  refine QuantumSchurWeyl.mem_blockSymmetric.trans
    ⟨fun h i hi => h _ _ rfl hi, fun h u v huv hr => ?_⟩
  have hv : posR ⟨u, by omega⟩ = v := Fin.ext huv.symm
  exact hv ▸ h ⟨u, by omega⟩ (hv.symm ▸ hr)

/-- **The two subspaces agree.** For every invertible `q` and every colouring `r` of the factors by
letters, the tensors in `Published.Hecke.blockSymmetric` are, in the basis of words, the vectors in
`QuantumSchurWeyl.blockSymmetric`. -/
theorem map_blockSymmetric (r : Fin n → Fin N) :
    (Hecke.blockSymmetric q N r).map (wordEquiv K N n).toLinearMap =
      QuantumSchurWeyl.blockSymmetric (q : K) r :=
  Submodule.ext fun y => (mem_map_iff q r y).trans (mem_blockSymmetric_iff q r y).symm

/-- There is a colouring by two colours with the same blocks as a given colouring `c`. -/
theorem exists_bool_colouring {κ : Type*} (c : Fin n → κ) :
    ∃ b : Fin n → Bool, ∀ i : Fin (n - 1), b (posL i) = b (posR i) ↔ c (posL i) = c (posR i) := by
  classical
  let b : ℕ → Bool := Nat.rec false fun k b =>
    if ∃ h : k + 1 < n, c ⟨k, by omega⟩ = c ⟨k + 1, h⟩ then b else !b
  refine ⟨fun j => b j, fun i => ?_⟩
  have hb : b (posR i) = if c (posL i) = c (posR i) then b i else !b i :=
    if_congr ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩ rfl rfl
  simp only [hb, posL]
  split_ifs with h <;> simp [h]

/-- If there are letters, then for every colouring `c` of the factors, by any colours, the subspace
`Published.Hecke.blockSymmetric` is `QuantumSchurWeyl.blockSymmetric` for some colouring by
letters. -/
theorem exists_blockSymmetric [Nonempty (Fin N)] {κ : Type*} (c : Fin n → κ) :
    ∃ r : Fin n → Fin N,
      (Hecke.blockSymmetric q N c).map (wordEquiv K N n).toLinearMap =
        QuantumSchurWeyl.blockSymmetric (q : K) r := by
  simp only [Submodule.ext_iff, mem_map_iff, mem_blockSymmetric_iff]
  obtain hN | hN := subsingleton_or_nontrivial (Fin N)
  · have h (u v : Fin n) (y : (Fin n → Fin N) →₀ K) :
        QuantumSchurWeyl.exchange (q : K) u v y = (q : K) • y :=
      LinearMap.congr_fun (g := (q : K) • LinearMap.id) (hom_ext_bas fun f =>
        QuantumSchurWeyl.exchange_bas_of_eq q.ne_zero (Subsingleton.elim _ _)) y
    exact ⟨fun _ => Classical.arbitrary _, fun y => by simp [h]⟩
  · obtain ⟨b, hb⟩ := exists_bool_colouring c
    obtain ⟨x, x', hx⟩ := exists_pair_ne (Fin N)
    have hg : Function.Injective fun b : Bool => cond b x' x := Bool.injective_iff.2 hx
    exact ⟨fun j => cond (b j) x' x, fun y => forall_congr' fun i =>
      imp_congr_left ((hb i).symm.trans hg.eq_iff.symm)⟩

end Published.Links.BlockSymmetric
