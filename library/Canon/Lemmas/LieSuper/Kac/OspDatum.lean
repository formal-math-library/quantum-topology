/-
Chevalley generators of the orthosymplectic Lie superalgebras.
-/
import Canon.Lemmas.LieSuper.Kac.OspEnds
import Canon.Lemmas.LieSuper.Kac.OspModelFrame
import Canon.Lemmas.LieSuper.Kac.SpecialLinearDatum

/-!
# Chevalley generators of the orthosymplectic Lie superalgebras

Over a field of characteristic zero that contains a square root `I` of `-1`, the Lie
superalgebras `osp(2m + 1 | 2n)`, `osp(2 | 2n)` and `osp(2m | 2n)`, `m ≥ 2`, with `n ≥ 1`, have
Chevalley generators whose matrix is, up to a rescaling of the rows, the Gram matrix of the
distinguished system of simple roots, and whose only odd generator is the one of the odd simple
root.

The generators are those of a hyperbolic frame of the standard form (the odd basis vectors and
the isotropic combinations `e_(2j) ± I e_(2j+1)` of the even ones) and of the end of its chain:
see `Canon.Lemmas.LieSuper.Kac.OspEnds`.

## Main statements

* `LieSuperalgebraB.IsOsp.exists_cartanDatum_odd`: `osp(2m + 1 | 2n)` and `gramB`.
* `LieSuperalgebraB.IsOsp.exists_cartanDatum_two`: `osp(2 | 2n)` and `gramC`.
* `LieSuperalgebraB.IsOsp.exists_cartanDatum_even`: `osp(2m | 2n)`, `m ≥ 2`, and `gramD`.
-/

open Matrix

namespace LieSuper

open LieSuperalgebraB

variable {K : Type*} [Field K]

namespace HypFrame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ZMod 2} {G : Matrix ι ι K}

/-- The generators of a chain with an end lie in a subspace that contains the operators `u ∧ v`
of the homogeneous vectors, if those of the end do. -/
theorem End.gen_mem {r : ℕ} {Fr : HypFrame ε G r} (En : Fr.End) {S : Submodule K (Matrix ι ι K)}
    (hS : ∀ (i j : ZMod 2) (u v : ι → K), u ∈ homVec ε i → v ∈ homVec ε j →
      wedge G i j u v ∈ S)
    (he : En.e ∈ S) (hf : En.f ∈ S) (l : ℕ) : En.genE l ∈ S ∧ En.genF l ∈ S := by
  unfold End.genE End.genF
  split_ifs
  · exact ⟨hS _ _ _ _ (Fr.P_mem _) (Fr.Q_mem _), hS _ _ _ _ (Fr.P_mem _) (Fr.Q_mem _)⟩
  · exact ⟨he, hf⟩

variable (hG : IsSuperForm ε G) (S : Submodule K (Matrix ι ι K))
  (hcl : ∀ x ∈ S, ∀ y ∈ S, superCommutator (parityPart (R := K) ε) x y ∈ S)
  (hgr : S ≤ (S ⊓ parityPart ε 0) ⊔ (S ⊓ parityPart ε 1))
  (hS : ∀ (i j : ZMod 2) (u v : ι → K), u ∈ homVec ε i → v ∈ homVec ε j →
    wedge G i j u v ∈ S)

include hG hS

/-- Chevalley generators with the Gram matrix of `osp(2m + 1 | 2n)`, from a frame with `n` odd
pairs followed by `m` even pairs and a unit vector whose operators span. -/
theorem exists_cartanDatum_gramB {m n : ℕ} (Fr : HypFrame ε G (n + m)) {O : ι → K}
    (hO : Fr.IsUnitVec O) (hn : 1 ≤ n) (hpar : ∀ l, Fr.par l = if l < n then 1 else 0)
    (hspan : ∀ N : Submodule K (Matrix ι ι K),
      (∀ ix iy x y, x ∈ Fr.vecs ix ∪ {x | x = O ∧ ix = 0} →
        y ∈ Fr.vecs iy ∪ {y | y = O ∧ iy = 0} → wedge G ix iy x y ∈ N) → S ≤ N) :
    ∃ d : (ofSubmodule (parityPart (R := K) ε) S hcl hgr).CartanDatum (Fin (n + m)),
      d.HasGram (gramB K m n) (parityAt (n + m) (n - 1)) := by
  have hr : 0 < n + m := by omega
  obtain ⟨d, hA, hp⟩ := (Fr.endB hG hr hO).exists_cartanDatum hG S hcl hgr
    (fun l _ => (Fr.endB hG hr hO).gen_mem hS (hS _ _ _ _ (Fr.P_mem _) hO.mem)
      (hS _ _ _ _ (Fr.Q_mem _) hO.mem) l)
    (Fr.endB_eq_zero_of_genT hG hr hO) (Fr.endB_eq_zero_of_genA hG hr hO)
    (fun N h1 h2 h3 h4 => hspan N fun ix iy x y hx hy =>
      Fr.endB_wedge_mem hG hr hO ⟨h1, h2, h3, h4⟩ hx hy)
  refine ⟨d, ?_, fun i => if i.val + 1 < n + m then Fr.sg i else -Fr.sg i, fun i => ?_,
    fun i j => ?_⟩
  · rw [hp]
    funext i
    exact Fr.endB_genP hG hr hO hn hpar i
  · dsimp only
    split_ifs
    · exact Fr.sg_ne_zero _
    · exact neg_ne_zero.2 (Fr.sg_ne_zero _)
  · rw [hA]
    exact Fr.endB_cartan_eq_gramB hG hr hO hpar i j

/-- Chevalley generators with the Gram matrix of `osp(2 | 2n)`, from a frame with one even pair
followed by `n` odd pairs whose operators span. -/
theorem exists_cartanDatum_gramC (h2 : (2 : K) ≠ 0) {n : ℕ} (Fr : HypFrame ε G (n + 1))
    (hn : 1 ≤ n) (hpar : ∀ l, Fr.par l = if l < 1 then 0 else 1)
    (hspan : ∀ N : Submodule K (Matrix ι ι K),
      (∀ ix iy x y, x ∈ Fr.vecs ix → y ∈ Fr.vecs iy → wedge G ix iy x y ∈ N) → S ≤ N) :
    ∃ d : (ofSubmodule (parityPart (R := K) ε) S hcl hgr).CartanDatum (Fin (n + 1)),
      d.HasGram (gramC K n) (parityAt (n + 1) 0) := by
  have hr : 0 < n + 1 := Nat.succ_pos n
  have hlast : Fr.par (n + 1 - 1) = 1 := by
    rw [hpar, if_neg (by omega)]
  obtain ⟨d, hA, hp⟩ := (Fr.endC hG hr hlast).exists_cartanDatum hG S hcl hgr
    (fun l _ => (Fr.endC hG hr hlast).gen_mem hS (hS _ _ _ _ (Fr.P_mem _) (Fr.P_mem _))
      (hS _ _ _ _ (Fr.Q_mem _) (Fr.Q_mem _)) l)
    (Fr.endC_eq_zero_of_genT hG hr hlast h2) (Fr.endC_eq_zero_of_genA hG hr hlast h2)
    (fun N h1 h2' h3 h4 => hspan N fun ix iy x y hx hy =>
      Fr.endC_wedge_mem hG hr hlast h2 ⟨h1, h2', h3, h4⟩ hx hy)
  refine ⟨d, ?_, fun i => if i.val + 1 < n + 1 then Fr.sg i else 2, fun i => ?_,
    fun i j => ?_⟩
  · rw [hp]
    funext i
    exact Fr.endC_genP hG hn hpar hlast i
  · dsimp only
    split_ifs
    · exact Fr.sg_ne_zero _
    · exact h2
  · rw [hA]
    exact Fr.endC_cartan_eq_gramC hG hn hpar hlast i j

/-- Chevalley generators with the Gram matrix of `osp(2m | 2n)`, `m ≥ 2`, from a frame with `n`
odd pairs followed by `m` even pairs whose operators span. -/
theorem exists_cartanDatum_gramD (h2 : (2 : K) ≠ 0) {m n : ℕ} (Fr : HypFrame ε G (n + m))
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hpar : ∀ l, Fr.par l = if l < n then 1 else 0)
    (hspan : ∀ N : Submodule K (Matrix ι ι K),
      (∀ ix iy x y, x ∈ Fr.vecs ix → y ∈ Fr.vecs iy → wedge G ix iy x y ∈ N) → S ≤ N) :
    ∃ d : (ofSubmodule (parityPart (R := K) ε) S hcl hgr).CartanDatum (Fin (n + m)),
      d.HasGram (gramD K m n) (parityAt (n + m) (n - 1)) := by
  have hr : 2 ≤ n + m := le_trans hm (Nat.le_add_left m n)
  have hpar1 : Fr.par (n + m - 1) = 0 := by
    rw [hpar, if_neg (by omega)]
  have hpar2 : Fr.par (n + m - 2) = 0 := by
    rw [hpar, if_neg (by omega)]
  obtain ⟨d, hA, hp⟩ := (Fr.endD hG hr hpar1 hpar2).exists_cartanDatum hG S hcl hgr
    (fun l _ => (Fr.endD hG hr hpar1 hpar2).gen_mem hS
      (hS _ _ _ _ (Fr.P_mem _) (Fr.P_mem _)) (hS _ _ _ _ (Fr.Q_mem _) (Fr.Q_mem _)) l)
    (Fr.endD_eq_zero_of_genT hG hr hpar1 hpar2 h2)
    (Fr.endD_eq_zero_of_genA hG hr hpar1 hpar2 h2)
    (fun N h1 h2' h3 h4 => hspan N fun ix iy x y hx hy =>
      Fr.endD_wedge_mem hG hr hpar1 hpar2 h2 ⟨h1, h2', h3, h4⟩ hx hy)
  refine ⟨d, ?_, fun i => if i.val + 1 < n + m then Fr.sg i else -1, fun i => ?_,
    fun i j => ?_⟩
  · rw [hp]
    funext i
    exact Fr.endD_genP hG hm hn hpar hpar1 hpar2 i
  · dsimp only
    split_ifs
    · exact Fr.sg_ne_zero _
    · exact neg_ne_zero.2 one_ne_zero
  · rw [hA]
    exact Fr.endD_cartan_eq_gramD hG hm hpar hpar1 hpar2 i j

end HypFrame

variable [CharZero K] {I : K}

/-- Chevalley generators of the matrix model of `osp(2m + 1 | 2n)`. -/
theorem exists_cartanDatum_ospSubmodule_odd (hI : I * I = -1) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ d : (ofSubmodule (parityPart (R := K) (blockParity (Fin (2 * m + 1)) (Fin n ⊕ Fin n)))
        (ospSubmodule K (2 * m + 1) n) (ospSubmodule_closed K (2 * m + 1) n)
        (ospSubmodule_graded K (2 * m + 1) n)).CartanDatum (Fin (n + m)),
      d.HasGram (gramB K m n) (parityAt (n + m) (n - 1)) :=
  HypFrame.exists_cartanDatum_gramB (isSuperForm_ospForm K (2 * m + 1) n) _ _ _
    (fun _ _ _ _ hu hv => wedge_mem_ospSubmodule hu hv)
    (ospFrame I (2 * m + 1) m n hI (Nat.le_succ _))
    ⟨ospLast_mem, formPair_ospLast_ospLast_of_lt (Nat.lt_succ_self _),
      formPair_ospFrame_P_ospLast hI (Nat.le_succ _),
      formPair_ospFrame_Q_ospLast hI (Nat.le_succ _)⟩
    hn (fun _ => rfl) fun _ h => ospSubmodule_le_of_ospFrame_unit hI (Nat.le_succ _) rfl h

/-- Chevalley generators of the matrix model of `osp(2 | 2n)`. -/
theorem exists_cartanDatum_ospSubmodule_two (hI : I * I = -1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ d : (ofSubmodule (parityPart (R := K) (blockParity (Fin 2) (Fin n ⊕ Fin n)))
        (ospSubmodule K 2 n) (ospSubmodule_closed K 2 n)
        (ospSubmodule_graded K 2 n)).CartanDatum (Fin (n + 1)),
      d.HasGram (gramC K n) (parityAt (n + 1) 0) :=
  HypFrame.exists_cartanDatum_gramC (isSuperForm_ospForm K 2 n) _ _ _
    (fun _ _ _ _ hu hv => wedge_mem_ospSubmodule hu hv) two_ne_zero
    (ospFrameEvenFirst I 2 1 n hI le_rfl) hn (fun _ => rfl)
    fun _ h => ospSubmodule_le_of_ospFrameEvenFirst (M := 2) (m := 1) hI le_rfl rfl h

/-- Chevalley generators of the matrix model of `osp(2m | 2n)`, `m ≥ 2`. -/
theorem exists_cartanDatum_ospSubmodule_even (hI : I * I = -1) {m n : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) :
    ∃ d : (ofSubmodule (parityPart (R := K) (blockParity (Fin (2 * m)) (Fin n ⊕ Fin n)))
        (ospSubmodule K (2 * m) n) (ospSubmodule_closed K (2 * m) n)
        (ospSubmodule_graded K (2 * m) n)).CartanDatum (Fin (n + m)),
      d.HasGram (gramD K m n) (parityAt (n + m) (n - 1)) :=
  HypFrame.exists_cartanDatum_gramD (isSuperForm_ospForm K (2 * m) n) _ _ _
    (fun _ _ _ _ hu hv => wedge_mem_ospSubmodule hu hv) two_ne_zero
    (ospFrame I (2 * m) m n hI le_rfl) hm hn (fun _ => rfl)
    fun _ h => ospSubmodule_le_of_ospFrame hI le_rfl rfl h

end LieSuper

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L}

/-- Chevalley generators with a given Gram matrix are carried along an isomorphism. -/
theorem CartanDatum.HasGram.exists_of_isIsomorphic {L' : Type*} [AddCommGroup L'] [Module K L']
    {g' : LieSuperalgebraB K L'} {ι : Type*} [Fintype ι] [DecidableEq ι] {d : g.CartanDatum ι}
    {G : Matrix ι ι K} {p : ι → ZMod 2} (hd : d.HasGram G p) (h : g.IsIsomorphic g') :
    ∃ d' : g'.CartanDatum ι, d'.HasGram G p := by
  obtain ⟨d', hA, hp⟩ := d.exists_of_isIsomorphic h
  obtain ⟨hp₀, c, hc, hA₀⟩ := hd
  exact ⟨d', hp.trans hp₀, c, hc, fun i j => by rw [hA, hA₀]⟩

variable [CharZero K] {I : K}

/-- **Chevalley generators of `osp(2m + 1 | 2n)`**, `n ≥ 1`: their matrix is, up to a rescaling
of the rows, the Gram matrix of the simple roots `δ_1 - δ_2, …, δ_n - ε_1, …, ε_(m-1) - ε_m, ε_m`,
and the generator of `δ_n - ε_1` (of `δ_n` for `m = 0`) is the odd one.  The field contains a
square root `I` of `-1`. -/
theorem IsOsp.exists_cartanDatum_odd (hI : I * I = -1) {m n : ℕ} (hn : 1 ≤ n)
    (hg : g.IsOsp (2 * m + 1) (2 * n)) :
    ∃ d : g.CartanDatum (Fin (n + m)), d.HasGram (gramB K m n) (parityAt (n + m) (n - 1)) := by
  obtain ⟨d₀, hd₀⟩ := LieSuper.exists_cartanDatum_ospSubmodule_odd hI m hn
  exact hd₀.exists_of_isIsomorphic
    ((ofSubmodule_isSubquotientOf _ _ _ _).isIsomorphic ((isOsp_two_mul_iff g _ n).1 hg))

/-- **Chevalley generators of `osp(2 | 2n)`**, `n ≥ 1`: their matrix is, up to a rescaling of
the rows, the Gram matrix of the simple roots `ε - δ_1, δ_1 - δ_2, …, δ_(n-1) - δ_n, 2 δ_n`, and
the generator of `ε - δ_1` is the odd one.  The field contains a square root `I` of `-1`. -/
theorem IsOsp.exists_cartanDatum_two (hI : I * I = -1) {n : ℕ} (hn : 1 ≤ n)
    (hg : g.IsOsp 2 (2 * n)) :
    ∃ d : g.CartanDatum (Fin (n + 1)), d.HasGram (gramC K n) (parityAt (n + 1) 0) := by
  obtain ⟨d₀, hd₀⟩ := LieSuper.exists_cartanDatum_ospSubmodule_two hI hn
  exact hd₀.exists_of_isIsomorphic
    ((ofSubmodule_isSubquotientOf _ _ _ _).isIsomorphic ((isOsp_two_mul_iff g _ n).1 hg))

/-- **Chevalley generators of `osp(2m | 2n)`**, `m ≥ 2`, `n ≥ 1`: their matrix is, up to a
rescaling of the rows, the Gram matrix of the simple roots `δ_1 - δ_2, …, δ_n - ε_1, …,
ε_(m-1) - ε_m, ε_(m-1) + ε_m`, and the generator of `δ_n - ε_1` is the odd one.  The field
contains a square root `I` of `-1`. -/
theorem IsOsp.exists_cartanDatum_even (hI : I * I = -1) {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hg : g.IsOsp (2 * m) (2 * n)) :
    ∃ d : g.CartanDatum (Fin (n + m)), d.HasGram (gramD K m n) (parityAt (n + m) (n - 1)) := by
  obtain ⟨d₀, hd₀⟩ := LieSuper.exists_cartanDatum_ospSubmodule_even hI hm hn
  exact hd₀.exists_of_isIsomorphic
    ((ofSubmodule_isSubquotientOf _ _ _ _).isIsomorphic ((isOsp_two_mul_iff g _ n).1 hg))

end LieSuperalgebraB
