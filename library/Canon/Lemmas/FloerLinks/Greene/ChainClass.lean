/-
The class of a chain that spans the lattice orthogonal to a vector.
-/
import Canon.Lemmas.Greene.Gerstein
import Canon.Lemmas.Greene.ChangemakerLattice
import Canon.Lemmas.Greene.HomologyClass
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The class of a spanning chain

A chain `w` of norms `l` that spans `perp σ` has the weighted sum `X = ∑ num (l.take j) • w j`,
which pairs with `v` to `p` times the last coefficient of `v`, where `p = num l`.  By the proof of
Gerstein's theorem an isometry of linear lattices permutes the cut points of a string without
moving the two extreme levels of the sums of excesses, except to exchange them, so the last
coefficient in one spanning chain is, up to sign and up to the pairing with a lattice vector, the
last or the first coefficient in any other.  Hence the classes `k` of two spanning chains agree
modulo `p` up to sign and up to the factor `q = den m`, which is the passage to the inverse.

## Main results

* `FloerLinks.Greene.exists_jump_last_eq`: the last coefficient under an isometry.
* `FloerLinks.Greene.dvd_weightedVertexSum_sub`: `X ≡ k σ` modulo `p`.
* `FloerLinks.Greene.homologyClass_congr_of_chains`: the classes of two spanning chains.
-/

namespace FloerLinks.Greene

open Finset Matrix _root_.Greene _root_.Greene.LinearLatticeData

variable {l m : List ℤ}

/-- The numerator of a suffix is, modulo the numerator of the string, the denominator times the
numerator of the prefix. -/
theorem num_drop_succ (l : List ℤ) {j : ℕ} (hj : j < l.length) :
    num (l.drop (j + 1)) = den l * num (l.take j) - den (l.take j) * num l := by
  have e : l = l.take j ++ l[j] :: l.drop (j + 1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  generalize l.take j = t, l[j] = a, l.drop (j + 1) = d at e ⊢
  subst e
  rw [num_append, den_append, den_cons]
  simp only [num, den]
  linear_combination (-contMat d 0 0) * contMat_det t

/-- The jump at a cut point as a linear map. -/
def jumpMap (l : List ℤ) (a : Fin (l.length + 1)) : (ofString l).lattice →ₗ[ℤ] ℤ where
  toFun x := jump x a
  map_add' x y := by simp only [jump, Submodule.coe_add, Pi.add_apply]; ring
  map_smul' c x := by
    simp only [jump, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The value of the jump map. -/
@[simp] theorem jumpMap_apply (a : Fin (l.length + 1)) (x : (ofString l).lattice) :
    jumpMap l a x = jump x a := rfl

/-- A vertex is the difference of two neighbouring prefix vectors. -/
theorem vertex_eq_prefixVec_sub (l : List ℤ) (i : Fin l.length) :
    vertex l i = prefixVec l i.succ - prefixVec l i.castSucc := by
  rw [vertex, vec_eq_prefixVec_sub]
  rfl

/-- Two jumps at cut points of one level differ by the pairing with the vector between them. -/
theorem jump_sub_jump_eq_form {c d : Fin (l.length + 1)} (h : excessSum l c = excessSum l d)
    (y : (ofString l).lattice) :
    jump y c - jump y d = (ofString l).form (prefixVec l c - prefixVec l d) y := by
  wlog hdc : d ≤ c generalizing c d with key
  · have := key h.symm (le_of_not_ge hdc)
    rw [← neg_sub (prefixVec l d), LinearMap.map_neg₂, ← this]
    ring
  rcases hdc.eq_or_lt with rfl | hlt
  · simp
  have hexc : ∑ i ∈ Ico ((d : ℕ) + 1) ((c : ℕ) + 1), ((ofString l).excess i : ℤ) = 0 := by
    have hcd : (d : ℕ) ≤ c := hdc
    have e := h
    rw [excessSum, excessSum,
      ← sum_Ico_consecutive _ (show 1 ≤ (d : ℕ) + 1 by omega)
        (show (d : ℕ) + 1 ≤ (c : ℕ) + 1 by omega)] at e
    linarith
  have hz := (sum_eq_zero_iff_of_nonneg fun i _ => Int.natCast_nonneg _).1 hexc
  suffices jumpMap l c - jumpMap l d = (ofString l).form (prefixVec l c - prefixVec l d) from
    LinearMap.congr_fun this y
  refine (vertexBasis l).ext fun i => ?_
  have hlt' : (d : ℕ) < c := hlt
  have hi := i.isLt
  rw [vertexBasis_apply, LinearMap.sub_apply, jumpMap_apply, jumpMap_apply,
    vertex_eq_prefixVec_sub, jump_prefixVec_sub, jump_prefixVec_sub, ← vertex_eq_prefixVec_sub,
    prefixVec_sub_eq_vec hlt, vertex, IsInterval.form_vec, sum_eq_zero, zero_add]
  · simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  · intro k hk
    refine hz k ?_
    simp only [mem_Ico] at hk ⊢
    omega

/-- **The last coefficient under an isometry.** An isometry of linear lattices turns the last
coefficient, up to sign and up to the pairing with a lattice vector, into the jump at one of the
two ends. -/
theorem exists_jump_last_eq (hlen : l.length = m.length)
    (f : (ofString l).lattice ≃ₗ[ℤ] (ofString m).lattice)
    (hf : ∀ x y, (ofString m).form (f x) (f y) = (ofString l).form x y) :
    ∃ (s : ℤ) (e : Fin (m.length + 1)) (u : (ofString m).lattice),
      (s = 1 ∨ s = -1) ∧ (e = 0 ∨ e = Fin.last _) ∧
      ∀ z, jump z (Fin.last _) = s * jump (f z) e + (ofString m).form u (f z) := by
  obtain ⟨π, s, hs, hπ, he⟩ := exists_perm_of_isometry hlen f hf
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  -- the distances between the levels are kept
  have hdist : ∀ a b, |excessSum m (π b) - excessSum m (π a)| =
      |excessSum l b - excessSum l a| := fun a b => by
    rcases eq_or_ne a b with rfl | hne
    · simp
    have h1 := hf (prefixVec l b - prefixVec l a) (prefixVec l b - prefixVec l a)
    rw [he, LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hss, one_mul,
      form_prefixVec_sub hne, form_prefixVec_sub fun e => hne (hπ.1 e)] at h1
    linarith
  have hbd : ∀ (k : List ℤ) (c : Fin (k.length + 1)),
      0 ≤ excessSum k c ∧ excessSum k c ≤ excessSum k (Fin.last _) := fun k c =>
    ⟨excessSum_zero k ▸ monotone_excessSum k (Fin.zero_le c),
      monotone_excessSum k (Fin.le_last c)⟩
  -- so the last level of the first goes to an extreme level of the second
  obtain ⟨a₀, ha₀⟩ := hπ.2 0
  obtain ⟨a₁, ha₁⟩ := hπ.2 (Fin.last _)
  have htop := hdist a₀ a₁
  have hends := hdist 0 (Fin.last _)
  rw [ha₀, ha₁, excessSum_zero, sub_zero, abs_of_nonneg (hbd m _).1] at htop
  rw [excessSum_zero, sub_zero, abs_of_nonneg (hbd l _).1] at hends
  have hend : excessSum m (π (Fin.last _)) = excessSum m 0 ∨
      excessSum m (π (Fin.last _)) = excessSum m (Fin.last _) := by
    rw [excessSum_zero]
    have := hbd m (π 0)
    have := hbd m (π (Fin.last _))
    have := hbd l a₀
    have := hbd l a₁
    rcases abs_choice (excessSum l a₁ - excessSum l a₀) with e | e <;> rw [e] at htop <;>
    rcases abs_choice (excessSum m (π (Fin.last _)) - excessSum m (π 0)) with e' | e' <;>
      rw [e'] at hends <;> omega
  obtain ⟨e, he01, hee⟩ : ∃ e : Fin (m.length + 1), (e = 0 ∨ e = Fin.last _) ∧
      excessSum m (π (Fin.last _)) = excessSum m e :=
    hend.elim (fun h => ⟨_, Or.inl rfl, h⟩) fun h => ⟨_, Or.inr rfl, h⟩
  refine ⟨s, e, s • (prefixVec m (π (Fin.last _)) - prefixVec m e), hs, he01, fun z => ?_⟩
  have key : jumpMap l (Fin.last _) =
      s • (jumpMap m (π (Fin.last _))).comp f.toLinearMap := by
    refine (vertexBasis l).ext fun i => ?_
    rw [vertexBasis_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      vertex_eq_prefixVec_sub, he, map_smul, smul_smul, hss, one_smul, jumpMap_apply,
      jumpMap_apply, jump_prefixVec_sub, jump_prefixVec_sub]
    simp only [hπ.1.eq_iff]
  have hz := LinearMap.congr_fun key z
  simp only [jumpMap_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    smul_eq_mul] at hz
  rw [LinearMap.map_smul₂, smul_eq_mul, ← jump_sub_jump_eq_form hee, hz]
  ring

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- The weighted sum of a spanning chain lies in the lattice. -/
theorem weightedVertexSum_mem (ν : Fin l.length → ℤ) (w : Fin l.length → perp σ) :
    weightedVertexSum ν (fun i => (w i : Fin (n + 1) → ℤ)) ∈ perp σ :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (w i).2

/-- The weighted sum pairs with a vector to the numerator times its last coefficient. -/
theorem weightedVertexSum_dotProduct_eq_jump (w : Fin l.length → perp σ)
    (hspan : Submodule.span ℤ (Set.range w) = ⊤)
    (hw : ∀ i j, perpForm σ (w i) (w j) = chainMatrix l i j)
    (e : perp σ ≃ₗ[ℤ] (ofString l).lattice) (he : ∀ i, e (w i) = vertex l i) (v : perp σ) :
    weightedVertexSum l.get (fun i => (w i : Fin (n + 1) → ℤ)) ⬝ᵥ (v : Fin (n + 1) → ℤ) =
      num l * jump (e v) (Fin.last _) := by
  suffices perpForm σ ⟨_, weightedVertexSum_mem l.get w⟩ =
      num l • (jumpMap l (Fin.last _)).comp e.toLinearMap from LinearMap.congr_fun this v
  refine LinearMap.ext_on hspan ?_
  rintro _ ⟨i, rfl⟩
  rw [perpForm_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, he,
    vertex_eq_prefixVec_sub, jumpMap_apply, jump_prefixVec_sub, smul_eq_mul]
  refine (weightedVertexSum_dotProduct l.get _
    (fun a b => by rw [← perpForm_apply, hw]; rfl) i).trans ?_
  have hi := i.isLt
  simp only [List.ofFn_get, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  split_ifs <;> omega

/-- The first coefficient is read off from the sum weighted by the numerators of the suffixes,
whose entries are the denominator times those of the weighted sum, modulo the numerator. -/
theorem exists_dotProduct_eq_jump_zero (w : Fin l.length → perp σ)
    (hspan : Submodule.span ℤ (Set.range w) = ⊤)
    (hw : ∀ i j, perpForm σ (w i) (w j) = chainMatrix l i j)
    (e : perp σ ≃ₗ[ℤ] (ofString l).lattice) (he : ∀ i, e (w i) = vertex l i)
    (i₀ : Fin (n + 1)) :
    ∃ Z ∈ perp σ, (∀ v : perp σ, Z ⬝ᵥ (v : Fin (n + 1) → ℤ) = num l * jump (e v) 0) ∧
      num l ∣ Z i₀ + den l * homologyClass l.get (fun i => (w i : Fin (n + 1) → ℤ)) i₀ := by
  set Y := weightedVertexSum (l.get ∘ Fin.rev)
    (fun i => (w i.rev : Fin (n + 1) → ℤ)) with hY
  have hrev : List.ofFn (l.get ∘ Fin.rev) = l.reverse :=
    List.ext_getElem (by simp) fun i h1 h2 => by
      rw [List.getElem_ofFn, List.getElem_reverse]
      simp only [Function.comp_apply, List.get_eq_getElem, Fin.val_rev]
      congr 1
      omega
  have hYsum : Y = ∑ j : Fin l.length, num (l.drop (j + 1)) • (w j : Fin (n + 1) → ℤ) := by
    rw [hY, weightedVertexSum]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    rw [hrev, List.take_reverse, num_reverse, Fin.revPerm_apply, Fin.val_rev]
    congr 3
    have := i.isLt
    omega
  have hYmem : Y ∈ perp σ := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (w i.rev).2
  refine ⟨-Y, Submodule.neg_mem _ hYmem, fun v => ?_, ?_⟩
  · suffices perpForm σ ⟨-Y, Submodule.neg_mem _ hYmem⟩ =
        num l • (jumpMap l 0).comp e.toLinearMap from LinearMap.congr_fun this v
    refine LinearMap.ext_on hspan ?_
    rintro _ ⟨i, rfl⟩
    rw [perpForm_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, he,
      vertex_eq_prefixVec_sub, jumpMap_apply, jump_prefixVec_sub, smul_eq_mul]
    have hd := weightedVertexSum_dotProduct (l.get ∘ Fin.rev)
      (fun i => (w i.rev : Fin (n + 1) → ℤ))
      (fun a b => by
        rw [← perpForm_apply, hw, chainMatrix, Matrix.of_apply]
        refine if_congr Fin.rev_inj rfl (if_congr ?_ rfl rfl)
        have := a.isLt
        have := b.isLt
        simp only [Fin.val_rev]
        omega) i.rev
    rw [Fin.rev_rev, hrev, num_reverse, ← hY] at hd
    rw [show ((⟨-Y, Submodule.neg_mem _ hYmem⟩ : perp σ) : Fin (n + 1) → ℤ) = -Y from rfl,
      neg_dotProduct, hd]
    have hi := i.isLt
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_rev, Fin.val_zero]
    split_ifs <;> first | contradiction | omega
  · rw [hYsum, homologyClass, weightedVertexSum, Pi.neg_apply, Finset.sum_apply, Finset.sum_apply,
      mul_sum, neg_add_eq_sub, ← sum_sub_distrib]
    refine dvd_sum fun j _ => ⟨den (l.take j) * (w j : Fin (n + 1) → ℤ) i₀, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, List.ofFn_get, num_drop_succ l j.isLt]
    ring

/-- **`X ≡ k σ` modulo `p`**: at an index where `σ` is a unit the weighted sum of a spanning chain
determines all the others. -/
theorem dvd_weightedVertexSum_sub (hl : ∀ a ∈ l, (2 : ℤ) ≤ a) (w : Fin l.length → perp σ)
    (hspan : Submodule.span ℤ (Set.range w) = ⊤)
    (hw : ∀ i j, perpForm σ (w i) (w j) = chainMatrix l i j)
    {i₀ : Fin (n + 1)} (h₀ : σ i₀ = 1 ∨ σ i₀ = -1) (j : Fin (n + 1)) :
    num l ∣ weightedVertexSum l.get (fun i => (w i : Fin (n + 1) → ℤ)) j -
      σ i₀ * σ j * homologyClass l.get (fun i => (w i : Fin (n + 1) → ℤ)) i₀ := by
  obtain ⟨e, -, he⟩ := exists_isometry_of_chain hl w hspan hw
  have hmem : (Pi.single j 1 - (σ i₀ * σ j) • Pi.single i₀ 1 : Fin (n + 1) → ℤ) ∈ perp σ := by
    rw [mem_perp, sub_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct,
      smul_eq_mul]
    rcases h₀ with h | h <;> rw [h] <;> ring
  have := weightedVertexSum_dotProduct_eq_jump w hspan hw e he ⟨_, hmem⟩
  rw [dotProduct_sub, dotProduct_smul, dotProduct_single, dotProduct_single, smul_eq_mul,
    mul_one, mul_one] at this
  exact ⟨_, this⟩

/-- **The classes of two spanning chains.** Two chains that span `perp σ` have the same numerator
`p`, and the class of the first is, up to sign, that of the second or `q` times it modulo `p`,
where `q` is the denominator of the second. -/
theorem homologyClass_congr_of_chains (hl : ∀ a ∈ l, (2 : ℤ) ≤ a) (hm : ∀ a ∈ m, (2 : ℤ) ≤ a)
    (w : Fin l.length → perp σ) (hwspan : Submodule.span ℤ (Set.range w) = ⊤)
    (hw : ∀ i j, perpForm σ (w i) (w j) = chainMatrix l i j)
    (x : Fin m.length → perp σ) (hxspan : Submodule.span ℤ (Set.range x) = ⊤)
    (hx : ∀ i j, perpForm σ (x i) (x j) = chainMatrix m i j) (i₀ : Fin (n + 1)) :
    num m = num l ∧
      ∃ c : ℤ, (c = 1 ∨ c = -1 ∨ c = den m ∨ c = -den m) ∧
        num l ∣ homologyClass l.get (fun i => (w i : Fin (n + 1) → ℤ)) i₀ -
          c * homologyClass m.get (fun i => (x i : Fin (n + 1) → ℤ)) i₀ := by
  obtain ⟨ew, hew, hew'⟩ := exists_isometry_of_chain hl w hwspan hw
  obtain ⟨ex, hex, hex'⟩ := exists_isometry_of_chain hm x hxspan hx
  have hpres : ∀ a b, (ofString m).form ((ew.symm.trans ex) a) ((ew.symm.trans ex) b) =
      (ofString l).form a b := fun a b => by
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hex, ← hew, ew.apply_symm_apply,
      ew.apply_symm_apply]
  have hnum : num m = num l := (num_eq_and_den_of_isometry hl hm _ hpres).1
  have hlen : l.length = m.length := by
    simpa using Fintype.card_congr
      (((vertexBasis l).map (ew.symm.trans ex)).indexEquiv (vertexBasis m))
  obtain ⟨s, e, u, hs, he, hjump⟩ := exists_jump_last_eq hlen _ hpres
  obtain ⟨Z, hZ, hZv, c, hc, hZc⟩ : ∃ Z ∈ perp σ,
      (∀ v : perp σ, Z ⬝ᵥ (v : Fin (n + 1) → ℤ) = num m * jump (ex v) e) ∧
      ∃ c : ℤ, (c = 1 ∨ c = -den m) ∧
        num m ∣ Z i₀ - c * homologyClass m.get (fun i => (x i : Fin (n + 1) → ℤ)) i₀ := by
    rcases he with rfl | rfl
    · obtain ⟨Z, hZ, hZv, hZ0⟩ := exists_dotProduct_eq_jump_zero x hxspan hx ex hex' i₀
      exact ⟨Z, hZ, hZv, _, Or.inr rfl, by rwa [neg_mul, sub_neg_eq_add]⟩
    · exact ⟨_, weightedVertexSum_mem m.get x,
        weightedVertexSum_dotProduct_eq_jump x hxspan hx ex hex', 1, Or.inl rfl,
        by rw [one_mul, homologyClass, sub_self]; exact dvd_zero _⟩
  -- the difference is orthogonal to the lattice and lies in it
  set X := weightedVertexSum l.get (fun i => (w i : Fin (n + 1) → ℤ)) with hX
  set U : perp σ := ex.symm u
  set D : Fin (n + 1) → ℤ := X - s • Z - num l • (U : Fin (n + 1) → ℤ) with hD
  have hDmem : D ∈ perp σ :=
    Submodule.sub_mem _ (Submodule.sub_mem _ (weightedVertexSum_mem l.get w)
      (Submodule.smul_mem _ _ hZ)) (Submodule.smul_mem _ _ U.2)
  have hDv : ∀ v : perp σ, D ⬝ᵥ (v : Fin (n + 1) → ℤ) = 0 := fun v => by
    have hU : (U : Fin (n + 1) → ℤ) ⬝ᵥ (v : Fin (n + 1) → ℤ) = (ofString m).form u (ex v) := by
      rw [← perpForm_apply, ← hex, ex.apply_symm_apply]
    rw [hD, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, hZv, hU, hX,
      weightedVertexSum_dotProduct_eq_jump w hwspan hw ew hew', hjump, LinearEquiv.trans_apply,
      ew.symm_apply_apply, hnum, smul_eq_mul, smul_eq_mul]
    ring
  have hD0 : D i₀ = 0 := congrFun (dotProduct_self_eq_zero.1 (hDv ⟨D, hDmem⟩)) i₀
  simp only [hD, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hD0
  refine ⟨hnum, s * c, ?_, ?_⟩
  · rcases hs with rfl | rfl <;> rcases hc with rfl | rfl <;> simp
  · obtain ⟨t, ht⟩ := hZc
    rw [hnum] at ht
    refine ⟨s * t + (U : Fin (n + 1) → ℤ) i₀, ?_⟩
    rw [homologyClass, ← hX]
    linear_combination hD0 + s * ht

end FloerLinks.Greene
