import Canon.Lemmas.CombinatorialMap.MedialPotts
import Canon.Lemmas.Graph.Cable.ClassProduct
import Canon.Lemmas.Graph.Cable.Planar
import Canon.Lemmas.Graph.Cable.SecondWeights
import Canon.Lemmas.Graph.Classed.Models

/-!
# The value of the second cable

The second cable of a four-valent map is the cable graph of the medial map of its first cable.
At a root `x` of `x ^ 2 + 3 * x + 1`, its Potts sum with three colours is a constant times the
Potts sum with four colours of the first cable: on the corners of the truncation of the map,
the arcs of the second cable, of the weight `-3`, make the colourings of the corners into the
sum of `CombinatorialMapB.pow_mul_sum_colouring_medRot_truncFlip_eq`, whose balanced corner
weights `1`, `1`, `A`, `B` at an edge of the first cable with weight `w` give back
`B * (1 + w)` on the edge when its ends have one colour, and `B` otherwise.

* `Graph.Cable.sum_prod_graph₂`: the colourings of the second cable on the corners.
* `Graph.Cable.two_pow_mul_pottsConn_graph₂`: the identity for a map of genus zero on numbered
  darts.
* `Graph.Cable.pow_mul_pottsConn_ofCode₂`: the identity for the two cables of a code, with the
  constant `Graph.Cable.kappa x ^ n` for `n` crossings.
-/

namespace CombinatorialMapB

open Equiv

variable {X : Type*}

/-- The flip of the truncation of a map is an involution when the flip of the map is one. -/
theorem truncFlip_truncFlip {ρ ε : Perm X} (hε : ∀ d, ε (ε d) = d) (y : X ⊕ X × Bool) :
    truncFlip ρ ε (truncFlip ρ ε y) = y := by
  rcases y with d | ⟨d, _ | _⟩
  · exact congrArg Sum.inl (hε d)
  · exact congrArg (fun a => Sum.inr (a, false)) (ρ.apply_symm_apply d)
  · exact congrArg (fun a => Sum.inr (a, true)) (ρ.symm_apply_apply d)

/-- The flip of the truncation of a map has no fixed point when the flip of the map has
none. -/
theorem truncFlip_ne {ρ ε : Perm X} (hε' : ∀ d, ε d ≠ d) (y : X ⊕ X × Bool) :
    truncFlip ρ ε y ≠ y := by
  rcases y with d | ⟨d, _ | _⟩
  · exact fun h => hε' d (Sum.inl_injective h)
  · exact fun h => Bool.noConfusion (congrArg Prod.snd (Sum.inr_injective h))
  · exact fun h => Bool.noConfusion (congrArg Prod.snd (Sum.inr_injective h))

/-- The pairing of the corners of a map is an involution. -/
theorem medFlip_medFlip (σ : Perm X) (z : X × Bool) : medFlip σ (medFlip σ z) = z := by
  obtain ⟨y, _ | _⟩ := z
  · exact Prod.ext (σ.apply_symm_apply y) rfl
  · exact Prod.ext (σ.symm_apply_apply y) rfl

end CombinatorialMapB

namespace Graph.Cable

open CombinatorialMapB Equiv Diagram

variable {N : ℕ}

/-! ### The second cable on the corners of the truncation -/

section Corners

variable (ε ρ : Perm (Fin N)) (cl : Fin N → Fin 5)

/-- The corners of the truncation of a map on `N` numbered darts by their numbers. -/
def cornerNumber (N : ℕ) : (Fin N ⊕ Fin N × Bool) × Bool ≃ Fin (N * 3 * 2) :=
  ((truncEquiv N).prodCongr (Equiv.refl Bool)).trans (cornerEquiv N)

/-- The class in the first cable of the edge through a dart of the truncation. -/
def truncClass : Fin N ⊕ Fin N × Bool → Fin 5
  | Sum.inl _ => 0
  | Sum.inr (d, true) => cl d
  | Sum.inr (d, false) => cl (ρ.symm d)

/-- The two darts of an edge of the truncation have the class of the edge. -/
theorem truncClass_truncFlip (y : Fin N ⊕ Fin N × Bool) :
    truncClass ρ cl (CombinatorialMapB.truncFlip ρ ε y) = truncClass ρ cl y := by
  rcases y with d | ⟨d, _ | _⟩
  · rfl
  · rfl
  · exact congrArg cl (ρ.symm_apply_apply d)

/-- The class in the second cable of the corner edge from a corner of the truncation: `1` at
the smaller dart of its edge, and at the other dart the second class along or across the
edge. -/
def cornerClass₂ (z : (Fin N ⊕ Fin N × Bool) × Bool) : Fin 12 :=
  if finProdFinEquiv (truncEquiv N z.1) <
      finProdFinEquiv (truncEquiv N (CombinatorialMapB.truncFlip ρ ε z.1)) then 1
  else secondClass (truncClass ρ cl z.1) z.2

/-- The pairing of the corners in their numbers. -/
theorem cornerEquiv_medFlip_cornerNumber (z : (Fin N ⊕ Fin N × Bool) × Bool) :
    cornerEquiv N (medFlip ((cornerEquiv N).symm (cornerNumber N z))) =
      cornerNumber N (CombinatorialMapB.medFlip truncRot z) := by
  have h := truncEquiv_medFlip (((truncEquiv N).prodCongr (Equiv.refl Bool)) z)
  rw [symm_apply_apply] at h
  change cornerEquiv N (medFlip ((cornerEquiv N).symm (cornerEquiv N _))) = _
  rw [symm_apply_apply, ← h]
  rfl

/-- The rotation of the medial map in the numbers of the corners. -/
theorem cornerEquiv_medRot_cornerNumber (z : (Fin N ⊕ Fin N × Bool) × Bool) :
    cornerEquiv N (medRot (truncFlip ε ρ ρ.symm) ((cornerEquiv N).symm (cornerNumber N z))) =
      cornerNumber N (CombinatorialMapB.medRot (CombinatorialMapB.truncFlip ρ ε) z) := by
  have h := truncEquiv_medRot ε ρ (((truncEquiv N).prodCongr (Equiv.refl Bool)) z)
  rw [symm_apply_apply] at h
  change cornerEquiv N (medRot _ ((cornerEquiv N).symm (cornerEquiv N _))) = _
  rw [symm_apply_apply, ← h]
  rfl

/-- The class of the corner edge of the second cable from a corner, in its number. -/
theorem class_cornerNumber (z : (Fin N ⊕ Fin N × Bool) × Bool) :
    (if finProdFinEquiv ((cornerEquiv N).symm (cornerNumber N z)).1 <
          finProdFinEquiv (truncFlip ε ρ ρ.symm ((cornerEquiv N).symm (cornerNumber N z)).1) then
        (1 : Fin 12)
      else secondClass (if ((cornerEquiv N).symm (cornerNumber N z)).1.2 = 0 then 0
        else if ((cornerEquiv N).symm (cornerNumber N z)).1.2 = 1 then
          cl ((cornerEquiv N).symm (cornerNumber N z)).1.1
        else cl (ρ.symm ((cornerEquiv N).symm (cornerNumber N z)).1.1))
          ((cornerEquiv N).symm (cornerNumber N z)).2) = cornerClass₂ ε ρ cl z := by
  have h : (cornerEquiv N).symm (cornerNumber N z) = (truncEquiv N z.1, z.2) :=
    (cornerEquiv N).symm_apply_apply _
  rw [h]
  obtain ⟨y, s⟩ := z
  rcases y with d | ⟨d, _ | _⟩ <;> rfl

/-- **The colourings of the second cable on the corners of the truncation.** The sum over the
colourings of the vertices of the second cable of a map, of the product over its edges of
`1 + v` for an edge of class with weight `v` whose ends have one colour, and `1` otherwise,
written on the corners `(y, b)` of the truncation of the map, when the weight of the arcs of
the medial map is minus the number of colours: the arcs join `(y, true)` to
`(truncRot y, false)`, and the corner edge from a corner goes to the next corner about its
edge. -/
theorem sum_prod_graph₂ {R K : Type*} [CommRing R] [Fintype K] [DecidableEq K] (v : Fin 12 → R)
    (hv : v 0 = -(Fintype.card K : R)) :
    ∑ τ : Fin (graph₂ ε ρ ρ.symm cl).1 → K,
        ((graph₂ ε ρ ρ.symm cl).2.map fun e => 1 + if τ e.1.1 = τ e.1.2 then v e.2 else 0).prod =
      ∑ τ : (Fin N ⊕ Fin N × Bool) × Bool → K,
        (∏ y : Fin N ⊕ Fin N × Bool,
          (1 - if τ (y, true) = τ (truncRot y, false) then (Fintype.card K : R) else 0)) *
          ∏ z : (Fin N ⊕ Fin N × Bool) × Bool,
            (1 + if τ z = τ (CombinatorialMapB.medRot (CombinatorialMapB.truncFlip ρ ε) z) then
              v (cornerClass₂ ε ρ cl z) else 0) := by
  refine Fintype.sum_equiv (Equiv.arrowCongr (cornerNumber N).symm (Equiv.refl K)) _ _
    fun τ => ?_
  have hτ : ∀ z, (Equiv.arrowCongr (cornerNumber N).symm (Equiv.refl K)) τ z =
      τ (cornerNumber N z) := fun z => rfl
  refine (prod_map_graph _ _ _ _ _).trans ?_
  congr 1
  · -- the arcs of the medial map
    have hinv : ∀ i : Fin (N * 3 * 2), cornerEquiv N (medFlip ((cornerEquiv N).symm
        (cornerEquiv N (medFlip ((cornerEquiv N).symm i))))) = i := by
      intro i
      obtain ⟨z, rfl⟩ := (cornerNumber N).surjective i
      rw [cornerEquiv_medFlip_cornerNumber, cornerEquiv_medFlip_cornerNumber, medFlip_medFlip]
    have hne : ∀ i : Fin (N * 3 * 2), cornerEquiv N (medFlip ((cornerEquiv N).symm i)) ≠ i := by
      intro i
      obtain ⟨⟨y, b⟩, rfl⟩ := (cornerNumber N).surjective i
      rw [cornerEquiv_medFlip_cornerNumber]
      intro h
      have h' := congrArg Prod.snd ((cornerNumber N).injective h)
      cases b <;> exact Bool.noConfusion h'
    have hP : ∀ i : Fin (N * 3 * 2),
        i ∈ Finset.univ.filter (fun i : Fin (N * 3 * 2) =>
          i < cornerEquiv N (medFlip ((cornerEquiv N).symm i))) ↔
        cornerEquiv N (medFlip ((cornerEquiv N).symm i)) ∉ Finset.univ.filter
          (fun i : Fin (N * 3 * 2) => i < cornerEquiv N (medFlip ((cornerEquiv N).symm i))) := by
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinv, not_lt]
      exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h (hne i).symm⟩
    have hP' : ∀ i : Fin (N * 3 * 2),
        i ∈ Finset.univ.map (⟨fun y => cornerNumber N (y, true), fun y y' h =>
          congrArg Prod.fst ((cornerNumber N).injective h)⟩ :
            (Fin N ⊕ Fin N × Bool) ↪ Fin (N * 3 * 2)) ↔
        cornerEquiv N (medFlip ((cornerEquiv N).symm i)) ∉ Finset.univ.map
          (⟨fun y => cornerNumber N (y, true), fun y y' h =>
            congrArg Prod.fst ((cornerNumber N).injective h)⟩ :
              (Fin N ⊕ Fin N × Bool) ↪ Fin (N * 3 * 2)) := by
      intro i
      obtain ⟨⟨y, b⟩, rfl⟩ := (cornerNumber N).surjective i
      rw [cornerEquiv_medFlip_cornerNumber]
      simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
      cases b
      · refine iff_of_false (fun ⟨y', hy'⟩ => ?_) fun h => h (truncRot.symm y) rfl
        exact Bool.noConfusion (congrArg Prod.snd ((cornerNumber N).injective hy'))
      · refine iff_of_true ⟨y, rfl⟩ fun y' hy' => ?_
        exact Bool.noConfusion (congrArg Prod.snd ((cornerNumber N).injective hy'))
    change ∏ i ∈ Finset.univ.filter (fun i : Fin (N * 3 * 2) =>
        i < cornerEquiv N (medFlip ((cornerEquiv N).symm i))),
      (1 + if τ i = τ (cornerEquiv N (medFlip ((cornerEquiv N).symm i))) then v 0 else 0) = _
    rw [StateCircles.prod_eq_prod_of_forall_mem_iff hinv hP hP'
      (fun i => 1 + if τ i = τ (cornerEquiv N (medFlip ((cornerEquiv N).symm i))) then v 0
        else 0) fun i => by rw [hinv]; simp only [eq_comm], Finset.prod_map]
    refine Finset.prod_congr rfl fun y _ => ?_
    change (1 + if τ (cornerNumber N (y, true)) = τ (cornerEquiv N (medFlip
        ((cornerEquiv N).symm (cornerNumber N (y, true))))) then v 0 else 0) =
      1 - if τ (cornerNumber N (y, true)) = τ (cornerNumber N (truncRot y, false)) then
        (Fintype.card K : R) else 0
    have hy : CombinatorialMapB.medFlip truncRot (y, true) = (truncRot y, false) := rfl
    rw [cornerEquiv_medFlip_cornerNumber, hv, hy]
    split_ifs <;> ring
  · -- the corner edges
    refine (Fintype.prod_equiv (cornerNumber N) _ _ fun z => ?_).symm
    simp only [hτ]
    rw [cornerEquiv_medRot_cornerNumber, class_cornerNumber]

end Corners

/-! ### The value of the second cable -/

section Value

variable {M : Type*} [Field M] [CharZero M] {ε ρ : Perm (Fin N)} (cl : Fin N → Fin 5)

omit [CharZero M] in
/-- The weights of the corner edges from the two corners at a dart of the truncation and at the
other dart of its edge: `1` at the smaller of the two darts, the weights along and across the
edge at the other. -/
theorem weight₂_cornerClass₂ (hε : ∀ d, ε (ε d) = d) (hε' : ∀ d, ε d ≠ d) (x : M)
    (y : Fin N ⊕ Fin N × Bool) :
    (∀ s, weight₂ x (cornerClass₂ ε ρ cl (y, s)) = 1 ∧
        weight₂ x (cornerClass₂ ε ρ cl (CombinatorialMapB.truncFlip ρ ε y, s)) =
          weight₂ x (secondClass (truncClass ρ cl y) s)) ∨
      ∀ s, weight₂ x (cornerClass₂ ε ρ cl (y, s)) =
          weight₂ x (secondClass (truncClass ρ cl y) s) ∧
        weight₂ x (cornerClass₂ ε ρ cl (CombinatorialMapB.truncFlip ρ ε y, s)) = 1 := by
  by_cases h : finProdFinEquiv (truncEquiv N y) <
      finProdFinEquiv (truncEquiv N (CombinatorialMapB.truncFlip ρ ε y))
  · refine Or.inl fun s => ⟨?_, ?_⟩
    · rw [cornerClass₂, if_pos h, weight₂_one]
    · rw [cornerClass₂, truncFlip_truncFlip hε, if_neg (lt_asymm h),
        truncClass_truncFlip]
  · refine Or.inr fun s => ⟨?_, ?_⟩
    · rw [cornerClass₂, if_neg h]
    · have hne : finProdFinEquiv (truncEquiv N (CombinatorialMapB.truncFlip ρ ε y)) ≠
          finProdFinEquiv (truncEquiv N y) := fun h' =>
        truncFlip_ne hε' y ((truncEquiv N).injective (finProdFinEquiv.injective h'))
      rw [cornerClass₂, truncFlip_truncFlip hε,
        if_pos (lt_of_le_of_ne (not_lt.1 h) hne), weight₂_one]

/-- **The second cable of a map of genus zero.** Let `ε`, a pairing without fixed points, and
`ρ` be the arcs and the rotation of a map of genus zero on `N` numbered darts, with classes `cl`
of its corner edges, and let `x ^ 2 + 3 * x + 1 = 0`. Then `2 ^ N` times the Potts sum with
three colours of the second cable is `(-3) ^ (3 * N)`, times the product over the edges of the
first cable of the weights across them, times the Potts sum with four colours of the first
cable. -/
theorem two_pow_mul_pottsConn_graph₂ (hε : ∀ d, ε (ε d) = d) (hε' : ∀ d, ε d ≠ d)
    (h : IsGenusZero ρ ε) (x : M) (hx : x ^ 2 + 3 * x + 1 = 0) :
    2 ^ N * (3 ^ edgeListComponents (graph₂ ε ρ ρ.symm cl).edges Finset.univ *
        (graph₂ ε ρ ρ.symm cl).pottsConn 3 (weight₂ x)) =
      (-3) ^ (3 * N) *
          ((graph ε ρ 0 cl).2.map fun e => weight₂ x (secondClass e.2 true)).prod *
        (4 ^ edgeListComponents (graph ε ρ 0 cl).edges Finset.univ *
          (graph ε ρ 0 cl).pottsConn 4 (weight x)) := by
  have h3 := Classed.sum_prod_eq_pow_mul_pottsConn (Fin 3) (weight₂ x) (graph₂ ε ρ ρ.symm cl)
  have h4 := Classed.sum_prod_eq_pow_mul_pottsConn (Fin 4) (weight x) (graph ε ρ 0 cl)
  have c3 : ((Fintype.card (Fin 3) : ℕ) : M) = 3 := by
    rw [Fintype.card_fin]
    norm_num
  have c4 : ((Fintype.card (Fin 4) : ℕ) : M) = 4 := by
    rw [Fintype.card_fin]
    norm_num
  rw [c3] at h3
  rw [c4] at h4
  rw [← h3, ← h4, sum_prod_graph₂ ε ρ cl (weight₂ x) (by rw [weight₂_zero, c3]), c3]
  -- the product of the weights of the corner edges at the two darts of an edge
  have hprod : ∀ (y : Fin N ⊕ Fin N × Bool) (s : Bool),
      weight₂ x (cornerClass₂ ε ρ cl (y, s)) *
          weight₂ x (cornerClass₂ ε ρ cl (CombinatorialMapB.truncFlip ρ ε y, s)) =
        weight₂ x (secondClass (truncClass ρ cl y) s) := by
    intro y s
    rcases weight₂_cornerClass₂ cl hε hε' x y with hy | hy
    · rw [(hy s).1, (hy s).2, one_mul]
    · rw [(hy s).1, (hy s).2, mul_one]
  have hbal : ∀ y : Fin N ⊕ Fin N × Bool,
      weight₂ x (cornerClass₂ ε ρ cl (y, true)) * weight₂ x (cornerClass₂ ε ρ cl (y, false)) *
          weight₂ x (cornerClass₂ ε ρ cl (CombinatorialMapB.truncFlip ρ ε y, true)) +
        weight₂ x (cornerClass₂ ε ρ cl (y, false)) *
          weight₂ x (cornerClass₂ ε ρ cl (CombinatorialMapB.truncFlip ρ ε y, true)) *
          weight₂ x (cornerClass₂ ε ρ cl (CombinatorialMapB.truncFlip ρ ε y, false)) +
        weight₂ x (cornerClass₂ ε ρ cl (CombinatorialMapB.truncFlip ρ ε y, true)) *
          weight₂ x (cornerClass₂ ε ρ cl (CombinatorialMapB.truncFlip ρ ε y, false)) *
          weight₂ x (cornerClass₂ ε ρ cl (y, true)) +
        weight₂ x (cornerClass₂ ε ρ cl (CombinatorialMapB.truncFlip ρ ε y, false)) *
          weight₂ x (cornerClass₂ ε ρ cl (y, true)) *
          weight₂ x (cornerClass₂ ε ρ cl (y, false)) +
        weight₂ x (cornerClass₂ ε ρ cl (y, true)) * weight₂ x (cornerClass₂ ε ρ cl (y, false)) *
          weight₂ x (cornerClass₂ ε ρ cl (CombinatorialMapB.truncFlip ρ ε y, true)) *
          weight₂ x (cornerClass₂ ε ρ cl (CombinatorialMapB.truncFlip ρ ε y, false)) = 0 := by
    intro y
    rcases weight₂_cornerClass₂ cl hε hε' x y with hy | hy
    · rw [(hy true).1, (hy false).1, (hy true).2, (hy false).2]
      linear_combination weight₂_secondClass_balance hx (truncClass ρ cl y)
    · rw [(hy true).1, (hy false).1, (hy true).2, (hy false).2]
      linear_combination weight₂_secondClass_balance hx (truncClass ρ cl y)
  have hP : ∀ d, d ∈ Finset.univ.filter (fun d => d < ε d) ↔
      ε d ∉ Finset.univ.filter (fun d => d < ε d) := by
    intro d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hε, not_lt]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h (hε' d).symm⟩
  have key := pow_mul_sum_colouring_medRot_truncFlip_eq (K₁ := Fin 3) (K₂ := Fin 4) (R := M)
    hε hε' h hP (by rw [c3, c4]; norm_num) (fun z => weight₂ x (cornerClass₂ ε ρ cl z)) hbal
  rw [c3, Fintype.card_fin, show (3 : M) - 1 = 2 by norm_num] at key
  rw [key, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  -- an edge of the first cable: the weight across it, times `1 + w` if its ends have one colour
  have hedge : ∀ (y : Fin N ⊕ Fin N × Bool) (a b : Fin N),
      (weight₂ x (cornerClass₂ ε ρ cl (y, true)) *
            weight₂ x (cornerClass₂ ε ρ cl (CombinatorialMapB.truncFlip ρ ε y, true)) +
          if τ a = τ b then 2 * (weight₂ x (cornerClass₂ ε ρ cl (y, false)) *
            weight₂ x (cornerClass₂ ε ρ cl (CombinatorialMapB.truncFlip ρ ε y, false))) else 0) =
        weight₂ x (secondClass (truncClass ρ cl y) true) *
          (1 + if τ a = τ b then weight x (truncClass ρ cl y) else 0) := by
    intro y a b
    rw [hprod y true, hprod y false]
    have h2 := two_mul_weight₂_secondClass_false hx (truncClass ρ cl y)
    split_ifs
    · linear_combination h2
    · ring
  refine Eq.trans ?_ (congrArg₂ (· * ·)
    (prod_map_graph ε ρ 0 cl fun e => weight₂ x (secondClass e.2 true)).symm
    (prod_map_graph ε ρ 0 cl fun e => 1 + if τ e.1.1 = τ e.1.2 then weight x e.2 else 0).symm)
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun d _ => hedge (Sum.inl d) d (ε d))
    (Finset.prod_congr rfl fun d _ => hedge (Sum.inr (d, true)) d (ρ d))

/-- **The value of the second cable of a code.** At a root `x` of `x ^ 2 + 3 * x + 1`, the
Potts sum with three colours of the second cable of the code of a diagram with `n` crossings,
times `3` to the number of its components, is `kappa x ^ n` times the Potts sum with four
colours of the first cable, times `4` to the number of its components. -/
theorem pow_mul_pottsConn_ofCode₂ (x : M) (hx : x ^ 2 + 3 * x + 1 = 0) (D : PD) :
    3 ^ edgeListComponents (ofCode₂ D).edges Finset.univ *
        (ofCode₂ D).pottsConn 3 (weight₂ x) =
      kappa x ^ D.numCrossings *
        (4 ^ edgeListComponents (ofCode D).edges Finset.univ *
          (ofCode D).pottsConn 4 (weight x)) := by
  have key : 2 ^ (4 * D.numCrossings) *
      (3 ^ edgeListComponents (ofCode₂ D).edges Finset.univ *
        (ofCode₂ D).pottsConn 3 (weight₂ x)) =
      (-3) ^ (3 * (4 * D.numCrossings)) *
          ((ofCode D).2.map fun e => weight₂ x (secondClass e.2 true)).prod *
        (4 ^ edgeListComponents (ofCode D).edges Finset.univ *
          (ofCode D).pottsConn 4 (weight x)) := by
    refine two_pow_mul_pottsConn_graph₂ (ε := D.dartEquiv.permCongr D.edgePerm)
      (ρ := D.dartEquiv.permCongr D.rotPerm) (classFin D) (fun d => ?_) (fun d hd => ?_)
      (isGenusZero_permCongr_dartEquiv D) x hx
    · rw [permCongr_apply, permCongr_apply, symm_apply_apply]
      exact (congrArg D.dartEquiv (D.edge_edge _)).trans (D.dartEquiv.apply_symm_apply d)
    · rw [permCongr_apply] at hd
      exact D.edge_ne _ ((eq_symm_apply _).2 hd)
  rw [prod_map_snd_ofCode D fun k => weight₂ x (secondClass k true),
    ← kappa_pow_mul_two_pow] at key
  refine mul_left_cancel₀ (pow_ne_zero (4 * D.numCrossings) (two_ne_zero (α := M))) ?_
  rw [key]
  ring

end Value

end Graph.Cable
