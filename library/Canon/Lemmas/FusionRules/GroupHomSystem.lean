import Canon.FusionRules.HomSystem
import Canon.Lemmas.FusionRules.GroupLine

/-!
# The Hom system of a group

For a field `k` and a group `G`, with `a ↦ a⁻¹` as involution and `1` as trivial label, the
lines `W^x_l = k` if `x` is the product of the list `l`, and `0` otherwise, with the
identifications of `Canon.Lemmas.FusionRules.GroupLine`, are a Hom system over `k`: the spaces
of morphisms of the category of `G`-graded vector spaces over `k`.
-/

namespace FusionRules

open scoped DirectSum TensorProduct

universe w

variable {k : Type w} [Field k]

section Line

variable {p q s : Prop}

/-- The product of the scalars of the two factors of a tensor of two lines. -/
noncomputable def Line.tval (p q : Prop) : Line k p ⊗[k] Line k q →ₗ[k] k :=
  TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (Line k p).subtype (Line k q).subtype)

/-- On a pure tensor `a ⊗ₜ b` of vectors of two lines, `Line.tval` is the product of the scalars `a`
and `b`. -/
theorem Line.tval_tmul (a : Line k p) (b : Line k q) :
    Line.tval p q (a ⊗ₜ[k] b) = Line.val p a * Line.val q b :=
  rfl

/-- Two multiples of the tensor of the units of two nonzero lines agree only if the scalars
agree. -/
theorem Line.smul_tmul_unit_inj (hp : p) (hq : q) {a b : k}
    (h : a • (Line.unit k p ⊗ₜ[k] Line.unit k q) = b • (Line.unit k p ⊗ₜ[k] Line.unit k q)) :
    a = b := by
  have h1 := congrArg (Line.tval p q) h
  rwa [map_smul, map_smul, Line.tval_tmul, Line.val_unit_of hp, Line.val_unit_of hq, mul_one,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1

/-- Two multiples of the tensor of the units of three nonzero lines agree only if the scalars
agree. -/
theorem Line.smul_tmul_tmul_unit_inj (hp : p) (hq : q) (hs : s) {a b : k}
    (h : a • ((Line.unit k p ⊗ₜ[k] Line.unit k q) ⊗ₜ[k] Line.unit k s) =
      b • ((Line.unit k p ⊗ₜ[k] Line.unit k q) ⊗ₜ[k] Line.unit k s)) : a = b := by
  have h1 := congrArg
    (TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (Line.tval p q) (Line k s).subtype)) h
  have h2 : TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (Line.tval p q) (Line k s).subtype)
      ((Line.unit k p ⊗ₜ[k] Line.unit k q) ⊗ₜ[k] Line.unit k s) = 1 := by
    change Line.tval p q (Line.unit k p ⊗ₜ[k] Line.unit k q) * Line.val s (Line.unit k s) = 1
    rw [Line.tval_tmul, Line.val_unit_of hp, Line.val_unit_of hq, Line.val_unit_of hs, mul_one,
      mul_one]
  rwa [map_smul, map_smul, h2, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1

/-- A vector of a line beside the units of two lines, with the brackets moved to the left, is a
multiple of the tensor of the three units. -/
theorem Line.assoc_symm_tmul_unit {p q s : Prop} (a : Line k p) :
    (TensorProduct.assoc k (Line k p) (Line k q) (Line k s)).symm
        (a ⊗ₜ[k] (Line.unit k q ⊗ₜ[k] Line.unit k s)) =
      Line.val p a • ((Line.unit k p ⊗ₜ[k] Line.unit k q) ⊗ₜ[k] Line.unit k s) := by
  rw [TensorProduct.assoc_symm_tmul]
  conv_lhs => rw [Line.eq_smul_unit a]
  rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']

end Line

section Group

variable {G : Type*} [Group G]

/-- The change of a list for an equal one is the identity of `k` on the lines of a group. -/
theorem val_spaceCast_vecSpace (x : G) {l l' : List G} (h : l = l') (v : vecSpace k G x l) :
    Line.val (x = l'.prod) (spaceCast (vecSpace k G) x h v) = Line.val (x = l.prod) v := by
  subst h
  rfl

/-- The change of a list for an equal one sends a vector of a line of a group to the same
multiple of the unit. -/
theorem spaceCast_vec (x : G) {l l' : List G} (h : l = l') (v : vecSpace k G x l) :
    spaceCast (vecSpace k G) x h v = Line.val (x = l.prod) v • Line.unit k (x = l'.prod) := by
  subst h
  exact Line.eq_smul_unit v

/-- On the lines of a group the identification (iii) turns the cyclic sequence `(x⁻¹, l)` of a
vector by one place and keeps its scalar. -/
theorem vecCode_rotateTotal (s : Σ (x : G) (l : List G), vecSpace k G x l) :
    vecCode (rotateTotal (vecSpace k G) (fun a => a⁻¹) vecRotate s) =
      ((vecCode s).1.rotate 1, (vecCode s).2) := by
  obtain ⟨x, l, v⟩ := s
  cases l with
  | nil =>
    refine Prod.ext ?_ rfl
    simp [vecCode, rotateTotal]
  | cons y l =>
    refine Prod.ext ?_ rfl
    simp [vecCode, rotateTotal, List.rotate_cons_succ]

/-- On the lines of a group `n` uses of the identification (iii) turn the cyclic sequence of a
vector by `n` places and keep its scalar. -/
theorem vecCode_iterate (n : ℕ) (s : Σ (x : G) (l : List G), vecSpace k G x l) :
    vecCode ((rotateTotal (vecSpace k G) (fun a => a⁻¹) vecRotate)^[n] s) =
      ((vecCode s).1.rotate n, (vecCode s).2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', vecCode_rotateTotal, ih, List.rotate_rotate]

/-- C3 for the spaces of a group: `n + 2` uses of (iii) turn the cyclic sequence `(x⁻¹, y, l)`
round once. -/
theorem vec_rotate_iterate (x y : G) (l : List G) (v : vecSpace k G x (y :: l)) :
    (rotateTotal (vecSpace k G) (fun a => a⁻¹) vecRotate)^[l.length + 2] ⟨x, y :: l, v⟩ =
      ⟨x, y :: l, v⟩ :=
  vecCode_injective (by
    rw [vecCode_iterate]
    exact Prod.ext (List.rotate_length (x⁻¹ :: y :: l)) rfl)

variable [DecidableEq G]

/-- The component at `y` of the identification (i) of the lines of a group sends a vector to
the same multiple of the tensor of the two units. -/
theorem splitComponent_vec (x : G) (l₁ l₂ l₃ : List G) {l : List G} (h : l = l₁ ++ l₂ ++ l₃)
    (y : G) (v : vecSpace k G x l) :
    splitComponent (vecSpace k G) vecSplit x l₁ l₂ l₃ h y v =
      Line.val (x = l.prod) v •
        (Line.unit k (x = (l₁ ++ y :: l₃).prod) ⊗ₜ[k] Line.unit k (y = l₂.prod)) := by
  rw [← val_spaceCast_vecSpace x h v]
  exact component_vecSplit x l₁ l₂ l₃ y (spaceCast (vecSpace k G) x h v)

/-- On the lines of a group the identification (ii) is (i) used twice. -/
theorem vec_splitTwo_component (x : G) (l₁ l₂ : List G) (v : vecSpace k G x (l₁ ++ l₂))
    (y z : G) :
    DirectSum.component k (G × G)
        (fun p => (vecSpace k G x [p.1, p.2] ⊗[k] vecSpace k G p.1 l₁) ⊗[k] vecSpace k G p.2 l₂)
        (y, z) (vecSplitTwo x l₁ l₂ v) =
      TensorProduct.rightComm k (vecSpace k G x [y, z]) (vecSpace k G z l₂) (vecSpace k G y l₁)
        (LinearMap.rTensor (vecSpace k G y l₁)
          (splitComponent (vecSpace k G) vecSplit x [y] l₂ [] (l := y :: l₂) (by simp) z)
          (splitComponent (vecSpace k G) vecSplit x [] l₁ l₂ (l := l₁ ++ l₂) (by simp) y v)) := by
  rw [component_vecSplitTwo]
  simp only [splitComponent_vec, map_smul, LinearMap.rTensor_tmul, ← TensorProduct.smul_tmul',
    TensorProduct.rightComm_tmul, smul_smul]
  dsimp only [List.nil_append, List.cons_append]
  refine Line.smul_tmul_tmul_unit_congr fun h1 h2 h3 => ?_
  rw [Line.val_unit_of (by rw [h1, h3]; simp), mul_one]

/-- The first associativity law of (i) for the lines of a group. -/
theorem vec_split_assoc (x : G) (l₁ l₂ l₃ l₄ l₅ : List G) (y z : G)
    (v : vecSpace k G x (l₁ ++ (l₂ ++ l₃ ++ l₄) ++ l₅)) :
    LinearMap.lTensor (vecSpace k G x (l₁ ++ y :: l₅))
        (splitComponent (vecSpace k G) vecSplit y l₂ l₃ l₄ rfl z)
        (splitComponent (vecSpace k G) vecSplit x l₁ (l₂ ++ l₃ ++ l₄) l₅ rfl y v) =
      TensorProduct.assoc k (vecSpace k G x (l₁ ++ y :: l₅)) (vecSpace k G y (l₂ ++ z :: l₄))
        (vecSpace k G z l₃)
        (LinearMap.rTensor (vecSpace k G z l₃)
          (splitComponent (vecSpace k G) vecSplit x l₁ (l₂ ++ z :: l₄) l₅
            (l := l₁ ++ l₂ ++ z :: (l₄ ++ l₅)) (by simp) y)
          (splitComponent (vecSpace k G) vecSplit x (l₁ ++ l₂) l₃ (l₄ ++ l₅) (by simp) z v)) := by
  simp only [splitComponent_vec, map_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.assoc_tmul, smul_smul]
  refine Line.smul_tmul_tmul_unit_congr' fun h1 h2 h3 => ?_
  rw [Line.val_unit_of (by simp [h2, h3, List.prod_append]),
    Line.val_unit_of (by simp [h1, h2, List.prod_append, mul_assoc])]

/-- The second associativity law of (i) for the lines of a group. -/
theorem vec_split_comm (x : G) (l₁ l₂ l₃ l₄ l₅ : List G) (y z : G)
    (v : vecSpace k G x (l₁ ++ l₂ ++ l₃ ++ l₄ ++ l₅)) :
    LinearMap.rTensor (vecSpace k G z l₄)
        (LinearMap.rTensor (vecSpace k G y l₂)
          (spaceCast (vecSpace k G) x (l := l₁ ++ y :: l₃ ++ z :: l₅)
            (l' := l₁ ++ y :: (l₃ ++ z :: l₅)) (by simp)).toLinearMap)
        (TensorProduct.rightComm k (vecSpace k G x (l₁ ++ y :: l₃ ++ z :: l₅)) (vecSpace k G z l₄)
          (vecSpace k G y l₂)
          (LinearMap.rTensor (vecSpace k G y l₂)
            (splitComponent (vecSpace k G) vecSplit x (l₁ ++ y :: l₃) l₄ l₅
              (l := l₁ ++ y :: (l₃ ++ l₄ ++ l₅)) (by simp) z)
            (splitComponent (vecSpace k G) vecSplit x l₁ l₂ (l₃ ++ l₄ ++ l₅) (by simp) y v))) =
      LinearMap.rTensor (vecSpace k G z l₄)
        (splitComponent (vecSpace k G) vecSplit x l₁ l₂ (l₃ ++ z :: l₅)
          (l := l₁ ++ l₂ ++ l₃ ++ z :: l₅) (by simp) y)
        (splitComponent (vecSpace k G) vecSplit x (l₁ ++ l₂ ++ l₃) l₄ l₅ rfl z v) := by
  simp only [splitComponent_vec, spaceCast_vec, map_smul, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, ← TensorProduct.smul_tmul', TensorProduct.rightComm_tmul, smul_smul]
  refine Line.smul_tmul_tmul_unit_congr fun h1 h2 h3 => ?_
  rw [Line.val_unit_of (by simp [h1, h3, List.prod_append]),
    Line.val_unit_of (by simp [h1, List.prod_append]),
    Line.val_unit_of (by simp [h1, h2, List.prod_append]), mul_one, mul_one]

/-- The unit law of (i) for a list of one label, for the lines of a group. -/
theorem vec_split_single (x : G) (l₁ : List G) (y : G) (l₃ : List G)
    (v : vecSpace k G x (l₁ ++ y :: l₃)) :
    vecSplit x l₁ [y] l₃ (spaceCast (vecSpace k G) x (by simp) v) =
      DirectSum.lof k G (fun y' => vecSpace k G x (l₁ ++ y' :: l₃) ⊗[k] vecSpace k G y' [y]) y
        (v ⊗ₜ[k] (vecSingle y).symm 1) := by
  refine DirectSum.ext_component k fun y' => ?_
  rw [component_vecSplit, val_spaceCast_vecSpace, vecSingle_symm_one]
  by_cases hy : y' = y
  · subst hy
    rw [DirectSum.component.lof_self, TensorProduct.smul_tmul', ← Line.eq_smul_unit]
  · rw [DirectSum.component.of, dif_neg (Ne.symm hy),
      Line.unit_of_not (p := y' = [y].prod) (by simpa using hy), TensorProduct.tmul_zero,
      smul_zero]

/-- The unit law relating (i) for the empty list to (iv), for the lines of a group. -/
theorem vec_split_deleteOne (x : G) (l : List G) (v : vecSpace k G x (l ++ [1])) :
    vecSplit x l [] [] (spaceCast (vecSpace k G) x (by simp) (vecDeleteOne x l v)) =
      DirectSum.lof k G (fun y => vecSpace k G x (l ++ [y]) ⊗[k] vecSpace k G y []) 1
        (v ⊗ₜ[k] vecNil.symm 1) := by
  refine DirectSum.ext_component k fun y => ?_
  rw [component_vecSplit, val_spaceCast_vecSpace, vecNil_symm_one]
  by_cases hy : y = 1
  · subst hy
    rw [DirectSum.component.lof_self, TensorProduct.smul_tmul']
    exact congrArg (· ⊗ₜ[k] Line.unit k ((1 : G) = ([] : List G).prod)) (Line.eq_smul_unit v).symm
  · rw [DirectSum.component.of, dif_neg (Ne.symm hy),
      Line.unit_of_not (p := y = ([] : List G).prod) (by simpa using hy),
      TensorProduct.tmul_zero, smul_zero]

/-- On the lines of a group the identification (iii) commutes with (i). -/
theorem vec_rotate_split (x y : G) (l₁ l₂ l₃ : List G) (z : G)
    (v : vecSpace k G x (y :: (l₁ ++ l₂ ++ l₃))) :
    LinearMap.rTensor (vecSpace k G z l₂)
        ((spaceCast (vecSpace k G) y⁻¹ (l := l₁ ++ z :: l₃ ++ [x⁻¹])
            (l' := l₁ ++ z :: (l₃ ++ [x⁻¹])) (by simp)).toLinearMap ∘ₗ
          (vecRotate x y (l₁ ++ z :: l₃)).toLinearMap)
        (splitComponent (vecSpace k G) vecSplit x (y :: l₁) l₂ l₃ rfl z v) =
      splitComponent (vecSpace k G) vecSplit y⁻¹ l₁ l₂ (l₃ ++ [x⁻¹]) (by simp) z
        (vecRotate x y (l₁ ++ l₂ ++ l₃) v) := by
  simp only [splitComponent_vec, spaceCast_vec, vecRotate_apply, map_smul,
    LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ← TensorProduct.smul_tmul', smul_smul]
  dsimp only [List.cons_append]
  refine Line.smul_tmul_unit_congr fun h1 h2 => ?_
  rw [Line.val_unit_of ((rotate_iff x y _).2 (by rw [h1, List.append_assoc, List.cons_append])),
    Line.val_unit_of (by rw [h1, List.append_assoc, List.cons_append]),
    Line.val_unit_of (by simp [h1, h2, List.prod_append]), mul_one]

/-- On the lines of a group, a linear map on the first factor after the component at `y` of the
identification (i) gives a multiple of the tensor of the two units. -/
theorem rTensor_splitComponent_vec (x y : G) (p l s q' : List G)
    (V : vecSpace k G x (p ++ y :: s) →ₗ[k] vecSpace k G x q') (v : vecSpace k G x (p ++ l ++ s)) :
    LinearMap.rTensor (vecSpace k G y l) V
        (splitComponent (vecSpace k G) vecSplit x p l s rfl y v) =
      (Line.val (x = (p ++ l ++ s).prod) v *
          Line.val (x = q'.prod) (V (Line.unit k (x = (p ++ y :: s).prod)))) •
        (Line.unit k (x = q'.prod) ⊗ₜ[k] Line.unit k (y = l.prod)) := by
  rw [splitComponent_vec, map_smul, LinearMap.rTensor_tmul]
  conv_lhs => rw [Line.eq_smul_unit (V (Line.unit k (x = (p ++ y :: s).prod)))]
  rw [← TensorProduct.smul_tmul', smul_smul]

/-- On the lines of a group, the component at `y` and `z` of the identification (i) used twice
sends a vector to the same multiple of the tensor of the three units. -/
theorem rTensor_splitComponent_splitComponent_vec (x y z : G) (p l m l' s : List G)
    (h : p ++ l ++ m ++ z :: s = p ++ l ++ (m ++ z :: s))
    (v : vecSpace k G x (p ++ l ++ m ++ l' ++ s)) :
    LinearMap.rTensor (vecSpace k G z l')
        (splitComponent (vecSpace k G) vecSplit x p l (m ++ z :: s) h y)
        (splitComponent (vecSpace k G) vecSplit x (p ++ l ++ m) l' s rfl z v) =
      Line.val (x = (p ++ l ++ m ++ l' ++ s).prod) v •
        ((Line.unit k (x = (p ++ y :: (m ++ z :: s)).prod) ⊗ₜ[k] Line.unit k (y = l.prod)) ⊗ₜ[k]
          Line.unit k (z = l'.prod)) := by
  rw [splitComponent_vec, map_smul, LinearMap.rTensor_tmul, splitComponent_vec,
    ← TensorProduct.smul_tmul', smul_smul]
  refine Line.smul_tmul_tmul_unit_congr fun hX hA _ => ?_
  rw [Line.val_unit_of (by rw [hX, hA]; simp [List.prod_append]), mul_one]

/-- On the lines of a group, the vector `e ⊗ w ⊗ w'` of the summand at `y` and `z` of the
identification (ii) is the product of the three scalars. -/
theorem val_splitTwo_symm_lof_vec (x : G) (l₁ l₂ : List G) (y z : G)
    (e : vecSpace k G x [y, z]) (w : vecSpace k G y l₁) (w' : vecSpace k G z l₂) :
    Line.val (x = (l₁ ++ l₂).prod)
        ((vecSplitTwo x l₁ l₂).symm (DirectSum.lof k (G × G)
          (fun p => (vecSpace k G x [p.1, p.2] ⊗[k] vecSpace k G p.1 l₁) ⊗[k] vecSpace k G p.2 l₂)
          (y, z) ((e ⊗ₜ[k] w) ⊗ₜ[k] w'))) =
      Line.val (x = [y, z].prod) e * Line.val (y = l₁.prod) w * Line.val (z = l₂.prod) w' := by
  set v := (vecSplitTwo x l₁ l₂).symm (DirectSum.lof k (G × G)
    (fun p => (vecSpace k G x [p.1, p.2] ⊗[k] vecSpace k G p.1 l₁) ⊗[k] vecSpace k G p.2 l₂)
    (y, z) ((e ⊗ₜ[k] w) ⊗ₜ[k] w')) with hv
  by_cases hy : y = l₁.prod
  · by_cases hz : z = l₂.prod
    · by_cases hx : x = [y, z].prod
      · have h1 := component_vecSplitTwo x l₁ l₂ y z v
        rw [hv, LinearEquiv.apply_symm_apply, DirectSum.component.lof_self] at h1
        have h2 : (e ⊗ₜ[k] w) ⊗ₜ[k] w' =
            (Line.val (x = [y, z].prod) e * Line.val (y = l₁.prod) w *
              Line.val (z = l₂.prod) w') •
            ((Line.unit k (x = [y, z].prod) ⊗ₜ[k] Line.unit k (y = l₁.prod)) ⊗ₜ[k]
              Line.unit k (z = l₂.prod)) := by
          conv_lhs => rw [Line.eq_smul_unit e, Line.eq_smul_unit w, Line.eq_smul_unit w']
          rw [TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul]
        exact Line.smul_tmul_tmul_unit_inj hx hy hz (h1.symm.trans h2)
      · rw [show Line.val (x = [y, z].prod) e = 0 from Line.coe_eq_zero hx e, zero_mul,
          zero_mul]
        refine Line.coe_eq_zero (fun h => hx ?_) v
        rw [h, hy, hz]
        simp [List.prod_append]
    · rw [show Line.val (z = l₂.prod) w' = 0 from Line.coe_eq_zero hz w', mul_zero]
      rw [hv, show w' = 0 from Line.eq_zero hz w', TensorProduct.tmul_zero, map_zero, map_zero]
      rfl
  · rw [show Line.val (y = l₁.prod) w = 0 from Line.coe_eq_zero hy w, mul_zero, zero_mul]
    rw [hv, show w = 0 from Line.eq_zero hy w, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
      map_zero, map_zero]
    rfl

end Group

end FusionRules
