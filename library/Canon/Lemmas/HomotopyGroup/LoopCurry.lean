import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Cubes of loops

An `m`-dimensional cube of loops of a space `W`, constant on the boundary of the cube, is the
same as an `(m + 1)`-dimensional cube of `W` that collapses its boundary: the time of the loops
becomes the last coordinate.  This gives an isomorphism `π_m (ΩW) ≃ π_{m+1} (W)` of groups for
`m ≥ 1`.
-/

open scoped unitInterval Topology

noncomputable section

namespace GenLoop

variable {W : Type*} [TopologicalSpace W] {w : W} {m : ℕ}

/-- A cube of loops as a cube of one more dimension: the time of the loops is the last
coordinate. -/
def ofLoops (γ : GenLoop (Fin m) (Path w w) (Path.refl w)) : GenLoop (Fin (m + 1)) W w :=
  ⟨⟨fun y => γ (Fin.init y) (y (Fin.last m)), continuous_eval.comp
      ((γ.1.continuous.comp continuous_id.finInit).prodMk (continuous_apply (Fin.last m)))⟩,
    fun y ⟨i, hi⟩ => by
      change γ (Fin.init y) (y (Fin.last m)) = w
      induction i using Fin.lastCases with
      | last =>
        rcases hi with h | h <;> rw [h]
        exacts [Path.source _, Path.target _]
      | cast j =>
        rw [show γ (Fin.init y) = Path.refl w from γ.2 (Fin.init y) ⟨j, hi⟩]
        rfl⟩

/-- The value of the cube made from a cube of loops. -/
@[simp]
theorem ofLoops_apply (γ : GenLoop (Fin m) (Path w w) (Path.refl w)) (y : Fin (m + 1) → I) :
    ofLoops γ y = γ (Fin.init y) (y (Fin.last m)) := rfl

/-- Adding a last coordinate to a point of the cube is continuous. -/
theorem continuous_snoc : Continuous fun p : (Fin m → I) × I =>
    (Fin.snoc (α := fun _ => I) p.1 p.2 : Fin (m + 1) → I) :=
  Continuous.finSnoc (A := fun _ => I) continuous_fst continuous_snd

/-- A cube as a cube of loops of one dimension less: the last coordinate is the time of the
loops. -/
def toLoops (δ : GenLoop (Fin (m + 1)) W w) : GenLoop (Fin m) (Path w w) (Path.refl w) :=
  ⟨⟨fun y =>
      { toFun := fun u => δ (Fin.snoc (α := fun _ => I) y u)
        continuous_toFun := δ.1.continuous.comp
          (continuous_snoc.comp (continuous_const.prodMk continuous_id))
        source' := δ.2 _ ⟨Fin.last m, Or.inl (Fin.snoc_last (α := fun _ => I) 0 y)⟩
        target' := δ.2 _ ⟨Fin.last m, Or.inr (Fin.snoc_last (α := fun _ => I) 1 y)⟩ },
      Path.continuous_uncurry_iff.1 (δ.1.continuous.comp continuous_snoc)⟩,
    fun y ⟨j, hj⟩ => Path.ext (funext fun u => δ.2 _ ⟨j.castSucc, by
      rw [Fin.snoc_castSucc (α := fun _ => I)]
      exact hj⟩)⟩

/-- The value of the cube of loops made from a cube. -/
@[simp]
theorem toLoops_apply (δ : GenLoop (Fin (m + 1)) W w) (y : Fin m → I) (u : I) :
    toLoops δ y u = δ (Fin.snoc (α := fun _ => I) y u) := rfl

/-- A cube is the cube made from its cube of loops. -/
@[simp]
theorem ofLoops_toLoops (δ : GenLoop (Fin (m + 1)) W w) : ofLoops (toLoops δ) = δ :=
  GenLoop.ext _ _ fun y => congrArg δ (Fin.snoc_init_self (α := fun _ => I) y)

/-- A cube of loops is the cube of loops made from its cube. -/
@[simp]
theorem toLoops_ofLoops (γ : GenLoop (Fin m) (Path w w) (Path.refl w)) :
    toLoops (ofLoops γ) = γ :=
  GenLoop.ext _ _ fun y => Path.ext (funext fun u => by
    rw [toLoops_apply, ofLoops_apply, Fin.init_snoc (α := fun _ => I),
      Fin.snoc_last (α := fun _ => I)])

/-- Homotopic cubes of loops give homotopic cubes. -/
theorem ofLoops_homotopic {γ γ' : GenLoop (Fin m) (Path w w) (Path.refl w)}
    (h : Homotopic γ γ') : Homotopic (ofLoops γ) (ofLoops γ') := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun := fun ty => H (ty.1, Fin.init ty.2) (ty.2 (Fin.last m))
    continuous_toFun := continuous_eval.comp ((H.continuous.comp
      (continuous_fst.prodMk continuous_snd.finInit)).prodMk
        ((continuous_apply (Fin.last m)).comp continuous_snd))
    map_zero_left := fun y => congrArg (fun z : Path w w => z (y (Fin.last m)))
      (ContinuousMap.HomotopyWith.apply_zero H _)
    map_one_left := fun y => congrArg (fun z : Path w w => z (y (Fin.last m)))
      (ContinuousMap.HomotopyWith.apply_one H _)
    prop' := fun t y hy => ((ofLoops ⟨⟨fun x => H (t, x), H.continuous.comp
      (continuous_const.prodMk continuous_id)⟩, fun x hx => (H.eq_fst t hx).trans (γ.2 x hx)⟩).2
        y hy).trans ((ofLoops γ).2 y hy).symm }⟩

/-- Homotopic cubes give homotopic cubes of loops. -/
theorem toLoops_homotopic {δ δ' : GenLoop (Fin (m + 1)) W w} (h : Homotopic δ δ') :
    Homotopic (toLoops δ) (toLoops δ') := by
  obtain ⟨H⟩ := h
  let S (t : I) : GenLoop (Fin (m + 1)) W w :=
    ⟨⟨fun x => H (t, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun x hx => (H.eq_fst t hx).trans (δ.2 x hx)⟩
  exact ⟨{
    toFun := fun ty => toLoops (S ty.1) ty.2
    continuous_toFun := Path.continuous_uncurry_iff.1 (H.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_snoc.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
    map_zero_left := fun y => Path.ext (funext fun u =>
      ContinuousMap.HomotopyWith.apply_zero H _)
    map_one_left := fun y => Path.ext (funext fun u =>
      ContinuousMap.HomotopyWith.apply_one H _)
    prop' := fun t y hy => ((toLoops (S t)).2 y hy).trans ((toLoops δ).2 y hy).symm }⟩

/-- The cube made from a concatenation of cubes of loops, along a coordinate of the cube, is the
concatenation of the cubes along the same coordinate. -/
theorem ofLoops_transAt (i : Fin m) (γ γ' : GenLoop (Fin m) (Path w w) (Path.refl w)) :
    ofLoops (transAt i γ γ') = transAt i.castSucc (ofLoops γ) (ofLoops γ') := by
  refine GenLoop.ext _ _ fun y => ?_
  have h0 (v : I) : Function.update y i.castSucc v (Fin.last m) = y (Fin.last m) :=
    Function.update_of_ne (Fin.castSucc_lt_last i).ne' _ _
  have hs (v : I) : Fin.init (Function.update y i.castSucc v) =
      Function.update (Fin.init y) i v := by
    funext j
    simp only [Fin.init, Function.update_apply, Fin.castSucc_inj]
  have hi : Fin.init y i = y i.castSucc := rfl
  simp only [ofLoops_apply, GenLoop.transAt, GenLoop.coe_copy, h0, hs, hi]
  split_ifs <;> rfl

end GenLoop

namespace HomotopyGroup

variable {W : Type*} [TopologicalSpace W] {w : W}

/-- The isomorphism `π_m (ΩW) ≃ π_{m+1} (W)`, for `m ≥ 1`: a cube of loops is a cube of one more
dimension, the time of the loops being the last coordinate. -/
def loopsEquiv (m : ℕ) [Nonempty (Fin m)] :
    HomotopyGroup (Fin m) (Path w w) (Path.refl w) ≃* HomotopyGroup (Fin (m + 1)) W w where
  toFun := Quotient.map GenLoop.ofLoops fun _ _ h => GenLoop.ofLoops_homotopic h
  invFun := Quotient.map GenLoop.toLoops fun _ _ h => GenLoop.toLoops_homotopic h
  left_inv := by
    rintro ⟨γ⟩
    exact congrArg Quotient.mk' (GenLoop.toLoops_ofLoops γ)
  right_inv := by
    rintro ⟨δ⟩
    exact congrArg Quotient.mk' (GenLoop.ofLoops_toLoops δ)
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    have i : Fin m := Classical.arbitrary _
    exact ((congrArg (Quotient.map GenLoop.ofLoops fun _ _ h => GenLoop.ofLoops_homotopic h)
      (HomotopyGroup.mul_spec (i := i))).trans
        (congrArg Quotient.mk' (GenLoop.ofLoops_transAt i q p))).trans
          (HomotopyGroup.mul_spec (i := i.castSucc)).symm

/-- The isomorphism `π_m (ΩW) ≃ π_{m+1} (W)` on the class of a cube of loops. -/
theorem loopsEquiv_mk (m : ℕ) [Nonempty (Fin m)]
    (γ : GenLoop (Fin m) (Path w w) (Path.refl w)) :
    loopsEquiv m (Quotient.mk' γ : HomotopyGroup (Fin m) (Path w w) (Path.refl w)) =
      Quotient.mk' (GenLoop.ofLoops γ) := rfl

end HomotopyGroup
