import Canon.Lemmas.DefectTQFT.AGS.SeparatingTwist
import Canon.Lemmas.FurtherTheory.AGS.MarkedInclusion
import Canon.Lemmas.List.ProdAdjacent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Extending automorphisms from marked points to handles

An automorphism of the free group on the loops that fixes the element around the cilium and permutes
the loops around the marked points up to conjugation extends to the surface with a handle for each
marked point.

## Main definitions

* `FurtherTheory.AGS.extendable ψ D`: the automorphisms that extend to automorphisms fixing `D`.
* `FurtherTheory.AGS.partialBoundary g m j`: the element around the handles and `j` marked points.

## Main results

* `FurtherTheory.AGS.boundaryWord_eq_conjugateProduct`: the element around all handles.
* `FurtherTheory.AGS.mem_extendable`: the extension.
-/

open DefectTQFT DefectTQFT.AGS

namespace FurtherTheory.AGS

section Extension

variable {N G : Type*} [Group N] [Group G] {m : ℕ}

/-- The group `G` is generated freely by the subgroup `N` and the elements `s`. -/
structure IsFreeOver (ψ : N →* G) (s : Fin m → G) : Prop where
  exists_hom (f : N →* G) (y : Fin m → G) : ∃ F : G →* G, F.comp ψ = f ∧ ∀ j, F (s j) = y j
  hom_ext (F F' : G →* G) : F.comp ψ = F'.comp ψ → (∀ j, F (s j) = F' (s j)) → F = F'

/-- The automorphisms of the subgroup that extend to automorphisms of the group fixing `D`. -/
def extendable (ψ : N →* G) (D : G) : Subgroup (MulAut N) where
  carrier := {ρ | ∃ σ : MulAut G, (∀ w, σ (ψ w) = ψ (ρ w)) ∧ σ D = D}
  one_mem' := ⟨1, fun _ => rfl, rfl⟩
  mul_mem' := fun ⟨σ, h, hD⟩ ⟨σ', h', hD'⟩ => ⟨σ * σ', fun w => by
    rw [MulAut.mul_apply, h', h, MulAut.mul_apply], by rw [MulAut.mul_apply, hD', hD]⟩
  inv_mem' := fun {ρ} ⟨σ, h, hD⟩ => ⟨σ⁻¹, fun w => by
    rw [MulAut.inv_apply, MulEquiv.symm_apply_eq, h, MulAut.apply_inv_self], by
    rw [MulAut.inv_apply, MulEquiv.symm_apply_eq, hD]⟩

/-- The product of the conjugates of the loops `z`, inverted, and the element `Δ`. -/
def conjugateProduct (ψ : N →* G) (s : Fin m → G) (z : Fin m → N) (Δ : N) : G :=
  (List.ofFn fun j => s j * (ψ (z j))⁻¹ * (s j)⁻¹).prod * ψ Δ

variable {ψ : N →* G} {s : Fin m → G} (h : IsFreeOver ψ s)

include h in
/-- An automorphism of the subgroup and new images of the elements `s` with old images give an
automorphism. -/
theorem IsFreeOver.exists_mulAut (ρ : MulAut N) (y y' : Fin m → G)
    (hy : ∀ F : G →* G, (∀ w, F (ψ w) = ψ (ρ w)) → (∀ j, F (s j) = y j) → ∀ j, F (y' j) = s j)
    (hy' : ∀ F : G →* G, (∀ w, F (ψ w) = ψ (ρ⁻¹ w)) → (∀ j, F (s j) = y' j) →
      ∀ j, F (y j) = s j) :
    ∃ σ : MulAut G, (∀ w, σ (ψ w) = ψ (ρ w)) ∧ ∀ j, σ (s j) = y j := by
  obtain ⟨F, hF, hFs⟩ := h.exists_hom (ψ.comp ρ.toMonoidHom) y
  obtain ⟨F', hF', hFs'⟩ := h.exists_hom (ψ.comp (ρ⁻¹).toMonoidHom) y'
  have h₁ : ∀ w, F (ψ w) = ψ (ρ w) := DFunLike.congr_fun hF
  have h₂ : ∀ w, F' (ψ w) = ψ (ρ⁻¹ w) := DFunLike.congr_fun hF'
  refine ⟨F.toMulEquiv F' (h.hom_ext _ _ (MonoidHom.ext fun w => ?_) fun j => ?_)
    (h.hom_ext _ _ (MonoidHom.ext fun w => ?_) fun j => ?_), h₁, hFs⟩
  · simp [h₁, h₂]
  · simpa [hFs] using hy' F' h₂ hFs' j
  · simp [h₁, h₂]
  · simpa [hFs'] using hy F h₁ hFs j

include h in
/-- An automorphism that carries every loop to a conjugate of itself extends. -/
theorem IsFreeOver.mem_extendable_of_pure {ρ : MulAut N} {z : Fin m → N} {Δ : N} (hΔ : ρ Δ = Δ)
    (hz : ∀ j, IsConj (z j) (ρ (z j))) : ρ ∈ extendable ψ (conjugateProduct ψ s z Δ) := by
  choose c hc using fun j => isConj_iff.1 (hz j)
  obtain ⟨σ, hσ, hσs⟩ := h.exists_mulAut ρ (fun j => s j * (ψ (c j))⁻¹)
    (fun j => s j * ψ (ρ⁻¹ (c j)))
    (fun F h₁ h₂ j => by rw [map_mul, h₁, h₂, MulAut.apply_inv_self, inv_mul_cancel_right])
    fun F h₁ h₂ j => by rw [map_mul, map_inv, h₁, h₂, mul_inv_cancel_right]
  refine ⟨σ, hσ, ?_⟩
  rw [conjugateProduct, map_mul, hσ, hΔ, map_list_prod, List.map_ofFn]
  refine congrArg (· * ψ Δ) (congrArg List.prod (List.ofFn_inj.2 (funext fun j => ?_)))
  simp only [Function.comp_apply, map_mul, map_inv, hσ, hσs, ← hc]
  group

end Extension

/-- The half twist of two neighbouring loops extends. -/
theorem IsFreeOver.mem_extendable_of_halfTwist {N G : Type*} [Group N] [Group G] {n : ℕ}
    {ψ : N →* G} {s : Fin (n + 1) → G} (h : IsFreeOver ψ s) {ρ : MulAut N} {z : Fin (n + 1) → N}
    {Δ : N} (hΔ : ρ Δ = Δ) (k : Fin n)
    (h₁ : ρ (z k.castSucc) = z k.castSucc * z k.succ * (z k.castSucc)⁻¹)
    (h₂ : ρ (z k.succ) = z k.castSucc) (h₃ : ∀ j, j ≠ k.castSucc → j ≠ k.succ → ρ (z j) = z j) :
    ρ ∈ extendable ψ (conjugateProduct ψ s z Δ) := by
  obtain ⟨a, ha⟩ : ∃ a, a = k.castSucc := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = k.succ := ⟨_, rfl⟩
  have hab : b ≠ a := by
    rw [ha, hb]
    exact k.castSucc_lt_succ.ne'
  rw [← ha, ← hb] at h₁ h₂
  have h₁' : ρ⁻¹ (z a) = z b := by rw [← h₂, MulAut.inv_apply_self]
  have h₂' : ρ⁻¹ (z b) = (z b)⁻¹ * z a * z b := by
    rw [MulAut.inv_apply, MulEquiv.symm_apply_eq, map_mul, map_mul, map_inv, h₁, h₂]
    group
  obtain ⟨σ, hσ, hσs⟩ := h.exists_mulAut ρ
    (fun j => if j = a then s a * (ψ (z a))⁻¹ * (s a)⁻¹ * s b * (ψ (z a))⁻¹ else
      if j = b then s a else s j)
    (fun j => if j = a then s b else
      if j = b then s b * ψ (z b) * (s b)⁻¹ * s a * ψ (z b) else s j)
    (fun F hF hFs j => by
      split_ifs with hj hj'
      · rw [hFs, if_neg hab, if_pos rfl, hj]
      · simp only [map_mul, map_inv, hF, hFs, h₂, if_true, if_neg hab, hj']
        group
      · rw [hFs, if_neg hj, if_neg hj'])
    (fun F hF hFs j => by
      split_ifs with hj hj'
      · simp only [map_mul, map_inv, hF, hFs, h₁', if_true, if_neg hab, hj]
        group
      · rw [hFs, if_pos rfl, hj']
      · rw [hFs, if_neg hj, if_neg hj'])
  refine ⟨σ, hσ, ?_⟩
  rw [conjugateProduct, map_mul, hσ, hΔ, map_list_prod, List.map_ofFn]
  refine congrArg (· * ψ Δ) (List.prod_ofFn_eq_of_adjacent _ _ k (fun j hj hj' => ?_) ?_)
  · simp only [Function.comp_apply, map_mul, map_inv, hσ, hσs, h₃ j hj hj', if_neg (ha ▸ hj),
      if_neg (hb ▸ hj')]
  · simp only [Function.comp_apply, map_mul, map_inv, hσ, hσs, ← ha, ← hb, h₁, h₂, if_true,
      if_neg hab]
    group

section Loops

variable (g m : ℕ)

/-- The loops of the standard graph with marked points and the second loops of the added handles
are all loops of the handles. -/
theorem bijective_handleIndex : Function.Bijective
    (Sum.elim (handleIndex g m) fun j : Fin m => indexB (Fin.natAdd g j)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp; omega⟩
  rintro (i | i) (j | j) h <;> have h := congrArg Fin.val h <;>
    simp only [Sum.elim_inl, Sum.elim_inr, handleIndex, Fin.val_natAdd] at h
  · exact congrArg Sum.inl (Fin.ext (by split_ifs at h <;> omega))
  · split_ifs at h <;> omega
  · split_ifs at h <;> omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

/-- The element that runs around the handles and the first `j` marked points. -/
def partialBoundary (j : Fin (m + 1)) : FreeGroup (Fin (2 * g + m)) :=
  FreeGroup.map (Fin.castAdd m) (boundaryWord g) *
    Fin.partialProd (fun j => FreeGroup.of (Fin.natAdd (2 * g) j)) j

/-- The path to the other side of an added handle. -/
def handlePath (j : Fin m) : FreeGroup (Fin (2 * (g + m))) :=
  FreeGroup.map (handleIndex g m) (partialBoundary g m j.succ) * (handleB (Fin.natAdd g j))⁻¹

/-- The paths generate the group of the handles freely over the group with marked points. -/
theorem isFreeOver_handlePath :
    IsFreeOver (FreeGroup.map (handleIndex g m)) (handlePath g m) where
  exists_hom f y := by
    let e := Equiv.ofBijective _ (bijective_handleIndex g m)
    let F : FreeGroup (Fin (2 * (g + m))) →* _ := FreeGroup.lift fun i => Sum.elim
      (fun i => f (.of i)) (fun j => (y j)⁻¹ * f (partialBoundary g m j.succ)) (e.symm i)
    have h : F.comp (FreeGroup.map (handleIndex g m)) = f := FreeGroup.ext_hom _ _ fun i => by
      simp only [F, MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of]
      rw [show e.symm (handleIndex g m i) = .inl i from e.symm_apply_eq.2 rfl]
      rfl
    refine ⟨F, h, fun j => ?_⟩
    have hj : F (handleB (Fin.natAdd g j)) = (y j)⁻¹ * f (partialBoundary g m j.succ) := by
      simp only [F, FreeGroup.lift_apply_of]
      rw [show e.symm (indexB (Fin.natAdd g j)) = .inr j from e.symm_apply_eq.2 rfl]
      rfl
    rw [handlePath, map_mul, map_inv, hj, ← h, MonoidHom.comp_apply]
    group
  hom_ext F F' h h' := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    obtain ⟨i | j, rfl⟩ := (bijective_handleIndex g m).2 i
    · simpa using DFunLike.congr_fun h (.of i)
    · have h₁ := h' j
      have h₂ := DFunLike.congr_fun h (partialBoundary g m j.succ)
      simp only [MonoidHom.comp_apply] at h₂
      simpa [handlePath, h₂] using h₁

/-- One more marked point. -/
theorem partialBoundary_succ (j : Fin m) : partialBoundary g m j.succ =
    partialBoundary g m j.castSucc * .of (Fin.natAdd (2 * g) j) := by
  rw [partialBoundary, Fin.partialProd_succ, partialBoundary, mul_assoc]

/-- The element around all marked points. -/
theorem partialBoundary_last : partialBoundary g m (Fin.last m) =
    FreeGroup.map (Fin.castAdd m) (boundaryWord g) *
      (List.ofFn fun j : Fin m => FreeGroup.of (Fin.natAdd (2 * g) j)).prod := by
  rw [partialBoundary, Fin.partialProd, List.take_of_length_le (by simp)]

/-- The element around the cilium of the handles. -/
theorem boundaryWord_eq_conjugateProduct : boundaryWord (g + m) =
    conjugateProduct (FreeGroup.map (handleIndex g m)) (handlePath g m)
      (fun j => .of (Fin.natAdd (2 * g) j)) (partialBoundary g m (Fin.last m)) := by
  have key : ∀ j : Fin (m + 1), initialBoundary (show g + j ≤ g + m by omega) =
      Fin.partialProd (fun j => handlePath g m j *
        (FreeGroup.map (handleIndex g m) (.of (Fin.natAdd (2 * g) j)))⁻¹ * (handlePath g m j)⁻¹) j *
        FreeGroup.map (handleIndex g m) (partialBoundary g m j) := fun j => by
    induction j using Fin.induction with
    | zero =>
      rw [Fin.partialProd_zero, partialBoundary, Fin.partialProd_zero, one_mul, mul_one,
        FreeGroup.map.comp]
      exact congrArg (fun f => FreeGroup.map f (boundaryWord g)) (funext fun i =>
        Fin.ext (if_pos i.isLt).symm)
    | succ j ih =>
      have hz : FreeGroup.map (handleIndex g m) (.of (Fin.natAdd (2 * g) j)) =
          handleA (Fin.natAdd g j) := by
        rw [FreeGroup.map.of]
        refine congrArg FreeGroup.of (Fin.ext ?_)
        simp only [handleIndex, Fin.val_natAdd]
        rw [if_neg (by omega)]
        omega
      refine (initialBoundary_succ (show g + j + 1 ≤ g + m by omega)).trans ?_
      rw [Fin.partialProd_succ, handlePath, partialBoundary_succ, map_mul, hz]
      refine (congrArg (· * _) ih).trans ?_
      rw [show (⟨g + j, _⟩ : Fin (g + m)) = Fin.natAdd g j from rfl]
      group
  rw [← initialBoundary_self, conjugateProduct]
  refine (key (Fin.last m)).trans ?_
  rw [Fin.partialProd, List.take_of_length_le (by simp)]

variable {g m}

/-- The half twist of two letters. -/
theorem exists_halfTwist {α : Type*} [DecidableEq α] {a b : α} (h : a ≠ b) :
    ∃ τ : MulAut (FreeGroup α), τ (.of a) = .of a * .of b * (.of a)⁻¹ ∧ τ (.of b) = .of a ∧
      ∀ i, i ≠ a → i ≠ b → τ (.of i) = .of i := by
  let f : FreeGroup α →* FreeGroup α := FreeGroup.lift fun i =>
    if i = a then .of a * .of b * (.of a)⁻¹ else if i = b then .of a else .of i
  let f' : FreeGroup α →* FreeGroup α := FreeGroup.lift fun i =>
    if i = a then .of b else if i = b then (.of b)⁻¹ * .of a * .of b else .of i
  have ha : f (.of a) = .of a * .of b * (.of a)⁻¹ := by simp [f]
  have hb : f (.of b) = .of a := by simp [f, h.symm]
  have hi : ∀ i, i ≠ a → i ≠ b → f (.of i) = .of i := fun i h₁ h₂ => by simp [f, h₁, h₂]
  have ha' : f' (.of a) = .of b := by simp [f']
  have hb' : f' (.of b) = (.of b)⁻¹ * .of a * .of b := by simp [f', h.symm]
  have hi' : ∀ i, i ≠ a → i ≠ b → f' (.of i) = .of i := fun i h₁ h₂ => by simp [f', h₁, h₂]
  refine ⟨f.toMulEquiv f' (FreeGroup.ext_hom _ _ fun i => ?_) (FreeGroup.ext_hom _ _ fun i => ?_),
    ha, hb, hi⟩ <;> simp only [MonoidHom.comp_apply, MonoidHom.id_apply] <;>
    by_cases h₁ : i = a
  · rw [h₁, ha, map_mul, map_mul, map_inv, ha', hb']
    group
  · by_cases h₂ : i = b
    · rw [h₂, hb, ha']
    · rw [hi i h₁ h₂, hi' i h₁ h₂]
  · rw [h₁, ha', hb]
  · by_cases h₂ : i = b
    · rw [h₂, hb', map_mul, map_mul, map_inv, ha, hb]
      group
    · rw [hi' i h₁ h₂, hi i h₁ h₂]

/-- Every permutation of the marked points comes from an automorphism that extends. -/
theorem exists_extendable_of_perm : ∀ {m : ℕ} (σ : Equiv.Perm (Fin m)),
    ∃ τ ∈ extendable (FreeGroup.map (handleIndex g m)) (boundaryWord (g + m)),
      τ (partialBoundary g m (Fin.last m)) = partialBoundary g m (Fin.last m) ∧
      ∀ j, IsConj (τ (.of (Fin.natAdd (2 * g) j))) (.of (Fin.natAdd (2 * g) (σ j)))
  | 0, σ => ⟨1, one_mem _, rfl, fun j => j.elim0⟩
  | n + 1, σ => by
    have hσ := Equiv.Perm.mclosure_swap_castSucc_succ n ▸ Submonoid.mem_top σ
    induction hσ using Submonoid.closure_induction with
    | one => exact ⟨1, one_mem _, rfl, fun j => IsConj.refl _⟩
    | mul σ σ' _ _ h h' =>
      obtain ⟨τ, hτ, hΔ, hz⟩ := h
      obtain ⟨τ', hτ', hΔ', hz'⟩ := h'
      exact ⟨τ * τ', mul_mem hτ hτ', by rw [MulAut.mul_apply, hΔ', hΔ], fun j =>
        (τ.toMonoidHom.map_isConj (hz' j)).trans (hz _)⟩
    | mem σ h =>
      obtain ⟨k, rfl⟩ := h
      have hk : Fin.natAdd (2 * g) k.castSucc ≠ Fin.natAdd (2 * g) k.succ := fun h =>
        k.castSucc_lt_succ.ne (Fin.natAdd_injective _ _ h)
      obtain ⟨τ, h₁, h₂, h₃⟩ := exists_halfTwist hk
      have h₃' : ∀ j, j ≠ k.castSucc → j ≠ k.succ →
          τ (.of (Fin.natAdd (2 * g) j)) = .of (Fin.natAdd (2 * g) j) := fun j hj hj' =>
        h₃ _ (fun h => hj (Fin.natAdd_injective _ _ h)) fun h => hj' (Fin.natAdd_injective _ _ h)
      have hne : ∀ (i : Fin (2 * g)) (j : Fin (n + 1)), Fin.castAdd (n + 1) i ≠ Fin.natAdd _ j :=
        fun i j h => (Fin.val_castAdd (n + 1) i ▸ Fin.val_natAdd _ j ▸ congrArg Fin.val h).not_lt
          (by omega)
      have hg : τ.toMonoidHom.comp (FreeGroup.map (Fin.castAdd (n + 1))) =
          FreeGroup.map (Fin.castAdd (n + 1)) := FreeGroup.ext_hom _ _ fun i => by
        simpa using h₃ (Fin.castAdd (n + 1) i) (hne i _) (hne i _)
      have hΔ : τ (partialBoundary g (n + 1) (Fin.last _)) =
          partialBoundary g (n + 1) (Fin.last _) := by
        rw [partialBoundary_last, map_mul, map_list_prod, List.map_ofFn]
        refine congrArg₂ (· * ·) (DFunLike.congr_fun hg _)
          (List.prod_ofFn_eq_of_adjacent _ _ k h₃' ?_)
        simp only [Function.comp_apply, h₁, h₂]
        group
      refine ⟨τ, ?_, hΔ, fun j => ?_⟩
      · rw [boundaryWord_eq_conjugateProduct]
        exact (isFreeOver_handlePath g _).mem_extendable_of_halfTwist hΔ k h₁ h₂ h₃'
      · by_cases hj : j = k.castSucc
        · rw [hj, h₁, Equiv.swap_apply_left]
          exact (isConj_iff.2 ⟨_, rfl⟩).symm
        · by_cases hj' : j = k.succ
          · rw [hj', h₂, Equiv.swap_apply_right]
          · rw [h₃' j hj hj', Equiv.swap_apply_of_ne_of_ne hj hj']

/-- **An automorphism that fixes the element around the cilium and permutes the marked points
extends to the handles.** -/
theorem mem_extendable {ρ : MulAut (FreeGroup (Fin (2 * g + m)))}
    (hρ : ρ (partialBoundary g m (Fin.last m)) = partialBoundary g m (Fin.last m))
    {σ : Equiv.Perm (Fin m)} (hσ : ∀ j, IsConj (ρ (.of (Fin.natAdd (2 * g) j)))
      (.of (Fin.natAdd (2 * g) (σ j)))) :
    ρ ∈ extendable (FreeGroup.map (handleIndex g m)) (boundaryWord (g + m)) := by
  obtain ⟨τ, hτ, hΔ, hz⟩ := exists_extendable_of_perm (g := g) σ
  rw [← mul_inv_cancel_left τ ρ]
  refine mul_mem hτ ?_
  rw [boundaryWord_eq_conjugateProduct]
  refine (isFreeOver_handlePath g _).mem_extendable_of_pure ?_ fun j => ?_
  · rw [MulAut.mul_apply, hρ, MulAut.inv_apply, MulEquiv.symm_apply_eq, hΔ]
  · have := (τ⁻¹).toMonoidHom.map_isConj ((hσ j).trans (hz j).symm)
    simpa using this.symm

end Loops

end FurtherTheory.AGS
