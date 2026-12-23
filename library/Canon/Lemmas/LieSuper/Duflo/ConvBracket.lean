import Canon.Lemmas.LieSuper.Duflo.SignedSwap
import Canon.Lemmas.KashiwaraVergne.Cosimplicial

/-!
# The convolution bracket of maps into a Lie superalgebra

For a Lie superalgebra `g` on `L` and the coalgebra `C = U(h)` of a second Lie superalgebra `h`,
two linear maps `f`, `f' : C → L` have the convolution bracket `c ↦ ∑ [f c', f' c'']`, where
`Δ c = ∑ c' ⊗ c''`.  For even maps the canonical map `ι : g → U(g)` turns it into the commutator
of the convolution algebra of maps `C → U(g)`.
-/

namespace LieSuper

namespace UniversalEnveloping

open scoped TensorProduct

variable {k : Type*} [Field k] {L M : Type*} [AddCommGroup L] [Module k L]
  [AddCommGroup M] [Module k M] (g : LieSuperalgebraB k L) (h : LieSuperalgebraB k M)

/-- The even linear maps from `U(h)` to `g`: those that send even elements to even elements and
odd elements to odd elements. -/
def evenMaps : Submodule k (UniversalEnveloping h →ₗ[k] L) where
  carrier := {f | ∀ (i : ZMod 2) (c : UniversalEnveloping h), c ∈ part h i → f c ∈ g.part i}
  add_mem' := fun hf hf' i c hc => Submodule.add_mem _ (hf i c hc) (hf' i c hc)
  zero_mem' := fun _ _ _ => Submodule.zero_mem _
  smul_mem' := fun r _ hf i c hc => Submodule.smul_mem _ r (hf i c hc)

variable {g h}

/-- An even map intertwines the parity operators. -/
theorem comp_parityHom_of_mem_evenMaps {f : UniversalEnveloping h →ₗ[k] L}
    (hf : f ∈ evenMaps g h) :
    f ∘ₗ (parityHom h).toLinearMap = g.parityOperator ∘ₗ f := by
  ext c
  induction c using induction_of_mem_part with
  | mem i c hc =>
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [parityHom_of_mem hc, parityOperator_apply_of_mem g.part g.isCompl (hf i c hc), map_smul]
  | add c c' hc hc' =>
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_add] at hc hc' ⊢
    rw [hc, hc']

/-- An element on which the parity operator acts by `(-1)^i` is homogeneous of degree `i`. -/
theorem mem_part_of_parityOperator_apply [CharZero k] {i : ZMod 2} {x : L}
    (hx : g.parityOperator x = (-1 : k) ^ i.val • x) : x ∈ g.part i := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem (g := g) x
  rw [map_add, parityOperator_apply_of_mem_zero g.part g.isCompl ha,
    parityOperator_apply_of_mem_one g.part g.isCompl hb] at hx
  have key : ∀ l : ZMod 2, l = 0 ∨ l = 1 := by decide
  rcases key i with rfl | rfl
  · rw [ZMod.val_zero, pow_zero, one_smul] at hx
    have hb0 : (2 : k) • b = 0 := by
      rw [two_smul]
      have := congrArg (fun t => a + b - t) hx
      simp only [sub_self] at this
      rw [← this]
      abel
    have : b = 0 := by
      rcases smul_eq_zero.1 hb0 with h2 | h2
      · exact absurd h2 two_ne_zero
      · exact h2
    rw [this, add_zero]
    exact ha
  · rw [ZMod.val_one, pow_one, neg_one_smul] at hx
    have ha0 : (2 : k) • a = 0 := by
      rw [two_smul]
      have := congrArg (fun t => t + (a + b)) hx
      simp only [neg_add_cancel] at this
      rw [← this]
      abel
    have : a = 0 := by
      rcases smul_eq_zero.1 ha0 with h2 | h2
      · exact absurd h2 two_ne_zero
      · exact h2
    rw [this, zero_add]
    exact hb

/-- A map that intertwines the parity operators is even. -/
theorem mem_evenMaps_of_comp_parityHom [CharZero k] {f : UniversalEnveloping h →ₗ[k] L}
    (hf : f ∘ₗ (parityHom h).toLinearMap = g.parityOperator ∘ₗ f) : f ∈ evenMaps g h := by
  intro i c hc
  apply mem_part_of_parityOperator_apply
  have := LinearMap.congr_fun hf c
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at this
  rw [← this, parityHom_of_mem hc, map_smul]

variable (g) in
/-- The parity operator of a Lie superalgebra preserves the bracket. -/
theorem parityOperator_bracket (a b : L) :
    g.parityOperator (g.bracket a b) = g.bracket (g.parityOperator a) (g.parityOperator b) := by
  have key : ∀ (i j : ZMod 2) (a b : L), a ∈ g.part i → b ∈ g.part j →
      g.parityOperator (g.bracket a b) =
        g.bracket (g.parityOperator a) (g.parityOperator b) := by
    intro i j a b ha hb
    rw [parityOperator_apply_of_mem g.part g.isCompl ha,
      parityOperator_apply_of_mem g.part g.isCompl hb,
      parityOperator_apply_of_mem g.part g.isCompl (g.bracket_mem i j a b ha hb),
      LinearMap.map_smul₂, map_smul, smul_smul, neg_one_pow_val_add, mul_comm]
  obtain ⟨a0, ha0, a1, ha1, rfl⟩ := exists_add_of_mem (g := g) a
  obtain ⟨b0, hb0, b1, hb1, rfl⟩ := exists_add_of_mem (g := g) b
  simp only [map_add, LinearMap.add_apply]
  rw [key 0 0 a0 b0 ha0 hb0, key 0 1 a0 b1 ha0 hb1, key 1 0 a1 b0 ha1 hb0,
    key 1 1 a1 b1 ha1 hb1]

variable (g h)

/-- The **convolution bracket** of two linear maps `f`, `f'` from the coalgebra `U(h)` to a Lie
superalgebra `g`: the map `c ↦ ∑ [f c', f' c'']` for `Δ c = ∑ c' ⊗ c''`. -/
noncomputable def convBracket (f f' : UniversalEnveloping h →ₗ[k] L) :
    UniversalEnveloping h →ₗ[k] L :=
  TensorProduct.lift g.bracket ∘ₗ TensorProduct.map f f' ∘ₗ comul h

/-- The convolution bracket at `c`: `∑ [f c', f' c'']` along the coproduct of `c`. -/
theorem convBracket_apply (f f' : UniversalEnveloping h →ₗ[k] L) (c : UniversalEnveloping h) :
    convBracket g h f f' c = TensorProduct.lift g.bracket (TensorProduct.map f f' (comul h c)) :=
  rfl

variable {g h}

/-- The convolution bracket of two even maps is even. -/
theorem convBracket_mem_evenMaps [CharZero k] {f f' : UniversalEnveloping h →ₗ[k] L}
    (hf : f ∈ evenMaps g h) (hf' : f' ∈ evenMaps g h) :
    convBracket g h f f' ∈ evenMaps g h := by
  apply mem_evenMaps_of_comp_parityHom
  ext c
  have h1 : ∀ t : UniversalEnveloping h ⊗[k] UniversalEnveloping h,
      TensorProduct.lift g.bracket (TensorProduct.map f f'
        (TensorProduct.map (parityHom h).toLinearMap (parityHom h).toLinearMap t)) =
      g.parityOperator (TensorProduct.lift g.bracket (TensorProduct.map f f' t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have ha := LinearMap.congr_fun (comp_parityHom_of_mem_evenMaps hf) a
      have hb := LinearMap.congr_fun (comp_parityHom_of_mem_evenMaps hf') b
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at ha hb
      simp only [TensorProduct.map_tmul, TensorProduct.lift.tmul, AlgHom.toLinearMap_apply]
      rw [ha, hb, parityOperator_bracket]
    | add a b ha hb => simp only [map_add, ha, hb]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, convBracket_apply]
  rw [← map_parityHom_comul, h1]

/-- For even maps `f`, `f'` into `g`, the canonical map to `U(g)` sends the convolution bracket
to the commutator for the convolution product. -/
theorem ι_comp_convBracket {f f' : UniversalEnveloping h →ₗ[k] L}
    (hf : f ∈ evenMaps g h) (hf' : f' ∈ evenMaps g h) :
    ι g ∘ₗ convBracket g h f f' =
      convolve h (ι g ∘ₗ f) (ι g ∘ₗ f') - convolve h (ι g ∘ₗ f') (ι g ∘ₗ f) := by
  have key : ι g ∘ₗ TensorProduct.lift g.bracket ∘ₗ TensorProduct.map f f' =
      LinearMap.mul' k (UniversalEnveloping g) ∘ₗ TensorProduct.map (ι g ∘ₗ f) (ι g ∘ₗ f') -
        LinearMap.mul' k (UniversalEnveloping g) ∘ₗ TensorProduct.map (ι g ∘ₗ f') (ι g ∘ₗ f) ∘ₗ
          signedSwap h := by
    refine tensor_ext_of_mem_part fun i j a b ha hb => ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, TensorProduct.map_tmul,
      TensorProduct.lift.tmul, signedSwap_tmul h ha hb, map_smul, LinearMap.mul'_apply]
    rw [ι_mul_ι (hf i a ha) (hf' j b hb)]
    abel
  ext c
  have := LinearMap.congr_fun key (comul h c)
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, signedSwap_comul] at this
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, convBracket_apply, convolve_apply]
  exact this

variable (g h)

/-- The iterated convolution bracket `[⋯[[ξ y₁, ξ y₂], ξ y₃], ⋯, ξ y_d]` of a family of maps
into a Lie superalgebra along a word `y₁ y₂ ⋯ y_d`; zero for the empty word. -/
noncomputable def brWord {Y : Type*} (ξ : Y → UniversalEnveloping h →ₗ[k] L) :
    List Y → (UniversalEnveloping h →ₗ[k] L)
  | [] => 0
  | y :: w => w.foldl (fun acc z => convBracket g h acc (ξ z)) (ξ y)

variable {g h}

/-- The left-normed bracket of a word with one more letter at the end is the convolution bracket
of the bracket of the word with the value of the last letter. -/
theorem brWord_append_singleton {Y : Type*} (ξ : Y → UniversalEnveloping h →ₗ[k] L)
    (y : Y) (w : List Y) (z : Y) :
    brWord g h ξ (y :: (w ++ [z])) = convBracket g h (brWord g h ξ (y :: w)) (ξ z) := by
  simp only [brWord, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The iterated convolution bracket of even maps is even. -/
theorem brWord_mem_evenMaps [CharZero k] {Y : Type*} {ξ : Y → UniversalEnveloping h →ₗ[k] L}
    (hξ : ∀ y, ξ y ∈ evenMaps g h) (w : List Y) : brWord g h ξ w ∈ evenMaps g h := by
  cases w with
  | nil => exact Submodule.zero_mem _
  | cons y w =>
    induction w using List.reverseRecOn with
    | nil => exact hξ y
    | append_singleton w z ih =>
      rw [brWord_append_singleton]
      exact convBracket_mem_evenMaps ih (hξ z)

/-- The canonical map to `U(g)` sends the iterated convolution bracket of even maps to the
iterated commutator in the convolution algebra. -/
theorem ι_comp_brWord [CharZero k] {Y : Type*} {ξ : Y → UniversalEnveloping h →ₗ[k] L}
    (hξ : ∀ y, ξ y ∈ evenMaps g h) (w : List Y) :
    ι g ∘ₗ brWord g h ξ w =
      (KV.commWord (fun y => WithConv.toConv (ι g ∘ₗ ξ y)) w).ofConv := by
  cases w with
  | nil => simp [brWord, KV.commWord]
  | cons y w =>
    induction w using List.reverseRecOn with
    | nil => simp [brWord, KV.commWord]
    | append_singleton w z ih =>
      rw [brWord_append_singleton,
        ι_comp_convBracket (brWord_mem_evenMaps hξ _) (hξ z), ih]
      simp only [KV.commWord, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl

end UniversalEnveloping

end LieSuper
