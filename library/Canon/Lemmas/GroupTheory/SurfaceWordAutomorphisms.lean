/-
Elementary automorphisms of a free group that fix the surface word, with their symplectic action.
-/
import Canon.Lemmas.GroupTheory.JohnsonTrilinear
import Canon.Lemmas.List.ProdAdjacent
import Canon.Lemmas.Surface.SurfaceRelator

/-!
# Automorphisms that fix the surface word

Nielsen moves of the free group on `a i`, `b i` that fix `[a 0, b 0] ⋯ [a (g - 1), b (g - 1)]`:
the two twists in a handle, the exchange of two neighbouring handles, a mixing of the first two
handles, and an automorphism trivial on `H` that moves the first two handles by commutators.

## Main results

* `Surface.Johnson.exists_twist_left`, `Surface.Johnson.exists_twist_right`: the twists.
* `Surface.Johnson.exists_swap`: the exchange.
* `Surface.Johnson.exists_mixing`: the mixing.
* `Surface.Johnson.exists_seed`: the automorphism with displacement `trilinear a₀ b₀ b₁`.
-/

open scoped commutatorElement IsMulCommutative

noncomputable section

namespace Surface.Johnson

variable {g n : ℕ}

/-- The generator `a i`. -/
abbrev genA (i : Fin g) : FreeGroup (Fin g ⊕ Fin g) := FreeGroup.of (Sum.inl i)

/-- The generator `b i`. -/
abbrev genB (i : Fin g) : FreeGroup (Fin g ⊕ Fin g) := FreeGroup.of (Sum.inr i)

/-- The stabiliser of the surface word. -/
abbrev wordStabilizer (g : ℕ) : Subgroup (MulAut (FreeGroup (Fin g ⊕ Fin g))) :=
  MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g)

/-- An automorphism that fixes the product of the commutators fixes the word. -/
theorem mem_wordStabilizer {α : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    (h : (List.ofFn fun i => ⁅α (genA i), α (genB i)⁆).prod =
      (List.ofFn fun i => ⁅genA i, genB i⁆).prod) : α ∈ wordStabilizer g := by
  rw [MulAction.mem_stabilizer_iff, MulAut.smul_def]
  simp only [surfaceRelator, ← commutatorElement_def, map_list_prod, List.map_ofFn,
    Function.comp_def, map_commutatorElement]
  exact h

/-- An automorphism that changes only two neighbouring handles, keeping the product of their
commutators, fixes the word. -/
theorem mem_wordStabilizer_of_adjacent {α : MulAut (FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)))}
    (k : Fin n) (hne : ∀ j, j ≠ k.castSucc → j ≠ k.succ →
      α (genA j) = genA j ∧ α (genB j) = genB j)
    (hk : ⁅α (genA k.castSucc), α (genB k.castSucc)⁆ * ⁅α (genA k.succ), α (genB k.succ)⁆ =
      ⁅genA k.castSucc, genB k.castSucc⁆ * ⁅genA k.succ, genB k.succ⁆) :
    α ∈ wordStabilizer (n + 1) :=
  mem_wordStabilizer (List.prod_ofFn_eq_of_adjacent _ _ k
    (fun j h h' => by rw [(hne j h h').1, (hne j h h').2]) hk)

/-- The automorphism given by images of the generators and of the inverse. -/
def autOfImages (f f' : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g))
    (h : ∀ x, FreeGroup.lift f' (f x) = FreeGroup.of x)
    (h' : ∀ x, FreeGroup.lift f (f' x) = FreeGroup.of x) : MulAut (FreeGroup (Fin g ⊕ Fin g)) :=
  (FreeGroup.lift f).toMulEquiv (FreeGroup.lift f')
    (FreeGroup.ext_hom _ _ fun x => by simp [h x])
    (FreeGroup.ext_hom _ _ fun x => by simp [h' x])

@[simp] theorem autOfImages_of {f f' : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g)}
    {h : ∀ x, FreeGroup.lift f' (f x) = FreeGroup.of x}
    {h' : ∀ x, FreeGroup.lift f (f' x) = FreeGroup.of x} (x : Fin g ⊕ Fin g) :
    autOfImages f f' h h' (FreeGroup.of x) = f x := by
  simp [autOfImages]

theorem linMap_single (β : MulAut (FreeGroup (Fin g ⊕ Fin g))) (x : Fin g ⊕ Fin g) :
    FreeGroup.linMap β.toMonoidHom (Finsupp.single x 1) = expo (β (FreeGroup.of x)) := by
  simp [FreeGroup.linMap]

/-- The action of `β` on `H` preserves the form. -/
abbrev PreservesForm (β : MulAut (FreeGroup (Fin g ⊕ Fin g))) : Prop :=
  ∀ p q, form (FreeGroup.linMap β.toMonoidHom (Finsupp.single p 1))
    (FreeGroup.linMap β.toMonoidHom (Finsupp.single q 1)) = Matrix.J (Fin g) ℤ p q

theorem J_entries (i j : Fin g) :
    Matrix.J (Fin g) ℤ (.inl i) (.inl j) = 0 ∧ Matrix.J (Fin g) ℤ (.inr i) (.inr j) = 0 ∧
      Matrix.J (Fin g) ℤ (.inl i) (.inr j) = (if i = j then -1 else 0) ∧
      Matrix.J (Fin g) ℤ (.inr i) (.inl j) = (if i = j then 1 else 0) := by
  simp [Matrix.J, Matrix.one_apply, apply_ite Neg.neg]

/-- The twist `a i ↦ a i b i`. -/
theorem exists_twist_left (i : Fin g) :
    ∃ β ∈ wordStabilizer g, PreservesForm β ∧
      FreeGroup.linMap β.toMonoidHom (Finsupp.single (.inl i) 1) =
          Finsupp.single (.inl i) 1 + Finsupp.single (.inr i) 1 ∧
        ∀ x, x ≠ .inl i →
          FreeGroup.linMap β.toMonoidHom (Finsupp.single x 1) = Finsupp.single x 1 := by
  let f : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g) := fun x =>
    if x = .inl i then genA i * genB i else FreeGroup.of x
  let f' : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g) := fun x =>
    if x = .inl i then genA i * (genB i)⁻¹ else FreeGroup.of x
  let β := autOfImages f f' (fun x => by by_cases hx : x = .inl i <;> simp [f, f', hx])
    (fun x => by by_cases hx : x = .inl i <;> simp [f, f', hx])
  have hlin : ∀ x, FreeGroup.linMap β.toMonoidHom (Finsupp.single x 1) =
      Finsupp.single x 1 + (if x = .inl i then (1 : ℤ) else 0) • Finsupp.single (.inr i) 1 := by
    intro x
    rw [linMap_single]
    by_cases hx : x = .inl i <;> simp [β, f, hx]
  refine ⟨β, mem_wordStabilizer ?_, fun p q => ?_, by rw [hlin]; simp, fun x hx => by
    rw [hlin]; simp [hx]⟩
  · congr 1
    refine List.ofFn_inj.2 (funext fun j => ?_)
    by_cases hj : j = i <;> simp [β, f, hj, commutatorElement_def, mul_assoc]
  · rw [hlin, hlin]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, form_single,
      smul_eq_mul]
    rcases p with p | p <;> rcases q with q | q <;> by_cases hp : p = i <;> by_cases hq : q = i <;>
      simp [hp, hq, J_entries, Ne.symm]

/-- The twist `b i ↦ b i a i`. -/
theorem exists_twist_right (i : Fin g) :
    ∃ β ∈ wordStabilizer g, PreservesForm β ∧
      FreeGroup.linMap β.toMonoidHom (Finsupp.single (.inr i) 1) =
          Finsupp.single (.inr i) 1 + Finsupp.single (.inl i) 1 ∧
        ∀ x, x ≠ .inr i →
          FreeGroup.linMap β.toMonoidHom (Finsupp.single x 1) = Finsupp.single x 1 := by
  let f : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g) := fun x =>
    if x = .inr i then genB i * genA i else FreeGroup.of x
  let f' : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g) := fun x =>
    if x = .inr i then genB i * (genA i)⁻¹ else FreeGroup.of x
  let β := autOfImages f f' (fun x => by by_cases hx : x = .inr i <;> simp [f, f', hx])
    (fun x => by by_cases hx : x = .inr i <;> simp [f, f', hx])
  have hlin : ∀ x, FreeGroup.linMap β.toMonoidHom (Finsupp.single x 1) =
      Finsupp.single x 1 + (if x = .inr i then (1 : ℤ) else 0) • Finsupp.single (.inl i) 1 := by
    intro x
    rw [linMap_single]
    by_cases hx : x = .inr i <;> simp [β, f, hx, add_comm]
  refine ⟨β, mem_wordStabilizer ?_, fun p q => ?_, by rw [hlin]; simp, fun x hx => by
    rw [hlin]; simp [hx]⟩
  · congr 1
    refine List.ofFn_inj.2 (funext fun j => ?_)
    by_cases hj : j = i <;> simp [β, f, hj, commutatorElement_def, mul_assoc]
  · rw [hlin, hlin]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, form_single,
      smul_eq_mul]
    rcases p with p | p <;> rcases q with q | q <;> by_cases hp : p = i <;> by_cases hq : q = i <;>
      simp [hp, hq, J_entries, Ne.symm]

/-- The exchange of two handles `p` and `q`, the second conjugated by the commutator of the
first. -/
theorem exists_exchange {p q : Fin g} (hpq : p ≠ q) :
    ∃ β : MulAut (FreeGroup (Fin g ⊕ Fin g)),
      β (genA p) = ⁅genA p, genB p⁆ * genA q * ⁅genA p, genB p⁆⁻¹ ∧
      β (genB p) = ⁅genA p, genB p⁆ * genB q * ⁅genA p, genB p⁆⁻¹ ∧
      β (genA q) = genA p ∧ β (genB q) = genB p ∧
      ∀ j, j ≠ p → j ≠ q → β (genA j) = genA j ∧ β (genB j) = genB j := by
  have hqp := hpq.symm
  let f : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g) := Sum.elim
    (fun j => if j = p then ⁅genA p, genB p⁆ * genA q * ⁅genA p, genB p⁆⁻¹
      else if j = q then genA p else genA j)
    (fun j => if j = p then ⁅genA p, genB p⁆ * genB q * ⁅genA p, genB p⁆⁻¹
      else if j = q then genB p else genB j)
  let f' : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g) := Sum.elim
    (fun j => if j = p then genA q
      else if j = q then ⁅genA q, genB q⁆⁻¹ * genA p * ⁅genA q, genB q⁆ else genA j)
    (fun j => if j = p then genB q
      else if j = q then ⁅genA q, genB q⁆⁻¹ * genB p * ⁅genA q, genB q⁆ else genB j)
  let β := autOfImages f f'
    (fun x => by
      rcases x with j | j
      all_goals by_cases h : j = p
      all_goals try by_cases h' : j = q
      all_goals
        simp [f, f', h, h', hqp, map_commutatorElement, mul_assoc]
      all_goals simp [commutatorElement_def, mul_assoc])
    (fun x => by
      rcases x with j | j
      all_goals by_cases h : j = p
      all_goals try by_cases h' : j = q
      all_goals
        simp [f, f', h, h', hqp, map_commutatorElement, mul_assoc]
      all_goals simp [commutatorElement_def, mul_assoc])
  refine ⟨β, ?_, ?_, ?_, ?_, fun j h h' => ?_⟩ <;> simp [β, f, *]

/-- The exchange of the handles `k` and `k + 1`. -/
theorem exists_swap (k : Fin n) :
    ∃ β ∈ wordStabilizer (n + 1), PreservesForm β ∧ ∀ x,
      FreeGroup.linMap β.toMonoidHom (Finsupp.single x 1) =
        Finsupp.single (Sum.map (Equiv.swap k.castSucc k.succ) (Equiv.swap k.castSucc k.succ) x)
          1 := by
  obtain ⟨β, hAp, hBp, hAq, hBq, hne⟩ :=
    exists_exchange (Fin.castSucc_lt_succ (i := k)).ne
  have hlin : ∀ x, FreeGroup.linMap β.toMonoidHom (Finsupp.single x 1) =
      Finsupp.single (Sum.map (Equiv.swap k.castSucc k.succ) (Equiv.swap k.castSucc k.succ) x)
        1 := by
    intro x
    rw [linMap_single]
    rcases x with j | j
    all_goals
      rcases (by tauto : j = k.castSucc ∨ j = k.succ ∨ (j ≠ k.castSucc ∧ j ≠ k.succ)) with
        rfl | rfl | ⟨h, h'⟩
    · simp [hAp, commutatorElement_def]
    · simp [hAq]
    · simp [(hne j h h').1, Equiv.swap_apply_of_ne_of_ne h h']
    · simp [hBp, commutatorElement_def]
    · simp [hBq]
    · simp [(hne j h h').2, Equiv.swap_apply_of_ne_of_ne h h']
  refine ⟨β, mem_wordStabilizer_of_adjacent k hne ?_, fun x y => ?_, hlin⟩
  · rw [hAp, hBp, hAq, hBq]
    simp only [commutatorElement_def]
    group
  · rw [hlin, hlin, form_single]
    rcases x with x | x <;> rcases y with y | y <;>
      simp [J_entries, (Equiv.swap k.castSucc k.succ).injective.eq_iff]

/-- The mixing of the first two handles, with `b 0 ↦ e b 0` for an `e` with exponents
`a 1 - a 0`. -/
theorem exists_mixing (n : ℕ) :
    ∃ β ∈ wordStabilizer (n + 2), PreservesForm β ∧
      FreeGroup.linMap β.toMonoidHom (Finsupp.single (.inr 0) 1) =
          Finsupp.single (.inr 0) 1 + (Finsupp.single (.inl 1) 1 - Finsupp.single (.inl 0) 1) ∧
        ∀ x, x ≠ .inr 0 → x ≠ .inr 1 →
          FreeGroup.linMap β.toMonoidHom (Finsupp.single x 1) = Finsupp.single x 1 := by
  let e : FreeGroup (Fin (n + 2) ⊕ Fin (n + 2)) := genB 0 * (genA 0)⁻¹ * (genB 0)⁻¹ * genA 1
  let f : Fin (n + 2) ⊕ Fin (n + 2) → FreeGroup (Fin (n + 2) ⊕ Fin (n + 2)) := Sum.elim
    (fun j => if j = 1 then e * genA 1 * e⁻¹ else genA j)
    (fun j => if j = 0 then e * genB 0 else if j = 1 then genB 1 * e⁻¹ else genB j)
  let f' : Fin (n + 2) ⊕ Fin (n + 2) → FreeGroup (Fin (n + 2) ⊕ Fin (n + 2)) := Sum.elim
    (fun j => if j = 1 then e⁻¹ * genA 1 * e else genA j)
    (fun j => if j = 0 then e⁻¹ * genB 0 else if j = 1 then genB 1 * e else genB j)
  let β := autOfImages f f'
    (fun x => by
      rcases x with j | j
      all_goals
        rcases (by tauto : j = 0 ∨ j = 1 ∨ (j ≠ 0 ∧ j ≠ 1)) with rfl | rfl | ⟨h, h'⟩
      all_goals simp [f, f', e, *]
      all_goals group)
    (fun x => by
      rcases x with j | j
      all_goals
        rcases (by tauto : j = 0 ∨ j = 1 ∨ (j ≠ 0 ∧ j ≠ 1)) with rfl | rfl | ⟨h, h'⟩
      all_goals simp [f, f', e, *]
      all_goals group)
  have hlin : ∀ x, FreeGroup.linMap β.toMonoidHom (Finsupp.single x 1) =
      Finsupp.single x 1 + (if x = .inr 0 then 1 else if x = .inr 1 then -1 else (0 : ℤ)) •
        (Finsupp.single (.inl 1) 1 - Finsupp.single (.inl 0) 1) := by
    intro x
    rw [linMap_single]
    rcases x with j | j
    all_goals
      rcases (by tauto : j = 0 ∨ j = 1 ∨ (j ≠ 0 ∧ j ≠ 1)) with rfl | rfl | ⟨h, h'⟩
    all_goals simp [β, f, e, *]
    all_goals abel
  refine ⟨β, mem_wordStabilizer_of_adjacent 0 (fun j h h' => ?_) ?_, fun x y => ?_,
    by rw [hlin]; simp, fun x h h' => by rw [hlin]; simp [h, h']⟩
  · simp [β, f, show j ≠ 0 from h, show j ≠ 1 from h']
  · simp only [β, autOfImages_of, f, e, Sum.elim_inl, Sum.elim_inr, Fin.castSucc_zero,
      Fin.succ_zero_eq_one, if_pos, zero_ne_one, one_ne_zero, if_false, commutatorElement_def]
    group
  · have hd : ∀ x : Fin (n + 2) ⊕ Fin (n + 2),
        form (Finsupp.single x 1) (Finsupp.single (.inl 1) 1 - Finsupp.single (.inl 0) 1) =
          -(if x = .inr 0 then 1 else if x = .inr 1 then -1 else (0 : ℤ)) ∧
        form (Finsupp.single (.inl 1) 1 - Finsupp.single (.inl 0) 1) (Finsupp.single x 1) =
          if x = .inr 0 then 1 else if x = .inr 1 then -1 else (0 : ℤ) := by
      intro x
      rcases x with j | j
      all_goals
        rcases (by tauto : j = 0 ∨ j = 1 ∨ (j ≠ 0 ∧ j ≠ 1)) with rfl | rfl | ⟨h, h'⟩
      all_goals simp [form_single, J_entries, Ne.symm, *]
    have hdd : form (g := n + 2) (Finsupp.single (.inl 1) 1 - Finsupp.single (.inl 0) 1)
        (Finsupp.single (.inl 1) 1 - Finsupp.single (.inl 0) 1) = 0 := by
      simp [form_single, J_entries]
    obtain ⟨hx, -⟩ := hd x
    obtain ⟨-, hy⟩ := hd y
    rw [hlin, hlin]
    generalize (if x = .inr 0 then 1 else if x = .inr 1 then -1 else (0 : ℤ)) = a at hx ⊢
    generalize (if y = .inr 0 then 1 else if y = .inr 1 then -1 else (0 : ℤ)) = b at hy ⊢
    generalize Finsupp.single (Sum.inl (1 : Fin (n + 2))) (1 : ℤ) -
      Finsupp.single (.inl 0) 1 = d at hx hy hdd ⊢
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hx, hy, hdd, form_single]
    ring

/-- The automorphism that conjugates the first handle by `w = [a 0, b 0] a 1 b 1 (a 1)⁻¹` and
multiplies `a 1` by `[a 0, b 0]` is displaced by `trilinear (a 0) (b 0) (b 1)`. -/
theorem exists_seed (n : ℕ) :
    ∃ α ∈ wordStabilizer (n + 2), IsDisplacement α (trilinear (g := n + 2)
      (Finsupp.single (.inl (0 : Fin (n + 2))) 1) (Finsupp.single (.inr (0 : Fin (n + 2))) 1)
      (Finsupp.single (.inr (1 : Fin (n + 2))) 1)) := by
  obtain ⟨u, hu0⟩ : ∃ u : FreeGroup (Fin (n + 2) ⊕ Fin (n + 2)),
      u = ⁅genA (0 : Fin (n + 2)), genB (0 : Fin (n + 2))⁆ := ⟨_, rfl⟩
  obtain ⟨w, hw0⟩ : ∃ w, w = u * genA 1 * genB 1 * (genA 1)⁻¹ := ⟨_, rfl⟩
  let f : Fin (n + 2) ⊕ Fin (n + 2) → FreeGroup (Fin (n + 2) ⊕ Fin (n + 2)) := Sum.elim
    (fun j => if j = 0 then w * genA 0 * w⁻¹ else if j = 1 then u * genA 1 else genA j)
    (fun j => if j = 0 then w * genB 0 * w⁻¹ else genB j)
  let f' : Fin (n + 2) ⊕ Fin (n + 2) → FreeGroup (Fin (n + 2) ⊕ Fin (n + 2)) := Sum.elim
    (fun j => if j = 0 then w⁻¹ * genA 0 * w else if j = 1 then w⁻¹ * u⁻¹ * w * genA 1 else genA j)
    (fun j => if j = 0 then w⁻¹ * genB 0 * w else genB j)
  have hu : FreeGroup.lift f u = w * u * w⁻¹ := by
    conv_lhs => rw [hu0]
    rw [map_commutatorElement, hu0, conjugate_commutatorElement]
    simp [f]
  have hu' : FreeGroup.lift f' u = w⁻¹ * u * w := by
    conv_lhs => rw [hu0]
    have hc := conjugate_commutatorElement (genA (0 : Fin (n + 2))) (genB 0) w⁻¹
    rw [inv_inv, ← hu0] at hc
    rw [map_commutatorElement, hc]
    simp [f']
  have hw : FreeGroup.lift f w = w := by
    have h : FreeGroup.lift f w = FreeGroup.lift f u * (u * genA 1) * genB 1 * (u * genA 1)⁻¹ := by
      conv_lhs => rw [hw0]
      simp [f, mul_assoc]
    rw [h, hu]
    simp [hw0, mul_assoc]
  have hw' : FreeGroup.lift f' w = w := by
    have h : FreeGroup.lift f' w = FreeGroup.lift f' u * (w⁻¹ * u⁻¹ * w * genA 1) * genB 1 *
        (w⁻¹ * u⁻¹ * w * genA 1)⁻¹ := by
      conv_lhs => rw [hw0]
      simp [f', mul_assoc]
    rw [h, hu']
    simp [hw0, mul_assoc]
  let α := autOfImages f f'
    (fun x => by
      rcases x with j | j
      all_goals
        rcases (by tauto : j = 0 ∨ j = 1 ∨ (j ≠ 0 ∧ j ≠ 1)) with rfl | rfl | ⟨h, h'⟩
      · simp [f, hw']
        simp [f', mul_assoc]
      · simp [f, hu']
        simp [f', mul_assoc]
      · simp [f, f', h, h']
      · simp [f, hw']
        simp [f', mul_assoc]
      · simp [f, f']
      · simp [f, f', h])
    (fun x => by
      rcases x with j | j
      all_goals
        rcases (by tauto : j = 0 ∨ j = 1 ∨ (j ≠ 0 ∧ j ≠ 1)) with rfl | rfl | ⟨h, h'⟩
      · simp [f', hw]
        simp [f, mul_assoc]
      · simp [f', hu, hw]
        simp [f, mul_assoc]
      · simp [f, f', h, h']
      · simp [f', hw]
        simp [f, mul_assoc]
      · simp [f, f']
      · simp [f, f', h])
  refine ⟨α, mem_wordStabilizer_of_adjacent 0 (fun j h h' => ?_) ?_,
    isDisplacement_of_generators fun x => ?_⟩
  · simp [α, f, show j ≠ 0 from h, show j ≠ 1 from h']
  · have e₁ : α (genA 0) = w * genA 0 * w⁻¹ := by simp [α, f]
    have e₂ : α (genB 0) = w * genB 0 * w⁻¹ := by simp [α, f]
    have e₃ : α (genA 1) = u * genA 1 := by simp [α, f]
    have e₄ : α (genB 1) = genB 1 := by simp [α, f]
    rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, e₁, e₂, e₃, e₄,
      ← conjugate_commutatorElement, ← hu0]
    rw [commutatorElement_def (u * genA 1), commutatorElement_def (genA (1 : Fin (n + 2)))]
    simp [hw0, mul_assoc]
  · have key : ∀ a : FreeGroup (Fin (n + 2) ⊕ Fin (n + 2)),
        cls (w * a * w⁻¹) =
          val (bracket (Finsupp.single (.inr 1) 1) (expo a)) * cls a := fun a => by
      rw [show w * a * w⁻¹ = ⁅w, a⁆ * a by simp [commutatorElement_def], map_mul, cls_commutator]
      simp [hw0, hu0, commutatorElement_def]
    refine ⟨?_, ?_⟩
    · rcases x with j | j
      all_goals
        rcases (by tauto : j = 0 ∨ j = 1 ∨ (j ≠ 0 ∧ j ≠ 1)) with rfl | rfl | ⟨h, h'⟩
      · simp [α, f]
      · simp [α, f, hu0, commutatorElement_def]
      · simp [α, f, h, h']
      · simp [α, f]
      · simp [α, f]
      · simp [α, f, h]
    · rcases x with j | j
      all_goals
        rcases (by tauto : j = 0 ∨ j = 1 ∨ (j ≠ 0 ∧ j ≠ 1)) with rfl | rfl | ⟨h, h'⟩
      · simp [α, f, key, trilinear, form_single, J_entries]
      · rw [show α (genA 1) = u * genA 1 by simp [α, f], map_mul, hu0, cls_commutator]
        simp [trilinear, form_single, J_entries]
      · simp [α, f, h, h', trilinear, form_single, J_entries, Ne.symm h, Ne.symm h']
        exact (one_mul _).symm
      · rw [show α (genB 0) = w * genB 0 * w⁻¹ by simp [α, f], key, expo_of,
          bracket_single_comm (.inr 0) (.inr 1)]
        simp [trilinear, form_single, J_entries]
      · simp [α, f, trilinear, form_single, J_entries]
        exact (one_mul _).symm
      · simp [α, f, h, trilinear, form_single, J_entries, Ne.symm h]
        exact (one_mul _).symm

end Surface.Johnson
