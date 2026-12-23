import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.NaturalCocycle

/-!
# Supercohomology classes of natural cocycles

Over a point, the class of every natural cocycle is a multiple of the class whose Majorana layer is
the twist.
-/

open CategoryTheory Simplicial Opposite HigherFusion HigherCat StatementNotions
  Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

namespace NaturalCocycle

variable (Φ Ψ : NaturalCocycle) (X : Superspace.{0})

/-- The Majorana layer becomes trivial when a multiple of the twist is added. -/
theorem exists_majorana_eq_zero : ∃ (k : ℕ) (Ψ : NaturalCocycle),
    (∀ X, Ψ.cls X = Φ.cls X + k • generator.cls X) ∧ ∀ {ι : Type} {γ : ι → ι → ZMod 2},
      (∀ i, γ i i = 0) → (∀ i j, γ i j = γ j i) → (Ψ.val γ).majorana = 0 := by
  let M (a : ZMod 2) := (Φ.val (triangle a)).majorana 0 1 2
  have h0 (z : ZMod 2) : z + z = 0 := CharTwo.add_self_eq_zero z
  have h1 {ι : Type} (c : ZMod 2) (a b d : ι) : twist (fun _ _ : ι => c) a b d = c := by
    simp [twist, h0]
  by_cases h : M 0 = M 1
  · refine ⟨0, Φ.addConst (M 0), fun X => by rw [cls_addConst, zero_smul, add_zero],
      fun {ι γ} hγ hγ' => funext fun a => funext fun b => funext fun d => ?_⟩
    change (Φ.val γ).majorana a b d + twist (fun _ _ => M 0) a b d = 0
    rw [majorana_eq hγ hγ', h1]
    have h2 (z : ZMod 2) : M z = M 0 := by
      have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases this z with rfl | rfl
      exacts [rfl, h.symm]
    exact (congrArg (· + M 0) (h2 _)).trans (h0 _)
  · refine ⟨1, (Φ.add generator).addConst (M 0), fun X => by rw [cls_addConst, cls_add, one_smul],
      fun {ι γ} hγ hγ' => funext fun a => funext fun b => funext fun d => ?_⟩
    change (Φ.val γ).majorana a b d + twist γ a b d + twist (fun _ _ => M 0) a b d = 0
    rw [majorana_eq hγ hγ', h1]
    have h2 (z : ZMod 2) : M z + z + M 0 = 0 := by
      have h3 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      have h4 : ∀ u v : ZMod 2, u ≠ v → v + 1 + u = 0 := by decide
      rcases h3 z with rfl | rfl
      exacts [by rw [add_zero, h0], h4 _ _ h]
    exact h2 _

/-- The Majorana and fermion layers are trivial. -/
def IsPhase : Prop := ∀ {ι : Type} {γ : ι → ι → ZMod 2}, (∀ i, γ i i = 0) →
  (∀ i j, γ i j = γ j i) → (Φ.val γ).majorana = 0 ∧ (Φ.val γ).fermion = 0

/-- The layers below the phases become trivial when a multiple of the twist is added. -/
theorem exists_isPhase : ∃ (k : ℕ) (Ψ : NaturalCocycle), Ψ.IsPhase ∧
    ∀ X, Ψ.cls X = Φ.cls X + k • generator.cls X := by
  obtain ⟨k, Ψ, h, hM⟩ := Φ.exists_majorana_eq_zero
  let N (a b c : ZMod 2) := (Ψ.val (tetrahedron a b c)).fermion 0 1 2 3
  have e : ∀ f : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2, (∀ w, let t := twist (pentachoron w)
      f (t 1 2 3) (t 1 2 4) (t 1 3 4) + f (t 0 2 3) (t 0 2 4) (t 0 3 4) +
        f (t 0 1 3) (t 0 1 4) (t 0 3 4) + f (t 0 1 2) (t 0 1 4) (t 0 2 4) +
        f (t 0 1 2) (t 0 1 3) (t 0 2 3) = 0) →
      (∀ a b c, f a b c = 0) ∨ ∀ a b c, f a b c = c * a + b * (a + b + c) := by
    decide +kernel
  have hN := e N fun w => by
    have h1 := (Ψ.val (pentachoron w)).coboundary_fermion 0 1 2 3 4
    simp only [fermion_eq (pentachoron_self w) (pentachoron_comm w), fermionCoboundary,
      hM (pentachoron_self w) (pentachoron_comm w), Pi.zero_apply, mul_zero] at h1
    exact h1
  rcases hN with hN | hN
  · refine ⟨k, Ψ, fun {ι γ} hγ hγ' => ⟨hM hγ hγ', ?_⟩, h⟩
    funext a b c d
    exact (fermion_eq hγ hγ' a b c d).trans (hN _ _ _)
  · refine ⟨k + 2, (Ψ.add generator).add generator, fun {ι γ} hγ hγ' => ⟨?_, ?_⟩, fun X => ?_⟩
    · funext a b c
      change (Ψ.val γ).majorana a b c + twist γ a b c + twist γ a b c = 0
      rw [hM hγ hγ', add_assoc, CharTwo.add_self_eq_zero]
      rfl
    · funext a b c d
      have h1 : (Ψ.val γ).fermion a b c d = _ := (fermion_eq hγ hγ' a b c d).trans (hN _ _ _)
      change (Ψ.val γ).fermion a b c d + 0 + cupOne (twist γ) (Ψ.val γ).majorana a b c d +
        0 + cupOne (twist γ) (fun a b c => (Ψ.val γ).majorana a b c + twist γ a b c) a b c d = 0
      rw [h1, hM hγ hγ']
      simp only [cupOne, Pi.zero_apply, mul_zero, add_zero, zero_add, twist_eq γ a b c d]
      have h2 : ∀ u v w : ZMod 2, w * u + v * (u + v + w) + (w * u + v * (w + v + u)) = 0 := by
        decide
      exact h2 _ _ _
    · rw [cls_add, cls_add, h, add_smul, two_smul, add_assoc, add_assoc]

/-! ### Phases -/

theorem stack_of_eq_zero {ι : Type} {x y : Supersimplex ι} (h : y.parity = x.parity)
    (hx : x.majorana = 0 ∧ x.fermion = 0) (hy : y.majorana = 0 ∧ y.fermion = 0) :
    ((stack x y h).majorana = 0 ∧ (stack x y h).fermion = 0) ∧
      (stack x y h).phase = x.phase * y.phase := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · funext a b c
    simp [stack, hx, hy]
  · funext a b c d
    simp [stack, hx, hy, cupOne]
  · funext a b c d e
    have h : fermionCoboundary (twist x.parity) 0 = 0 := by
      funext a b c d e
      simp [fermionCoboundary]
    simp [stack, hx, hy, stackRoot, stackExponent, stackSign, h, cupOne, cross, lift_zero,
      root_zero]

/-- The phases as functions of the values of the twist at the first vertex. -/
def phases (w : Fin 6 → ZMod 2) : Additive ℂˣ :=
  .ofMul ((Φ.val (pentachoron w)).phase 0 1 2 3 4)

variable {Φ Ψ X}

theorem IsPhase.exists_eq (h : Φ.IsPhase) : ∃ (g : ZMod 2 → ZMod 2 → ZMod 2 → Additive ℂˣ)
    (u : Additive ℂˣ), (4 : ℤ) • u = 0 ∧
      ∀ w, Φ.phases w = naturalCoboundary g w + multiple (code w) • u := by
  refine exists_eq_naturalCoboundary fun n => ?_
  have hv (i) : hexateron n i i = 0 := by fin_cases i <;> rfl
  have hv' (i j) : hexateron n i j = hexateron n j i := by fin_cases i <;> fin_cases j <;> rfl
  have h1 := (Φ.val (hexateron n)).coboundary_phase 0 1 2 3 4 5
  have h2 : fermionCoboundary (twist (Φ.val (hexateron n)).parity) 0 = 0 := by
    funext a b c d e
    simp [fermionCoboundary]
  simp only [h hv hv', h2] at h1
  have h3 : phaseCoboundary (twist (Φ.val (hexateron n)).parity) 0 0 0 1 2 3 4 5 = 1 := by
    simp [phaseCoboundary, cupOneSelf, cupTwo]
  rw [h3] at h1
  simp only [phase_eq hv hv'] at h1
  exact congrArg Additive.ofMul h1

theorem IsPhase.cls_eq (h : Φ.IsPhase) (h' : Ψ.IsPhase)
    {g : ZMod 2 → ZMod 2 → ZMod 2 → Additive ℂˣ}
    (hg : ∀ w, Φ.phases w = naturalCoboundary g w + Ψ.phases w) : Φ.cls X = Ψ.cls X := by
  refine cls_eq_of_phase X g fun {n γ} hγ hγ' => ?_
  refine Supersimplex.ext ((Φ.parity_eq γ).trans (Ψ.parity_eq γ).symm)
    ((h hγ hγ').1.trans (h' hγ hγ').1.symm) ((h hγ hγ').2.trans (h' hγ hγ').2.symm) ?_
  funext a b c d e
  rw [phase_eq hγ hγ']
  refine Additive.ofMul.injective ((hg _).trans ?_)
  rw [← deltaThree_natural g (twist_eq γ), add_comm]
  exact congrArg (· + _) (congrArg Additive.ofMul (phase_eq hγ hγ' a b c d e).symm)

/-- The natural cocycle with trivial layers. -/
def zero : NaturalCocycle where
  val := zeroWith
  parity_eq _ := rfl
  val_comp _ _ := rfl
  val_translate _ _ := Supersimplex.ext rfl rfl rfl rfl

theorem mk_eq_zero {f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌}
    (h : ∀ {c : SimplexCategoryᵒᵖ} p, value (c := c) f p = zeroWith (value f p).parity) :
    SSet.π₀.mk f = (0 : supercohomologyFour.obj (op X)) := by
  have h1 (a : supercohomologyFour.obj (op X)) : a + a = a → a = 0 := add_eq_left.1
  refine h1 _ ((existsUnique_addCommGroup X).choose_spec.1 f f f fun _ b p => ?_)
  rw [app_eq_value]
  exact isStack_iff.2
    ⟨rfl, ((stack_congr (x := value f p) (h p) rfl).trans (stack_zero (value f p))).symm⟩

theorem cls_zero : zero.cls X = 0 := mk_eq_zero fun _ => Supersimplex.ext rfl rfl rfl rfl

variable (Φ) in
/-- The multiples of a natural cocycle. -/
noncomputable def nsmul : ℕ → NaturalCocycle
  | 0 => zero
  | n + 1 => (nsmul n).add Φ

theorem cls_nsmul (n : ℕ) : (Φ.nsmul n).cls X = n • Φ.cls X := by
  induction n with
  | zero => exact cls_zero.trans (zero_smul _ _).symm
  | succ n ih => rw [nsmul, cls_add, ih, succ_nsmul]

theorem IsPhase.add (h : Φ.IsPhase) (h' : Ψ.IsPhase) :
    (Φ.add Ψ).IsPhase ∧ ∀ w, (Φ.add Ψ).phases w = Φ.phases w + Ψ.phases w := by
  have h1 {ι : Type} (γ : ι → ι → ZMod 2) := (Ψ.parity_eq γ).trans (Φ.parity_eq γ).symm
  refine ⟨fun {ι γ} hγ hγ' => (stack_of_eq_zero (h1 γ) (h hγ hγ') (h' hγ hγ')).1, fun w => ?_⟩
  exact congrArg (fun f => Additive.ofMul (f 0 1 2 3 4)) (stack_of_eq_zero (h1 _)
    (h (pentachoron_self w) (pentachoron_comm w)) (h' (pentachoron_self w) (pentachoron_comm w))).2

theorem IsPhase.nsmul (h : Φ.IsPhase) (n : ℕ) :
    (Φ.nsmul n).IsPhase ∧ ∀ w, (Φ.nsmul n).phases w = n • Φ.phases w := by
  induction n with
  | zero => exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun w => (zero_smul ℕ (Φ.phases w)).symm⟩
  | succ n ih =>
    refine ⟨(IsPhase.add ih.1 h).1, fun w => ?_⟩
    rw [succ_nsmul, ← ih.2]
    exact (IsPhase.add ih.1 h).2 w

/-- Four times the natural cocycle whose Majorana layer is the twist. -/
noncomputable def four : NaturalCocycle := (generator.add generator).add (generator.add generator)

theorem isPhase_four : four.IsPhase := fun {ι γ} _ _ => by
  obtain ⟨h1, h2, -⟩ := sum_self (x := (generator.add generator).val γ)
    (funext fun a => funext fun b => funext fun c => CharTwo.add_self_eq_zero _)
  rw [sum_eq_stack _ _ rfl] at h1 h2
  exact ⟨h1, h2⟩

theorem cls_four : four.cls X = 4 • generator.cls X := by
  rw [four, cls_add, cls_add, ← two_nsmul, ← two_nsmul, ← mul_nsmul]

theorem eight_nsmul_generator (hX : ∀ n, Subsingleton (X.X _⦋n⦌)) (x : X.X _⦋0⦌) :
    8 • generator.cls X ≠ 0 := by
  have h (f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) :
      SSet.π₀.mk (double f) = 2 • (SSet.π₀.mk f : supercohomologyFour.obj (op X)) :=
    ((existsUnique_addCommGroup X).choose_spec.1 _ _ _ fun _ _ _ =>
      isStack_iff.2 ⟨rfl, sum_eq_stack _ _ rfl⟩).symm.trans (two_nsmul _).symm
  refine fun h' => mk_double_twistMap_three hX x ?_
  rw [mk_eq_zero (f := zeroMap X) fun _ => rfl, ← h', cls_generator, h, h, h, ← mul_nsmul,
    ← mul_nsmul]
  rfl

theorem naturalCoboundary_add (g g' : ZMod 2 → ZMod 2 → ZMod 2 → Additive ℂˣ) (n : ℤ) (w) :
    naturalCoboundary (g + n • g') w = naturalCoboundary g w + n • naturalCoboundary g' w := by
  simp only [naturalCoboundary, Pi.add_apply, Pi.smul_apply]
  module

theorem exists_nsmul_eq {u v : Additive ℂˣ} (hu : (4 : ℤ) • u = 0) (hv : (4 : ℤ) • v = 0)
    (h : (2 : ℤ) • v ≠ 0) : ∃ l : ℕ, l • v = u := by
  have h1 : orderOf v.toMul = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) h hv
  obtain ⟨l, -, hl⟩ := (IsPrimitiveRoot.coe_units_iff.2
    (h1 ▸ IsPrimitiveRoot.orderOf v.toMul)).eq_pow_of_pow_eq_one (ξ := (u.toMul : ℂ))
      (congrArg Units.val hu)
  exact ⟨l, Units.ext hl⟩

theorem exists_cls_eq (hX : ∀ n, Subsingleton (X.X _⦋n⦌)) (x : X.X _⦋0⦌) :
    ∃ n : ℤ, Φ.cls X = n • generator.cls X := by
  obtain ⟨k, Ψ, h, hk⟩ := Φ.exists_isPhase
  obtain ⟨g, u, hu, hg⟩ := h.exists_eq
  obtain ⟨g', v, hv, hg'⟩ := isPhase_four.exists_eq
  have h2 : (2 : ℤ) • v ≠ 0 := fun h0 => by
    refine eight_nsmul_generator hX x ?_
    have h3 : (four.nsmul 2).cls X = zero.cls X := by
      refine IsPhase.cls_eq (isPhase_four.nsmul 2).1 (fun _ _ => ⟨rfl, rfl⟩) (g := 0 + (2 : ℤ) • g')
        fun w => ?_
      have h4 : naturalCoboundary (0 : ZMod 2 → ZMod 2 → ZMod 2 → Additive ℂˣ) w = 0 := by
        simp [naturalCoboundary]
      rw [(isPhase_four.nsmul 2).2, hg', naturalCoboundary_add, h4, show zero.phases w = 0 from rfl]
      linear_combination (norm := module) multiple (code w) • h0
    rw [cls_nsmul, cls_four, cls_zero, ← mul_nsmul] at h3
    exact h3
  obtain ⟨l, hl⟩ := exists_nsmul_eq hu hv h2
  refine ⟨4 * l - k, ?_⟩
  have h3 : Ψ.cls X = (four.nsmul l).cls X := by
    refine IsPhase.cls_eq h (isPhase_four.nsmul l).1 (g := g + (-l : ℤ) • g') fun w => ?_
    rw [(isPhase_four.nsmul l).2, hg, hg', naturalCoboundary_add, ← hl]
    module
  rw [cls_nsmul, cls_four, hk] at h3
  rw [eq_sub_of_add_eq h3]
  module

end NaturalCocycle

end FurtherProofs.EmergentFermions
