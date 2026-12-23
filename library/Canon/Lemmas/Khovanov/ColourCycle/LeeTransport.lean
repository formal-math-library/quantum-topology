/-
Lee's complex with complex coefficients in colour coordinates.
-/
import Canon.Khovanov.LeeSpectralSequence
import Canon.Lemmas.Khovanov.ColourCycle.Points
import Canon.Lemmas.Lee.ThinDiagonals
import Mathlib.Algebra.BigOperators.Field

/-!
# The colour coordinates of a chain of Lee's complex

* `KhovanovB.ColourCycle.decode`: the values at the colourings of the points of a chain of Lee's
  complex with complex coefficients; it is injective.
* `KhovanovB.ColourCycle.mem_fil_decode`, `KhovanovB.ColourCycle.exists_decode_eq`: the chains of
  degree at least `M` on the circles of a state.
* `KhovanovB.ColourCycle.decode_complexLee`: Lee's differential becomes the local sum over the
  crossings.
* `KhovanovB.ColourCycle.exists_eq_sum_repr`: a complex chain as a combination of rational ones.
-/

noncomputable section

namespace KhovanovB

namespace ColourCycle

open Equiv Diagram LeeCube Finset

variable {D : PD}

/-- Lee's differential with complex coefficients. -/
def complexLee (D : PD) : (EnhancedState D → ℂ) →ₗ[ℂ] (EnhancedState D → ℂ) :=
  Matrix.vecMulLinear (Matrix.of fun x y => (leeIncidence D x y : ℂ))

/-- Lee's differential with complex coefficients, entry by entry. -/
theorem complexLee_apply (f : EnhancedState D → ℂ) (y : EnhancedState D) :
    complexLee D f y = ∑ x, f x * (leeIncidence D x y : ℂ) :=
  rfl

/-- A rational functional commutes with Lee's differential. -/
theorem map_complexLee (φ : ℂ →ₗ[ℚ] ℚ) (f : EnhancedState D → ℂ) :
    (fun y => φ (complexLee D f y)) = leeDifferential D fun x => φ (f x) := by
  funext y
  rw [complexLee_apply, map_sum, leeDifferential_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [show f x * (leeIncidence D x y : ℂ) = (leeIncidence D x y : ℚ) • f x by
    rw [Rat.smul_def, Rat.cast_intCast, mul_comm], map_smul, smul_eq_mul, mul_comm]

/-- Lee's differential of a rational chain. -/
theorem complexLee_cast (f : EnhancedState D → ℚ) :
    (complexLee D fun x => (f x : ℂ)) = fun y => (leeDifferential D f y : ℂ) := by
  funext y
  simp [complexLee_apply, leeDifferential_apply]

/-- Lee's differential with complex coefficients squares to zero. -/
theorem complexLee_complexLee (f : EnhancedState D → ℂ) :
    complexLee D (complexLee D f) = 0 := by
  have h : ∀ x y, ∑ w, (leeIncidence D x w : ℚ) * (leeIncidence D w y : ℚ) = 0 := fun x y => by
    have e := congrFun (LinearMap.congr_fun (leeDifferential_comp_leeDifferential D)
      (Pi.single x 1)) y
    simpa [leeDifferential_apply, Pi.single_apply] using e
  funext y
  simp only [complexLee_apply, sum_mul, Pi.zero_apply]
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  rw [sum_congr rfl fun w _ => mul_assoc (f x) _ _, ← mul_sum]
  have e : ((∑ w, (leeIncidence D x w : ℚ) * (leeIncidence D w y : ℚ) : ℚ) : ℂ) = 0 := by
    rw [h, Rat.cast_zero]
  push_cast at e
  rw [e, mul_zero]

/-- Lee's differential of a combination of rational chains. -/
theorem complexLee_sum {ι : Type*} (t : Finset ι) (r : ι → ℂ) (g : ι → EnhancedState D → ℚ)
    (y : EnhancedState D) :
    complexLee D (fun x => ∑ i ∈ t, r i * (g i x : ℂ)) y =
      ∑ i ∈ t, r i * (leeDifferential D (g i) y : ℂ) := by
  simp only [complexLee_apply, leeDifferential_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
    sum_mul, mul_sum, mul_assoc]
  exact sum_comm

/-- A complex chain is a combination of rational ones, through the coordinates in a basis of `ℂ`
over `ℚ`. -/
theorem exists_eq_sum_repr {ι : Type*} (B : Module.Basis ι ℚ ℂ) {X : Type*} [Fintype X]
    (z : X → ℂ) :
    ∃ t : Finset ι, ∀ x, ∑ i ∈ t, B i * (B.repr (z x) i : ℂ) = z x := by
  classical
  refine ⟨univ.biUnion fun x => (B.repr (z x)).support, fun x => ?_⟩
  conv_rhs => rw [← B.linearCombination_repr (z x), Finsupp.linearCombination_apply, Finsupp.sum]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (sum_subset
    (subset_biUnion_of_mem (fun x => (B.repr (z x)).support) (mem_univ x))
    fun i _ hi => by rw [Finsupp.notMem_support_iff.1 hi, zero_smul]).symm
  rw [Rat.smul_def, mul_comm]

/-- A functional over `ℚ` with value `1` at `1`. -/
theorem exists_functional_one : ∃ φ : ℂ →ₗ[ℚ] ℚ, φ 1 = 1 := by
  obtain ⟨φ, hφ, -⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule ℚ ℂ))
    (v := (1 : ℂ)) (by simp)
  exact ⟨(φ 1)⁻¹ • φ, by simp [hφ]⟩

variable {α : Type*} [Fintype α] [DecidableEq α] (Q : Points D α) (hl : D.loops = 0)

/-- A chosen point on every circle. -/
def circlePoint (s : D.State) : D.Circle s → α :=
  Function.surjInv (circle_surjective Q hl s)

/-- The colour coordinates of a chain. -/
def decode : (EnhancedState D → ℂ) →ₗ[ℂ] (D.State → (α → Bool) → ℂ) where
  toFun f s := {κ | Invariant (Q.perm s) κ}.indicator fun κ =>
    (∑ ε : D.Circle s → Bool, f ⟨s, ε⟩ * (chi ε (κ ∘ circlePoint Q hl s) : ℂ)) /
      ∏ C, root (κ (circlePoint Q hl s C))
  map_add' f g := by
    funext s κ
    by_cases hκ : Invariant (Q.perm s) κ
    · simp [Set.indicator_of_mem (show κ ∈ {κ | Invariant (Q.perm s) κ} from hκ), add_mul,
        sum_add_distrib, add_div]
    · simp [Set.indicator_of_notMem (show κ ∉ {κ | Invariant (Q.perm s) κ} from hκ)]
  map_smul' r f := by
    funext s κ
    by_cases hκ : Invariant (Q.perm s) κ
    · simp [Set.indicator_of_mem (show κ ∈ {κ | Invariant (Q.perm s) κ} from hκ), mul_assoc,
        ← mul_sum, mul_div_assoc]
    · simp [Set.indicator_of_notMem (show κ ∉ {κ | Invariant (Q.perm s) κ} from hκ)]

omit [DecidableEq α] in
/-- A colouring of the circles is invariant on the points. -/
theorem invariant_comp_circle (s : D.State) (κ : D.Circle s → Bool) :
    Invariant (Q.perm s) (κ ∘ circle Q s) := fun p =>
  congrArg κ ((sameCycle_iff Q s _ _).2 ⟨-1, by simp⟩)

omit [DecidableEq α] in
/-- An invariant colouring is read off the chosen points. -/
theorem comp_circlePoint_comp_circle {s : D.State} {κ : α → Bool}
    (hκ : Invariant (Q.perm s) κ) : (κ ∘ circlePoint Q hl s) ∘ circle Q s = κ :=
  funext fun _ => hκ.eq_of_sameCycle
    ((sameCycle_iff Q s _ _).1 (Function.surjInv_eq (circle_surjective Q hl s) _))

omit [Fintype α] [DecidableEq α] in
/-- A colouring of the circles read at the chosen points. -/
theorem comp_circle_comp_circlePoint (s : D.State) (κ : D.Circle s → Bool) :
    (κ ∘ circle Q s) ∘ circlePoint Q hl s = κ :=
  funext fun C => congrArg κ (Function.surjInv_eq (circle_surjective Q hl s) C)

omit [Fintype α] [DecidableEq α] in
/-- The coordinates of a chain at one state. -/
theorem decode_apply (f : EnhancedState D → ℂ) (s : D.State) :
    decode Q hl f s = {κ | Invariant (Q.perm s) κ}.indicator fun κ =>
      (∑ ε : D.Circle s → Bool, f ⟨s, ε⟩ * (chi ε (κ ∘ circlePoint Q hl s) : ℂ)) /
        ∏ C, root (κ (circlePoint Q hl s C)) :=
  rfl

omit [DecidableEq α] in
/-- The colour coordinates at a colouring of the circles. -/
theorem decode_comp_circle (f : EnhancedState D → ℂ) (s : D.State) (κ : D.Circle s → Bool) :
    decode Q hl f s (κ ∘ circle Q s) =
      (∑ ε : D.Circle s → Bool, f ⟨s, ε⟩ * (chi ε κ : ℂ)) / ∏ C, root (κ C) := by
  rw [decode_apply, Set.indicator_of_mem (by exact invariant_comp_circle Q s κ),
    comp_circle_comp_circlePoint Q hl s κ]
  congr 1
  exact prod_congr rfl fun C _ =>
    congrArg root (congrFun (comp_circle_comp_circlePoint Q hl s κ) C)

omit [Fintype α] [DecidableEq α] in
/-- Where the colouring is not invariant the coordinates vanish. -/
theorem decode_of_not_invariant (f : EnhancedState D → ℂ) {s : D.State} {κ : α → Bool}
    (hκ : ¬ Invariant (Q.perm s) κ) : decode Q hl f s κ = 0 := by
  rw [decode_apply]
  exact Set.indicator_of_notMem (by exact hκ) _

omit [DecidableEq α] in
/-- **The colour coordinates determine the chain.** -/
theorem decode_injective : Function.Injective (decode Q hl) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  funext x
  obtain ⟨s, ε₀⟩ := x
  have h0 : ∀ κ : D.Circle s → Bool,
      ∑ ε : D.Circle s → Bool, f ⟨s, ε⟩ * (chi ε κ : ℂ) = 0 := by
    intro κ
    have h := congrFun (congrFun hf s) (κ ∘ circle Q s)
    rw [decode_comp_circle, Pi.zero_apply, Pi.zero_apply, div_eq_zero_iff] at h
    exact h.resolve_right (prod_ne_zero_iff.2 fun C _ => root_ne_zero _)
  have h1 : ∑ κ : D.Circle s → Bool,
      (chi ε₀ κ : ℂ) * ∑ ε : D.Circle s → Bool, f ⟨s, ε⟩ * (chi ε κ : ℂ) = 0 :=
    sum_eq_zero fun κ _ => by rw [h0, mul_zero]
  simp only [mul_sum] at h1
  rw [sum_comm] at h1
  have h2 : ∀ ε : D.Circle s → Bool,
      ∑ κ : D.Circle s → Bool, (chi ε₀ κ : ℂ) * (f ⟨s, ε⟩ * (chi ε κ : ℂ)) =
        f ⟨s, ε⟩ * if ε₀ = ε then (2 : ℂ) ^ Fintype.card (D.Circle s) else 0 := fun ε => by
    have e : ((∑ κ : D.Circle s → Bool, chi ε₀ κ * chi ε κ : ℚ) : ℂ) =
        if ε₀ = ε then (2 : ℂ) ^ Fintype.card (D.Circle s) else 0 := by
      rw [sum_chi_mul_chi]
      split_ifs <;> norm_num
    push_cast at e
    rw [← e, mul_sum]
    exact sum_congr rfl fun κ _ => mul_left_comm _ _ _
  rw [sum_congr rfl fun ε _ => h2 ε] at h1
  simpa using h1

include hl in
/-- The product of the roots over the cycles is that over the circles. -/
theorem cycleRoot_comp_circle (s : D.State) (κ : D.Circle s → Bool) :
    cycleRoot (Q.perm s) (κ ∘ circle Q s) = ∏ C, root (κ C) := by
  let _ : DecidableRel (Perm.SameCycle.setoid (Q.perm s)).r := decidableRelSameCycleSetoid _
  let g : Quotient (Perm.SameCycle.setoid (Q.perm s)) → D.Circle s :=
    Quotient.lift (circle Q s) fun x y h => (sameCycle_iff Q s x y).2 h
  have hg : Function.Bijective g := by
    refine ⟨fun p q => ?_, fun a => ?_⟩
    · induction p using Quotient.inductionOn with
      | _ x =>
        induction q using Quotient.inductionOn with
        | _ y => exact fun h => Quotient.sound ((sameCycle_iff Q s x y).1 h)
    · obtain ⟨x, rfl⟩ := circle_surjective Q hl s a
      exact ⟨Quotient.mk _ x, rfl⟩
  unfold cycleRoot
  refine Fintype.prod_bijective (M := ℂ) g hg (fun q => root ((κ ∘ circle Q s) q.out))
    (fun a => root (κ a)) fun q => ?_
  conv_rhs => rw [← Quotient.out_eq q]
  rfl

include hl in
/-- The cycles are as many as the circles. -/
theorem numCycles_perm (s : D.State) : (numCycles (Q.perm s) : ℤ) = Fintype.card (D.Circle s) := by
  rw [numCycles_eq_natCard, ← Nat.card_eq_fintype_card]
  refine congrArg _ (Nat.card_eq_of_bijective
    (Quotient.lift (circle Q s) fun x y h => (sameCycle_iff Q s x y).2 h) ⟨fun p q => ?_, ?_⟩)
  · induction p using Quotient.inductionOn with
    | _ x =>
      induction q using Quotient.inductionOn with
      | _ y => exact fun h => Quotient.sound ((sameCycle_iff Q s x y).1 h)
  · intro a
    obtain ⟨x, rfl⟩ := circle_surjective Q hl s a
    exact ⟨Quotient.mk _ x, rfl⟩

/-- A labelling splits the circles. -/
theorem card_filter_false_add {s : D.State} (ε : D.Circle s → Bool) :
    ((univ.filter fun C => ε C = false).card : ℤ) + (univ.filter fun C => ε C = true).card =
      Fintype.card (D.Circle s) := by
  rw [← card_univ, ← card_filter_add_card_filter_not (s := (univ : Finset (D.Circle s)))
    (fun C => ε C = false)]
  simp

/-- **A chain supported in degree at least `M` has coordinates of degree at least `M`.** -/
theorem mem_fil_decode {f : EnhancedState D → ℂ} {s : D.State} {M : ℤ}
    (hf : ∀ ε, f ⟨s, ε⟩ ≠ 0 → M ≤ ((univ.filter fun C => ε C = false).card : ℤ) -
      (univ.filter fun C => ε C = true).card) :
    decode Q hl f s ∈ Fil (Q.perm s) M := by
  have e : decode Q hl f s = ∑ ε : D.Circle s → Bool, f ⟨s, ε⟩ •
      ({κ | Invariant (Q.perm s) κ}.indicator fun κ =>
        mon ((univ.filter fun C => ε C = true).toList.map (circlePoint Q hl s)) κ /
          cycleRoot (Q.perm s) κ) := by
    funext κ
    rw [Finset.sum_apply]
    by_cases hκ : Invariant (Q.perm s) κ
    · obtain ⟨κ, rfl⟩ : ∃ κ' : D.Circle s → Bool, κ' ∘ circle Q s = κ :=
        ⟨_, comp_circlePoint_comp_circle Q hl hκ⟩
      rw [decode_comp_circle, Finset.sum_div]
      refine sum_congr rfl fun ε _ => ?_
      rw [Pi.smul_apply, Set.indicator_of_mem (by exact hκ), smul_eq_mul,
        cycleRoot_comp_circle Q hl, mul_div_assoc]
      congr 2
      rw [mon, List.map_map, Finset.prod_map_toList, prod_filter, chi, Rat.cast_prod]
      refine prod_congr rfl fun C _ => ?_
      simp only [Function.comp_apply]
      rw [show κ (circle Q s (circlePoint Q hl s C)) = κ C from
        congrFun (comp_circle_comp_circlePoint Q hl s κ) C]
      cases ε C <;> simp [sg]
    · rw [decode_of_not_invariant Q hl f hκ]
      exact (sum_eq_zero fun ε _ => by
        rw [Pi.smul_apply, Set.indicator_of_notMem (by exact hκ), smul_zero]).symm
  rw [e]
  refine Submodule.sum_mem _ fun ε _ => ?_
  by_cases h0 : f ⟨s, ε⟩ = 0
  · rw [h0, zero_smul]
    exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
  rw [List.length_map, length_toList, numCycles_perm Q hl, ← card_filter_false_add ε]
  have := hf ε h0
  omega

/-- **Coordinates of degree at least `M` come from chains in degree at least `M`.** -/
theorem exists_decode_eq {s : D.State} {M : ℤ} {v : (α → Bool) → ℂ}
    (hv : v ∈ Fil (Q.perm s) M) :
    ∃ f : EnhancedState D → ℂ, decode Q hl f s = v ∧ (∀ x, f x ≠ 0 → x.state = s ∧
      M ≤ ((univ.filter fun C => x.label C = false).card : ℤ) -
        (univ.filter fun C => x.label C = true).card) := by
  classical
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨S, hS, rfl⟩ := hw
    obtain ⟨δ, hδcard, hδ⟩ := exists_chi_eq_mon (circle Q s) S
    refine ⟨Pi.single ⟨s, δ⟩ 1, funext fun κ => ?_, fun x hx => ?_⟩
    · by_cases hκ : Invariant (Q.perm s) κ
      · obtain ⟨κ, rfl⟩ : ∃ κ' : D.Circle s → Bool, κ' ∘ circle Q s = κ :=
          ⟨_, comp_circlePoint_comp_circle Q hl hκ⟩
        rw [decode_comp_circle, Set.indicator_of_mem (by exact hκ), hδ,
          cycleRoot_comp_circle Q hl, sum_eq_single δ]
        · rw [Pi.single_eq_same, one_mul]
        · intro ε _ hne
          rw [Pi.single_eq_of_ne (by simpa using hne), zero_mul]
        · simp
      · rw [decode_of_not_invariant Q hl _ hκ, Set.indicator_of_notMem (by exact hκ)]
    · obtain rfl : x = ⟨s, δ⟩ := by
        by_contra hne
        exact hx (Pi.single_eq_of_ne hne _)
      refine ⟨rfl, ?_⟩
      rw [numCycles_perm Q hl, ← card_filter_false_add δ] at hS
      show M ≤ ((univ.filter fun C => δ C = false).card : ℤ) -
        (univ.filter fun C => δ C = true).card
      omega
  | zero => exact ⟨0, by simp, fun x hx => absurd rfl hx⟩
  | add v w _ _ hv hw =>
    obtain ⟨f, rfl, hf⟩ := hv
    obtain ⟨g, rfl, hg⟩ := hw
    refine ⟨f + g, by rw [map_add, Pi.add_apply], fun x hx => ?_⟩
    by_cases h : f x = 0
    · exact hg x (by simpa [h] using hx)
    · exact hf x h
  | smul c v _ hv =>
    obtain ⟨f, rfl, hf⟩ := hv
    exact ⟨c • f, by rw [map_smul, Pi.smul_apply], fun x hx =>
      hf x (by intro h; simp [h] at hx)⟩

/-- **Lee's differential in colour coordinates.** -/
theorem decode_complexLee (f : EnhancedState D → ℂ) (s : D.State) (κ : α → Bool) :
    decode Q hl (complexLee D f) s κ = ∑ c : D.Crossing, (if s c = true then
      (KhovanovB.edgeSign (Function.update s c false) c : ℂ) * flip (Q.a c) (Q.b c) κ *
        decode Q hl f (Function.update s c false) κ else 0) := by
  by_cases hκ : Invariant (Q.perm s) κ
  swap
  · rw [decode_of_not_invariant Q hl _ hκ]
    refine (sum_eq_zero fun c _ => ?_).symm
    split_ifs with hc
    · by_cases hab : κ (Q.a c) = κ (Q.b c)
      · rw [decode_of_not_invariant Q hl f (mt (fun h => ?_) hκ), mul_zero]
        have e := Q.perm_update (s := Function.update s c false) (c := c) (by simp)
        rw [Function.update_idem, ← hc, Function.update_eq_self] at e
        rw [e]
        exact (invariant_mul_swap hab).2 h
      · rw [flip, if_neg hab, mul_zero, zero_mul]
    · rfl
  obtain ⟨κ, rfl⟩ : ∃ κ' : D.Circle s → Bool, κ' ∘ circle Q s = κ :=
    ⟨_, comp_circlePoint_comp_circle Q hl hκ⟩
  have h := D.isPlanar
  let e := EnhancedState.equivSigma D
  let M := algebraMap ℚ ℂ
  let F : (Σ s : D.State, D.Circle s → Bool) → ℂ := fun w => f (e.symm w)
  let L := (leeMatrix D.dartCircle (fun c => ((c, 0) : D.Dart)) (fun c => ((c, 2) : D.Dart))).map M
  let W := (wMatrix D.dartCircle (fun c => ((c, 0) : D.Dart)) (fun c => ((c, 2) : D.Dart))).map M
  let T := (charMatrix D.Circle).map M
  let u : D.State → (D.Dart → Bool) → ℂ := fun t col =>
    decode Q hl f t fun p => col (Q.ι p)
  have hT : ∀ (g : (Σ s : D.State, D.Circle s → Bool) → ℂ) (t : D.State)
      (κ : D.Circle t → Bool),
      Matrix.vecMul g T ⟨t, κ⟩ = ∑ ε : D.Circle t → Bool, g ⟨t, ε⟩ * (chi ε κ : ℂ) := by
    intro g t κ
    rw [Matrix.vecMul, dotProduct, Fintype.sum_sigma, sum_eq_single t]
    · refine sum_congr rfl fun ε _ => ?_
      simp [T, M, charMatrix, Matrix.blockDiagonal'_apply_eq]
    · intro t' _ ht
      refine sum_eq_zero fun ε _ => ?_
      simp [T, charMatrix, Matrix.blockDiagonal'_apply_ne _ _ _ ht]
    · simp
  have hu : ∀ w : Σ s : D.State, D.Circle s → Bool,
      Matrix.vecMul F T w = colourWeight root w * u w.1 (col D.dartCircle w) := by
    rintro ⟨t, κ⟩
    rw [hT]
    show _ = (∏ C, root (κ C)) * decode Q hl f t (κ ∘ circle Q t)
    rw [decode_comp_circle, mul_div_cancel₀ _ (prod_ne_zero_iff.2 fun C _ => root_ne_zero _)]
    rfl
  have hL : ∀ w w', L w w' = (leeIncidence D (e.symm w) (e.symm w') : ℂ) := by
    intro w w'
    have h1 := congrFun (cubeEquiv_leeDifferential h hl (Pi.single (e.symm w) 1)) w'
    rw [cubeEquiv_apply, leeDifferential_apply, Matrix.vecMul, dotProduct,
      sum_eq_single (e.symm w), sum_eq_single w] at h1
    · simp only [cubeEquiv_apply, e, Pi.single_eq_same, one_mul] at h1
      simp only [L, Matrix.map_apply, ← h1, M, eq_ratCast, Rat.cast_intCast, e]
    · intro v _ hv
      rw [cubeEquiv_apply, Pi.single_eq_of_ne (fun hh => hv (e.symm.injective hh)), zero_mul]
    · simp
    · intro v _ hv
      rw [Pi.single_eq_of_ne hv, zero_mul]
    · simp
  have hLT : L * T = T * W := by
    simp only [L, T, W, ← Matrix.map_mul, leeMatrix_mul_charMatrix D.dartCircle _ _
      (PD.dartCircle_surjective hl) (mergeOrSplit_dartCircle h)]
  have hF : (fun w => complexLee D f (e.symm w)) = Matrix.vecMul F L := by
    funext w
    rw [complexLee_apply, Matrix.vecMul, dotProduct]
    exact Fintype.sum_equiv e _ _ fun x => by simp [hL, F]
  have key : (∑ ε : D.Circle s → Bool, complexLee D f ⟨s, ε⟩ * (chi ε κ : ℂ)) =
      colourWeight root (⟨s, κ⟩ : Σ s : D.State, D.Circle s → Bool) * ∑ c : D.Crossing,
        if s c = true ∧ col D.dartCircle ⟨s, κ⟩ (c, 0) = col D.dartCircle ⟨s, κ⟩ (c, 2) then
          (CubeCommutes.edgeSign (Function.update s c false) c : ℂ) *
            root (col D.dartCircle ⟨s, κ⟩ (c, 0)) *
              u (Function.update s c false) (col D.dartCircle ⟨s, κ⟩)
        else 0 := by
    rw [← sum_colourWeight_mul_wMatrix root_mul_root D.dartCircle _ _
      (PD.dartCircle_surjective hl) (mergeOrSplit_dartCircle h) u ⟨s, κ⟩]
    calc _ = Matrix.vecMul (fun w => complexLee D f (e.symm w)) T ⟨s, κ⟩ := by
          rw [hT]
          rfl
      _ = Matrix.vecMul (Matrix.vecMul F T) W ⟨s, κ⟩ := by
          rw [hF, Matrix.vecMul_vecMul, hLT, ← Matrix.vecMul_vecMul]
      _ = _ := by
          rw [Matrix.vecMul, dotProduct]
          refine sum_congr rfl fun w _ => ?_
          rw [hu w]
          simp [W, M]
  rw [decode_comp_circle, key, mul_comm, mul_div_assoc,
    show (colourWeight root (⟨s, κ⟩ : Σ s : D.State, D.Circle s → Bool)) = ∏ C, root (κ C)
      from rfl, div_self (prod_ne_zero_iff.2 fun C _ => root_ne_zero _), mul_one]
  refine sum_congr rfl fun c _ => ?_
  have hc := colour_crossing Q s κ c
  show (if s c = true ∧ κ (D.dartCircle s (c, 0)) = κ (D.dartCircle s (c, 2)) then
      (CubeCommutes.edgeSign (Function.update s c false) c : ℂ) *
        root (κ (D.dartCircle s (c, 0))) *
          u (Function.update s c false) (col D.dartCircle ⟨s, κ⟩) else 0) = _
  by_cases hs : s c = true
  · rw [if_pos hs]
    by_cases hk : κ (D.dartCircle s (c, 0)) = κ (D.dartCircle s (c, 2))
    · rw [if_pos ⟨hs, hk⟩, flip, if_pos (show (κ ∘ circle Q s) (Q.a c) = (κ ∘ circle Q s) (Q.b c)
        from hc.1.1 hk), hc.2 hk]
      rfl
    · rw [if_neg fun e => hk e.2, flip, if_neg (show ¬ (κ ∘ circle Q s) (Q.a c) =
        (κ ∘ circle Q s) (Q.b c) from mt hc.1.2 hk)]
      simp
  · rw [if_neg hs, if_neg fun e => hs e.1]

end ColourCycle

end KhovanovB

end
