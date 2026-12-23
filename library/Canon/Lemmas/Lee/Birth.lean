/-
Birth and death of a circle on Lee's complex of a diagram.
-/
import Canon.Lemmas.Khovanov.AddLoop
import Canon.Lemmas.Khovanov.Rasmussen
import Canon.Lemmas.Lee.Canonical

/-!
# Birth and death of a circle on Lee's complex

Lee's complex of the diagram `D.addLoop`, the diagram `D` with a disjoint circle added, is the
direct sum of two copies of Lee's complex of `D`, one for each label of the added circle.  The
birth of a circle is the inclusion of the copy with the label `1` (the unit of Lee's algebra),
and the death of a circle is the projection to the copy with the label `x` (the counit).  Both
are chain maps, filtered of degree `1` for the `q`-filtrations, and their matrices on Lee's
canonical generators (`Canon/Lemmas/Lee/Canonical.lean`) have nonzero entries exactly between a
colouring of `D` and the two colourings of `D.addLoop` over it.

## Main definitions and results

* `KhovanovB.leeIncidence_addLoop`: Lee's differential of `D.addLoop`.
* `KhovanovB.addLoopIncl D ℓ`, `KhovanovB.addLoopProj D ℓ`: the inclusion of the chains of `D` with
  the label `ℓ` on the added circle, and the projection to them; they commute with Lee's
  differentials (`KhovanovB.addLoopIncl_comp_leeDifferential`,
  `KhovanovB.addLoopProj_comp_leeDifferential`).
* `KhovanovB.addLoopIncl_mem_qFiltration`, `KhovanovB.addLoopProj_mem_qFiltration`: the filtered
  degrees.
* `KhovanovB.leeCoord_addLoop`: canonical coordinates on `D.addLoop`.
-/

namespace KhovanovB

open Diagram FilteredComplex

variable {D : PD}

/-- The matrix of the differential of the cube of `D.addLoop`, for any structure constants, is
the matrix of `D` on the enhanced states with the same label of the added circle, and vanishes
between enhanced states with different labels of it. -/
theorem cubeIncidence_addLoop (m Δ : Bool → Bool → Bool → ℤ) (X Y : EnhancedState D.addLoop) :
    cubeIncidence m Δ D.addLoop X Y =
      if Y.loopLabel = X.loopLabel then cubeIncidence m Δ D X.removeLoop Y.removeLoop else 0 := by
  unfold cubeIncidence
  have key : ∀ c : D.Crossing,
      edgeSign X.state c * edgeIncidence m Δ D.addLoop c X Y =
        if Y.loopLabel = X.loopLabel then
          edgeSign X.removeLoop.state c * edgeIncidence m Δ D c X.removeLoop Y.removeLoop
        else 0 := by
    intro c
    rw [edgeIncidence_addLoop]
    by_cases h : Y.loopLabel = X.loopLabel
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h, mul_zero]
  by_cases h : Y.loopLabel = X.loopLabel
  · rw [if_pos h]
    exact Finset.sum_congr rfl fun c _ => (key c).trans (if_pos h)
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun c _ => (key c).trans (if_neg h)

/-- Lee's differential of `D.addLoop` does not change the label of the added circle, and is
Lee's differential of `D` on the enhanced states with a given label of it. -/
theorem leeIncidence_addLoop (X Y : EnhancedState D.addLoop) :
    leeIncidence D.addLoop X Y =
      if Y.loopLabel = X.loopLabel then leeIncidence D X.removeLoop Y.removeLoop else 0 :=
  cubeIncidence_addLoop leeMulCoeff leeComulCoeff X Y

/-- The chains of `D` as the chains of `D.addLoop` on the enhanced states whose added circle
carries the label `ℓ`. -/
def addLoopIncl (D : PD) (ℓ : Bool) :
    (EnhancedState D → ℚ) →ₗ[ℚ] (EnhancedState D.addLoop → ℚ) where
  toFun f := fun S => if S.loopLabel = ℓ then f S.removeLoop else 0
  map_add' f g := by
    funext S
    by_cases h : S.loopLabel = ℓ
    · simp only [if_pos h, Pi.add_apply]
    · simp only [if_neg h, Pi.add_apply, add_zero]
  map_smul' r f := by
    funext S
    by_cases h : S.loopLabel = ℓ
    · simp only [if_pos h, Pi.smul_apply, RingHom.id_apply]
    · simp only [if_neg h, Pi.smul_apply, RingHom.id_apply, smul_zero]

/-- The part of a chain of `D.addLoop` on the enhanced states whose added circle carries the
label `ℓ`, as a chain of `D`. -/
def addLoopProj (D : PD) (ℓ : Bool) :
    (EnhancedState D.addLoop → ℚ) →ₗ[ℚ] (EnhancedState D → ℚ) where
  toFun g := fun x => g (x.addLoop ℓ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of `addLoopIncl D ℓ f` at a state: that of `f` at the state without the new loop
if the loop is labelled `ℓ`, and zero otherwise. -/
theorem addLoopIncl_apply (ℓ : Bool) (f : EnhancedState D → ℚ) (S : EnhancedState D.addLoop) :
    addLoopIncl D ℓ f S = if S.loopLabel = ℓ then f S.removeLoop else 0 :=
  rfl

/-- The value of `addLoopProj D ℓ g` at a state is the value of `g` at the state with the new
loop labelled `ℓ`. -/
theorem addLoopProj_apply (ℓ : Bool) (g : EnhancedState D.addLoop → ℚ) (x : EnhancedState D) :
    addLoopProj D ℓ g x = g (x.addLoop ℓ) :=
  rfl

/-- The value of `addLoopIncl D ℓ f` at a state with the new loop labelled `b`. -/
theorem addLoopIncl_apply_addLoop (ℓ b : Bool) (f : EnhancedState D → ℚ) (x : EnhancedState D) :
    addLoopIncl D ℓ f (x.addLoop b) = if b = ℓ then f x else 0 := by
  rw [addLoopIncl_apply, EnhancedState.loopLabel_addLoop, EnhancedState.removeLoop_addLoop]

/-- Taking the part with the label `ℓ` of a chain with the label `ℓ'` on the added circle. -/
theorem addLoopProj_addLoopIncl (ℓ ℓ' : Bool) (f : EnhancedState D → ℚ) :
    addLoopProj D ℓ (addLoopIncl D ℓ' f) = if ℓ = ℓ' then f else 0 := by
  funext x
  rw [addLoopProj_apply, addLoopIncl_apply_addLoop]
  by_cases h : ℓ = ℓ'
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    rfl

/-- Adding a circle with a given label commutes with Lee's differentials. -/
theorem leeDifferential_addLoopIncl (ℓ : Bool) (f : EnhancedState D → ℚ) :
    leeDifferential D.addLoop (addLoopIncl D ℓ f) = addLoopIncl D ℓ (leeDifferential D f) := by
  funext Y
  rw [leeDifferential_apply, EnhancedState.sum_addLoop, addLoopIncl_apply]
  have h : ∀ (x : EnhancedState D) (b : Bool),
      addLoopIncl D ℓ f (x.addLoop b) * (leeIncidence D.addLoop (x.addLoop b) Y : ℚ) =
        if b = ℓ ∧ Y.loopLabel = ℓ then f x * (leeIncidence D x Y.removeLoop : ℚ) else 0 := by
    intro x b
    rw [addLoopIncl_apply_addLoop, leeIncidence_addLoop, EnhancedState.loopLabel_addLoop,
      EnhancedState.removeLoop_addLoop]
    by_cases hb : b = ℓ
    · subst hb
      by_cases hY : Y.loopLabel = b
      · simp [hY]
      · simp [hY]
    · simp [hb]
  simp_rw [h]
  by_cases hY : Y.loopLabel = ℓ
  · rw [if_pos hY, leeDifferential_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases ℓ <;> simp [hY]
  · rw [if_neg hY]
    simp [hY]

/-- Taking the part of a chain with a given label of the added circle commutes with Lee's
differentials. -/
theorem leeDifferential_addLoopProj (ℓ : Bool) (g : EnhancedState D.addLoop → ℚ) :
    leeDifferential D (addLoopProj D ℓ g) = addLoopProj D ℓ (leeDifferential D.addLoop g) := by
  funext y
  rw [leeDifferential_apply, addLoopProj_apply, leeDifferential_apply,
    EnhancedState.sum_addLoop]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [leeIncidence_addLoop, leeIncidence_addLoop]
  simp only [EnhancedState.loopLabel_addLoop, EnhancedState.removeLoop_addLoop, addLoopProj_apply]
  cases ℓ <;> simp

/-- A product over the circles of an enhanced state of `D.addLoop` is the product over the
circles of `D` times the factor of the added circle. -/
theorem EnhancedState.prod_circle_eq_removeLoop {M : Type*} [CommMonoid M]
    (S : EnhancedState D.addLoop) (f : D.addLoop.Circle S.state → M) :
    ∏ C : D.addLoop.Circle S.state, f C =
      (∏ C : D.Circle S.removeLoop.state, f (addLoopCircle D S.removeLoop.state C)) *
        f (D.addLoop.loopCircle S.state (Fin.last D.loops)) := by
  have h1 : ∏ C : D.addLoop.Circle S.state, f C =
      (∏ d : {d : D.Dart // D.IsFirstOnCircle S.removeLoop.state d}, f (Sum.inl d)) *
        ∏ l : Fin (D.loops + 1), f (Sum.inr l) :=
    Fintype.prod_sum_type _
  have h2 : ∏ C : D.Circle S.removeLoop.state, f (addLoopCircle D S.removeLoop.state C) =
      (∏ d : {d : D.Dart // D.IsFirstOnCircle S.removeLoop.state d},
          f (addLoopCircle D S.removeLoop.state (Sum.inl d))) *
        ∏ l : Fin D.loops, f (addLoopCircle D S.removeLoop.state (Sum.inr l)) :=
    Fintype.prod_sum_type _
  have h3 : ∀ d : {d : D.Dart // D.IsFirstOnCircle S.removeLoop.state d},
      addLoopCircle D S.removeLoop.state (Sum.inl d) = Sum.inl d := fun d =>
    congrArg Sum.inl (Subtype.ext ((D.circleRoot_eq_self_iff S.removeLoop.state d.1).2 d.2))
  rw [h1, h2, Fin.prod_univ_castSucc, mul_assoc]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun d _ => (congrArg f (h3 d)).symm) rfl

/-- The labellings of the circles of a state of `D.addLoop` are the labellings of the circles of
`D` together with a label of the added circle. -/
def addLoopLabelEquiv (Y : EnhancedState D.addLoop) :
    (D.Circle Y.removeLoop.state → Bool) × Bool ≃ (D.addLoop.Circle Y.state → Bool) where
  toFun p := ((⟨Y.removeLoop.state, p.1⟩ : EnhancedState D).addLoop p.2).label
  invFun E := ((⟨Y.state, E⟩ : EnhancedState D.addLoop).removeLoop.label,
    (⟨Y.state, E⟩ : EnhancedState D.addLoop).loopLabel)
  left_inv p := by
    have h1 : (⟨Y.removeLoop.state,
        ((⟨Y.removeLoop.state, p.1⟩ : EnhancedState D).addLoop p.2).removeLoop.label⟩ :
        EnhancedState D) = ⟨Y.removeLoop.state, p.1⟩ :=
      EnhancedState.removeLoop_addLoop ⟨Y.removeLoop.state, p.1⟩ p.2
    exact Prod.ext (eq_of_heq (EnhancedState.mk.inj h1).2)
      (EnhancedState.loopLabel_addLoop ⟨Y.removeLoop.state, p.1⟩ p.2)
  right_inv E := by
    have h1 : (⟨Y.state, ((⟨Y.state, E⟩ : EnhancedState D.addLoop).removeLoop.addLoop
        (⟨Y.state, E⟩ : EnhancedState D.addLoop).loopLabel).label⟩ : EnhancedState D.addLoop) =
        ⟨Y.state, E⟩ := EnhancedState.addLoop_removeLoop ⟨Y.state, E⟩
    exact eq_of_heq (EnhancedState.mk.inj h1).2

/-- The value of the monomial of a labelling of the circles of `D.addLoop` at a colouring: the
value for the circles of `D` times the factor of the added circle. -/
theorem chi_addLoop (Y : EnhancedState D.addLoop) (ε : D.Circle Y.removeLoop.state → Bool)
    (b : Bool) :
    LeeCube.chi (addLoopLabelEquiv Y (ε, b)) Y.label =
      LeeCube.chi ε Y.removeLoop.label * LeeCube.sg (b && Y.loopLabel) := by
  unfold LeeCube.chi
  rw [EnhancedState.prod_circle_eq_removeLoop Y]
  have hinv := (addLoopLabelEquiv Y).left_inv (ε, b)
  have h1 : ∀ C : D.Circle Y.removeLoop.state,
      addLoopLabelEquiv Y (ε, b) (addLoopCircle D Y.removeLoop.state C) = ε C := fun C =>
    congrFun (congrArg Prod.fst hinv) C
  have h2 : addLoopLabelEquiv Y (ε, b) (D.addLoop.loopCircle Y.state (Fin.last D.loops)) = b :=
    congrArg Prod.snd hinv
  rw [h2]
  congr 1
  exact Finset.prod_congr rfl fun C _ => by rw [h1 C]; rfl

/-- **Canonical coordinates on a diagram with a circle added.**  The value of a chain of
`D.addLoop` at a colouring is the value of its part with the label `1` on the added circle,
plus the colour of the added circle times the value of its part with the label `x`. -/
theorem leeCoord_addLoop (Y : EnhancedState D.addLoop) (g : EnhancedState D.addLoop → ℚ) :
    leeCoord Y g = leeCoord Y.removeLoop (addLoopProj D false g) +
      LeeCube.sg Y.loopLabel * leeCoord Y.removeLoop (addLoopProj D true g) := by
  rw [leeCoord_apply, leeCoord_apply, leeCoord_apply, ← (addLoopLabelEquiv Y).sum_comp,
    Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [Fintype.sum_bool, chi_addLoop, chi_addLoop, add_comm]
  have e1 : ∀ b : Bool, g ⟨Y.state, addLoopLabelEquiv Y (ε, b)⟩ =
      addLoopProj D b g ⟨Y.removeLoop.state, ε⟩ := fun b => rfl
  rw [e1, e1]
  cases Y.loopLabel <;> simp [LeeCube.sg]

/-- The value at a colouring of a chain with the label `ℓ` on the added circle. -/
theorem leeCoord_addLoopIncl (ℓ : Bool) (Y : EnhancedState D.addLoop)
    (f : EnhancedState D → ℚ) :
    leeCoord Y (addLoopIncl D ℓ f) = LeeCube.sg (ℓ && Y.loopLabel) * leeCoord Y.removeLoop f := by
  rw [leeCoord_addLoop, addLoopProj_addLoopIncl, addLoopProj_addLoopIncl]
  cases ℓ <;> cases Y.loopLabel <;> simp [LeeCube.sg]

/-- The value at a colouring `y` of the part of a chain with a given label of the added circle,
in terms of the values of the chain at the two colourings of `D.addLoop` over `y`. -/
theorem leeCoord_addLoopProj (ℓ : Bool) (y : EnhancedState D)
    (g : EnhancedState D.addLoop → ℚ) :
    leeCoord y (addLoopProj D ℓ g) =
      (leeCoord (y.addLoop false) g + LeeCube.sg ℓ * leeCoord (y.addLoop true) g) / 2 := by
  have h1 := leeCoord_addLoop (y.addLoop false) g
  have h2 := leeCoord_addLoop (y.addLoop true) g
  rw [EnhancedState.removeLoop_addLoop, EnhancedState.loopLabel_addLoop] at h1 h2
  rw [h1, h2]
  cases ℓ <;> simp [LeeCube.sg] <;> ring

namespace EnhancedState

/-- Forgetting the added circle keeps an enhanced state alternating. -/
theorem isAlternating_removeLoop_iff (S : EnhancedState D.addLoop) :
    S.removeLoop.IsAlternating ↔ S.IsAlternating := by
  unfold IsAlternating
  refine forall_congr' fun c => ?_
  rw [show S.removeLoop.label (D.dartCircle S.removeLoop.state (c, 0)) =
      S.label (D.addLoop.dartCircle S.state (c, 0)) from removeLoop_label_dartCircle S (c, 0),
    show S.removeLoop.label (D.dartCircle S.removeLoop.state (c, 2)) =
      S.label (D.addLoop.dartCircle S.state (c, 2)) from removeLoop_label_dartCircle S (c, 2)]

/-- Adding a circle with any label keeps an enhanced state alternating. -/
theorem isAlternating_addLoop_iff (y : EnhancedState D) (ℓ : Bool) :
    (y.addLoop ℓ).IsAlternating ↔ y.IsAlternating := by
  rw [← isAlternating_removeLoop_iff, removeLoop_addLoop]

/-- An enhanced state of `D.addLoop` is given by its enhanced state of `D` and the label of the
added circle. -/
theorem addLoop_eq_iff (y : EnhancedState D) (ℓ : Bool) (S : EnhancedState D.addLoop) :
    y.addLoop ℓ = S ↔ S.removeLoop = y ∧ S.loopLabel = ℓ := by
  constructor
  · rintro rfl
    exact ⟨removeLoop_addLoop y ℓ, loopLabel_addLoop y ℓ⟩
  · rintro ⟨rfl, rfl⟩
    exact addLoop_removeLoop S

end EnhancedState

/-- **The birth of a circle on canonical cycles.**  The chain of the idempotent of a colouring
`x` with the label `ℓ` on the added circle has the value `1` or `-1` at the two colourings of
`D.addLoop` over `x` and `0` at the others. -/
theorem leeCoord_addLoopIncl_leeCanonicalCycle (ℓ : Bool) (x : EnhancedState D)
    (Y : EnhancedState D.addLoop) :
    leeCoord Y (addLoopIncl D ℓ (leeCanonicalCycle x)) =
      if Y.removeLoop = x then LeeCube.sg (ℓ && Y.loopLabel) else 0 := by
  rw [leeCoord_addLoopIncl, leeCoord_leeCanonicalCycle]
  by_cases h : Y.removeLoop = x
  · rw [if_pos h, if_pos h, mul_one]
  · rw [if_neg h, if_neg h, mul_zero]

/-- **The death of a circle on canonical cycles.**  The part with the label `ℓ` on the added
circle of the idempotent of a colouring `X` of `D.addLoop` has a nonzero value, `1 / 2` or
`-1 / 2`, at the colouring that `X` gives on `D`, and `0` at the others. -/
theorem leeCoord_addLoopProj_leeCanonicalCycle (ℓ : Bool) (X : EnhancedState D.addLoop)
    (y : EnhancedState D) :
    leeCoord y (addLoopProj D ℓ (leeCanonicalCycle X)) =
      if X.removeLoop = y then LeeCube.sg (ℓ && X.loopLabel) / 2 else 0 := by
  rw [leeCoord_addLoopProj, leeCoord_leeCanonicalCycle, leeCoord_leeCanonicalCycle]
  simp only [EnhancedState.addLoop_eq_iff]
  by_cases h : X.removeLoop = y
  · rw [if_pos h]
    cases ℓ <;> cases X.loopLabel <;> simp [h, LeeCube.sg]
  · rw [if_neg h]
    simp [h]

/-- Adding a circle with a given label commutes with Lee's differentials. -/
theorem addLoopIncl_comp_leeDifferential (ℓ : Bool) :
    addLoopIncl D ℓ ∘ₗ leeDifferential D = leeDifferential D.addLoop ∘ₗ addLoopIncl D ℓ :=
  LinearMap.ext fun f => (leeDifferential_addLoopIncl ℓ f).symm

/-- Taking the part with a given label of the added circle commutes with Lee's differentials. -/
theorem addLoopProj_comp_leeDifferential (ℓ : Bool) :
    addLoopProj D ℓ ∘ₗ leeDifferential D.addLoop = leeDifferential D ∘ₗ addLoopProj D ℓ :=
  LinearMap.ext fun g => (leeDifferential_addLoopProj ℓ g).symm

/-- The crossings of `D.addLoop` have the signs of the crossings of `D`, for orientations that
agree on the darts. -/
theorem sign_addLoop (o : D.Orientation) (o' : D.addLoop.Orientation) (ho : o'.out = o.out)
    (c : D.Crossing) : D.addLoop.sign o' c = D.sign o c := by
  unfold PD.sign
  rw [ho]
  rfl

/-- `D.addLoop` has as many crossings of each sign as `D`. -/
theorem card_sign_addLoop (o : D.Orientation) (o' : D.addLoop.Orientation) (ho : o'.out = o.out)
    (ε : ℤ) :
    (Finset.univ.filter fun c : D.addLoop.Crossing => D.addLoop.sign o' c = ε).card =
      (Finset.univ.filter fun c : D.Crossing => D.sign o c = ε).card := by
  refine Finset.card_bij (fun c _ => (c : D.Crossing)) (fun c hc => ?_) (fun _ _ _ _ h => h)
    (fun c hc => ⟨c, ?_, rfl⟩)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (sign_addLoop o o' ho c).symm.trans (Finset.mem_filter.1 hc).2⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (sign_addLoop o o' ho c).trans (Finset.mem_filter.1 hc).2⟩

/-- **The birth of a circle is filtered of degree one.**  Adding a circle with the label `ℓ`
carries the `n`-th term of the `q`-filtration into the term `n + 1` for the label `1` and
`n - 1` for the label `x`. -/
theorem addLoopIncl_mem_qFiltration (o : D.Orientation) (o' : D.addLoop.Orientation)
    (ho : o'.out = o.out) (ℓ : Bool) {n : ℤ} {f : EnhancedState D → ℚ}
    (hf : f ∈ qFiltration D o n) :
    addLoopIncl D ℓ f ∈ qFiltration D.addLoop o' (n + if ℓ = true then -1 else 1) := by
  rw [mem_qFiltration_iff] at hf ⊢
  intro S hS
  rw [addLoopIncl_apply] at hS
  by_cases h : S.loopLabel = ℓ
  · rw [if_pos h] at hS
    have h1 := hf _ hS
    rw [S.qDegree_eq_removeLoop, h, card_sign_addLoop o o' ho 1, card_sign_addLoop o o' ho (-1)]
    linarith
  · rw [if_neg h] at hS
    exact absurd rfl hS

/-- **The death of a circle is filtered of degree one.**  Taking the part with the label `ℓ` of
the added circle carries the `n`-th term of the `q`-filtration into the term `n + 1` for the
label `x` and `n - 1` for the label `1`. -/
theorem addLoopProj_mem_qFiltration (o : D.Orientation) (o' : D.addLoop.Orientation)
    (ho : o'.out = o.out) (ℓ : Bool) {n : ℤ} {g : EnhancedState D.addLoop → ℚ}
    (hg : g ∈ qFiltration D.addLoop o' n) :
    addLoopProj D ℓ g ∈ qFiltration D o (n + if ℓ = true then 1 else -1) := by
  rw [mem_qFiltration_iff] at hg ⊢
  intro x hx
  rw [addLoopProj_apply] at hx
  have h1 := hg _ hx
  rw [(x.addLoop ℓ).qDegree_eq_removeLoop, EnhancedState.removeLoop_addLoop,
    EnhancedState.loopLabel_addLoop, card_sign_addLoop o o' ho 1,
    card_sign_addLoop o o' ho (-1)] at h1
  cases ℓ
  · simp only [Bool.false_eq_true, if_false] at h1 ⊢
    linarith
  · simp only [if_true] at h1 ⊢
    linarith

end KhovanovB
