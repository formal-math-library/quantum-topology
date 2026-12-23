/-
The matrices by which the arc algebras act on the cubes of closures of a tangle diagram code.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.ContractionGluing
import Canon.Lemmas.Khovanov.ArcAlgebra.LocalMap
import Canon.Lemmas.Khovanov.ArcAlgebra.SaddleEdgeCoeff

/-!
# Action matrices on the cubes of closures

A local family of maps between the closures by `(a, c)` and by `(a', c')`, such as the action of
a basis vector of an arc algebra, gives a matrix between the cubes `KhovanovArc.arcCube`.  It
meets the hypotheses under which cancelling a curl, a bigon or a triangle of all these cubes is
natural: it keeps the states and the labels of the small circles, it has equal entries along
lifts and at partners, and it commutes with the differentials if the maps commute with saddles.

## Main definitions and results

* `KhovanovArc.actionMatrix`, with `KhovanovArc.IsLocalMap.small_of_isCurl`,
  `KhovanovArc.IsLocalMap.small_of_isBigon`, `KhovanovArc.IsLocalMap.small_of_isTriangleCube`,
  `KhovanovArc.IsLocalMap.actionMatrix_lift`, `KhovanovArc.IsLocalMap.partner_of_flipPoint`.
* `KhovanovArc.IsSaddleNatural`, with `KhovanovArc.isSaddleNatural_left`,
  `KhovanovArc.isSaddleNatural_right`, `KhovanovArc.IsSaddleNatural.stateMatrix_comm` and
  `KhovanovArc.IsSaddleNatural.actionMatrix_comm`.
-/

open Function TangleB Homology KhovanovB.CubeFace

namespace KhovanovArc

variable {m n : ℕ} {a a' : Matching n} {c c' : Matching m}
  {κ : ∀ (D : PD (2 * n) (2 * m)) (s : D.State),
    (Circle D s a c → Bool) → (Circle D s a' c' → Bool) → ℤ}
  {D D' : PD (2 * n) (2 * m)}

/-- The matrix of a family of maps between the cubes of closures. -/
abbrev actionMatrix (κ : ∀ (D : PD (2 * n) (2 * m)) (s : D.State),
    (Circle D s a c → Bool) → (Circle D s a' c' → Bool) → ℤ) (D : PD (2 * n) (2 * m)) :
    Matrix (arcCube D a c).Gen (arcCube D a' c').Gen ℤ :=
  stateMatrix κ D id

section Points

/-- The map of points of an erasure keeps the end points. -/
theorem pointMap_endPoint (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4)
    (z : Fin D.loops → D'.Crossing × ZMod 4) (e : Fin (2 * n) ⊕ Fin (2 * m)) :
    RawPD.pointMap (D := D.toRaw) (D' := D'.toRaw) f r z (endPoint D e) = endPoint D' e :=
  rfl

/-- The map of points of a triangle move keeps the end points. -/
theorem flipPoint_endPoint (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4)
    (p q s : D.Crossing × ZMod 4) (hl : D.loops = D'.loops) (e : Fin (2 * n) ⊕ Fin (2 * m)) :
    RawPD.flipPoint (D := D.toRaw) (D' := D'.toRaw) f r p q s hl (endPoint D e) = endPoint D' e :=
  congrArg (fun d => Sum.inl (RawPD.dartMap (D := D.toRaw) (D' := D'.toRaw) f r d))
    (D.toRaw.trianglePerm_inr p q s e)

/-- The small circle of a curl passes through no end point. -/
theorem endPoint_notMem_curlPoints (d : D.Crossing × ZMod 4) (e : Fin (2 * n) ⊕ Fin (2 * m)) :
    endPoint D e ∉ ({Sum.inl (Sum.inl d), Sum.inl (Sum.inl (D.toRaw.rot d))} : Set (Point D)) := by
  rintro (h | h) <;> exact Sum.inr_ne_inl (Sum.inl_injective h)

/-- The small circle of a bigon passes through no end point. -/
theorem endPoint_notMem_bigonPoints (p q : D.Crossing × ZMod 4) (e : Fin (2 * n) ⊕ Fin (2 * m)) :
    endPoint D e ∉ D.toRaw.bigonPoints p q := by
  rintro (h | h | h | h) <;> exact Sum.inr_ne_inl (Sum.inl_injective h)

/-- The small circle of a triangle passes through no end point. -/
theorem endPoint_notMem_trianglePoints (p q s : D.Crossing × ZMod 4)
    (e : Fin (2 * n) ⊕ Fin (2 * m)) : endPoint D e ∉ D.toRaw.trianglePoints p q s := by
  rintro (h | h | h | h | h | h) <;> exact Sum.inr_ne_inl (Sum.inl_injective h)

end Points

variable {W : Set (Point D)}

/-- Small circles without end points of two closures carry one label. -/
theorem IsLocalMap.label_eq_of_small (hκ : IsLocalMap κ) {S : Type*} [DecidableEq S]
    {σ : S → D.State} {x : Σ s, Circle D (σ s) a c → Bool}
    {y : Σ s, Circle D (σ s) a' c' → Bool} (hne : stateMatrix κ D σ x y ≠ 0)
    (hW : ∀ e, endPoint D e ∉ W)
    (hsmall : ∀ w ∈ W, ∀ z, circleAt D (σ x.1) a c w = circleAt D (σ x.1) a c z ↔ z ∈ W)
    (hsmall' : ∀ w ∈ W, ∀ z, circleAt D (σ y.1) a' c' w = circleAt D (σ y.1) a' c' z ↔ z ∈ W)
    {w w' : Point D} (hw : w ∈ W) (hw' : w' ∈ W) :
    x.2 (circleAt D (σ x.1) a c w) = y.2 (circleAt D (σ y.1) a' c' w') :=
  (hκ.label_eq hne hW hsmall hw).trans (congrArg y.2 ((hsmall' w hw w').2 hw'))

/-- **The small circle of a curl keeps its label.** -/
theorem IsLocalMap.small_of_isCurl (hκ : IsLocalMap κ) {j : D.Crossing → D'.Crossing}
    {k : D'.Crossing} {ext : Bool → D.State → D'.State} {φ φ₁ : Point D → Point D'}
    {W : Set (Point D')} {Z Z₁ : Point D'} {b : Bool}
    (hC : IsCurl (arcCube D a c).circ (arcCube D a c).p (arcCube D a c).q (arcCube D' a c).circ
      (arcCube D' a c).p (arcCube D' a c).q j k ext φ W Z b)
    (hC' : IsCurl (arcCube D a' c').circ (arcCube D a' c').p (arcCube D a' c').q
      (arcCube D' a' c').circ (arcCube D' a' c').p (arcCube D' a' c').q j k ext φ₁ W Z₁ b)
    (hW : ∀ e, endPoint D' e ∉ W) :
    ∀ x y, actionMatrix κ D' x y ≠ 0 → x.1 k = b → ∀ w ∈ W, ∀ w' ∈ W,
      x.2 ((arcCube D' a c).circ x.1 w) = y.2 ((arcCube D' a' c').circ y.1 w') := by
  intro x y hne hk w hw w' hw'
  have hs : x.1 = y.1 := stateMatrix_supported x y hne
  have hext : x.1 = ext b (x.1 ∘ j) := funext fun d => by
    rcases hC.cases d with rfl | ⟨i, rfl⟩
    · rw [hC.ext_κ, hk]
    · rw [hC.ext_j]
      rfl
  refine hκ.label_eq_of_small hne hW ?_ ?_ hw hw'
  · show ∀ v ∈ W, ∀ z, (arcCube D' a c).circ x.1 v = (arcCube D' a c).circ x.1 z ↔ z ∈ W
    rw [hext]
    exact hC.small _
  · show ∀ v ∈ W, ∀ z, (arcCube D' a' c').circ y.1 v = (arcCube D' a' c').circ y.1 z ↔ z ∈ W
    rw [← hs, hext]
    exact hC'.small _

/-- **The small circle of a bigon keeps its label.** -/
theorem IsLocalMap.small_of_isBigon (hκ : IsLocalMap κ) {p q : D.Crossing} {A B A₁ B₁ : Point D}
    (hB : ReidemeisterII.IsBigon (arcCube D a c).circ (arcCube D a c).p (arcCube D a c).q p q W A B)
    (hB' : ReidemeisterII.IsBigon (arcCube D a' c').circ (arcCube D a' c').p (arcCube D a' c').q
      p q W A₁ B₁)
    (hW : ∀ e, endPoint D e ∉ W) :
    ∀ x y, actionMatrix κ D x y ≠ 0 → x.1 p = true → x.1 q = false → ∀ w ∈ W, ∀ w' ∈ W,
      x.2 ((arcCube D a c).circ x.1 w) = y.2 ((arcCube D a' c').circ y.1 w') := by
  intro x y hne hp hq w hw w' hw'
  have hs : x.1 = y.1 := stateMatrix_supported x y hne
  exact hκ.label_eq_of_small hne hW (hB.small x.1 hp hq)
    (hB'.small y.1 (hs ▸ hp) (hs ▸ hq)) hw hw'

/-- **The small circle of a triangle keeps its label**, also in a cube read through a bijection
of crossings. -/
theorem IsLocalMap.small_of_isTriangleCube (hκ : IsLocalMap κ) {N : ℕ}
    {σ : (Fin N → Bool) → D.State} {p q p₁ q₁ : Fin N → Point D} {k₁ k₂ k₃ : Fin N} {b₃ : Bool}
    (hT : KhovanovR3.IsTriangleCube (fun s => circleAt D (σ s) a c) p q k₁ k₂ k₃ b₃ W)
    (hT' : KhovanovR3.IsTriangleCube (fun s => circleAt D (σ s) a' c') p₁ q₁ k₁ k₂ k₃ b₃ W)
    (hW : ∀ e, endPoint D e ∉ W) :
    ∀ x y, stateMatrix κ D σ x y ≠ 0 → x.1 k₁ = true → x.1 k₂ = false → x.1 k₃ = b₃ →
      ∀ w ∈ W, ∀ w' ∈ W,
        x.2 (circleAt D (σ x.1) a c w) = y.2 (circleAt D (σ y.1) a' c' w') := by
  intro x y hne h₁ h₂ h₃ w hw w' hw'
  have hs : x.1 = y.1 := stateMatrix_supported x y hne
  exact hκ.label_eq_of_small hne hW (hT.small x.1 h₁ h₂ h₃)
    (hT'.small y.1 (hs ▸ h₁) (hs ▸ h₂) (hs ▸ h₃)) hw hw'

/-- **Equal entries along the lifts of a face** whose map of points keeps the end points. -/
theorem IsLocalMap.actionMatrix_lift (hκ : IsLocalMap κ) {j : D.Crossing → D'.Crossing}
    {ext : D.State → D'.State} {φ : Point D → Point D'} {O : Set (Point D')} {l : Bool}
    (hF : IsFace (arcCube D a c).circ (arcCube D a c).p (arcCube D a c).q (arcCube D' a c).circ
      (arcCube D' a c).p (arcCube D' a c).q j ext φ O)
    (hF' : IsFace (arcCube D a' c').circ (arcCube D a' c').p (arcCube D a' c').q
      (arcCube D' a' c').circ (arcCube D' a' c').p (arcCube D' a' c').q j ext φ O)
    (hends : ∀ e, φ (endPoint D e) = endPoint D' e) :
    ∀ w w' x y, Lift (arcCube D a c).circ (arcCube D' a c).circ ext φ O l w x →
      Lift (arcCube D a' c').circ (arcCube D' a' c').circ ext φ O l w' y →
      actionMatrix κ D' x y = actionMatrix κ D w w' :=
  fun _ _ _ _ hx hy => hκ.stateMatrix_lift (σ := id) (σ' := id) hF hF' hends hx hy

/-- **Equal entries at partners** across a triangle move. -/
theorem IsLocalMap.partner_of_flipPoint (hκ : IsLocalMap κ) {p q s : D.Crossing × ZMod 4}
    {f : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4} (hl : D.loops = D'.loops)
    {k₁ k₂ k₃ : D.Crossing} {b₃ : Bool} (h₁₃ : k₁ ≠ k₃) (h₂₃ : k₂ ≠ k₃)
    {x : Σ t, Circle D (id t) a c → Bool} {y : Σ t, Circle D (id t) a' c' → Bool}
    {x' : Σ t : D.State, Circle D' (t ∘ f.symm) a c → Bool}
    {y' : Σ t : D.State, Circle D' (t ∘ f.symm) a' c' → Bool}
    (hx : KhovanovR3.Partner (Subtype.val : {v : Point D // v ∉ D.toRaw.trianglePoints p q s} →
        Point D)
      (fun v => RawPD.flipPoint (D := D.toRaw) (D' := D'.toRaw) f r p q s hl v.1)
      (arcCube D a c).circ (KhovanovR3.pullCircle f (arcCube D' a c).circ) k₁ k₂ k₃ b₃ x x')
    (hy : KhovanovR3.Partner (Subtype.val : {v : Point D // v ∉ D.toRaw.trianglePoints p q s} →
        Point D)
      (fun v => RawPD.flipPoint (D := D.toRaw) (D' := D'.toRaw) f r p q s hl v.1)
      (arcCube D a' c').circ (KhovanovR3.pullCircle f (arcCube D' a' c').circ) k₁ k₂ k₃ b₃ y y') :
    stateMatrix κ D' (fun t : D.State => t ∘ f.symm) x' y' = actionMatrix κ D x y :=
  hκ.stateMatrix_partner (σ := id) (σ' := fun t : D.State => t ∘ f.symm) h₁₃ h₂₃
    (fun e => ⟨⟨endPoint D e, endPoint_notMem_trianglePoints p q s e⟩, rfl,
      flipPoint_endPoint f r p q s hl e⟩) hx hy

/-- A family of maps commutes with the saddles. -/
def IsSaddleNatural (κ : ∀ (D : PD (2 * n) (2 * m)) (s : D.State),
    (Circle D s a c → Bool) → (Circle D s a' c' → Bool) → ℤ) : Prop :=
  ∀ (D : PD (2 * n) (2 * m)) (s t : D.State) (k : D.Crossing), s k = false →
    t = update s k true → ∀ ℓ ℓ',
      ∑ L, saddleSurfaceCoeff D s t k a c ℓ L * κ D t L ℓ' =
        ∑ L, κ D s ℓ L * saddleSurfaceCoeff D s t k a' c' L ℓ'

/-- The left action of a basis vector commutes with the saddles. -/
theorem isSaddleNatural_left (a : Matching n) (c d : Matching m)
    (ℓ₁ : Circle (vertical m) (verticalState m) c d → Bool) :
    IsSaddleNatural (a := a) (c := c) (a' := a) (c' := d)
      fun D s ℓ ℓ' => leftSurfaceCoeff D s a c d ℓ₁ ℓ ℓ' := by
  rintro D s t k hk rfl ℓ ℓ'
  exact (sum_saddleSurfaceCoeff_left D s hk a c d ℓ₁ ℓ ℓ').symm

/-- The right action of a basis vector commutes with the saddles. -/
theorem isSaddleNatural_right (a a' : Matching n) (c : Matching m)
    (ℓ₂ : Circle (vertical n) (verticalState n) a a' → Bool) :
    IsSaddleNatural (a := a') (c := c) (a' := a) (c' := c)
      fun D s ℓ ℓ' => rightSurfaceCoeff D s a a' c ℓ ℓ₂ ℓ' := by
  rintro D s t k hk rfl ℓ ℓ'
  exact (sum_saddleSurfaceCoeff_right D s hk a a' c ℓ ℓ₂ ℓ').symm

open KhovanovB.CubeCommutes in
/-- The unsigned entry at a crossing of a cube read through a map of states is a saddle. -/
theorem edgeEntry_eq_saddle {N : ℕ} {e : Fin N → D.Crossing} {σ : (Fin N → Bool) → D.State}
    (hσ₀ : ∀ s i, s i = false → σ s (e i) = false)
    (hσ : ∀ s i, σ (update s i true) = update (σ s) (e i) true) (A : Matching n) (B : Matching m)
    {s t : Fin N → Bool} {i : Fin N} (hi : s i = false) (ht : t = update s i true)
    (ℓ : Circle D (σ s) A B → Bool) (ℓ' : Circle D (σ t) A B → Bool) :
    edgeEntry (fun s => circleAt D (σ s) A B) (D.toRaw.markFirst ∘ e) (D.toRaw.markSecond ∘ e)
      mulCoeff comulCoeff i ⟨s, ℓ⟩ ⟨t, ℓ'⟩ =
      saddleSurfaceCoeff D (σ s) (σ t) (e i) A B ℓ ℓ' := by
  refine (if_pos ⟨hi, ht⟩).trans ?_
  have key : ∀ t', t' = update (σ s) (e i) true → ∀ L : Circle D t' A B → Bool,
      edgeCoeff (circleAt D (σ s) A B) (circleAt D t' A B) (D.toRaw.markFirst (e i))
        (D.toRaw.markSecond (e i)) mulCoeff comulCoeff ℓ L =
      saddleSurfaceCoeff D (σ s) t' (e i) A B ℓ L := by
    rintro t' rfl L
    exact (saddleSurfaceCoeff_eq_edgeCoeff D (σ s) (hσ₀ s i hi) A B ℓ L).symm
  exact key (σ t) (ht ▸ hσ s i) ℓ'

open KhovanovB.CubeCommutes in
/-- **Chain maps.**  The matrix of a family that commutes with saddles commutes with the
incidence matrices, also of cubes read through a map of crossings. -/
theorem IsSaddleNatural.stateMatrix_comm (hκ : IsSaddleNatural κ) {N : ℕ}
    {e : Fin N → D.Crossing} {σ : (Fin N → Bool) → D.State}
    (hσ₀ : ∀ s i, s i = false → σ s (e i) = false)
    (hσ : ∀ s i, σ (update s i true) = update (σ s) (e i) true) :
    (Matrix.of fun x y : Σ s, Circle D (σ s) a c → Bool =>
        cubeIncidence (fun s => circleAt D (σ s) a c) (D.toRaw.markFirst ∘ e)
          (D.toRaw.markSecond ∘ e) mulCoeff comulCoeff x y) * stateMatrix κ D σ =
      stateMatrix κ D σ * Matrix.of fun x y : Σ s, Circle D (σ s) a' c' → Bool =>
        cubeIncidence (fun s => circleAt D (σ s) a' c') (D.toRaw.markFirst ∘ e)
          (D.toRaw.markSecond ∘ e) mulCoeff comulCoeff x y := by
  ext ⟨s, ℓ⟩ ⟨t, ℓ'⟩
  simp only [Matrix.mul_apply, Fintype.sum_sigma, Matrix.of_apply]
  rw [Finset.sum_eq_single t, Finset.sum_eq_single s]
  · simp only [stateMatrix, Matrix.of_apply, dite_true, cubeIncidence_eq, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Circle D (σ s) a' c' → Bool))]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : s i = false ∧ t = update s i true
    · obtain ⟨hi, ht⟩ := h
      simp only [edgeEntry_eq_saddle hσ₀ hσ _ _ hi ht, mul_assoc]
      rw [← Finset.mul_sum, hκ D (σ s) (σ t) (e i) (hσ₀ s i hi) (ht ▸ hσ s i) ℓ ℓ', Finset.mul_sum]
      exact Finset.sum_congr rfl fun L _ => mul_left_comm _ _ _
    · refine (Finset.sum_eq_zero fun L _ => ?_).trans (Finset.sum_eq_zero fun L _ => ?_).symm
      · rw [edgeEntry, if_neg h, mul_zero, zero_mul]
      · rw [edgeEntry, if_neg h, mul_zero, mul_zero]
  · refine fun u _ hu => Finset.sum_eq_zero fun L _ => ?_
    rw [stateMatrix, Matrix.of_apply, dif_neg (Ne.symm hu), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · refine fun u _ hu => Finset.sum_eq_zero fun L _ => ?_
    rw [stateMatrix, Matrix.of_apply, dif_neg hu, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The action matrix is a chain map** of the cubes of closures. -/
theorem IsSaddleNatural.actionMatrix_comm (hκ : IsSaddleNatural κ) :
    (arcCube D a c).mat * actionMatrix κ D = actionMatrix κ D * (arcCube D a' c').mat :=
  hκ.stateMatrix_comm (e := id) (σ := id) (fun _ _ h => h) fun _ _ => rfl

end KhovanovArc
