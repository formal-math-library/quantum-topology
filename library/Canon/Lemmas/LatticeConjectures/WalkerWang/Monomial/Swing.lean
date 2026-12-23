import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Lift

/-!
# The swing of a string end in lifted labels

With lifted labels the exchange of a string end with the strand of an edge has one outcome: a
phase of the bicharacter times the ratio of the weights of the two junctions.

## Main results

* `LatticeConjectures.PointedLift.topologicalSpin_proj`: the topological spin is `c x x`.
* `LatticeConjectures.PointedLift.crossMatrix_junctionState`: the column of a swing at a junction.
* `LatticeConjectures.PointedLift.junctionArms_flip`: passing the middle of an edge keeps the
  arms of the junction.
-/

namespace LatticeConjectures

open FusionTheory CombinatorialMapB Matrix

universe u

namespace PointedLift

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)

/-- The basis of a splitting space of two lifted labels and their sum has one element. -/
theorem card_V_proj_add (x y : A) :
    Fintype.card (T.V (K.proj x) (K.proj y) (K.proj (x + y))) = 1 :=
  Fintype.card_eq_one_iff.2
    ⟨(K.nonempty_V x y).some, fun i => (K.subsingleton_V _ _ _).elim i _⟩

/-- The topological spin of a lifted label is the bicharacter on the diagonal. -/
theorem topologicalSpin_proj (x : A) : T.topologicalSpin B (K.proj x) = K.c x x := by
  rw [topologicalSpin, K.qdim_eq_one, Fintype.sum_eq_single (K.proj (x + x)) fun w hw => ?_]
  · have := K.subsingleton_V (K.proj x) (K.proj x) (K.proj (x + x))
    rw [Matrix.trace, Fintype.sum_subsingleton _ (K.nonempty_V x x).some, Matrix.diag_apply,
      K.R_eq, K.qdim_eq_one, mul_div_cancel_right]
    simp
  · have : IsEmpty (T.V (K.proj x) (K.proj x) w) :=
      ⟨fun ψ => hw (K.eq_proj_add x x w ⟨ψ⟩)⟩
    simp [Matrix.trace]

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*}
  (Γ : CombinatorialMapB D V E F)

/-- A sum of matrix units that exchange a label `a` standing second with the first one has one
entry in the column of a state of lifted labels. -/
theorem sum_single_swap_right (x y : A) (k : ∀ v u, T.V v (K.proj y) u → T.V (K.proj y) v u → ℂ)
    (c₀ : ℂ) (hk : ∀ ψ ψ', k (K.proj x) (K.proj (x + y)) ψ ψ' = c₀)
    (z : Σ a b c, T.V a b c) :
    (∑ v : M, ∑ u : M, ∑ ψ : T.V v (K.proj y) u, ∑ ψ' : T.V (K.proj y) v u,
      Matrix.single (⟨K.proj y, v, u, ψ'⟩ : Σ a b c, T.V a b c) ⟨v, K.proj y, u, ψ⟩ (k v u ψ ψ'))
        z (K.state x y) = if z = K.state y x then c₀ else 0 := by
  obtain ⟨ψ₀⟩ := K.nonempty_V x y
  obtain ⟨ψ₁⟩ : Nonempty (T.V (K.proj y) (K.proj x) (K.proj (x + y))) :=
    add_comm y x ▸ K.nonempty_V y x
  simp only [Matrix.sum_apply, Matrix.single_apply]
  rw [Fintype.sum_eq_single (K.proj x), Fintype.sum_eq_single (K.proj (x + y)),
    Fintype.sum_eq_single ψ₀ fun _ h => (h ((K.subsingleton_V _ _ _).elim _ _)).elim,
    Fintype.sum_eq_single ψ₁ fun _ h => (h ((K.subsingleton_V _ _ _).elim _ _)).elim]
  · have e₀ : (⟨_, _, _, ψ₀⟩ : Σ a b c, T.V a b c) = K.state x y := K.state_ext rfl rfl rfl
    have e₁ : (⟨_, _, _, ψ₁⟩ : Σ a b c, T.V a b c) = K.state y x :=
      K.state_ext rfl rfl (congrArg K.proj (add_comm x y))
    rw [hk]
    exact if_congr ((and_iff_left e₀).trans (e₁ ▸ eq_comm)) rfl rfl
  · exact fun u hu => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      if_neg fun h => hu (congrArg (fun X => X.2.2.1) h.2)
  · exact fun v hv => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => if_neg fun h => hv (congrArg Sigma.fst h.2)

/-- A sum of matrix units that exchange a label standing first with the second one has one entry
in the column of a state of lifted labels. -/
theorem sum_single_swap_left (x y : A) (k : ∀ v u, T.V (K.proj x) v u → T.V v (K.proj x) u → ℂ)
    (c₀ : ℂ) (hk : ∀ ψ ψ', k (K.proj y) (K.proj (x + y)) ψ ψ' = c₀)
    (z : Σ a b c, T.V a b c) :
    (∑ v : M, ∑ u : M, ∑ ψ : T.V (K.proj x) v u, ∑ ψ' : T.V v (K.proj x) u,
      Matrix.single (⟨v, K.proj x, u, ψ'⟩ : Σ a b c, T.V a b c) ⟨K.proj x, v, u, ψ⟩ (k v u ψ ψ'))
        z (K.state x y) = if z = K.state y x then c₀ else 0 := by
  obtain ⟨ψ₀⟩ := K.nonempty_V x y
  obtain ⟨ψ₁⟩ : Nonempty (T.V (K.proj y) (K.proj x) (K.proj (x + y))) :=
    add_comm y x ▸ K.nonempty_V y x
  simp only [Matrix.sum_apply, Matrix.single_apply]
  rw [Fintype.sum_eq_single (K.proj y), Fintype.sum_eq_single (K.proj (x + y)),
    Fintype.sum_eq_single ψ₀ fun _ h => (h ((K.subsingleton_V _ _ _).elim _ _)).elim,
    Fintype.sum_eq_single ψ₁ fun _ h => (h ((K.subsingleton_V _ _ _).elim _ _)).elim]
  · have e₀ : (⟨_, _, _, ψ₀⟩ : Σ a b c, T.V a b c) = K.state x y := K.state_ext rfl rfl rfl
    have e₁ : (⟨_, _, _, ψ₁⟩ : Σ a b c, T.V a b c) = K.state y x :=
      K.state_ext rfl rfl (congrArg K.proj (add_comm x y))
    rw [hk]
    exact if_congr ((and_iff_left e₀).trans (e₁ ▸ eq_comm)) rfl rfl
  · exact fun u hu => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      if_neg fun h => hu (congrArg (fun X => X.2.2.1) h.2)
  · exact fun v hv => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => if_neg fun h => hv (congrArg (fun X => X.2.1) h.2)

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*}
  (Γ : CombinatorialMapB D V E F)

/-- The column of a swing at a junction on the clockwise side of a dart: the junction on the
other side, with the phase of the swing times the ratio of the weights. -/
theorem crossMatrix_junctionState (b : {dir : E → D // Γ.IsBranching dir}) (d : D)
    (top back : Bool) (s n : A) (z : Σ a b c, T.V a b c) :
    T.crossMatrix B Γ b (K.proj s) d top back z (K.junctionState Γ b.1 d false s n) =
      if z = K.junctionState Γ b.1 d true s n then
        ((swingPhase K Γ b.1 d top back s n * K.junctionWeight Γ b.1 d true s n /
          K.junctionWeight Γ b.1 d false s n : Circle) : ℂ)
      else 0 := by
  by_cases ho : b.1 (Γ.edge d) = d
  · simp only [crossMatrix, junctionState, junctionWeight, junctionArms, swingPhase, if_pos ho,
      cond_true, cond_false]
    refine K.sum_single_swap_right _ _ _ _ (fun ψ ψ' => ?_) z
    cases top
    · simp [K.R_eq, mul_div_assoc]
    · simp [K.R_eq, star_coe]
      ring
  · simp only [crossMatrix, junctionState, junctionWeight, junctionArms, swingPhase, if_neg ho,
      cond_true, cond_false]
    refine K.sum_single_swap_left _ _ _ _ (fun ψ ψ' => ?_) z
    cases top <;> cases back <;>
      simp [K.R_eq, star_coe, topologicalSpin_proj]
    all_goals ring

/-- Passing the middle of an edge keeps the two arms of the junction on the left side, when the
label of the dart on the far side is the label before the end has passed. -/
theorem junctionArms_flip {dir : E → D} (hb : Γ.IsBranching dir) (d : D) (s n : A) :
    junctionArms Γ dir (Γ.flip d) (leftSide Γ dir (Γ.flip d)) s (n - flow Γ dir d s) =
      junctionArms Γ dir d (leftSide Γ dir d) s n := by
  simp only [junctionArms, leftSide, flow, Γ.edge_flip_apply]
  by_cases ho : dir (Γ.edge d) = d
  · have hne : d ≠ Γ.flip d := (Γ.flip_ne d).symm
    simp [ho, hne]
  · simp [IsBranching.dir_edge_eq_flip hb ho, Γ.flip_ne d]

/-- Passing the middle of an edge keeps the junction and its weight. -/
theorem junctionState_flip {dir : E → D} (hb : Γ.IsBranching dir) (d : D) (s : A) {n n' : A}
    (hn : n' = n - flow Γ dir d s) :
    K.junctionState Γ dir (Γ.flip d) (leftSide Γ dir (Γ.flip d)) s n' =
        K.junctionState Γ dir d (leftSide Γ dir d) s n ∧
      K.junctionWeight Γ dir (Γ.flip d) (leftSide Γ dir (Γ.flip d)) s n' =
        K.junctionWeight Γ dir d (leftSide Γ dir d) s n := by
  subst hn
  simp only [junctionState, junctionWeight, junctionArms_flip Γ hb, and_self]

end PointedLift

end LatticeConjectures
