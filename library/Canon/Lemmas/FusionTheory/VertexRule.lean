import Canon.Lemmas.FusionTheory.Duality
import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig

/-!
# The vertex projections of the Levin–Wen model as fusion rules

In a theory without fusion multiplicities the vertex projection at a trivalent vertex keeps the
configurations whose three labels at the vertex may fuse to the vacuum, and kills the others. This
does not depend on the branching.

## Main results

* `FusionTheory.card_V_cyclic`: the fusion rules are cyclically symmetric.
* `FusionTheory.vertexProj_apply_of_subsingleton`: the vertex projection.
-/

namespace FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- `c` occurs in `a b` as often as `a` occurs in `c` and the dual of `b`. -/
theorem card_V_dual_right (a b c : M) :
    Fintype.card (T.V a b c) = Fintype.card (T.V c (T.dual b) a) := by
  set r : ℂ := ((T.qdim c / (T.qdim a * T.qdim b) : ℝ) : ℂ)
  have hr : r ≠ 0 := by
    have := T.qdim_pos a
    have := T.qdim_pos b
    have := T.qdim_pos c
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  refine Matrix.square_of_invertible (T.bendRight (T.cup b) a c)
    (r⁻¹ • (T.bendRight (T.cup b) a c).conjTranspose) ?_ ?_
  · rw [Matrix.mul_smul, T.bendRight_mul_conjTranspose, inv_smul_smul₀ hr]
  · rw [Matrix.smul_mul, T.conjTranspose_mul_bendRight, inv_smul_smul₀ hr]

/-- Three labels fuse to the vacuum in as many ways as they do after a cyclic rotation. -/
theorem card_V_cyclic (a b c : M) :
    Fintype.card (T.V a b (T.dual c)) = Fintype.card (T.V b c (T.dual a)) := by
  rw [card_V_dual_left, card_V_dual_right, dual_dual]

/-- Three labels fuse to the vacuum in as many ways as their duals in the opposite order. -/
theorem card_V_dual_dual (a b c : M) :
    Fintype.card (T.V (T.dual a) (T.dual b) c) = Fintype.card (T.V b a (T.dual c)) := by
  rw [card_V_dual_left, dual_dual, card_V_cyclic, card_V_cyclic]

variable {T} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {dir : E → D}

/-- Without fusion multiplicities a configuration has a state at a dart when the labels there occur
in the fusion rules. -/
theorem exists_isStateAt_iff (hT : ∀ a b c, Subsingleton (T.V a b c))
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (r : D) :
    (∃ x, T.IsStateAt Γ dir c r x) ↔
      Nonempty (T.V (T.stateLabels Γ dir c r).1 (T.stateLabels Γ dir c r).2.1
        (T.stateLabels Γ dir c r).2.2) := by
  have hc : c (Sum.inr (Γ.vert r)) = none :=
    Option.eq_none_iff_forall_not_mem.2 fun y _ => absurd y.2
      (not_lt.2 (Fintype.card_le_one_iff_subsingleton.2 (hT _ _ _)))
  constructor
  · rintro ⟨⟨a, b, d, ψ⟩, h, -⟩
    rw [← h]
    exact ⟨ψ⟩
  · rintro ⟨ψ⟩
    refine ⟨⟨_, _, _, ψ⟩, rfl, ?_⟩
    rw [hc]
    exact Fintype.card_eq_one_iff_nonempty_unique.2 ⟨@Unique.mk' _ ⟨ψ⟩ (hT _ _ _)⟩

/-- Without fusion multiplicities a configuration is admissible at a trivalent vertex when the
labels of its three darts, read away from the vertex, may fuse there. -/
theorem isAdmissibleAt_iff_card (hT : ∀ a b c, Subsingleton (T.V a b c)) (hΓ : Γ.IsTrivalent)
    (hb : Γ.IsBranching dir) (c : (x : E ⊕ V) → T.SiteBasis Γ x) (r : D) :
    T.IsAdmissibleAt Γ dir c (Γ.vert r) ↔
      Fintype.card (T.V (T.dartLabel Γ c (Γ.rot (Γ.rot r))) (T.dartLabel Γ c (Γ.rot r))
        (T.dual (T.dartLabel Γ c r))) ≠ 0 := by
  obtain ⟨r₀, ⟨hv, hr₀⟩, hu⟩ := hb.existsUnique_isRoot hΓ (Γ.vert r)
  have h₀ : T.IsAdmissibleAt Γ dir c (Γ.vert r) ↔ ∃ x, T.IsStateAt Γ dir c r₀ x :=
    ⟨fun h => h r₀ hv (Or.inl hr₀), fun h r' hr' hroot => by
      obtain rfl := hu r' ⟨hr', hroot.resolve_right fun h' => h' r₀ hv hr₀⟩
      exact h⟩
  have h₁ : (∃ x, T.IsStateAt Γ dir c r₀ x) ↔
      Fintype.card (T.V (T.dartLabel Γ c (Γ.rot (Γ.rot r₀))) (T.dartLabel Γ c (Γ.rot r₀))
        (T.dual (T.dartLabel Γ c r₀))) ≠ 0 := by
    rw [exists_isStateAt_iff hT, ← Nat.pos_iff_ne_zero, Fintype.card_pos_iff]
    unfold stateLabels
    split_ifs
    · rw [← Fintype.card_pos_iff, ← Fintype.card_pos_iff, card_V_dual_dual]
    · rfl
  rw [h₀, h₁]
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hv with rfl | rfl | rfl
  · rfl
  · simp only [hΓ.rot_rot_rot]
    rw [card_V_cyclic]
  · simp only [hΓ.rot_rot_rot]
    rw [card_V_cyclic, card_V_cyclic]

/-- **The vertex projection is the fusion rule.** Without fusion multiplicities the projection `Q_v`
at a trivalent vertex with the darts `r`, `rot r`, `rot (rot r)` multiplies the basis vector of a
configuration by the number, zero or one, of ways in which the labels of these darts, read away from
the vertex, fuse to the vacuum. It does not depend on the branching. -/
theorem vertexProj_apply_of_subsingleton [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (hT : ∀ a b c, Subsingleton (T.V a b c)) (hΓ : Γ.IsTrivalent)
    (b : {dir : E → D // Γ.IsBranching dir}) (r : D)
    (ψ : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    T.vertexProj Γ b (Γ.vert r) ψ c =
      Fintype.card (T.V (T.dartLabel Γ c (Γ.rot (Γ.rot r))) (T.dartLabel Γ c (Γ.rot r))
        (T.dual (T.dartLabel Γ c r))) * ψ c := by
  have h := isAdmissibleAt_iff_card hT hΓ b.2 c r
  have h₁ := Fintype.card_le_one_iff_subsingleton.2 (hT (T.dartLabel Γ c (Γ.rot (Γ.rot r)))
    (T.dartLabel Γ c (Γ.rot r)) (T.dual (T.dartLabel Γ c r)))
  unfold vertexProj
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  split_ifs with ha
  · rw [le_antisymm h₁ (Nat.pos_of_ne_zero (h.1 ha)), Nat.cast_one]
  · rw [not_not.1 (mt h.2 ha), Nat.cast_zero]

end FusionTheory
