/-
The end of a string at a vertex with an empty leg.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.VisitUnitary
import Canon.Lemmas.LatticeConjectures.Basic
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathEntries
import Canon.Lemmas.FurtherTheorems.WalkerWang.VisitExchange

/-!
# A string that turns from an empty edge or into one

A vertex with an empty leg is a point on the middle of an edge. When a string comes to this vertex
along the empty leg and turns into the edge, it is fused there into the edge, and the vertex gets
the state of the junction from which the end of the string hangs now. In the same way the junction
becomes the state of the vertex when a string leaves the edge along the empty leg.

## Main results

* `LatticeConjectures.PlaquetteCurves.visitMatrix_incoming`: from the empty leg into the edge.
* `LatticeConjectures.PlaquetteCurves.visitMatrix_outgoing`: from the edge into the empty leg.
-/

-- the matrices of the steps need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory FurtherTheorems.WalkerWang

universe u

namespace FusionTheory

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] {T : FusionTheory M} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {s : M} {d : D}

/-- A sum over the splittings of a label into the vacuum and another one. -/
theorem sum_unitR {A : Type*} [AddCommMonoid A] {W : M → Type*} [∀ e, Fintype (W e)] (c : M)
    (f : (Σ e, T.V T.one e c × W e) → A) : ∑ r, f r = ∑ w, f ⟨c, T.unitR c, w⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single c, Fintype.sum_prod_type,
    Fintype.sum_eq_single (T.unitR c) fun g hg => absurd (T.unitR_unique c g) hg]
  intro e he
  have : IsEmpty (T.V T.one e c) := ⟨fun g => he (T.vacuum_left e c g)⟩
  exact Fintype.sum_empty _

/-- A sum over the splittings of any label into the vacuum and a given one. -/
theorem sum_unitR_left {A : Type*} [AddCommMonoid A] {W : M → Type*} [∀ e, Fintype (W e)] (c : M)
    (f : (Σ e, T.V T.one c e × W e) → A) : ∑ r, f r = ∑ w, f ⟨c, T.unitR c, w⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single c, Fintype.sum_prod_type,
    Fintype.sum_eq_single (T.unitR c) fun g hg => absurd (T.unitR_unique c g) hg]
  intro e he
  have : IsEmpty (T.V T.one c e) := ⟨fun g => he (T.vacuum_left c e g).symm⟩
  exact Fintype.sum_empty _

/-- The end of a string swings to the left of an empty edge that goes out. -/
theorem crossMatrix_unitR (B : T.Braiding) (ho : b.1 (Γ.edge d) = d) (top back : Bool)
    (j : Σ a b c, T.V a b c) : T.crossMatrix B Γ b s d top back j ⟨T.one, s, s, T.unitR s⟩ =
      if j = ⟨s, T.one, s, T.unitL s⟩ then 1 else 0 := by
  rw [crossMatrix, if_pos ho]
  simp only [Matrix.sum_apply]
  rw [Fintype.sum_eq_single T.one, Fintype.sum_eq_single s, Fintype.sum_eq_single (T.unitR s),
    Fintype.sum_eq_single (T.unitL s) fun g hg => absurd (T.unitL_unique s g) hg]
  · simp [Matrix.single_apply, B.R_vacuum_left, B.R_vacuum_right, eq_comm]
  · exact fun g hg => absurd (T.unitR_unique s g) hg
  · intro u hu
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    rw [Matrix.single_apply, if_neg fun e => hu (congrArg (fun x => x.2.2.1) e.2)]
  · intro u hu
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => ?_
    rw [Matrix.single_apply, if_neg fun e => hu (congrArg (fun x => x.1) e.2)]

/-- The end of a string swings to the right of an empty edge that comes in. -/
theorem crossMatrix_unitL (B : T.Braiding) (ho : b.1 (Γ.edge d) ≠ d) (top : Bool)
    (j : Σ a b c, T.V a b c) : T.crossMatrix B Γ b s d top false j ⟨s, T.one, s, T.unitL s⟩ =
      if j = ⟨T.one, s, s, T.unitR s⟩ then 1 else 0 := by
  rw [crossMatrix, if_neg ho]
  simp only [Matrix.sum_apply]
  rw [Fintype.sum_eq_single T.one, Fintype.sum_eq_single s, Fintype.sum_eq_single (T.unitL s),
    Fintype.sum_eq_single (T.unitR s) fun g hg => absurd (T.unitR_unique s g) hg]
  · simp [Matrix.single_apply, B.R_vacuum_left, B.R_vacuum_right, eq_comm]
  · exact fun g hg => absurd (T.unitL_unique s g) hg
  · intro u hu
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    rw [Matrix.single_apply, if_neg fun e => hu (congrArg (fun x => x.2.2.1) e.2)]
  · intro u hu
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => ?_
    rw [Matrix.single_apply, if_neg fun e => hu (congrArg (fun x => x.2.1) e.2)]

/-- The end of a string slides from an empty leg that comes in to the next one. -/
theorem slideMatrix_incoming (h₀ : ¬ Γ.IsRoot b.1 d) (h₁ : ¬ Γ.IsRoot b.1 (Γ.rot d))
    (ho : b.1 (Γ.edge d) ≠ d) (c : M) (y k : Σ a b c, T.V a b c) :
    T.slideMatrix Γ b s d (y, k) (⟨T.one, c, c, T.unitR c⟩, ⟨T.one, s, s, T.unitR s⟩) =
      if k = y ∧ y.1 = s ∧ y.2.2.1 = c then
        ((Real.sqrt (T.qdim y.2.1 / (T.qdim s * T.qdim c)) : ℝ) : ℂ) else 0 := by
  have h : T.slideMatrix Γ b s d (y, k) (⟨T.one, c, c, T.unitR c⟩, ⟨T.one, s, s, T.unitR s⟩) =
      ∑ e, ∑ η : T.V s e c, if (y, k) = (⟨s, e, c, η⟩, ⟨s, e, c, η⟩) then
        ((Real.sqrt (T.qdim e / (T.qdim s * T.qdim c)) : ℝ) : ℂ) else 0 := by
    rw [slideMatrix, if_neg h₀, if_neg h₁, if_neg ho]
    simp only [Matrix.sum_apply]
    rw [Fintype.sum_eq_single T.one]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Fintype.sum_eq_single c]
      · simp only [sum_unitR, sum_unitR_left, F_vacuum_left, LatticeConjectures.qdim_vacuum,
          one_mul]
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [Fintype.sum_eq_single η fun η' h => by simp [h.symm]]
        simp only [Matrix.single_apply, and_true, mul_one, if_true, eq_comm (b := (y, k))]
      · intro u hu
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
        rw [Matrix.single_apply, if_neg fun e => hu (congrArg (fun x => x.1.2.2.1) e.2)]
    · intro u hu
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      rw [Matrix.single_apply, if_neg fun e => hu (congrArg (fun x => x.1.1) e.2)]
  rw [h]
  split_ifs with h'
  · obtain ⟨a, e, u, η⟩ := y
    obtain ⟨rfl, rfl, rfl⟩ := h'
    rw [Fintype.sum_eq_single e, Fintype.sum_eq_single η, if_pos rfl]
    · intro η' hη
      simp [hη.symm]
    · exact fun e' he => Finset.sum_eq_zero fun η' _ =>
        if_neg fun e₁ => he (congrArg (fun x => x.1.2.1) e₁).symm
  · refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun η _ => if_neg fun e₁ => h' ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁
    exact ⟨rfl, rfl, rfl⟩

/-- The end of a string slides to an empty leg that goes out. -/
theorem slideMatrix_outgoing (h₀ : ¬ Γ.IsRoot b.1 d) (h₁ : ¬ Γ.IsRoot b.1 (Γ.rot d))
    (ho : b.1 (Γ.edge d) = d) {e c : M} (η : T.V s e c)
    (X : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    T.slideMatrix Γ b s d X (⟨T.one, c, c, T.unitR c⟩, ⟨s, e, c, η⟩) =
      if X = (⟨s, e, c, η⟩, ⟨T.one, s, s, T.unitR s⟩) then 1 else 0 := by
  rw [slideMatrix, if_neg h₀, if_neg h₁, if_pos ho]
  simp only [Matrix.sum_apply]
  rw [Fintype.sum_eq_single T.one, Fintype.sum_eq_single e, Fintype.sum_eq_single c]
  · simp only [sum_unitR, sum_unitR_left, F_vacuum_left]
    rw [Finset.sum_comm, Fintype.sum_eq_single η, Fintype.sum_eq_single η fun η' h => by simp [h]]
    · simp [Matrix.single_apply, eq_comm]
    · intro η' h
      refine Finset.sum_eq_zero fun _ _ => ?_
      rw [Matrix.single_apply, if_neg]
      rintro ⟨-, e⟩
      simp [h] at e
  · intro u hu
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    rw [Matrix.single_apply, if_neg fun e => hu (congrArg (fun x => x.1.2.2.1) e.2)]
  · intro u hu
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => ?_
    rw [Matrix.single_apply, if_neg fun e => hu (congrArg (fun x => x.2.2.1) e.2)]
  · intro u hu
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    rw [Matrix.single_apply, if_neg fun e => hu (congrArg (fun x => x.1.1) e.2)]

end FusionTheory

namespace LatticeConjectures.PlaquetteCurves

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] {T : FusionTheory M} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {s : M} {Q : Type*} {K : PlaquetteCurves Γ Q}
  {x : Γ.SidePoint K.mid K.corner}

/-- The steps of a visit that passes one corner. -/
theorem visitSteps_of_rot (hx : x.2.1 = false) (hy : (K.chord x).2.1 = false)
    (h : (K.chord x).1 = Γ.rot x.1) : K.visitSteps b x =
      (if b.1 (Γ.edge x.1) = x.1 then [] else [Sum.inl (Sum.inr (x.1, x.2.2.1, false))]) ++
        Sum.inl (Sum.inl x.1) :: if b.1 (Γ.edge (Γ.rot x.1)) = Γ.rot x.1 then
          [Sum.inl (Sum.inr (Γ.rot x.1, x.2.2.1, false))] else [] := by
  have hl : K.visitLength x = 1 := K.visitLength_eq_one ((joinPoint_side _).trans hy)
  have hp : legsPassed x (K.chord x) = 1 := by
    rw [legsPassed, if_neg, if_pos h.symm]
    rw [h]
    exact (K.trivalent.rot_ne x.1).symm
  rw [visitSteps, visitPoints, hl]
  simp [List.iterate, chordSteps, hp, hx, hy, h]

/-- If two neighbouring edges both come in or both go out, the root is the third one. -/
theorem not_isRoot_of_rot (hΓ : Γ.IsTrivalent) {d : D}
    (h : b.1 (Γ.edge d) = d ↔ b.1 (Γ.edge (Γ.rot d)) = Γ.rot d) :
    ¬ Γ.IsRoot b.1 d ∧ ¬ Γ.IsRoot b.1 (Γ.rot d) := by
  constructor
  · rintro ⟨h₁, -⟩
    tauto
  · rintro ⟨-, h₂⟩
    rw [hΓ.rot_rot_rot] at h₂
    tauto

/-- The labels of a state at a vertex where two neighbouring edges both come in or both go out. -/
theorem stateLabel_of_rot (hΓ : Γ.IsTrivalent) {d : D}
    (h : b.1 (Γ.edge d) = d ↔ b.1 (Γ.edge (Γ.rot d)) = Γ.rot d) (y : Σ a b c, T.V a b c) :
    stateLabel Γ b.1 y d = (if b.1 (Γ.edge d) = d then y.2.1 else y.1) ∧
      stateLabel Γ b.1 y (Γ.rot d) = (if b.1 (Γ.edge d) = d then y.1 else y.2.1) ∧
      stateLabel Γ b.1 y (Γ.rot (Γ.rot d)) = y.2.2.1 := by
  obtain ⟨h₀, h₁⟩ := not_isRoot_of_rot hΓ h
  obtain ⟨r, ⟨hr, hr'⟩, -⟩ := b.2.existsUnique_isRoot hΓ (Γ.vert d)
  have h₂ : Γ.IsRoot b.1 (Γ.rot (Γ.rot d)) := by
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hr with rfl | rfl | rfl
    exacts [absurd hr' h₀, absurd hr' h₁, hr']
  simp only [stateLabel, h₀, h₁, h₂, if_true, if_false, ← h, and_self]

/-- The configurations with a given state at a vertex where two neighbouring edges both come in or
both go out. -/
theorem localConfig_eq_iff_of_rot (hΓ : Γ.IsTrivalent) {d : D}
    (h : b.1 (Γ.edge d) = d ↔ b.1 (Γ.edge (Γ.rot d)) = Γ.rot d)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} {y : Σ a b c, T.V a b c} :
    localConfig Γ b.1 c (Γ.vert d) = stateConfig Γ b.1 (Γ.vert d) y ↔
      (T.dartLabel Γ c (b.1 (Γ.edge d)) = (if b.1 (Γ.edge d) = d then y.2.1 else y.1) ∧
        T.dartLabel Γ c (b.1 (Γ.edge (Γ.rot d))) = (if b.1 (Γ.edge d) = d then y.1 else y.2.1) ∧
        T.dartLabel Γ c (b.1 (Γ.edge (Γ.rot (Γ.rot d)))) = y.2.2.1) ∧
      c (Sum.inr (Γ.vert d)) = stateSite y := by
  obtain ⟨h₀, h₁, h₂⟩ := stateLabel_of_rot hΓ h y
  rw [← h₀, ← h₁, ← h₂]
  refine Prod.ext_iff.trans (and_congr_left' ⟨fun h => ⟨congrFun h ⟨d, rfl⟩,
    congrFun h ⟨Γ.rot d, Γ.vert_rot_apply d⟩, congrFun h ⟨Γ.rot (Γ.rot d),
      (Γ.vert_rot_apply _).trans (Γ.vert_rot_apply d)⟩⟩, ?_⟩)
  rintro ⟨h₃, h₄, h₅⟩
  funext ⟨x, hx⟩
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hx with rfl | rfl | rfl
  exacts [h₃, h₄, h₅]

/-- A visit that comes at once to the middle of an edge ends there. -/
theorem exitPoint_eq_chord (hy : (K.chord x).2.1 = false) : K.exitPoint x = K.chord x := by
  rw [exitPoint, K.visitLength_eq_one ((joinPoint_side _).trans hy)]
  rfl

variable [DecidableEq V] (B : T.Braiding)

/-- **A string that turns from an empty edge into another one.** The vertex gets the state of the
junction from which the end hangs on this edge. -/
theorem visitMatrix_incoming (hx : x.2.1 = false) (hy : (K.chord x).2.1 = false)
    (h : (K.chord x).1 = Γ.rot x.1) (ho : b.1 (Γ.edge x.1) ≠ x.1)
    (ho' : b.1 (Γ.edge (Γ.rot x.1)) ≠ Γ.rot x.1) (c : M) (y k j : Σ a b c, T.V a b c) :
    K.visitMatrix T B b s x (y, k) (⟨T.one, c, c, T.unitR c⟩, j) =
      if j = ⟨s, T.one, s, T.unitL s⟩ ∧ k = y ∧ y.1 = s ∧ y.2.2.1 = c then
        ((Real.sqrt (T.qdim y.2.1 / (T.qdim s * T.qdim c)) : ℝ) : ℂ) else 0 := by
  by_cases hj : j = ⟨s, T.one, s, T.unitL s⟩
  · obtain ⟨h₀, h₁⟩ := not_isRoot_of_rot (b := b) K.trivalent (iff_of_false ho ho')
    rw [hj, visitMatrix, visitSteps_of_rot hx hy h, if_neg ho, if_neg ho']
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.prod_cons, List.prod_nil, mul_one, true_and]
    rw [Matrix.mul_apply,
      Fintype.sum_eq_single (⟨T.one, c, c, T.unitR c⟩, ⟨T.one, s, s, T.unitR s⟩)]
    · simp only [localStep, slideMatrix_incoming h₀ h₁ ho, Matrix.of_apply, if_true,
        crossMatrix_unitL B ho, mul_one]
    · intro z hz
      refine mul_eq_zero_of_right _ ?_
      simp only [localStep, Matrix.of_apply, crossMatrix_unitL B ho]
      rw [← ite_and]
      exact if_neg fun e => hz (Prod.ext e.1 e.2)
  · rw [if_neg fun h => hj h.1]
    by_contra h₀
    obtain ⟨h₁, h₂, -⟩ := FurtherTheorems.WalkerWang.labels_of_visitMatrix_ne_zero hx
      (by rw [exitPoint_eq_chord hy, h]; exact K.trivalent.rot_ne x.1) h₀ (d := x.1) (if_pos rfl)
    rw [(stateLabel_of_rot K.trivalent (iff_of_false ho ho') _).1, if_neg ho] at h₂
    obtain ⟨a, e, u, η⟩ := j
    simp only [runsAlong, ho, decide_false, Bool.xor_false, decide_true, junctionOld, cond_true]
      at h₁ h₂
    subst h₁ h₂
    obtain rfl := T.vacuum_right _ _ η
    exact hj (by rw [T.unitL_unique _ η])

/-- **A string that turns from an edge into an empty one.** The vertex gets the state of the
junction from which the end hung on this edge. -/
theorem visitMatrix_outgoing (hx : x.2.1 = false) (hy : (K.chord x).2.1 = false)
    (h : (K.chord x).1 = Γ.rot x.1) (ho : b.1 (Γ.edge x.1) = x.1)
    (ho' : b.1 (Γ.edge (Γ.rot x.1)) = Γ.rot x.1) (c : M) (y k j : Σ a b c, T.V a b c) :
    K.visitMatrix T B b s x (y, k) (⟨T.one, c, c, T.unitR c⟩, j) =
      if k = ⟨s, T.one, s, T.unitL s⟩ ∧ j = y ∧ y.1 = s ∧ y.2.2.1 = c then 1 else 0 := by
  by_cases hj : j.1 = s ∧ j.2.2.1 = c
  · obtain ⟨a, e, u, η⟩ := j
    obtain ⟨rfl, rfl⟩ := hj
    obtain ⟨h₀, h₁⟩ := not_isRoot_of_rot (b := b) K.trivalent (iff_of_true ho ho')
    rw [visitMatrix, visitSteps_of_rot hx hy h, if_pos ho, if_pos ho']
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [Matrix.mul_apply, Fintype.sum_eq_single (⟨a, e, u, η⟩, ⟨T.one, a, a, T.unitR a⟩)]
    · simp only [localStep, slideMatrix_outgoing h₀ h₁ ho, Matrix.of_apply, if_true,
        crossMatrix_unitR B ho', mul_one, ← ite_and]
      refine if_congr ⟨?_, fun h => ⟨h.2.1.symm, h.1⟩⟩ rfl rfl
      rintro ⟨rfl, h₁⟩
      exact ⟨h₁, rfl, rfl, rfl⟩
    · intro z hz
      refine mul_eq_zero_of_right _ ?_
      simp only [localStep, slideMatrix_outgoing h₀ h₁ ho]
      exact if_neg hz
  · rw [if_neg fun ⟨_, h₁, h₂, h₃⟩ => hj ⟨h₁ ▸ h₂, h₁ ▸ h₃⟩]
    by_contra h₀
    obtain ⟨h₁, h₂, -⟩ := FurtherTheorems.WalkerWang.labels_of_visitMatrix_ne_zero hx
      (by rw [exitPoint_eq_chord hy, h]; exact K.trivalent.rot_ne x.1) h₀ (d := x.1) (if_pos rfl)
    rw [(stateLabel_of_rot K.trivalent (iff_of_true ho ho') _).1, if_pos ho] at h₂
    simp only [runsAlong, ho, decide_true, Bool.xor_true, junctionOld, Bool.not_true, cond_false]
      at h₁ h₂
    exact hj ⟨h₁, h₂.symm⟩

end LatticeConjectures.PlaquetteCurves
