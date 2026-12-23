/-
Laying a string is an isometry.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathEnds

/-!
# Laying a string is an isometry

A string can be laid along an open path on a configuration that is admissible at the vertices of the
path, when its junction fits at the start. It then changes the configuration along the path and the
labels of the two edges at the ends.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.exists_of_layOp_apply_ne_zero`: the labels at the ends.
* `FurtherNotions.BoundaryStrings.StringPath.sum_inner_layOp`: laying a string is an isometry.
-/

set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.PlaquetteCurves
  FurtherTheorems.WalkerWang

namespace FurtherNotions.BoundaryStrings.StringPath

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {Q : Type*} {K : PlaquetteCurves Γ Q} {C : StringPath K}
  {T : FusionTheory M} {B : T.Braiding} {b : {dir : E → D // Γ.IsBranching dir}} {s : M}

/-- An amplitude after a string has been laid depends on the state at the configurations that agree
off the path. -/
theorem layOp_congr {ψ' ψ : Σ a b c, T.V a b c}
    {v w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} {c' : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h : ∀ c, C.AgreeOff b c' c → v c = w c) :
    C.layOp T B b s ψ' ψ v c' = C.layOp T B b s ψ' ψ w c' := by
  rw [layOp_apply, layOp_apply]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun X' _ =>
    Finset.sum_congr rfl fun X _ => ?_
  split_ifs with hc
  · rw [h c hc.1]
  · rfl

/-- The labels at the two ends of a string where its operator has an amplitude. -/
theorem exists_of_layOp_apply_ne_zero (hC : C.stop ≠ C.start) {ψ' ψ : Σ a b c, T.V a b c}
    {v : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} {c' : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h : C.layOp T B b s ψ' ψ v c' ≠ 0) :
    ∃ c, v c ≠ 0 ∧ C.AgreeOff b c' c ∧
      (∀ w ∈ C.vertices, T.IsAdmissibleAt Γ b.1 c' w ∧ T.IsAdmissibleAt Γ b.1 c w) ∧
      (T.stringLabel Γ b (C.start.1, K.sideOfEnd b C.start) ψ = s ∧
        T.innerLabel Γ b (C.start.1, K.sideOfEnd b C.start) ψ =
          T.dartLabel Γ c (b.1 (Γ.edge C.start.1)) ∧
        T.outerLabel Γ b (C.start.1, K.sideOfEnd b C.start) ψ =
          T.dartLabel Γ c' (b.1 (Γ.edge C.start.1))) ∧
      T.stringLabel Γ b (C.stop.1, K.sideOfEnd b C.stop) ψ' = s ∧
        T.innerLabel Γ b (C.stop.1, K.sideOfEnd b C.stop) ψ' =
          T.dartLabel Γ c (b.1 (Γ.edge C.stop.1)) ∧
        T.outerLabel Γ b (C.stop.1, K.sideOfEnd b C.stop) ψ' =
          T.dartLabel Γ c' (b.1 (Γ.edge C.stop.1)) := by
  classical
  rw [layOp_apply] at h
  obtain ⟨c, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨X', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨X, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨⟨h₁, hX', hX⟩, h⟩ := ite_ne_right_iff.1 h
  have h₂ := left_ne_zero_of_mul h
  have hfit := fits_start hC h₂
  obtain ⟨c'', h₃, h₄, h₅, h₆⟩ := exists_config hC ((isLaid_stop hC hX hfit).2 _ h₂)
  obtain rfl := (h₃.trans h₁.symm).eq fun w => (h₄ w).trans (hX' w).symm
  obtain ⟨h₇, h₈⟩ := labels_stop hC hX h₂
  have hadm := fun c w => isAdmissibleAt_iff_exists_stateConfig (T := T) b.2 K.trivalent c w
  exact ⟨c, right_ne_zero_of_mul h, h₁, fun w hw => ⟨(hadm _ _).2 ⟨_, hX' ⟨w, hw⟩⟩,
    (hadm _ _).2 ⟨_, hX ⟨w, hw⟩⟩⟩, ⟨hfit.1, hfit.2.trans (congrFun (congrArg Prod.fst
      (hX ⟨_, vert_mem_vertices List.mem_cons_self⟩)) ⟨_, rfl⟩).symm, h₅.symm⟩, h₇, h₈, h₆.symm⟩

/-- **Laying a string along an open path is an isometry**, from the configurations that are
admissible at the vertices of the path and the junctions that fit at its start to the configurations
and the junctions at its end. -/
theorem sum_inner_layOp (hC : C.stop ≠ C.start) {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : ∀ w ∈ C.vertices, T.IsAdmissibleAt Γ b.1 c w) {ψ : Σ a b c, T.V a b c}
    (h₁ : T.stringLabel Γ b (C.start.1, K.sideOfEnd b C.start) ψ = s)
    (h₂ : T.innerLabel Γ b (C.start.1, K.sideOfEnd b C.start) ψ =
      T.dartLabel Γ c (b.1 (Γ.edge C.start.1)))
    (ψ₂ : Σ a b c, T.V a b c) (v : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    ∑ ψ', Inner.inner ℂ (C.layOp T B b s ψ' ψ (EuclideanSpace.single c 1))
      (C.layOp T B b s ψ' ψ₂ v) = if ψ = ψ₂ then v c else 0 := by
  classical
  choose X₀ hX₀ using fun w : C.vertices =>
    (isAdmissibleAt_iff_exists_stateConfig b.2 K.trivalent c w.1).1 (hc w.1 w.2)
  obtain ⟨hcol, hlaid⟩ := isLaid_stop (B := B) (s := s) (ψ := ψ) hC hX₀ ⟨h₁, h₂.trans
    (congrFun (congrArg Prod.fst (hX₀ ⟨_, vert_mem_vertices List.mem_cons_self⟩)) ⟨_, rfl⟩)⟩
  let Tr := C.transferMatrix T B b s
  let A (c' : (x : E ⊕ V) → T.SiteBasis Γ x) (X : C.vertices → Σ a b c, T.V a b c) : Prop :=
    C.AgreeOff b c' c ∧ ∀ w : C.vertices, localConfig Γ b.1 c' w = stateConfig Γ b.1 w (X w)
  let u : (C.vertices → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ := fun Z =>
    if Z.2 = ψ₂ then ∑ c', if A c' Z.1 then v c' else 0 else 0
  have hself : A c X₀ := ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, hX₀⟩
  have hu : u (X₀, ψ) = if ψ = ψ₂ then v c else 0 := if_congr Iff.rfl
    ((Finset.sum_eq_single c (fun c' _ hc' => if_neg fun h =>
      hc' (h.1.eq fun w => (h.2 w).trans (hX₀ w).symm)) (by simp)).trans (if_pos hself)) rfl
  have hAX : ∀ {c' X X'}, A c' X → A c' X' → X = X' := fun h h' =>
    funext fun w => stateConfig_injective b.2 K.trivalent _ ((h.2 w).symm.trans (h'.2 w))
  have hu₁ : ∀ ψ' c', C.layOp T B b s ψ' ψ (EuclideanSpace.single c 1) c' =
      ∑ X', if A c' X' then Tr (X', ψ') (X₀, ψ) else 0 := by
    intro ψ' c'
    rw [layOp_apply, Finset.sum_eq_single c, Finset.sum_congr rfl]
    · intro X' _
      rw [Finset.sum_eq_single X₀]
      · simp [A, Tr, hX₀]
      · exact fun X _ hX => if_neg fun h => hX (hAX ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, h.2.2⟩ hself)
      · simp
    · exact fun c₂ _ h => by simp [h]
    · simp
  have hu₂ : ∀ ψ' c' X', A c' X' → C.layOp T B b s ψ' ψ₂ v c' = Tr.mulVec u (X', ψ') := by
    intro ψ' c' X' h
    have hoff : ∀ c₂, C.AgreeOff b c' c₂ ↔ C.AgreeOff b c₂ c := fun c₂ =>
      ⟨fun h₂ => h₂.symm.trans h.1, fun h₂ => h.1.trans h₂.symm⟩
    rw [layOp_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [u, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₂ _ => (Finset.sum_eq_single X' (fun X'' _ h' =>
      Finset.sum_eq_zero fun X _ => if_neg fun h₂ => h' (hAX ⟨h.1, h₂.2.1⟩ h)) (by simp)).trans ?_
    exact Finset.sum_congr rfl fun X _ => if_congr (by simp [A, hoff, h.2]) rfl rfl
  have hu₃ : ∀ X' ψ', Tr (X', ψ') (X₀, ψ) ≠ 0 → ∃ c', A c' X' := fun X' ψ' h => by
    obtain ⟨c', h₁, h₂, -⟩ := exists_config hC (hlaid _ h)
    exact ⟨c', h₁, h₂⟩
  have hsum : ∀ ψ', Inner.inner ℂ (C.layOp T B b s ψ' ψ (EuclideanSpace.single c 1))
      (C.layOp T B b s ψ' ψ₂ v) = ∑ X', star (Tr (X', ψ') (X₀, ψ)) * Tr.mulVec u (X', ψ') := by
    intro ψ'
    rw [PiLp.inner_apply]
    have h : ∀ c', Inner.inner ℂ (C.layOp T B b s ψ' ψ (EuclideanSpace.single c 1) c')
        (C.layOp T B b s ψ' ψ₂ v c') =
          ∑ X', if A c' X' then star (Tr (X', ψ') (X₀, ψ)) * Tr.mulVec u (X', ψ') else 0 := by
      intro c'
      rw [RCLike.inner_apply', hu₁, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun X' _ => ?_
      split_ifs with h
      · rw [hu₂ _ _ _ h]
        rfl
      · simp
    simp only [h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X' _ => ?_
    by_cases h0 : Tr (X', ψ') (X₀, ψ) = 0
    · simp [h0]
    · obtain ⟨c', hc'⟩ := hu₃ X' ψ' h0
      refine (Finset.sum_eq_single c' (fun c'' _ h => if_neg fun h' => h ?_) (by simp)).trans
        (if_pos hc')
      exact (h'.1.trans hc'.1.symm).eq fun w => (h'.2 w).trans (hc'.2 w).symm
  simp only [hsum]
  rw [← Fintype.sum_prod_type_right (f := fun Y => star (Tr Y (X₀, ψ)) * Tr.mulVec u Y), ← hu]
  have h : ∑ Y, star (Tr Y (X₀, ψ)) * Tr.mulVec u Y =
      (Tr.conjTranspose * Tr).mulVec u (X₀, ψ) := by
    rw [← Matrix.mulVec_mulVec]
    rfl
  rw [h, Matrix.mulVec, dotProduct]
  simp only [Tr, hcol, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end FurtherNotions.BoundaryStrings.StringPath
