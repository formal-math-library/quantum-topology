/-
Two visits one after the other at a splitting vertex.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingChord
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingStanding

/-!
# Two visits one after the other at a splitting vertex

While an end runs through its visit another one waits on a leg or has already arrived on one. A
state with junctions on two legs is one morphism, whichever junction stands
(`SplittingVertex.doubleVec_regroup`), so two walks one after the other are moves of two points,
and their matrix in the states with two junctions is the product of the two matrices summed over
the state between them.

## Main definitions

* `FusionTheory.SplittingVertex.Double`: a state with a standing junction and another one.
* `FusionTheory.SplittingVertex.doubleVec`: its morphism.
* `FusionTheory.SplittingVertex.Visit.besideHom`: the moves of a visit beside a standing end.
* `FusionTheory.SplittingVertex.pairMatrix`: the matrix of two walks one after the other.

## Main results

* `FusionTheory.SplittingVertex.phase_smul_doubleVec_comp_pair`: two walks as moves of two points.
* `FusionTheory.SplittingVertex.pairMatrix_eq_sum_matrix`: their matrix is the product of the
  matrices of the walks.
* `FusionTheory.SplittingVertex.doubleVec_comp_adjointHom`: the morphisms are orthonormal.
-/

open CategoryTheory MonoidalCategory BraidSlide

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

namespace SplittingVertex

/-- A standing end with label `s` on the leg `d₂`, and a state with a junction of an end with
label `t` on the leg `d₁`. -/
abbrev Double (s t : M) (d₁ d₂ : Leg) (F : Frame M) : Type u :=
  Σ e : M, StandJunction T s d₂ e F ×
    Tree T t (d₁, true) (F.set d₂ e .root) (F.set d₂ e .fst) (F.set d₂ e .snd)

variable {T}

/-- A state with two junctions on two legs, read with the other one standing. -/
def regroup {s t : M} {F : Frame M} : ∀ {d₁ d₂ : Leg}, d₁ ≠ d₂ →
    Double T s t d₁ d₂ F → Double T t s d₂ d₁ F
  | .fst, .snd, _, ⟨e, j, d, k, x⟩ => ⟨d, k, e, j, x⟩
  | .fst, .root, _, ⟨e, j, d, k, x⟩ => ⟨d, k, e, j, x⟩
  | .snd, .fst, _, ⟨e, j, d, k, x⟩ => ⟨d, k, e, j, x⟩
  | .snd, .root, _, ⟨e, j, d, k, x⟩ => ⟨d, k, e, j, x⟩
  | .root, .fst, _, ⟨e, j, d, k, x⟩ => ⟨d, k, e, j, x⟩
  | .root, .snd, _, ⟨e, j, d, k, x⟩ => ⟨d, k, e, j, x⟩
  | .fst, .fst, h, _ => absurd rfl h
  | .snd, .snd, h, _ => absurd rfl h
  | .root, .root, h, _ => absurd rfl h

/-- The morphism of a state with a standing junction and another one. -/
noncomputable def doubleVec {s t : M} {d₁ d₂ : Leg} {F : Frame M} (D : Double T s t d₁ d₂ F) :
    simpleObj T (F .root) ⟶ standWord T s t F (standSlot d₂ (gap (d₁, true))) :=
  stand d₂ D.2.1 (vec D.2.2)

/-- The configurations of two ends on two legs, with the names exchanged. -/
noncomputable def regroupIso (s t : M) (F : Frame M) : ∀ {d₁ d₂ : Leg}, d₁ ≠ d₂ →
    (standWord T s t F (standSlot d₂ (gap (d₁, true))) ≅
      standWord T t s F (standSlot d₁ (gap (d₂, true))))
  | .fst, .snd, _ => swapPair _ _ (standSlot .snd 0) _
  | .fst, .root, _ => swapPair _ _ (standSlot .root 0) _
  | .snd, .fst, _ => swapPair _ _ (standSlot .fst 1) _
  | .snd, .root, _ => swapPair _ _ (standSlot .root 1) _
  | .root, .fst, _ => swapPair _ _ (standSlot .fst 0) _
  | .root, .snd, _ => swapPair _ _ (standSlot .snd 0) _
  | .fst, .fst, h => absurd rfl h
  | .snd, .snd, h => absurd rfl h
  | .root, .root, h => absurd rfl h

/-- Junctions on the two upper legs may be attached in either order. -/
theorem regroup_legs {U D E A B P Q : T.Obj} (σ : U ⟶ D ⊗ E) (k : D ⟶ P ⊗ A)
    (j : E ⟶ Q ⊗ B) :
    (σ ≫ k ▷ E ≫ (α_ P A E).hom ≫ P ◁ A ◁ (ρ_ E).inv) ≫
        P ◁ (𝟙 A ⊗ₘ (j ⊗ₘ 𝟙 (𝟙_ T.Obj))) ≫ P ◁ A ◁ (α_ Q B (𝟙_ T.Obj)).hom =
      (σ ≫ D ◁ j ≫ D ◁ Q ◁ (ρ_ B).inv) ≫ (k ⊗ₘ Q ◁ (𝟙 B ⊗ₘ 𝟙 (𝟙_ T.Obj))) ≫
        (α_ P A (Q ⊗ (B ⊗ 𝟙_ T.Obj))).hom := by
  simp only [tensorHom_def, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id,
    Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc]
  monoidal

/-- Below an end standing on the root, a junction on the first leg regroups by an associator. -/
theorem regroup_root_fst {U D E A B P Q : T.Obj} (σ : D ⟶ E ⊗ B) (k : U ⟶ P ⊗ D)
    (j : E ⟶ Q ⊗ A) :
    (k ≫ P ◁ σ ≫ P ◁ E ◁ (ρ_ B).inv) ≫ P ◁ (j ⊗ₘ (𝟙 B ⊗ₘ 𝟙 (𝟙_ T.Obj))) ≫
        P ◁ (α_ Q A (B ⊗ 𝟙_ T.Obj)).hom =
      k ≫ P ◁ (σ ≫ j ▷ B ≫ (α_ Q A B).hom ≫ Q ◁ A ◁ (ρ_ B).inv) := by
  simp only [tensorHom_def, id_whiskerRight, whiskerLeft_id, Category.comp_id,
    Category.assoc, whiskerLeft_comp]
  rw [← whiskerLeft_comp_assoc P (E ◁ (ρ_ B).inv), whisker_exchange, whiskerLeft_comp_assoc]
  monoidal

/-- Below an end standing on the root, a junction on the second leg regroups by an associator. -/
theorem regroup_root_snd {U D E A B P Q : T.Obj} (σ : D ⟶ A ⊗ E) (k : U ⟶ P ⊗ D)
    (j : E ⟶ Q ⊗ B) :
    (k ≫ P ◁ σ ≫ P ◁ A ◁ (ρ_ E).inv) ≫ P ◁ (𝟙 A ⊗ₘ (j ⊗ₘ 𝟙 (𝟙_ T.Obj))) ≫
        P ◁ A ◁ (α_ Q B (𝟙_ T.Obj)).hom =
      k ≫ P ◁ (σ ≫ A ◁ j ≫ A ◁ Q ◁ (ρ_ B).inv) := by
  simp only [tensorHom_def, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id,
    Category.assoc, whiskerLeft_comp]
  monoidal

/-- A state with two junctions is the same morphism whichever junction stands. -/
theorem doubleVec_regroup {s t : M} {F : Frame M} {d₁ d₂ : Leg} (h : d₁ ≠ d₂)
    (D : Double T s t d₁ d₂ F) :
    doubleVec D ≫ (regroupIso s t F h).hom = doubleVec (regroup h D) := by
  rcases d₁ with _ | _ | _ <;> rcases d₂ with _ | _ | _ <;> try exact absurd rfl h
  all_goals obtain ⟨e, j, d, k, x⟩ := D
  all_goals refine (Category.comp_id _).trans ?_
  · exact regroup_root_fst (splitting x) (splitting k) (splitting j)
  · exact regroup_root_snd (splitting x) (splitting k) (splitting j)
  · exact (regroup_root_fst (splitting x) (splitting j) (splitting k)).symm
  · exact regroup_legs (splitting x) (splitting k) (splitting j)
  · exact (regroup_root_snd (splitting x) (splitting j) (splitting k)).symm
  · exact (regroup_legs (splitting x) (splitting j) (splitting k)).symm

/-- A tree is determined by its state and junction, labels included. -/
theorem eq_of_state_junction {s : M} : ∀ {P : Pos} {u a b u' a' b' : M}
    {x : Tree T s P u a b} {y : Tree T s P u' a' b'}, x.state = y.state → x.junction = y.junction →
      (⟨u, a, b, x⟩ : Σ u a b, Tree T s P u a b) = ⟨u', a', b', y⟩
  | (.root, true), _, _, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, h, h' => by
    simp only [Tree.state, Tree.junction] at h h'
    cases h; cases h'; rfl
  | (.root, false), _, _, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, h, h' => by
    simp only [Tree.state, Tree.junction] at h h'
    cases h; cases h'; rfl
  | (.fst, true), _, _, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, h, h' => by
    simp only [Tree.state, Tree.junction] at h h'
    cases h; cases h'; rfl
  | (.fst, false), _, _, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, h, h' => by
    simp only [Tree.state, Tree.junction] at h h'
    cases h; cases h'; rfl
  | (.snd, true), _, _, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, h, h' => by
    simp only [Tree.state, Tree.junction] at h h'
    cases h; cases h'; rfl
  | (.snd, false), _, _, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, h, h' => by
    simp only [Tree.state, Tree.junction] at h h'
    cases h; cases h'; rfl

/-- The rows of the matrix of a walk at the state and junction of a tree. -/
theorem Walk.matrix_apply (B : T.Braiding) {s u a b : M} {P Q : Pos} (w : Walk P Q)
    (t : Tree T s P u a b) (X' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    w.matrix B s X' (t.state, t.junction) =
      ∑ t' : Tree T s Q u a b,
        if (t'.state, t'.junction) = X' then w.coeff B s u a b t t' else 0 := by
  rw [Walk.matrix, Matrix.of_apply]
  let G : (Σ u a b, Tree T s P u a b) → ℂ := fun p =>
    ∑ t' : Tree T s Q p.1 p.2.1 p.2.2.1,
      if (t'.state, t'.junction) = X' ∧ (p.2.2.2.state, p.2.2.2.junction) = (t.state, t.junction) then
        w.coeff B s p.1 p.2.1 p.2.2.1 p.2.2.2 t' else 0
  have h : ∑ p, G p = G ⟨u, a, b, t⟩ := by
    refine Fintype.sum_eq_single _ fun p hp => ?_
    refine Finset.sum_eq_zero fun t' _ => if_neg fun hh => hp ?_
    exact eq_of_state_junction (Prod.ext_iff.1 hh.2).1 (Prod.ext_iff.1 hh.2).2
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [Fintype.sum_sigma, G]
  · simp [G]

variable (B : T.Braiding)

/-- The moves of a visit beside a standing end. -/
noncomputable def Visit.besideHom (s t : M) (d : Leg) (F : Frame M) :
    ∀ {x z : Stop}, Visit x z →
      (standWord T s t F (standSlot d (gap x.pos)) ≅ standWord T s t F (standSlot d (gap z.pos)))
  | _, _, .nil _ => Iso.refl _
  | _, _, .cons c v =>
    let _ := B.braidedCategory
    moveSecond c.over c.over (simpleObj T s) (simpleObj T t)
      [simpleObj T (F .fst), simpleObj T (F .snd)] (standSlot d (gap c.src.pos))
      (standSlot d (gap c.tgt.pos)) ≪≫ v.besideHom s t d F

/-- A visit beside a standing end is the visit of the moving end alone. -/
theorem Visit.stand_comp_besideHom {s t : M} (d : Leg) {e : M} {F : Frame M}
    (j : StandJunction T s d e F) : ∀ {x z : Stop} (v : Visit x z)
    (f : simpleObj T (F.set d e .root) ⟶ frameWord T (simpleObj T t) (F.set d e) (gap x.pos)),
      stand d j f ≫ (v.besideHom B s t d F).hom =
        stand d j (f ≫ (v.hom B (simpleObj T t) (F.set d e .fst) (F.set d e .snd)).hom)
  | _, _, .nil _, f => by simp [Visit.besideHom, Visit.hom]
  | _, _, .cons c v, f => by
    simp only [Visit.besideHom, Visit.hom, Iso.trans_hom]
    rw [← Category.assoc, stand_comp_moveSecond, v.stand_comp_besideHom d j, Category.assoc]

/-- The matrix of a walk beside a standing end. -/
noncomputable def Walk.besideMatrix (s t : M) (d : Leg) (F : Frame M) {a z : Leg}
    (w : Walk (a, true) (z, true)) : Matrix (Double T s t a d F) (Double T s t z d F) ℂ :=
  fun D D' => ∑ t', if D' = ⟨D.1, D.2.1, t'⟩ then
    w.coeff B t (F.set d D.1 .root) (F.set d D.1 .fst) (F.set d D.1 .snd) D.2.2 t' else 0

/-- A walk beside a standing end, on the morphisms of states with two junctions. -/
theorem Walk.phase_smul_doubleVec_comp {s t : M} {d a z : Leg} {F : Frame M}
    (w : Walk (a, true) (z, true))
    (e₂ : standWord T s t F (standSlot d (gap (a, true))) ≅
      standWord T s t F (standSlot d (gap (z, true))))
    (h : ∀ {e : M} (j : StandJunction T s d e F)
      (f : simpleObj T (F.set d e .root) ⟶ frameWord T (simpleObj T t) (F.set d e) (gap (a, true))),
      stand d j f ≫ e₂.hom =
        stand d j (f ≫ (w.hom B (simpleObj T t) (F.set d e .fst) (F.set d e .snd)).hom))
    (D : Double T s t a d F) :
    w.phase B t • (doubleVec D ≫ e₂.hom) =
      ∑ D', w.besideMatrix B s t d F D D' • doubleVec D' := by
  obtain ⟨e, j, x⟩ := D
  have h1 := congrArg (stand d j) (w.phase_smul_vec_comp B x)
  rw [stand_sum] at h1
  rw [doubleVec, h]
  refine Eq.trans ?_ (h1.trans ?_)
  · have h2 := stand_sum (T := T) (Finset.univ : Finset (Fin 1)) (fun _ => w.phase B t) d j
      (fun _ => vec x ≫ (w.hom B (simpleObj T t) (F.set d e .fst) (F.set d e .snd)).hom)
    simpa using h2.symm
  · simp only [Walk.besideMatrix, Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    rfl

/-- The matrix of two walks one after the other, the first one beside the end of the second that
waits on the leg `d`. -/
noncomputable def pairMatrix {s t : M} {F : Frame M} {a z d d' : Leg} (h : z ≠ d)
    (w : Walk (a, true) (z, true)) (w' : Walk (d, true) (d', true)) :
    Matrix (Double T s t a d F) (Double T t s d' z F) ℂ :=
  fun D D' => ∑ D₁ : Double T s t z d F,
    w.besideMatrix B s t d F D D₁ * w'.besideMatrix B t s z F (regroup h D₁) D'

/-- Two walks one after the other, on the morphisms of states with two junctions. -/
theorem phase_smul_doubleVec_comp_pair {s t : M} {F : Frame M} {a z d d' : Leg} (h : z ≠ d)
    (w : Walk (a, true) (z, true)) (w' : Walk (d, true) (d', true))
    (e₂ : standWord T s t F (standSlot d (gap (a, true))) ≅
      standWord T s t F (standSlot d (gap (z, true))))
    (he : ∀ {e : M} (j : StandJunction T s d e F)
      (f : simpleObj T (F.set d e .root) ⟶ frameWord T (simpleObj T t) (F.set d e) (gap (a, true))),
      stand d j f ≫ e₂.hom =
        stand d j (f ≫ (w.hom B (simpleObj T t) (F.set d e .fst) (F.set d e .snd)).hom))
    (e₂' : standWord T t s F (standSlot z (gap (d, true))) ≅
      standWord T t s F (standSlot z (gap (d', true))))
    (he' : ∀ {e : M} (j : StandJunction T t z e F)
      (f : simpleObj T (F.set z e .root) ⟶ frameWord T (simpleObj T s) (F.set z e) (gap (d, true))),
      stand z j f ≫ e₂'.hom =
        stand z j (f ≫ (w'.hom B (simpleObj T s) (F.set z e .fst) (F.set z e .snd)).hom))
    (D : Double T s t a d F) :
    (w.phase B t * w'.phase B s) •
        (doubleVec D ≫ e₂.hom ≫ (regroupIso s t F h).hom ≫ e₂'.hom) =
      ∑ D', pairMatrix B h w w' D D' • doubleVec D' := by
  have h1 := congrArg (· ≫ (regroupIso s t F h).hom ≫ e₂'.hom)
    (w.phase_smul_doubleVec_comp B e₂ he D)
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc] at h1
  rw [mul_comm, mul_smul, h1, Finset.smul_sum]
  simp only [pairMatrix, Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D₁ _ => ?_
  rw [smul_comm, ← Category.assoc (doubleVec D₁), doubleVec_regroup,
    w'.phase_smul_doubleVec_comp B e₂' he', Finset.smul_sum]
  simp only [smul_smul]

/-- Regrouping two ends keeps the state. -/
theorem regroup_state {s t : M} {F : Frame M} {d₁ d₂ : Leg} (h : d₁ ≠ d₂)
    (D : Double T s t d₁ d₂ F) : (regroup h D).2.2.state = D.2.2.state := by
  rcases d₁ with _ | _ | _ <;> rcases d₂ with _ | _ | _ <;> first | exact absurd rfl h | rfl

/-- After regrouping, the moving junction is the one that stood. -/
theorem regroup_junction {s t : M} {F : Frame M} {d₁ d₂ : Leg} (h : d₁ ≠ d₂)
    (D : Double T s t d₁ d₂ F) : (regroup h D).2.2.junction = D.2.1.toSigma := by
  rcases d₁ with _ | _ | _ <;> rcases d₂ with _ | _ | _ <;> first | exact absurd rfl h | rfl

/-- After regrouping, the standing junction is the one that moved. -/
theorem regroup_stand {s t : M} {F : Frame M} {d₁ d₂ : Leg} (h : d₁ ≠ d₂)
    (D : Double T s t d₁ d₂ F) : (regroup h D).2.1.toSigma = D.2.2.junction := by
  rcases d₁ with _ | _ | _ <;> rcases d₂ with _ | _ | _ <;> first | exact absurd rfl h | rfl

/-- A standing junction is determined by its labelled junction. -/
theorem toSigma_injective {s : M} (d : Leg) (F : Frame M) :
    Function.Injective fun j : Σ e, StandJunction T s d e F => j.2.toSigma := by
  rintro ⟨e, j⟩ ⟨e', j'⟩ h
  rcases d with _ | _ | _ <;> (simp only [StandJunction.toSigma] at h; cases h; rfl)

/-- The matrix of two walks one after the other is the product of their matrices, summed over the
state between them. -/
theorem pairMatrix_eq_sum_matrix {s t : M} {F : Frame M} {a z d d' : Leg} (h : z ≠ d)
    (w : Walk (a, true) (z, true)) (w' : Walk (d, true) (d', true))
    (D : Double T s t a d F) (D' : Double T t s d' z F) :
    pairMatrix B h w w' D D' = ∑ y',
      w'.matrix B s (D'.2.2.state, D'.2.2.junction) (y', D.2.1.toSigma) *
        w.matrix B t (y', D'.2.1.toSigma) (D.2.2.state, D.2.2.junction) := by
  obtain ⟨e, j, x⟩ := D
  obtain ⟨e', j', x'⟩ := D'
  rw [pairMatrix]
  simp only [w.matrix_apply B x, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Eq.trans (b := ∑ t', w.coeff B t _ _ _ x t' *
    w'.besideMatrix B t s z F (regroup h ⟨e, j, t'⟩) ⟨e', j', x'⟩) ?_ ?_
  · have hb : ∀ D₁, w.besideMatrix B s t d F (⟨e, j, x⟩ : Double T s t a d F) D₁ =
        ∑ t', if D₁ = ⟨e, j, t'⟩ then w.coeff B t _ _ _ x t' else 0 := fun _ => rfl
    simp only [hb, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun t' _ => ?_
  simp only [mul_ite, mul_zero, Prod.mk.injEq, ite_and, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  unfold Walk.besideMatrix
  have hst := regroup_state h (⟨e, j, t'⟩ : Double T s t z d F)
  have hju := regroup_junction h (⟨e, j, t'⟩ : Double T s t z d F)
  have hk := regroup_stand h (⟨e, j, t'⟩ : Double T s t z d F)
  generalize regroup h (⟨e, j, t'⟩ : Double T s t z d F) = D₁ at hst hju hk ⊢
  obtain ⟨e₁, k, x₁⟩ := D₁
  dsimp only at hst hju hk ⊢
  by_cases hj : t'.junction = j'.toSigma
  · obtain ⟨rfl, hkj⟩ := Sigma.mk.inj_iff.1
      (toSigma_injective z F (a₁ := (⟨e₁, k⟩ : Σ e, StandJunction T t z e F)) (a₂ := ⟨e', j'⟩)
        (hk.trans hj))
    obtain rfl := eq_of_heq hkj
    rw [if_pos hj, ← hst, ← hju, w'.matrix_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t'' _ => ?_
    have hiff : (⟨e₁, k, x'⟩ : Double T t s d' z F) = ⟨e₁, k, t''⟩ ↔
        (t''.state, t''.junction) = (x'.state, x'.junction) := by
      refine ⟨fun hh => ?_, fun hh => ?_⟩
      · obtain rfl : x' = t'' := by simpa using hh
        rfl
      · have := eq_of_state_junction (Prod.ext_iff.1 hh).1 (Prod.ext_iff.1 hh).2
        simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
        simp [this]
    rw [if_congr hiff.symm rfl rfl]
    split_ifs <;> simp [mul_comm]
  · rw [if_neg hj]
    refine mul_eq_zero_of_right _ ?_
    refine Finset.sum_eq_zero fun t'' _ => if_neg fun hh => hj ?_
    rw [← hk]
    exact congrArg (fun D : Double T t s d' z F => D.2.1.toSigma) hh.symm

/-- The morphisms of states with two junctions are orthonormal. -/
theorem doubleVec_comp_adjointHom {s t : M} {d₁ d₂ : Leg} {F : Frame M}
    (D D' : Double T s t d₁ d₂ F) :
    doubleVec D ≫ adjointHom (doubleVec D') = (if D = D' then (1 : ℂ) else 0) • 𝟙 _ := by
  obtain ⟨e, j, x⟩ := D
  obtain ⟨e', j', x'⟩ := D'
  by_cases he : e = e'
  · subst he
    refine (stand_comp_adjointHom d₂ j j' _ _ _ (vec_comp_adjointHom x x')).trans ?_
    congr 1
    by_cases hj : j = j' <;> by_cases hx : x = x' <;> simp [hj, hx]
  · rw [doubleVec, doubleVec, stand_comp_adjointHom_of_ne d₂ he,
      if_neg fun h => he (congrArg Sigma.fst h), zero_smul]

/-- The frame with the labels `u`, `a`, `b`. -/
def mkFrame {M : Type*} (u a b : M) : Frame M
  | .root => u
  | .fst => a
  | .snd => b

/-- States with junctions on two legs that agree make a state with two junctions. -/
theorem exists_double {s t : M} : ∀ {d₁ d₂ : Leg}, d₁ ≠ d₂ → ∀ {u a b u' a' b' : M}
    (x : Tree T t (d₁, true) u a b) (y : Tree T s (d₂, true) u' a' b'), x.state = y.state →
      ∃ F, ∃ D : Double T s t d₁ d₂ F,
        D.2.2.state = x.state ∧ D.2.2.junction = x.junction ∧ D.2.1.toSigma = y.junction
  | .fst, .snd, _, u, a, _, _, _, b', ⟨_, k, st⟩, ⟨_, j, _⟩, hs => by
    simp only [Tree.state] at hs; cases hs
    exact ⟨mkFrame u a b', ⟨_, j, _, k, st⟩, rfl, rfl, rfl⟩
  | .fst, .root, _, _, a, b, u', _, _, ⟨_, k, st⟩, ⟨_, j, _⟩, hs => by
    simp only [Tree.state] at hs; cases hs
    exact ⟨mkFrame u' a b, ⟨_, j, _, k, st⟩, rfl, rfl, rfl⟩
  | .snd, .fst, _, u, _, b, _, a', _, ⟨_, k, st⟩, ⟨_, j, _⟩, hs => by
    simp only [Tree.state] at hs; cases hs
    exact ⟨mkFrame u a' b, ⟨_, j, _, k, st⟩, rfl, rfl, rfl⟩
  | .snd, .root, _, _, a, b, u', _, _, ⟨_, k, st⟩, ⟨_, j, _⟩, hs => by
    simp only [Tree.state] at hs; cases hs
    exact ⟨mkFrame u' a b, ⟨_, j, _, k, st⟩, rfl, rfl, rfl⟩
  | .root, .fst, _, u, _, b, _, a', _, ⟨_, k, st⟩, ⟨_, j, st'⟩, hs => by
    simp only [Tree.state] at hs; cases hs
    exact ⟨mkFrame u a' b, ⟨_, j, _, k, st'⟩, rfl, rfl, rfl⟩
  | .root, .snd, _, u, a, _, _, _, b', ⟨_, k, st⟩, ⟨_, j, st'⟩, hs => by
    simp only [Tree.state] at hs; cases hs
    exact ⟨mkFrame u a b', ⟨_, j, _, k, st'⟩, rfl, rfl, rfl⟩
  | .fst, .fst, h, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | .snd, .snd, h, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | .root, .root, h, _, _, _, _, _, _, _, _, _ => absurd rfl h

/-- A non-zero product of the matrices of two walks one after the other comes from states with two
junctions before and after. -/
theorem exists_doubles_of_matrix_ne_zero {s t : M} {a z d d' : Leg} (h : z ≠ d)
    (w : Walk (a, true) (z, true)) (w' : Walk (d, true) (d', true))
    {y'' y' y j' j k' k : Σ a b c, T.V a b c}
    (hne : w'.matrix B s (y'', j') (y', j) * w.matrix B t (y', k') (y, k) ≠ 0) :
    ∃ F, ∃ D : Double T s t a d F, ∃ D' : Double T t s d' z F,
      D.2.2.state = y ∧ D.2.2.junction = k ∧ D.2.1.toSigma = j ∧
        D'.2.2.state = y'' ∧ D'.2.2.junction = j' ∧ D'.2.1.toSigma = k' := by
  have hw := right_ne_zero_of_mul hne
  have hw' := left_ne_zero_of_mul hne
  rw [Walk.matrix, Matrix.of_apply] at hw hw'
  obtain ⟨u, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨a₁, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨b₁, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨x, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨x', -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨u', -, hw'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw'
  obtain ⟨a₂, -, hw'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw'
  obtain ⟨b₂, -, hw'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw'
  obtain ⟨z₁, -, hw'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw'
  obtain ⟨z₂, -, hw'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw'
  split_ifs at hw hw' with e1 e2
  · simp only [Prod.mk.injEq] at e1 e2
    obtain ⟨⟨ex', ek'⟩, ex, ek⟩ := e1
    obtain ⟨⟨ez', ej'⟩, ez, ej⟩ := e2
    obtain ⟨F, D₁, h1, h2, h3⟩ := exists_double h x' z₁ (ex'.trans ez.symm)
    -- the frames outside the walks agree
    have hx : (⟨_, _, _, D₁.2.2⟩ : Σ u a b, Tree T t (z, true) u a b) = ⟨u, a₁, b₁, x'⟩ :=
      eq_of_state_junction h1 h2
    have hz : (⟨_, _, _, (regroup h D₁).2.2⟩ : Σ u a b, Tree T s (d, true) u a b) =
        ⟨u', a₂, b₂, z₁⟩ :=
      eq_of_state_junction ((regroup_state h D₁).trans (h1.trans (ex'.trans ez.symm)))
        ((regroup_junction h D₁).trans h3)
    have hst := regroup_stand h D₁
    generalize regroup h D₁ = D₂ at hz hst
    obtain ⟨e, j₁, x₁⟩ := D₁
    obtain ⟨e', k₁, x₂⟩ := D₂
    simp only [Sigma.mk.inj_iff] at hx hz
    obtain ⟨hu, hx⟩ := hx
    subst hu
    simp only [heq_eq_eq, Sigma.mk.inj_iff] at hx
    obtain ⟨ha₁, hx⟩ := hx
    subst ha₁
    simp only [heq_eq_eq, Sigma.mk.inj_iff] at hx
    obtain ⟨hb₁, hx⟩ := hx
    subst hb₁
    obtain ⟨hu, hz⟩ := hz
    subst hu
    simp only [heq_eq_eq, Sigma.mk.inj_iff] at hz
    obtain ⟨ha₂, hz⟩ := hz
    subst ha₂
    simp only [heq_eq_eq, Sigma.mk.inj_iff] at hz
    obtain ⟨hb₂, hz⟩ := hz
    subst hb₂
    exact ⟨F, ⟨e, j₁, x⟩, ⟨e', k₁, z₂⟩, ex, ek, h3.trans ej, ez', ej',
      hst.trans (h2.trans ek')⟩
  all_goals first
    | exact absurd rfl hw
    | exact absurd rfl hw'

end SplittingVertex

end FusionTheory
