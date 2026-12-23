import Canon.Lemmas.Supplements.WebsterWilliamson.CrossingMinor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StackMap
import Canon.StatementNotions.WebsterWilliamson.BraidStack
import Mathlib.LinearAlgebra.Matrix.Unique

/-!
# The closure of a braid word as a labelled diagram

If all labels are one, then the quotient stack of the diagram of the closure of a braid word is the
quotient stack of the braid word.

## Main definitions and results

* `WebsterWilliamson.closedBraidMap w k`: the map of the quotient stacks.
* `WebsterWilliamson.bijective_closedBraidMap_onGroup` and `…_onPoints`: it is an isomorphism.
* `WebsterWilliamson.minor_closedBraidMap`: it respects the equations of the cells.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

open LabelledDiagram QuotientStack Soergel

section Blocks

variable {n m : ℕ} (b : Fin n → Fin n) {A B : Type*} [CommRing A] [CommRing B]

variable (A) in
/-- The block diagonal matrices, for a partition `b` of the indices. -/
def blockMonoid : Submonoid (Matrix (Fin n) (Fin n) A) where
  carrier := {g | ∀ p q, b p ≠ b q → g p q = 0}
  mul_mem' {g h} hg hh p q hpq := (mul_apply ..).trans <| Finset.sum_eq_zero fun r _ ↦ by
    by_cases hr : b p = b r
    · exact mul_eq_zero_of_right _ (hh r q (hr ▸ hpq))
    · exact mul_eq_zero_of_left (hg p r hr) _
  one_mem' p q hpq := one_apply_ne fun h ↦ hpq (congrArg b h)

variable {b} (e : Fin m ↪ Fin n) (he : ∀ p q, b (e p) = b q → ∃ r, e r = q)

/-- One block of a block diagonal matrix. -/
def matrixPart : blockMonoid b A →* Matrix (Fin m) (Fin m) A where
  toFun g := g.1.submatrix e e
  map_one' := submatrix_one e e.injective
  map_mul' g h := Matrix.ext fun p q ↦ Eq.symm <|
    Fintype.sum_of_injective e e.injective (fun r ↦ g.1 (e p) (e r) * h.1 (e r) (e q))
      (fun r ↦ g.1 (e p) r * h.1 r (e q))
      (fun r hr ↦ mul_eq_zero_of_left (g.2 _ _ fun h ↦ hr (he p r h)) _) fun _ ↦ rfl

/-- One block of an invertible block diagonal matrix. -/
def blockPart : blockSubgroup b A →* GL (Fin m) A :=
  MonoidHom.toHomUnits ((matrixPart e he).comp
    { toFun g := ⟨g.1.1, g.2⟩, map_one' := rfl, map_mul' _ _ := rfl })

theorem map_blockPart (f : A →+* B) (g : blockSubgroup b A) :
    blockPart e he (blockSubgroup.map b f g) = GeneralLinearGroup.map f (blockPart e he g) :=
  Units.ext rfl

theorem blockPart_diagonal (t : Fin n → Aˣ) :
    blockPart e he (blockSubgroup.diagonal b t) =
      Units.map (diagonalRingHom (Fin m) A).toMonoidHom (MulEquiv.piUnits.symm (t ∘ e)) :=
  Units.ext (submatrix_diagonal_embedding _ e)

end Blocks

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {A B : Type} [CommRing A] [CommRing B]

theorem levelBlocks_letterEdge (c : Fin w.length) (s : Fin 2) :
    levelBlocks w c.castSucc (letterEdge w (c, s)).2 = lo n (w.get c).1 := by
  fin_cases s <;> simp [levelBlocks, letterBlocks, letterEdge, lo, hi]

/-- Two strands belong to the same vertex of a level, if they are the same or cross there. -/
theorem levelBlocks_eq_iff {a : Fin (w.length + 1)} {p q : Fin n} :
    levelBlocks w a p = levelBlocks w a q ↔
      p = q ∨ ∃ c s s', letterEdge w (c, s) = (a, p) ∧ letterEdge w (c, s') = (a, q) := by
  constructor
  · induction a using Fin.lastCases with
    | last => simpa [levelBlocks] using fun h ↦ .inl h
    | cast c =>
      intro h
      simp only [levelBlocks, Fin.lastCases_castSucc, letterBlocks] at h
      split_ifs at h with hp hq hq
      · exact .inl (hp.trans hq.symm)
      · exact .inr ⟨c, 1, 0, congrArg _ hp.symm, congrArg _ h⟩
      · exact .inr ⟨c, 0, 1, congrArg _ h.symm, congrArg _ hq.symm⟩
      · exact .inl h
  · rintro (rfl | ⟨c, s, s', h, h'⟩)
    · rfl
    · obtain rfl : c.castSucc = a := congr(($h).1)
      rw [← show _ = p from congr(($h).2), ← show _ = q from congr(($h').2), levelBlocks_letterEdge,
        levelBlocks_letterEdge]

theorem nextEdge_castSucc (c : Fin w.length) (q : Fin n) : nextEdge w (c.castSucc, q) =
    (c.castSucc + 1, Braid.BraidGroup.adjSwap n (w.get c).1 q) := by
  simp [nextEdge]

theorem nextEdge_letterEdge (c : Fin w.length) (s : Fin 2) :
    nextEdge w (letterEdge w (c, s)) = (c.castSucc + 1, (letterEdge w (c, 1 - s)).2) := by
  refine (nextEdge_castSucc c _).trans (congrArg _ ?_)
  fin_cases s
  exacts [Equiv.swap_apply_left _ _, Equiv.swap_apply_right _ _]

theorem nextEdge_of_notMem {e : Fin (w.length + 1) × Fin n} (he : e ∉ Set.range (letterEdge w)) :
    nextEdge w e = (e.1 + 1, e.2) := by
  obtain ⟨a, q⟩ := e
  induction a using Fin.lastCases with
  | last => simp [nextEdge]
  | cast c =>
    exact (nextEdge_castSucc c q).trans (congrArg _ (Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ he ⟨(c, 0), congrArg _ h.symm⟩) fun h ↦ he ⟨(c, 1), congrArg _ h.symm⟩))

section Parts

/-- The place of the strand of a marked point. -/
def markPlace (e : {e // e ∉ Set.range (letterEdge w)}) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ e.1.2, fun _ _ _ ↦ Subsingleton.elim _ _⟩

theorem exists_markPlace_eq (e : {e // e ∉ Set.range (letterEdge w)}) (s : Fin 1) (q : Fin n)
    (h : levelBlocks w e.1.1 (markPlace e s) = levelBlocks w e.1.1 q) : ∃ s, markPlace e s = q :=
  (levelBlocks_eq_iff.1 h).elim (fun h ↦ ⟨0, h⟩) fun ⟨c, s, _, h, _⟩ ↦ (e.2 ⟨(c, s), h⟩).elim

/-- The places of the strands of a crossing. -/
def letterPlace (c : Fin w.length) : Fin 2 ↪ Fin n :=
  ⟨fun s ↦ (letterEdge w (c, s)).2, fun s s' h ↦ congrArg Prod.snd
    ((letterEdge w).injective (Prod.ext rfl h : letterEdge w (c, s) = letterEdge w (c, s')))⟩

theorem exists_letterPlace_eq (c : Fin w.length) (s : Fin 2) (q : Fin n)
    (h : levelBlocks w c.castSucc (letterPlace c s) = levelBlocks w c.castSucc q) :
    ∃ s, letterPlace c s = q :=
  (levelBlocks_eq_iff.1 h).elim (fun h ↦ ⟨s, h⟩) fun ⟨c', _, s', _, h⟩ ↦ ⟨s', by
    obtain rfl : c' = c := Fin.castSucc_injective _ congr(($h).1)
    exact congr(($h).2)⟩

/-- The block diagonal matrices of all levels are determined by the matrices of the vertices. -/
theorem eq_of_matrix_eq {x y : ∀ a, blockMonoid (levelBlocks w a) A}
    (h : ∀ e, matrixPart _ (exists_markPlace_eq e) (x e.1.1) =
      matrixPart _ (exists_markPlace_eq e) (y e.1.1))
    (h' : ∀ c, matrixPart _ (exists_letterPlace_eq c) (x c.castSucc) =
      matrixPart _ (exists_letterPlace_eq c) (y c.castSucc)) : x = y := by
  refine funext fun a ↦ Subtype.ext (Matrix.ext fun p q ↦ ?_)
  by_cases hpq : levelBlocks w a p = levelBlocks w a q
  · have key {c s s'} (hs : letterEdge w (c, s) = (a, p)) (hs' : letterEdge w (c, s') = (a, q)) :
        (x a).1 p q = (y a).1 p q := by
      obtain rfl : c.castSucc = a := congr(($hs).1)
      obtain rfl : (letterEdge w (c, s)).2 = p := congr(($hs).2)
      obtain rfl : (letterEdge w (c, s')).2 = q := congr(($hs').2)
      exact congr($(h' c) s s')
    obtain rfl | ⟨c, s, s', hs, hs'⟩ := levelBlocks_eq_iff.1 hpq
    · by_cases he : (a, p) ∈ Set.range (letterEdge w)
      · obtain ⟨⟨c, s⟩, hs⟩ := he
        exact key hs hs
      · exact congr($(h ⟨_, he⟩) 0 0)
    · exact key hs hs'
  · rw [(x a).2 p q hpq, (y a).2 p q hpq]

variable (w) in
/-- The places of the entries of the matrices of the vertices. -/
def matrixEntry : {e // e ∉ Set.range (letterEdge w)} ⊕ Fin w.length × Fin 2 × Fin 2 ↪
    Fin (w.length + 1) × Fin n × Fin n where
  toFun := Sum.elim (fun e ↦ (e.1.1, e.1.2, e.1.2)) fun z ↦
    (z.1.castSucc, letterPlace z.1 z.2.1, letterPlace z.1 z.2.2)
  inj' := by
    refine .sumElim (fun e e' h ↦ Subtype.ext (Prod.ext congr(($h).1) congr(($h).2.1))) ?_ ?_
    · rintro ⟨c, s, s'⟩ ⟨c', t, t'⟩ h
      obtain rfl : c = c' := Fin.castSucc_injective _ congr(($h).1)
      exact congrArg _ (Prod.ext ((letterPlace c).injective congr(($h).2.1))
        ((letterPlace c).injective congr(($h).2.2)))
    · exact fun e z h ↦ e.2 ⟨(z.1, z.2.1), Prod.ext congr(($h).1).symm congr(($h).2.1).symm⟩

/-- The matrices of the vertices can be chosen. -/
theorem exists_matrix_eq (M : {e // e ∉ Set.range (letterEdge w)} → Matrix (Fin 1) (Fin 1) A)
    (N : Fin w.length → Matrix (Fin 2) (Fin 2) A) : ∃ x : ∀ a, blockMonoid (levelBlocks w a) A,
      (∀ e, matrixPart _ (exists_markPlace_eq e) (x e.1.1) = M e) ∧
        ∀ c, matrixPart _ (exists_letterPlace_eq c) (x c.castSucc) = N c := by
  let f := Function.extend (matrixEntry w) (Sum.elim (M · 0 0) fun z ↦ N z.1 z.2.1 z.2.2) 0
  refine ⟨fun a ↦ ⟨.of fun p q ↦ f (a, p, q), fun p q hpq ↦ Function.extend_apply' _ _ _ ?_⟩,
    fun e ↦ Matrix.ext fun p q ↦ ?_, fun c ↦ Matrix.ext fun p q ↦ ?_⟩
  · rintro ⟨e | z, h⟩
    · exact hpq (congrArg _ (congr(($h).2.1).symm.trans congr(($h).2.2)))
    · exact hpq (levelBlocks_eq_iff.2 (.inr ⟨z.1, z.2.1, z.2.2, Prod.ext congr(($h).1)
        congr(($h).2.1), Prod.ext congr(($h).1) congr(($h).2.2)⟩))
  · rw [Subsingleton.elim p 0, Subsingleton.elim q 0]
    exact (matrixEntry w).injective.extend_apply _ _ (.inl e)
  · exact (matrixEntry w).injective.extend_apply _ _ (.inr (c, p, q))

end Parts

/-- The invertible matrix of size one of a unit. -/
def unitMatrix : Aˣ ≃* GL (Fin 1) A :=
  Units.mapEquiv uniqueRingEquiv.symm.toMulEquiv

theorem map_unitMatrix (f : A →+* B) (u : Aˣ) :
    GeneralLinearGroup.map f (unitMatrix u) = unitMatrix (Units.map f.toMonoidHom u) :=
  Units.ext rfl

theorem blockPart_diagonal_one {b : Fin n → Fin n} (e : Fin 1 ↪ Fin n)
    (he : ∀ p q, b (e p) = b q → ∃ r, e r = q) (t : Fin n → Aˣ) :
    blockPart e he (blockSubgroup.diagonal b t) = unitMatrix (t (e 0)) := by
  refine (blockPart_diagonal e he t).trans (Units.ext (Matrix.ext fun p q ↦ ?_))
  rw [Subsingleton.elim p 0, Subsingleton.elim q 0]
  rfl

theorem blockPart_diagonal_two {b : Fin n → Fin n} (e : Fin 2 ↪ Fin n)
    (he : ∀ p q, b (e p) = b q → ∃ r, e r = q) (t : Fin n → Aˣ) :
    blockPart e he (blockSubgroup.diagonal b t) =
      blocks rfl (unitMatrix (t (e 0)), unitMatrix (t (e 1))) := by
  refine (blockPart_diagonal e he t).trans (Units.ext (Matrix.ext fun p q ↦ ?_))
  fin_cases p <;> fin_cases q <;> rfl

theorem outward_mark (t : Fin (w.length + 1) × Fin n → Aˣ)
    (e : {e // e ∉ Set.range (letterEdge w)}) :
    outward (D := closedBraid w 1) (.inl e) (fun e' ↦ unitMatrix (t e')) =
      unitMatrix (t (e.1.1 + 1, e.1.2)) := by
  rw [← nextEdge_of_notMem e.2]
  exact Units.ext rfl

theorem outward_crossing (t : Fin (w.length + 1) × Fin n → Aˣ) (c : Fin w.length) :
    outward (D := closedBraid w 1) (.inr c) (fun e' ↦ unitMatrix (t e')) =
      blocks rfl (unitMatrix (t (c.castSucc + 1, letterPlace c 0)),
        unitMatrix (t (c.castSucc + 1, letterPlace c 1))) := by
  have h₀ : nextEdge w (letterEdge w (c, 1)) = (c.castSucc + 1, letterPlace c 0) :=
    nextEdge_letterEdge c 1
  have h₁ : nextEdge w (letterEdge w (c, 0)) = (c.castSucc + 1, letterPlace c 1) :=
    nextEdge_letterEdge c 0
  rw [← h₀, ← h₁]
  rfl

variable (w) (k : Type) [CommRing k]

/-- The quotient stack of a braid word as that of the diagram of its closure. -/
def closedBraidMap : (braidStack w k).Map (diagramStack (closedBraid w 1) k) where
  onGroup _ _ _ := MonoidHom.pi fun e ↦ unitMatrix.toMonoidHom.comp (Pi.evalMonoidHom _ e)
  onPoints {A} _ _ x v := match v with
    | .inl e => blockPart _ (exists_markPlace_eq e) ((x : LevelMatrices w A) e.1.1)
    | .inr c => blockPart _ (exists_letterPlace_eq c) ((x : LevelMatrices w A) c.castSucc)
  onGroup_mapGroup f _ := funext fun _ ↦ (map_unitMatrix f.toRingHom _).symm
  onPoints_mapPoint f _ := funext fun v ↦ match v with
    | .inl _ => map_blockPart _ _ f.toRingHom _
    | .inr _ => map_blockPart _ _ f.toRingHom _
  onPoints_smul _ _ := funext fun v ↦ match v with
    | .inl e => (map_mul _ _ _).trans (congrArg₂ _ ((map_mul _ _ _).trans
        (congrArg (· * _) (blockPart_diagonal_one ..))) ((map_inv _ _).trans (congrArg _
          ((blockPart_diagonal_one ..).trans (outward_mark _ e).symm))))
    | .inr c => (map_mul _ _ _).trans (congrArg₂ _ ((map_mul _ _ _).trans
        (congrArg (· * _) (blockPart_diagonal_two ..))) ((map_inv _ _).trans (congrArg _
          ((blockPart_diagonal_two ..).trans (outward_crossing _ c).symm))))

variable [Algebra k A]

theorem bijective_closedBraidMap_onGroup :
    Function.Bijective ((closedBraidMap w k).onGroup A) :=
  Function.Bijective.piMap fun _ ↦ unitMatrix.bijective

theorem bijective_closedBraidMap_onPoints :
    Function.Bijective ((closedBraidMap w k).onPoints (A := A)) := by
  refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · have key := eq_of_matrix_eq (x := fun a ↦ ⟨((x : LevelMatrices w A) a).1.1, (x a).2⟩)
      (y := fun a ↦ ⟨((y : LevelMatrices w A) a).1.1, (y a).2⟩)
      (fun e ↦ congr(($h (.inl e)).1)) fun c ↦ congr(($h (.inr c)).1)
    exact funext fun a ↦ Subtype.ext (Units.ext congr(($key a).1))
  · obtain ⟨u, hu, hu'⟩ := exists_matrix_eq (fun e ↦ (y (.inl e)).1) fun c ↦ (y (.inr c)).1
    obtain ⟨v, hv, hv'⟩ := exists_matrix_eq (fun e ↦ (y (.inl e)).2) fun c ↦ (y (.inr c)).2
    have h₁ : u * v = 1 := eq_of_matrix_eq
      (fun e ↦ by rw [Pi.mul_apply, map_mul, hu, hv, Pi.one_apply, map_one]; exact (y _).3)
      fun c ↦ by rw [Pi.mul_apply, map_mul, hu', hv', Pi.one_apply, map_one]; exact (y _).3
    have h₂ : v * u = 1 := eq_of_matrix_eq
      (fun e ↦ by rw [Pi.mul_apply, map_mul, hu, hv, Pi.one_apply, map_one]; exact (y _).4)
      fun c ↦ by rw [Pi.mul_apply, map_mul, hu', hv', Pi.one_apply, map_one]; exact (y _).4
    let x : LevelMatrices w A := fun a ↦
      ⟨⟨(u a).1, (v a).1, congr(($h₁ a).1), congr(($h₂ a).1)⟩, (u a).2⟩
    exact ⟨x, funext fun a ↦ Units.ext (match a with
      | .inl e => hu e
      | .inr c => hu' c)⟩

theorem minor_closedBraidMap (c : Fin w.length) (x : (braidStack w k).Points A) :
    minor (D := closedBraid w 1) c ((closedBraidMap w k).onPoints x) = braidStack.entry c x :=
  det_fin_one _

end WebsterWilliamson
