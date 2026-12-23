/-
The semions on the theta graph.
-/
import Canon.FusionTheory.WalkerWang
import Canon.Lemmas.CombinatorialMap.PlaquetteSystemExamples
import Canon.Lemmas.FusionTheory.SemionBraiding

/-!
# Plaquette operators of the semions on the theta graph

The steps of a string on the theta graph have one outcome each, so an entry of a plaquette
operator is a product of phases.  The entry that creates a semion loop wound once round a leg
from the vacuum is `-i / 2`.
-/

namespace FusionTheory

namespace WalkerWangTest

open CombinatorialMapB CombinatorialMapB.ThetaSphere Matrix

/-- The branching of the theta graph in which the edges `0` and `1` leave the vertex `0` and
the edge `2` enters it. -/
abbrev thetaBranching : {dir : Fin 3 → Fin 6 // thetaSphere.IsBranching dir} :=
  ⟨![0, 1, 5], by decide⟩

/-- The column of `A` at `i` is `k` at `j` and zero elsewhere. -/
def IsCol {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) (i j : ι) (k : ℂ) : Prop :=
  ∀ z, A z i = if z = j then k else 0

/-- An empty product of steps leaves a state as it is. -/
theorem isCol_nil {ι α : Type*} [DecidableEq ι] [Fintype ι] (f : α → Matrix ι ι ℂ) (i : ι) :
    IsCol ((([] : List α).map f).reverse.prod) i i 1 :=
  fun _ => Matrix.one_apply

/-- A step with one outcome followed by steps with one outcome has one outcome. -/
theorem isCol_steps {ι α : Type*} [DecidableEq ι] [Fintype ι] (f : α → Matrix ι ι ℂ) {a : α}
    {L : List α} {i j l : ι} {k k' : ℂ} (ha : IsCol (f a) i j k)
    (hL : IsCol ((L.map f).reverse.prod) j l k') :
    IsCol (((a :: L).map f).reverse.prod) i l (k' * k) := by
  intro z
  rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, Matrix.mul_apply,
    Fintype.sum_eq_single j fun y hy => by rw [ha y, if_neg hy, mul_zero]]
  rw [ha j, if_pos rfl, hL z]
  split_ifs <;> simp

set_option synthInstance.maxSize 2000

section AnyTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (T : FusionTheory M) (B : T.Braiding) (Γ : CombinatorialMapB D V E F)
  (b : {dir : E → D // Γ.IsBranching dir}) {P : Type*} (L : Γ.PlaquetteSystem P) (p : P)

/-- The image of a basis vector has the entries of its column. -/
theorem toEuclideanCLM_single {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (c : n) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) A (EuclideanSpace.single c 1)).ofLp = fun c' => A c' c := by
  rw [EuclideanSpace.single, ← PiLp.toLp_single, Matrix.toEuclideanCLM_toLp,
    Matrix.mulVec_single_one]
  rfl

/-- The states of the vertices of a plaquette taken from states of all vertices. -/
def onLoop (G : V → Σ a b c, T.V a b c) (J : Σ a b c, T.V a b c) :
    (plaquetteVertices Γ L p → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) :=
  (fun w => G w.1, J)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A slide with one outcome at a vertex gives a step with one outcome. -/
theorem isCol_inl {s : M} {d : D} {v : V} (hd : Γ.vert d = v)
    (hv : ∀ w, w ∈ plaquetteVertices Γ L p) {G G' : V → Σ a b c, T.V a b c}
    {j j' : Σ a b c, T.V a b c} {k : ℂ} (hG : ∀ w, w ≠ v → G' w = G w)
    (h : IsCol (T.slideMatrix Γ b s d) (G v, j) (G' v, j') k) :
    IsCol (T.stepMatrix B Γ b L p s (Sum.inl d))
      (onLoop T Γ L p G j) (onLoop T Γ L p G' j') k := by
  subst hd
  intro Z
  simp only [stepMatrix, Matrix.of_apply, dif_pos (hv _), onLoop]
  rw [h]
  by_cases hZ : Z = (fun w => G' w.1, j')
  · subst hZ
    refine ((if_pos fun w hw => ?_).trans (if_pos rfl)).trans (if_pos rfl).symm
    exact hG _ fun hw' => hw (Subtype.ext hw')
  · refine Eq.trans ?_ (if_neg hZ).symm
    split_ifs with h1 h2
    · refine absurd (Prod.ext (funext fun w => ?_) (Prod.mk.inj h2).2) hZ
      by_cases hw : w = ⟨_, hv (Γ.vert d)⟩
      · subst hw
        exact (Prod.mk.inj h2).1
      · exact (h1 w hw).trans (hG _ fun hw' => hw (Subtype.ext hw')).symm
    · rfl
    · rfl


omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A swing with one outcome gives a step with one outcome. -/
theorem isCol_inr {s : M} {d : D} {top back : Bool} {G : V → Σ a b c, T.V a b c}
    {j j' : Σ a b c, T.V a b c} {k : ℂ} (h : IsCol (T.crossMatrix B Γ b s d top back) j j' k) :
    IsCol (T.stepMatrix B Γ b L p s (Sum.inr (d, top, back)))
      (onLoop T Γ L p G j) (onLoop T Γ L p G j') k := by
  intro Z
  simp only [stepMatrix, Matrix.of_apply, onLoop]
  rw [h]
  by_cases hZ : Z = (fun w => G w.1, j')
  · subst hZ
    exact ((if_pos rfl).trans (if_pos rfl)).trans (if_pos rfl).symm
  · refine Eq.trans ?_ (if_neg hZ).symm
    split_ifs with h1 h2
    · exact absurd (Prod.ext h1 h2) hZ
    · rfl
    · rfl

/-- An entry of a loop operator between configurations with one state at each vertex of the
loop, for a loop whose first edge leaves at the start. -/
theorem loopOp_single_apply (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) {rest}
    (hstart : L.start p = ⟨d, rest⟩) (hout : b.1 (Γ.edge d) = d) (G G' : V → Σ a b c, T.V a b c)
    (he : ∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) →
      T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e))
    (hv : ∀ v, c' (Sum.inr v) = c (Sum.inr v))
    (hroot : ∀ v, ∃ r, Γ.vert r = v ∧ Γ.IsRoot b.1 r)
    (hG : ∀ r, Γ.IsRoot b.1 r → ∀ X, T.IsStateAt Γ b.1 c r X ↔ X = G (Γ.vert r))
    (hG' : ∀ r, Γ.IsRoot b.1 r → ∀ X, T.IsStateAt Γ b.1 c' r X ↔ X = G' (Γ.vert r)) (s : M) :
    (T.walkerWangLoopOp B Γ b L p s (EuclideanSpace.single c 1)).ofLp c' =
      ∑ ψ : T.V s (T.dartLabel Γ c' d) (T.dartLabel Γ c d),
        T.transferMatrix B Γ b L p s (onLoop T Γ L p G' ⟨s, _, _, ψ⟩)
          (onLoop T Γ L p G ⟨s, _, _, ψ⟩) := by
  rw [walkerWangLoopOp, toEuclideanCLM_single]
  simp only [Matrix.of_apply]
  refine (if_pos ⟨he, fun v _ => hv v⟩).trans ?_
  rw [Fintype.sum_eq_single (fun w => G' w.1) fun X' hX => ?_,
    Fintype.sum_eq_single (fun w => G w.1) fun X hX => ?_]
  rotate_left
  · refine Finset.sum_eq_zero fun ψ _ => if_neg fun h => hX (funext fun w => ?_)
    obtain ⟨r, hr, hr'⟩ := hroot w.1
    exact ((hG r hr' _).1 (h w r hr hr').2).trans (congrArg G hr)
  · refine Finset.sum_eq_zero fun X _ => Finset.sum_eq_zero fun ψ _ =>
      if_neg fun h => hX (funext fun w => ?_)
    obtain ⟨r, hr, hr'⟩ := hroot w.1
    exact ((hG' r hr' _).1 (h w r hr hr').1).trans (congrArg G' hr)
  rw [hstart]
  dsimp only
  rw [hout, decide_eq_true rfl]
  dsimp only [cond_true]
  exact Finset.sum_congr rfl fun ψ _ => if_pos fun w r hr hr' =>
    ⟨(hG' r hr' _).2 (congrArg G' hr.symm), (hG r hr' _).2 (congrArg G hr.symm)⟩

end AnyTheory

section Semion

/-- The state `(a, b; ab)` of the semions. -/
def st (a b : ℤˣ) : Σ a b c, semion.V a b c := ⟨a, b, a * b, ⟨rfl⟩⟩

/-- The F-symbols of the semions. -/
theorem semion_F (a b c u : ℤˣ) (l r) : semion.F a b c u l r = semionCocycle a b c := rfl

/-- A semion sliding from the dart `0` to the dart `1`. -/
theorem slide0 (a b : ℤˣ) : IsCol (semion.slideMatrix thetaSphere thetaBranching (-1) 0)
    (st a b, st (-1) (-b)) (st (-a) (-b), st a (-1)) (star (semionCocycle a (-1) (-b))) := by
  intro Z
  rw [slideMatrix, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  simp only [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_semion,
    UnitsInt.univ]
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp +decide [st, Finset.sum_insert, semion_F, Matrix.single_apply,
      eq_comm (a := Z)] <;> rfl

/-- A semion sliding from the dart `1` to the dart `2`. -/
theorem slide1 (a b : ℤˣ) : IsCol (semion.slideMatrix thetaSphere thetaBranching (-1) 1)
    (st a b, st (-1) (-a)) (st (-a) b, st (-1) (-(a * b)))
    (semionCocycle (-1) (-a) b) := by
  intro Z
  rw [slideMatrix, if_neg (by decide), if_pos (by decide), if_pos (by decide)]
  simp only [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_semion,
    UnitsInt.univ]
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp +decide [st, Finset.sum_insert, semion_F, Matrix.single_apply,
      eq_comm (a := Z)] <;> rfl

/-- A semion sliding from the dart `2` to the dart `0`. -/
theorem slide2 (a b : ℤˣ) : IsCol (semion.slideMatrix thetaSphere thetaBranching (-1) 2)
    (st a b, st (a * b) (-1)) (st a (-b), st b (-1)) (semionCocycle a b (-1)) := by
  intro Z
  rw [slideMatrix, if_pos (by decide), if_neg (by decide)]
  simp only [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_semion,
    UnitsInt.univ]
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp +decide [st, Finset.sum_insert, semion_F, Matrix.single_apply,
      eq_comm (a := Z)] <;> rfl

/-- A semion sliding from the dart `3` to the dart `5`. -/
theorem slide3 (a b : ℤˣ) : IsCol (semion.slideMatrix thetaSphere thetaBranching (-1) 3)
    (st a b, st b (-1)) (st a (-b), st (a * b) (-1)) (star (semionCocycle a b (-1))) := by
  intro Z
  rw [slideMatrix, if_neg (by decide), if_pos (by decide), if_neg (by decide)]
  simp only [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_semion,
    UnitsInt.univ]
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp +decide [st, Finset.sum_insert, semion_F, qdim_semion, Matrix.single_apply,
      eq_comm (a := Z)] <;> rfl

/-- A semion sliding from the dart `4` to the dart `3`. -/
theorem slide4 (a b : ℤˣ) : IsCol (semion.slideMatrix thetaSphere thetaBranching (-1) 4)
    (st a b, st a (-1)) (st (-a) (-b), st (-1) (-b)) (semionCocycle a (-1) (-b)) := by
  intro Z
  rw [slideMatrix, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  simp only [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_semion,
    UnitsInt.univ]
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp +decide [st, Finset.sum_insert, semion_F, qdim_semion, Matrix.single_apply,
      eq_comm (a := Z)] <;> rfl

/-- A semion sliding from the dart `5` to the dart `4`. -/
theorem slide5 (a b : ℤˣ) : IsCol (semion.slideMatrix thetaSphere thetaBranching (-1) 5)
    (st a b, st (-1) (-(a * b))) (st (-a) b, st (-1) (-a))
    (star (semionCocycle (-1) (-a) b)) := by
  intro Z
  rw [slideMatrix, if_pos (by decide), if_pos (by decide)]
  simp only [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_semion,
    UnitsInt.univ]
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp +decide [st, Finset.sum_insert, semion_F, qdim_semion, Matrix.single_apply,
      eq_comm (a := Z)] <;> rfl

/-- A swing on an edge that leaves. -/
theorem crossOut (d : Fin 6) (hd : thetaBranching.1 (thetaSphere.edge d) = d) (a : ℤˣ)
    (top back : Bool) :
    IsCol (semion.crossMatrix semionBraiding thetaSphere thetaBranching (-1) d top back)
      (st a (-1)) (st (-1) a)
      (bif top then star (semionPhase (-1) a) else semionPhase a (-1)) := by
  intro Z
  rw [crossMatrix, if_pos hd]
  simp only [Matrix.sum_apply, sum_V_semion, UnitsInt.univ]
  rcases Int.units_eq_one_or a with rfl | rfl <;> cases top <;>
    simp +decide [st, Finset.sum_insert, semionBraiding, Matrix.single_apply,
      eq_comm (a := Z)] <;> rfl

/-- A swing on an edge that comes in. -/
theorem crossIn (d : Fin 6) (hd : ¬ thetaBranching.1 (thetaSphere.edge d) = d) (a : ℤˣ)
    (top back : Bool) :
    IsCol (semion.crossMatrix semionBraiding thetaSphere thetaBranching (-1) d top back)
      (st (-1) a) (st a (-1))
      ((bif top then semionPhase (-1) a else star (semionPhase a (-1))) *
        (bif back then (bif top then Complex.I else -Complex.I) else 1)) := by
  intro Z
  rw [crossMatrix, if_neg hd]
  simp only [Matrix.sum_apply, sum_V_semion, UnitsInt.univ, topologicalSpin_semionBraiding]
  rcases Int.units_eq_one_or a with rfl | rfl <;> cases top <;> cases back <;>
    simp +decide [st, Finset.sum_insert, semionBraiding, semionPhase, Matrix.single_apply,
      eq_comm (a := Z)] <;>
    refine if_congr Iff.rfl ?_ rfl <;>
    first
    | rfl
    | exact one_mul _
    | exact map_one _
    | exact congrArg Neg.neg ((congrArg (· * Complex.I) (map_one (starRingEnd ℂ))).trans (one_mul _))
    | exact Complex.I_mul_I
    | exact Complex.conj_I
    | exact congrArg Neg.neg ((congrArg (· * Complex.I) Complex.conj_I).trans ((neg_mul _ _).trans (by rw [Complex.I_mul_I, neg_neg])))

/-- A configuration of the semions on the theta graph with the labels `l` on the edges. -/
def config (l : Fin 3 → ℤˣ) : (x : Fin 3 ⊕ Fin 2) → semion.SiteBasis thetaSphere x
  | Sum.inl e => ⟨fun _ => l e, fun _ => (Int.units_inv_eq_self _).symm⟩
  | Sum.inr _ => none

/-- The labels of a configuration. -/
theorem dartLabel_config (l : Fin 3 → ℤˣ) (d : Fin 6) :
    semion.dartLabel thetaSphere (config l) d = l (thetaSphere.edge d) := rfl

/-- The states of the two vertices in a configuration. -/
def states (l : Fin 3 → ℤˣ) : Fin 2 → Σ a b c, semion.V a b c :=
  fun _ => st (l 1) (l 0)

/-- A state of the semions is fixed by its first two labels. -/
theorem semion_state_ext {x y : Σ a b c, semion.V a b c} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) :
    x = y := by
  obtain ⟨a, b, c, ⟨h⟩⟩ := x
  obtain ⟨a', b', c', ⟨h'⟩⟩ := y
  dsimp only at h1 h2
  subst h1 h2 h h'
  rfl

/-- The states of an admissible configuration. -/
theorem isStateAt_iff (l : Fin 3 → ℤˣ) (hl : l 1 * l 0 = l 2) {r : Fin 6}
    (hr : thetaSphere.IsRoot thetaBranching.1 r) (x : Σ a b c, semion.V a b c) :
    semion.IsStateAt thetaSphere thetaBranching.1 (config l) r x ↔
      x = states l (thetaSphere.vert r) := by
  have hr' : r = 2 ∨ r = 5 := by revert r; decide
  have e2 : semion.stateLabels thetaSphere thetaBranching.1 (config l) 2 = (l 1, l 0, l 2) := by
    rw [stateLabels, if_neg (by decide)]
    exact Prod.ext rfl (Prod.ext rfl (Int.units_inv_eq_self _))
  have e5 : semion.stateLabels thetaSphere thetaBranching.1 (config l) 5 = (l 1, l 0, l 2) := by
    rw [stateLabels, if_pos (by decide)]
    exact Prod.ext (Int.units_inv_eq_self _) (Prod.ext (Int.units_inv_eq_self _) rfl)
  have key : semion.stateLabels thetaSphere thetaBranching.1 (config l) r =
      (l 1, l 0, l 2) := by
    rcases hr' with rfl | rfl
    · exact e2
    · exact e5
  constructor
  · rintro ⟨h, -⟩
    rw [key] at h
    simp only [Prod.mk.injEq] at h
    exact semion_state_ext h.1 h.2.1
  · rintro rfl
    refine ⟨by rw [key]; exact Prod.ext rfl (Prod.ext rfl hl), ?_⟩
    exact Fintype.card_eq_one_iff.2
      ⟨⟨rfl⟩, fun _ => Subsingleton.elim (α := PLift _) _ _⟩

set_option synthInstance.maxSize 2000

variable {n : ℕ} (L : thetaSphere.PlaquetteSystem (Fin n)) (p : Fin n)

/-- A slide at the vertex `0`. -/
theorem isCol_first {d : Fin 6} (hd : thetaSphere.vert d = 0)
    (hv : ∀ w, w ∈ plaquetteVertices thetaSphere L p)
    {x x' y j j' : Σ a b c, semion.V a b c} {k : ℂ}
    (h : IsCol (semion.slideMatrix thetaSphere thetaBranching (-1) d) (x, j) (x', j') k) :
    IsCol (semion.stepMatrix semionBraiding thetaSphere thetaBranching L p (-1) (Sum.inl d))
      (onLoop semion thetaSphere L p ![x, y] j) (onLoop semion thetaSphere L p ![x', y] j') k :=
  isCol_inl semion semionBraiding thetaSphere thetaBranching L p hd hv (fun w hw => by fin_cases w <;> simp_all) h

/-- A slide at the vertex `1`. -/
theorem isCol_second {d : Fin 6} (hd : thetaSphere.vert d = 1)
    (hv : ∀ w, w ∈ plaquetteVertices thetaSphere L p)
    {x y y' j j' : Σ a b c, semion.V a b c} {k : ℂ}
    (h : IsCol (semion.slideMatrix thetaSphere thetaBranching (-1) d) (y, j) (y', j') k) :
    IsCol (semion.stepMatrix semionBraiding thetaSphere thetaBranching L p (-1) (Sum.inl d))
      (onLoop semion thetaSphere L p ![x, y] j) (onLoop semion thetaSphere L p ![x, y'] j') k :=
  isCol_inl semion semionBraiding thetaSphere thetaBranching L p hd hv (fun w hw => by fin_cases w <;> simp_all) h

/-- An entry of a loop operator between admissible configurations. -/
theorem loopOp_entry (l l' : Fin 3 → ℤˣ) (hl : l 1 * l 0 = l 2) (hl' : l' 1 * l' 0 = l' 2)
    (he : ∀ e, (∀ x ∈ L.loop p, x.2.1 = false → thetaSphere.edge x.1 ≠ e) → l' e = l e)
    (hs : (L.start p).1 = 0) (s : ℤˣ) :
    (semion.walkerWangLoopOp semionBraiding thetaSphere thetaBranching L p s
      (EuclideanSpace.single (config l) 1)).ofLp (config l') =
    ∑ ψ : semion.V s (l' 0) (l 0),
      semion.transferMatrix semionBraiding thetaSphere thetaBranching L p s
        (onLoop semion thetaSphere L p (states l') ⟨s, l' 0, l 0, ψ⟩) (onLoop semion thetaSphere L p (states l) ⟨s, l' 0, l 0, ψ⟩) := by
  obtain ⟨rest, hx⟩ : ∃ rest, L.start p = ⟨0, rest⟩ := by
    rcases hst : L.start p with ⟨d, rest⟩
    obtain rfl : d = 0 := by rw [hst] at hs; exact hs
    exact ⟨rest, rfl⟩
  refine loopOp_single_apply semion semionBraiding thetaSphere thetaBranching L p (config l)
    (config l') 0 hx (by decide) (states l) (states l') (fun e h => ?_) (fun _ => rfl)
    (by decide) (fun r hr X => isStateAt_iff l hl hr X) (fun r hr X => isStateAt_iff l' hl' hr X) s
  have he' : thetaSphere.edge (thetaBranching.1 e) = e := thetaBranching.2.1 e
  exact (congrArg l' he').trans ((he e h).trans (congrArg l he').symm)

/-- The semions have total dimension two. -/
theorem qdim_sum_semion : (∑ s : ℤˣ, semion.qdim s * semion.qdim s) = 2 := by
  simp [qdim_semion, UnitsInt.univ]

/-- An entry of a plaquette operator that changes the label of the first edge. -/
theorem plaquette_entry (l l' : Fin 3 → ℤˣ) (hl : l 1 * l 0 = l 2) (hl' : l' 1 * l' 0 = l' 2)
    (he : ∀ e, (∀ x ∈ L.loop p, x.2.1 = false → thetaSphere.edge x.1 ≠ e) → l' e = l e)
    (hs : (L.start p).1 = 0) (h0 : l' 0 = -(l 0)) {k : ℂ}
    (hcol : IsCol (semion.transferMatrix semionBraiding thetaSphere thetaBranching L p (-1))
      (onLoop semion thetaSphere L p (states l) (st (-1) (l' 0))) (onLoop semion thetaSphere L p (states l') (st (-1) (l' 0))) k) :
    (semion.walkerWangPlaquette semionBraiding thetaSphere thetaBranching L p
      (EuclideanSpace.single (config l) 1)).ofLp (config l') = k / 2 := by
  have h1 : ¬ (1 : ℤˣ) * l' 0 = l 0 := by
    rw [h0, one_mul]; exact fun h => units_ne_neg_self (l 0) h.symm
  have h2 : (-1 : ℤˣ) * l' 0 = l 0 := by rw [h0]; simp
  rw [walkerWangPlaquette, qdim_sum_semion]
  simp only [UnitsInt.univ, _root_.smul_apply,
    _root_.add_apply, Finset.sum_insert (by decide : (1 : ℤˣ) ∉ ({-1} : Finset ℤˣ)),
    Finset.sum_singleton, qdim_semion, Complex.ofReal_one, one_smul, WithLp.ofLp_smul,
    WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, loopOp_entry L p l l' hl hl' he hs,
    sum_V_semion, dif_neg h1, dif_pos h2, zero_add, smul_eq_mul]
  have e : (⟨-1, l' 0, l 0, ⟨h2⟩⟩ : Σ a b c, semion.V a b c) = st (-1) (l' 0) :=
    semion_state_ext rfl rfl
  rw [e, hcol _, if_pos rfl]
  push_cast
  ring

/-- The steps along `curlSystem`. -/
theorem curl_loop : (curlSystem.loop 0).flatMap
      (fun x => chordSteps thetaSphere thetaBranching curlSystem x (curlSystem.chord x)) =
    [Sum.inl 0, Sum.inr (1, true, true), Sum.inl 1, Sum.inr (2, true, true), Sum.inl 2,
      Sum.inr (0, false, true), Sum.inl 0, Sum.inr (1, true, false), Sum.inr (4, true, false),
      Sum.inl 4] ∧
    (∀ w, w ∈ plaquetteVertices thetaSphere curlSystem 0) ∧
    ∀ e, (∀ x ∈ curlSystem.loop 0, x.2.1 = false → thetaSphere.edge x.1 ≠ e) → e = 2 := by
  have hp : Function.minimalPeriod curlSystem.next (curlSystem.start 0) = 4 := by
    have h4 : Function.IsPeriodicPt curlSystem.next 4 (curlSystem.start 0) := by
      unfold Function.IsPeriodicPt Function.IsFixedPt; decide
    have h2 : ¬ Function.IsPeriodicPt curlSystem.next 2 (curlSystem.start 0) := by
      unfold Function.IsPeriodicPt Function.IsFixedPt; decide
    exact Function.minimalPeriod_eq_prime_pow (hp := Nat.fact_prime_two) (k := 1) h2 h4
  rw [plaquetteVertices, PlaquetteSystem.loop, hp]
  decide

/-- The entry of the plaquette operator of the wound loop that creates it from the vacuum. -/
theorem curlSystem_entry :
    (semion.walkerWangPlaquette semionBraiding thetaSphere thetaBranching curlSystem 0
      (EuclideanSpace.single (config ![1, 1, 1]) 1)).ofLp (config ![-1, -1, 1]) =
      -Complex.I / 2 := by
  obtain ⟨hsteps, hv, hedge⟩ := curl_loop
  refine plaquette_entry curlSystem 0 _ _ (by decide) (by decide)
    (fun e h => by rw [hedge e h]; rfl) rfl (by decide) ?_
  rw [transferMatrix, hsteps]
  have h := isCol_steps _ (isCol_first curlSystem 0 (d := 0) (y := st 1 1) rfl hv (slide0 1 1)) <|
    isCol_steps _ (isCol_inr semion semionBraiding thetaSphere thetaBranching curlSystem 0 (crossOut 1 (by decide) 1 true true)) <|
    isCol_steps _ (isCol_first curlSystem 0 (d := 1) rfl hv (by simpa using slide1 (-1) (-1))) <|
    isCol_steps _ (isCol_inr semion semionBraiding thetaSphere thetaBranching curlSystem 0 (crossIn 2 (by decide) (-1) true true)) <|
    isCol_steps _ (isCol_first curlSystem 0 (d := 2) rfl hv (by simpa using slide2 1 (-1))) <|
    isCol_steps _ (isCol_inr semion semionBraiding thetaSphere thetaBranching curlSystem 0 (crossOut 0 (by decide) (-1) false true)) <|
    isCol_steps _ (isCol_first curlSystem 0 (d := 0) rfl hv (slide0 1 1)) <|
    isCol_steps _ (isCol_inr semion semionBraiding thetaSphere thetaBranching curlSystem 0 (crossOut 1 (by decide) 1 true false)) <|
    isCol_steps _ (isCol_inr semion semionBraiding thetaSphere thetaBranching curlSystem 0 (crossIn 4 (by decide) 1 true false)) <|
    isCol_steps _ (isCol_second curlSystem 0 (d := 4) rfl hv (slide4 1 1)) <|
    isCol_nil _ _
  have h1 : states ![1, 1, 1] = ![st 1 1, st 1 1] := by funext w; fin_cases w <;> rfl
  have h2 : states ![-1, -1, 1] = ![st (-1) (-1), st (-1) (-1)] := by
    funext w; fin_cases w <;> rfl
  rw [h1, h2]
  convert h using 1 <;> first | rfl | simp +decide [semionPhase, semionCocycle]

/-- At the root of either vertex a configuration of the semions has a state exactly when its
labels fuse. -/
theorem isAdmissibleAt_config_iff (l : Fin 3 → ℤˣ) (v : Fin 2) :
    semion.IsAdmissibleAt thetaSphere thetaBranching.1 (config l) v ↔ l 1 * l 0 = l 2 := by
  have hex : ∀ w : Fin 2, ∃ r, thetaSphere.vert r = w ∧
      thetaSphere.IsRoot thetaBranching.1 r := by decide
  have hroots : ∀ r : Fin 6, thetaSphere.IsRoot thetaBranching.1 r → r = 2 ∨ r = 5 := by decide
  constructor
  · intro h
    obtain ⟨r, hr, hroot⟩ := hex v
    obtain ⟨⟨a, c, u, ⟨hu⟩⟩, hx, -⟩ := h r hr (Or.inl hroot)
    have key : semion.stateLabels thetaSphere thetaBranching.1 (config l) r =
        (l 1, l 0, l 2) := by
      rcases hroots r hroot with rfl | rfl
      · rw [stateLabels, if_neg (by decide)]
        exact Prod.ext rfl (Prod.ext rfl (Int.units_inv_eq_self _))
      · rw [stateLabels, if_pos (by decide)]
        exact Prod.ext (Int.units_inv_eq_self _) (Prod.ext (Int.units_inv_eq_self _) rfl)
    rw [key] at hx
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact hu
  · intro hl r hr hroot
    have hroot' : thetaSphere.IsRoot thetaBranching.1 r := hroot.resolve_right fun h => by
      obtain ⟨r', hr', hroot'⟩ := hex v
      exact h r' hr' hroot'
    exact ⟨_, (isStateAt_iff l hl hroot' _).2 rfl⟩

/-- A vertex projection keeps or kills the basis vector of a configuration as its labels fuse
there or not. -/
theorem vertexProj_config (l : Fin 3 → ℤˣ) (v : Fin 2) :
    semion.vertexProj thetaSphere thetaBranching v (EuclideanSpace.single (config l) (1 : ℂ)) =
      if l 1 * l 0 = l 2 then EuclideanSpace.single (config l) 1 else 0 := by
  refine PiLp.ext fun c => ?_
  rw [vertexProj, toEuclideanCLM_single]
  dsimp only
  by_cases hc : c = config l
  · subst hc
    rw [Matrix.diagonal_apply_eq]
    by_cases hl : l 1 * l 0 = l 2
    · rw [if_pos ((isAdmissibleAt_config_iff l v).2 hl), if_pos hl]
      simp
    · rw [if_neg fun h => hl ((isAdmissibleAt_config_iff l v).1 h), if_neg hl]
      rfl
  · rw [Matrix.diagonal_apply_ne _ hc]
    split_ifs <;> simp [hc]

/-- The plaquette of the wound loop moves the vacuum. -/
theorem plaquette_curlSystem_vacuum_ne :
    semion.walkerWangPlaquette semionBraiding thetaSphere thetaBranching curlSystem 0
      (EuclideanSpace.single (config ![1, 1, 1]) 1) ≠
      EuclideanSpace.single (config ![1, 1, 1]) 1 := by
  intro h
  have e := curlSystem_entry
  rw [h] at e
  have hne : config ![-1, -1, 1] ≠ config ![1, 1, 1] := fun hc => by
    have := congrArg (fun c => semion.dartLabel thetaSphere c 0) hc
    exact absurd this (by decide)
  simp [hne] at e
  exact Complex.I_ne_zero (by linear_combination 2 * e)

end Semion

end WalkerWangTest

end FusionTheory
