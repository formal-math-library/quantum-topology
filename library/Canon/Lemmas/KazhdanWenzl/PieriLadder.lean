import Canon.Lemmas.KazhdanWenzl.Ladder
import Canon.Lemmas.KazhdanWenzl.PieriSystem
import Canon.Lemmas.Semisimple.FullImage

/-!
# From a Pieri system to ladders of direct summands

Let `P` be a Pieri system for an object `X` (`Canon/Lemmas/KazhdanWenzl/PieriSystem.lean`).

* `PieriSystem.exists_eq_smul_inclR` and its three companions: a morphism between `T (m + 1) j`
  and `T m i ⊗ X` (or `X ⊗ T m i`) is a multiple of the inclusion or projection of the system;
  it vanishes if there is no edge from `i` to `j`.
* `PieriSystem.nonempty_decomposition`: every tensor power `lpow X m` is a finite direct sum of
  objects of level `m`.
* `PieriSystem.LabelChain`: a sequence of labels `c j`, each the only predecessor of the next,
  with the other successor `h j` of `c j`; it may stop at a level `M`.
* `PieriSystem.ladder`: the ladder of a label chain.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {X : C} {I : ℕ → Type} [∀ m, Fintype (I m)]
  {edge : ∀ m, I m → I (m + 1) → Prop}

namespace PieriSystem

/-- Every morphism from `T (m + 1) j` to `T m i ⊗ X` is a multiple of the inclusion. -/
theorem exists_eq_smul_inclR (P : PieriSystem k X I edge) {m : ℕ} (i : I m) (j : I (m + 1))
    (w : P.T (m + 1) j ⟶ P.T m i ⊗ X) : ∃ d : k, w = d • P.inclR i j := by
  classical
  obtain ⟨d, hd⟩ := P.scalar (m + 1) j (w ≫ P.projR i j)
  refine ⟨d, ?_⟩
  calc w = w ≫ 𝟙 _ := (Category.comp_id w).symm
    _ = ∑ j', (w ≫ P.projR i j') ≫ P.inclR i j' := by
        rw [← P.sum_projR_inclR i, Preadditive.comp_sum]
        simp only [Category.assoc]
    _ = (w ≫ P.projR i j) ≫ P.inclR i j := by
        refine Finset.sum_eq_single j (fun j' _ hj' => ?_) fun h => absurd (Finset.mem_univ j) h
        rw [(P.orth (m + 1)).eq_zero (Ne.symm hj') (w ≫ P.projR i j'), Limits.zero_comp]
    _ = d • P.inclR i j := by rw [hd, Linear.smul_comp, Category.id_comp]

/-- Every morphism from `T m i ⊗ X` to `T (m + 1) j` is a multiple of the projection. -/
theorem exists_eq_smul_projR (P : PieriSystem k X I edge) {m : ℕ} (i : I m) (j : I (m + 1))
    (w : P.T m i ⊗ X ⟶ P.T (m + 1) j) : ∃ d : k, w = d • P.projR i j := by
  classical
  obtain ⟨d, hd⟩ := P.scalar (m + 1) j (P.inclR i j ≫ w)
  refine ⟨d, ?_⟩
  calc w = 𝟙 _ ≫ w := (Category.id_comp w).symm
    _ = ∑ j', P.projR i j' ≫ P.inclR i j' ≫ w := by
        rw [← P.sum_projR_inclR i, Preadditive.sum_comp]
        simp only [Category.assoc]
    _ = P.projR i j ≫ P.inclR i j ≫ w := by
        refine Finset.sum_eq_single j (fun j' _ hj' => ?_) fun h => absurd (Finset.mem_univ j) h
        rw [(P.orth (m + 1)).eq_zero hj' (P.inclR i j' ≫ w), Limits.comp_zero]
    _ = d • P.projR i j := by rw [hd, Linear.comp_smul, Category.comp_id]

/-- Every morphism from `T (m + 1) j` to `X ⊗ T m i` is a multiple of the inclusion. -/
theorem exists_eq_smul_inclL (P : PieriSystem k X I edge) {m : ℕ} (i : I m) (j : I (m + 1))
    (w : P.T (m + 1) j ⟶ X ⊗ P.T m i) : ∃ d : k, w = d • P.inclL i j := by
  classical
  obtain ⟨d, hd⟩ := P.scalar (m + 1) j (w ≫ P.projL i j)
  refine ⟨d, ?_⟩
  calc w = w ≫ 𝟙 _ := (Category.comp_id w).symm
    _ = ∑ j', (w ≫ P.projL i j') ≫ P.inclL i j' := by
        rw [← P.sum_projL_inclL i, Preadditive.comp_sum]
        simp only [Category.assoc]
    _ = (w ≫ P.projL i j) ≫ P.inclL i j := by
        refine Finset.sum_eq_single j (fun j' _ hj' => ?_) fun h => absurd (Finset.mem_univ j) h
        rw [(P.orth (m + 1)).eq_zero (Ne.symm hj') (w ≫ P.projL i j'), Limits.zero_comp]
    _ = d • P.inclL i j := by rw [hd, Linear.smul_comp, Category.id_comp]

/-- Every morphism from `X ⊗ T m i` to `T (m + 1) j` is a multiple of the projection. -/
theorem exists_eq_smul_projL (P : PieriSystem k X I edge) {m : ℕ} (i : I m) (j : I (m + 1))
    (w : X ⊗ P.T m i ⟶ P.T (m + 1) j) : ∃ d : k, w = d • P.projL i j := by
  classical
  obtain ⟨d, hd⟩ := P.scalar (m + 1) j (P.inclL i j ≫ w)
  refine ⟨d, ?_⟩
  calc w = 𝟙 _ ≫ w := (Category.id_comp w).symm
    _ = ∑ j', P.projL i j' ≫ P.inclL i j' ≫ w := by
        rw [← P.sum_projL_inclL i, Preadditive.sum_comp]
        simp only [Category.assoc]
    _ = P.projL i j ≫ P.inclL i j ≫ w := by
        refine Finset.sum_eq_single j (fun j' _ hj' => ?_) fun h => absurd (Finset.mem_univ j) h
        rw [(P.orth (m + 1)).eq_zero hj' (P.inclL i j' ≫ w), Limits.comp_zero]
    _ = d • P.projL i j := by rw [hd, Linear.comp_smul, Category.comp_id]

/-- There is no nonzero morphism from `T (m + 1) j` to `T m i ⊗ X` unless there is an edge
from `i` to `j`. -/
theorem eq_zero_of_not_edge_inclR (P : PieriSystem k X I edge) {m : ℕ} {i : I m}
    {j : I (m + 1)} (h : ¬ edge m i j) (w : P.T (m + 1) j ⟶ P.T m i ⊗ X) : w = 0 := by
  obtain ⟨d, rfl⟩ := P.exists_eq_smul_inclR i j w
  rw [P.inclR_eq_zero i j h, smul_zero]

/-- There is no nonzero morphism from `T m i ⊗ X` to `T (m + 1) j` unless there is an edge
from `i` to `j`. -/
theorem eq_zero_of_not_edge_projR (P : PieriSystem k X I edge) {m : ℕ} {i : I m}
    {j : I (m + 1)} (h : ¬ edge m i j) (w : P.T m i ⊗ X ⟶ P.T (m + 1) j) : w = 0 := by
  obtain ⟨d, rfl⟩ := P.exists_eq_smul_projR i j w
  rw [P.projR_eq_zero i j h, smul_zero]

/-- There is no nonzero morphism from `T (m + 1) j` to `X ⊗ T m i` unless there is an edge
from `i` to `j`. -/
theorem eq_zero_of_not_edge_inclL (P : PieriSystem k X I edge) {m : ℕ} {i : I m}
    {j : I (m + 1)} (h : ¬ edge m i j) (w : P.T (m + 1) j ⟶ X ⊗ P.T m i) : w = 0 := by
  obtain ⟨d, rfl⟩ := P.exists_eq_smul_inclL i j w
  rw [P.inclL_eq_zero i j h, smul_zero]

/-- There is no nonzero morphism from `X ⊗ T m i` to `T (m + 1) j` unless there is an edge
from `i` to `j`. -/
theorem eq_zero_of_not_edge_projL (P : PieriSystem k X I edge) {m : ℕ} {i : I m}
    {j : I (m + 1)} (h : ¬ edge m i j) (w : X ⊗ P.T m i ⟶ P.T (m + 1) j) : w = 0 := by
  obtain ⟨d, rfl⟩ := P.exists_eq_smul_projL i j w
  rw [P.projL_eq_zero i j h, smul_zero]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

omit [MonoidalLinear k C] in
/-- Every tensor power of `X` is a finite direct sum of objects of its level. -/
theorem nonempty_decomposition (P : PieriSystem k X I edge) :
    ∀ m, Nonempty (Decomposition (P.T m) (lpow X m))
  | 0 =>
    Decomposition.nonempty_of_sum_comp_eq_id (P.orth 0) (P.scalar 0) (fun _ : Unit => P.root)
      (fun _ => P.unitIso.inv) (fun _ => P.unitIso.hom) (by simp)
  | m + 1 => by
    obtain ⟨D⟩ := nonempty_decomposition P m
    refine Decomposition.nonempty_of_sum_comp_eq_id (P.orth (m + 1)) (P.scalar (m + 1))
      (T := Fin D.n × I (m + 1)) (fun t => t.2)
      (fun t => D.π t.1 ▷ X ≫ P.projR (D.idx t.1) t.2)
      (fun t => P.inclR (D.idx t.1) t.2 ≫ D.ι t.1 ▷ X) ?_
    rw [Fintype.sum_prod_type]
    have h : ∀ j : Fin D.n,
        ∑ j', (D.π j ▷ X ≫ P.projR (D.idx j) j') ≫ P.inclR (D.idx j) j' ≫ D.ι j ▷ X =
          (D.π j ≫ D.ι j) ▷ X := by
      intro j
      calc _ = D.π j ▷ X ≫ (∑ j', P.projR (D.idx j) j' ≫ P.inclR (D.idx j) j') ≫ D.ι j ▷ X := by
            rw [Preadditive.sum_comp, Preadditive.comp_sum]
            simp only [Category.assoc]
        _ = _ := by rw [P.sum_projR_inclR, Category.id_comp, comp_whiskerRight]
    rw [Finset.sum_congr rfl fun j _ => h j, ← sum_whiskerRight, D.total,
      id_whiskerRight]

/-- A chain of labels: labels `c j` of level `j`, each the only predecessor of the next, and
for `j ≥ 1` the other successor `h j` of `c j`. The chain may stop at a level `M`: then `h M`
is the only successor of `c M`. Beyond the level `M` nothing is asked. -/
structure LabelChain (edge : ∀ m, I m → I (m + 1) → Prop) (M : ℕ∞) where
  /-- The labels of the chain. -/
  c : ∀ j, I j
  /-- The other successors. -/
  h : ∀ j, I (j + 1)
  pred : ∀ j : ℕ, ((j + 1 : ℕ) : ℕ∞) ≤ M → ∀ i : I j, edge j i (c (j + 1)) ↔ i = c j
  succ_zero : ∀ i : I 1, edge 0 (c 0) i ↔ i = c 1
  succ : ∀ j : ℕ, 1 ≤ j → (j : ℕ∞) ≤ M → ∀ i : I (j + 1),
    edge j (c j) i ↔ (i = c (j + 1) ∧ ((j + 1 : ℕ) : ℕ∞) ≤ M) ∨ i = h j
  h_ne : ∀ j : ℕ, 1 ≤ j → ((j + 1 : ℕ) : ℕ∞) ≤ M → h j ≠ c (j + 1)

/-- The ladder of a chain of labels: the objects `T j (c j)`, with the complements
`T (j + 1) (h j)`. -/
@[reducible]
def ladder (P : PieriSystem k X I edge) {M : ℕ∞} (lc : LabelChain edge M) : Ladder k X M where
  L j := P.T j (lc.c j)
  H j := P.T (j + 1) (lc.h j)
  unitIso := eqToIso (congrArg (P.T 0) (P.root_unique (lc.c 0))) ≪≫ P.unitIso
  a j := P.inclR (lc.c j) (lc.c (j + 1))
  b j := P.projR (lc.c j) (lc.c (j + 1))
  a' j := P.inclR (lc.c j) (lc.h j)
  b' j := P.projR (lc.c j) (lc.h j)
  a_b j hj := P.inclR_projR _ _ ((lc.pred j hj (lc.c j)).mpr rfl)
  a'_b' j hj1 hj := P.inclR_projR _ _ ((lc.succ j hj1 hj (lc.h j)).mpr (Or.inr rfl))
  sum_zero := by
    classical
    rw [← P.sum_projR_inclR (lc.c 0)]
    symm
    refine Finset.sum_eq_single (lc.c 1) (fun i _ hi => ?_)
      fun h => absurd (Finset.mem_univ _) h
    rw [P.projR_eq_zero _ _ fun he => hi ((lc.succ_zero i).mp he), Limits.zero_comp]
  sum j hj1 hj' := by
    classical
    have hj : (j : ℕ∞) ≤ M := le_trans (by exact_mod_cast Nat.le_succ j) hj'
    rw [← P.sum_projR_inclR (lc.c j)]
    symm
    refine Finset.sum_eq_add (lc.c (j + 1)) (lc.h j) (lc.h_ne j hj1 hj').symm (fun i _ hi => ?_)
      (fun h => absurd (Finset.mem_univ _) h) fun h => absurd (Finset.mem_univ _) h
    rw [P.projR_eq_zero _ _ fun he => ?_, Limits.zero_comp]
    rcases (lc.succ j hj1 hj i).mp he with h | h
    · exact hi.1 h.1
    · exact hi.2 h
  top j hj1 hjM := by
    classical
    rw [← P.sum_projR_inclR (lc.c j)]
    symm
    refine Finset.sum_eq_single (lc.h j) (fun i _ hi => ?_)
      fun h => absurd (Finset.mem_univ _) h
    rw [P.projR_eq_zero _ _ fun he => ?_, Limits.zero_comp]
    rcases (lc.succ j hj1 hjM.le i).mp he with h | h
    · have h2 := h.2
      rw [← hjM] at h2
      exact absurd (by exact_mod_cast h2 : j + 1 ≤ j) (Nat.not_succ_le_self j)
    · exact hi h
  scalar j := P.scalar (j + 1) (lc.h j)
  L_ne_zero j := P.ne_zero j (lc.c j)
  H_ne_zero j := P.ne_zero (j + 1) (lc.h j)

/-- A morphism from `T (m + 1) j` to the next tensor power is a multiple of the inclusion built
from a spanning morphism `u` of the only predecessor `i` of `j`. -/
theorem exists_eq_smul_of_pred (P : PieriSystem k X I edge) {m : ℕ} {i : I m} {j : I (m + 1)}
    (hpred : ∀ i', edge m i' j → i' = i) (u : P.T m i ⟶ lpow X m)
    (hu : ∀ v : P.T m i ⟶ lpow X m, ∃ d : k, v = d • u) (v : P.T (m + 1) j ⟶ lpow X (m + 1)) :
    ∃ d : k, v = d • (P.inclR i j ≫ u ▷ X) := by
  obtain ⟨D⟩ := P.nonempty_decomposition m
  have key : ∀ (i' : I m) (w : P.T (m + 1) j ⟶ P.T m i' ⊗ X) (u' : P.T m i' ⟶ lpow X m),
      ∃ d : k, w ≫ u' ▷ X = d • (P.inclR i j ≫ u ▷ X) := by
    intro i' w u'
    by_cases h : i' = i
    · subst h
      obtain ⟨d₁, rfl⟩ := P.exists_eq_smul_inclR i' j w
      obtain ⟨d₂, rfl⟩ := hu u'
      exact ⟨d₁ * d₂, by
        rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul]⟩
    · rw [P.eq_zero_of_not_edge_inclR (fun he => h (hpred i' he)) w, Limits.zero_comp]
      exact ⟨0, (zero_smul _ _).symm⟩
  choose d hd using fun j₁ : Fin D.n => key (D.idx j₁) (v ≫ D.π j₁ ▷ X) (D.ι j₁)
  refine ⟨∑ j₁, d j₁, ?_⟩
  calc v = v ≫ (𝟙 (lpow X m)) ▷ X := by rw [id_whiskerRight, Category.comp_id]
    _ = ∑ j₁, (v ≫ D.π j₁ ▷ X) ≫ D.ι j₁ ▷ X := by
        rw [← D.total, sum_whiskerRight, Preadditive.comp_sum]
        simp only [comp_whiskerRight, Category.assoc]
    _ = ∑ j₁, d j₁ • (P.inclR i j ≫ u ▷ X) := Finset.sum_congr rfl fun j₁ _ => hd j₁
    _ = _ := (Finset.sum_smul).symm

/-- A morphism from the next tensor power to `T (m + 1) j` is a multiple of the projection
built from a spanning morphism `s` to the only predecessor `i` of `j`. -/
theorem exists_eq_smul_of_pred' (P : PieriSystem k X I edge) {m : ℕ} {i : I m} {j : I (m + 1)}
    (hpred : ∀ i', edge m i' j → i' = i) (s : lpow X m ⟶ P.T m i)
    (hs : ∀ t : lpow X m ⟶ P.T m i, ∃ d : k, t = d • s) (t : lpow X (m + 1) ⟶ P.T (m + 1) j) :
    ∃ d : k, t = d • (s ▷ X ≫ P.projR i j) := by
  obtain ⟨D⟩ := P.nonempty_decomposition m
  have key : ∀ (i' : I m) (w : P.T m i' ⊗ X ⟶ P.T (m + 1) j) (s' : lpow X m ⟶ P.T m i'),
      ∃ d : k, s' ▷ X ≫ w = d • (s ▷ X ≫ P.projR i j) := by
    intro i' w s'
    by_cases h : i' = i
    · subst h
      obtain ⟨d₁, rfl⟩ := P.exists_eq_smul_projR i' j w
      obtain ⟨d₂, rfl⟩ := hs s'
      exact ⟨d₁ * d₂, by
        rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul,
          mul_comm]⟩
    · rw [P.eq_zero_of_not_edge_projR (fun he => h (hpred i' he)) w, Limits.comp_zero]
      exact ⟨0, (zero_smul _ _).symm⟩
  choose d hd using fun j₁ : Fin D.n => key (D.idx j₁) (D.ι j₁ ▷ X ≫ t) (D.π j₁)
  refine ⟨∑ j₁, d j₁, ?_⟩
  calc t = (𝟙 (lpow X m)) ▷ X ≫ t := by rw [id_whiskerRight, Category.id_comp]
    _ = ∑ j₁, D.π j₁ ▷ X ≫ D.ι j₁ ▷ X ≫ t := by
        rw [← D.total, sum_whiskerRight, Preadditive.sum_comp]
        simp only [comp_whiskerRight, Category.assoc]
    _ = ∑ j₁, d j₁ • (s ▷ X ≫ P.projR i j) := Finset.sum_congr rfl fun j₁ _ => hd j₁
    _ = _ := (Finset.sum_smul).symm

/-- **Multiplicity one along a chain of labels.** Up to the level `M`, every morphism from the
object `T j (c j)` of a chain of labels to the tensor power `lpow X j` is a multiple of the
inclusion of the ladder, and every morphism back is a multiple of the projection. -/
theorem exists_eq_smul_incl (P : PieriSystem k X I edge) {M : ℕ∞} (lc : LabelChain edge M) :
    ∀ j : ℕ, (j : ℕ∞) ≤ M →
      (∀ v : P.T j (lc.c j) ⟶ lpow X j, ∃ d : k, v = d • (P.ladder lc).incl j) ∧
        ∀ t : lpow X j ⟶ P.T j (lc.c j), ∃ d : k, t = d • (P.ladder lc).proj j
  | 0, _ => by
    constructor
    · intro v
      obtain ⟨d, hd⟩ := P.scalar 0 (lc.c 0) (v ≫ (P.ladder lc).unitIso.inv)
      refine ⟨d, ?_⟩
      have h : v = (v ≫ (P.ladder lc).unitIso.inv) ≫ (P.ladder lc).unitIso.hom := by
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [h, hd, Linear.smul_comp, Category.id_comp]
      rfl
    · intro t
      obtain ⟨d, hd⟩ := P.scalar 0 (lc.c 0) ((P.ladder lc).unitIso.hom ≫ t)
      refine ⟨d, ?_⟩
      have h : t = (P.ladder lc).unitIso.inv ≫ (P.ladder lc).unitIso.hom ≫ t := by
        rw [Iso.inv_hom_id_assoc]
      rw [h, hd, Linear.comp_smul, Category.comp_id]
      rfl
  | j + 1, hj => by
    have hj' : (j : ℕ∞) ≤ M := le_trans (by exact_mod_cast Nat.le_succ j) hj
    obtain ⟨h1, h2⟩ := exists_eq_smul_incl P lc j hj'
    exact ⟨fun v => P.exists_eq_smul_of_pred (fun i' he => (lc.pred j hj i').mp he) _ h1 v,
      fun t => P.exists_eq_smul_of_pred' (fun i' he => (lc.pred j hj i').mp he) _ h2 t⟩

end PieriSystem

end KazhdanWenzl
