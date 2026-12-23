/-
The amplitude of a visit at a fusion vertex in the junctions of its edges.
-/
import Canon.Lemmas.LatticeConjectures.Modular.FusionVisitMap
import Canon.Lemmas.FusionTheory.WalkerWang.FusionStep

/-!
# The junctions of a visit at a fusion vertex

Mirrored, a visit of the string `s` at a fusion vertex is a visit of the dual string round a
splitting vertex. A junction of `s` bent to the dual string is, up to one phase for all junctions,
the junction of an entry; bent once more it is the junction of `s` followed by the unitary from
`s` to the dual of its dual. The phase occurs once at each of the two ends, so in these junctions
the family of the dual string that undoes a walk has as amplitude the conjugate of the matrix of
the walk between bent junctions, times the weights of the two ends.

## Main definitions

* `LatticeConjectures.Modular.doubleDual`: from `s` to the dual of its dual.
* `LatticeConjectures.Modular.bendPhase`: the phase of a bent junction.
* `LatticeConjectures.Modular.fusionEntryVec`, `LatticeConjectures.Modular.fusionExitVec`: the
  junctions.
* `LatticeConjectures.Modular.fusionEntryWeight`, `LatticeConjectures.Modular.fusionExitWeight`:
  the weights of the two ends.

## Main results

* `LatticeConjectures.Modular.backVisitFamily_fusion_amplitude`.
-/

open CategoryTheory MonoidalCategory BraidSlide FusionTheory FusionTheory.SplittingVertex
open scoped Matrix

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

variable (T) in
/-- The zigzag from a string to the dual of its dual. -/
noncomputable def doubleDual (s : M) : simpleObj T s ⟶ simpleObj T (T.dual (T.dual s)) :=
  (λ_ _).inv ≫ adjointHom (labelEvaluation (T.dual s)) ▷ simpleObj T s ≫ (α_ _ _ _).hom ≫
    simpleObj T (T.dual (T.dual s)) ◁ labelEvaluation s ≫ (ρ_ _).hom

variable (T) in
/-- The phase between bent junctions and junctions at an entry. -/
noncomputable def bendPhase (s : M) : ℂ :=
  (T.qdim s : ℂ) * star (zigzagAmplitude T s)

/-- The phase between bent junctions and junctions at an entry has absolute value one. -/
theorem bendPhase_mul_star (s : M) : bendPhase T s * star (bendPhase T s) = 1 := by
  have hd := T.qdim_pos s
  rw [bendPhase, Complex.star_def, Complex.mul_conj', norm_mul, Complex.norm_conj,
    T.norm_zigzag (T.cup s) (T.cupRev s), Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd,
    mul_inv_cancel₀ hd.ne', Complex.ofReal_one, one_pow]

/-- Bending a junction to the dual string gives the junction of an entry. -/
theorem junctionLeft_eq_smul_entryMatrix (s g h : M) :
    T.junctionLeft (T.cupRev s) g h = bendPhase T s • entryMatrix T s g h := by
  have hs := T.qdim_pos s
  have hg := T.qdim_pos g
  have hh := T.qdim_pos h
  have hne : zigzagAmplitude T s ≠ 0 := zigzagAmplitude_ne_zero s
  rw [junctionLeft, entryMatrix, smul_smul]
  congr 1
  have e : (Real.sqrt (T.qdim s * T.qdim g / T.qdim h) : ℂ) =
      (√(T.qdim s) : ℂ) * (√(T.qdim g / T.qdim h) : ℂ) := by
    rw [← Complex.ofReal_mul, mul_div_assoc, Real.sqrt_mul hs.le]
  have hsq : (√(T.qdim s) : ℂ) * (√(T.qdim s) : ℂ) = (T.qdim s : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs.le]
  have hs' : (√(T.qdim s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hs)
  rw [e, bendPhase, ← hsq, star_inv₀, star_mul',
    show star (√(T.qdim s) : ℂ) = (√(T.qdim s) : ℂ) from Complex.conj_ofReal _]
  have hne' : star (zigzagAmplitude T s) ≠ 0 := fun e => hne (star_eq_zero.1 e)
  field_simp

/-- A bent junction of a string is the phase times the junction at an entry. -/
theorem sum_junctionLeft_smul_splitting {s g h : M} (φ : T.V s g h) :
    ∑ y, T.junctionLeft (T.cupRev s) g h φ y • splitting y = bendPhase T s • bentVec φ := by
  simp only [junctionLeft_eq_smul_entryMatrix, Matrix.smul_apply, smul_eq_mul, mul_smul,
    ← Finset.smul_sum]
  exact congrArg (_ • ·) (stepVec_entry s g h φ).symm

/-- A junction bent twice is the junction followed by the zigzag to the dual of the dual. -/
theorem sum_star_junctionLeft_smul_bentVec {s g h : M} (φ : T.V s g h) :
    ∑ y, star (T.junctionLeft (T.cupRev s) g h φ y) • bentVec y =
      star (bendPhase T s) • (splitting φ ≫ doubleDual T s ▷ simpleObj T g) := by
  have hg := T.qdim_pos g
  have hh := T.qdim_pos h
  let L : simpleObj T h ⟶ simpleObj T (T.dual (T.dual s)) ⊗
      (simpleObj T (T.dual s) ⊗ simpleObj T h) :=
    (λ_ (simpleObj T h)).inv ≫ adjointHom (labelEvaluation (T.dual s)) ▷ simpleObj T h ≫
      (α_ _ _ _).hom
  have h₁ : ∀ y : T.V (T.dual s) h g, bentVec y = (√(T.qdim h / T.qdim g) : ℂ) •
      (L ≫ simpleObj T (T.dual (T.dual s)) ◁ adjointHom (splitting y)) := fun y => by
    simp only [bentVec, stepVec, L, Category.assoc]
  have h₂ : adjointHom (bentVec φ) = (√(T.qdim g / T.qdim h) : ℂ) •
      (simpleObj T (T.dual s) ◁ splitting φ ≫ (α_ _ _ _).inv ≫
        labelEvaluation s ▷ simpleObj T g ≫ (λ_ (simpleObj T g)).hom) := by
    rw [bentVec, stepVec, adjointHom_smul, adjointHom_comp, adjointHom_comp, adjointHom_comp,
      adjointHom_whiskerLeft, adjointHom_whiskerRight, adjointHom_adjointHom,
      adjointHom_adjointHom, adjointHom_leftUnitor_inv, isUnitaryIso_associator,
      Complex.star_def, Complex.conj_ofReal]
    simp only [Category.assoc]
  have h₃ : (√(T.qdim h / T.qdim g) : ℂ) * (√(T.qdim g / T.qdim h) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity), div_mul_div_comm,
      mul_comm (T.qdim g), div_self (by positivity), Real.sqrt_one, Complex.ofReal_one]
  calc _ = (√(T.qdim h / T.qdim g) : ℂ) • (L ≫ simpleObj T (T.dual (T.dual s)) ◁
        adjointHom (∑ y, T.junctionLeft (T.cupRev s) g h φ y • splitting y)) := by
        simp only [h₁, adjointHom_sum, adjointHom_smul, whiskerLeft_sum,
          MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum, Linear.comp_smul, Finset.smul_sum,
          smul_comm (√(T.qdim h / T.qdim g) : ℂ)]
    _ = star (bendPhase T s) • (L ≫ simpleObj T (T.dual (T.dual s)) ◁
        (simpleObj T (T.dual s) ◁ splitting φ ≫ (α_ _ _ _).inv ≫
          labelEvaluation s ▷ simpleObj T g ≫ (λ_ (simpleObj T g)).hom)) := by
        rw [sum_junctionLeft_smul_splitting, adjointHom_smul, h₂, smul_smul,
          MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, smul_smul, mul_comm (star _),
          ← mul_assoc, h₃, one_mul]
    _ = _ := by
        congr 1
        simp only [L, doubleDual, whiskerLeft_comp, Category.assoc]
        rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
          ← leftUnitor_inv_naturality_assoc]
        monoidal

/-- The junctions on the edges at the entry of a visit at a fusion vertex, in the bundles of the
dual string. -/
noncomputable def fusionEntryVec {s : M} : ∀ {i : Leg} {u a b : M} (l : Leg)
    (t : FusionVertex.Tree T s (i, true) u a b),
    simpleObj T (legLabel l u a b) ⟶
      entryObj T (T.dual s) i l ⊗ simpleObj T (stateLeg l (FusionVertex.place T s t).1)
  | .root, _, _, _, .root, t => bentVec t.2.1
  | .root, _, _, _, .fst, _ => (λ_ _).inv
  | .root, _, _, _, .snd, _ => (λ_ _).inv
  | .fst, _, _, _, .root, _ => (λ_ _).inv
  | .fst, _, _, _, .fst, t => splitting t.2.1 ≫ doubleDual T s ▷ _
  | .fst, _, _, _, .snd, _ => (λ_ _).inv
  | .snd, _, _, _, .root, _ => (λ_ _).inv
  | .snd, _, _, _, .fst, _ => (λ_ _).inv
  | .snd, _, _, _, .snd, t => splitting t.2.1 ≫ doubleDual T s ▷ _

/-- The junctions on the edges at the exit of a visit at a fusion vertex. -/
noncomputable def fusionExitVec {s : M} : ∀ {o : Leg} {u a b : M} (l : Leg)
    (t : FusionVertex.Tree T s (o, true) u a b),
    simpleObj T (stateLeg l (FusionVertex.place T s t).1) ⟶
      exitObj T (T.dual s) o l ⊗ simpleObj T (legLabel l u a b)
  | .root, _, _, _, .root, t => splitting t.2.1 ≫ doubleDual T s ▷ _
  | .root, _, _, _, .fst, _ => (λ_ _).inv
  | .root, _, _, _, .snd, _ => (λ_ _).inv
  | .fst, _, _, _, .root, _ => (λ_ _).inv
  | .fst, _, _, _, .fst, t => bentVec t.2.1
  | .fst, _, _, _, .snd, _ => (λ_ _).inv
  | .snd, _, _, _, .root, _ => (λ_ _).inv
  | .snd, _, _, _, .fst, _ => (λ_ _).inv
  | .snd, _, _, _, .snd, t => bentVec t.2.1

/-- The weight of an entry at a fusion vertex. -/
noncomputable def fusionEntryWeight {s : M} : ∀ {i : Leg} {u a b : M},
    FusionVertex.Tree T s (i, true) u a b → ℂ
  | .root, _, _, _, _ => 1
  | .fst, _, a, _, t => (√(T.qdim a / T.qdim t.1) : ℂ)
  | .snd, _, _, b, t => (√(T.qdim b / T.qdim t.1) : ℂ)

/-- The weight of an exit at a fusion vertex. -/
noncomputable def fusionExitWeight {s : M} : ∀ {o : Leg} {u a b : M},
    FusionVertex.Tree T s (o, true) u a b → ℂ
  | .root, u, _, _, t => (√(T.qdim u / T.qdim t.1) : ℂ)
  | .fst, _, _, _, _ => 1
  | .snd, _, _, _, _ => 1

/-- A sum over bent trees with the entries of a bent junction beside a state. -/
theorem sum_onJunction_smul {A A' S : M → Type} [∀ d, DecidableEq (S d)] [∀ d, Fintype (S d)]
    [∀ d, Fintype (A' d)] (j : ∀ d, Matrix (A d) (A' d) ℂ) {d : M} (y : A d) (i : S d)
    {W : Type*} [AddCommMonoid W] [Module ℂ W] (f : (Σ d, A' d × S d) → W) :
    ∑ τ, FusionVertex.onJunction j ⟨d, y, i⟩ τ • f τ = ∑ y', j d y y' • f ⟨d, y', i⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single d, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Fintype.sum_eq_single i]
    · simp [FusionVertex.onJunction]
    · intro i' hi
      simp [FusionVertex.onJunction, Ne.symm hi]
  · intro d' hd
    exact Finset.sum_eq_zero fun τ _ => by
      rw [FusionVertex.onJunction, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hd), zero_smul]

/-- A morphism into a word and morphisms of the two letters are linear in the first. -/
theorem comp_insMap_sum_smul_left {ι : Type*} [Fintype ι] {X S A A' B B' : T.Obj} {n : ℕ}
    (L : X ⟶ insWord S [A, B] n) (c : ι → ℂ) (f : ι → (A ⟶ A')) (g : B ⟶ B') :
    L ≫ insMap S (∑ y, c y • f y) g n = ∑ y, c y • (L ≫ insMap S (f y) g n) := by
  rcases n with _ | _ | n <;>
    simp only [insMap, tensorHom_def, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul,
      whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul]

/-- A morphism into a word and morphisms of the two letters are linear in the second. -/
theorem comp_insMap_sum_smul_right {ι : Type*} [Fintype ι] {X S A A' B B' : T.Obj} {n : ℕ}
    (L : X ⟶ insWord S [A, B] n) (f : A ⟶ A') (c : ι → ℂ) (g : ι → (B ⟶ B')) :
    L ≫ insMap S f (∑ y, c y • g y) n = ∑ y, c y • (L ≫ insMap S f (g y) n) := by
  rcases n with _ | _ | n <;>
    simp only [insMap, tensorHom_def, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.comp_sum, Linear.comp_smul, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul]

open scoped Classical in
/-- The entries of a bent junction that pick out one bent tree. -/
theorem sum_star_mul_ite {A A' S : M → Type} [∀ d, DecidableEq (S d)] [∀ d, Fintype (S d)]
    [∀ d, Fintype (A' d)] (j : ∀ d, Matrix (A d) (A' d) ℂ) {d : M} (y : A d) (i : S d)
    (τ : Σ d, A' d × S d) (c : ℂ) :
    ∑ y', star (j d y y') * (if τ = ⟨d, y', i⟩ then c else 0) =
      c * star (FusionVertex.onJunction j ⟨d, y, i⟩ τ) := by
  have h := congrArg star (sum_onJunction_smul j y i fun τ' => if τ = τ' then star c else 0)
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    star_mul', star_star] at h
  rw [mul_comm, h, star_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  split_ifs <;> simp

/-- A bent junction in the basis of the junctions. -/
theorem bentVec_eq_sum {s g h : M} (φ : T.V s g h) :
    bentVec φ =
      ∑ y, (star (bendPhase T s) * T.junctionLeft (T.cupRev s) g h φ y) • splitting y := by
  calc bentVec φ = star (bendPhase T s) • (bendPhase T s • bentVec φ) := by
        rw [smul_smul, mul_comm, bendPhase_mul_star, one_smul]
    _ = _ := by
        rw [← sum_junctionLeft_smul_splitting, Finset.smul_sum]
        exact Finset.sum_congr rfl fun y _ => smul_smul _ _ _

/-- A morphism through two adjoints is conjugate linear in the first. -/
theorem comp_adjointHom_sum_smul_left {ι : Type*} [Fintype ι] {X A A' B B' W : T.Obj}
    (L : X ⟶ A ⊗ B) (c : ι → ℂ) (v : ι → (A' ⟶ A)) (g : B ⟶ B') (R : A' ⊗ B' ⟶ W) :
    L ≫ (adjointHom (∑ y, c y • v y) ⊗ₘ g) ≫ R =
      ∑ y, star (c y) • (L ≫ (adjointHom (v y) ⊗ₘ g) ≫ R) := by
  simp only [adjointHom_sum, adjointHom_smul, tensorHom_def, sum_whiskerRight,
    MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
    Linear.comp_smul]

/-- A morphism through two adjoints is conjugate linear in the second. -/
theorem comp_adjointHom_sum_smul_right {ι : Type*} [Fintype ι] {X A A' B B' W : T.Obj}
    (L : X ⟶ A ⊗ B) (f : A ⟶ A') (c : ι → ℂ) (v : ι → (B' ⟶ B)) (R : A' ⊗ B' ⟶ W) :
    L ≫ (f ⊗ₘ adjointHom (∑ y, c y • v y)) ≫ R =
      ∑ y, star (c y) • (L ≫ (f ⊗ₘ adjointHom (v y)) ≫ R) := by
  simp only [adjointHom_sum, adjointHom_smul, tensorHom_def, whiskerLeft_sum,
    MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
    Linear.comp_smul]

/-- A string that enters a fusion vertex is, mirrored, the bent tree of its state and junction,
with the weight of the entry. -/
theorem fusionEntryVec_comp_enter {s : M} : ∀ {i : Leg} {u a b : M}
    (t : FusionVertex.Tree T s (i, true) u a b),
    bendPhase T s • (fusionEntryVec .root t ≫
        entryObj T (T.dual s) i .root ◁ splitting (FusionVertex.place T s t).1.2.2.2 ≫
        enter (T.dual s) i (simpleObj T (FusionVertex.place T s t).1.1)
          (simpleObj T (FusionVertex.place T s t).1.2.1) ≫
        insMap (simpleObj T (T.dual s)) (adjointHom (fusionEntryVec .fst t))
          (adjointHom (fusionEntryVec .snd t)) (gap (i, true))) =
      fusionEntryWeight t •
        ∑ τ : Tree T (T.dual s) (i, true) u a b,
          FusionVertex.bendTree (T.cupRev s) (i, true) u a b t τ • vec τ
  | .root, u, a, b, ⟨d, j, i⟩ => by
    let F : (simpleObj T u ⟶ simpleObj T (T.dual s) ⊗ simpleObj T d) → _ := fun v =>
      v ≫ simpleObj T (T.dual s) ◁ splitting i ≫
        enter (T.dual s) .root (simpleObj T a) (simpleObj T b) ≫
        insMap (simpleObj T (T.dual s)) (adjointHom (λ_ (simpleObj T a)).inv)
          (adjointHom (λ_ (simpleObj T b)).inv) (gap (.root, true))
    have e : ∀ y : T.V (T.dual s) d u, F (splitting y) =
        (1 : ℂ) • vec (P := (.root, true)) (⟨d, y, i⟩ : Tree T (T.dual s) (.root, true) u a b) :=
      fun y => entryVec_comp_enter (i := .root) ⟨d, y, i⟩
    have hb : ∑ τ : Tree T (T.dual s) (.root, true) u a b,
        FusionVertex.bendTree (T.cupRev s) (.root, true) u a b ⟨d, j, i⟩ τ • vec τ =
          ∑ y, T.junctionLeft (T.cupRev s) u d j y •
            vec (P := (.root, true)) (⟨d, y, i⟩ : Tree T (T.dual s) (.root, true) u a b) :=
      sum_onJunction_smul (fun d => T.junctionLeft (T.cupRev s) u d) j i (vec (P := (.root, true)))
    change bendPhase T s • F (bentVec j) = (1 : ℂ) • _
    rw [hb, one_smul]
    simp only [one_smul] at e
    simp only [← e]
    simp only [F, ← Linear.smul_comp, ← Preadditive.sum_comp]
    rw [sum_junctionLeft_smul_splitting]
  | .fst, u, a, b, ⟨d, j, i⟩ => by
    let F : (simpleObj T (T.dual (T.dual s)) ⊗ simpleObj T d ⟶ simpleObj T a) → _ := fun v =>
      (λ_ (simpleObj T u)).inv ≫ 𝟙_ T.Obj ◁ splitting i ≫
        enter (T.dual s) .fst (simpleObj T d) (simpleObj T b) ≫
          insMap (simpleObj T (T.dual s)) v (adjointHom (λ_ (simpleObj T b)).inv) (gap (.fst, true))
    have e : ∀ y : T.V (T.dual s) a d, F (adjointHom (bentVec y)) =
        (√(T.qdim a / T.qdim d) : ℂ) •
          vec (P := (.fst, true)) (⟨d, y, i⟩ : Tree T (T.dual s) (.fst, true) u a b) :=
      fun y => entryVec_comp_enter (i := .fst) ⟨d, y, i⟩
    have hb : ∑ τ : Tree T (T.dual s) (.fst, true) u a b,
        FusionVertex.bendTree (T.cupRev s) (.fst, true) u a b ⟨d, j, i⟩ τ • vec τ =
          ∑ y, T.junctionLeft (T.cupRev s) d a j y •
            vec (P := (.fst, true)) (⟨d, y, i⟩ : Tree T (T.dual s) (.fst, true) u a b) :=
      sum_onJunction_smul (A := fun d => T.V s d a) (A' := fun d => T.V (T.dual s) a d)
        (S := fun d => T.V d b u)
        (fun d => T.junctionLeft (T.cupRev s) d a) j i (vec (P := (.fst, true)))
    change bendPhase T s • F (adjointHom (splitting j ≫ doubleDual T s ▷ _)) =
      (√(T.qdim a / T.qdim d) : ℂ) • _
    rw [hb, Finset.smul_sum]
    simp only [smul_comm (√(T.qdim a / T.qdim d) : ℂ), ← e]
    have hs := congrArg (fun z => star (bendPhase T s) • adjointHom z)
      (sum_star_junctionLeft_smul_bentVec j)
    simp only [adjointHom_sum, adjointHom_smul, star_star, smul_smul, Finset.smul_sum,
      mul_comm (star (bendPhase T s)), bendPhase_mul_star, one_smul] at hs
    let L : simpleObj T u ⟶ insWord (simpleObj T (T.dual s))
        [simpleObj T (T.dual (T.dual s)) ⊗ simpleObj T d, 𝟙_ T.Obj ⊗ simpleObj T b]
        (gap (.fst, true)) :=
      (λ_ (simpleObj T u)).inv ≫ 𝟙_ T.Obj ◁ splitting i ≫
        enter (T.dual s) .fst (simpleObj T d) (simpleObj T b)
    have hL : ∀ v, F v = L ≫ insMap (simpleObj T (T.dual s)) v
        (adjointHom (λ_ (simpleObj T b)).inv) (gap (.fst, true)) := fun v =>
      (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
    rw [← hs, hL, comp_insMap_sum_smul_left L _ _ (adjointHom (λ_ (simpleObj T b)).inv),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul, hL]
    congr 1
    rw [mul_left_comm, bendPhase_mul_star, mul_one]
  | .snd, u, a, b, ⟨d, j, i⟩ => by
    let F : (simpleObj T (T.dual (T.dual s)) ⊗ simpleObj T d ⟶ simpleObj T b) → _ := fun v =>
      (λ_ (simpleObj T u)).inv ≫ 𝟙_ T.Obj ◁ splitting i ≫
        enter (T.dual s) .snd (simpleObj T a) (simpleObj T d) ≫
          insMap (simpleObj T (T.dual s)) (adjointHom (λ_ (simpleObj T a)).inv) v (gap (.snd, true))
    have e : ∀ y : T.V (T.dual s) b d, F (adjointHom (bentVec y)) =
        (√(T.qdim b / T.qdim d) : ℂ) •
          vec (P := (.snd, true)) (⟨d, y, i⟩ : Tree T (T.dual s) (.snd, true) u a b) :=
      fun y => entryVec_comp_enter (i := .snd) ⟨d, y, i⟩
    have hb : ∑ τ : Tree T (T.dual s) (.snd, true) u a b,
        FusionVertex.bendTree (T.cupRev s) (.snd, true) u a b ⟨d, j, i⟩ τ • vec τ =
          ∑ y, T.junctionLeft (T.cupRev s) d b j y •
            vec (P := (.snd, true)) (⟨d, y, i⟩ : Tree T (T.dual s) (.snd, true) u a b) :=
      sum_onJunction_smul (A := fun d => T.V s d b) (A' := fun d => T.V (T.dual s) b d)
        (S := fun d => T.V a d u)
        (fun d => T.junctionLeft (T.cupRev s) d b) j i (vec (P := (.snd, true)))
    change bendPhase T s • F (adjointHom (splitting j ≫ doubleDual T s ▷ _)) =
      (√(T.qdim b / T.qdim d) : ℂ) • _
    rw [hb, Finset.smul_sum]
    simp only [smul_comm (√(T.qdim b / T.qdim d) : ℂ), ← e]
    have hs := congrArg (fun z => star (bendPhase T s) • adjointHom z)
      (sum_star_junctionLeft_smul_bentVec j)
    simp only [adjointHom_sum, adjointHom_smul, star_star, smul_smul, Finset.smul_sum,
      mul_comm (star (bendPhase T s)), bendPhase_mul_star, one_smul] at hs
    let L : simpleObj T u ⟶ insWord (simpleObj T (T.dual s)) [𝟙_ T.Obj ⊗ simpleObj T a,
        simpleObj T (T.dual (T.dual s)) ⊗ simpleObj T d] (gap (.snd, true)) :=
      (λ_ (simpleObj T u)).inv ≫ 𝟙_ T.Obj ◁ splitting i ≫
        enter (T.dual s) .snd (simpleObj T a) (simpleObj T d)
    have hL : ∀ v, F v = L ≫ insMap (simpleObj T (T.dual s))
        (adjointHom (λ_ (simpleObj T a)).inv) v (gap (.snd, true)) := fun v =>
      (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
    rw [← hs, hL, comp_insMap_sum_smul_right L (adjointHom (λ_ (simpleObj T a)).inv) _ _,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul, hL]
    congr 1
    rw [mul_left_comm, bendPhase_mul_star, mul_one]

open scoped Classical in
/-- A string that leaves a fusion vertex picks out, mirrored, the bent tree of its state and
junction, with the weight of the exit. -/
theorem fusionExitVec_comp_leave {s : M} : ∀ {o : Leg} {u a b : M}
    (τ : Tree T (T.dual s) (o, true) u a b) (t' : FusionVertex.Tree T s (o, true) u a b),
    star (bendPhase T s) • (fusionExitVec .root t' ≫
      exitObj T (T.dual s) o .root ◁ vec τ ≫ leave (T.dual s) o (simpleObj T a) (simpleObj T b) ≫
        (adjointHom (fusionExitVec .fst t') ⊗ₘ adjointHom (fusionExitVec .snd t')) ≫
        adjointHom (splitting (FusionVertex.place T s t').1.2.2.2)) =
      (fusionExitWeight t' * star (FusionVertex.bendTree (T.cupRev s) (o, true) u a b t' τ)) •
        𝟙 (simpleObj T (FusionVertex.place T s t').1.2.2.1)
  | .root, u, a, b, τ, ⟨d, j, i⟩ => by
    let F : (simpleObj T d ⟶ simpleObj T (T.dual (T.dual s)) ⊗ simpleObj T u) → _ := fun v =>
      v ≫ simpleObj T (T.dual (T.dual s)) ◁ vec τ ≫
        leave (T.dual s) .root (simpleObj T a) (simpleObj T b) ≫
        (adjointHom (λ_ (simpleObj T a)).inv ⊗ₘ adjointHom (λ_ (simpleObj T b)).inv) ≫
        adjointHom (splitting i)
    have e : ∀ y : T.V (T.dual s) d u, F (bentVec y) =
        (if τ = (⟨d, y, i⟩ : Tree T (T.dual s) (.root, true) u a b) then
          (√(T.qdim u / T.qdim d) : ℂ) else 0) • 𝟙 (simpleObj T d) :=
      fun y => (exitVec_comp_leave (o := .root) τ ⟨d, y, i⟩).trans
        (congrArg (· • _) (by split_ifs <;> rfl))
    change star (bendPhase T s) • F (splitting j ≫ doubleDual T s ▷ _) =
      ((√(T.qdim u / T.qdim d) : ℂ) * _) • _
    rw [show star (bendPhase T s) • F (splitting j ≫ doubleDual T s ▷ _) =
      F (∑ y, star (T.junctionLeft (T.cupRev s) u d j y) • bentVec y) by
        rw [sum_star_junctionLeft_smul_bentVec]; simp only [F, Linear.smul_comp]]
    simp only [F, Preadditive.sum_comp, Linear.smul_comp]
    simp only [F] at e
    simp only [e, smul_smul, ← Finset.sum_smul]
    congr 1
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_)
      (sum_star_mul_ite (fun d' => T.junctionLeft (T.cupRev s) u d') j i τ _)
    split_ifs <;> first
      | rfl
      | (rename_i h h'; first | exact absurd h h' | exact absurd h' h)
  | .fst, u, a, b, τ, ⟨d, j, i⟩ => by
    let F : (simpleObj T d ⟶ simpleObj T (T.dual s) ⊗ simpleObj T a) → _ := fun v =>
      (λ_ (simpleObj T u)).inv ≫ 𝟙_ T.Obj ◁ vec τ ≫
        leave (T.dual s) .fst (simpleObj T a) (simpleObj T b) ≫
        (adjointHom v ⊗ₘ adjointHom (λ_ (simpleObj T b)).inv) ≫ adjointHom (splitting i)
    have e : ∀ y : T.V (T.dual s) a d, F (splitting y) =
        (if τ = (⟨d, y, i⟩ : Tree T (T.dual s) (.fst, true) u a b) then (1 : ℂ) else 0) •
          𝟙 (simpleObj T u) :=
      fun y => (exitVec_comp_leave (o := .fst) τ ⟨d, y, i⟩).trans
        (congrArg (· • _) (by split_ifs <;> rfl))
    change star (bendPhase T s) • F (bentVec j) = ((1 : ℂ) * _) • _
    have hF : F (bentVec j) = ∑ y, star (star (bendPhase T s) *
        T.junctionLeft (T.cupRev s) d a j y) • F (splitting y) := by
      let L : simpleObj T u ⟶
          (simpleObj T (T.dual s) ⊗ simpleObj T a) ⊗ (𝟙_ T.Obj ⊗ simpleObj T b) :=
        (λ_ (simpleObj T u)).inv ≫ 𝟙_ T.Obj ◁ vec τ ≫
          leave (T.dual s) .fst (simpleObj T a) (simpleObj T b)
      have hL : ∀ v, F v = L ≫ (adjointHom v ⊗ₘ adjointHom (λ_ (simpleObj T b)).inv) ≫
          adjointHom (splitting i) := fun v =>
        (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
      rw [bentVec_eq_sum j, hL,
        comp_adjointHom_sum_smul_left L _ _ (adjointHom (λ_ (simpleObj T b)).inv)
        (adjointHom (splitting i))]
      exact Finset.sum_congr rfl fun y _ => congrArg _ (hL _).symm
    simp only [hF, e, smul_smul, ← Finset.sum_smul, one_mul]
    congr 1
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun y _ => ?_).trans
      ((sum_star_mul_ite (A := fun d => T.V s d a) (A' := fun d => T.V (T.dual s) a d)
        (S := fun d => T.V d b u)
        (fun d => T.junctionLeft (T.cupRev s) d a) j i τ 1).trans (one_mul _))
    rw [star_mul', star_star, ← mul_assoc (star (bendPhase T s)), mul_comm (star (bendPhase T s)),
      mul_right_comm (bendPhase T s), bendPhase_mul_star, one_mul]
    split_ifs <;> first
      | rfl
      | (rename_i h h'; first | exact absurd h h' | exact absurd h' h)
  | .snd, u, a, b, τ, ⟨d, j, i⟩ => by
    let F : (simpleObj T d ⟶ simpleObj T (T.dual s) ⊗ simpleObj T b) → _ := fun v =>
      (λ_ (simpleObj T u)).inv ≫ 𝟙_ T.Obj ◁ vec τ ≫
        leave (T.dual s) .snd (simpleObj T a) (simpleObj T b) ≫
        (adjointHom (λ_ (simpleObj T a)).inv ⊗ₘ adjointHom v) ≫ adjointHom (splitting i)
    have e : ∀ y : T.V (T.dual s) b d, F (splitting y) =
        (if τ = (⟨d, y, i⟩ : Tree T (T.dual s) (.snd, true) u a b) then (1 : ℂ) else 0) •
          𝟙 (simpleObj T u) :=
      fun y => (exitVec_comp_leave (o := .snd) τ ⟨d, y, i⟩).trans
        (congrArg (· • _) (by split_ifs <;> rfl))
    change star (bendPhase T s) • F (bentVec j) = ((1 : ℂ) * _) • _
    have hF : F (bentVec j) = ∑ y, star (star (bendPhase T s) *
        T.junctionLeft (T.cupRev s) d b j y) • F (splitting y) := by
      let L : simpleObj T u ⟶
          (𝟙_ T.Obj ⊗ simpleObj T a) ⊗ (simpleObj T (T.dual s) ⊗ simpleObj T b) :=
        (λ_ (simpleObj T u)).inv ≫ 𝟙_ T.Obj ◁ vec τ ≫
          leave (T.dual s) .snd (simpleObj T a) (simpleObj T b)
      have hL : ∀ v, F v = L ≫ (adjointHom (λ_ (simpleObj T a)).inv ⊗ₘ adjointHom v) ≫
          adjointHom (splitting i) := fun v =>
        (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
      rw [bentVec_eq_sum j, hL,
        comp_adjointHom_sum_smul_right L (adjointHom (λ_ (simpleObj T a)).inv) _ _
        (adjointHom (splitting i))]
      exact Finset.sum_congr rfl fun y _ => congrArg _ (hL _).symm
    simp only [hF, e, smul_smul, ← Finset.sum_smul, one_mul]
    congr 1
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun y _ => ?_).trans
      ((sum_star_mul_ite (A := fun d => T.V s d b) (A' := fun d => T.V (T.dual s) b d)
        (S := fun d => T.V a d u)
        (fun d => T.junctionLeft (T.cupRev s) d b) j i τ 1).trans (one_mul _))
    rw [star_mul', star_star, ← mul_assoc (star (bendPhase T s)), mul_comm (star (bendPhase T s)),
      mul_right_comm (bendPhase T s), bendPhase_mul_star, one_mul]
    split_ifs <;> first
      | rfl
      | (rename_i h h'; first | exact absurd h h' | exact absurd h' h)

/-- **The amplitude at a fusion vertex.** In the junctions of the edges the family of the dual
string that undoes a walk has as amplitude the conjugate of the matrix of the walk between bent
junctions times the weights of the two ends. -/
theorem backVisitFamily_fusion_amplitude (B : T.Braiding) {s u a b : M} {i o : Leg}
    (w : Walk (o, true) (i, true)) (t : FusionVertex.Tree T s (i, true) u a b)
    (t' : FusionVertex.Tree T s (o, true) u a b) :
    star (w.phase B (T.dual s)) •
      ((fusionExitVec .root t' ≫ exitObj T (T.dual s) o .root ◁ fusionEntryVec .root t ≫
          (α_ _ _ _).inv) ≫
        (exitObj T (T.dual s) o .root ⊗ entryObj T (T.dual s) i .root) ◁
          splitting (FusionVertex.place T s t).1.2.2.2 ≫
        (backVisitFamily B (T.dual s) w).app (simpleObj T (FusionVertex.place T s t).1.1)
          (simpleObj T (FusionVertex.place T s t).1.2.1) ≫
        (((α_ _ _ _).hom ≫ exitObj T (T.dual s) o .fst ◁ adjointHom (fusionEntryVec .fst t) ≫
            adjointHom (fusionExitVec .fst t')) ⊗ₘ
          ((α_ _ _ _).hom ≫ exitObj T (T.dual s) o .snd ◁ adjointHom (fusionEntryVec .snd t) ≫
            adjointHom (fusionExitVec .snd t'))) ≫
        adjointHom (splitting (FusionVertex.place T s t').1.2.2.2)) =
      (fusionEntryWeight t *
        star ((FusionVertex.bendTree (T.cupRev s) (o, true) u a b *
          w.coeff B (T.dual s) u a b *
            (FusionVertex.bendTree (T.cupRev s) (i, true) u a b)ᴴ) t' t) *
        fusionExitWeight t') •
          𝟙 (simpleObj T (FusionVertex.place T s t').1.2.2.1) := by
  let S := T.dual s
  let F : (simpleObj T u ⟶ insWord (simpleObj T S) [simpleObj T a, simpleObj T b] (gap (o, true))) →
      (simpleObj T (FusionVertex.place T s t').1.2.2.1 ⟶
        simpleObj T (FusionVertex.place T s t').1.2.2.1) := fun z =>
    fusionExitVec .root t' ≫ exitObj T S o .root ◁ z ≫ leave S o (simpleObj T a) (simpleObj T b) ≫
      (adjointHom (fusionExitVec .fst t') ⊗ₘ adjointHom (fusionExitVec .snd t')) ≫
        adjointHom (splitting (FusionVertex.place T s t').1.2.2.2)
  have hlin : ∀ (k : ℂ) z, F (k • z) = k • F z := fun k z => by
    simp only [F, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  have hsum : ∀ (ι : Type u) [Fintype ι] (z : ι → _), F (∑ k, z k) = ∑ k, F (z k) :=
    fun ι _ z => by simp only [F, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  have hF : ∀ τ, star (bendPhase T s) • F (vec τ) = (fusionExitWeight t' *
      star (FusionVertex.bendTree (T.cupRev s) (o, true) u a b t' τ)) • 𝟙 _ :=
    fun τ => fusionExitVec_comp_leave τ t'
  let E := fusionEntryVec .root t ≫ entryObj T S i .root ◁
      splitting (FusionVertex.place T s t).1.2.2.2 ≫
    enter S i (simpleObj T (FusionVertex.place T s t).1.1)
      (simpleObj T (FusionVertex.place T s t).1.2.1) ≫
    insMap (simpleObj T S) (adjointHom (fusionEntryVec .fst t))
      (adjointHom (fusionEntryVec .snd t)) (gap (i, true))
  have hE : E = (star (bendPhase T s) * fusionEntryWeight t) • ∑ τ : Tree T S (i, true) u a b,
      FusionVertex.bendTree (T.cupRev s) (i, true) u a b t τ • vec τ := by
    rw [mul_smul, ← fusionEntryVec_comp_enter t, smul_smul, mul_comm, bendPhase_mul_star,
      one_smul]
  refine (congrArg (star (w.phase B S) • ·) (backVisitFamily_comp B S w _ _ _ _ _ _ _ _)).trans ?_
  change star (w.phase B S) • F (E ≫ (walkHom B (simpleObj T S) (simpleObj T a) (simpleObj T b)
    w).inv) = _
  rw [hE, Linear.smul_comp, Preadditive.sum_comp, walkHom_simpleObj]
  simp only [Linear.smul_comp, vec_comp_inv, hlin, hsum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hone : w.phase B S * star (w.phase B S) = 1 := w.phase_mul_star B S
  refine (Finset.sum_congr rfl fun τ' _ => Finset.sum_congr rfl fun τ _ =>
    show _ = (fusionEntryWeight t * star (w.coeff B S u a b τ' τ) *
      FusionVertex.bendTree (T.cupRev s) (i, true) u a b t τ) •
        (star (bendPhase T s) • F (vec τ')) by
      rw [smul_smul]
      congr 1
      linear_combination (star (bendPhase T s) * fusionEntryWeight t *
        FusionVertex.bendTree (T.cupRev s) (i, true) u a b t τ *
          star (w.coeff B S u a b τ' τ)) * hone).trans ?_
  simp only [hF, smul_smul, ← Finset.sum_smul]
  congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun τ' _ => ?_
  ring

end LatticeConjectures.Modular
