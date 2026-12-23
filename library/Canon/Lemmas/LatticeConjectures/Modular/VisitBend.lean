/-
The amplitude of one visit in the junctions of its edges.
-/
import Canon.Lemmas.LatticeConjectures.Modular.VisitMap

/-!
# The amplitude of a visit

A junction of a string on an edge is a splitting of one label of the edge into the string and the
other one.  Where the string runs against the branching it is bent into a morphism out of the new
label of the edge, of norm one.  In these junctions the family of a visit has as amplitude the
matrix of its walk, times `√(d_new / d_old)` for an entry across a leg and `√(d_old / d_new)` for
an exit across the root, the two weights of an edge that runs against the curve.

## Main definitions

* `LatticeConjectures.Modular.entryVec`, `LatticeConjectures.Modular.exitVec`: the junctions.

## Main results

* `LatticeConjectures.Modular.visitFamily_amplitude`
-/

open CategoryTheory MonoidalCategory BraidSlide FusionTheory FusionTheory.SplittingVertex

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The junction `j` bent into a splitting of `g` into the dual string and `h`. -/
noncomputable abbrev bentVec {s g h : M} (j : T.V s g h) :
    simpleObj T g ⟶ simpleObj T (T.dual s) ⊗ simpleObj T h :=
  stepVec (p := (s, false)) j

/-- A created pair and the adjoint of a bent junction make the junction. -/
theorem createPair_comp_adjointHom_bentVec {s g h : M} (j : T.V s g h) :
    createPair s (simpleObj T h) ≫ simpleObj T s ◁ adjointHom (bentVec j) =
      (√(T.qdim g / T.qdim h) : ℂ) • splitting j := by
  rw [bentVec, stepVec, adjointHom_smul, adjointHom_comp, adjointHom_comp, adjointHom_comp,
    adjointHom_whiskerLeft, adjointHom_whiskerRight, adjointHom_adjointHom,
    adjointHom_adjointHom, adjointHom_leftUnitor_inv, isUnitaryIso_associator,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  simp only [createPair, cupInsert, Category.assoc]
  have h := snake_slide (labelCoevaluation s) (labelEvaluation s)
    (label_evaluation_coevaluation s) (splitting j) (𝟙 _)
  simp only [Category.comp_id] at h
  exact h

/-- A bent junction and the string of a junction annihilate. -/
theorem bentVec_comp_evaluation {s g h : M} (i j : T.V s g h) :
    bentVec i ≫ simpleObj T (T.dual s) ◁ splitting j ≫ (α_ _ _ _).inv ≫
        labelEvaluation s ▷ simpleObj T g ≫ (λ_ (simpleObj T g)).hom =
      (if i = j then (√(T.qdim h / T.qdim g) : ℂ) else 0) • 𝟙 (simpleObj T g) := by
  have hg := T.qdim_pos g
  have hh := T.qdim_pos h
  have hne : (√(T.qdim g / T.qdim h) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
  have e : adjointHom (bentVec j) = (√(T.qdim g / T.qdim h) : ℂ) •
      (simpleObj T (T.dual s) ◁ splitting j ≫ (α_ _ _ _).inv ≫
        labelEvaluation s ▷ simpleObj T g ≫ (λ_ (simpleObj T g)).hom) := by
    rw [bentVec, stepVec, adjointHom_smul, adjointHom_comp, adjointHom_comp, adjointHom_comp,
      adjointHom_whiskerLeft, adjointHom_whiskerRight, adjointHom_adjointHom,
      adjointHom_adjointHom, adjointHom_leftUnitor_inv, isUnitaryIso_associator,
      Complex.star_def, Complex.conj_ofReal]
    simp only [Category.assoc]
  have h' := stepVec_entry_comp_adjointHom (T := T) s g h i j
  erw [e, Linear.comp_smul] at h'
  rw [← inv_smul_smul₀ hne (bentVec i ≫ _)]
  erw [h']
  rw [smul_smul, mul_ite, mul_one, mul_zero, ← Complex.ofReal_inv, ← Real.sqrt_inv, inv_div]

/-- The label of a leg among three labels. -/
@[reducible] def legLabel : Leg → M → M → M → M
  | .root, u, _, _ => u
  | .fst, _, a, _ => a
  | .snd, _, _, b => b

/-- The label of a leg in a state. -/
abbrev stateLeg (l : Leg) (x : Σ a b c, T.V a b c) : M := legLabel l x.2.2.1 x.1 x.2.1

/-- The junctions on the edges of the legs at the entry across the leg `i`: from the new label to
the bundle and the old one. -/
noncomputable def entryVec {s : M} : ∀ {i : Leg} {u a b : M} (l : Leg)
    (t : Tree T s (i, true) u a b),
    simpleObj T (legLabel l u a b) ⟶ entryObj T s i l ⊗ simpleObj T (stateLeg l (t.state T))
  | .root, _, _, _, .root, t => splitting t.2.1
  | .root, _, _, _, .fst, _ => (λ_ _).inv
  | .root, _, _, _, .snd, _ => (λ_ _).inv
  | .fst, _, _, _, .root, _ => (λ_ _).inv
  | .fst, _, _, _, .fst, t => bentVec t.2.1
  | .fst, _, _, _, .snd, _ => (λ_ _).inv
  | .snd, _, _, _, .root, _ => (λ_ _).inv
  | .snd, _, _, _, .fst, _ => (λ_ _).inv
  | .snd, _, _, _, .snd, t => bentVec t.2.1

/-- The junctions on the edges of the legs at the exit across the leg `o`. -/
noncomputable def exitVec {s : M} : ∀ {o : Leg} {u a b : M} (l : Leg)
    (t : Tree T s (o, true) u a b),
    simpleObj T (stateLeg l (t.state T)) ⟶ exitObj T s o l ⊗ simpleObj T (legLabel l u a b)
  | .root, _, _, _, .root, t => bentVec t.2.1
  | .root, _, _, _, .fst, _ => (λ_ _).inv
  | .root, _, _, _, .snd, _ => (λ_ _).inv
  | .fst, _, _, _, .root, _ => (λ_ _).inv
  | .fst, _, _, _, .fst, t => splitting t.2.1
  | .fst, _, _, _, .snd, _ => (λ_ _).inv
  | .snd, _, _, _, .root, _ => (λ_ _).inv
  | .snd, _, _, _, .fst, _ => (λ_ _).inv
  | .snd, _, _, _, .snd, t => splitting t.2.1

/-- The weight of an entry: across a leg the string runs against the branching. -/
noncomputable def entryWeight {s : M} : ∀ {i : Leg} {u a b : M}, Tree T s (i, true) u a b → ℂ
  | .root, _, _, _, _ => 1
  | .fst, _, a, _, t => (√(T.qdim a / T.qdim t.1) : ℂ)
  | .snd, _, _, b, t => (√(T.qdim b / T.qdim t.1) : ℂ)

/-- The weight of an exit: across the root the string runs against the branching. -/
noncomputable def exitWeight {s : M} : ∀ {o : Leg} {u a b : M}, Tree T s (o, true) u a b → ℂ
  | .root, u, _, _, t => (√(T.qdim u / T.qdim t.1) : ℂ)
  | .fst, _, _, _, _ => 1
  | .snd, _, _, _, _ => 1

/-- A string that enters is the morphism of its state and junction, with the weight of the
entry. -/
theorem entryVec_comp_enter {s : M} : ∀ {i : Leg} {u a b : M} (t : Tree T s (i, true) u a b),
    entryVec .root t ≫ entryObj T s i .root ◁ splitting (t.state T).2.2.2 ≫
        enter s i (simpleObj T (t.state T).1) (simpleObj T (t.state T).2.1) ≫
        insMap (simpleObj T s) (adjointHom (entryVec .fst t)) (adjointHom (entryVec .snd t))
          (gap (i, true)) =
      entryWeight t • vec t
  | .root, u, a, b, ⟨d, j, i⟩ => by
    change splitting j ≫ simpleObj T s ◁ splitting i ≫
        simpleObj T s ◁ ((λ_ (simpleObj T a)).inv ⊗ₘ
          ((λ_ (simpleObj T b)).inv ≫ (ρ_ (𝟙_ T.Obj ⊗ simpleObj T b)).inv)) ≫
        simpleObj T s ◁ (adjointHom (λ_ (simpleObj T a)).inv ⊗ₘ
          adjointHom (λ_ (simpleObj T b)).inv ▷ 𝟙_ T.Obj) =
      (1 : ℂ) • (splitting j ≫ simpleObj T s ◁ splitting i ≫
        simpleObj T s ◁ simpleObj T a ◁ (ρ_ (simpleObj T b)).inv)
    rw [adjointHom_leftUnitor_inv, adjointHom_leftUnitor_inv, one_smul]
    congr 2
    simp only [tensorHom_def]
    monoidal
  | .fst, u, a, b, ⟨d, j, i⟩ => by
    change (λ_ (simpleObj T u)).inv ≫ 𝟙_ T.Obj ◁ splitting i ≫
        ((λ_ (simpleObj T d ⊗ simpleObj T b)).hom ≫
          createPair s (simpleObj T d) ▷ simpleObj T b ≫ (α_ _ _ _).hom ≫
          simpleObj T s ◁ ((simpleObj T (T.dual s) ⊗ simpleObj T d) ◁
            ((λ_ (simpleObj T b)).inv ≫ (ρ_ (𝟙_ T.Obj ⊗ simpleObj T b)).inv))) ≫
        simpleObj T s ◁ (adjointHom (bentVec j) ⊗ₘ
          adjointHom (λ_ (simpleObj T b)).inv ▷ 𝟙_ T.Obj) =
      (√(T.qdim a / T.qdim d) : ℂ) • (splitting i ≫ splitting j ▷ simpleObj T b ≫
        (α_ _ _ _).hom ≫ simpleObj T s ◁ simpleObj T a ◁ (ρ_ (simpleObj T b)).inv)
    rw [adjointHom_leftUnitor_inv, Category.assoc, leftUnitor_naturality_assoc,
      Iso.inv_hom_id_assoc]
    calc _ = splitting i ≫ (createPair s (simpleObj T d) ≫
          simpleObj T s ◁ adjointHom (bentVec j)) ▷ simpleObj T b ≫
          (α_ _ _ _).hom ≫ simpleObj T s ◁ simpleObj T a ◁ (ρ_ (simpleObj T b)).inv := by
            simp only [tensorHom_def]
            monoidal
      _ = _ := by
        rw [createPair_comp_adjointHom_bentVec, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
          Linear.comp_smul]
  | .snd, u, a, b, ⟨d, j, i⟩ => by
    change (λ_ (simpleObj T u)).inv ≫ 𝟙_ T.Obj ◁ splitting i ≫
        ((λ_ (simpleObj T a ⊗ simpleObj T d)).hom ≫
          ((λ_ (simpleObj T a)).inv ⊗ₘ (createPair s (simpleObj T d) ≫
            simpleObj T s ◁ (ρ_ (simpleObj T (T.dual s) ⊗ simpleObj T d)).inv))) ≫
        (adjointHom (λ_ (simpleObj T a)).inv ⊗ₘ
          simpleObj T s ◁ adjointHom (bentVec j) ▷ 𝟙_ T.Obj) =
      (√(T.qdim b / T.qdim d) : ℂ) • (splitting i ≫ simpleObj T a ◁ splitting j ≫
        simpleObj T a ◁ simpleObj T s ◁ (ρ_ (simpleObj T b)).inv)
    rw [adjointHom_leftUnitor_inv, Category.assoc, leftUnitor_naturality_assoc,
      Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom, Category.assoc]
    calc _ = splitting i ≫ simpleObj T a ◁ (createPair s (simpleObj T d) ≫
          simpleObj T s ◁ adjointHom (bentVec j)) ≫
          simpleObj T a ◁ simpleObj T s ◁ (ρ_ (simpleObj T b)).inv := by monoidal
      _ = _ := by
        rw [createPair_comp_adjointHom_bentVec, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
          Linear.comp_smul]

/-- A string that leaves picks out its state and junction, with the weight of the exit. -/
theorem exitVec_comp_leave {s : M} : ∀ {o : Leg} {u a b : M} (t t' : Tree T s (o, true) u a b),
    exitVec .root t' ≫ exitObj T s o .root ◁ vec t ≫ leave s o (simpleObj T a) (simpleObj T b) ≫
        (adjointHom (exitVec .fst t') ⊗ₘ adjointHom (exitVec .snd t')) ≫
        adjointHom (splitting (t'.state T).2.2.2) =
      (if t = t' then exitWeight t' else 0) • 𝟙 (simpleObj T (t'.state T).2.2.1)
  | .fst, u, a, b, t, ⟨d, j, i⟩ => by
    have key : (α_ (simpleObj T s) (simpleObj T a) (simpleObj T b ⊗ 𝟙_ T.Obj)).inv ≫
        (simpleObj T s ⊗ simpleObj T a) ◁ ((ρ_ (simpleObj T b)).hom ≫ (λ_ _).inv) ≫
        (adjointHom (splitting j) ⊗ₘ (λ_ (simpleObj T b)).hom) ≫ adjointHom (splitting i) =
        adjointHom (vec (P := (.fst, true)) (⟨d, j, i⟩ : Tree T s (.fst, true) u a b)) := by
      change _ = adjointHom (splitting i ≫ splitting j ▷ simpleObj T b ≫
        ((α_ _ _ _).hom ≫ simpleObj T s ◁ simpleObj T a ◁ (ρ_ (simpleObj T b)).inv))
      rw [adjointHom_comp, adjointHom_comp, adjointHom_comp, adjointHom_whiskerRight,
        adjointHom_whiskerLeft, adjointHom_whiskerLeft, adjointHom_rightUnitor_inv,
        show adjointHom (α_ (simpleObj T s) (simpleObj T a) (simpleObj T b)).hom = _ from
          isUnitaryIso_associator _ _ _, tensorHom_def']
      monoidal
    have main : ∀ v : simpleObj T u ⟶ simpleObj T s ⊗ (simpleObj T a ⊗ (simpleObj T b ⊗ 𝟙_ T.Obj)),
        (λ_ (simpleObj T u)).inv ≫ 𝟙_ T.Obj ◁ v ≫
          ((λ_ _).hom ≫ (α_ _ _ _).inv ≫ (simpleObj T s ⊗ simpleObj T a) ◁
            ((ρ_ (simpleObj T b)).hom ≫ (λ_ (simpleObj T b)).inv)) ≫
          (adjointHom (splitting j) ⊗ₘ adjointHom (λ_ (simpleObj T b)).inv) ≫
          adjointHom (splitting i) =
        v ≫ adjointHom (vec (P := (.fst, true)) (⟨d, j, i⟩ : Tree T s (.fst, true) u a b)) := by
      intro v
      simp only [adjointHom_leftUnitor_inv, Category.assoc]
      rw [leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
      erw [key]
      rfl
    exact (main (vec t)).trans (vec_comp_adjointHom t _)
  | .snd, u, a, b, t, ⟨d, j, i⟩ => by
    have key : ((λ_ (simpleObj T a)).inv ⊗ₘ simpleObj T s ◁ (ρ_ (simpleObj T b)).hom) ≫
        ((λ_ (simpleObj T a)).hom ⊗ₘ adjointHom (splitting j)) ≫ adjointHom (splitting i) =
        adjointHom (vec (P := (.snd, true)) (⟨d, j, i⟩ : Tree T s (.snd, true) u a b)) := by
      change _ = adjointHom (splitting i ≫ simpleObj T a ◁ splitting j ≫
        simpleObj T a ◁ simpleObj T s ◁ (ρ_ (simpleObj T b)).inv)
      rw [adjointHom_comp, adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerLeft,
        adjointHom_whiskerLeft, adjointHom_rightUnitor_inv, tensorHom_comp_tensorHom_assoc,
        Iso.inv_hom_id, id_tensorHom, whiskerLeft_comp]
    have main : ∀ v : simpleObj T u ⟶ simpleObj T a ⊗ (simpleObj T s ⊗ (simpleObj T b ⊗ 𝟙_ T.Obj)),
        (λ_ (simpleObj T u)).inv ≫ 𝟙_ T.Obj ◁ v ≫
          ((λ_ _).hom ≫ ((λ_ (simpleObj T a)).inv ⊗ₘ
            simpleObj T s ◁ (ρ_ (simpleObj T b)).hom)) ≫
          (adjointHom (λ_ (simpleObj T a)).inv ⊗ₘ adjointHom (splitting j)) ≫
          adjointHom (splitting i) =
        v ≫ adjointHom (vec (P := (.snd, true)) (⟨d, j, i⟩ : Tree T s (.snd, true) u a b)) := by
      intro v
      simp only [adjointHom_leftUnitor_inv, Category.assoc]
      rw [leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
      erw [key]
      rfl
    exact (main (vec t)).trans (vec_comp_adjointHom t _)
  | .root, u, a, b, ⟨d', j', i'⟩, ⟨d, j, i⟩ => by
    change bentVec j ≫ simpleObj T (T.dual s) ◁ (splitting j' ≫ simpleObj T s ◁ splitting i' ≫
          simpleObj T s ◁ simpleObj T a ◁ (ρ_ (simpleObj T b)).inv) ≫
        ((α_ _ _ _).inv ≫ labelEvaluation s ▷ (simpleObj T a ⊗ (simpleObj T b ⊗ 𝟙_ T.Obj)) ≫
          (λ_ _).hom ≫ ((λ_ (simpleObj T a)).inv ⊗ₘ
            ((ρ_ (simpleObj T b)).hom ≫ (λ_ (simpleObj T b)).inv))) ≫
        (adjointHom (λ_ (simpleObj T a)).inv ⊗ₘ adjointHom (λ_ (simpleObj T b)).inv) ≫
        adjointHom (splitting i) =
      (if (⟨d', j', i'⟩ : Tree T s (.root, true) u a b) = ⟨d, j, i⟩ then
        (√(T.qdim u / T.qdim d) : ℂ) else 0) • 𝟙 (simpleObj T d)
    have h : bentVec j ≫ simpleObj T (T.dual s) ◁ splitting j' ≫ (α_ _ _ _).inv ≫
        labelEvaluation s ▷ simpleObj T d' ≫ (λ_ (simpleObj T d')).hom ≫
        splitting i' ≫ adjointHom (splitting i) =
        (if (⟨d', j', i'⟩ : Tree T s (.root, true) u a b) = ⟨d, j, i⟩ then
          (√(T.qdim u / T.qdim d) : ℂ) else 0) • 𝟙 (simpleObj T d) := by
      by_cases e : (⟨d', j', i'⟩ : Tree T s (.root, true) u a b) = ⟨d, j, i⟩
      · cases e
        refine Eq.trans ?_ (congrArg (· • _) (if_pos rfl).symm)
        rw [reassoc_of% bentVec_comp_evaluation, Linear.smul_comp, Category.id_comp,
          FusionTheory.splitting_comp_adjointHom, smul_smul, if_pos rfl, if_pos rfl, mul_one]
      refine Eq.trans ?_ (congrArg (· • _) (if_neg e).symm)
      rw [zero_smul]
      by_cases hd : d' = d
      · subst hd
        rw [reassoc_of% bentVec_comp_evaluation j j', Linear.smul_comp, Category.id_comp,
          FusionTheory.splitting_comp_adjointHom, smul_smul]
        by_cases hj : j = j'
        · subst hj
          by_cases hi : i' = i
          · exact absurd (by rw [hi]) e
          · rw [if_neg hi, mul_zero, zero_smul]
        · rw [if_neg hj, zero_mul, zero_smul]
      · have h0 := hom_simpleObj_eq_zero (Ne.symm hd) (bentVec j ≫
          (simpleObj T (T.dual s) ◁ splitting j' ≫ (α_ _ _ _).inv ≫
            labelEvaluation s ▷ simpleObj T d' ≫ (λ_ (simpleObj T d')).hom))
        calc _ = (bentVec j ≫ (simpleObj T (T.dual s) ◁ splitting j' ≫ (α_ _ _ _).inv ≫
            labelEvaluation s ▷ simpleObj T d' ≫ (λ_ (simpleObj T d')).hom)) ≫
            splitting i' ≫ adjointHom (splitting i) := by simp only [Category.assoc]
          _ = 0 := by rw [h0, Limits.zero_comp]
    rw [← h, adjointHom_leftUnitor_inv, adjointHom_leftUnitor_inv]
    simp only [whiskerLeft_comp, Category.assoc]
    congr 2
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc, leftUnitor_naturality_assoc]
    simp only [tensorHom_def]
    monoidal

/-- The family of a visit between morphisms on its edges: the entry is pushed through the walk,
then the exit follows. -/
theorem visitFamily_comp (B : T.Braiding) (s : M) {i o : Leg} (w : Walk (i, true) (o, true))
    {U₂ U₁ U₀ A₀ X₀ A₁ X₁ A₂ X₂ W : T.Obj} (eo : U₂ ⟶ exitObj T s o .root ⊗ U₁)
    (ei : U₁ ⟶ entryObj T s i .root ⊗ U₀) (p : U₀ ⟶ A₀ ⊗ X₀)
    (f : entryObj T s i .fst ⊗ A₀ ⟶ A₁) (g : entryObj T s i .snd ⊗ X₀ ⟶ X₁)
    (f' : exitObj T s o .fst ⊗ A₁ ⟶ A₂) (g' : exitObj T s o .snd ⊗ X₁ ⟶ X₂) (q : A₂ ⊗ X₂ ⟶ W) :
    (eo ≫ exitObj T s o .root ◁ ei ≫ (α_ _ _ _).inv) ≫
        (exitObj T s o .root ⊗ entryObj T s i .root) ◁ p ≫ (visitFamily B s w).app A₀ X₀ ≫
        (((α_ _ _ _).hom ≫ exitObj T s o .fst ◁ f ≫ f') ⊗ₘ
          ((α_ _ _ _).hom ≫ exitObj T s o .snd ◁ g ≫ g')) ≫ q =
      eo ≫ exitObj T s o .root ◁
          ((ei ≫ entryObj T s i .root ◁ p ≫ enter s i A₀ X₀ ≫
            insMap (simpleObj T s) f g (gap (i, true))) ≫
            (walkHom B (simpleObj T s) A₁ X₁ w).hom) ≫
        leave s o A₁ X₁ ≫ (f' ⊗ₘ g') ≫ q := by
  simp only [visitFamily, Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_assoc]
  rw [associator_naturality_right_assoc, Iso.inv_hom_id_assoc, ← tensorHom_comp_tensorHom_assoc,
    ← reassoc_of% leave_naturality]
  simp only [← whiskerLeft_comp_assoc, Category.assoc]
  rw [walkHom_naturality]

/-- The amplitude of the family of a visit in the junctions of the edges: the matrix of the walk
times the weights of the two ends. -/
theorem visitFamily_amplitude (B : T.Braiding) {s u a b : M} {i o : Leg}
    (w : Walk (i, true) (o, true)) (t : Tree T s (i, true) u a b)
    (t' : Tree T s (o, true) u a b) :
    w.phase B s •
      ((exitVec .root t' ≫ exitObj T s o .root ◁ entryVec .root t ≫ (α_ _ _ _).inv) ≫
        (exitObj T s o .root ⊗ entryObj T s i .root) ◁ splitting (t.state T).2.2.2 ≫
        (visitFamily B s w).app (simpleObj T (t.state T).1) (simpleObj T (t.state T).2.1) ≫
        (((α_ _ _ _).hom ≫ exitObj T s o .fst ◁ adjointHom (entryVec .fst t) ≫
            adjointHom (exitVec .fst t')) ⊗ₘ
          ((α_ _ _ _).hom ≫ exitObj T s o .snd ◁ adjointHom (entryVec .snd t) ≫
            adjointHom (exitVec .snd t'))) ≫
        adjointHom (splitting (t'.state T).2.2.2)) =
      (entryWeight t * w.coeff B s u a b t t' * exitWeight t') •
        𝟙 (simpleObj T (t'.state T).2.2.1) := by
  have h := visitFamily_comp B s w (exitVec .root t') (entryVec .root t)
    (splitting (t.state T).2.2.2) (adjointHom (entryVec .fst t)) (adjointHom (entryVec .snd t))
    (adjointHom (exitVec .fst t')) (adjointHom (exitVec .snd t'))
    (adjointHom (splitting (t'.state T).2.2.2))
  let F : (simpleObj T u ⟶ insWord (simpleObj T s) [simpleObj T a, simpleObj T b] (gap (o, true))) →
      (simpleObj T (t'.state T).2.2.1 ⟶ simpleObj T (t'.state T).2.2.1) := fun z =>
    exitVec .root t' ≫ exitObj T s o .root ◁ z ≫ leave s o (simpleObj T a) (simpleObj T b) ≫
      (adjointHom (exitVec .fst t') ⊗ₘ adjointHom (exitVec .snd t')) ≫
        adjointHom (splitting (t'.state T).2.2.2)
  have hlin : ∀ (k : ℂ) z, F (k • z) = k • F z := fun k z => by
    simp only [F, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  have hsum : ∀ (z : Tree T s (o, true) u a b → _), F (∑ t'', z t'') = ∑ t'', F (z t'') :=
      fun z => by
    simp only [F, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine (congrArg (w.phase B s • ·) (h.trans (congrArg (fun z => F (z ≫
    (walkHom B (simpleObj T s) (simpleObj T a) (simpleObj T b) w).hom))
      (entryVec_comp_enter t)))).trans ?_
  rw [Linear.smul_comp, hlin, smul_comm, walkHom_simpleObj, ← hlin (w.phase B s),
    w.phase_smul_vec_comp B t, hsum, Finset.smul_sum]
  simp only [hlin]
  rw [Finset.sum_eq_single t']
  · refine (congrArg (fun z => _ • _ • z) (exitVec_comp_leave t' t')).trans ?_
    rw [if_pos rfl, smul_smul, smul_smul, mul_assoc]
  · intro t'' _ ht
    refine (congrArg (fun z => _ • _ • z) (exitVec_comp_leave t'' t')).trans ?_
    rw [if_neg ht, zero_smul, smul_zero, smul_zero]
  · simp

end LatticeConjectures.Modular
