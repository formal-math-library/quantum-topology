/-
A string end at a splitting vertex.
-/
import Canon.Lemmas.CategoryTheory.BraidSlidePair
import Canon.Lemmas.FusionTheory.Adjoint

/-!
# A string end at a splitting vertex

A splitting vertex has the root below and two legs above, the first on the left and the second on
the right. The word of the legs has three gaps, and an end with label `s` stands at one of six
positions: on a leg, on its left or right as drawn, hence in a gap. A state of the vertex and a
junction at a position, with the labels `u a b` outside the end, is a morphism from the simple
object of `u` to the word with the end in the gap (`SplittingVertex.vec`), and these morphisms
are orthonormal. In these terms the slides round the corners are rebracketings, expanded by the
F-symbols, and the swings are moves over or under one leg.

## Main definitions

* `FusionTheory.SplittingVertex.Pos`: the six positions.
* `FusionTheory.SplittingVertex.Tree`: a state and a junction at a position.
* `FusionTheory.SplittingVertex.vec`: the morphism of a state and a junction.
-/

open CategoryTheory MonoidalCategory BraidSlide

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

namespace SplittingVertex

/-- The legs of a splitting vertex. -/
inductive Leg : Type
  /-- The root, below. -/
  | root
  /-- The first leg, above on the left. -/
  | fst
  /-- The second leg, above on the right. -/
  | snd
  deriving DecidableEq

/-- The positions of an end: a leg and whether the end is on its left as drawn. -/
abbrev Pos : Type := Leg × Bool

/-- The gap of the word of the legs in which a position lies. -/
def gap : Pos → ℕ
  | (.root, true) => 0
  | (.root, false) => 2
  | (.fst, true) => 0
  | (.fst, false) => 1
  | (.snd, true) => 1
  | (.snd, false) => 2

/-- A state of the vertex and a junction of an end with label `s` at a position, with the labels
`u`, `a`, `b` of the three legs outside the end. -/
def Tree (s : M) : Pos → M → M → M → Type u
  | (.root, true), u, a, b => Σ d : M, T.V s d u × T.V a b d
  | (.root, false), u, a, b => Σ d : M, T.V d s u × T.V a b d
  | (.fst, true), u, a, b => Σ d : M, T.V s a d × T.V d b u
  | (.fst, false), u, a, b => Σ d : M, T.V a s d × T.V d b u
  | (.snd, true), u, a, b => Σ d : M, T.V s b d × T.V a d u
  | (.snd, false), u, a, b => Σ d : M, T.V b s d × T.V a d u

/-- The trees at a position with given labels outside form a finite type. -/
noncomputable instance (s : M) (P : Pos) (u a b : M) : Fintype (Tree T s P u a b) := by
  rcases P with ⟨(_ | _ | _), (_ | _)⟩ <;> (unfold Tree; infer_instance)

/-- The trees at a position with given labels outside have decidable equality. -/
noncomputable instance (s : M) (P : Pos) (u a b : M) : DecidableEq (Tree T s P u a b) := by
  rcases P with ⟨(_ | _ | _), (_ | _)⟩ <;> (unfold Tree; infer_instance)

/-- The state of the vertex in a tree. -/
def Tree.state {s : M} : {P : Pos} → {u a b : M} → Tree T s P u a b → Σ a b c, T.V a b c
  | (.root, true), _, a, b, t => ⟨a, b, t.1, t.2.2⟩
  | (.root, false), _, a, b, t => ⟨a, b, t.1, t.2.2⟩
  | (.fst, true), u, _, b, t => ⟨t.1, b, u, t.2.2⟩
  | (.fst, false), u, _, b, t => ⟨t.1, b, u, t.2.2⟩
  | (.snd, true), u, a, _, t => ⟨a, t.1, u, t.2.2⟩
  | (.snd, false), u, a, _, t => ⟨a, t.1, u, t.2.2⟩

/-- The junction in a tree. -/
def Tree.junction {s : M} : {P : Pos} → {u a b : M} → Tree T s P u a b → Σ a b c, T.V a b c
  | (.root, true), u, _, _, t => ⟨s, t.1, u, t.2.1⟩
  | (.root, false), u, _, _, t => ⟨t.1, s, u, t.2.1⟩
  | (.fst, true), _, a, _, t => ⟨s, a, t.1, t.2.1⟩
  | (.fst, false), _, a, _, t => ⟨a, s, t.1, t.2.1⟩
  | (.snd, true), _, _, b, t => ⟨s, b, t.1, t.2.1⟩
  | (.snd, false), _, _, b, t => ⟨b, s, t.1, t.2.1⟩

/-- The word of the legs with the end in a gap. -/
noncomputable abbrev posWord (S : T.Obj) (a b : M) (g : ℕ) : T.Obj :=
  insWord S [simpleObj T a, simpleObj T b] g

/-- The end in a word of one object after it, as the product. -/
noncomputable abbrev unitEnd (S : T.Obj) : S ≅ S ⊗ 𝟙_ T.Obj := (ρ_ S).symm

variable {T}

/-- The isomorphism that carries a tree at a position into the word, beside the splittings. -/
noncomputable def vecIso (s a b : M) : (P : Pos) →
    (match P with
      | (.root, true) => simpleObj T s ⊗ (simpleObj T a ⊗ simpleObj T b)
      | (.root, false) => (simpleObj T a ⊗ simpleObj T b) ⊗ simpleObj T s
      | (.fst, true) => (simpleObj T s ⊗ simpleObj T a) ⊗ simpleObj T b
      | (.fst, false) => (simpleObj T a ⊗ simpleObj T s) ⊗ simpleObj T b
      | (.snd, true) => simpleObj T a ⊗ (simpleObj T s ⊗ simpleObj T b)
      | (.snd, false) => simpleObj T a ⊗ (simpleObj T b ⊗ simpleObj T s)) ≅
      posWord T (simpleObj T s) a b (gap P)
  | (.root, true) => whiskerLeftIso _ (whiskerLeftIso _ (unitEnd T _))
  | (.root, false) => α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (unitEnd T _))
  | (.fst, true) => α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (unitEnd T _))
  | (.fst, false) => α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (unitEnd T _))
  | (.snd, true) => whiskerLeftIso _ (whiskerLeftIso _ (unitEnd T _))
  | (.snd, false) => whiskerLeftIso _ (whiskerLeftIso _ (unitEnd T _))

/-- The morphism of a state and a junction. -/
noncomputable def vec {s : M} : {P : Pos} → {u a b : M} → Tree T s P u a b →
    (simpleObj T u ⟶ posWord T (simpleObj T s) a b (gap P))
  | (.root, true), _, a, b, t =>
    splitting t.2.1 ≫ simpleObj T s ◁ splitting t.2.2 ≫ (vecIso s a b (.root, true)).hom
  | (.root, false), _, a, b, t =>
    splitting t.2.1 ≫ splitting t.2.2 ▷ simpleObj T s ≫ (vecIso s a b (.root, false)).hom
  | (.fst, true), _, a, b, t =>
    splitting t.2.2 ≫ splitting t.2.1 ▷ simpleObj T b ≫ (vecIso s a b (.fst, true)).hom
  | (.fst, false), _, a, b, t =>
    splitting t.2.2 ≫ splitting t.2.1 ▷ simpleObj T b ≫ (vecIso s a b (.fst, false)).hom
  | (.snd, true), _, a, b, t =>
    splitting t.2.2 ≫ simpleObj T a ◁ splitting t.2.1 ≫ (vecIso s a b (.snd, true)).hom
  | (.snd, false), _, a, b, t =>
    splitting t.2.2 ≫ simpleObj T a ◁ splitting t.2.1 ≫ (vecIso s a b (.snd, false)).hom

/-- The isomorphism carrying trees into the word is unitary. -/
theorem isUnitaryIso_vecIso (s a b : M) (P : Pos) : IsUnitaryIso (vecIso (T := T) s a b P) := by
  have h : ∀ X : T.Obj, IsUnitaryIso (unitEnd T X) := fun X =>
    (isUnitaryIso_isoOfEquiv (rightUnitEquiv X)).symm
  rcases P with ⟨(_ | _ | _), (_ | _)⟩ <;>
    first
    | exact (isUnitaryIso_associator _ _ _).trans (((h _).whiskerLeft _).whiskerLeft _)
    | exact ((h _).whiskerLeft _).whiskerLeft _

/-- Composites of a splitting with a splitting on the left factor are orthonormal. -/
theorem orthonormal_whiskerRight {u a b s : M} {W : T.Obj}
    (e : (simpleObj T a ⊗ simpleObj T s) ⊗ simpleObj T b ≅ W) (he : IsUnitaryIso e) {d d' : M}
    (i : T.V d b u) (j : T.V a s d) (i' : T.V d' b u) (j' : T.V a s d') :
    (splitting i ≫ splitting j ▷ simpleObj T b ≫ e.hom) ≫
        adjointHom (splitting i' ≫ splitting j' ▷ simpleObj T b ≫ e.hom) =
      (if (⟨d, j, i⟩ : Σ d, T.V a s d × T.V d b u) = ⟨d', j', i'⟩ then (1 : ℂ) else 0) •
        𝟙 (simpleObj T u) := by
  simp only [adjointHom_comp, adjointHom_whiskerRight, Category.assoc]
  rw [← Category.assoc e.hom, he.hom_comp_adjoint, Category.id_comp, ← comp_whiskerRight_assoc]
  by_cases hd : d = d'
  · subst hd
    rw [splitting_comp_adjointHom, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, splitting_comp_adjointHom, smul_smul]
    by_cases hj : j = j' <;> by_cases hi : i = i' <;> simp [hi, hj]
  · rw [hom_simpleObj_eq_zero hd (splitting j ≫ adjointHom (splitting j')),
      MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero,
      if_neg fun h => hd (congrArg Sigma.fst h), zero_smul]

/-- Composites of a splitting with a splitting on the right factor are orthonormal. -/
theorem orthonormal_whiskerLeft {u a b s : M} {W : T.Obj}
    (e : simpleObj T b ⊗ (simpleObj T a ⊗ simpleObj T s) ≅ W) (he : IsUnitaryIso e) {d d' : M}
    (i : T.V b d u) (j : T.V a s d) (i' : T.V b d' u) (j' : T.V a s d') :
    (splitting i ≫ simpleObj T b ◁ splitting j ≫ e.hom) ≫
        adjointHom (splitting i' ≫ simpleObj T b ◁ splitting j' ≫ e.hom) =
      (if (⟨d, j, i⟩ : Σ d, T.V a s d × T.V b d u) = ⟨d', j', i'⟩ then (1 : ℂ) else 0) •
        𝟙 (simpleObj T u) := by
  simp only [adjointHom_comp, adjointHom_whiskerLeft, Category.assoc]
  rw [← Category.assoc e.hom, he.hom_comp_adjoint, Category.id_comp, ← whiskerLeft_comp_assoc]
  by_cases hd : d = d'
  · subst hd
    rw [splitting_comp_adjointHom, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, splitting_comp_adjointHom, smul_smul]
    by_cases hj : j = j' <;> by_cases hi : i = i' <;> simp [hi, hj]
  · rw [hom_simpleObj_eq_zero hd (splitting j ≫ adjointHom (splitting j')),
      MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero,
      if_neg fun h => hd (congrArg Sigma.fst h), zero_smul]

/-- The morphisms of the states and junctions at a position are orthonormal. -/
theorem vec_comp_adjointHom {s : M} : ∀ {P : Pos} {u a b : M} (t t' : Tree T s P u a b),
    vec t ≫ adjointHom (vec t') = (if t = t' then (1 : ℂ) else 0) • 𝟙 (simpleObj T u)
  | (.root, true), u, a, b, ⟨d, j, i⟩, ⟨d', j', i'⟩ =>
    (orthonormal_whiskerLeft _ (isUnitaryIso_vecIso s a b (.root, true)) j i j' i').trans
      (congrArg (· • _) (@if_congr _ _ _ _ (_) _ _ _ _ (by constructor <;> rintro ⟨⟩ <;> rfl) rfl rfl))
  | (.root, false), u, a, b, ⟨d, j, i⟩, ⟨d', j', i'⟩ =>
    (orthonormal_whiskerRight _ (isUnitaryIso_vecIso s a b (.root, false)) j i j' i').trans
      (congrArg (· • _) (@if_congr _ _ _ _ (_) _ _ _ _ (by constructor <;> rintro ⟨⟩ <;> rfl) rfl rfl))
  | (.fst, true), u, a, b, ⟨d, j, i⟩, ⟨d', j', i'⟩ =>
    (orthonormal_whiskerRight _ (isUnitaryIso_vecIso s a b (.fst, true)) i j i' j').trans
      (congrArg (· • _) (@if_congr _ _ _ _ (_) _ _ _ _ (by constructor <;> rintro ⟨⟩ <;> rfl) rfl rfl))
  | (.fst, false), u, a, b, ⟨d, j, i⟩, ⟨d', j', i'⟩ =>
    (orthonormal_whiskerRight _ (isUnitaryIso_vecIso s a b (.fst, false)) i j i' j').trans
      (congrArg (· • _) (@if_congr _ _ _ _ (_) _ _ _ _ (by constructor <;> rintro ⟨⟩ <;> rfl) rfl rfl))
  | (.snd, true), u, a, b, ⟨d, j, i⟩, ⟨d', j', i'⟩ =>
    (orthonormal_whiskerLeft _ (isUnitaryIso_vecIso s a b (.snd, true)) i j i' j').trans
      (congrArg (· • _) (@if_congr _ _ _ _ (_) _ _ _ _ (by constructor <;> rintro ⟨⟩ <;> rfl) rfl rfl))
  | (.snd, false), u, a, b, ⟨d, j, i⟩, ⟨d', j', i'⟩ =>
    (orthonormal_whiskerLeft _ (isUnitaryIso_vecIso s a b (.snd, false)) i j i' j').trans
      (congrArg (· • _) (@if_congr _ _ _ _ (_) _ _ _ _ (by constructor <;> rintro ⟨⟩ <;> rfl) rfl rfl))

/-- Morphisms of states and junctions at a position are linearly independent. -/
theorem eq_of_sum_smul_vec {s : M} {P : Pos} {u a b : M} {c c' : Tree T s P u a b → ℂ}
    (h : ∑ t, c t • vec t = ∑ t, c' t • vec t) : c = c' := by
  funext t
  have := congrArg (· ≫ adjointHom (vec t)) h
  simp only [Preadditive.sum_comp, Linear.smul_comp, vec_comp_adjointHom, ite_smul, one_smul,
    zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  have h2 := congrFun (congrFun (congrFun this u) (gen T u)) (gen T u)
  simpa using h2

/-- Two splittings, the second on the left factor, rebracketed: the F-symbols. -/
theorem splitting_assoc {x y z e w : M} (i : T.V x y e) (j : T.V e z w) :
    splitting j ≫ splitting i ▷ simpleObj T z ≫
        (α_ (simpleObj T x) (simpleObj T y) (simpleObj T z)).hom =
      ∑ r : Σ f, T.V x f w × T.V y z f, T.F x y z w ⟨e, i, j⟩ r •
        (splitting r.2.1 ≫ simpleObj T x ◁ splitting r.2.2) := by
  refine simpleObj_hom_ext fun k => ?_
  refine (splitting_comp_apply j _ k).trans ?_
  refine (tensorMap_id_comp_apply (splitting i) (assocIso _ _ _).hom (gen T e) (gen T z) j k).trans ?_
  refine (Finset.sum_eq_single
    (⟨(x, y), (gen T x, gen T y), i⟩ : (tensor (simpleObj T x) (simpleObj T y)).carrier e)
    (fun m _ hm => mul_eq_zero_of_left ((splitting_apply i m).trans (if_neg hm)) _)
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  refine ((congrArg (· * _) ((splitting_apply i _).trans (if_pos rfl))).trans (one_mul _)).trans ?_
  rw [← Category.comp_id (assocIso (simpleObj T x) (simpleObj T y) (simpleObj T z)).hom]
  refine (assocIso_comp_apply (X := simpleObj T x) (Y := simpleObj T y) (Z := simpleObj T z) _
    (a := x) (b := y) (c := z) (gen T x, gen T y, gen T z) ⟨e, i, j⟩ k).trans ?_
  rw [Obj.sum_apply]
  refine Eq.trans ?_ (Finset.sum_apply _ _ _).symm |>.trans (congrFun
    (Finset.sum_apply (gen T w) Finset.univ fun r : Σ f, T.V x f w × T.V y z f =>
      (T.F x y z w ⟨e, i, j⟩ r • (splitting r.2.1 ≫ simpleObj T x ◁ splitting r.2.2)) w).symm k)
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Obj.smul_apply, Matrix.smul_apply, smul_eq_mul]
  refine congrArg (_ * ·) ?_
  refine Eq.trans ?_ (splitting_comp_apply r.2.1 _ k).symm
  rw [← Category.comp_id (simpleObj T x ◁ splitting r.2.2)]
  refine Eq.trans ?_ (id_tensorMap_comp_apply (splitting r.2.2) _ (gen T x) (gen T r.1) r.2.1 k).symm
  refine Eq.symm ((Finset.sum_eq_single
    (⟨(y, z), (gen T y, gen T z), r.2.2⟩ : (tensor (simpleObj T y) (simpleObj T z)).carrier r.1)
    (fun m _ hm => mul_eq_zero_of_left ((splitting_apply r.2.2 m).trans (if_neg hm)) _)
    fun h => absurd (Finset.mem_univ _) h).trans ?_)
  exact (congrArg (· * _) ((splitting_apply r.2.2 _).trans (if_pos rfl))).trans (one_mul _)

/-- Two splittings, the second on the right factor, rebracketed: the adjoint F-symbols. -/
theorem splitting_assoc_inv {x y z f w : M} (i : T.V x f w) (j : T.V y z f) :
    splitting i ≫ simpleObj T x ◁ splitting j =
      ∑ l : Σ e, T.V x y e × T.V e z w, star (T.F x y z w l ⟨f, i, j⟩) •
        (splitting l.2.2 ≫ splitting l.2.1 ▷ simpleObj T z ≫
          (α_ (simpleObj T x) (simpleObj T y) (simpleObj T z)).hom) := by
  simp only [fun l : Σ e, T.V x y e × T.V e z w => splitting_assoc l.2.1 l.2.2, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  refine (Finset.sum_eq_single ⟨f, i, j⟩ (fun r _ hr => ?_) (by simp)).trans ?_ |>.symm
  · exact (congrArg (· • _) ((T.star_F_mul x y z w _ r).trans (if_neg hr.symm))).trans
      (zero_smul _ _)
  · exact (congrArg (· • _) ((T.star_F_mul x y z w _ _).trans (if_pos rfl))).trans (one_smul _ _)

/-- The slide round the corner from the root to the second leg. -/
theorem vec_root_right {s u a b : M} (t : Tree T s (.root, false) u a b) :
    vec t = ∑ r : Σ d, T.V a d u × T.V b s d, T.F a b s u ⟨t.1, t.2.2, t.2.1⟩ r •
      vec (P := (.snd, false)) (a := a) (⟨r.1, r.2.2, r.2.1⟩ : Tree T s (.snd, false) u a b) := by
  obtain ⟨d, j, i⟩ := t
  have h := congrArg
    (· ≫ simpleObj T a ◁ simpleObj T b ◁ (unitEnd T (simpleObj T s)).hom) (splitting_assoc i j)
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc] at h
  simp only [vec, vecIso, whiskerLeftIso_hom]
  exact h

/-- The slide round the corner from the second leg to the first. -/
theorem vec_snd_left {s u a b : M} (t : Tree T s (.snd, true) u a b) :
    vec t = ∑ l : Σ d, T.V a s d × T.V d b u, star (T.F a s b u l ⟨t.1, t.2.2, t.2.1⟩) •
      vec (P := (.fst, false)) (b := b) (⟨l.1, l.2.1, l.2.2⟩ : Tree T s (.fst, false) u a b) := by
  obtain ⟨d, j, i⟩ := t
  have h := congrArg
    (· ≫ simpleObj T a ◁ simpleObj T s ◁ (unitEnd T (simpleObj T b)).hom) (splitting_assoc_inv i j)
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc] at h
  simp only [vec, vecIso, whiskerLeftIso_hom]
  exact h

/-- The slide round the corner from the first leg to the root. -/
theorem vec_fst_left {s u a b : M} (t : Tree T s (.fst, true) u a b) :
    vec t = ∑ r : Σ d, T.V s d u × T.V a b d, T.F s a b u ⟨t.1, t.2.1, t.2.2⟩ r •
      vec (P := (.root, true)) (a := a) (b := b) (r : Tree T s (.root, true) u a b) := by
  obtain ⟨d, j, i⟩ := t
  have h := congrArg
    (· ≫ simpleObj T s ◁ simpleObj T a ◁ (unitEnd T (simpleObj T b)).hom) (splitting_assoc j i)
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc] at h
  simp only [vec, vecIso, whiskerLeftIso_hom]
  exact h

end SplittingVertex

end FusionTheory
