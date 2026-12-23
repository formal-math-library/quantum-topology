import Canon.Lemmas.BraidRep.PathBasis
import Canon.Published2.FusionTree
import Mathlib.Combinatorics.Quiver.Path.Vertices

/-!
# Fusion trees of walks on the line graph

The fusion data of `BraidRep.PathBasis` are splitting and fusion operators in the sense of
`Published2.FusionTree` for the line graph on the charges `1, …, r - 1`, and the fusion tree of a
walk is the splitting tree of the corresponding path.

* `Published2.Links.PathBasis.vertices`: the splitting and fusion operators of fusion data.
* `Published2.Links.PathBasis.exists_vertices_eq`, `Published2.Links.PathBasis.vertices_eq_iff`: all
  splitting and fusion operators are of this form, and they determine the fusion data up to the
  projections between charges that are not neighbours, which are not used.
* `Published2.Links.PathBasis.tree_eq`, `Published2.Links.PathBasis.tree_eq_zero`: the fusion tree
  of a sequence of charges is the splitting tree of the path that visits them, and zero if there is
  no such path.
* `Published2.Links.PathBasis.vec_walk`: the fusion tree of a walk is the splitting tree of its
  path; the walks correspond to the paths (`Published2.Links.PathBasis.walk_bijective`).
-/

namespace Published2.Links.PathBasis

open CategoryTheory MonoidalCategory BraidRep.PathBasis

universe v u

/-- The charges `1, …, r - 1`. -/
@[ext]
structure Charge (r : ℕ) where
  /-- The number of the charge. -/
  val : ℕ
  pos : 0 < val
  lt : val < r

variable {r : ℕ}

/-- The line graph on the charges: there is one arrow from `z` to `a` if they are neighbours. -/
instance : Quiver (Charge r) where
  Hom z a := PLift (Valid r z.1 a.1)

instance (z a : Charge r) : Subsingleton (z ⟶ a) :=
  inferInstanceAs (Subsingleton (PLift (Valid r z.1 a.1)))

/-- An arrow is determined by the charge at its end. -/
theorem star_injective (z : Charge r) : Function.Injective fun e : Quiver.Star z => e.1.1 := by
  rintro ⟨a, e⟩ ⟨b, f⟩ h
  obtain rfl : a = b := Charge.ext h
  rw [Subsingleton.elim e f]

noncomputable instance (z : Charge r) : Fintype (Quiver.Star z) :=
  Fintype.ofInjective (fun e => (⟨e.1.1, e.1.3⟩ : Fin r))
    fun _ _ h => star_injective z (congrArg Fin.val h)

/-- A sum over the arrows from `z` has at most two terms. -/
theorem sum_star {M : Type*} [AddCommMonoid M] (z : Charge r) {f : ℕ → M}
    (hf : ∀ a, ¬ Valid r z.1 a → f a = 0) :
    ∑ e : Quiver.Star z, f e.1.1 = f (z.1 - 1) + f (z.1 + 1) := by
  classical
  rw [← Finset.sum_image (s := (Finset.univ : Finset (Quiver.Star z))) (g := fun e => e.1.1)
    (star_injective z).injOn, Finset.sum_subset (s₂ := {z.1 - 1, z.1 + 1}), Finset.sum_pair (by omega)]
  · intro a ha
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 ha
    have := e.2.down.2.2.2.2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · exact fun a _ ha => hf a fun h => ha (Finset.mem_image.2
      ⟨⟨⟨a, h.2.2.1, h.2.2.2.1⟩, ⟨h⟩⟩, Finset.mem_univ _, rfl⟩)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] {W : ℕ → C} {V : C}

/-- The projection to one summand kills the other one. -/
theorem inc_comp_prj_eq_zero (D : FusionData r W V) {z a b : ℕ} (ha : Valid r z a) (hb : Valid r z b)
    (hab : a ≠ b) : D.inc z a ≫ D.prj z b = 0 := by
  have h : D.prj z a ≫ D.inc z a + D.prj z b ≫ D.inc z b = 𝟙 (V ⊗ W z) := by
    rcases ha.2.2.2.2 with h1 | h1 <;> rcases hb.2.2.2.2 with h2 | h2
    · omega
    · obtain rfl : a = z - 1 := by omega
      obtain rfl : b = z + 1 := by omega
      exact D.decomp z ha.1 ha.2.1
    · obtain rfl : b = z - 1 := by omega
      obtain rfl : a = z + 1 := by omega
      rw [add_comm]
      exact D.decomp z ha.1 ha.2.1
    · omega
  have h1 := congrArg (fun f => D.inc z a ≫ f ≫ D.prj z b) h
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, D.inc_prj z b hb, Category.comp_id,
    Category.id_comp] at h1
  rw [← Category.assoc, D.inc_prj z a ha, Category.id_comp] at h1
  exact left_eq_add.1 h1.symm

/-- **The splitting and fusion operators** of fusion data: the inclusions and the projections
between neighbours. -/
noncomputable def vertices (D : FusionData r W V) : FusionTree.Vertices V fun z : Charge r => W z.1 where
  split {z a} _ := D.inc z.1 a.1
  fuse {z a} _ := D.prj z.1 a.1
  split_fuse_self e := D.inc_prj _ _ e.down
  split_fuse_of_ne {z e f} h := inc_comp_prj_eq_zero D e.2.down f.2.down fun h' => h (star_injective z h')
  sum_fuse_split z := by
    rw [sum_star z (f := fun a => D.prj z.1 a ≫ D.inc z.1 a) fun a ha => by
      rw [D.inc_eq_zero z.1 a ha, Limits.comp_zero]]
    exact D.decomp z.1 z.2 z.3

/-- Fusion data give the same splitting and fusion operators exactly if they have the same
inclusions and the same projections between neighbours. -/
theorem vertices_eq_iff {D D' : FusionData r W V} :
    vertices D = vertices D' ↔ D.inc = D'.inc ∧ ∀ z a, Valid r z a → D.prj z a = D'.prj z a := by
  simp only [vertices, FusionTree.Vertices.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun z a h => ?_⟩
    · funext z a
      by_cases h : Valid r z a
      · exact congrFun (congrFun (congrFun h1 ⟨z, h.1, h.2.1⟩) ⟨a, h.2.2.1, h.2.2.2.1⟩) ⟨h⟩
      · rw [D.inc_eq_zero z a h, D'.inc_eq_zero z a h]
    · exact congrFun (congrFun (congrFun h2 ⟨z, h.1, h.2.1⟩) ⟨a, h.2.2.1, h.2.2.2.1⟩) ⟨h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1], funext fun z => funext fun a => funext fun e => h2 z.1 a.1 e.down⟩

/-- All splitting and fusion operators for the line graph on the charges come from fusion data. -/
theorem exists_vertices_eq (E : FusionTree.Vertices V fun z : Charge r => W z.1) :
    ∃ D : FusionData r W V, vertices D = E := by
  classical
  let s (z a : ℕ) : W a ⟶ V ⊗ W z := if h : Valid r z a then
    E.split (a := ⟨z, h.1, h.2.1⟩) (b := ⟨a, h.2.2.1, h.2.2.2.1⟩) ⟨h⟩ else 0
  let f (z a : ℕ) : V ⊗ W z ⟶ W a := if h : Valid r z a then
    E.fuse (a := ⟨z, h.1, h.2.1⟩) (b := ⟨a, h.2.2.1, h.2.2.2.1⟩) ⟨h⟩ else 0
  have hs : ∀ {z a : Charge r} (e : z ⟶ a), s z.1 a.1 = E.split e := fun e => dif_pos e.down
  have hf : ∀ {z a : Charge r} (e : z ⟶ a), f z.1 a.1 = E.fuse e := fun e => dif_pos e.down
  refine ⟨⟨s, f, fun z a h => ?_, fun z a h => dif_neg h, fun z h0 hr => ?_⟩, ?_⟩
  · exact (congrArg₂ (· ≫ ·) (hs (z := ⟨z, h.1, h.2.1⟩) (a := ⟨a, h.2.2.1, h.2.2.2.1⟩) ⟨h⟩)
      (hf (z := ⟨z, h.1, h.2.1⟩) (a := ⟨a, h.2.2.1, h.2.2.2.1⟩) ⟨h⟩)).trans (E.split_fuse_self _)
  · refine (sum_star (⟨z, h0, hr⟩ : Charge r) (f := fun a => f z a ≫ s z a) fun a ha => ?_).symm.trans
      ((Finset.sum_congr rfl fun e _ => congrArg₂ (· ≫ ·) (hf e.2) (hs e.2)).trans (E.sum_fuse_split _))
    rw [show s z a = 0 from dif_neg ha, Limits.comp_zero]
  · obtain ⟨s', f', h1, h2, h3⟩ := E
    simp only [vertices, FusionTree.Vertices.mk.injEq]
    exact ⟨funext fun z => funext fun a => funext fun e => hs e,
      funext fun z => funext fun a => funext fun e => hf e⟩

/-! ### Trees -/

/-- The last entry of the list of vertices of a path. -/
theorem getElem_vertices_length {a b : Charge r} (p : Quiver.Path a b) :
    p.vertices[p.length]'(by simp) = b := by
  have h := p.vertices_getLast
  rw [List.getLast_eq_getElem] at h
  simpa using h

/-- The vertices of a path with one more arrow. -/
theorem getElem_vertices_cons {a b c : Charge r} (p : Quiver.Path a b) (e : b ⟶ c) {j : ℕ}
    (hj : j < p.vertices.length) :
    (p.cons e).vertices[j]'(by simp at hj ⊢; omega) = p.vertices[j] := by
  simp [List.getElem_append_left hj]

/-- The fusion tree of a sequence of charges that visits the vertices of a path is the splitting
tree of the path. -/
theorem tree_eq (D : FusionData r W V) (start : ∀ t, W t ⟶ 𝟙_ C) {a b : Charge r} (p : Quiver.Path a b)
    {q : ℕ → ℕ} (hq : ∀ (j : ℕ) (h : j < p.vertices.length), q j = (p.vertices[j]).1) :
    BraidRep.PathBasis.tree D start p.length q b.1 = FusionTree.tree (vertices D) (start a.1) p := by
  induction p with
  | nil => rfl
  | @cons b c p e ih =>
    have h1 : q p.length = b.1 := by
      rw [hq p.length (by simp), getElem_vertices_cons p e (by simp), getElem_vertices_length]
    have h2 := ih fun j h => (hq j (by simp at h ⊢; omega)).trans (by rw [getElem_vertices_cons p e h])
    change D.inc (q p.length) c.1 ≫ V ◁ BraidRep.PathBasis.tree D start p.length q (q p.length) =
      D.inc b.1 c.1 ≫ V ◁ FusionTree.tree (vertices D) (start a.1) p
    rw [h1, h2]

/-- The fusion tree of a sequence of numbers with a step that is not an arrow is zero. -/
theorem tree_eq_zero [MonoidalPreadditive C] (D : FusionData r W V) (start : ∀ t, W t ⟶ 𝟙_ C) {n : ℕ}
    {q : ℕ → ℕ} (hq : ∃ j < n, ¬ Valid r (q j) (q (j + 1))) :
    BraidRep.PathBasis.tree D start n q (q n) = 0 := by
  induction n with
  | zero =>
    obtain ⟨j, hj, -⟩ := hq
    exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    change D.inc (q n) (q (n + 1)) ≫ V ◁ BraidRep.PathBasis.tree D start n q (q n) = 0
    by_cases h : Valid r (q n) (q (n + 1))
    · obtain ⟨j, hj, hq⟩ := hq
      have hjn : j ≠ n := by
        rintro rfl
        exact hq h
      rw [ih ⟨j, by omega, hq⟩, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]
    · rw [D.inc_eq_zero _ _ h, Limits.zero_comp]

/-! ### Walks -/

/-- Two paths with the same vertices are equal. -/
theorem path_ext {a b : Charge r} {p p' : Quiver.Path a b} (h : p.vertices = p'.vertices) : p = p' := by
  induction p with
  | nil =>
    have h' := congrArg List.length h
    cases p' with
    | nil => rfl
    | cons p' e => simp at h'
  | @cons b c p e ih =>
    cases p' with
    | nil =>
      have h' := congrArg List.length h
      simp at h'
    | @cons b' _ p' e' =>
      have h1 : p.vertices = p'.vertices := by simpa using h
      obtain rfl : b = b' := by
        have h2 := p.vertices_getLast
        simp only [h1, Quiver.Path.vertices_getLast] at h2
        exact h2.symm
      rw [ih h1, Subsingleton.elim e e']

/-- Consecutive vertices of a path are neighbours. -/
theorem valid_getElem {a b : Charge r} (p : Quiver.Path a b) {j : ℕ} (h : j < p.length) :
    Valid r (p.vertices[j]'(by simp; omega)).1 (p.vertices[j + 1]'(by simp; omega)).1 := by
  induction p with
  | nil => exact absurd h (Nat.not_lt_zero j)
  | @cons b c p e ih =>
    rw [getElem_vertices_cons p e (by simp at h ⊢; omega)]
    by_cases hj : j < p.length
    · rw [getElem_vertices_cons p e (by simp; omega)]
      exact ih hj
    · obtain rfl : j = p.length := by simp at h; omega
      have h1 := getElem_vertices_length (p.cons e)
      simp only [Quiver.Path.length_cons] at h1
      rw [h1, getElem_vertices_length]
      exact e.down

/-- A sequence of charges in which consecutive ones are neighbours is a path. -/
theorem exists_path {n : ℕ} {q : ℕ → ℕ} {a b : Charge r} (h0 : q 0 = a.1) (hn : q n = b.1)
    (h : ∀ j < n, Valid r (q j) (q (j + 1))) :
    ∃ p : Quiver.Path a b, p.length = n ∧ ∀ (j : ℕ) (h : j < p.vertices.length), q j = (p.vertices[j]).1 := by
  induction n generalizing b with
  | zero =>
    obtain rfl : a = b := Charge.ext (h0.symm.trans hn)
    refine ⟨.nil, rfl, fun j hj => ?_⟩
    obtain rfl : j = 0 := by simpa using hj
    exact h0
  | succ n ih =>
    have h1 := h n (Nat.lt_succ_self n)
    obtain ⟨p, hpn, hp⟩ := ih (b := ⟨q n, h1.1, h1.2.1⟩) rfl fun j hj => h j (by omega)
    have e : (⟨q n, h1.1, h1.2.1⟩ : Charge r) ⟶ b := ⟨hn ▸ h1⟩
    refine ⟨p.cons e, congrArg (· + 1) hpn, fun j hj => ?_⟩
    by_cases hjn : j < p.vertices.length
    · rw [getElem_vertices_cons p e hjn, hp j hjn]
    · obtain rfl : j = p.length + 1 := by
        rw [Quiver.Path.vertices_length] at hj hjn
        rw [Quiver.Path.length_cons] at hj
        omega
      exact ((congrArg (fun i => q (i + 1)) hpn).trans hn).trans
        (congrArg Charge.val (getElem_vertices_length (p.cons e)).symm)

/-- The walk of a path: the sequence of its vertices. -/
def walk (h1 : 1 < r) {n : ℕ} {b : Charge r}
    (p : {p : Quiver.Path (⟨1, Nat.one_pos, h1⟩ : Charge r) b // p.length = n}) : JonesRep.Path r n b.1 :=
  ⟨fun j => ⟨(p.1.vertices[j.1]'(by rw [Quiver.Path.vertices_length, p.2]; exact j.2)).1,
      (p.1.vertices[j.1]'(by rw [Quiver.Path.vertices_length, p.2]; exact j.2)).3⟩, by
    obtain ⟨p, rfl⟩ := p
    refine ⟨?_, ?_, fun j => ?_, fun j => ?_⟩
    · exact congrArg Charge.val p.getElem_vertices_zero
    · exact congrArg Charge.val (getElem_vertices_length p)
    · exact (p.vertices[j.1]'(by rw [Quiver.Path.vertices_length]; exact j.2)).2.ne'
    · have := (valid_getElem p j.2).2.2.2.2
      exact this.symm⟩

/-- The walks are the paths: each walk is the sequence of vertices of exactly one path. -/
theorem walk_bijective (h1 : 1 < r) (n : ℕ) (b : Charge r) :
    Function.Bijective (walk h1 : {p : Quiver.Path (⟨1, Nat.one_pos, h1⟩ : Charge r) b // p.length = n} → _) := by
  constructor
  · rintro ⟨p, hp⟩ ⟨p', hp'⟩ h
    refine Subtype.ext (path_ext (List.ext_getElem (by simp [hp, hp']) fun j hj _ => Charge.ext ?_))
    rw [Quiver.Path.vertices_length, hp] at hj
    exact congrArg (fun P : JonesRep.Path r n b.1 => (P.1 ⟨j, hj⟩).1) h
  · intro P
    obtain ⟨p, hp, h⟩ := exists_path (q := P.vertex) (a := ⟨1, Nat.one_pos, h1⟩) (b := b) (n := n)
      ((P.vertex_eq (by omega)).trans P.2.1) P.vertex_last fun j hj =>
        ⟨Nat.pos_of_ne_zero (P.vertex_ne_zero (by omega)), P.vertex_lt (by omega),
          Nat.pos_of_ne_zero (P.vertex_ne_zero (by omega)), P.vertex_lt (by omega),
          (P.vertex_step hj).symm⟩
    refine ⟨⟨p, hp⟩, JonesRep.Path.ext_vertex fun j hj => ?_⟩
    rw [h j (by rw [Quiver.Path.vertices_length, hp]; exact hj)]
    exact JonesRep.Path.vertex_eq _ hj

/-- The fusion tree of a walk is the splitting tree of its path. -/
theorem vec_walk (D : FusionData r W V) (start : ∀ t, W t ⟶ 𝟙_ C) (h1 : 1 < r) {n : ℕ} {b : Charge r}
    (p : {p : Quiver.Path (⟨1, Nat.one_pos, h1⟩ : Charge r) b // p.length = n}) :
    vec D start (walk h1 p) =
      FusionTree.tree (vertices D) (start 1) p.1 ≫ eqToHom (congrArg (BraidRep.tensorPow V) p.2) := by
  obtain ⟨p, rfl⟩ := p
  rw [eqToHom_refl, Category.comp_id]
  refine tree_eq D start p fun j hj => ?_
  rw [Quiver.Path.vertices_length] at hj
  exact JonesRep.Path.vertex_eq _ hj

end Published2.Links.PathBasis
