import Canon.Lemmas.InfinityCat.LeftStraighten.Cube.Basic

/-!
# Chains of subsets out of a vertex

For a vertex `i` of `Δ[n]`, the chains of subsets of `Fin (n + 1)` whose members all have least
element `i` form a subcomplex of the cube of subsets.  It lies over `Δ[n]` by largest elements,
monotone maps act on it by images, and a vertex `c` cuts a chain into a part below and a part
above.  The chains out of `0` form the cube of subsets of `Fin n`.

## Main definitions

* `InfinityCat.LeftStraighten.outChains i`, with `out i` its simplicial set.
* `out.maxMap`, `out.single`, `out.image`, `out.below`, `out.above`, `out.union`.
* `out.cubeIso`: the chains out of `0` are the cube.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat.LeftStraighten

variable {n : ℕ}

/-- The chains of subsets of `Fin (n + 1)` whose members have least element `i`. -/
def outChains (i : Fin (n + 1)) : (subsetCube.{u} (n + 1)).Subcomplex where
  obj _ := {t | ∀ j, i ∈ subsetCube.chain t j ∧ ∀ k ∈ subsetCube.chain t j, i ≤ k}
  map _ _ ht _ := ht _

/-- The simplicial set of chains of subsets out of a vertex. -/
abbrev out (i : Fin (n + 1)) : SSet.{u} := outChains i

namespace out

variable {i : Fin (n + 1)} {d d' : SimplexCategoryᵒᵖ}

/-- The subset at a place of a chain out of a vertex. -/
abbrev mem (t : (out.{u} i).obj d) (j : Fin (d.unop.len + 1)) : Finset (Fin (n + 1)) :=
  subsetCube.chain t.1 j

theorem self_mem (t : (out.{u} i).obj d) (j : Fin (d.unop.len + 1)) : i ∈ mem t j :=
  (t.2 j).1

theorem le_of_mem (t : (out.{u} i).obj d) {j : Fin (d.unop.len + 1)} {k : Fin (n + 1)}
    (h : k ∈ mem t j) : i ≤ k :=
  (t.2 j).2 k h

theorem nonempty (t : (out.{u} i).obj d) (j : Fin (d.unop.len + 1)) : (mem t j).Nonempty :=
  ⟨i, self_mem t j⟩

@[ext]
theorem ext {t t' : (out.{u} i).obj d} (h : ∀ j, mem t j = mem t' j) : t = t' :=
  Subtype.ext (subsetCube.ext h)

theorem mem_map (θ : d ⟶ d') (t : (out.{u} i).obj d) (j : Fin (d'.unop.len + 1)) :
    mem ((out.{u} i).map θ t) j = mem t (θ.unop.toOrderHom j) :=
  rfl

/-- A chain out of a vertex given by its members. -/
def mk (f : Fin (d.unop.len + 1) → Finset (Fin (n + 1))) (hf : Monotone f) (hi : ∀ j, i ∈ f j)
    (hle : ∀ j, ∀ k ∈ f j, i ≤ k) : (out.{u} i).obj d :=
  ⟨subsetCube.mk f hf, fun j => ⟨hi j, hle j⟩⟩

@[simp]
theorem mem_mk (f : Fin (d.unop.len + 1) → Finset (Fin (n + 1))) (hf : Monotone f)
    (hi : ∀ j, i ∈ f j) (hle : ∀ j, ∀ k ∈ f j, i ≤ k) (j : Fin (d.unop.len + 1)) :
    mem (mk.{u} f hf hi hle) j = f j :=
  rfl

/-- The largest elements of the members of a chain, as a monotone map. -/
def maxHom (t : (out.{u} i).obj d) : Fin (d.unop.len + 1) →o Fin (n + 1) where
  toFun j := (mem t j).max' (nonempty t j)
  monotone' _ _ h := Finset.max'_subset _ (subsetCube.chain_mono t.1 h)

theorem maxHom_mem (t : (out.{u} i).obj d) (j : Fin (d.unop.len + 1)) : maxHom t j ∈ mem t j :=
  Finset.max'_mem _ (nonempty t j)

theorem le_maxHom (t : (out.{u} i).obj d) {j : Fin (d.unop.len + 1)} {k : Fin (n + 1)}
    (h : k ∈ mem t j) : k ≤ maxHom t j :=
  Finset.le_max' _ _ h

theorem maxHom_eq (t : (out.{u} i).obj d) {j : Fin (d.unop.len + 1)} {k : Fin (n + 1)}
    (h : k ∈ mem t j) (hk : ∀ l ∈ mem t j, l ≤ k) : maxHom t j = k :=
  le_antisymm (hk _ (maxHom_mem t j)) (le_maxHom t h)

/-- Chains out of a vertex lie over the simplex by their largest elements. -/
def maxMap (i : Fin (n + 1)) : out.{u} i ⟶ Δ[n] where
  app _ := ↾fun t => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (maxHom t))
  naturality _ _ _ := rfl

/-- A simplex of a standard simplex is determined by its vertices. -/
theorem stdSimplex_ext {x y : (Δ[n] : SSet.{u}).obj d}
    (h : ∀ j, stdSimplex.asOrderHom x j = stdSimplex.asOrderHom y j) : x = y :=
  stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))

theorem maxMap_eq_iff (t : (out.{u} i).obj d) (c : Fin (n + 1)) :
    (maxMap i).app d t = stdSimplex.const n c d ↔ ∀ j, maxHom t j = c := by
  refine ⟨fun h j => ?_, fun h => stdSimplex_ext fun j => h j⟩
  exact congrArg (fun z => stdSimplex.asOrderHom z j) h

/-- The constant chain at the singleton of the vertex. -/
def single (i : Fin (n + 1)) (d : SimplexCategoryᵒᵖ) : (out.{u} i).obj d :=
  mk (fun _ => {i}) (fun _ _ _ => subset_rfl) (fun _ => Finset.mem_singleton_self i)
    fun _ _ hk => (Finset.mem_singleton.1 hk).ge

@[simp]
theorem mem_single (i : Fin (n + 1)) (j : Fin (d.unop.len + 1)) :
    mem (single.{u} i d) j = {i} :=
  rfl

theorem map_single (i : Fin (n + 1)) (θ : d ⟶ d') :
    (out.{u} i).map θ (single i d) = single i d' :=
  rfl

theorem maxMap_single (i : Fin (n + 1)) :
    (maxMap i).app d (single.{u} i d) = stdSimplex.const n i d :=
  (maxMap_eq_iff _ _).2 fun _ => Finset.max'_singleton i

theorem eq_single (t : (out.{u} i).obj d) (h : ∀ j, maxHom t j = i) : t = single i d := by
  ext j k
  simp only [mem_single, Finset.mem_singleton]
  exact ⟨fun hk => le_antisymm ((le_maxHom t hk).trans_eq (h j)) (le_of_mem t hk),
    fun hk => hk ▸ self_mem t j⟩

/-- A chain with a single member. -/
def const (I : Finset (Fin (n + 1))) (hi : i ∈ I) (hle : ∀ k ∈ I, i ≤ k)
    (d : SimplexCategoryᵒᵖ) : (out.{u} i).obj d :=
  mk (fun _ => I) (fun _ _ _ => subset_rfl) (fun _ => hi) fun _ => hle

section Image

variable {m : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (a : Fin (m + 1))

/-- The image of chains out of a vertex under a monotone map. -/
def image : out.{u} a ⟶ out (f a) where
  app _ := ↾fun t =>
    mk (fun j => (mem t j).image f)
      (fun _ _ h => Finset.image_subset_image (subsetCube.chain_mono t.1 h))
      (fun j => Finset.mem_image_of_mem f (self_mem t j))
      fun j k hk => by
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hk
        exact f.monotone (le_of_mem t hl)
  naturality _ _ _ := rfl

@[simp]
theorem mem_image (t : (out.{u} a).obj d) (j : Fin (d.unop.len + 1)) :
    mem ((image f a).app d t) j = (mem t j).image f :=
  rfl

theorem maxHom_image (t : (out.{u} a).obj d) (j : Fin (d.unop.len + 1)) :
    maxHom ((image f a).app d t) j = f (maxHom t j) := by
  refine maxHom_eq _ (Finset.mem_image_of_mem f (maxHom_mem t j)) fun l hl => ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
  exact f.monotone (le_maxHom t hk)

@[simp]
theorem image_single : (image f a).app d (single.{u} a d) = single (f a) d :=
  ext fun _ => Finset.image_singleton f a

theorem image_id (i : Fin (n + 1)) : image.{u} OrderHom.id i = 𝟙 (out i) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ext fun j => ?_)
  exact Finset.image_id

theorem image_comp {l : ℕ} (g : Fin (l + 1) →o Fin (m + 1)) (b : Fin (l + 1)) :
    image.{u} g b ≫ image f (g b) = image (f.comp g) b := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ext fun j => ?_)
  exact Finset.image_image

end Image

/-- The part of chains below a vertex `c`, with `c` adjoined. -/
def below (i c : Fin (n + 1)) (h : i ≤ c) : out.{u} i ⟶ out i where
  app _ := ↾fun t =>
    mk (fun j => insert c ((mem t j).filter (· ≤ c)))
      (fun _ _ hj => Finset.insert_subset_insert _
        (Finset.filter_subset_filter _ (subsetCube.chain_mono t.1 hj)))
      (fun j => Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨self_mem t j, h⟩))
      fun j k hk => by
        obtain rfl | hk := Finset.mem_insert.1 hk
        · exact h
        · exact le_of_mem t (Finset.mem_filter.1 hk).1
  naturality _ _ _ := rfl

/-- The part of chains above a vertex `c`, with `c` adjoined, as chains out of `c`. -/
def above (i c : Fin (n + 1)) : out.{u} i ⟶ out c where
  app _ := ↾fun t =>
    mk (fun j => insert c ((mem t j).filter (c ≤ ·)))
      (fun _ _ hj => Finset.insert_subset_insert _
        (Finset.filter_subset_filter _ (subsetCube.chain_mono t.1 hj)))
      (fun j => Finset.mem_insert_self _ _)
      fun j k hk => by
        obtain rfl | hk := Finset.mem_insert.1 hk
        · exact le_rfl
        · exact (Finset.mem_filter.1 hk).2
  naturality _ _ _ := rfl

variable {c : Fin (n + 1)}

@[simp]
theorem mem_below (h : i ≤ c) (t : (out.{u} i).obj d) (j : Fin (d.unop.len + 1)) :
    mem ((below i c h).app d t) j = insert c ((mem t j).filter (· ≤ c)) :=
  rfl

@[simp]
theorem mem_above (t : (out.{u} i).obj d) (j : Fin (d.unop.len + 1)) :
    mem ((above i c).app d t) j = insert c ((mem t j).filter (c ≤ ·)) :=
  rfl

theorem maxHom_below (h : i ≤ c) (t : (out.{u} i).obj d) (j : Fin (d.unop.len + 1)) :
    maxHom ((below i c h).app d t) j = c := by
  refine maxHom_eq _ (Finset.mem_insert_self _ _) fun l hl => ?_
  obtain rfl | hl := Finset.mem_insert.1 hl
  · exact le_rfl
  · exact (Finset.mem_filter.1 hl).2

theorem maxHom_above (t : (out.{u} i).obj d) {j : Fin (d.unop.len + 1)} (hc : c ∈ mem t j) :
    maxHom ((above i c).app d t) j = maxHom t j := by
  refine maxHom_eq _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.2 ⟨maxHom_mem t j, le_maxHom t hc⟩)) fun l hl => ?_
  obtain rfl | hl := Finset.mem_insert.1 hl
  · exact le_maxHom t hc
  · exact le_maxHom t (Finset.mem_filter.1 hl).1

theorem maxMap_above (t : (out.{u} i).obj d) (hc : ∀ j, c ∈ mem t j) :
    (maxMap c).app d ((above i c).app d t) = (maxMap i).app d t :=
  stdSimplex_ext fun j => maxHom_above t (hc j)

section ImageCut

variable {m : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) {a b : Fin (m + 1)}

theorem below_image (h : a ≤ b) (t : (out.{u} a).obj d) :
    (below (f a) (f b) (f.monotone h)).app d ((image f a).app d t) =
      (image f a).app d ((below a b h).app d t) := by
  refine ext fun j => Finset.ext fun k => ?_
  simp only [mem_below, mem_image, Finset.mem_insert, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨⟨l, hl, rfl⟩, hk⟩)
    · exact ⟨b, Or.inl rfl, rfl⟩
    · rcases le_total l b with hlb | hbl
      · exact ⟨l, Or.inr ⟨hl, hlb⟩, rfl⟩
      · exact ⟨b, Or.inl rfl, le_antisymm (f.monotone hbl) hk⟩
  · rintro ⟨l, rfl | ⟨hl, hlb⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨l, hl, rfl⟩, f.monotone hlb⟩

theorem above_image (t : (out.{u} a).obj d) :
    (above (f a) (f b)).app d ((image f a).app d t) =
      (image f b).app d ((above a b).app d t) := by
  refine ext fun j => Finset.ext fun k => ?_
  simp only [mem_above, mem_image, Finset.mem_insert, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨⟨l, hl, rfl⟩, hk⟩)
    · exact ⟨b, Or.inl rfl, rfl⟩
    · rcases le_total b l with hbl | hlb
      · exact ⟨l, Or.inr ⟨hl, hbl⟩, rfl⟩
      · exact ⟨b, Or.inl rfl, le_antisymm hk (f.monotone hlb)⟩
  · rintro ⟨l, rfl | ⟨hl, hbl⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨l, hl, rfl⟩, f.monotone hbl⟩

end ImageCut

/-- The chain of unions of a chain out of `i` and a chain out of `c`. -/
def union (h : i ≤ c) (s : (out.{u} i).obj d) (t : (out.{u} c).obj d) : (out.{u} i).obj d :=
  mk (fun j => mem s j ∪ mem t j)
    (fun _ _ hj => Finset.union_subset_union (subsetCube.chain_mono s.1 hj)
      (subsetCube.chain_mono t.1 hj))
    (fun j => Finset.mem_union_left _ (self_mem s j))
    fun j k hk => by
      obtain hk | hk := Finset.mem_union.1 hk
      · exact le_of_mem s hk
      · exact h.trans (le_of_mem t hk)

@[simp]
theorem mem_union (h : i ≤ c) (s : (out.{u} i).obj d) (t : (out.{u} c).obj d)
    (j : Fin (d.unop.len + 1)) : mem (union h s t) j = mem s j ∪ mem t j :=
  rfl

theorem below_union (h : i ≤ c) (s : (out.{u} i).obj d) (t : (out.{u} c).obj d)
    (hs : ∀ j, maxHom s j = c) : (below i c h).app d (union h s t) = s := by
  refine ext fun j => Finset.ext fun k => ?_
  simp only [mem_below, mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_union]
  refine ⟨?_, fun hk => Or.inr ⟨Or.inl hk, (le_maxHom s hk).trans_eq (hs j)⟩⟩
  rintro (rfl | ⟨hk | hk, hkc⟩)
  · exact hs j ▸ maxHom_mem s j
  · exact hk
  · obtain rfl := le_antisymm hkc (le_of_mem t hk)
    exact hs j ▸ maxHom_mem s j

theorem above_union (h : i ≤ c) (s : (out.{u} i).obj d) (t : (out.{u} c).obj d)
    (hs : ∀ j, maxHom s j = c) : (above i c).app d (union h s t) = t := by
  refine ext fun j => Finset.ext fun k => ?_
  simp only [mem_above, mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_union]
  refine ⟨?_, fun hk => Or.inr ⟨Or.inr hk, le_of_mem t hk⟩⟩
  rintro (rfl | ⟨hk | hk, hck⟩)
  · exact self_mem t j
  · obtain rfl := le_antisymm ((le_maxHom s hk).trans_eq (hs j)) hck
    exact self_mem t j
  · exact hk

/-! ### The chains out of `0` -/

/-- The chain of traces on the nonzero vertices. -/
def toCube (n : ℕ) : out.{u} (0 : Fin (n + 1)) ⟶ subsetCube n where
  app _ := ↾fun t => subsetCube.mk (fun j => Finset.univ.filter fun k => k.succ ∈ mem t j)
    fun _ _ h _ hk => Finset.mem_filter.2
      ⟨Finset.mem_univ _, subsetCube.chain_mono t.1 h (Finset.mem_filter.1 hk).2⟩
  naturality _ _ _ := rfl

/-- The chain with given traces on the nonzero vertices. -/
def ofCube (n : ℕ) : subsetCube.{u} n ⟶ out (0 : Fin (n + 1)) where
  app _ := ↾fun t => mk (fun j => insert 0 ((subsetCube.chain t j).map (Fin.succEmb n)))
    (fun _ _ h => Finset.insert_subset_insert _ (Finset.map_subset_map.2
      (subsetCube.chain_mono t h)))
    (fun _ => Finset.mem_insert_self _ _) fun _ _ _ => Fin.zero_le _
  naturality _ _ _ := rfl

theorem mem_toCube_iff (t : (out.{u} (0 : Fin (n + 1))).obj d) (j : Fin (d.unop.len + 1))
    (k : Fin n) : k ∈ subsetCube.chain ((toCube n).app d t) j ↔ k.succ ∈ mem t j :=
  ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩

theorem mem_ofCube_iff (t : (subsetCube.{u} n).obj d) (j : Fin (d.unop.len + 1))
    (k : Fin (n + 1)) :
    k ∈ mem ((ofCube n).app d t) j ↔ k = 0 ∨ ∃ l ∈ subsetCube.chain t j, l.succ = k := by
  change k ∈ insert 0 _ ↔ _
  simp

/-- The chains out of `0` are the cube of subsets of the nonzero vertices. -/
def cubeIso (n : ℕ) : out.{u} (0 : Fin (n + 1)) ≅ subsetCube n where
  hom := toCube n
  inv := ofCube n
  hom_inv_id := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_)
    refine ext fun j => Finset.ext fun k => ?_
    change k ∈ mem ((ofCube n).app d ((toCube n).app d t)) j ↔ _
    rw [mem_ofCube_iff]
    simp only [mem_toCube_iff]
    constructor
    · rintro (rfl | ⟨l, hl, rfl⟩)
      · exact self_mem t j
      · exact hl
    · intro hk
      obtain rfl | ⟨l, rfl⟩ := Fin.eq_zero_or_eq_succ k
      · exact Or.inl rfl
      · exact Or.inr ⟨l, hk, rfl⟩
  inv_hom_id := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_)
    refine subsetCube.ext fun j => Finset.ext fun k => ?_
    change k ∈ subsetCube.chain ((toCube n).app d ((ofCube n).app d t)) j ↔ _
    simp [mem_toCube_iff, mem_ofCube_iff, Fin.succ_ne_zero]

end out

end InfinityCat.LeftStraighten
