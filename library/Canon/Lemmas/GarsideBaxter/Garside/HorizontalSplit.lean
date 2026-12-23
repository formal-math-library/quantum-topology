import Canon.Lemmas.GarsideBaxter.Garside.Germ
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Lattice.Nat

/-!
# The factored part of a completed interval

A *horizontal splitting* of a germ is a factor-closed set `carrier`, stable under conjugation by
the top and free of complements of its own elements, that is a product of components. Each
component, together with the complements of its elements, is again a germ; `Factor` is their
product, in which an element is given by one degree in `{false, true}` for each component and a
horizontal element: component `i` is that of the element if the degree is `false`, and its
complement if the degree is `true`.

* `GarsideBaxter.PreGerm.Horizontal`: horizontal splittings.
* `GarsideBaxter.PreGerm.Horizontal.Factor`, `GarsideBaxter.PreGerm.Horizontal.FMul`: the product
  of the doubled components.
* `GarsideBaxter.PreGerm.Horizontal.len_eq_sum`: the length is the sum over the components.
-/

namespace GarsideBaxter

namespace PreGerm

variable {P : Type*}

/-- A horizontal part of a germ that splits as a product of components. -/
structure Horizontal (G : PreGerm P) (ι : Type*) where
  /-- The horizontal elements. -/
  carrier : Set P
  /-- The components. -/
  comp : ι → P → P
  one_mem : G.one ∈ carrier
  mul_mem : ∀ {a b c}, G.IsMul a b c → a ∈ carrier → b ∈ carrier → c ∈ carrier
  left_mem : ∀ {a b c}, G.IsMul a b c → c ∈ carrier → a ∈ carrier
  right_mem : ∀ {a b c}, G.IsMul a b c → c ∈ carrier → b ∈ carrier
  conj_mem_iff : ∀ {a}, G.conj a ∈ carrier ↔ a ∈ carrier
  rc_not_mem : ∀ {a}, a ∈ carrier → G.rc a ∉ carrier
  comp_mem : ∀ (i) {a}, a ∈ carrier → comp i a ∈ carrier
  comp_comp : ∀ (i) {a}, a ∈ carrier → comp i (comp i a) = comp i a
  comp_of_ne : ∀ {i j}, i ≠ j → ∀ {a}, a ∈ carrier → comp j (comp i a) = G.one
  ext : ∀ {a b}, a ∈ carrier → b ∈ carrier → (∀ i, comp i a = comp i b) → a = b
  combine : ∀ f : ι → P, (∀ i, f i ∈ carrier ∧ comp i (f i) = f i) →
    ∃ a ∈ carrier, ∀ i, comp i a = f i
  mul_iff : ∀ {a b c}, a ∈ carrier → b ∈ carrier → c ∈ carrier →
    (G.IsMul a b c ↔ ∀ i, G.IsMul (comp i a) (comp i b) (comp i c))
  conj_comp : ∀ (i) {a}, a ∈ carrier → comp i (G.conj a) = G.conj (comp i a)

namespace Horizontal

variable {G : PreGerm P} {ι : Type*} (H : G.Horizontal ι)

/-- The elements of one component. -/
def Fixed (i : ι) (a : P) : Prop := a ∈ H.carrier ∧ H.comp i a = a

variable {H}

/-- A component of an element lies in its component. -/
theorem fixed_comp (i : ι) {a : P} (ha : a ∈ H.carrier) : H.Fixed i (H.comp i a) :=
  ⟨H.comp_mem i ha, H.comp_comp i ha⟩

/-- The components of the identity are trivial. -/
theorem comp_one (i : ι) : H.comp i G.one = G.one := by
  have h := G.len_add ((H.mul_iff H.one_mem H.one_mem H.one_mem).1 (G.one_isMul G.one) i)
  exact G.eq_one (by omega)

/-- The other components of an element of a component are trivial. -/
theorem Fixed.comp_of_ne {i j : ι} {a : P} (ha : H.Fixed i a) (h : i ≠ j) :
    H.comp j a = G.one := by
  rw [← ha.2, H.comp_of_ne h ha.1]

/-- An element whose other components are trivial lies in the component. -/
theorem fixed_of_comp {i : ι} {a : P} (ha : a ∈ H.carrier)
    (h : ∀ j, i ≠ j → H.comp j a = G.one) : H.Fixed i a := by
  refine ⟨ha, H.ext (H.comp_mem i ha) ha fun j => ?_⟩
  by_cases hij : i = j
  · subst hij; exact H.comp_comp i ha
  · rw [H.comp_of_ne hij ha, h j hij]

/-- The identity lies in every component. -/
theorem fixed_one (i : ι) : H.Fixed i G.one := ⟨H.one_mem, comp_one i⟩

/-- A product of elements of a component lies in it. -/
theorem Fixed.mul {i : ι} {a b c : P} (h : G.IsMul a b c) (ha : H.Fixed i a) (hb : H.Fixed i b) :
    H.Fixed i c := by
  refine fixed_of_comp (H.mul_mem h ha.1 hb.1) fun j hij => ?_
  have := (H.mul_iff ha.1 hb.1 (H.mul_mem h ha.1 hb.1)).1 h j
  rw [ha.comp_of_ne hij, hb.comp_of_ne hij] at this
  exact G.unique this (G.one_isMul G.one)

/-- A left factor of an element of a component lies in it. -/
theorem Fixed.left {i : ι} {a b c : P} (h : G.IsMul a b c) (hc : H.Fixed i c) : H.Fixed i a := by
  refine fixed_of_comp (H.left_mem h hc.1) fun j hij => ?_
  have := G.len_add ((H.mul_iff (H.left_mem h hc.1) (H.right_mem h hc.1) hc.1).1 h j)
  rw [hc.comp_of_ne hij] at this
  have : G.len G.one = 0 := len_one
  exact G.eq_one (by omega)

/-- A right factor of an element of a component lies in it. -/
theorem Fixed.right {i : ι} {a b c : P} (h : G.IsMul a b c) (hc : H.Fixed i c) :
    H.Fixed i b := by
  refine fixed_of_comp (H.right_mem h hc.1) fun j hij => ?_
  have := G.len_add ((H.mul_iff (H.left_mem h hc.1) (H.right_mem h hc.1) hc.1).1 h j)
  rw [hc.comp_of_ne hij] at this
  have : G.len G.one = 0 := len_one
  exact G.eq_one (by omega)

/-- The conjugation preserves components. -/
theorem Fixed.conj {i : ι} {a : P} (ha : H.Fixed i a) : H.Fixed i (G.conj a) :=
  ⟨H.conj_mem_iff.2 ha.1, by rw [H.conj_comp i ha.1, ha.2]⟩

/-- The inverse of the conjugation preserves components. -/
theorem Fixed.conj_symm {i : ι} {a : P} (ha : H.Fixed i a) : H.Fixed i (G.lc (G.lc a)) := by
  have h : G.conj (G.lc (G.lc a)) = a := by rw [PreGerm.conj, rc_lc, rc_lc]
  have hm : G.lc (G.lc a) ∈ H.carrier := H.conj_mem_iff.1 (h.symm ▸ ha.1)
  refine ⟨hm, (conj_bijective (G := G)).injective ?_⟩
  rw [← H.conj_comp i hm, h, ha.2]

/-! ### Doubled components -/

variable (G) in
/-- The product in a component doubled by complements: `(false, a)` is `a` and `(true, a)` is
the element whose complement is `a`. -/
def DMul : Bool × P → Bool × P → Bool × P → Prop
  | (false, a), (false, b), (d, c) => d = false ∧ G.IsMul a b c
  | (false, a), (true, b), (d, c) => d = true ∧ G.IsMul c (G.conj a) b
  | (true, a), (false, b), (d, c) => d = true ∧ G.IsMul b c a
  | (true, _), (true, _), _ => False

/-- Doubled products are unique. -/
theorem DMul.unique {x y z z' : Bool × P} (h : DMul G x y z) (h' : DMul G x y z') : z = z' := by
  obtain ⟨_ | _, a⟩ := x <;> obtain ⟨_ | _, b⟩ := y <;> obtain ⟨d, c⟩ := z <;>
    obtain ⟨d', c'⟩ := z' <;> simp only [DMul] at h h' <;> obtain ⟨rfl, h⟩ := h <;>
      obtain ⟨rfl, h'⟩ := h'
  · rw [G.unique h h']
  · rw [G.cancel_right h h']
  · rw [G.cancel_left h h']

/-- Doubled products can be cancelled on the left. -/
theorem DMul.cancel_left {x y y' z : Bool × P} (h : DMul G x y z) (h' : DMul G x y' z) :
    y = y' := by
  obtain ⟨_ | _, a⟩ := x <;> obtain ⟨_ | _, b⟩ := y <;> obtain ⟨_ | _, b'⟩ := y' <;>
    obtain ⟨d, c⟩ := z <;> simp only [DMul] at h h' <;> obtain ⟨rfl, h⟩ := h <;>
      obtain ⟨h₀, h'⟩ := h' <;> try exact absurd h₀ (by decide)
  · rw [G.cancel_left h h']
  · rw [G.unique h h']
  · rw [G.cancel_right h h']

/-- Doubled products can be cancelled on the right. -/
theorem DMul.cancel_right {x x' y z : Bool × P} (h : DMul G x y z) (h' : DMul G x' y z) :
    x = x' := by
  obtain ⟨_ | _, a⟩ := x <;> obtain ⟨_ | _, a'⟩ := x' <;> obtain ⟨_ | _, b⟩ := y <;>
    obtain ⟨d, c⟩ := z <;> simp only [DMul] at h h' <;> obtain ⟨rfl, h⟩ := h <;>
      obtain ⟨h₀, h'⟩ := h' <;> try exact absurd h₀ (by decide)
  · rw [G.cancel_right h h']
  · rw [conj_bijective.injective (G.cancel_left h h')]
  · rw [G.unique h h']

/-- Doubled products are associative, the intermediate factor staying in the component. -/
theorem DMul.assoc {i : ι} {x y z w : Bool × P} (hx : H.Fixed i x.2) (hy : H.Fixed i y.2)
    (hz : H.Fixed i z.2) (hw : H.Fixed i w.2) :
    (∃ u, H.Fixed i u.2 ∧ DMul G x y u ∧ DMul G u z w) ↔
      ∃ u, H.Fixed i u.2 ∧ DMul G y z u ∧ DMul G x u w := by
  obtain ⟨_ | _, a⟩ := x <;> obtain ⟨_ | _, b⟩ := y <;> obtain ⟨_ | _, c⟩ := z <;>
    obtain ⟨e, d⟩ := w <;> dsimp only at hx hy hz hw <;> constructor <;>
      rintro ⟨⟨_ | _, m⟩, hm, h1, h2⟩ <;> simp only [DMul, Bool.false_eq_true, Bool.true_eq_false,
        false_and, true_and] at h1 h2
  · obtain ⟨rfl, h2⟩ := h2
    obtain ⟨n, hn, hn'⟩ := G.assoc.1 ⟨m, h1, h2⟩
    exact ⟨(false, n), hy.mul hn hz, ⟨rfl, hn⟩, rfl, hn'⟩
  · obtain ⟨rfl, h2⟩ := h2
    obtain ⟨n, hn, hn'⟩ := G.assoc.2 ⟨m, h1, h2⟩
    exact ⟨(false, n), hx.mul hn hy, ⟨rfl, hn⟩, rfl, hn'⟩
  · obtain ⟨rfl, h2⟩ := h2
    obtain ⟨n, hn, hn'⟩ := G.assoc.2 ⟨_, conj_mul h1, h2⟩
    exact ⟨(true, n), hw.mul hn hx.conj, ⟨rfl, hn'⟩, rfl, hn⟩
  · obtain ⟨rfl, h2⟩ := h2
    obtain ⟨n, hn, hn'⟩ := G.assoc.1 ⟨m, h2, h1⟩
    obtain ⟨n', hn₀, rfl⟩ := isMul_of_conj hn
    exact ⟨(false, n'), hx.mul hn₀ hy, ⟨rfl, hn₀⟩, rfl, hn'⟩
  · obtain ⟨rfl, h2⟩ := h2
    obtain ⟨n, hn, hn'⟩ := G.assoc.1 ⟨m, h2, h1⟩
    exact ⟨(true, n), hw.mul hn hx.conj, ⟨rfl, hn'⟩, rfl, hn⟩
  · obtain ⟨rfl, h2⟩ := h2
    obtain ⟨n, hn, hn'⟩ := G.assoc.2 ⟨m, h2, h1⟩
    exact ⟨(true, n), hz.mul hn hw, ⟨rfl, hn'⟩, rfl, hn⟩
  · obtain ⟨rfl, h2⟩ := h2
    obtain ⟨n, hn, hn'⟩ := G.assoc.2 ⟨m, h2, h1⟩
    exact ⟨(false, n), hy.mul hn hz, ⟨rfl, hn⟩, rfl, hn'⟩
  · obtain ⟨rfl, h2⟩ := h2
    obtain ⟨n, hn, hn'⟩ := G.assoc.1 ⟨m, h1, h2⟩
    exact ⟨(true, n), hz.mul hn hw, ⟨rfl, hn'⟩, rfl, hn⟩

variable (H) in
/-- The product of the doubled components. -/
abbrev Factor := (ι → Bool) × H.carrier

variable (H) in
/-- Component `i` of an element of the product. -/
def coord (i : ι) (f : H.Factor) : Bool × P := (f.1 i, H.comp i (f.2 : P))

variable (H) in
/-- The componentwise product. -/
def FMul (f g h : H.Factor) : Prop := ∀ i, DMul G (H.coord i f) (H.coord i g) (H.coord i h)

/-- An element of the product is determined by its components. -/
theorem coord_ext {f g : H.Factor} (h : ∀ i, H.coord i f = H.coord i g) : f = g :=
  Prod.ext (funext fun i => (Prod.mk.injEq _ _ _ _ ▸ h i).1)
    (Subtype.ext (H.ext f.2.2 g.2.2 fun i => (Prod.mk.injEq _ _ _ _ ▸ h i).2))

/-- The components of an element lie in the components. -/
theorem fixed_coord (i : ι) (f : H.Factor) : H.Fixed i (H.coord i f).2 := fixed_comp i f.2.2

/-- Components can be prescribed. -/
theorem exists_coord (u : ι → Bool × P) (hu : ∀ i, H.Fixed i (u i).2) :
    ∃ f : H.Factor, ∀ i, H.coord i f = u i := by
  obtain ⟨a, ha, h⟩ := H.combine (fun i => (u i).2) hu
  exact ⟨(fun i => (u i).1, ⟨a, ha⟩), fun i => Prod.ext rfl (h i)⟩

/-- The componentwise product is unique. -/
theorem FMul.unique {f g h h' : H.Factor} (e : H.FMul f g h) (e' : H.FMul f g h') : h = h' :=
  coord_ext fun i => (e i).unique (e' i)

/-- The componentwise product can be cancelled on the left. -/
theorem FMul.cancel_left {f g g' h : H.Factor} (e : H.FMul f g h) (e' : H.FMul f g' h) : g = g' :=
  coord_ext fun i => (e i).cancel_left (e' i)

/-- The componentwise product can be cancelled on the right. -/
theorem FMul.cancel_right {f f' g h : H.Factor} (e : H.FMul f g h) (e' : H.FMul f' g h) :
    f = f' :=
  coord_ext fun i => (e i).cancel_right (e' i)

/-- The componentwise product is associative. -/
theorem FMul.assoc {f g h k : H.Factor} :
    (∃ fg, H.FMul f g fg ∧ H.FMul fg h k) ↔ ∃ gh, H.FMul g h gh ∧ H.FMul f gh k := by
  constructor
  · rintro ⟨fg, e, e'⟩
    choose u hu h1 h2 using fun i => (DMul.assoc (fixed_coord i f) (fixed_coord i g)
      (fixed_coord i h) (fixed_coord i k)).1 ⟨_, fixed_coord i fg, e i, e' i⟩
    obtain ⟨gh, hgh⟩ := exists_coord u hu
    exact ⟨gh, fun i => (hgh i).symm ▸ h1 i, fun i => (hgh i).symm ▸ h2 i⟩
  · rintro ⟨gh, e, e'⟩
    choose u hu h1 h2 using fun i => (DMul.assoc (fixed_coord i f) (fixed_coord i g)
      (fixed_coord i h) (fixed_coord i k)).2 ⟨_, fixed_coord i gh, e i, e' i⟩
    obtain ⟨fg, hfg⟩ := exists_coord u hu
    exact ⟨fg, fun i => (hfg i).symm ▸ h1 i, fun i => (hfg i).symm ▸ h2 i⟩

/-- The degrees of a product. -/
theorem FMul.deg {f g h : H.Factor} (e : H.FMul f g h) (i : ι) :
    ¬(f.1 i = true ∧ g.1 i = true) ∧ h.1 i = (f.1 i || g.1 i) := by
  have := e i
  simp only [coord] at this
  cases hf : f.1 i <;> cases hg : g.1 i <;> rw [hf, hg] at this <;> simp only [DMul] at this <;>
    simp [this.1]

/-! ### The length of a horizontal element -/

variable [Fintype ι]

/-- The length of a horizontal element is the sum of those of its components. -/
theorem len_eq_sum {a : P} (ha : a ∈ H.carrier) :
    G.len a = ∑ i, G.len (H.comp i a) := by
  classical
  have key : ∀ (s : Finset ι) (b : P), b ∈ H.carrier → (∀ i, i ∉ s → H.comp i b = G.one) →
      G.len b = ∑ i ∈ s, G.len (H.comp i b) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro b hb h
      rw [H.ext hb H.one_mem fun i => (h i (Finset.notMem_empty i)).trans (comp_one i).symm]
      simp [len_one]
    | insert i s hi ih =>
      intro b hb h
      obtain ⟨c, hc, hcomp⟩ := H.combine (fun j => if j = i then G.one else H.comp j b) fun j => by
        by_cases hj : j = i
        · simpa [hj, Horizontal.Fixed] using fixed_one (H := H) i
        · simp only [hj, if_false]
          exact fixed_comp j hb
      have hm : G.IsMul (H.comp i b) c b := by
        refine (H.mul_iff (H.comp_mem i hb) hc hb).2 fun j => ?_
        rw [hcomp j]
        by_cases hj : j = i
        · subst hj; simpa [H.comp_comp j hb] using G.isMul_one _
        · simpa [hj, H.comp_of_ne (Ne.symm hj) hb] using G.one_isMul _
      rw [G.len_add hm, Finset.sum_insert hi, ih c hc fun j hj => by
        by_cases hji : j = i
        · rw [hcomp j, if_pos hji]
        · rw [hcomp j, if_neg hji, h j (by simp [hji, hj])]]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by
        rw [hcomp j, if_neg (show j ≠ i from fun e => hi (e ▸ hj))]
  exact key Finset.univ a ha fun i hi => absurd (Finset.mem_univ i) hi

end Horizontal

end PreGerm

end GarsideBaxter
