import Canon.Lemmas.Garside.Ore
import Canon.Lemmas.GarsideBaxter.Garside.GermMonoid
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.PresentedGroup

/-!
# The group of a Garside germ

The group presented by the elements of a germ and its defined products is the group of fractions
of the monoid of the germ. Its positive elements are those of the monoid, the germ is exactly the
part between `1` and `Δ`, and in the order by positive quotients two elements have a greatest
common lower bound; right multiplication by `Δ` preserves the order.

* `GarsideBaxter.GarsideGerm.Group`, `GarsideBaxter.GarsideGerm.gen`: the group, the generators.
* `GarsideBaxter.GarsideGerm.toGroup_injective`: the monoid embeds.
* `GarsideBaxter.GarsideGerm.gen_mul_gen_iff`: the germ embeds, products and non-products alike.
* `GarsideBaxter.GarsideGerm.mem_range_gen_iff`: the germ is the interval below `Δ`.
* `GarsideBaxter.GarsideGerm.exists_greatest_right`: greatest simple right divisors.
* `GarsideBaxter.GarsideGerm.exists_glb`: greatest common lower bounds.
-/

universe u

namespace GarsideBaxter

namespace GarsideGerm

open PreGerm

variable {P : Type u} (G : GarsideGerm P)

/-- The relations of the group of a germ: the defined products. -/
def groupRels : Set (FreeGroup P) :=
  {x | ∃ a b c, G.IsMul a b c ∧ x = FreeGroup.of a * FreeGroup.of b * (FreeGroup.of c)⁻¹}

/-- The group of a germ. -/
def Group : Type u := PresentedGroup G.groupRels

instance : _root_.Group G.Group := inferInstanceAs (_root_.Group (PresentedGroup _))

/-- The generator of an element of the germ. -/
def gen (a : P) : G.Group := PresentedGroup.of a

/-- The generators multiply as in the germ. -/
theorem gen_mul_gen {a b c : P} (h : G.IsMul a b c) : G.gen a * G.gen b = G.gen c :=
  mul_inv_eq_one.1 (PresentedGroup.one_of_mem (rels := G.groupRels)
    (⟨a, b, c, h, rfl⟩ : FreeGroup.of a * FreeGroup.of b * (FreeGroup.of c)⁻¹ ∈ G.groupRels))

/-- The generator of the identity is the identity. -/
@[simp] theorem gen_one : G.gen G.one = 1 :=
  mul_eq_left.1 (G.gen_mul_gen (G.one_isMul G.one))

/-- The homomorphism given by a function that respects the products. -/
def lift {H : Type*} [_root_.Group H] (f : P → H)
    (hf : ∀ a b c, G.IsMul a b c → f a * f b = f c) : G.Group →* H :=
  PresentedGroup.toGroup (f := f) (rels := G.groupRels) (by
    rintro _ ⟨a, b, c, h, rfl⟩
    simp [hf a b c h])

/-- The value of a lifted homomorphism on a generator. -/
@[simp] theorem lift_gen {H : Type*} [_root_.Group H] (f : P → H)
    (hf : ∀ a b c, G.IsMul a b c → f a * f b = f c) (a : P) : G.lift f hf (G.gen a) = f a :=
  PresentedGroup.toGroup.of _

/-- The map from the monoid to the group. -/
def toGroup : G.PosMonoid →* G.Group :=
  PresentedMonoid.lift G.gen fun x y h => by
    obtain ⟨rfl, rfl⟩ | ⟨a, b, c, h, rfl, rfl⟩ := h
    · simp
    · simp [G.gen_mul_gen h]

/-- The map to the group on a generator. -/
@[simp] theorem toGroup_of (a : P) : G.toGroup (G.of a) = G.gen a := rfl

variable {G}

/-- A generator passes the top. -/
theorem of_mul_top (a : P) : G.of a * G.of G.top = G.of G.top * G.of (G.conj a) := by
  conv_lhs => rw [← of_mul_of (G.mul_rc (G.rc a))]
  rw [← mul_assoc, of_mul_of (G.mul_rc a)]
  rfl

/-- Every element passes the top. -/
theorem exists_mul_top_eq (m : G.PosMonoid) : ∃ m', m * G.of G.top = G.of G.top * m' := by
  induction m using monoid_induction with
  | one => exact ⟨1, by simp⟩
  | mul u m ih =>
    obtain ⟨m', hm⟩ := ih
    exact ⟨G.of (G.conj u) * m', by rw [mul_assoc, hm, ← mul_assoc, of_mul_top, mul_assoc]⟩

/-- Every element passes every power of the top. -/
theorem exists_mul_top_pow_eq (m : G.PosMonoid) (k : ℕ) :
    ∃ m', m * G.of G.top ^ k = G.of G.top ^ k * m' := by
  induction k with
  | zero => exact ⟨m, by simp⟩
  | succ k ih =>
    obtain ⟨m', hm⟩ := ih
    obtain ⟨m'', hm'⟩ := exists_mul_top_eq m'
    exact ⟨m'', by rw [pow_succ, ← mul_assoc, hm, mul_assoc, hm', mul_assoc]⟩

/-- Every element divides a power of the top. -/
theorem exists_dvd_top_pow (m : G.PosMonoid) : ∃ k, m ∣ G.of G.top ^ k := by
  induction m using monoid_induction with
  | one => exact ⟨0, one_dvd _⟩
  | mul u m ih =>
    obtain ⟨k, c, hc⟩ := ih
    obtain ⟨r, hr⟩ := exists_mul_top_pow_eq (G.of (G.rc u)) k
    refine ⟨k + 1, c * r, ?_⟩
    rw [pow_succ']
    conv_lhs => arg 1; rw [← of_mul_of (G.mul_rc u)]
    rw [mul_assoc, hr, hc]
    simp only [mul_assoc]

/-- The monoid of a germ embeds in its group. -/
theorem toGroup_injective : Function.Injective G.toGroup := by
  refine Garside.injective_of_common_right_mul G.toGroup (fun _ _ _ => mul_left_cancel)
    (fun _ _ _ => mul_right_cancel) (fun a b => ?_) fun H _ ι => ?_
  · obtain ⟨k, c, hc⟩ := exists_dvd_top_pow a
    obtain ⟨l, d, hd⟩ := exists_dvd_top_pow b
    refine ⟨c * G.of G.top ^ l, d * G.of G.top ^ k, ?_⟩
    rw [← mul_assoc, ← mul_assoc, ← hc, ← hd, ← pow_add, ← pow_add, add_comm]
  · refine ⟨G.lift (fun a => ι (G.of a)) fun a b c h => by rw [← map_mul, of_mul_of h], fun m => ?_⟩
    induction m using monoid_induction with
    | one => simp
    | mul u m ih => simp [ih]

/-- The head of a generator is its element. -/
theorem head_of (a : P) : G.head (G.of a) = a := by
  obtain ⟨c, e, hc, he⟩ := exists_greedyStep (G := G) a (G.head 1)
  have h1 : G.head (1 : G.PosMonoid) = G.one := head_eq_one_iff.2 rfl
  have hm : G.meet (G.head 1) (G.rc a) = G.one := by
    rw [h1]
    exact (G.meet_left _ _).antisymm (G.one_pre _)
  have := (head_tail_of_mul a 1 hc he).1
  rw [hm] at hc
  rwa [mul_one, G.unique hc (G.isMul_one a)] at this

/-- A factor of a generator is a generator. -/
theorem eq_of_of_mul_eq {a : P} {m n : G.PosMonoid} (h : m * n = G.of a) :
    m = G.of (G.head m) := by
  obtain ⟨x, hx⟩ := head_of a ▸ head_pre_head (Dvd.intro n h)
  have ht : G.tail m ∣ G.of x := by
    rw [← mul_dvd_mul_left_iff (x := G.of (G.head m)), head_mul_tail, of_mul_of hx]
    exact Dvd.intro n h
  obtain ⟨y, hy⟩ := head_of x ▸ head_pre_head ht
  obtain ⟨z, hz, -⟩ := G.assoc.2 ⟨x, hy, hx⟩
  have h1 : G.Pre z (G.head m) := of_dvd_iff.1 ⟨G.tail (G.tail m), by
    rw [← of_mul_of hz, mul_assoc, head_mul_tail, head_mul_tail]⟩
  have := h1.len_le
  have := G.len_add hz
  have h0 : G.head (G.tail m) = G.one := G.eq_one (by omega)
  conv_lhs => rw [← head_mul_tail m, head_eq_one_iff.1 h0, mul_one]

/-- The generators are distinct. -/
theorem gen_injective : Function.Injective G.gen := fun a b h => by
  rw [← head_of (G := G) a, toGroup_injective (G := G) (a₁ := G.of a) (a₂ := G.of b) h, head_of]

/-- A product of two generators is a generator exactly when it is defined in the germ. -/
theorem gen_mul_gen_iff {a b c : P} : G.gen a * G.gen b = G.gen c ↔ G.IsMul a b c := by
  refine ⟨fun h => ?_, G.gen_mul_gen⟩
  have hm : G.of a * G.of b = G.of c := toGroup_injective (by simpa using h)
  obtain ⟨d, e, hd, he⟩ := exists_greedyStep (G := G) a (G.head (G.of b))
  have hc := (head_tail_of_mul a _ hd he).1
  rw [hm, head_of] at hc
  subst hc
  rw [head_of] at hd he
  have hl : G.len a + G.len b = G.len c := by simpa using congrArg G.mlen hm
  have := G.len_add hd
  rwa [(G.meet_left b (G.rc a)).eq_of_len_le (by omega)] at hd

variable (G)

/-- The fundamental element. -/
def delta : G.Group := G.gen G.top

/-- The positive elements: the image of the monoid. -/
def pos : Submonoid G.Group := MonoidHom.mrange G.toGroup

variable {G}

/-- Generators are positive. -/
theorem gen_mem_pos (a : P) : G.gen a ∈ G.pos := ⟨G.of a, rfl⟩

/-- The positive elements are generated by the germ. -/
theorem pos_eq_closure : G.pos = Submonoid.closure (Set.range G.gen) := by
  refine le_antisymm ?_ (Submonoid.closure_le.2 (Set.range_subset_iff.2 gen_mem_pos))
  rintro _ ⟨m, rfl⟩
  induction m using monoid_induction with
  | one => simp
  | mul u m ih =>
    rw [map_mul]
    exact mul_mem (Submonoid.subset_closure ⟨u, rfl⟩) ih

/-- The fundamental element is positive. -/
theorem delta_mem_pos : G.delta ∈ G.pos := gen_mem_pos _

/-- Only the identity and its inverse are positive together. -/
theorem eq_one_of_mem_pos_of_inv_mem_pos {g : G.Group} (h : g ∈ G.pos) (h' : g⁻¹ ∈ G.pos) :
    g = 1 := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨n, hn⟩ := h'
  have := congrArg G.mlen (toGroup_injective (G := G) (a₁ := m * n) (a₂ := 1) (by simp [hn]))
  rw [mlen_mul, mlen_one] at this
  rw [eq_one_of_mlen_eq_zero (m := m) (by omega), map_one]

/-- Conjugation of a generator by the fundamental element. -/
theorem delta_inv_gen_delta (a : P) : G.delta⁻¹ * G.gen a * G.delta = G.gen (G.conj a) := by
  have h : G.gen a * G.delta = G.delta * G.gen (G.conj a) := by
    simpa [delta] using congrArg G.toGroup (of_mul_top (G := G) a)
  rw [mul_assoc, h, inv_mul_cancel_left]

/-- Conjugation by the fundamental element preserves the positive elements. -/
theorem delta_inv_mul_mul_delta_mem_pos_iff {g : G.Group} :
    G.delta⁻¹ * g * G.delta ∈ G.pos ↔ g ∈ G.pos := by
  constructor
  · intro h
    suffices key : ∀ x ∈ G.pos, G.delta * x * G.delta⁻¹ ∈ G.pos by
      simpa [mul_assoc] using key _ h
    intro x hx
    rw [pos_eq_closure] at hx
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := (conj_bijective (G := G.toPreGerm)).surjective a
      rw [← delta_inv_gen_delta]
      simpa [mul_assoc] using gen_mem_pos (G := G) b
    | one => simp
    | mul x y _ _ hx hy => simpa [mul_assoc] using mul_mem hx hy
  · intro h
    rw [pos_eq_closure] at h
    induction h using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact delta_inv_gen_delta a ▸ gen_mem_pos _
    | one => simp
    | mul x y _ _ hx hy => simpa [mul_assoc] using mul_mem hx hy

/-- Every element is carried into the positive ones by a large power of the fundamental
element. -/
theorem exists_delta_pow_mul_mem_pos (g : G.Group) :
    ∃ k : ℕ, ∀ l, k ≤ l → G.delta ^ l * g ∈ G.pos := by
  suffices h : ∃ k : ℕ, G.delta ^ k * g ∈ G.pos by
    obtain ⟨k, hk⟩ := h
    refine ⟨k, fun l hl => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hl
    rw [pow_add, mul_assoc]
    exact mul_mem (pow_mem delta_mem_pos j) hk
  have hg : g ∈ Subgroup.closure (Set.range G.gen) := by
    rw [show Subgroup.closure (Set.range G.gen) = ⊤ from PresentedGroup.closure_range_of _]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction_right with
  | one => exact ⟨0, by simp⟩
  | mul_right x _ y hy ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨a, rfl⟩ := hy
    exact ⟨k, by rw [← mul_assoc]; exact mul_mem hk (gen_mem_pos a)⟩
  | mul_inv_cancel x _ y hy ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨a, rfl⟩ := hy
    refine ⟨k + 1, delta_inv_mul_mul_delta_mem_pos_iff.1 ?_⟩
    have e : (G.gen a)⁻¹ * G.delta = G.gen (G.rc a) := by
      rw [delta, ← G.gen_mul_gen (G.mul_rc a), inv_mul_cancel_left]
    rw [pow_succ', show G.delta⁻¹ * (G.delta * G.delta ^ k * (x * (G.gen a)⁻¹)) * G.delta =
      G.delta ^ k * x * ((G.gen a)⁻¹ * G.delta) by simp [mul_assoc], e]
    exact mul_mem hk (gen_mem_pos _)

/-! ### Simple elements -/

/-- The germ is the part of the positive elements that divide the fundamental element. -/
theorem mem_range_gen_iff {g : G.Group} :
    g ∈ Set.range G.gen ↔ g ∈ G.pos ∧ g⁻¹ * G.delta ∈ G.pos := by
  refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ => ?_⟩
  · subst ha
    exact ⟨gen_mem_pos a, by rw [delta, ← G.gen_mul_gen (G.mul_rc a), inv_mul_cancel_left]
                             exact gen_mem_pos _⟩
  · have h : m * n = G.of G.top := toGroup_injective (by simp [hm, hn, delta])
    exact ⟨G.head m, by rw [← hm, eq_of_of_mul_eq h, toGroup_of, head_of]⟩

/-- The germ is the part of the positive elements that are right divisors of the fundamental
element. -/
theorem mem_range_gen_iff_right {g : G.Group} :
    g ∈ Set.range G.gen ↔ g ∈ G.pos ∧ G.delta * g⁻¹ ∈ G.pos := by
  rw [mem_range_gen_iff, ← delta_inv_mul_mul_delta_mem_pos_iff (g := G.delta * g⁻¹)]
  simp

/-- A positive element has a greatest right divisor in the germ. -/
theorem exists_greatest_right {g : G.Group} (hg : g ∈ G.pos) :
    ∃ s, g * (G.gen s)⁻¹ ∈ G.pos ∧
      ∀ x, g * (G.gen x)⁻¹ ∈ G.pos → ∃ y, G.IsMul y x s := by
  obtain ⟨m, rfl⟩ := hg
  let m' : G.mirror.PosMonoid := (G.toMirror m).unop
  refine ⟨G.mirror.head m', ?_, fun x ⟨n, hn⟩ => ?_⟩
  · refine ⟨(G.ofMirror (G.mirror.tail m')).unop, ?_⟩
    have h := congrArg (fun k => (G.ofMirror k).unop) (head_mul_tail (G := G.mirror) m')
    rw [ofMirror_toMirror m, map_mul, MulOpposite.unop_mul, ofMirror_of] at h
    rw [eq_mul_inv_iff_mul_eq, ← toGroup_of, ← map_mul, h]
  · have h : n * G.of x = m := toGroup_injective (by rw [map_mul, hn, toGroup_of]; simp)
    have : G.mirror.of x ∣ m' := ⟨(G.toMirror n).unop, by
      simp only [m', ← h, map_mul, MulOpposite.unop_mul]; rfl⟩
    exact of_dvd_iff.1 this

/-! ### The lattice -/

/-- Quotients of positive elements in the monoid. -/
theorem dvd_iff_inv_mul_mem_pos {m n : G.PosMonoid} :
    m ∣ n ↔ (G.toGroup m)⁻¹ * G.toGroup n ∈ G.pos := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by simp⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, toGroup_injective (by simp [hc])⟩

/-- Two elements have a greatest common lower bound for the order by positive quotients. -/
theorem exists_glb (g h : G.Group) : ∃ d, d⁻¹ * g ∈ G.pos ∧ d⁻¹ * h ∈ G.pos ∧
    ∀ e, e⁻¹ * g ∈ G.pos → e⁻¹ * h ∈ G.pos → e⁻¹ * d ∈ G.pos := by
  obtain ⟨k, hk⟩ := exists_delta_pow_mul_mem_pos g
  obtain ⟨l, hl⟩ := exists_delta_pow_mul_mem_pos h
  obtain ⟨a, ha⟩ := hk (k + l) (Nat.le_add_right _ _)
  obtain ⟨b, hb⟩ := hl (k + l) (Nat.le_add_left _ _)
  obtain ⟨d, hda, hdb, hd⟩ := exists_gcd a b
  have eq : ∀ (n : ℕ) (x y : G.Group), (G.delta ^ n * x)⁻¹ * (G.delta ^ n * y) = x⁻¹ * y :=
    fun n x y => by rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  refine ⟨(G.delta ^ (k + l))⁻¹ * G.toGroup d, ?_, ?_, fun e he he' => ?_⟩
  · rw [← eq (k + l), mul_inv_cancel_left, ← ha]; exact dvd_iff_inv_mul_mem_pos.1 hda
  · rw [← eq (k + l), mul_inv_cancel_left, ← hb]; exact dvd_iff_inv_mul_mem_pos.1 hdb
  obtain ⟨i, hi⟩ := exists_delta_pow_mul_mem_pos e
  obtain ⟨c, hc⟩ := hi (i + (k + l)) (Nat.le_add_right _ _)
  rw [← eq (i + (k + l)), ← hc] at he he' ⊢
  rw [pow_add, mul_assoc, ← ha, delta, ← toGroup_of, ← map_pow, ← map_mul] at he
  rw [pow_add, mul_assoc, ← hb, delta, ← toGroup_of, ← map_pow, ← map_mul] at he'
  rw [pow_add, mul_assoc, mul_inv_cancel_left, delta, ← toGroup_of, ← map_pow, ← map_mul]
  refine dvd_iff_inv_mul_mem_pos.1 ?_
  obtain ⟨f, hfa, hfb, hf⟩ := exists_gcd (G.of G.top ^ i * a) (G.of G.top ^ i * b)
  obtain ⟨y, rfl⟩ := hf _ (dvd_mul_right _ a) (dvd_mul_right _ b)
  exact (hf c (dvd_iff_inv_mul_mem_pos.2 he) (dvd_iff_inv_mul_mem_pos.2 he')).trans
    (mul_dvd_mul_left _ (hd y (mul_dvd_mul_left_iff.1 hfa) (mul_dvd_mul_left_iff.1 hfb)))

end GarsideGerm

end GarsideBaxter
