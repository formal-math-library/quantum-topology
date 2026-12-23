import Canon.Lemmas.LinearAlgebra.MeyerTransvection
import Canon.Surface.Wajnryb.Proofs.Words

/-!
# Meyer's signature on Wajnryb's chain relation

Let `n` be an integer function on a group `E` that acts on a symplectic space, with
`n (a * b) = n a + n b + τ (a, b)` for Meyer's signature `τ`.  Let `y 0, …, y 6` act as
transvections of one sign `s` along six vectors `v 1, …, v 6` with the intersection numbers of a
chain, `y 0` along `v 1 + v 3`.  If the braid relations and the lantern relation hold in `E`,
then `n` is `4 * s` on the defect of the chain relation.

## Main results

* `FurtherProofs.DInvariant.Surface.Wajnryb.MeyerValue.chainDefect_eq`: the value is `4 * s`.
-/

open LinearMap LinearMap.BilinForm Module

noncomputable section

namespace FurtherProofs.DInvariant.Surface.Wajnryb.MeyerValue

open _root_.Surface.Wajnryb

open FurtherProofs.DInvariant

/-- Intersection numbers of six consecutive curves of a chain. -/
def chainGram (i j : Fin 6) : ℤ :=
  if i.val + 1 = j.val then 1 else if j.val + 1 = i.val then -1 else 0

/-- The intersection number of two integer combinations of the curves of a chain. -/
def pairing (a b : Fin 6 → ℤ) : ℤ := ∑ i, ∑ j, a i * chainGram i j * b j

/-- The class of the curve with a given label: the curve `0` has the sum of the first and third
classes. -/
def curveVec : ℕ → Fin 6 → ℤ
  | 0 => ![1, 0, 1, 0, 0, 0]
  | i + 1 => fun k => if k.val = i then 1 else 0

/-- The transvection along `b` of sign `t` on coordinates. -/
def step (t : ℤ) (b a : Fin 6 → ℤ) : Fin 6 → ℤ := fun k => a k + t * pairing a b * b k

/-- The product of a list of transvections on coordinates, the first factor acting last. -/
def actWord (l : List (ℤ × (Fin 6 → ℤ))) (a : Fin 6 → ℤ) : Fin 6 → ℤ :=
  l.foldr (fun p => step p.1 p.2) a

section Space

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V} {v : Fin 6 → V}

/-- The combination of the six vectors with integer coefficients. -/
def combo (v : Fin 6 → V) (a : Fin 6 → ℤ) : V := ∑ i, (a i : ℝ) • v i

/-- The combination of a sum. -/
theorem combo_add_smul (a b : Fin 6 → ℤ) (t : ℤ) :
    combo v (fun k => a k + t * b k) = combo v a + (t : ℝ) • combo v b := by
  simp [combo, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

/-- The form on combinations is the integer intersection number. -/
theorem apply_combo (hv : ∀ i j, ω (v i) (v j) = chainGram i j) (a b : Fin 6 → ℤ) :
    ω (combo v a) (combo v b) = pairing a b := by
  simp only [combo, pairing, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, hv, Finset.mul_sum, Int.cast_sum, Int.cast_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A map is the transvection of sign `t` along the combination `b`. -/
def ActsAs (ω : LinearMap.BilinForm ℝ V) (v : Fin 6 → V) (t : ℤ) (b : Fin 6 → ℤ)
    (T : V ≃ₗ[ℝ] V) : Prop :=
  ∀ x, T x = x + ((t : ℝ) * ω x (combo v b)) • combo v b

/-- A transvection moves a combination by the rule on coordinates. -/
theorem ActsAs.apply_combo (hv : ∀ i j, ω (v i) (v j) = chainGram i j) {t : ℤ}
    {b : Fin 6 → ℤ} {T : V ≃ₗ[ℝ] V} (hT : ActsAs ω v t b T) (a : Fin 6 → ℤ) :
    T (combo v a) = combo v (step t b a) := by
  rw [hT, Surface.Wajnryb.MeyerValue.apply_combo hv, ← Int.cast_mul, ← combo_add_smul]
  rfl

/-- A product of transvections moves a combination by the rule on coordinates. -/
theorem prod_apply_combo (hv : ∀ i j, ω (v i) (v j) = chainGram i j)
    {α : Type*} (f : α → V ≃ₗ[ℝ] V) (d : α → ℤ × (Fin 6 → ℤ))
    (l : List α) (hl : ∀ p ∈ l, ActsAs ω v (d p).1 (d p).2 (f p)) (a : Fin 6 → ℤ) :
    (l.map f).prod (combo v a) = combo v (actWord (l.map d) a) := by
  induction l with
  | nil => simp [actWord]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, LinearEquiv.mul_apply,
      ih fun q hq => hl q (List.mem_cons_of_mem _ hq),
      (hl p List.mem_cons_self).apply_combo hv]
    rfl

/-- A product of transvections is an isometry. -/
theorem prod_isometry (hω : ω.IsAlt) {α : Type*} (f : α → V ≃ₗ[ℝ] V) (d : α → ℤ × (Fin 6 → ℤ))
    (l : List α) (hl : ∀ p ∈ l, ActsAs ω v (d p).1 (d p).2 (f p)) (a b : V) :
    ω ((l.map f).prod a) ((l.map f).prod b) = ω a b := by
  induction l generalizing a b with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons]
    exact apply_mul_mul (apply_transvection hω (hl p List.mem_cons_self))
      (ih fun q hq => hl q (List.mem_cons_of_mem _ hq)) a b

end Space

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
  {v : Fin 6 → V} {E : Type*} [Group E] {ρ : E →* V ≃ₗ[ℝ] V} {n : E → ℤ} {s : ℤ}

/-- The transvection of the inverse has the opposite sign. -/
theorem actsAs_inv (hω : ω.IsAlt) {t : ℤ} {b : Fin 6 → ℤ} {a : E}
    (ha : ActsAs ω v t b (ρ a)) : ActsAs ω v (-t) b (ρ a⁻¹) := by
  intro x
  rw [map_inv, show (ρ a)⁻¹ x = (ρ a).symm x from rfl, LinearEquiv.symm_apply_eq, ha]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hω.self_eq_zero, Int.cast_neg]
  module

/-- A conjugate by a word in transvections acts along the image of the vector. -/
theorem actsAs_conj (hω : ω.IsAlt) (hv : ∀ i j, ω (v i) (v j) = chainGram i j) {t : ℤ}
    {b b' : Fin 6 → ℤ} {a : E} (ha : ActsAs ω v t b (ρ a)) (d : List (E × ℤ × (Fin 6 → ℤ)))
    (hd : ∀ p ∈ d, ActsAs ω v p.2.1 p.2.2 (ρ p.1))
    (hb : actWord (d.map Prod.snd) b = b') :
    ActsAs ω v t b' (ρ ((d.map Prod.fst).prod * a * (d.map Prod.fst).prod⁻¹)) := by
  have e : ρ (d.map Prod.fst).prod = (d.map fun p => ρ p.1).prod := by
    rw [map_list_prod, List.map_map]; rfl
  intro x
  rw [map_mul, map_mul, map_inv, e,
    conj_transvection_apply (prod_isometry hω (fun p => ρ p.1) Prod.snd d hd) ha,
    prod_apply_combo hv (fun p => ρ p.1) Prod.snd d hd, hb]

section Cocycle

variable [FiniteDimensional ℝ V] (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
  (hn : ∀ a b, n (a * b) = n a + n b + meyerFormSig ω (ρ a) (ρ b))

include hn in
/-- The function vanishes at the identity. -/
theorem apply_one : n 1 = 0 := by
  have h := hn 1 1
  rw [one_mul, map_one, meyerFormSig_one_left] at h
  omega

include hω hnd hn in
/-- The function takes the same value on the conjugates of a lift of a transvection. -/
theorem apply_conj (hρ : ∀ g a b, ω (ρ g a) (ρ g b) = ω a b) (hs : s = 1 ∨ s = -1)
    {b : Fin 6 → ℤ} {a : E} (ha : ActsAs ω v s b (ρ a)) (g : E) :
    n (g * a * g⁻¹) = n a := by
  have hs' : (s : ℝ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h₁ := hn (g * a) g⁻¹
  have h₂ := hn g a
  have h₃ := hn g g⁻¹
  rw [mul_inv_cancel, apply_one hn, map_inv, meyerFormSig_inv hω hnd (hρ g)] at h₃
  have h₄ := meyerFormSig_cocycle hω hnd (hρ (g * a)) (hρ g⁻¹) (hρ g)
  rw [← map_mul ρ g⁻¹ g, inv_mul_cancel, map_one, meyerFormSig_one_right hω hnd (hρ _),
    ← map_mul ρ (g * a) g⁻¹, map_mul ρ (g * a) g⁻¹, map_mul ρ g a, map_inv ρ g,
    meyerFormSig_conj_transvection hω hnd (hρ g) ha hs',
    show meyerFormSig ω (ρ g)⁻¹ (ρ g) = 0 by
      have := meyerFormSig_inv hω hnd (A := (ρ g)⁻¹) (by simpa [map_inv] using hρ g⁻¹)
      rwa [inv_inv] at this] at h₄
  rw [map_mul, map_inv] at h₁
  omega

end Cocycle

/-- A certificate for the signature of a word against a transvection: a fixed vector pairing
with it, or a vector moved by a multiple of it with the resulting sign. -/
def IsCertificate (l : List (ℤ × (Fin 6 → ℤ))) (s : ℤ) (b : Fin 6 → ℤ) (c : ℤ)
    (w : Fin 6 → ℤ) (t : ℤ) : Prop :=
  (t = 0 ∧ actWord l w = w ∧ pairing w b ≠ 0) ∨
    (0 < c ∧ actWord l (fun k => w k + c * b k) = w ∧
      (∃ i : Fin 6, pairing (curveVec i.val.succ) b ≠ 0) ∧
      t = Int.sign (pairing w b - c * s))

/-- A certificate gives Meyer's signature of a word against a transvection. -/
theorem sig_eq_of_certificate [FiniteDimensional ℝ V] (hω : ω.IsAlt)
    (hv : ∀ i j, ω (v i) (v j) = chainGram i j) (hs : s = 1 ∨ s = -1)
    {l : List (E × (Fin 6 → ℤ))} (hl : ∀ p ∈ l, ActsAs ω v s p.2 (ρ p.1)) {b : Fin 6 → ℤ} {a : E}
    (ha : ActsAs ω v s b (ρ a)) {c : ℤ} {w : Fin 6 → ℤ} {t : ℤ}
    (hc : IsCertificate (l.map fun p => (s, p.2)) s b c w t) :
    meyerFormSig ω (ρ (l.map Prod.fst).prod) (ρ a) = t := by
  have e : ρ (l.map Prod.fst).prod = (l.map fun p => ρ p.1).prod := by
    rw [map_list_prod, List.map_map]; rfl
  have hs' : (s : ℝ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hA : ∀ x y,
      ω (ρ (l.map Prod.fst).prod x) (ρ (l.map Prod.fst).prod y) = ω x y := fun x y => by
    rw [e]
    exact prod_isometry hω (fun p => ρ p.1) (fun p => (s, p.2)) l hl x y
  have happ : ∀ x, ρ (l.map Prod.fst).prod (combo v x) =
      combo v (actWord (l.map fun p => (s, p.2)) x) := fun x => by
    rw [e]
    exact prod_apply_combo hv (fun p => ρ p.1) (fun p => (s, p.2)) l hl x
  rcases hc with ⟨rfl, hw, hb⟩ | ⟨hc, hw, ⟨i, hi⟩, rfl⟩
  · exact meyerFormSig_transvection_eq_zero hA ha (fun h => by simp [h] at hs')
      (k := combo v w) (by rw [happ, hw]) (by rw [apply_combo hv]; exact_mod_cast hb)
  · have hi' : (pairing (curveVec i.val.succ) b : ℝ) ≠ 0 := by exact_mod_cast hi
    rw [meyerFormSig_transvection_eq_sign hA ha hs'
      (u := (pairing (curveVec i.val.succ) b : ℝ)⁻¹ • combo v (curveVec i.val.succ))
      (by simp [apply_combo hv, hi']) (c := c) (w := combo v w) (by exact_mod_cast hc)
      (by rw [add_comm, ← combo_add_smul, happ, hw])]
    rw [apply_combo hv, show (pairing w b : ℝ) - c * s = ((pairing w b - c * s : ℤ) : ℝ) by
      push_cast; ring]
    rcases lt_trichotomy (pairing w b - c * s) 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h, sign_neg (by exact_mod_cast h)]; rfl
    · rw [h, Int.cast_zero, sign_zero]; rfl
    · rw [Int.sign_eq_one_of_pos h, sign_pos (by exact_mod_cast h)]; rfl

/-- The certificates along a word: each factor against the product of those before it. -/
def IsCertified (s : ℤ) : List (ℤ × (Fin 6 → ℤ)) → List (Fin 6 → ℤ) →
    List (ℤ × (Fin 6 → ℤ) × ℤ) → Prop
  | _, [], [] => True
  | l, b :: bs, d :: ds =>
    IsCertificate l s b d.1 d.2.1 d.2.2 ∧ IsCertified s (l ++ [(s, b)]) bs ds
  | _, _, _ => False

/-- The function on a word in lifts with a common value is read off the certificates. -/
theorem apply_prod_of_certified [FiniteDimensional ℝ V] (hω : ω.IsAlt)
    (hn : ∀ a b, n (a * b) = n a + n b + meyerFormSig ω (ρ a) (ρ b))
    (hv : ∀ i j, ω (v i) (v j) = chainGram i j) (hs : s = 1 ∨ s = -1) {m : ℤ}
    (r : List (E × (Fin 6 → ℤ))) :
    ∀ (l : List (E × (Fin 6 → ℤ))) (ds : List (ℤ × (Fin 6 → ℤ) × ℤ)),
      (∀ p ∈ l ++ r, ActsAs ω v s p.2 (ρ p.1)) → (∀ p ∈ r, n p.1 = m) →
      IsCertified s (l.map fun p => (s, p.2)) (r.map Prod.snd) ds →
      n ((l ++ r).map Prod.fst).prod =
        n (l.map Prod.fst).prod + r.length * m + (ds.map fun d => d.2.2).sum := by
  induction r with
  | nil =>
    intro l ds _ _ h
    cases ds with
    | nil => simp
    | cons d ds => exact h.elim
  | cons q r ih =>
    intro l ds hl hm h
    cases ds with
    | nil => exact h.elim
    | cons d ds =>
      obtain ⟨h₁, h₂⟩ := h
      have := ih (l ++ [q]) ds (by simpa using hl) (fun p hp => hm p (List.mem_cons_of_mem _ hp))
        (by simpa using h₂)
      rw [List.append_assoc, List.singleton_append] at this
      rw [this, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hn,
        sig_eq_of_certificate hω hv hs (fun p hp => hl p (List.mem_append_left _ hp))
          (hl q (by simp)) h₁, hm q List.mem_cons_self]
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      push_cast
      ring

/-! ### Certificates in six integers -/

/-- Six integers, the coordinates of a combination of the curves of a chain. -/
structure Six where
  /-- The first coordinate. -/
  a : ℤ
  /-- The second coordinate. -/
  b : ℤ
  /-- The third coordinate. -/
  c : ℤ
  /-- The fourth coordinate. -/
  d : ℤ
  /-- The fifth coordinate. -/
  e : ℤ
  /-- The sixth coordinate. -/
  f : ℤ

namespace Six

/-- The vector of six integers. -/
def vec (x : Six) : Fin 6 → ℤ := ![x.a, x.b, x.c, x.d, x.e, x.f]

/-- The comparison of six integers. -/
def same : Six → Six → Bool
  | ⟨a, b, c, d, e, f⟩, ⟨a', b', c', d', e', f'⟩ =>
    a == a' && (b == b' && (c == c' && (d == d' && (e == e' && f == f'))))

/-- Equal integers give equal vectors. -/
theorem vec_eq : ∀ {x y : Six}, x.same y = true → x.vec = y.vec
  | ⟨a, b, c, d, e, f⟩, ⟨a', b', c', d', e', f'⟩, h => by
    simp only [same, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl

/-- The sum of a vector and a multiple of another. -/
def addMul (x : Six) (t : ℤ) (y : Six) : Six :=
  ⟨x.a + t * y.a, x.b + t * y.b, x.c + t * y.c, x.d + t * y.d, x.e + t * y.e, x.f + t * y.f⟩

/-- The coordinates of the sum. -/
theorem vec_addMul (x : Six) (t : ℤ) (y : Six) (k : Fin 6) :
    (x.addMul t y).vec k = x.vec k + t * y.vec k := by
  fin_cases k <;> rfl

/-- The intersection number. -/
def pair (x y : Six) : ℤ :=
  x.a * y.b - x.b * y.a + (x.b * y.c - x.c * y.b) + (x.c * y.d - x.d * y.c) +
    (x.d * y.e - x.e * y.d) + (x.e * y.f - x.f * y.e)

/-- The intersection number is that of the vectors. -/
theorem pairing_vec (x y : Six) : pairing x.vec y.vec = x.pair y := by
  simp [pairing, chainGram, vec, pair, Fin.sum_univ_succ]
  ring

/-- The transvection of sign `t` along `b`. -/
def step (t : ℤ) (b x : Six) : Six := x.addMul (t * x.pair b) b

/-- The transvection is that of the vectors. -/
theorem vec_step (t : ℤ) (b x : Six) : (step t b x).vec = MeyerValue.step t b.vec x.vec := by
  funext k
  rw [MeyerValue.step, pairing_vec, step, vec_addMul]

/-- The class of the curve with a given label. -/
def curve : ℕ → Six
  | 0 => ⟨1, 0, 1, 0, 0, 0⟩
  | 1 => ⟨1, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 1, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 1, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 1, 0, 0⟩
  | 5 => ⟨0, 0, 0, 0, 1, 0⟩
  | 6 => ⟨0, 0, 0, 0, 0, 1⟩
  | _ + 7 => ⟨0, 0, 0, 0, 0, 0⟩

/-- The class of a curve as a vector. -/
theorem vec_curve (i : ℕ) : (curve i).vec = curveVec i := by
  funext k
  match i with
  | 0 => rfl
  | 1 | 2 | 3 | 4 | 5 | 6 => fin_cases k <;> rfl
  | n + 7 =>
    have h : ∀ k : Fin 6, k.val ≠ n + 6 := fun k => by omega
    simp only [curveVec, h k, if_false]
    fin_cases k <;> rfl

/-- The transvection of sign `t` along the curve with a given label. -/
def move (t : ℤ) : ℕ → Six → Six
  | 0, ⟨a, b, c, d, e, f⟩ => ⟨a - t * d, b, c - t * d, d, e, f⟩
  | 1, ⟨a, b, c, d, e, f⟩ => ⟨a - t * b, b, c, d, e, f⟩
  | 2, ⟨a, b, c, d, e, f⟩ => ⟨a, b + t * (a - c), c, d, e, f⟩
  | 3, ⟨a, b, c, d, e, f⟩ => ⟨a, b, c + t * (b - d), d, e, f⟩
  | 4, ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d + t * (c - e), e, f⟩
  | 5, ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e + t * (d - f), f⟩
  | 6, ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f + t * e⟩
  | _ + 7, x => x

/-- The transvection along a curve is that of the vectors. -/
theorem vec_move (t : ℤ) (i : ℕ) (x : Six) :
    (move t i x).vec = MeyerValue.step t (curveVec i) x.vec := by
  rw [← vec_curve, ← vec_step]
  refine congrArg vec ?_
  obtain ⟨a, b, c, d, e, f⟩ := x
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 =>
    simp [move, step, curve, pair, addMul] <;> ring_nf <;> simp

/-- The test of a certificate for a word that acts as `F`. -/
def certify (F : Six → Six) (s : ℤ) (b : Six) (c : ℤ) (w : Six) (t : ℤ) : Bool :=
  (t == 0 && ((F w).same w && !(w.pair b == 0))) ||
    (0 < c && ((F (w.addMul c b)).same w && (!(b.same ⟨0, 0, 0, 0, 0, 0⟩) &&
      t == Int.sign (w.pair b - c * s))))

/-- A vector other than zero meets a curve of the chain. -/
theorem exists_pairing_ne {b : Six} (h : b.same ⟨0, 0, 0, 0, 0, 0⟩ = false) :
    ∃ i : Fin 6, pairing (curveVec i.val.succ) b.vec ≠ 0 := by
  by_contra hb
  push Not at hb
  have hp : ∀ i : Fin 6, (curve (i.val + 1)).pair b = 0 := fun i => by
    rw [← pairing_vec, vec_curve]; exact hb i
  obtain ⟨x0, x1, x2, x3, x4, x5⟩ := b
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  simp [curve, pair] at h0 h1 h2 h3 h4 h5
  obtain rfl : x0 = 0 := by omega
  obtain rfl : x1 = 0 := by omega
  obtain rfl : x2 = 0 := by omega
  obtain rfl : x3 = 0 := by omega
  obtain rfl : x4 = 0 := by omega
  obtain rfl : x5 = 0 := by omega
  simp [same] at h

/-- The test gives a certificate. -/
theorem isCertificate {l : List (ℤ × (Fin 6 → ℤ))} {F : Six → Six}
    (hF : ∀ x, actWord l x.vec = (F x).vec) {s : ℤ} {b : Six} {c : ℤ} {w : Six} {t : ℤ}
    (h : certify F s b c w t = true) : IsCertificate l s b.vec c w.vec t := by
  simp only [certify, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at h
  rcases h with ⟨ht, hw, hb⟩ | ⟨hc, hw, hb, ht⟩
  · exact .inl ⟨ht, by rw [hF, vec_eq hw], by rwa [pairing_vec]⟩
  · refine .inr ⟨hc, ?_, exists_pairing_ne hb, by rw [pairing_vec]; exact ht⟩
    rw [← funext (vec_addMul w c b), hF, vec_eq hw]

variable {α : Type*} {M : α → Six → Six} {C : α → Six} {V : α → Fin 6 → ℤ}

variable (M) in
/-- The action of a word of moves, the last letter first. -/
def run : List α → Six → Six
  | [], x => x
  | i :: l, x => run l (M i x)

/-- The action of a word on vectors. -/
theorem actWord_run {s : α → ℤ} (hM : ∀ i x, (M i x).vec = MeyerValue.step (s i) (V i) x.vec)
    (l : List α) (x : Six) :
    actWord (l.reverse.map fun i => (s i, V i)) x.vec = (run M l x).vec := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [run, ← ih, List.reverse_cons, List.map_append, actWord, List.foldr_append, hM]
    rfl

variable (M C) in
/-- The test of the certificates along a word, the letters before in reverse order. -/
def certifyAll (s : ℤ) : List α → List α → List (ℤ × Six × ℤ) → Bool
  | _, [], ds => ds.isEmpty
  | l, b :: bs, ds => match ds with
    | [] => false
    | d :: ds => certify (run M l) s (C b) d.1 d.2.1 d.2.2 && certifyAll s (b :: l) bs ds

/-- The test gives the certificates along a word. -/
theorem isCertified {s : ℤ} (hM : ∀ i x, (M i x).vec = MeyerValue.step s (V i) x.vec)
    (hC : ∀ i, (C i).vec = V i) (l bs : List α) (ds : List (ℤ × Six × ℤ))
    (h : certifyAll M C s l bs ds = true) :
    IsCertified s (l.reverse.map fun i => (s, V i)) (bs.map V)
      (ds.map fun d => (d.1, d.2.1.vec, d.2.2)) := by
  induction bs generalizing l ds with
  | nil =>
    cases ds with
    | nil => trivial
    | cons d ds => cases h
  | cons b bs ih =>
    cases ds with
    | nil => cases h
    | cons d ds =>
      obtain ⟨h₁, h₂⟩ := (Bool.and_eq_true _ _).mp h
      refine ⟨?_, ?_⟩
      · rw [← hC]
        exact isCertificate (actWord_run (s := fun _ => s) hM l) h₁
      · have := ih (b :: l) ds h₂
        rwa [List.reverse_cons, List.map_append] at this

end Six

/-- The certificates for the twelve factors of the chain relation, for a sign. -/
def chainCertificate (s : ℤ) : List (ℤ × (Fin 6 → ℤ) × ℤ) :=
  [(1, ![1, 0, 0, 0, 0, 0], 0), (1, ![0, 0, 0, 1, 0, 0], 0),
    (1, ![-1, s, 0, s, 0, 0], -s), (2, ![-s, -1, 0, 1, 0, 0], -s),
    (3, ![1, s, 0, 2 * s, 0, 0], -s), (4, ![-3, s, 0, 2 * s, 0, 0], -s),
    (5, ![s, -2, 0, 1, 0, 0], -s), (4, ![1, 2 * s, 0, s, 0, 0], -s),
    (3, ![-2, -s, 0, s, 0, 0], -s), (1, ![s, 0, 0, 0, 0, 0], 0),
    (1, ![0, s, 0, 0, 0, 0], 0)]

/-- The letters of the chain relation after the first. -/
def chainLetters : List ℕ := [2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3]

/-- The letters of the mover of the other boundary circle. -/
def otherLetters : List ℕ := [4, 3, 2, 1, 1, 2, 3, 4]

/-- The letters of the movers of the lantern, with their exponents. -/
def lanternLetters : Fin 3 → List (ℤ × ℕ) :=
  ![[(1, 2), (1, 3), (1, 1), (1, 2), (1, 4), (1, 5), (1, 3), (1, 4)],
    [(1, 4), (1, 5), (1, 3), (1, 4)],
    [(-1, 6), (-1, 5), (-1, 4), (-1, 0), (-1, 3), (-1, 2), (-1, 4), (-1, 3), (-1, 5), (-1, 6),
      (-1, 4), (-1, 5), (1, 1), (1, 2), (1, 3), (1, 4)]]

/-- The classes of the curves of the lantern. -/
def lanternVec : Fin 3 → Fin 6 → ℤ :=
  ![![0, 0, 1, 0, 1, 0], ![1, 0, 0, 0, 1, 0], ![1, 0, 1, 0, 1, 0]]

/-- The certificates for the chain relation in six integers. -/
def chainSix (s : ℤ) : List (ℤ × Six × ℤ) :=
  [(1, ⟨1, 0, 0, 0, 0, 0⟩, 0), (1, ⟨0, 0, 0, 1, 0, 0⟩, 0),
    (1, ⟨-1, s, 0, s, 0, 0⟩, -s), (2, ⟨-s, -1, 0, 1, 0, 0⟩, -s),
    (3, ⟨1, s, 0, 2 * s, 0, 0⟩, -s), (4, ⟨-3, s, 0, 2 * s, 0, 0⟩, -s),
    (5, ⟨s, -2, 0, 1, 0, 0⟩, -s), (4, ⟨1, 2 * s, 0, s, 0, 0⟩, -s),
    (3, ⟨-2, -s, 0, s, 0, 0⟩, -s), (1, ⟨s, 0, 0, 0, 0, 0⟩, 0),
    (1, ⟨0, s, 0, 0, 0, 0⟩, 0)]

/-- The classes of the curves of the lantern in six integers. -/
def lanternSix : Fin 3 → Six :=
  ![⟨0, 0, 1, 0, 1, 0⟩, ⟨1, 0, 0, 0, 1, 0⟩, ⟨1, 0, 1, 0, 1, 0⟩]

/-- The finite checks in six integers. -/
theorem checksSix : ∀ s ∈ [(1 : ℤ), -1],
    (Six.certifyAll (Six.move s) Six.curve s [1] chainLetters (chainSix s) &&
      (Six.certifyAll (Six.step s) _root_.id s [⟨1, 0, 1, 0, 0, 0⟩] [⟨-1, 0, -1, 0, 0, 0⟩]
        [(1, ⟨0, 0, 0, -s, 0, 0⟩, -s)] &&
      (Six.certifyAll (Six.step s) _root_.id s [⟨1, 0, 1, 0, 0, 0⟩]
        [⟨1, 0, 0, 0, 1, 0⟩, ⟨0, 0, 1, 0, 1, 0⟩]
        [(1, ⟨0, 1, 0, 0, 0, 0⟩, 0), (1, ⟨0, -1, 0, 0, 0, 1⟩, 0)] &&
      (Six.certifyAll (Six.step s) _root_.id s [⟨1, 0, 0, 0, 0, 0⟩]
        [⟨0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 1, 0, 1, 0⟩]
        [(1, ⟨0, 0, 0, 1, 0, 0⟩, 0), (1, ⟨0, 0, 0, 0, 0, 1⟩, 0),
          (1, ⟨0, s, 0, 2 * s, 0, 3 * s⟩, -s)] &&
      ((Six.run (Six.move s) otherLetters.reverse (Six.curve 0)).same ⟨-1, 0, -1, 0, 0, 0⟩ &&
        (List.finRange 3).all fun k => (Six.run (fun p : ℤ × ℕ => Six.move (p.1 * s) p.2)
          (lanternLetters k).reverse (Six.curve 0)).same (lanternSix k)))))) = true := by
  decide +kernel

/-- The finite checks behind the value. -/
theorem checks : ∀ s ∈ [(1 : ℤ), -1],
    (IsCertified s [(s, curveVec 1)] (chainLetters.map curveVec) (chainCertificate s) ∧
      IsCertified s [(s, curveVec 0)] [![-1, 0, -1, 0, 0, 0]]
        [(1, ![0, 0, 0, -s, 0, 0], -s)] ∧
      IsCertified s [(s, curveVec 0)] [lanternVec 1, lanternVec 0]
        [(1, ![0, 1, 0, 0, 0, 0], 0), (1, ![0, -1, 0, 0, 0, 1], 0)] ∧
      IsCertified s [(s, curveVec 1)] [curveVec 3, curveVec 5, lanternVec 2]
        [(1, ![0, 0, 0, 1, 0, 0], 0), (1, ![0, 0, 0, 0, 0, 1], 0),
          (1, ![0, s, 0, 2 * s, 0, 3 * s], -s)]) ∧
    actWord (otherLetters.map fun i => (s, curveVec i)) (curveVec 0) = ![-1, 0, -1, 0, 0, 0] ∧
    ∀ k, actWord ((lanternLetters k).map fun p => (p.1 * s, curveVec p.2)) (curveVec 0) =
      lanternVec k := by
  intro s hs
  have h := checksSix s hs
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have c1 := Six.isCertified (Six.vec_move s) Six.vec_curve [1] chainLetters (chainSix s) h1
  have c2 := Six.isCertified (V := Six.vec) (Six.vec_step s) (fun _ => rfl) _ _ _ h2
  have c3 := Six.isCertified (V := Six.vec) (Six.vec_step s) (fun _ => rfl) _ _ _ h3
  have c4 := Six.isCertified (V := Six.vec) (Six.vec_step s) (fun _ => rfl) _ _ _ h4
  have c5 := Six.actWord_run (s := fun _ => s) (Six.vec_move s) otherLetters.reverse (Six.curve 0)
  have c6 := fun k => Six.actWord_run (V := fun p : ℤ × ℕ => curveVec p.2)
    (s := fun p : ℤ × ℕ => p.1 * s) (fun p => Six.vec_move (p.1 * s) p.2)
    (lanternLetters k).reverse (Six.curve 0)
  rw [Six.vec_eq h5, List.reverse_reverse, Six.vec_curve] at c5
  refine ⟨⟨c1, ?_, ?_, ?_⟩, c5, fun k => ?_⟩
  · rw [← Six.vec_curve]; exact c2
  · rw [← Six.vec_curve]; exact c3
  · rw [← Six.vec_curve, ← Six.vec_curve, ← Six.vec_curve]; exact c4
  · have := c6 k
    rw [Six.vec_eq (h6 k (List.mem_finRange k)), List.reverse_reverse, Six.vec_curve] at this
    rw [this]
    fin_cases k <;> rfl

/-- A braiding pair of lifts has one value. -/
theorem apply_eq_of_braid [FiniteDimensional ℝ V] (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    (hρ : ∀ g a b, ω (ρ g a) (ρ g b) = ω a b)
    (hn : ∀ a b, n (a * b) = n a + n b + meyerFormSig ω (ρ a) (ρ b)) (hs : s = 1 ∨ s = -1)
    {a a' : E} {b : Fin 6 → ℤ} (ha : ActsAs ω v s b (ρ a)) (h : a * a' * a = a' * a * a') :
    n a' = n a := by
  rw [← apply_conj hω hnd hn hρ hs ha (a * a'),
    show a * a' * a * (a * a')⁻¹ = a' by rw [h]; group]

/-- **The value on the chain defect.**  If the braid and lantern relations hold in `E`, the
function is `4 * s` on the defect of the chain relation. -/
theorem chainDefect_eq [FiniteDimensional ℝ V] (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    (hρ : ∀ g a b, ω (ρ g a) (ρ g b) = ω a b)
    (hn : ∀ a b, n (a * b) = n a + n b + meyerFormSig ω (ρ a) (ρ b))
    (hv : ∀ i j, ω (v i) (v j) = chainGram i j) (hs : s = 1 ∨ s = -1) {y : ℕ → E}
    (hy : ∀ i ≤ 6, ActsAs ω v s (curveVec i) (ρ (y i)))
    (hbraid : ∀ i, 1 ≤ i → i ≤ 5 → y i * y (i + 1) * y i = y (i + 1) * y i * y (i + 1))
    (hbraid₀ : y 0 * y 4 * y 0 = y 4 * y 0 * y 4)
    (hone : ρ ((y 1 * y 2 * y 3) ^ 4 * (y 0 * otherWord y)⁻¹) = 1)
    (hlantern : y 0 * lanternWord y 1 * lanternWord y 0 = y 1 * y 3 * y 5 * lanternWord y 2) :
    n ((y 1 * y 2 * y 3) ^ 4 * (y 0 * otherWord y)⁻¹) = 4 * s := by
  obtain ⟨⟨hC, hO, hL, hR⟩, hother, hlan⟩ := checks s (by rcases hs with rfl | rfl <;> simp)
  set m := n (y 1)
  have hstep : ∀ i, 1 ≤ i → i ≤ 5 → n (y (i + 1)) = n (y i) := fun i h₁ h₂ =>
    apply_eq_of_braid hω hnd hρ hn hs (hy i (by omega)) (hbraid i h₁ h₂)
  have hm : ∀ i ≤ 6, n (y i) = m := by
    intro i hi
    have h2 := hstep 1 le_rfl (by omega)
    have h3 := hstep 2 (by omega) (by omega)
    have h4 := hstep 3 (by omega) (by omega)
    have h5 := hstep 4 (by omega) (by omega)
    have h6 := hstep 5 (by omega) le_rfl
    have h0 := apply_eq_of_braid hω hnd hρ hn hs (hy 0 (by omega)) hbraid₀
    simp only [Nat.reduceAdd] at h2 h3 h4 h5 h6
    interval_cases i <;> omega
  have hothv : ActsAs ω v s ![-1, 0, -1, 0, 0, 0] (ρ (otherWord y)) := by
    have h := actsAs_conj (ρ := ρ) hω hv (hy 0 (by omega))
      (b' := ![-1, 0, -1, 0, 0, 0])
      (otherLetters.map fun i => (y i, s, curveVec i)) (fun p hp => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
        exact hy i (by fin_cases hi <;> omega))
      (by rw [List.map_map]; exact hother)
    simpa [otherWord, otherMover, otherLetters, mul_assoc] using h
  let z : ℤ × ℕ → E × ℤ × (Fin 6 → ℤ) := fun p =>
    (if p.1 = 1 then y p.2 else (y p.2)⁻¹, p.1 * s, curveVec p.2)
  have hlv : ∀ k, ActsAs ω v s (lanternVec k) (ρ (lanternWord y k)) := fun k => by
    have h := actsAs_conj (ρ := ρ) hω hv (hy 0 (by omega)) (b' := lanternVec k)
        ((lanternLetters k).map z) (fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        have hq' : (q.1 = 1 ∨ q.1 = -1) ∧ q.2 ≤ 6 := (show ∀ k, ∀ q ∈ lanternLetters k,
          (q.1 = 1 ∨ q.1 = -1) ∧ q.2 ≤ 6 by decide) k q hq
        rcases hq'.1 with e | e <;> simp only [z, e]
        · simpa using hy q.2 hq'.2
        · simpa using actsAs_inv (ρ := ρ) hω (hy q.2 hq'.2))
      (by rw [List.map_map]; exact hlan k)
    fin_cases k <;>
      simpa [lanternWord, shiftMover, skipMover, widenMover, lanternLetters, z, mul_assoc] using h
  have hconj : ∀ g, n (g * y 0 * g⁻¹) = m := fun g =>
    (apply_conj hω hnd hn hρ hs (hy 0 (by omega)) g).trans (hm 0 (by omega))
  have hlm : ∀ k, n (lanternWord y k) = m := fun k => by fin_cases k <;> exact hconj _
  have hotm : n (otherWord y) = m := hconj _
  have hC' := apply_prod_of_certified (m := m) hω hn hv hs
    (chainLetters.map fun i => (y i, curveVec i)) [(y 1, curveVec 1)] (chainCertificate s)
    (fun p hp => by
      rcases List.mem_append.1 hp with hp | hp
      · rw [List.mem_singleton.1 hp]; exact hy 1 (by omega)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
        exact hy i (by fin_cases hi <;> omega))
    (fun p hp => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
      exact hm i (by fin_cases hi <;> omega))
    (by rw [List.map_map]; exact hC)
  have hO' := apply_prod_of_certified (m := m) hω hn hv hs
    [(otherWord y, ![-1, 0, -1, 0, 0, 0])] [(y 0, curveVec 0)] _
    (by simp [hothv, hy 0 (by omega)]) (by simp [hotm]) hO
  have hL' := apply_prod_of_certified (m := m) hω hn hv hs
    [(lanternWord y 1, lanternVec 1), (lanternWord y 0, lanternVec 0)] [(y 0, curveVec 0)] _
    (by simp [hlv, hy 0 (by omega)]) (by simp [hlm]) hL
  have hR' := apply_prod_of_certified (m := m) hω hn hv hs
    [(y 3, curveVec 3), (y 5, curveVec 5), (lanternWord y 2, lanternVec 2)]
    [(y 1, curveVec 1)] _
    (by simp [hlv, hy 1 (by omega), hy 3 (by omega), hy 5 (by omega)])
    (by simp [hlm, hm 3 (by omega), hm 5 (by omega)]) hR
  simp only [List.map_cons, List.map_nil, List.singleton_append, List.prod_cons, List.prod_nil,
    mul_one, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil, chainCertificate,
    chainLetters, hm 0 (by omega)] at hC' hO' hL' hR'
  have e : (y 1 * y 2 * y 3) ^ 4 =
        y 1 * (y 2 * (y 3 * (y 1 * (y 2 * (y 3 * (y 1 * (y 2 * (y 3 * (y 1 * (y 2 * y 3)))))))))) :=
      by
    simp [pow_succ, mul_assoc]
  rw [← e] at hC'
  rw [← mul_assoc, hlantern, mul_assoc, mul_assoc] at hL'
  rw [hL'] at hR'
  have hsig : meyerFormSig ω (ρ ((y 1 * y 2 * y 3) ^ 4 * (y 0 * otherWord y)⁻¹))
      (ρ (y 0 * otherWord y)) = 0 := by
    have hz : ρ ((y 1 * y 2 * y 3) ^ 4 * (y 0 * otherWord y)⁻¹) = 1 := hone
    rw [hz, meyerFormSig_one_left]
  have h := hn ((y 1 * y 2 * y 3) ^ 4 * (y 0 * otherWord y)⁻¹) (y 0 * otherWord y)
  rw [inv_mul_cancel_right, hsig, hC', hO'] at h
  push_cast at h hR'
  omega

end FurtherProofs.DInvariant.Surface.Wajnryb.MeyerValue
