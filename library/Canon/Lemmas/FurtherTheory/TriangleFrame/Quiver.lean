/-
The form of the quiver of a triangle in the coordinates of the lattice.
-/
import Canon.Lemmas.QuantumTrace.SLn.TransportEval
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.QuantumTrace.SLn.TriangleMap.Basic

/-!
# The quiver of a face in the lattice of the triangle

Seen from the side `a`, a small vertex `b` of a triangle is the lattice point
`(n - b (a + 2), b a)`.  On a surface none of whose sides are glued, the monomials of the functions
of the small vertices of one face multiply like those of the lattice.

## Main results

* `FurtherTheory.TriangleFrame.sum_triangleQuiver`: the form of the quiver is that of the lattice.
* `FurtherTheory.TriangleFrame.isMonomialFamily_faceMonomial`: the monomials of a face.
-/

open Finset Surface SLnTriangle

namespace FurtherTheory.TriangleFrame

variable {n : ℕ}

/-- The sums of `1` and `2` modulo three. -/
theorem add_one_add (a : Fin 3) :
    a + 1 + 1 = a + 2 ∧ a + 1 + 2 = a ∧ a + 2 + 1 = a ∧ a + 2 + 2 = a + 1 := by
  revert a
  decide

/-- The coordinates of a small vertex add up to `n`. -/
theorem coord_sum (a : Fin 3) (v : SmallVertex n) :
    (v.1 a : ℕ) + v.1 (a + 1) + v.1 (a + 2) = n := by
  have h := v.2
  fin_cases a <;> simp <;> omega

/-- A small vertex with given coordinates. -/
theorem exists_smallVertex (a : Fin 3) {x y z : ℕ} (hx : x < n) (hy : y < n) (hz : z < n)
    (h : x + y + z = n) :
    ∃ v : SmallVertex n, (v.1 a : ℕ) = x ∧ (v.1 (a + 1) : ℕ) = y ∧ (v.1 (a + 2) : ℕ) = z := by
  fin_cases a
  · exact ⟨⟨![⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩], h⟩, rfl, rfl, rfl⟩
  · exact ⟨⟨![⟨z, hz⟩, ⟨x, hx⟩, ⟨y, hy⟩], by simp; omega⟩, rfl, rfl, rfl⟩
  · exact ⟨⟨![⟨y, hy⟩, ⟨z, hz⟩, ⟨x, hx⟩], by simp; omega⟩, rfl, rfl, rfl⟩

/-- Small vertices with equal coordinates coincide. -/
theorem smallVertex_ext (a : Fin 3) {v w : SmallVertex n} (h : (v.1 a : ℕ) = w.1 a)
    (h' : (v.1 (a + 2) : ℕ) = w.1 (a + 2)) : v = w := by
  have hv := coord_sum a v
  have hw := coord_sum a w
  refine Subtype.ext (funext fun c => Fin.ext ?_)
  obtain rfl | rfl | rfl := (by decide : ∀ a c : Fin 3, a = c ∨ a + 1 = c ∨ a + 2 = c) a c <;> omega

/-- A sum over the arrows parallel to one side is a sum over the small triangles `(m, j)`, for a
map `e` from the starts of the arrows to the small triangles. -/
theorem sum_isArrow (d : Fin 3) (e : SmallVertex n → (_ : ℕ) × ℕ)
    (H : SmallVertex n → SmallVertex n → ℤ) (G : ℕ → ℕ → ℤ)
    (he : ∀ v w v' w', v.IsArrow d w → v'.IsArrow d w' → e v = e v' → v = v')
    (hH : ∀ v w, v.IsArrow d w → (e v).2 ≤ (e v).1 ∧ (e v).1 < n ∧ H v w = G (e v).1 (e v).2)
    (hG : ∀ m j, j ≤ m → m < n → G m j ≠ 0 → ∃ v w, v.IsArrow d w ∧ e v = ⟨m, j⟩) :
    ∑ v : SmallVertex n, ∑ w : SmallVertex n, (if v.IsArrow d w then H v w else 0) =
      ∑ m ∈ range n, ∑ j ∈ range (m + 1), G m j := by
  rw [← sum_product', ← sum_filter, sum_sigma']
  refine sum_of_injOn (fun p => e p.1) ?_ ?_ ?_ fun p hp => (hH p.1 p.2 (mem_filter.1 hp).2).2.2
  · rintro ⟨v, w⟩ h ⟨v', w'⟩ h' hvv
    have h : v.IsArrow d w := (mem_filter.1 h).2
    have h' : v'.IsArrow d w' := (mem_filter.1 h').2
    obtain rfl : v = v' := he v w v' w' h h' hvv
    have h1 := coord_sum d w
    have h2 := coord_sum d w'
    obtain ⟨a1, a2, a3⟩ := h
    obtain ⟨b1, b2, b3⟩ := h'
    exact congrArg (Prod.mk v) (smallVertex_ext d (by omega) (by omega))
  · rintro ⟨v, w⟩ h
    have := hH v w (mem_filter.1 h).2
    simp only [mem_coe, mem_sigma, mem_range]
    omega
  · rintro ⟨m, j⟩ h hn
    rw [mem_sigma, mem_range, mem_range] at h
    by_contra hne
    obtain ⟨v, w, hvw, hv⟩ := hG m j (Nat.lt_succ_iff.1 h.2) h.1 hne
    exact hn ⟨(v, w), by simp [hvw], hv⟩

/-- **The form of the quiver of a triangle is that of the lattice** of the points `(m, j)`, seen
from the side `a`. -/
theorem sum_triangleQuiver (a : Fin 3) {k k' : ℕ → ℕ → ℤ} (hk : VanishesAtCorners n k)
    (hk' : VanishesAtCorners n k') :
    ∑ v : SmallVertex n, ∑ w : SmallVertex n, triangleQuiver v w *
      k (n - v.1 (a + 2)) (v.1 a) * k' (n - w.1 (a + 2)) (w.1 a) = form n k k' := by
  obtain ⟨h1, h2, h3, h4⟩ := add_one_add a
  obtain ⟨k0, k1, k2⟩ := hk
  obtain ⟨l0, l1, l2⟩ := hk'
  let K : SmallVertex n → ℤ := fun v => k (n - v.1 (a + 2)) (v.1 a)
  let L : SmallVertex n → ℤ := fun v => k' (n - v.1 (a + 2)) (v.1 a)
  let S : Fin 3 → ℤ := fun d => ∑ v : SmallVertex n, ∑ w : SmallVertex n,
    if v.IsArrow d w then v.weight d * (K v * L w - L v * K w) else 0
  have hS : ∑ v : SmallVertex n, ∑ w : SmallVertex n, triangleQuiver v w * K v * L w =
      ∑ d, S d := by
    let A : SmallVertex n → SmallVertex n → ℤ := fun v w =>
      ∑ d : Fin 3, if v.IsArrow d w then v.weight d else 0
    have hA : ∑ d, S d = ∑ v, ∑ w, A v w * (K v * L w - L v * K w) := by
      rw [sum_comm]
      refine sum_congr rfl fun v _ => sum_comm.trans (sum_congr rfl fun w _ => ?_)
      simp only [A, sum_mul, ite_mul, zero_mul]
    have hc : ∑ v, ∑ w, A w v * (K v * L w) = ∑ v, ∑ w, A v w * (L v * K w) :=
      sum_comm.trans (sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring)
    simp only [hA, triangleQuiver, sum_sub_distrib, sub_mul, mul_sub, mul_assoc]
    exact congrArg _ hc
  have hS' : ∑ d, S d = S a + S (a + 1) + S (a + 2) := by
    rw [← Equiv.sum_comp (Equiv.addLeft a), Fin.sum_univ_three]
    simp
  have e0 : S a = ∑ m ∈ range n, ∑ j ∈ range (m + 1), lineWeight n m *
      (k (m + 1) (j + 1) * k' (m + 1) j - k' (m + 1) (j + 1) * k (m + 1) j) := by
    refine sum_isArrow a (fun v => ⟨n - 1 - v.1 (a + 2), v.1 a - 1⟩) _ _ ?_ ?_ ?_
    · rintro v w v' w' ⟨h, -, -⟩ ⟨h', -, -⟩ he
      simp only [Sigma.mk.injEq, heq_eq_eq] at he
      have := coord_sum a v
      have := coord_sum a v'
      exact smallVertex_ext a (by omega) (by omega)
    · rintro v w ⟨h, -, h'⟩
      have := coord_sum a v
      have hv : ∀ f : ℕ → ℕ → ℤ, f (n - v.1 (a + 2)) (v.1 a) =
          f (n - 1 - v.1 (a + 2) + 1) (v.1 a - 1 + 1) := fun f => congrArg₂ f (by omega) (by omega)
      have hw : ∀ f : ℕ → ℕ → ℤ, f (n - w.1 (a + 2)) (w.1 a) =
          f (n - 1 - v.1 (a + 2) + 1) (v.1 a - 1) := fun f => congrArg₂ f (by omega) (by omega)
      refine ⟨by simp; omega, by simp; omega, ?_⟩
      simp only [K, L, hv, hw]
      refine congrArg (· * _) ?_
      simp only [SmallVertex.weight, lineWeight]
      exact if_congr (by omega) rfl rfl
    · intro m j hj hm hne
      have hj' : j + 1 < n := by
        by_contra h
        obtain ⟨rfl, rfl⟩ : m + 1 = n ∧ j = m := by omega
        simp [k2, l2] at hne
      have hm' : m - j + 1 < n := by
        by_contra h
        obtain ⟨rfl, rfl⟩ : m + 1 = n ∧ j = 0 := by omega
        simp [k1, l1] at hne
      obtain ⟨v, v0, v1, v2⟩ := exists_smallVertex a (x := j + 1) (y := m - j) (z := n - 1 - m)
        hj' (by omega) (by omega) (by omega)
      obtain ⟨w, w0, w1, w2⟩ := exists_smallVertex a (x := j) (y := m - j + 1) (z := n - 1 - m)
        (by omega) hm' (by omega) (by omega)
      refine ⟨v, w, ⟨by omega, by omega, by omega⟩, ?_⟩
      simp only [Sigma.mk.injEq, heq_eq_eq]
      omega
  have e1 : S (a + 1) = ∑ m ∈ range n, ∑ j ∈ range (m + 1), leftWeight j *
      (k (m + 1) j * k' m j - k' (m + 1) j * k m j) := by
    refine sum_isArrow (a + 1) (fun v => ⟨n - 1 - v.1 (a + 2), v.1 a⟩) _ _ ?_ ?_ ?_
    · intro v w v' w' _ _ he
      simp only [Sigma.mk.injEq, heq_eq_eq] at he
      exact smallVertex_ext a he.2 (by omega)
    · rintro v w ⟨h, h', h''⟩
      rw [h1] at h'
      rw [h2] at h''
      have := coord_sum a v
      have hv : ∀ f : ℕ → ℕ → ℤ, f (n - v.1 (a + 2)) (v.1 a) =
          f (n - 1 - v.1 (a + 2) + 1) (v.1 a) := fun f => congrArg₂ f (by omega) rfl
      have hw : ∀ f : ℕ → ℕ → ℤ, f (n - w.1 (a + 2)) (w.1 a) =
          f (n - 1 - v.1 (a + 2)) (v.1 a) := fun f => congrArg₂ f (by omega) h''
      refine ⟨by simp; omega, by simp; omega, ?_⟩
      simp only [K, L, hv, hw, SmallVertex.weight, h2]
      rfl
    · intro m j hj hm hne
      have hm' : m - j + 1 < n := by
        by_contra h
        obtain ⟨rfl, rfl⟩ : m + 1 = n ∧ j = 0 := by omega
        simp [k1, l1] at hne
      have hm0 : 0 < m := by
        by_contra h
        obtain ⟨rfl, rfl⟩ : m = 0 ∧ j = 0 := by omega
        simp [k0, l0] at hne
      obtain ⟨v, v0, v1, v2⟩ := exists_smallVertex a (x := j) (y := m - j + 1) (z := n - 1 - m)
        (by omega) hm' (by omega) (by omega)
      obtain ⟨w, w0, w1, w2⟩ := exists_smallVertex (n := n) a (x := j) (y := m - j) (z := n - m)
        (by omega) (by omega) (by omega) (by omega)
      refine ⟨v, w, ⟨by omega, by rw [h1]; omega, by rw [h2]; omega⟩, ?_⟩
      simp only [Sigma.mk.injEq, heq_eq_eq]
      omega
  have e2 : S (a + 2) = ∑ m ∈ range n, ∑ j ∈ range (m + 1), bottomWeight m j *
      (k m j * k' (m + 1) (j + 1) - k' m j * k (m + 1) (j + 1)) := by
    refine sum_isArrow (a + 2) (fun v => ⟨n - v.1 (a + 2), v.1 a⟩) _ _ ?_ ?_ ?_
    · intro v w v' w' _ _ he
      simp only [Sigma.mk.injEq, heq_eq_eq] at he
      exact smallVertex_ext a he.2 (by omega)
    · rintro v w ⟨h, h', h''⟩
      rw [h3] at h'
      have := coord_sum a v
      have hw : ∀ f : ℕ → ℕ → ℤ, f (n - w.1 (a + 2)) (w.1 a) =
          f (n - v.1 (a + 2) + 1) (v.1 a + 1) := fun f => congrArg₂ f (by omega) h'
      refine ⟨by simp; omega, by simp; omega, ?_⟩
      simp only [K, L, hw, SmallVertex.weight, bottomWeight, h4]
      exact congrArg (· * _) (if_congr (by omega) rfl rfl)
    · intro m j hj hm hne
      have hj' : j + 1 < n := by
        by_contra h
        obtain ⟨rfl, rfl⟩ : m + 1 = n ∧ j = m := by omega
        simp [k2, l2] at hne
      have hm0 : 0 < m := by
        by_contra h
        obtain ⟨rfl, rfl⟩ : m = 0 ∧ j = 0 := by omega
        simp [k0, l0] at hne
      obtain ⟨v, v0, v1, v2⟩ := exists_smallVertex (n := n) a (x := j) (y := m - j) (z := n - m)
        (by omega) (by omega) (by omega) (by omega)
      obtain ⟨w, w0, w1, w2⟩ := exists_smallVertex a (x := j + 1) (y := m - j) (z := n - 1 - m)
        hj' (by omega) (by omega) (by omega)
      refine ⟨v, w, ⟨by omega, by rw [h3]; omega, by rw [h4]; omega⟩, ?_⟩
      simp only [Sigma.mk.injEq, heq_eq_eq]
      omega
  rw [hS, hS', e0, e1, e2]
  simp only [form, strip, ← sum_add_distrib]
  exact sum_congr rfl fun m _ => sum_congr rfl fun j _ => by ring

/-! ### The monomials of a face -/

/-- The lattice point of a small vertex, seen from the side `a`. -/
def sidePoint (a : Fin 3) (b : SmallVertex n) : Point n :=
  ⟨(n - b.1 (a + 2), b.1 a), by
    have := coord_sum a b
    omega⟩

section Face

variable {D : Type*} [TopologicalSpace D] {F E : Type*} [Fintype F] {τ : IdealTriangulation D F E}

omit [Fintype F] in
/-- When no two sides are glued, small vertices of the faces are different points. -/
theorem smallVertex_eq_iff (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2)
    {f g : F} {b c : SmallVertex n} : τ.smallVertex f b = τ.smallVertex g c ↔ f = g ∧ b = c := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by rw [h, h']⟩
  obtain ⟨hf, h⟩ | ⟨k, l, hne, h, -⟩ := τ.faceMap_eq_faceMap_iff.1 (congrArg Subtype.val h)
  · refine ⟨hf, Subtype.ext (funext fun k => Fin.ext ?_)⟩
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (b.1 k).pos.ne'
    have := congrFun (congrArg Subtype.val h) k
    exact_mod_cast (div_left_inj' hn).1 this
  · exact absurd (hinj h) hne

/-- When no two sides are glued, the form of the surface on functions of the small vertices of one
face is the form of its quiver. -/
theorem nForm_triangleExponent (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2)
    (f : F) (k k' : SmallVertex n → ℤ) :
    τ.nForm n (Skein.triangleExponent τ f k) (Skein.triangleExponent τ f k') =
      ∑ v : SmallVertex n, ∑ w : SmallVertex n, triangleQuiver v w * k v * k' w := by
  classical
  have hval : ∀ (k : SmallVertex n → ℤ) (g : F) (v : SmallVertex n),
      Skein.triangleExponent τ f k (τ.smallVertex g v) = if f = g then k v else 0 := by
    intro k g v
    simp only [Skein.triangleExponent, smallVertex_eq_iff hinj]
    split_ifs with h <;> simp [h]
  show ∑ g : F, ∑ v : SmallVertex n, ∑ w : SmallVertex n, _ = _
  rw [Fintype.sum_eq_single f]
  · simp only [hval, if_true]
  · intro g hg
    simp only [hval, if_neg hg.symm, mul_zero, sum_const_zero]

/-- The monomial of a function of the lattice points of the face `f`, seen from the side `a`. -/
noncomputable def faceMonomial {R : Type*} [CommRing R] (w : Rˣ) (τ : IdealTriangulation D F E)
    (f : F) (a : Fin 3) (k : Point n → ℤ) : Skein.FockGoncharovTorus R w τ n :=
  Skein.QuantumTorus.e w (τ.nForm n) (Skein.triangleExponent τ f fun b => k (sidePoint a b))

/-- When no two sides are glued, the monomials of a face multiply like those of the lattice. -/
theorem isMonomialFamily_faceMonomial {R : Type*} [CommRing R] (w : Rˣ)
    (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (f : F) (a : Fin 3) :
    IsMonomialFamily n w (faceMonomial w τ f a) := by
  have hadd : ∀ k k' : SmallVertex n → ℤ, Skein.triangleExponent τ f k +
      Skein.triangleExponent τ f k' = Skein.triangleExponent τ f (k + k') := fun k k' => by
    funext v
    simp only [Skein.triangleExponent, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun b _ => by split_ifs <;> simp
  refine ⟨?_, fun k k' hk hk' => ?_⟩
  · have : Skein.triangleExponent τ f (0 : SmallVertex n → ℤ) = 0 := by
      simpa using hadd 0 0
    exact (congrArg _ this).trans Skein.QuantumTorus.e_zero
  · have hext : ∀ (k : Point n → ℤ) (v : SmallVertex n),
        extend n k (n - v.1 (a + 2)) (v.1 a) = k (sidePoint a v) := fun k v =>
      dif_pos (sidePoint a v).2
    have h := sum_triangleQuiver a hk hk'
    simp only [hext] at h
    simp only [faceMonomial]
    rw [Skein.QuantumTorus.e_mul_e, nForm_triangleExponent hinj, h, hadd]
    rfl

end Face

end FurtherTheory.TriangleFrame
