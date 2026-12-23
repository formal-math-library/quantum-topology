import Canon.Cluster.MTriangulationQuiver
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# The matrix of an `m`-triangulation, face by face

Two vertices of the faces give the same inner vertex exactly when they lie at the same point of
the surface. So the exchange matrix between two inner vertices is a sum over the faces. The half
arrows along the sides cancel between inner vertices, so its double is the amalgamation of the
matrices of the triangles.

* `GarsideBaxter.DonaldsonThomas.mk_eq_mk_iff`: when two vertices of faces are one inner vertex.
* `GarsideBaxter.DonaldsonThomas.mTriangulationExchange_apply`: the matrix as a sum over faces.
* `GarsideBaxter.DonaldsonThomas.mTriangulationExchange_skew`: skew-symmetry.
* `GarsideBaxter.DonaldsonThomas.triangleMatrix_eq`: the matrix of one triangle.
* `GarsideBaxter.DonaldsonThomas.sum_sideArrow_eq_zero`: the arrows along the sides cancel.
-/

open Cluster

namespace GarsideBaxter.DonaldsonThomas

variable {S F E : Type*} [TopologicalSpace S] (T : Surface.IdealTriangulation S F E) {m : ℕ}

/-- The barycentric coordinates of a vertex of a face are its weights divided by `m`. -/
theorem point_toSmallVertex (p : TriangleVertex m) (k : Fin 3) :
    (p.toSmallVertex.point : Fin 3 → ℝ) k = (faceWeight p k : ℝ) / m := by
  fin_cases k <;> rfl

/-- A vertex of a face is determined by its weights. -/
theorem ext_faceWeight {p r : TriangleVertex m} (h : ∀ k, faceWeight p k = faceWeight r k) :
    p = r :=
  TriangleVertex.ext (h 0) (h 2) (h 1)

/-- The vertices of the faces at a point of the surface. -/
theorem smallVertex_eq_smallVertex_iff {a b : F × TriangleVertex m} :
    T.smallVertex a.1 a.2.toSmallVertex = T.smallVertex b.1 b.2.toSmallVertex ↔
      a = b ∨ VertexGlued T.side m a b := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := a.2.x_lt; omega)
  simp only [Subtype.ext_iff, Surface.IdealTriangulation.smallVertex, T.faceMap_eq_faceMap_iff,
    Surface.SideGlued, VertexGlued, point_toSmallVertex, div_left_inj' hm, div_eq_zero_iff, hm,
    or_false, Nat.cast_inj, Nat.cast_eq_zero, funext_iff]
  refine or_congr ?_ Iff.rfl
  constructor
  · exact fun h => Prod.ext h.1 (ext_faceWeight h.2)
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

/-- Two vertices of faces name one vertex of the triangulated surface exactly when they are equal
or glued. -/
theorem mk_eq_mk_iff {a b : F × TriangleVertex m} :
    Quot.mk (VertexGlued T.side m) a = Quot.mk (VertexGlued T.side m) b ↔
      a = b ∨ VertexGlued T.side m a b := by
  refine ⟨fun h => (smallVertex_eq_smallVertex_iff T).1 ?_, ?_⟩
  · exact congrArg
      (Quot.lift (fun a : F × TriangleVertex m => T.smallVertex a.1 a.2.toSmallVertex)
        fun _ _ h => (smallVertex_eq_smallVertex_iff T).2 (Or.inr h)) h
  · rintro (rfl | h)
    exacts [rfl, Quot.sound h]

open Classical in
/-- The weight of an inner vertex at the point of a vertex of a face. -/
theorem weight_smallVertex (u : InnerVertex T.side m) (f : F) (p : TriangleVertex m) :
    u.weight T (T.smallVertex f p.toSmallVertex) =
      if Quot.mk _ (f, p) = u.1 then 1 else 0 := by
  rw [InnerVertex.weight, Set.indicator_apply]
  refine if_congr ⟨?_, fun h => ⟨(f, p), h, rfl⟩⟩ rfl rfl
  rintro ⟨a, ha, h⟩
  rw [← (mk_eq_mk_iff T).2 ((smallVertex_eq_smallVertex_iff T (a := a) (b := (f, p))).1 h)]
  exact ha

/-- The vertices of a face are its small vertices. -/
def toSmallVertexEquiv (m : ℕ) : TriangleVertex m ≃ Surface.SmallVertex m where
  toFun := TriangleVertex.toSmallVertex
  invFun b := .of (b.1 0) (b.1 2) (b.1 1)
    ⟨by have := b.2; omega, (b.1 0).isLt, (b.1 2).isLt, (b.1 1).isLt⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext <| funext fun k => by fin_cases k <;> rfl

open Classical in
/-- **The exchange matrix, face by face.** -/
theorem mTriangulationExchange_apply [Fintype F] (u w : InnerVertex T.side m) :
    mTriangulationExchange T m u w = ∑ f, ∑ p : TriangleVertex m, ∑ r : TriangleVertex m,
      if Quot.mk _ (f, p) = u.1 ∧ Quot.mk _ (f, r) = w.1 then
        Surface.triangleExchange p.toSmallVertex r.toSmallVertex else 0 := by
  simp only [mTriangulationExchange, Surface.IdealTriangulation.exchangeForm, Matrix.of_apply,
    AddMonoidHom.mk'_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← (toSmallVertexEquiv m).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← (toSmallVertexEquiv m).sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show toSmallVertexEquiv m p = p.toSmallVertex from rfl,
    show toSmallVertexEquiv m r = r.toSmallVertex from rfl, weight_smallVertex,
    weight_smallVertex]
  split_ifs <;> simp_all

open Classical in
/-- **The exchange matrix is skew-symmetric.** -/
theorem mTriangulationExchange_skew [Fintype F] (u w : InnerVertex T.side m) :
    mTriangulationExchange T m u w = -mTriangulationExchange T m w u := by
  simp only [mTriangulationExchange_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  by_cases h : Quot.mk (VertexGlued T.side m) (f, r) = u.1 ∧
      Quot.mk (VertexGlued T.side m) (f, p) = w.1
  · rw [if_pos h, if_pos h.symm]
    simp only [Surface.triangleExchange, ← Finset.sum_neg_distrib, neg_sub]
  · rw [if_neg h, if_neg (fun h' => h h'.symm), neg_zero]

/-- The half arrow along the side `k`: `1` from a vertex of it to the next one towards the
corner `k + 1`, with sign. -/
def sideArrow (k : Fin 3) (p r : TriangleVertex m) : ℤ :=
  if faceWeight p (k + 2) = 0 ∧ faceWeight r (k + 2) = 0 then
    (if faceWeight r k + 1 = faceWeight p k then 1 else 0) -
      if faceWeight p k + 1 = faceWeight r k then 1 else 0
  else 0

/-- Reversing a side changes the sign of its half arrows. -/
theorem sideArrow_of_glued {k l : Fin 3} {p r p' r' : TriangleVertex m}
    (hp : faceWeight p (k + 2) = 0) (hr : faceWeight r (k + 2) = 0)
    (hp' : faceWeight p' (l + 2) = 0) (hr' : faceWeight r' (l + 2) = 0)
    (h₁ : faceWeight p' l = faceWeight p (k + 1)) (h₂ : faceWeight r' l = faceWeight r (k + 1)) :
    sideArrow l p' r' = -sideArrow k p r := by
  have hsum : ∀ (q : TriangleVertex m) (j : Fin 3),
      faceWeight q j + faceWeight q (j + 1) + faceWeight q (j + 2) = m := fun q j => by
    have := q.sum_eq
    fin_cases j <;> simp [faceWeight] <;> omega
  have e₁ := hsum p k
  have e₂ := hsum r k
  simp only [sideArrow, hp, hr, hp', hr', and_self, if_true]
  split_ifs <;> omega

/-- The weights of a vertex at three corners in turn add up to `m`. -/
theorem sum_faceWeight (p : TriangleVertex m) (k : Fin 3) :
    faceWeight p k + faceWeight p (k + 1) + faceWeight p (k + 2) = m := by
  have := p.sum_eq
  fin_cases k <;> simp [faceWeight] <;> omega

/-- No weight is `m`. -/
theorem faceWeight_lt (p : TriangleVertex m) (k : Fin 3) : faceWeight p k < m := by
  have := p.valid
  fin_cases k <;> simp [faceWeight] <;> omega

/-- The vertex of the side `k` with the weights `a` and `b` at its two ends. -/
def sideVertex {a b : ℕ} (h : a + b = m ∧ a < m ∧ b < m) : Fin 3 → TriangleVertex m
  | 0 => .of a 0 b (by omega)
  | 1 => .of 0 b a (by omega)
  | 2 => .of b a 0 (by omega)

/-- Its weights. -/
theorem faceWeight_sideVertex {a b : ℕ} (h : a + b = m ∧ a < m ∧ b < m) (k : Fin 3) :
    faceWeight (sideVertex h k) k = a ∧ faceWeight (sideVertex h k) (k + 1) = b ∧
      faceWeight (sideVertex h k) (k + 2) = 0 := by
  fin_cases k <;> simp [sideVertex, faceWeight]

/-- Two vertices of one side with the same weight at its start are equal. -/
theorem eq_of_mem_side {p r : TriangleVertex m} {k : Fin 3} (hp : faceWeight p (k + 2) = 0)
    (hr : faceWeight r (k + 2) = 0) (h : faceWeight p k = faceWeight r k) : p = r := by
  refine ext_faceWeight fun j => ?_
  have := sum_faceWeight p k
  have := sum_faceWeight r k
  have : j = k ∨ j = k + 1 ∨ j = k + 2 := by fin_cases j <;> fin_cases k <;> simp
  rcases this with rfl | rfl | rfl <;> omega

/-- The weighted arrow of the quiver of a triangle, direction by direction. -/
theorem triangleArrow_eq (p r : TriangleVertex m) :
    triangleArrow r p = ∑ k : Fin 3,
      if faceWeight r k + 1 = faceWeight p k ∧ faceWeight r (k + 1) = faceWeight p (k + 1) + 1 ∧
        faceWeight r (k + 2) = faceWeight p (k + 2) then
        (if faceWeight p (k + 2) = 0 then 1 else 2) else 0 := by
  obtain ⟨a, b, c, hp⟩ := p
  obtain ⟨a', b', c', hr⟩ := r
  simp only [triangleArrow, Fin.sum_univ_three, faceWeight, show (0 : Fin 3) + 1 = 1 from rfl,
    show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have key : ∀ (A A₀ A₁ A₂ : Prop) [Decidable A] [Decidable A₀] [Decidable A₁] [Decidable A₂]
      (x y₀ y₁ y₂ : ℤ), (A ↔ A₀ ∨ A₁ ∨ A₂) → ¬(A₀ ∧ A₁) → ¬(A₀ ∧ A₂) → ¬(A₁ ∧ A₂) →
      (A₀ → x = y₀) → (A₁ → x = y₁) → (A₂ → x = y₂) →
      (if A then x else 0) =
        ((if A₀ then y₀ else 0) + if A₁ then y₁ else 0) + if A₂ then y₂ else 0 := by
    intros
    split_ifs <;> simp_all
  refine key _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (fun h => if_congr ?_ rfl rfl)
    (fun h => if_congr ?_ rfl rfl) (fun h => if_congr ?_ rfl rfl) <;> omega

/-- The matrix of a triangle is twice that of its inner arrows and the half arrows of its
sides. -/
theorem triangleMatrix_eq (p r : TriangleVertex m) :
    triangleMatrix m p r =
      2 * Surface.triangleExchange p.toSmallVertex r.toSmallVertex + ∑ k, sideArrow k p r := by
  have hw : ∀ (q : TriangleVertex m) (k : Fin 3), (q.toSmallVertex.1 k : ℕ) = faceWeight q k :=
    fun q k => by fin_cases k <;> rfl
  rw [triangleMatrix_apply, triangleArrow_eq p r, triangleArrow_eq r p, Surface.triangleExchange,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Surface.SmallVertex.IsArrow, hw, sideArrow]
  have := sum_faceWeight p k
  have := sum_faceWeight r k
  split_ifs <;> omega

open Classical in
/-- The half arrows along the sides cancel between two vertices of which one is inner: the
other end of such an arrow is on the same edge. -/
theorem sum_sideArrow_eq_zero [Fintype F] {a b : Quot (VertexGlued T.side m)}
    (h : (∃ u : InnerVertex T.side m, u.1 = a) ∨ ∃ w : InnerVertex T.side m, w.1 = b) :
    ∑ f, ∑ p : TriangleVertex m, ∑ r : TriangleVertex m,
      (if Quot.mk _ (f, p) = a ∧ Quot.mk _ (f, r) = b then ∑ k, sideArrow k p r else 0) =
        (0 : ℤ) := by
  let C := (F × Fin 3) × TriangleVertex m × TriangleVertex m
  let φ : C → ℤ := fun x =>
    if Quot.mk _ (x.1.1, x.2.1) = a ∧ Quot.mk _ (x.1.1, x.2.2) = b then
      sideArrow x.1.2 x.2.1 x.2.2 else 0
  suffices hsum : ∑ x : C, φ x = 0 by
    refine Eq.trans ?_ hsum
    simp only [C, φ, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm (γ := Fin 3)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm (γ := Fin 3)]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hc : Quot.mk _ (f, p) = a ∧ Quot.mk _ (f, r) = b <;> simp [hc]
  -- the reversed half arrow on the other side of the same edge
  let IsMate : C → C → Prop := fun x y => y.1 ≠ x.1 ∧ T.side y.1.1 y.1.2 = T.side x.1.1 x.1.2 ∧
    faceWeight x.2.1 (x.1.2 + 2) = 0 ∧ faceWeight x.2.2 (x.1.2 + 2) = 0 ∧
    faceWeight y.2.1 (y.1.2 + 2) = 0 ∧ faceWeight y.2.2 (y.1.2 + 2) = 0 ∧
    faceWeight y.2.1 y.1.2 = faceWeight x.2.1 (x.1.2 + 1) ∧
    faceWeight y.2.2 y.1.2 = faceWeight x.2.2 (x.1.2 + 1)
  have huniq : ∀ x y z, IsMate x y → IsMate x z → y = z := by
    rintro x y z ⟨hy, hys, -, -, y₁, y₂, y₃, y₄⟩ ⟨hz, hzs, -, -, z₁, z₂, z₃, z₄⟩
    rcases T.side_le_two y.1 x.1 z.1 hys hzs.symm with h | h | h
    · exact absurd h hy
    · exact absurd h.symm hz
    · refine Prod.ext h (Prod.ext (eq_of_mem_side y₁ (h ▸ z₁) ?_) (eq_of_mem_side y₂ (h ▸ z₂) ?_))
      · rw [y₃, h, z₃]
      · rw [y₄, h, z₄]
  have hsymm : ∀ x y, IsMate x y → IsMate y x := by
    rintro x y ⟨hy, hys, x₁, x₂, y₁, y₂, y₃, y₄⟩
    refine ⟨hy.symm, hys.symm, y₁, y₂, x₁, x₂, ?_, ?_⟩
    · have := sum_faceWeight x.2.1 x.1.2; have := sum_faceWeight y.2.1 y.1.2; omega
    · have := sum_faceWeight x.2.2 x.1.2; have := sum_faceWeight y.2.2 y.1.2; omega
  have hneg : ∀ x y, IsMate x y → φ x + φ y = 0 := by
    rintro ⟨⟨f, k⟩, p, r⟩ ⟨⟨g, l⟩, p', r'⟩ ⟨hy, hys, x₁, x₂, y₁, y₂, y₃, y₄⟩
    have e₁ : Quot.mk (VertexGlued T.side m) (f, p) = Quot.mk _ (g, p') :=
      Quot.sound ⟨k, l, hy.symm, hys.symm, x₁, y₁, y₃, by
        have := sum_faceWeight p k; have := sum_faceWeight p' l; simp only at *; omega⟩
    have e₂ : Quot.mk (VertexGlued T.side m) (f, r) = Quot.mk _ (g, r') :=
      Quot.sound ⟨k, l, hy.symm, hys.symm, x₂, y₂, y₄, by
        have := sum_faceWeight r k; have := sum_faceWeight r' l; simp only at *; omega⟩
    simp only [φ, e₁, e₂, sideArrow_of_glued x₁ x₂ y₁ y₂ y₃ y₄]
    split_ifs <;> simp
  have hex : ∀ x, φ x ≠ 0 → ∃ y, IsMate x y := by
    rintro ⟨⟨f, k⟩, p, r⟩ hx
    by_cases hc : Quot.mk _ (f, p) = a ∧ Quot.mk _ (f, r) = b
    swap
    · exact absurd (if_neg hc) hx
    by_cases hs : faceWeight p (k + 2) = 0 ∧ faceWeight r (k + 2) = 0
    swap
    · exact absurd ((if_pos hc).trans (if_neg hs)) hx
    obtain ⟨⟨g, l⟩, hne, hside⟩ : ∃ q : F × Fin 3, q ≠ (f, k) ∧ T.side q.1 q.2 = T.side f k :=
      h.elim (fun ⟨u, hu⟩ => u.2 (f, p) (hc.1.trans hu.symm) k hs.1)
        fun ⟨w, hw⟩ => w.2 (f, r) (hc.2.trans hw.symm) k hs.2
    have hv : ∀ q : TriangleVertex m, faceWeight q (k + 2) = 0 →
        faceWeight q (k + 1) + faceWeight q k = m ∧ faceWeight q (k + 1) < m ∧
          faceWeight q k < m := fun q hq =>
      ⟨by have := sum_faceWeight q k; omega, faceWeight_lt q _, faceWeight_lt q _⟩
    refine ⟨((g, l), sideVertex (hv p hs.1) l, sideVertex (hv r hs.2) l), hne, hside, hs.1, hs.2,
      ?_, ?_, ?_, ?_⟩
    exacts [(faceWeight_sideVertex (hv p hs.1) l).2.2, (faceWeight_sideVertex (hv r hs.2) l).2.2,
      (faceWeight_sideVertex (hv p hs.1) l).1, (faceWeight_sideVertex (hv r hs.2) l).1]
  let mate : C → C := fun x => if h : ∃ y, IsMate x y then h.choose else x
  have hmate : ∀ {x}, (∃ y, IsMate x y) → IsMate x (mate x) := fun {x} h => by
    simp only [mate, dif_pos h]
    exact h.choose_spec
  refine Finset.sum_ninvolution mate (fun x => ?_) (fun x hx => ?_) (fun _ => Finset.mem_univ _)
    fun x => ?_
  · by_cases h : ∃ y, IsMate x y
    · exact hneg x _ (hmate h)
    · simp only [mate, dif_neg h, not_imp_comm.1 (hex x) h, add_zero]
  · exact fun h => (hmate (hex x hx)).1 (congrArg Prod.fst h)
  · by_cases h : ∃ y, IsMate x y
    · exact huniq _ _ _ (hmate ⟨x, hsymm x _ (hmate h)⟩) (hsymm x _ (hmate h))
    · simp only [mate, dif_neg h]

end GarsideBaxter.DonaldsonThomas
