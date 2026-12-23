/-
Move III for the dart wiring of a tangle diagram, from move III for the local wiring of a
triangle.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.FlipRename
import Canon.Lemmas.KhovanovRozansky.Moves.FrameReduction
import Canon.Lemmas.KhovanovRozansky.Moves.TriangleCyclic

/-!
# Move III for the dart wiring of a diagram

Let three different crossings of an oriented tangle diagram bound a face with three sides, with
corners at the darts `x`, `y`, `z`: the edge leaving at the dart after `x` ends at `y`, the one
after `y` at `z` and the one after `z` at `x`.  In the frame coordinates of the three crossings
the triangle of the diagram is the triangle of `Moves/TriangleLocal.lean` for the directions
`o.out (Sum.inl y)`, `o.out (Sum.inl z)`, `o.out (Sum.inl x)` of the strands at the corners:

* `frameDart_corner_zero`, `frameDart_corner_one`, `frameDart_corner_two`: the darts of the three
  crossings, counted from the corners, in frame coordinates;
* `out_edge_frameDart_of_mem_sides`: the sides are edges of the diagram, directed along the
  strands;
* `isPositive_triangleCrossings`: the signs of the three crossings;
* `trianglePerm_frameDart`, `trianglePerm_inl_of_ne`: the exchange of passages of the diagram is
  `Triangle.perm` on the twelve darts of the three crossings, and it fixes the other darts.

So the complex of the dart wiring of the diagram is that of the local wiring of the triangle
followed by the rest of the dart wiring, the complex of the dart wiring of the diagram with the
triangle flipped is that of the local wiring of the flipped triangle followed by the same rest,
and move III for the local wirings gives move III for the dart wiring:
`complexEquiv_dartComplex_flipTriangle_of_local`.  With move III for the local wiring of a
triangle whose strands lie in three layers (`Triangle.complexEquiv_codes_flipped`) this is
`WiringCalculus.complexEquiv_dartComplex_flipTriangle`, for the strand in front of the other
two.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {a b : ℕ} {n : ℕ}

/-- The frame position of a crossing, from the directions at a dart and at the dart after it. -/
theorem outIndex_eq_add_of_out (D : TangleB.RawPD a b) (o : D.Orientation) (c : D.Crossing)
    (t : ZMod 4) (u v : Bool) (h₀ : o.out (Sum.inl (c, t)) = u)
    (h₁ : o.out (Sum.inl (c, t + 1)) = !v) :
    Raw.outIndex o c = t + if u then (if v then 3 else 0) else (if v then 2 else 1) := by
  have e₀ := out_frameDart D o (fun _ : Fin 1 => c) 0 (t - Raw.outIndex o c)
  have e₁ := out_frameDart D o (fun _ : Fin 1 => c) 0 (t + 1 - Raw.outIndex o c)
  simp only [frameDart, sub_add_cancel] at e₀ e₁
  rw [h₀] at e₀
  rw [h₁] at e₁
  have key : ∀ (p j : ZMod 4) (u v : Bool), u = decide (p - j = 0 ∨ p - j = 1) →
      (!v) = decide (p + 1 - j = 0 ∨ p + 1 - j = 1) →
      j = p + if u then (if v then 3 else 0) else (if v then 2 else 1) := by decide
  exact key _ _ _ _ e₀ e₁

/-- The frame position of a crossing, from the directions at a corner of a face and at the next
corner. -/
theorem outIndex_eq_add_of_edge (D : TangleB.RawPD a b) (o : D.Orientation)
    (x y : D.Crossing × ZMod 4) (h : D.edge (Sum.inl (x.1, x.2 + 1)) = Sum.inl y) :
    Raw.outIndex o x.1 = x.2 + if o.out (Sum.inl x) then (if o.out (Sum.inl y) then 3 else 0)
      else (if o.out (Sum.inl y) then 2 else 1) := by
  refine outIndex_eq_add_of_out D o x.1 x.2 _ _ rfl ?_
  rw [← h, o.out_edge, Bool.not_not]

/-- The exchange of passages at a triangle fixes the darts of the other crossings. -/
theorem trianglePerm_inl_of_ne (D : TangleB.RawPD a b) (x y z : D.Crossing × ZMod 4)
    (c : D.Crossing) (hx : x.1 ≠ c) (hy : y.1 ≠ c) (hz : z.1 ≠ c) (t : ZMod 4) :
    D.trianglePerm x y z (Sum.inl (c, t)) = Sum.inl (c, t) := by
  have e : ∀ w : D.Crossing × ZMod 4, w.1 ≠ c → (Sum.inl (c, t) : D.Dart) ≠ Sum.inl w := by
    rintro ⟨c', t'⟩ hw h
    exact hw (congrArg Prod.fst (Sum.inl_injective h)).symm
  simp only [TangleB.RawPD.trianglePerm, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (e (D.opp (D.rot z)) hz) (e x hx),
    Equiv.swap_apply_of_ne_of_ne (e (D.rot z) hz) (e (D.opp x) hx),
    Equiv.swap_apply_of_ne_of_ne (e (D.opp (D.rot y)) hy) (e z hz),
    Equiv.swap_apply_of_ne_of_ne (e (D.rot y) hy) (e (D.opp z) hz),
    Equiv.swap_apply_of_ne_of_ne (e (D.opp (D.rot x)) hx) (e y hy),
    Equiv.swap_apply_of_ne_of_ne (e (D.rot x) hx) (e (D.opp y) hy)]

/-- The exchange of passages at a triangle in frame coordinates is an involution. -/
theorem Triangle.perm_perm (p q r : Bool) (v : Fin 3 × ZMod 4) :
    Triangle.perm p q r (Triangle.perm p q r v) = v := by
  revert v
  cases p <;> cases q <;> cases r <;> decide

section

variable (D : TangleB.RawPD a b) (o : D.Orientation) (x y z : D.Crossing × ZMod 4)
  (hxy : x.1 ≠ y.1) (hyz : y.1 ≠ z.1) (hxz : x.1 ≠ z.1)
  (h₁ : D.edge (Sum.inl (x.1, x.2 + 1)) = Sum.inl y)
  (h₂ : D.edge (Sum.inl (y.1, y.2 + 1)) = Sum.inl z)
  (h₃ : D.edge (Sum.inl (z.1, z.2 + 1)) = Sum.inl x)

include hxy hyz hxz in
/-- The three crossings of a triangle are different. -/
theorem injective_triangleCrossings : Function.Injective ![x.1, y.1, z.1] := by
  intro i j hij
  have hyx := hxy.symm
  have hzy := hyz.symm
  have hzx := hxz.symm
  fin_cases i <;> fin_cases j <;> simp_all

include h₁ in
/-- The dart `t` steps after the corner `x`, in frame coordinates. -/
theorem frameDart_corner_zero (t : ZMod 4) :
    frameDart D o ![x.1, y.1, z.1] (Triangle.corner (o.out (Sum.inl y)) (o.out (Sum.inl z))
      (o.out (Sum.inl x)) 0 t) = Sum.inl (x.1, x.2 + t) := by
  show (Sum.inl (x.1, t - (if o.out (Sum.inl x) then (if o.out (Sum.inl y) then 3 else 0)
    else (if o.out (Sum.inl y) then 2 else 1)) + Raw.outIndex o x.1) : D.Dart) = _
  rw [outIndex_eq_add_of_edge D o x y h₁]
  congr 2
  ring

include h₂ in
/-- The dart `t` steps after the corner `y`, in frame coordinates. -/
theorem frameDart_corner_one (t : ZMod 4) :
    frameDart D o ![x.1, y.1, z.1] (Triangle.corner (o.out (Sum.inl y)) (o.out (Sum.inl z))
      (o.out (Sum.inl x)) 1 t) = Sum.inl (y.1, y.2 + t) := by
  show (Sum.inl (y.1, t - (if o.out (Sum.inl y) then (if o.out (Sum.inl z) then 3 else 0)
    else (if o.out (Sum.inl z) then 2 else 1)) + Raw.outIndex o y.1) : D.Dart) = _
  rw [outIndex_eq_add_of_edge D o y z h₂]
  congr 2
  ring

include h₃ in
/-- The dart `t` steps after the corner `z`, in frame coordinates. -/
theorem frameDart_corner_two (t : ZMod 4) :
    frameDart D o ![x.1, y.1, z.1] (Triangle.corner (o.out (Sum.inl y)) (o.out (Sum.inl z))
      (o.out (Sum.inl x)) 2 t) = Sum.inl (z.1, z.2 + t) := by
  show (Sum.inl (z.1, t - (if o.out (Sum.inl z) then (if o.out (Sum.inl x) then 3 else 0)
    else (if o.out (Sum.inl x) then 2 else 1)) + Raw.outIndex o z.1) : D.Dart) = _
  rw [outIndex_eq_add_of_edge D o z x h₃]
  congr 2
  ring

include h₁ h₂ h₃ in
/-- The sides of the triangle are edges of the diagram, directed along the strands. -/
theorem out_edge_frameDart_of_mem_sides :
    ∀ p ∈ Triangle.sides (o.out (Sum.inl y)) (o.out (Sum.inl z)) (o.out (Sum.inl x)),
      o.out (frameDart D o ![x.1, y.1, z.1] p.1) = true ∧
        D.edge (frameDart D o ![x.1, y.1, z.1] p.1) = frameDart D o ![x.1, y.1, z.1] p.2 := by
  have c₀ := frameDart_corner_zero D o x y z h₁
  have c₁ := frameDart_corner_one D o x y z h₂
  have c₂ := frameDart_corner_two D o x y z h₃
  have key : ∀ u v : D.Crossing × ZMod 4, D.edge (Sum.inl (u.1, u.2 + 1)) = Sum.inl v →
      (o.out (Sum.inl v) = true →
        o.out (Sum.inl (v.1, v.2 + 0)) = true ∧
          D.edge (Sum.inl (v.1, v.2 + 0)) = Sum.inl (u.1, u.2 + 1)) ∧
      (¬ o.out (Sum.inl v) = true →
        o.out (Sum.inl (u.1, u.2 + 1)) = true ∧
          D.edge (Sum.inl (u.1, u.2 + 1)) = Sum.inl (v.1, v.2 + 0)) := by
    intro u v h
    have ho := o.out_edge (Sum.inl (u.1, u.2 + 1))
    rw [h] at ho
    rw [add_zero]
    refine ⟨fun hv => ⟨hv, by rw [← h, D.edge_edge]⟩, fun hv => ⟨?_, h⟩⟩
    rw [Bool.not_eq_true] at hv
    rw [hv] at ho
    simpa using ho.symm
  intro p hp
  simp only [Triangle.sides, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · split_ifs with h
    · rw [c₁, c₀]
      exact (key x y h₁).1 h
    · rw [c₁, c₀]
      exact (key x y h₁).2 h
  · split_ifs with h
    · rw [c₂, c₁]
      exact (key y z h₂).1 h
    · rw [c₂, c₁]
      exact (key y z h₂).2 h
  · split_ifs with h
    · rw [c₀, c₂]
      exact (key z x h₃).1 h
    · rw [c₀, c₂]
      exact (key z x h₃).2 h

include h₁ h₂ h₃ in
/-- The signs of the three crossings of a triangle of a diagram are the signs of the triangle in
frame coordinates. -/
theorem isPositive_triangleCrossings (i : Fin 3) :
    Raw.isPositive D o (![x.1, y.1, z.1] i) =
      Triangle.sign (o.out (Sum.inl y)) (o.out (Sum.inl z)) (o.out (Sum.inl x))
        (D.isOver x) (D.isOver y) (D.isOver z) i := by
  have key : ∀ (p s : ZMod 4) (ov : Bool), (!(decide (p + s = 1 ∨ p + s = 3) == ov)) =
      !(xor (decide (p = 1 ∨ p = 3) == ov) (decide (s = 1 ∨ s = 3))) := by decide
  fin_cases i
  · show (!(decide (Raw.outIndex o x.1 = 1 ∨ Raw.outIndex o x.1 = 3) == D.oddOver x.1)) = _
    rw [outIndex_eq_add_of_edge D o x y h₁]
    exact key x.2 _ (D.oddOver x.1)
  · show (!(decide (Raw.outIndex o y.1 = 1 ∨ Raw.outIndex o y.1 = 3) == D.oddOver y.1)) = _
    rw [outIndex_eq_add_of_edge D o y z h₂]
    exact key y.2 _ (D.oddOver y.1)
  · show (!(decide (Raw.outIndex o z.1 = 1 ∨ Raw.outIndex o z.1 = 3) == D.oddOver z.1)) = _
    rw [outIndex_eq_add_of_edge D o z x h₃]
    exact key z.2 _ (D.oddOver z.1)

include hxy hyz hxz h₁ h₂ h₃ in
/-- On the darts of the three crossings of the triangle the exchange of passages of the diagram
is the exchange of passages in frame coordinates. -/
theorem trianglePerm_frameDart (v : Fin 3 × ZMod 4) :
    D.trianglePerm x y z (frameDart D o ![x.1, y.1, z.1] v) =
      frameDart D o ![x.1, y.1, z.1]
        (Triangle.perm (o.out (Sum.inl y)) (o.out (Sum.inl z)) (o.out (Sum.inl x)) v) := by
  have hf := frameDart_injective D o (injective_triangleCrossings D x y z hxy hyz hxz)
  have c₀ := frameDart_corner_zero D o x y z h₁
  have c₁ := frameDart_corner_one D o x y z h₂
  have c₂ := frameDart_corner_two D o x y z h₃
  generalize o.out (Sum.inl y) = p at c₀ c₁ c₂ ⊢
  generalize o.out (Sum.inl z) = q at c₀ c₁ c₂ ⊢
  generalize o.out (Sum.inl x) = r at c₀ c₁ c₂ ⊢
  have e : ∀ w : D.Crossing × ZMod 4, (Sum.inl w : D.Dart) = Sum.inl (w.1, w.2 + 0) ∧
      (Sum.inl (D.rot w) : D.Dart) = Sum.inl (w.1, w.2 + 1) ∧
      (Sum.inl (D.opp w) : D.Dart) = Sum.inl (w.1, w.2 + 2) ∧
      (Sum.inl (D.opp (D.rot w)) : D.Dart) = Sum.inl (w.1, w.2 + 3) := by
    intro w
    refine ⟨by rw [add_zero], rfl, rfl, ?_⟩
    simp only [TangleB.RawPD.opp, TangleB.RawPD.rot]
    congr 2
    ring
  rw [TangleB.RawPD.trianglePerm, (e x).1, (e x).2.1, (e x).2.2.1, (e x).2.2.2, (e y).1, (e y).2.1,
    (e y).2.2.1, (e y).2.2.2, (e z).1, (e z).2.1, (e z).2.2.1, (e z).2.2.2]
  simp only [← c₀, ← c₁, ← c₂, Equiv.Perm.mul_apply, hf.swap_apply, Triangle.perm]

include hxy hyz hxz h₁ h₂ h₃ in
/-- **Move III for the dart wiring, from the local wiring.**  If the complex of the local wiring
of a triangle of an oriented tangle diagram, over its six outer ends, is equivalent to that of
the local wiring of the flipped triangle, then the complex of the dart wiring of the diagram is
equivalent to that of the diagram with the triangle flipped. -/
theorem complexEquiv_dartComplex_flipTriangle_of_local (H : WiringLocality n)
    (C : WiringCalculus n) (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p)
    (o' : (D.flipTriangle x y z).Orientation) (ho' : ∀ d, o'.out d = o.out d)
    (hloc : ComplexEquiv
      (wiringComplex n
        (Triangle.codes (o.out (Sum.inl y)) (o.out (Sum.inl z)) (o.out (Sum.inl x))
          (D.isOver x) (D.isOver y) (D.isOver z))
        (Triangle.ends (o.out (Sum.inl y)) (o.out (Sum.inl z)) (o.out (Sum.inl x)))
        (strandPotential n 3))
      (wiringComplex n
        (Triangle.flipped (o.out (Sum.inl y)) (o.out (Sum.inl z)) (o.out (Sum.inl x))
          (D.isOver x) (D.isOver y) (D.isOver z))
        (Triangle.ends (o.out (Sum.inl y)) (o.out (Sum.inl z)) (o.out (Sum.inl x)))
        (strandPotential n 3))) :
    ComplexEquiv (Raw.dartComplex n D o ε) (Raw.dartComplex n (D.flipTriangle x y z) o' ε) := by
  have hcs := injective_triangleCrossings D x y z hxy hyz hxz
  have hes := out_edge_frameDart_of_mem_sides D o x y z h₁ h₂ h₃
  have hnd := Triangle.nodup_sides_fst (o.out (Sum.inl y)) (o.out (Sum.inl z)) (o.out (Sum.inl x))
  have hsgn : (fun i => Raw.isPositive D o (![x.1, y.1, z.1] i)) =
      Triangle.sign (o.out (Sum.inl y)) (o.out (Sum.inl z)) (o.out (Sum.inl x))
        (D.isOver x) (D.isOver y) (D.isOver z) :=
    funext (isPositive_triangleCrossings D o x y z h₁ h₂ h₃)
  have e₁ := complexEquiv_dartComplex_of_frame H C D o hcs hes hnd ε hε _
    (Triangle.ends_injective _ _ _) (Triangle.mem_range_ends _ _ _) (strandPotential n 3)
    (by rw [hsgn]; exact Triangle.wiringPiece_codes_fst _ _ _ _ _ _) _ 0
    (Triangle.wiringPiece_flipped_fst _ _ _ (D.isOver x) (D.isOver y) (D.isOver z))
    (by rw [hsgn, shiftIter_zero]; exact hloc)
  have e₂ := C.complexEquiv_dartComplex_flipTriangle_frame D o x y z o' ho'
    (o.out_trianglePerm h₁ h₂ h₃) ε hcs hes hnd
    (Triangle.perm (o.out (Sum.inl y)) (o.out (Sum.inl z)) (o.out (Sum.inl x)))
    (fun v => by
      rw [Equiv.symm_apply_eq, trianglePerm_frameDart D o x y z hxy hyz hxz h₁ h₂ h₃,
        Triangle.perm_perm])
    (fun c hc t => by
      rw [Equiv.symm_apply_eq]
      exact (trianglePerm_inl_of_ne D x y z c (hc 0) (hc 1) (hc 2) t).symm)
  rw [shiftIter_zero] at e₁
  simp only [isPositive_triangleCrossings D o x y z h₁ h₂ h₃] at e₂
  exact e₁.trans e₂.symm

end

/-- **Move III for the dart wiring of a tangle diagram.**  Let three different crossings of an
oriented tangle diagram bound a face with three sides, with corners at the darts `x`, `y`, `z`,
the strand of the corner `x` in front of the other two.  From the calculus of wirings, locality,
move II for two strands with opposite directions and the braid relation for three layers, the
complex of the dart wiring of the diagram is equivalent to that of the diagram with the strand
moved across the triangle. -/
theorem WiringCalculus.complexEquiv_dartComplex_flipTriangle (C : WiringCalculus n)
    (H : WiringLocality n) (hIIb : WiringBigonAntiparallel n) (hbraid : WiringBraidMixed n)
    (D : TangleB.RawPD a b) (o : D.Orientation) (ε : Fin a ⊕ Fin b → Bool)
    (hε : ∀ p, o.out (Sum.inr p) = ε p) (x y z : D.Crossing × ZMod 4) (hxy : x.1 ≠ y.1)
    (hyz : y.1 ≠ z.1) (hxz : x.1 ≠ z.1) (h₁ : D.edge (Sum.inl (x.1, x.2 + 1)) = Sum.inl y)
    (h₂ : D.edge (Sum.inl (y.1, y.2 + 1)) = Sum.inl z)
    (h₃ : D.edge (Sum.inl (z.1, z.2 + 1)) = Sum.inl x) (hx : D.isOver x = true)
    (hz : D.isOver z = false) (o' : (D.flipTriangle x y z).Orientation)
    (ho' : ∀ d, o'.out d = o.out d) :
    ComplexEquiv (Raw.dartComplex n D o ε) (Raw.dartComplex n (D.flipTriangle x y z) o' ε) :=
  complexEquiv_dartComplex_flipTriangle_of_local D o x y z hxy hyz hxz h₁ h₂ h₃ H C ε hε o' ho'
    (Triangle.complexEquiv_codes_flipped C H hIIb hbraid _ _ _ _ _ _ fun hu =>
      absurd ((hx.symm.trans (hu.1.trans hu.2)).trans hz) (by decide))

end KhovanovRozansky
