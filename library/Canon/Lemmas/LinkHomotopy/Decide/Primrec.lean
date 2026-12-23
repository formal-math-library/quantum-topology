/-
The grid tests for polygon codes are primitive recursive.
-/
import Canon.Lemmas.Computability.WordPrimrec
import Canon.Lemmas.LinkHomotopy.Decide.CodeGrid

/-!
# Computability of the grid tests

Passing to the grid, checking a certificate and looking for common points of given denominator
use arithmetic, lists and bounded quantifiers only, so they are primitive recursive.

## Main results

* `LinkHomotopy.primrec_toGrid`, `LinkHomotopy.primrecPred_certifies`,
  `LinkHomotopy.primrecPred_meets`.
-/

namespace LinkHomotopy

open Primrec
open Knot (RationalVertexList)

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- A bounded universal quantifier with parameters is primitive recursive. -/
theorem primrecPred_forall_lt {f : α → ℕ} {P : α × ℕ → Prop} (hf : Primrec f)
    (hP : PrimrecPred P) : PrimrecPred fun a => ∀ x < f a, P (a, x) :=
  ((PrimrecRel.forall_mem_list (R := fun x a => P (a, x)) (hP.comp (snd.pair fst))).comp
    (list_range.comp hf) Primrec.id).of_eq fun _ => by simp [List.mem_range]

/-- A bounded existential quantifier with parameters is primitive recursive. -/
theorem primrecPred_exists_lt {f : α → ℕ} {P : α × ℕ → Prop} (hf : Primrec f)
    (hP : PrimrecPred P) : PrimrecPred fun a => ∃ x < f a, P (a, x) :=
  ((PrimrecRel.exists_mem_list (R := fun x a => P (a, x)) (hP.comp (snd.pair fst))).comp
    (list_range.comp hf) Primrec.id).of_eq fun _ => by simp [List.mem_range]

/-- A quantifier over a computed list is primitive recursive. -/
theorem primrecPred_forall_mem {f : α → List β} {P : α × β → Prop} (hf : Primrec f)
    (hP : PrimrecPred P) : PrimrecPred fun a => ∀ b ∈ f a, P (a, b) :=
  ((PrimrecRel.forall_mem_list (R := fun b a => P (a, b)) (hP.comp (snd.pair fst))).comp hf
    Primrec.id).of_eq fun _ => Iff.rfl

/-- The sum of a list of natural numbers is primitive recursive. -/
theorem primrec_list_sum : Primrec (List.sum : List ℕ → ℕ) :=
  (list_foldr Primrec.id (const 0) (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq
    fun l => (List.sum_eq_foldr (l := l)).symm

/-- The product of a list of natural numbers is primitive recursive. -/
theorem primrec_list_prod : Primrec (List.prod : List ℕ → ℕ) :=
  (list_foldr Primrec.id (const 1) (nat_mul.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq
    fun l => (List.prod_eq_foldr (l := l)).symm

/-- The common denominator is primitive recursive. -/
theorem primrec_commonDenominator : Primrec commonDenominator := by
  refine (primrec_list_prod.comp (list_map list_flatten ?_)).of_eq fun L => rfl
  exact (nat_mul.comp (nat_mul.comp (succ.comp (snd.comp (fst.comp snd)))
    (succ.comp (snd.comp (fst.comp (snd.comp snd)))))
    (succ.comp (snd.comp (snd.comp (snd.comp snd))))).to₂

/-- The absolute value of an integer is primitive recursive. -/
theorem primrec_absPart : Primrec absPart :=
  nat_add.comp int_toNat (int_toNat.comp int_neg)

/-- The common shift is primitive recursive. -/
theorem primrec_commonShift : Primrec commonShift := by
  refine (primrec_list_sum.comp (list_map list_flatten ?_)).of_eq fun L => rfl
  exact (nat_mul.comp (primrec_commonDenominator.comp fst)
    (nat_add.comp (nat_add.comp (primrec_absPart.comp (fst.comp (fst.comp snd)))
      (primrec_absPart.comp (fst.comp (fst.comp (snd.comp snd)))))
      (primrec_absPart.comp (fst.comp (snd.comp (snd.comp snd)))))).to₂

/-- A coordinate on the grid is primitive recursive. -/
theorem primrec_gridCoord :
    Primrec fun q : (ℕ × ℕ) × ℤ × ℕ => gridCoord q.1.1 q.1.2 q.2 :=
  have e : Primrec fun q : (ℕ × ℕ) × ℤ × ℕ => q.1.1 / (q.2.2 + 1) :=
    nat_div.comp (fst.comp fst) (succ.comp (snd.comp snd))
  nat_sub.comp (nat_add.comp (nat_mul.comp (int_toNat.comp (fst.comp snd)) e) (snd.comp fst))
    (nat_mul.comp (int_toNat.comp (int_neg.comp (fst.comp snd))) e)

/-- A polygon on the grid is primitive recursive. -/
theorem primrec_gridPoly :
    Primrec fun q : (ℕ × ℕ) × RationalVertexList => gridPoly q.1.1 q.1.2 q.2 := by
  have S : Primrec fun q : (ℕ × ℕ) × RationalVertexList => q.1.2 := snd.comp fst
  refine (Primrec.ite (Primrec.eq.comp (list_length.comp snd) (const 0))
    (list_cons.comp (S.pair (S.pair S)) (const [])) (list_map snd ?_)).of_eq fun q => rfl
  exact ((primrec_gridCoord.comp ((fst.comp fst).pair (fst.comp snd))).pair
    ((primrec_gridCoord.comp ((fst.comp fst).pair (fst.comp (snd.comp snd)))).pair
      (primrec_gridCoord.comp ((fst.comp fst).pair (snd.comp (snd.comp snd)))))).to₂

/-- **Passing to the grid is primitive recursive.** -/
theorem primrec_toGrid : Primrec₂ toGrid := by
  refine (list_map snd ?_).of_eq fun q => rfl
  exact (primrec_gridPoly.comp
    (((primrec_commonDenominator.comp (fst.comp fst)).pair
      (primrec_commonShift.comp (fst.comp fst))).pair snd)).to₂

/-- The entry of a list of polygons. -/
theorem primrec_component {γ : Type*} [Primcodable γ] {C : α → List (List γ)} {i : α → ℕ}
    (hC : Primrec C) (hi : Primrec i) : Primrec fun a => (C a).getD (i a) [] :=
  (list_getD []).comp hC hi

/-- The two ends of an edge. -/
theorem primrec_edge {c : α → List Vertex} {k : α → ℕ} (hc : Primrec c) (hk : Primrec k) :
    Primrec (fun a => (c a).getD (k a) 0) ∧
      Primrec fun a => (c a).getD ((k a + 1) % (c a).length) 0 :=
  ⟨(list_getD 0).comp hc hk,
    (list_getD 0).comp hc (nat_mod.comp (succ.comp hk) (list_length.comp hc))⟩

/-- The bilinear interpolation of one coordinate is primitive recursive. -/
theorem primrec_bil {N a b v₀ v₁ w₀ w₁ : α → ℕ} (hN : Primrec N) (ha : Primrec a) (hb : Primrec b)
    (h₀ : Primrec v₀) (h₁ : Primrec v₁) (k₀ : Primrec w₀) (k₁ : Primrec w₁) :
    Primrec fun x => bil (N x) (a x) (b x) (v₀ x) (v₁ x) (w₀ x) (w₁ x) :=
  have line : ∀ {u v : α → ℕ}, Primrec u → Primrec v →
      Primrec fun x => (N x - b x) * u x + b x * v x := fun hu hv =>
    nat_add.comp (nat_mul.comp (nat_sub.comp hN hb) hu) (nat_mul.comp hb hv)
  nat_add.comp (nat_mul.comp (nat_sub.comp hN ha) (line h₀ h₁)) (nat_mul.comp ha (line k₀ k₁))

/-- Being apart by more than a margin is primitive recursive. -/
theorem primrecPred_far {d x y : α → ℕ} (hd : Primrec d) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred fun a => Far (d a) (x a) (y a) :=
  (nat_lt.comp (nat_add.comp hx hd) hy).or (nat_lt.comp (nat_add.comp hy hd) hx)

/-- The margin test for two edges is primitive recursive. -/
theorem primrecPred_farVertex {N M a b b' : α → ℕ} {v₀ v₁ w₀ w₁ x₀ x₁ y₀ y₁ : α → Vertex}
    (hN : Primrec N) (hM : Primrec M) (ha : Primrec a) (hb : Primrec b) (hb' : Primrec b')
    (p₀ : Primrec v₀) (p₁ : Primrec v₁) (q₀ : Primrec w₀) (q₁ : Primrec w₁)
    (r₀ : Primrec x₀) (r₁ : Primrec x₁) (s₀ : Primrec y₀) (s₁ : Primrec y₁) :
    PrimrecPred fun t => FarVertex (N t) (M t) (a t) (b t) (b' t)
      (v₀ t) (v₁ t) (w₀ t) (w₁ t) (x₀ t) (x₁ t) (y₀ t) (y₁ t) :=
  have d : Primrec fun t => 4 * M t * N t := nat_mul.comp (nat_mul.comp (const 4) hM) hN
  have co : ∀ {π : Vertex → ℕ}, Primrec π → PrimrecPred fun t => Far (4 * M t * N t)
      (bil (N t) (a t) (b t) (π (v₀ t)) (π (v₁ t)) (π (w₀ t)) (π (w₁ t)))
      (bil (N t) (a t) (b' t) (π (x₀ t)) (π (x₁ t)) (π (y₀ t)) (π (y₁ t))) := fun hπ =>
    primrecPred_far d
      (primrec_bil hN ha hb (hπ.comp p₀) (hπ.comp p₁) (hπ.comp q₀) (hπ.comp q₁))
      (primrec_bil hN ha hb' (hπ.comp r₀) (hπ.comp r₁) (hπ.comp s₀) (hπ.comp s₁))
  (co fst).or ((co (fst.comp snd)).or (co (snd.comp snd)))

/-- The grid test is primitive recursive. -/
theorem primrecPred_stepOK :
    PrimrecPred fun q : (ℕ × ℕ) × List (List Vertex) × List (List Vertex) =>
      StepOK q.1.1 q.1.2 q.2.1 q.2.2 := by
  let Q := (ℕ × ℕ) × List (List Vertex) × List (List Vertex)
  have C : Primrec fun q : Q => q.2.1 := fst.comp snd
  have C' : Primrec fun q : Q => q.2.2 := snd.comp snd
  let T := (Q × ℕ) × ℕ
  have Ct : Primrec fun x : T => x.1.1.2.1 := C.comp (fst.comp fst)
  have Ct' : Primrec fun x : T => x.1.1.2.2 := C'.comp (fst.comp fst)
  have lengths : PrimrecPred fun x : Q × ℕ =>
      (x.1.2.1.getD x.2 []).length = (x.1.2.2.getD x.2 []).length :=
    Primrec.eq.comp (list_length.comp (primrec_component (C.comp fst) snd))
      (list_length.comp (primrec_component (C'.comp fst) snd))
  have hM : Primrec fun x : T => x.1.1.1.2 := snd.comp (fst.comp (fst.comp fst))
  have bound : ∀ {v : T → Vertex}, Primrec v → PrimrecPred fun x => Bounded x.1.1.1.2 (v x) :=
    fun hv => (nat_le.comp (fst.comp hv) hM).and ((nat_le.comp (fst.comp (snd.comp hv)) hM).and
      (nat_le.comp (snd.comp (snd.comp hv)) hM))
  have bounds := (bound (primrec_edge (primrec_component Ct (snd.comp fst)) snd).1).and
    (bound (primrec_edge (primrec_component Ct' (snd.comp fst)) snd).1)
  have hlen : ∀ {π : T → ℕ}, Primrec π → Primrec fun x : T => (x.1.1.2.1.getD (π x) []).length :=
    fun hπ => list_length.comp (primrec_component Ct hπ)
  have hN1 : Primrec fun x : T => x.1.1.1.1 + 1 := succ.comp (fst.comp (fst.comp (fst.comp fst)))
  let W := ((((T × ℕ) × ℕ) × ℕ) × ℕ) × ℕ
  have t : Primrec fun w : W => w.1.1.1.1.1 :=
    fst.comp (fst.comp (fst.comp (fst.comp fst)))
  have k : Primrec fun w : W => w.1.1.1.1.2 := snd.comp (fst.comp (fst.comp (fst.comp fst)))
  have l : Primrec fun w : W => w.1.1.1.2 := snd.comp (fst.comp (fst.comp fst))
  have Ci := primrec_component (Ct.comp t) ((snd.comp fst).comp t)
  have Ci' := primrec_component (Ct'.comp t) ((snd.comp fst).comp t)
  have Cj := primrec_component (Ct.comp t) (snd.comp t)
  have Cj' := primrec_component (Ct'.comp t) (snd.comp t)
  have far := primrecPred_farVertex (fst.comp (fst.comp (fst.comp (fst.comp t))))
    (hM.comp t) (snd.comp (fst.comp fst) : Primrec fun w : W => w.1.1.2) (snd.comp fst) snd
    (primrec_edge Ci k).1 (primrec_edge Ci k).2 (primrec_edge Ci' k).1
    ((list_getD 0).comp Ci' (nat_mod.comp (succ.comp k) (list_length.comp Ci)))
    (primrec_edge Cj l).1 (primrec_edge Cj l).2 (primrec_edge Cj' l).1
    ((list_getD 0).comp Cj' (nat_mod.comp (succ.comp l) (list_length.comp Cj)))
  have pairs := primrecPred_forall_lt (hlen (snd.comp fst)) (primrecPred_forall_lt
    ((hlen snd).comp fst) (primrecPred_forall_lt (hN1.comp (fst.comp fst)) (primrecPred_forall_lt
      (hN1.comp (fst.comp (fst.comp fst))) (primrecPred_forall_lt
        (hN1.comp (fst.comp (fst.comp (fst.comp fst)))) far))))
  exact ((Primrec.eq.comp (fst.comp fst) (const 0)).not.and
    ((Primrec.eq.comp (list_length.comp C) (list_length.comp C')).and
      ((primrecPred_forall_lt (list_length.comp C) (lengths.and
          (primrecPred_forall_lt (list_length.comp (primrec_component (C.comp fst) snd))
            bounds))).and
        (primrecPred_forall_lt (list_length.comp C) (primrecPred_forall_lt
          (list_length.comp (C.comp fst)) ((Primrec.eq.comp (snd.comp fst) snd).or
            pairs)))))).of_eq fun q => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (forall₂_congr fun i _ => forall₂_congr fun j _ => or_iff_not_imp_left)))

/-- The families in the scale of a certificate are primitive recursive. -/
theorem primrec_fit :
    Primrec fun q : (ℕ × ℕ × ℕ) × List (List Vertex) => fit q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  let R := (((ℕ × ℕ × ℕ) × List (List Vertex)) × List Vertex) × ℕ
  have K : Primrec fun x : R => x.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have c : Primrec fun x : R => x.1.2 := snd.comp fst
  have r : Primrec fun x : R => x.2 * x.1.2.length := nat_mul.comp snd (list_length.comp c)
  have co : ∀ {π : Vertex → ℕ}, Primrec π → Primrec fun x : R =>
      (x.1.1.1.1 - x.2 * x.1.2.length % x.1.1.1.1) *
          π (x.1.2.getD (x.2 * x.1.2.length / x.1.1.1.1 % x.1.2.length) 0) +
        x.2 * x.1.2.length % x.1.1.1.1 *
          π (x.1.2.getD ((x.2 * x.1.2.length / x.1.1.1.1 + 1) % x.1.2.length) 0) := fun hπ =>
    have q := nat_div.comp r K
    nat_add.comp
      (nat_mul.comp (nat_sub.comp K (nat_mod.comp r K))
        (hπ.comp ((list_getD 0).comp c (nat_mod.comp q (list_length.comp c)))))
      (nat_mul.comp (nat_mod.comp r K)
        (hπ.comp ((list_getD 0).comp c (nat_mod.comp (succ.comp q) (list_length.comp c)))))
  have D : Primrec fun x : (((ℕ × ℕ × ℕ) × List (List Vertex)) × List Vertex) × Vertex =>
      x.1.1.1.2.1 := fst.comp (snd.comp (fst.comp (fst.comp fst)))
  have S : Primrec fun x : (((ℕ × ℕ × ℕ) × List (List Vertex)) × List Vertex) × Vertex =>
      x.1.1.1.2.2 := snd.comp (snd.comp (fst.comp (fst.comp fst)))
  have scale := (nat_add.comp (nat_mul.comp D (fst.comp snd)) S).pair
    ((nat_add.comp (nat_mul.comp D (fst.comp (snd.comp snd))) S).pair
      (nat_add.comp (nat_mul.comp D (snd.comp (snd.comp snd))) S))
  exact (list_map snd (list_map (list_map (list_range.comp (fst.comp (fst.comp fst)))
    ((co fst).pair ((co (fst.comp snd)).pair (co (snd.comp snd)))).to₂) scale.to₂).to₂).of_eq
    fun q => rfl

/-- **Checking a certificate is primitive recursive.** -/
theorem primrecPred_certifies :
    PrimrecPred fun q : Certificate × List (List Vertex) × List (List Vertex) =>
      Certifies q.1 q.2.1 q.2.2 := by
  let Q := Certificate × List (List Vertex) × List (List Vertex)
  have C : Primrec fun q : Q => q.2.1 := fst.comp snd
  have C' : Primrec fun q : Q => q.2.2 := snd.comp snd
  have K : Primrec fun q : Q => q.1.1.1 := fst.comp (fst.comp fst)
  have D : Primrec fun q : Q => q.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have S : Primrec fun q : Q => q.1.1.2.2.1 := fst.comp (snd.comp (snd.comp (fst.comp fst)))
  have B : Primrec fun q : Q => q.1.1.2.2.2 := snd.comp (snd.comp (snd.comp (fst.comp fst)))
  have fitC : Primrec fun q : Q => fit q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.2.1 :=
    (primrec_fit.comp ((K.pair (D.pair S)).pair C) :)
  have fitC' : Primrec fun q : Q => fit q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.2.2 :=
    (primrec_fit.comp ((K.pair (D.pair S)).pair C') :)
  have stages : Primrec fun q : Q => q.1.stages q.2.1 q.2.2 :=
    (list_cons.comp fitC (list_append.comp (snd.comp fst) (list_cons.comp fitC' (const [])))).of_eq
      fun q => rfl
  have member := (Primrec.eq.comp (list_length.comp snd) (const 0)).not.and
    (Primrec.eq.comp (nat_mod.comp (K.comp fst) (list_length.comp (snd : Primrec fun x :
      Q × List Vertex => x.2))) (const 0))
  have st := stages.comp (fst.comp (fst.comp fst) : Primrec fun x : ((Q × ℕ) × ℕ) × ℕ => x.1.1.1)
  have step := primrecPred_stepOK.comp (((snd.comp fst).pair snd).pair
    (((list_getD []).comp st (snd.comp (fst.comp fst))).pair
      ((list_getD []).comp st (succ.comp (snd.comp (fst.comp fst))))))
  exact ((Primrec.eq.comp K (const 0)).not.and ((Primrec.eq.comp D (const 0)).not.and
    ((Primrec.eq.comp (list_length.comp C) (list_length.comp C')).and
      ((primrecPred_forall_mem (list_append.comp C C') member).and
        (primrecPred_forall_lt (succ.comp (list_length.comp (snd.comp fst)))
          (primrecPred_exists_lt (succ.comp (B.comp fst))
            (primrecPred_exists_lt (succ.comp (B.comp (fst.comp fst))) step))))))).of_eq
    fun q => Iff.rfl

/-- **The test for common points is primitive recursive.** -/
theorem primrecPred_meets :
    PrimrecPred fun q : ℕ × List (List Vertex) => Meets q.1 q.2 := by
  let Q := ℕ × List (List Vertex)
  have C : Primrec fun q : Q => q.2 := snd
  let T := (Q × ℕ) × ℕ
  have Ct : Primrec fun x : T => x.1.1.2 := C.comp (fst.comp fst)
  have len_i : Primrec fun x : T => (x.1.1.2.getD x.1.2 []).length :=
    list_length.comp (primrec_component Ct (snd.comp fst))
  have len_j : Primrec fun x : T => (x.1.1.2.getD x.2 []).length :=
    list_length.comp (primrec_component Ct snd)
  have N1 : Primrec fun x : T => x.1.1.1 + 1 := succ.comp (fst.comp (fst.comp fst))
  let W := (((T × ℕ) × ℕ) × ℕ) × ℕ
  have t : Primrec fun w : W => w.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have e₁ := primrec_edge (primrec_component (Ct.comp t) (snd.comp (fst.comp t)))
    (snd.comp (fst.comp (fst.comp fst)) : Primrec fun w : W => w.1.1.1.2)
  have e₂ := primrec_edge (primrec_component (Ct.comp t) (snd.comp t))
    (snd.comp (fst.comp fst) : Primrec fun w : W => w.1.1.2)
  have N : Primrec fun w : W => w.1.1.1.1.1.1.1 := fst.comp (fst.comp (fst.comp t))
  have co : ∀ {π : Vertex → ℕ}, Primrec π → PrimrecPred fun w : W =>
      (w.1.1.1.1.1.1.1 - w.1.2) *
          π ((w.1.1.1.1.1.1.2.getD w.1.1.1.1.1.2 []).getD w.1.1.1.2 0) +
        w.1.2 * π ((w.1.1.1.1.1.1.2.getD w.1.1.1.1.1.2 []).getD
          ((w.1.1.1.2 + 1) % (w.1.1.1.1.1.1.2.getD w.1.1.1.1.1.2 []).length) 0) =
      (w.1.1.1.1.1.1.1 - w.2) *
          π ((w.1.1.1.1.1.1.2.getD w.1.1.1.1.2 []).getD w.1.1.2 0) +
        w.2 * π ((w.1.1.1.1.1.1.2.getD w.1.1.1.1.2 []).getD
          ((w.1.1.2 + 1) % (w.1.1.1.1.1.1.2.getD w.1.1.1.1.2 []).length) 0) := fun hπ =>
    Primrec.eq.comp
      (nat_add.comp (nat_mul.comp (nat_sub.comp N (snd.comp fst)) (hπ.comp e₁.1))
        (nat_mul.comp (snd.comp fst) (hπ.comp e₁.2)))
      (nat_add.comp (nat_mul.comp (nat_sub.comp N snd) (hπ.comp e₂.1))
        (nat_mul.comp snd (hπ.comp e₂.2)))
  exact ((Primrec.eq.comp fst (const 0)).not.and (primrecPred_exists_lt (list_length.comp C)
    (primrecPred_exists_lt (list_length.comp (C.comp fst))
      ((Primrec.eq.comp (snd.comp fst) snd).not.and (primrecPred_exists_lt len_i
        (primrecPred_exists_lt (len_j.comp fst) (primrecPred_exists_lt (N1.comp (fst.comp fst))
          (primrecPred_exists_lt (N1.comp (fst.comp (fst.comp fst)))
            ((co fst).and ((co (fst.comp snd)).and (co (snd.comp snd)))))))))))).of_eq
    fun q => Iff.rfl

end LinkHomotopy
