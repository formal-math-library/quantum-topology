import Canon.KLR.StendhalDiagramAlgebra
import Canon.KLR.ViolatedDiagram
import Canon.Lemmas.KLR.TensorProductFlip
import Canon.Lemmas.KLR.GeneratorWords
import Canon.Lemmas.KLR.OneStrand

/-!
# Lemmas on the algebra of Stendhal diagrams up to isotopy

* The relations of composition in `KLR.StendhalDiagramAlgebra.Block k lam ν`: the idempotents `e(s)`
  and the triples along the bottom and the top of a generating piece.
* Its universal property (`StendhalDiagramAlgebra.lift`) and the quotient map onto the algebra
  `T̃^λ` of Stendhal diagrams modulo local relations (`StendhalDiagramAlgebra.toStendhal`).
* Representations by matrices whose rows and columns are the Stendhal triples: a generating
  piece acts by the matrix unit from its bottom triple to its top triple, times a weight for a
  dot (`StendhalDiagramAlgebra.weightRep`). Counting dots (`dotRep`) shows that the local
  relations of `T̃^λ` fail in `T̃̃`.
* Pieces on different strands exchange their heights, while a dot does not pass through the
  crossing of its own strand with a red strand (`up_mul_dot_ne`, `down_mul_dot_ne`).
* Without black strands `T̃̃` is the ground ring.
-/

universe u v w

open Finset Polynomial

namespace KLR

namespace StendhalDiagramAlgebra

open StendhalAlgebra (Gen idemF dotF crossF upF downF IdemRel IsotopyRel DotRedRel DiagramRel
  genTop genBottom)
open KLRAlgebra (lo hi)

variable {I : Type u} (k : Type v) [CommRing k]

/-! ### Composition, the universal property and matrices -/

section General

variable {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- A defining relation holds in `T̃̃`. -/
theorem mk_rel {p q : FreeAlgebra k (Gen lam ν)} (h : DiagramRel p q) :
    mk k lam p = mk k lam q :=
  RingQuot.mkAlgHom_rel k h

/-- Every element of `T̃̃` is the class of an element of the free algebra. -/
theorem mk_surjective :
    Function.Surjective (mk k lam : FreeAlgebra k (Gen lam ν) → StendhalDiagramAlgebra.Block k lam ν) :=
  RingQuot.mkAlgHom_surjective k _

/-- The relations of composition hold in `T̃̃`. -/
theorem mk_idemRel {p q : FreeAlgebra k (Gen lam ν)} (h : IdemRel p q) :
    mk k lam p = mk k lam q := mk_rel k lam (Or.inl h)

/-- The relations of isotopy in which no dot slides through a red strand hold in `T̃̃`. -/
theorem mk_isotopyRel {p q : FreeAlgebra k (Gen lam ν)} (h : IsotopyRel p q)
    (h' : ¬ DotRedRel p q) : mk k lam p = mk k lam q := mk_rel k lam (Or.inr ⟨h, h'⟩)

/-- The elements `e(s)` of `T̃̃` are idempotents. -/
theorem idem_mul_idem (s : StendhalTriple lam ν) : idem k lam s * idem k lam s = idem k lam s := by
  have h := mk_idemRel k lam (p := idemF s * idemF s) (q := idemF s) (Or.inl ⟨s, rfl, rfl⟩)
  rwa [map_mul] at h

/-- The idempotents of different triples are orthogonal in `T̃̃`. -/
theorem idem_mul_idem_of_ne {s t : StendhalTriple lam ν} (h : s ≠ t) :
    idem k lam s * idem k lam t = 0 := by
  have h := mk_idemRel k lam (p := idemF s * idemF t) (q := 0)
    (Or.inr (Or.inl ⟨s, t, h, rfl, rfl⟩))
  rwa [map_mul, map_zero] at h

/-- The idempotents `e(s)` of a block of `T̃̃` add up to `1`. -/
theorem sum_idem : ∑ s : StendhalTriple lam ν, idem k lam s = 1 := by
  have := mk_idemRel k lam (p := ∑ᶠ s : StendhalTriple lam ν, idemF s) (q := 1)
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  rw [map_one] at this
  rw [← this, ← finsum_eq_sum_of_fintype]
  exact ((AddMonoidHomClass.toAddMonoidHom (mk k lam)).map_finsum (Set.toFinite _)).symm

/-- In `T̃̃` a generating piece is a diagram from the triple along its bottom to the triple
along its top. -/
theorem idem_genTop_mul_mk_mul_idem_genBottom (g : Gen lam ν) :
    idem k lam (genTop g) * mk k lam (FreeAlgebra.ι k g) * idem k lam (genBottom g) =
      mk k lam (FreeAlgebra.ι k g) := by
  rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · exact (congrArg (· * _) (idem_mul_idem k lam s)).trans (idem_mul_idem k lam s)
  · have h := mk_idemRel k lam (p := idemF s * dotF a s * idemF s) (q := dotF a s)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, s, rfl, rfl⟩))))
    rwa [map_mul, map_mul] at h
  · have h := mk_idemRel k lam (p := idemF (s.swap a) * crossF a s h * idemF s)
      (q := crossF a s h) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, s, h, rfl, rfl⟩)))))
    rwa [map_mul, map_mul] at h
  · have h := mk_idemRel k lam (p := idemF t * upF h * idemF s) (q := upF h)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, s, t, h, rfl, rfl⟩))))))
    rwa [map_mul, map_mul] at h
  · have h := mk_idemRel k lam (p := idemF s * downF h * idemF t) (q := downF h)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m, s, t, h, rfl, rfl⟩))))))
    rwa [map_mul, map_mul] at h

/-- A generating piece absorbs the straight diagram of its top triple on the left. -/
theorem idem_genTop_mul_mk (g : Gen lam ν) :
    idem k lam (genTop g) * mk k lam (FreeAlgebra.ι k g) = mk k lam (FreeAlgebra.ι k g) := by
  rw [← idem_genTop_mul_mk_mul_idem_genBottom, ← mul_assoc, ← mul_assoc, idem_mul_idem]

/-- A generating piece absorbs the straight diagram of its bottom triple on the right. -/
theorem mk_mul_idem_genBottom (g : Gen lam ν) :
    mk k lam (FreeAlgebra.ι k g) * idem k lam (genBottom g) = mk k lam (FreeAlgebra.ι k g) := by
  rw [← idem_genTop_mul_mk_mul_idem_genBottom, mul_assoc, idem_mul_idem]

section Lift

variable {A : Type w} [Semiring A] [Algebra k A]

/-- The universal property of `T̃̃`: a family of elements of a `k`-algebra `A` indexed by the
generating pieces and satisfying the relations of composition and isotopy gives an algebra
homomorphism `StendhalDiagramAlgebra.Block k lam ν →ₐ[k] A`. -/
noncomputable def lift (g : Gen lam ν → A)
    (h : ∀ ⦃p q : FreeAlgebra k (Gen lam ν)⦄, DiagramRel p q →
      FreeAlgebra.lift k g p = FreeAlgebra.lift k g q) : StendhalDiagramAlgebra.Block k lam ν →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k g, h⟩

/-- The homomorphism given by values of the generating pieces sends the class of a word to the
value of the word. -/
@[simp]
theorem lift_mk (g : Gen lam ν → A) (h) (p : FreeAlgebra k (Gen lam ν)) :
    lift k lam g h (mk k lam p) = FreeAlgebra.lift k g p :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

end Lift

/-- The quotient map from `T̃̃` onto the algebra `T̃^λ` of Stendhal diagrams modulo local
relations. -/
noncomputable def toStendhal (Q : I → I → MvPolynomial (Fin 2) k) :
    StendhalDiagramAlgebra.Block k lam ν →ₐ[k] StendhalAlgebra Q lam ν :=
  RingQuot.liftAlgHom k ⟨StendhalAlgebra.mk Q lam, fun _ _ h => by
    rcases h with h | ⟨h, -⟩
    · exact StendhalAlgebra.mk_idemRel Q lam h
    · exact StendhalAlgebra.mk_isotopyRel Q lam h⟩

/-- The quotient map sends the class of a word in `T̃̃` to its class in `T̃^λ`. -/
@[simp]
theorem toStendhal_mk (Q : I → I → MvPolynomial (Fin 2) k) (p : FreeAlgebra k (Gen lam ν)) :
    toStendhal k lam Q (mk k lam p) = StendhalAlgebra.mk Q lam p :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

section WeightRep

variable {C : Type w} [CommRing C] [Algebra k C]

variable {lam} in
/-- The weight of a generating piece, for weights `cd a s` of the dots: `1` for the pieces
without a dot. -/
def dotWeight (cd : Fin (Multiset.card ν) → StendhalTriple lam ν → C) : Gen lam ν → C :=
  Sum.elim (fun _ => 1) (Sum.elim (fun x => cd x.1 x.2) (fun _ => 1))

open Classical in
variable {lam} in
/-- The matrix of a generating piece, for weights `cd a s` of the dots: the matrix unit from the
triple along the bottom of the piece to the triple along its top, times the weight. -/
noncomputable def weightGen (cd : Fin (Multiset.card ν) → StendhalTriple lam ν → C)
    (g : Gen lam ν) : Matrix (StendhalTriple lam ν) (StendhalTriple lam ν) C :=
  Matrix.single (genTop g) (genBottom g) (dotWeight cd g)

open Classical in
/-- The matrices of the generating pieces satisfy the relations of composition and isotopy when
the weight of a dot does not change as a crossing on other strands passes it. -/
theorem weightGen_rel (cd : Fin (Multiset.card ν) → StendhalTriple lam ν → C)
    (h2 : ∀ (a : Fin (Multiset.card ν - 1)) (b : Fin (Multiset.card ν))
      (s : StendhalTriple lam ν), s.Adjacent a → b ≠ lo a → b ≠ hi a → cd b (s.swap a) = cd b s)
    (h3 : ∀ (m : Fin l) (s t : StendhalTriple lam ν) (h : s.Step m t)
      (b : Fin (Multiset.card ν)), b ≠ h.strand → cd b t = cd b s)
    ⦃p q : FreeAlgebra k (Gen lam ν)⦄ (h : DiagramRel p q) :
    FreeAlgebra.lift k (weightGen (C := C) cd) p = FreeAlgebra.lift k (weightGen cd) q := by
  have Fi : ∀ s : StendhalTriple lam ν, FreeAlgebra.lift k (weightGen cd) (idemF s) =
      Matrix.single s s (1 : C) := fun s => by
    rw [idemF, FreeAlgebra.lift_ι_apply]; rfl
  have Fd : ∀ a (s : StendhalTriple lam ν), FreeAlgebra.lift k (weightGen cd) (dotF a s) =
      Matrix.single s s (cd a s) := fun a s => by
    rw [dotF, FreeAlgebra.lift_ι_apply]; rfl
  have Fc : ∀ a (s : StendhalTriple lam ν) (h : s.Adjacent a),
      FreeAlgebra.lift k (weightGen cd) (crossF a s h) =
      Matrix.single (s.swap a) s (1 : C) := fun a s h => by
    rw [crossF, FreeAlgebra.lift_ι_apply]; rfl
  have Fu : ∀ {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t),
      FreeAlgebra.lift k (weightGen cd) (upF h) = Matrix.single t s (1 : C) := fun h => by
    rw [upF, FreeAlgebra.lift_ι_apply]; rfl
  have Fn : ∀ {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t),
      FreeAlgebra.lift k (weightGen cd) (downF h) = Matrix.single s t (1 : C) := fun h => by
    rw [downF, FreeAlgebra.lift_ι_apply]; rfl
  rcases h with h | ⟨h, hn⟩
  · rcases h with ⟨s, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, s, rfl, rfl⟩ |
      ⟨a, s, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩
    · rw [map_mul, Fi, Matrix.single_mul_single_same, mul_one]
    · rw [map_mul, Fi, Fi, Matrix.single_mul_single_of_ne _ _ _ _ hst, map_zero]
    · rw [map_one, ← Matrix.sum_single_one, ← finsum_eq_sum_of_fintype]
      exact ((AddMonoidHomClass.toAddMonoidHom (FreeAlgebra.lift k (weightGen cd))).map_finsum
        (f := fun s : StendhalTriple lam ν => idemF s) (Set.toFinite _)).trans
        (finsum_congr fun s => Fi s)
    · rw [map_mul, map_mul, Fi, Fd, Matrix.single_mul_single_same, Matrix.single_mul_single_same,
        one_mul, mul_one]
    · rw [map_mul, map_mul, Fi, Fi, Fc, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same, one_mul, mul_one]
    · rw [map_mul, map_mul, Fi, Fi, Fu, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same, one_mul, mul_one]
    · rw [map_mul, map_mul, Fi, Fi, Fn, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same, one_mul, mul_one]
  · rcases h with ⟨a, b, s, rfl, rfl⟩ | ⟨a, b, s, h, hb1, hb2, rfl, rfl⟩ |
      ⟨a, b, s, ha, hb, h1, h2', h3', rfl, rfl⟩ | ⟨b, m, s, t, h, rfl, rfl⟩ |
      ⟨b, m, s, t, h, rfl, rfl⟩ | ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ |
      ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, h1, h2', h1', h2'', hm, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, h1, h2', h1', h2'', hm, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, h1, h2', h1', h2'', hm, rfl, rfl⟩
    · rw [map_mul, map_mul, Fd, Fd, Matrix.single_mul_single_same, Matrix.single_mul_single_same,
        mul_comm]
    · rw [map_mul, map_mul, Fd, Fd, Fc, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same, one_mul, mul_one, h2 a b s h hb1 hb2]
    · rw [map_mul, map_mul, Fc, Fc, Fc, Fc, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same, StendhalTriple.swap_swap_far h1 h2' h3' s]
    · have hb : b ≠ h.strand := fun hb => hn (Or.inl ⟨m, s, t, h, by rw [hb], by rw [hb]⟩)
      rw [map_mul, map_mul, Fd, Fd, Fu, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same, one_mul, mul_one, h3 m s t h b hb]
    · have hb : b ≠ h.strand := fun hb => hn (Or.inr ⟨m, s, t, h, by rw [hb], by rw [hb]⟩)
      rw [map_mul, map_mul, Fd, Fd, Fn, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same, one_mul, mul_one, h3 m s t h b hb]
    · rw [map_mul, map_mul, Fc, Fc, Fu, Fu, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same]
    · rw [map_mul, map_mul, Fc, Fc, Fn, Fn, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same]
    · rw [map_mul, map_mul, Fu, Fu, Fu, Fu, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same]
    · rw [map_mul, map_mul, Fn, Fn, Fn, Fn, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same]
    · rw [map_mul, map_mul, Fn, Fn, Fu, Fu, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same]

open Classical in
/-- The representation of `T̃̃` by matrices whose rows and columns are the Stendhal triples, for
weights `cd a s` of the dots that do not change as a crossing on other strands passes the dot: a
generating piece acts by the matrix unit from its bottom triple to its top triple, times the
weight for a dot. -/
noncomputable def weightRep (cd : Fin (Multiset.card ν) → StendhalTriple lam ν → C)
    (h2 : ∀ (a : Fin (Multiset.card ν - 1)) (b : Fin (Multiset.card ν))
      (s : StendhalTriple lam ν), s.Adjacent a → b ≠ lo a → b ≠ hi a → cd b (s.swap a) = cd b s)
    (h3 : ∀ (m : Fin l) (s t : StendhalTriple lam ν) (h : s.Step m t)
      (b : Fin (Multiset.card ν)), b ≠ h.strand → cd b t = cd b s) :
    StendhalDiagramAlgebra.Block k lam ν →ₐ[k]
      Matrix (StendhalTriple lam ν) (StendhalTriple lam ν) C :=
  lift k lam (weightGen cd) (weightGen_rel k lam cd h2 h3)

open Classical in
/-- The matrix of a generating piece. -/
theorem weightRep_mk_ι (cd : Fin (Multiset.card ν) → StendhalTriple lam ν → C) (h2) (h3)
    (g : Gen lam ν) :
    weightRep k lam cd h2 h3 (mk k lam (FreeAlgebra.ι k g)) =
      Matrix.single (genTop g) (genBottom g) (dotWeight cd g) := by
  rw [weightRep, lift_mk, FreeAlgebra.lift_ι_apply, weightGen]

open Classical in
/-- A matrix unit on the diagonal with entry `c`, to the power `n`, times the idempotent matrix
unit at the same place, is the matrix unit with entry `c ^ n`. -/
theorem single_pow_mul_single {ι : Type*} [Fintype ι] (s : ι) (c : C) (n : ℕ) :
    Matrix.single s s c ^ n * Matrix.single s s (1 : C) = Matrix.single s s (c ^ n) := by
  induction n with
  | zero => rw [pow_zero, one_mul, pow_zero]
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, Matrix.single_mul_single_same, pow_succ']

end WeightRep

/-! ### Counting dots -/

section DotRep

open Classical in
/-- The representation of `T̃̃` that counts dots: a generating piece acts by the matrix unit from
its bottom triple to its top triple, times the variable `X` for a dot. -/
noncomputable def dotRep : StendhalDiagramAlgebra.Block k lam ν →ₐ[k]
    Matrix (StendhalTriple lam ν) (StendhalTriple lam ν) k[X] :=
  weightRep k lam (fun _ _ => X) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)

open Classical in
/-- The representation that counts dots takes the idempotent `e(s)` to the diagonal matrix unit at
`s`. -/
theorem dotRep_idem (s : StendhalTriple lam ν) :
    dotRep k lam (idem k lam s) = Matrix.single s s (1 : k[X]) :=
  weightRep_mk_ι k lam _ _ _ (Sum3.in₀ s)

open Classical in
/-- The representation that counts dots takes a dot on the black strand `a` of `e(s)` to the
diagonal matrix unit at `s` with entry `X`. -/
theorem dotRep_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    dotRep k lam (mk k lam (dotF a s)) = Matrix.single s s (X : k[X]) :=
  weightRep_mk_ι k lam _ _ _ (Sum3.in₁ (a, s))

open Classical in
/-- The representation that counts dots takes the crossing of the neighbouring black strands `a` and
`a + 1` of `e(s)` to the matrix unit with row `s.swap a`, the top triple of the crossing, and column
`s`, its bottom triple. -/
theorem dotRep_cross (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) :
    dotRep k lam (mk k lam (crossF a s h)) = Matrix.single (s.swap a) s (1 : k[X]) :=
  weightRep_mk_ι k lam _ _ _ (Sum3.in₂ (Sum3.in₀ ⟨(a, s), h⟩))

open Classical in
/-- The representation that counts dots takes the crossing from `s` to `t` in a step, where a black
strand passes from the right of the red strand `m` to its left, to the matrix unit with row `t` and
column `s`. -/
theorem dotRep_up {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    dotRep k lam (mk k lam (upF h)) = Matrix.single t s (1 : k[X]) :=
  weightRep_mk_ι k lam _ _ _ (Sum3.in₂ (Sum3.in₁ ⟨(m, s, t), h⟩))

open Classical in
/-- The representation that counts dots takes the crossing from `t` back to `s` in a step from `s`
to `t`, where a black strand passes from the left of the red strand `m` to its right, to the matrix
unit with row `s` and column `t`. -/
theorem dotRep_down {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    dotRep k lam (mk k lam (downF h)) = Matrix.single s t (1 : k[X]) :=
  weightRep_mk_ι k lam _ _ _ (Sum3.in₂ (Sum3.in₂ ⟨(m, s, t), h⟩))

open Classical in
/-- The matrix of the straight diagram `e(s)` with `n` dots on a strand. -/
theorem dotRep_dot_pow_mul_idem (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) (n : ℕ) :
    dotRep k lam (mk k lam (dotF a s) ^ n * idem k lam s) = Matrix.single s s (X ^ n : k[X]) := by
  rw [map_mul, map_pow, dotRep_dot, dotRep_idem, single_pow_mul_single]

/-- In `T̃̃` the straight diagrams `e(s)` with different numbers of dots on a strand are
different. -/
theorem dot_pow_mul_idem_injective [Nontrivial k] (a : Fin (Multiset.card ν))
    (s : StendhalTriple lam ν) :
    Function.Injective fun n : ℕ => mk k lam (dotF a s) ^ n * idem k lam s := by
  classical
  intro m n h
  have h1 := congrArg (fun x => dotRep k lam x s s) h
  simp only [dotRep_dot_pow_mul_idem, Matrix.single_apply_same] at h1
  have h2 := congrArg Polynomial.natDegree h1
  rwa [natDegree_X_pow, natDegree_X_pow] at h2

/-- In `T̃̃` the double crossing of two neighbouring black strands is not zero, whatever their
labels. -/
theorem cross_mul_cross_ne_zero [Nontrivial k] (a : Fin (Multiset.card ν - 1))
    (s : StendhalTriple lam ν) (h : s.Adjacent a) :
    mk k lam (crossF a (s.swap a) h) * mk k lam (crossF a s h) ≠ 0 := by
  classical
  intro h0
  have h1 := congrArg (fun x => dotRep k lam x ((s.swap a).swap a) s) h0
  simp only [map_mul, dotRep_cross, Matrix.single_mul_single_same, Matrix.single_apply_same,
    map_zero, Matrix.zero_apply, mul_one] at h1
  exact one_ne_zero h1

/-- In `T̃̃` a black strand that crosses a red strand and comes back is not the straight strand
with a positive number of dots. -/
theorem down_mul_up_ne [Nontrivial k] {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t)
    (a : Fin (Multiset.card ν)) {n : ℕ} (hn : n ≠ 0) :
    mk k lam (downF h) * mk k lam (upF h) ≠ mk k lam (dotF a s) ^ n * idem k lam s := by
  classical
  intro h0
  have h1 := congrArg (dotRep k lam) h0
  rw [dotRep_dot_pow_mul_idem, map_mul, dotRep_down, dotRep_up, Matrix.single_mul_single_same,
    mul_one] at h1
  have h2 := congrArg Polynomial.natDegree (congrFun (congrFun h1 s) s)
  rw [Matrix.single_apply_same, Matrix.single_apply_same, natDegree_X_pow, natDegree_one] at h2
  exact hn h2.symm

end DotRep

end General

/-! ### Exchanging the heights of pieces on different strands -/

section Far

variable {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- Over the zero ring `T̃̃` is zero. -/
theorem subsingleton_of_subsingleton [Subsingleton k] :
    Subsingleton (StendhalDiagramAlgebra.Block k lam ν) :=
  Module.subsingleton k _

/-- Dots on the strands of a straight diagram commute in `T̃̃`. -/
theorem dot_mul_dot_comm (a b : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    mk k lam (dotF a s) * mk k lam (dotF b s) = mk k lam (dotF b s) * mk k lam (dotF a s) := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · exact (subsingleton_of_subsingleton k lam).elim _ _
  rw [← map_mul, ← map_mul]
  refine mk_isotopyRel k lam (Or.inl ⟨a, b, s, rfl, rfl⟩) ?_
  rintro (⟨m, s', t', h', hp, -⟩ | ⟨m, s', t', h', hp, -⟩)
  · exact Sum.inl_ne_inr (Sum.inr.inj (ι_mul_ι_inj.1 hp).1)
  · exact Sum.inl_ne_inr (Sum.inr.inj (ι_mul_ι_inj.1 hp).1)

/-- In `T̃̃` a dot passes a crossing of two other black strands. -/
theorem cross_mul_dot_far {a : Fin (Multiset.card ν - 1)} {b : Fin (Multiset.card ν)}
    (s : StendhalTriple lam ν) (h : s.Adjacent a) (hb1 : b ≠ lo a) (hb2 : b ≠ hi a) :
    mk k lam (crossF a s h) * mk k lam (dotF b s) =
      mk k lam (dotF b (s.swap a)) * mk k lam (crossF a s h) := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · exact (subsingleton_of_subsingleton k lam).elim _ _
  rw [← map_mul, ← map_mul]
  refine mk_isotopyRel k lam (Or.inr (Or.inl ⟨a, b, s, h, hb1, hb2, rfl, rfl⟩)) ?_
  rintro (⟨m, s', t', h', hp, -⟩ | ⟨m, s', t', h', hp, -⟩)
  · exact Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj (ι_mul_ι_inj.1 hp).1))
  · exact Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj (ι_mul_ι_inj.1 hp).1))

/-- In `T̃̃` a dot passes the crossing of another black strand with a red strand, towards the
left. -/
theorem up_mul_dot_far {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t)
    {b : Fin (Multiset.card ν)} (hb : b ≠ h.strand) :
    mk k lam (upF h) * mk k lam (dotF b s) = mk k lam (dotF b t) * mk k lam (upF h) := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · exact (subsingleton_of_subsingleton k lam).elim _ _
  rw [← map_mul, ← map_mul]
  refine mk_isotopyRel k lam (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, m, s, t, h, rfl, rfl⟩)))) ?_
  rintro (⟨m', s', t', h', hp, -⟩ | ⟨m', s', t', h', hp, -⟩)
  · obtain ⟨h1, h2⟩ := ι_mul_ι_inj.1 hp
    have h3 := congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h1))))
    have h4 := Sum.inl.inj (Sum.inr.inj h2)
    simp only [Prod.mk.injEq] at h3 h4
    obtain ⟨rfl, rfl, rfl⟩ := h3
    exact hb h4.1
  · exact Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (ι_mul_ι_inj.1 hp).1)))

/-- In `T̃̃` a dot passes the crossing of another black strand with a red strand, towards the
right. -/
theorem down_mul_dot_far {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t)
    {b : Fin (Multiset.card ν)} (hb : b ≠ h.strand) :
    mk k lam (downF h) * mk k lam (dotF b t) = mk k lam (dotF b s) * mk k lam (downF h) := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · exact (subsingleton_of_subsingleton k lam).elim _ _
  rw [← map_mul, ← map_mul]
  refine mk_isotopyRel k lam
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, m, s, t, h, rfl, rfl⟩))))) ?_
  rintro (⟨m', s', t', h', hp, -⟩ | ⟨m', s', t', h', hp, -⟩)
  · exact Sum.inr_ne_inl (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (ι_mul_ι_inj.1 hp).1)))
  · obtain ⟨h1, h2⟩ := ι_mul_ι_inj.1 hp
    have h3 := congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h1))))
    have h4 := Sum.inl.inj (Sum.inr.inj h2)
    simp only [Prod.mk.injEq] at h3 h4
    obtain ⟨rfl, rfl, rfl⟩ := h3
    exact hb h4.1

end Far

/-! ### One red strand and one black strand -/

section OneStrand

open StendhalTriple (oneRight oneLeft oneRight_step)

variable (lam : Fin 1 → I → ℕ) (i : I)

open Classical in
/-- For one red strand and one black strand, the representation of `T̃̃` in which a dot on the
right of the red strand acts by a matrix unit and a dot on its left acts by zero. -/
noncomputable def sideRep : StendhalDiagramAlgebra.Block k lam ({i} : Multiset I) →ₐ[k]
    Matrix (StendhalTriple lam ({i} : Multiset I)) (StendhalTriple lam ({i} : Multiset I)) k :=
  weightRep k lam (fun _ s => if s.kappa 0 = 0 then 1 else 0)
    (fun a => absurd a.2 (by simp))
    (fun _ _ _ h b hb => absurd (Fin.ext (by
      have h1 := b.2
      have h2 := h.strand.2
      simp only [Multiset.card_singleton] at h1 h2
      omega)) hb)

open Classical in
/-- The matrix of the dot on the black strand on the right of the red strand. -/
theorem sideRep_dot_oneRight (b : Fin (Multiset.card ({i} : Multiset I))) :
    sideRep k lam i (mk k lam (dotF b (oneRight lam i))) =
      Matrix.single (oneRight lam i) (oneRight lam i) 1 := by
  refine (weightRep_mk_ι k lam _ _ _ (Sum3.in₁ (b, oneRight lam i))).trans ?_
  show Matrix.single (oneRight lam i) (oneRight lam i)
    (if (oneRight lam i).kappa 0 = 0 then (1 : k) else 0) = _
  have h : (oneRight lam i).kappa 0 = 0 := rfl
  rw [if_pos h]

open Classical in
/-- The matrix of the dot on the black strand on the left of the red strand. -/
theorem sideRep_dot_oneLeft (b : Fin (Multiset.card ({i} : Multiset I))) :
    sideRep k lam i (mk k lam (dotF b (oneLeft lam i))) = 0 := by
  refine (weightRep_mk_ι k lam _ _ _ (Sum3.in₁ (b, oneLeft lam i))).trans ?_
  have h : (oneLeft lam i).kappa 0 ≠ 0 := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  show Matrix.single (oneLeft lam i) (oneLeft lam i)
    (if (oneLeft lam i).kappa 0 = 0 then (1 : k) else 0) = 0
  rw [if_neg h, Matrix.single_zero]

open Classical in
/-- The matrix of the crossing in which the black strand passes to the left of the red strand. -/
theorem sideRep_up :
    sideRep k lam i (mk k lam (upF (oneRight_step (lam := lam) (i := i)))) =
      Matrix.single (oneLeft lam i) (oneRight lam i) 1 := by
  exact weightRep_mk_ι k lam _ _ _
    (Sum3.in₂ (Sum3.in₁ ⟨(0, oneRight lam i, oneLeft lam i), oneRight_step⟩))

open Classical in
/-- The matrix of the crossing in which the black strand passes to the right of the red strand. -/
theorem sideRep_down :
    sideRep k lam i (mk k lam (downF (oneRight_step (lam := lam) (i := i)))) =
      Matrix.single (oneRight lam i) (oneLeft lam i) 1 := by
  exact weightRep_mk_ι k lam _ _ _
    (Sum3.in₂ (Sum3.in₂ ⟨(0, oneRight lam i, oneLeft lam i), oneRight_step⟩))

/-- With one red strand and one black strand, in `T̃̃` a dot does not pass through the crossing
of its strand with the red strand towards the left. -/
theorem up_mul_dot_ne [Nontrivial k] (b : Fin (Multiset.card ({i} : Multiset I))) :
    mk k lam (upF (oneRight_step (lam := lam) (i := i))) * mk k lam (dotF b (oneRight lam i)) ≠
      mk k lam (dotF b (oneLeft lam i)) * mk k lam (upF (oneRight_step (lam := lam) (i := i))) := by
  classical
  intro h0
  have h1 := congrArg (sideRep k lam i) h0
  rw [map_mul, map_mul, sideRep_up, sideRep_dot_oneRight, sideRep_dot_oneLeft, zero_mul,
    Matrix.single_mul_single_same, mul_one] at h1
  have h2 := congrFun (congrFun h1 (oneLeft lam i)) (oneRight lam i)
  rw [Matrix.single_apply_same, Matrix.zero_apply] at h2
  exact one_ne_zero h2

/-- With one red strand and one black strand, in `T̃̃` a dot does not pass through the crossing
of its strand with the red strand towards the right. -/
theorem down_mul_dot_ne [Nontrivial k] (b : Fin (Multiset.card ({i} : Multiset I))) :
    mk k lam (downF (oneRight_step (lam := lam) (i := i))) * mk k lam (dotF b (oneLeft lam i)) ≠
      mk k lam (dotF b (oneRight lam i)) *
        mk k lam (downF (oneRight_step (lam := lam) (i := i))) := by
  classical
  intro h0
  have h1 := congrArg (sideRep k lam i) h0
  rw [map_mul, map_mul, sideRep_down, sideRep_dot_oneRight, sideRep_dot_oneLeft, mul_zero,
    Matrix.single_mul_single_same, mul_one] at h1
  have h2 := congrFun (congrFun h1 (oneRight lam i)) (oneLeft lam i)
  rw [Matrix.single_apply_same, Matrix.zero_apply] at h2
  exact zero_ne_one h2

end OneStrand

/-! ### No black strands -/

section NoBlack

variable {l : ℕ} (lam : Fin l → I → ℕ)

/-- Without black strands the only diagram is the straight one, and `T̃̃` is the ground ring. -/
theorem algebraMap_zero_bijective :
    Function.Bijective (algebraMap k (StendhalDiagramAlgebra.Block k lam (0 : Multiset I))) := by
  constructor
  · intro c d h
    have h1 := congrArg (fun x => StendhalAlgebra.toBase (fun _ _ => 0) lam
      (toStendhal k lam (fun _ _ => 0) x)) h
    simpa only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using h1
  · intro x
    obtain ⟨p, rfl⟩ := mk_surjective k lam x
    have hS : ∀ p : FreeAlgebra k (Gen lam (0 : Multiset I)),
        mk k lam p ∈ (⊥ : Subalgebra k (StendhalDiagramAlgebra.Block k lam (0 : Multiset I))) := by
      intro p
      induction p using FreeAlgebra.induction with
      | grade0 c => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
      | grade1 g =>
        rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
        · have : Subsingleton (StendhalTriple lam (0 : Multiset I)) :=
            StendhalTriple.subsingleton_zero
          have h1 : idem k lam s = 1 := by
            rw [← sum_idem k lam]
            exact (Finset.sum_eq_single s (fun t _ ht => absurd (Subsingleton.elim t s) ht)
              (fun h => absurd (Finset.mem_univ s) h)).symm
          show idem k lam s ∈ _
          rw [h1]
          exact Subalgebra.one_mem _
        · exact absurd a.2 (by simp)
        · exact absurd a.2 (by simp)
        · exact absurd h StendhalTriple.not_step_zero
        · exact absurd h StendhalTriple.not_step_zero
      | mul p q hp hq => rw [map_mul]; exact Subalgebra.mul_mem _ hp hq
      | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (hS p)
    exact ⟨c, hc⟩

end NoBlack

end StendhalDiagramAlgebra

end KLR
