import Canon.KLR.TensorProductAlgebra
import Canon.Lemmas.KLR.Examples
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Matrix.Basis

/-!
# Lemmas on Webster's tensor product algebras

* Stendhal triples: extensionality, finiteness, steps.
* The defining relations of `KLR.StendhalAlgebra Q lam ν` as lemmas about its generators, and
  its universal property (`StendhalAlgebra.lift`, `StendhalAlgebra.hom_ext`).
* The quotient `KLR.TensorProductAlgebra Q lam ν`: its universal property, and the vanishing
  of the idempotents of violated triples.
-/

universe u v w

set_option linter.unusedSimpArgs false

open Finset

namespace KLR

open KLRAlgebra (Seq lo hi evalTwo divDiff)

variable {I : Type u}

namespace StendhalTriple

variable {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- Two triples with the same labels and the same positions of the red strands are equal. -/
@[ext]
theorem ext {s t : StendhalTriple lam ν} (h1 : s.seq = t.seq) (h2 : s.kappa = t.kappa) : s = t := by
  show StendhalTriple.mk s.seq s.kappa = StendhalTriple.mk t.seq t.kappa
  rw [h1, h2]

/-- There are finitely many Stendhal triples. -/
instance finite : Finite (StendhalTriple lam ν) :=
  Finite.of_injective (fun s : StendhalTriple lam ν => (s.seq, (s.kappa : Fin l → _)))
    (fun _ _ h => ext (congrArg Prod.fst h) (DFunLike.coe_injective (congrArg Prod.snd h)))

/-- The finitely many triples for given red strands and labels, as a finite type. -/
noncomputable instance fintype : Fintype (StendhalTriple lam ν) := Fintype.ofFinite _

/-- Exchanging two neighbouring black strands exchanges their labels. -/
@[simp] theorem swap_seq (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν) :
    (s.swap a).seq = s.seq.swap a := rfl

/-- Exchanging two neighbouring black strands does not move the red strands. -/
@[simp] theorem swap_kappa (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν) :
    (s.swap a).kappa = s.kappa := rfl

/-- Exchanging two neighbouring black strands twice gives the triple back. -/
@[simp] theorem swap_swap (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν) :
    (s.swap a).swap a = s :=
  ext (KLRAlgebra.Seq.swap_swap a s.seq) rfl

/-- Exchanging two neighbouring black strands with the same label does not change the triple. -/
theorem swap_eq_self {a : Fin (Multiset.card ν - 1)} {s : StendhalTriple lam ν}
    (h : s.seq (lo a) = s.seq (hi a)) : s.swap a = s :=
  ext (KLRAlgebra.Seq.swap_eq_self h) rfl

/-- A step keeps the labels of the black strands. -/
theorem Step.seq_eq {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) : t.seq = s.seq :=
  h.1

/-- After a step at the `m`-th red strand this strand has one more black strand on its left. -/
theorem Step.kappa_eq {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) :
    (t.kappa m : ℕ) = s.kappa m + 1 := h.2.1

/-- A step at the `m`-th red strand does not move the other red strands. -/
theorem Step.kappa_eq_of_ne {s t : StendhalTriple lam ν} {m m' : Fin l} (h : s.Step m t)
    (hm : m' ≠ m) : t.kappa m' = s.kappa m' := h.2.2 m' hm

/-- The black strand that crosses in a step at the `m`-th red strand is the one with `κ(m)` black
strands on its left. -/
@[simp] theorem Step.strand_val {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) :
    (h.strand : ℕ) = s.kappa m := rfl

/-- A step changes the triple. -/
theorem Step.ne {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) : s ≠ t := by
  rintro rfl
  have := h.kappa_eq
  omega

/-- A step moves a red strand: the two triples have different maps `κ`. -/
theorem Step.kappa_ne {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) :
    s.kappa ≠ t.kappa := by
  intro h'
  have := h.kappa_eq
  rw [h'] at this
  omega

/-- The target of a step from `s` at the `m`-th red strand is unique. -/
theorem Step.unique {s t t' : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t)
    (h' : s.Step m t') : t = t' := by
  refine ext (h.seq_eq.trans h'.seq_eq.symm) (OrderHom.ext _ _ (funext fun m' => ?_))
  by_cases hm : m' = m
  · subst hm
    exact Fin.ext (h.kappa_eq.trans h'.kappa_eq.symm)
  · rw [h.kappa_eq_of_ne hm, h'.kappa_eq_of_ne hm]

/-- The source of a step to `t` at the `m`-th red strand is unique. -/
theorem Step.unique_left {s s' t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t)
    (h' : s'.Step m t) : s = s' := by
  refine ext (h.seq_eq.symm.trans h'.seq_eq) (OrderHom.ext _ _ (funext fun m' => ?_))
  by_cases hm : m' = m
  · subst hm
    have h1 := h.kappa_eq
    have h2 := h'.kappa_eq
    exact Fin.ext (by omega)
  · rw [← h.kappa_eq_of_ne hm, ← h'.kappa_eq_of_ne hm]

/-- A step is compatible with the exchange of two labels. -/
theorem Step.swap {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t)
    (a : Fin (Multiset.card ν - 1)) : (s.swap a).Step m (t.swap a) :=
  ⟨by rw [swap_seq, swap_seq, h.seq_eq], h.2.1, h.2.2⟩

/-- A step between the triples with two neighbouring black strands exchanged has the same crossing
strand. -/
theorem Step.strand_swap {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t)
    (a : Fin (Multiset.card ν - 1)) (h' : (s.swap a).Step m (t.swap a)) :
    h'.strand = h.strand := rfl

/-- In two successive steps at the same red strand, the second black strand is the right
neighbour of the first. -/
theorem Step.strand_succ {s t u : StendhalTriple lam ν} {m : Fin l} (h1 : s.Step m t)
    (h2 : t.Step m u) : (h2.strand : ℕ) = h1.strand + 1 := by
  rw [Step.strand_val, Step.strand_val, h1.kappa_eq]

/-- The step from `s` at the `m`-th red strand exists when the red strand has a black strand on
its right and the next red strand, if any, lies beyond that black strand. -/
theorem exists_step (s : StendhalTriple lam ν) (m : Fin l) (h1 : (s.kappa m : ℕ) < Multiset.card ν)
    (h2 : ∀ m', m < m' → s.kappa m < s.kappa m') : ∃ t, s.Step m t := by
  classical
  have hmono : Monotone (Function.update (s.kappa : Fin l → Fin (Multiset.card ν + 1)) m
      ⟨s.kappa m + 1, by omega⟩) := by
    intro x y hxy
    by_cases hx : x = m
    · by_cases hy : y = m
      · rw [hx, hy]
      · rw [hx, Function.update_self, Function.update_of_ne hy]
        have h3 := h2 y (lt_of_le_of_ne (hx ▸ hxy) (Ne.symm hy))
        rw [Fin.lt_def] at h3
        rw [Fin.le_def]
        simp only
        omega
    · by_cases hy : y = m
      · rw [hy, Function.update_self, Function.update_of_ne hx]
        have h3 := s.kappa.monotone (hy ▸ hxy)
        rw [Fin.le_def] at h3 ⊢
        simp only
        omega
      · rw [Function.update_of_ne hx, Function.update_of_ne hy]
        exact s.kappa.monotone hxy
  refine ⟨⟨s.seq, ⟨_, hmono⟩⟩, rfl, ?_, fun m' hm => ?_⟩
  · show ((Function.update (s.kappa : Fin l → Fin (Multiset.card ν + 1)) m
      ⟨s.kappa m + 1, _⟩ m : Fin _) : ℕ) = _
    rw [Function.update_self]
  · show Function.update (s.kappa : Fin l → Fin (Multiset.card ν + 1)) m _ m' = _
    rw [Function.update_of_ne hm]

end StendhalTriple

namespace StendhalAlgebra

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- A defining relation holds in `StendhalAlgebra Q lam ν`. -/
theorem mk_rel {p q : FreeAlgebra k (Gen lam ν)} (h : Rel Q lam ν p q) :
    mk Q lam p = mk Q lam q :=
  RingQuot.mkAlgHom_rel k h

/-- Every element of `T̃^λ` is the class of an element of the free algebra. -/
theorem mk_surjective :
    Function.Surjective (mk Q lam : FreeAlgebra k (Gen lam ν) → StendhalAlgebra Q lam ν) :=
  RingQuot.mkAlgHom_surjective k _

/-- The relations of composition hold in `T̃^λ`. -/
theorem mk_idemRel {p q : FreeAlgebra k (Gen lam ν)} (h : IdemRel p q) :
    mk Q lam p = mk Q lam q := mk_rel Q lam (Or.inl h)

/-- The relations of isotopy hold in `T̃^λ`. -/
theorem mk_isotopyRel {p q : FreeAlgebra k (Gen lam ν)} (h : IsotopyRel p q) :
    mk Q lam p = mk Q lam q := mk_rel Q lam (Or.inr (Or.inl h))

/-- The relations of the Khovanov–Lauda–Rouquier algebra hold in `T̃^λ`. -/
theorem mk_blackRel {p q : FreeAlgebra k (Gen lam ν)} (h : BlackRel Q p q) :
    mk Q lam p = mk Q lam q := mk_rel Q lam (Or.inr (Or.inr (Or.inl h)))

/-- The relations between black strands and a red strand hold in `T̃^λ`. -/
theorem mk_redRel {p q : FreeAlgebra k (Gen lam ν)} (h : RedRel lam p q) :
    mk Q lam p = mk Q lam q := mk_rel Q lam (Or.inr (Or.inr (Or.inr h)))

/-- The class of the generator `e(s)` is `idem Q lam s`. -/
@[simp] theorem mk_idemF (s : StendhalTriple lam ν) : mk Q lam (idemF s) = idem Q lam s := rfl

/-- The class of a generating dot is `dot Q lam a s`. -/
@[simp] theorem mk_dotF (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    mk Q lam (dotF a s) = dot Q lam a s := rfl

/-- The class of a generating crossing of black strands is `cross Q lam a s h`. -/
@[simp] theorem mk_crossF (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) : mk Q lam (crossF a s h) = cross Q lam a s h := rfl

/-- The class of a generating crossing towards the left of a red strand is `up Q lam h`. -/
@[simp] theorem mk_upF {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    mk Q lam (upF h) = up Q lam h := rfl

/-- The class of a generating crossing towards the right of a red strand is `down Q lam h`. -/
@[simp] theorem mk_downF {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    mk Q lam (downF h) = down Q lam h := rfl

/-! ### Composition of diagrams -/

/-- The elements `e(s)` of `T̃^λ` are idempotents. -/
@[simp]
theorem idem_mul_idem (s : StendhalTriple lam ν) : idem Q lam s * idem Q lam s = idem Q lam s := by
  have h := mk_idemRel Q lam (p := idemF s * idemF s) (q := idemF s) (Or.inl ⟨s, rfl, rfl⟩)
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- The idempotents of different triples are orthogonal in `T̃^λ`. -/
theorem idem_mul_idem_of_ne {s t : StendhalTriple lam ν} (h : s ≠ t) :
    idem Q lam s * idem Q lam t = 0 := by
  have h := mk_idemRel Q lam (p := idemF s * idemF t) (q := 0)
    (Or.inr (Or.inl ⟨s, t, h, rfl, rfl⟩))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- The idempotents `e(s)` add up to `1` (as a finite sum over the type of triples). -/
theorem finsum_idem : ∑ᶠ s : StendhalTriple lam ν, idem Q lam s = 1 := by
  have := mk_idemRel Q lam (p := ∑ᶠ s : StendhalTriple lam ν, idemF s) (q := 1)
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  rw [map_one] at this
  rw [← this]
  exact ((AddMonoidHomClass.toAddMonoidHom (mk Q lam)).map_finsum (Set.toFinite _)).symm

/-- The idempotents `e(s)` add up to `1`. -/
theorem sum_idem : ∑ s : StendhalTriple lam ν, idem Q lam s = 1 := by
  rw [← finsum_eq_sum_of_fintype, finsum_idem]

/-- A dot on `e(s)` is a diagram from `s` to `s`. -/
theorem idem_mul_dot_mul_idem (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    idem Q lam s * dot Q lam a s * idem Q lam s = dot Q lam a s := by
  have h := mk_idemRel Q lam (p := idemF s * dotF a s * idemF s) (q := dotF a s)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, s, rfl, rfl⟩))))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- A dot on `e(s)` absorbs `e(s)` on the left. -/
@[simp]
theorem idem_mul_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    idem Q lam s * dot Q lam a s = dot Q lam a s := by
  rw [← idem_mul_dot_mul_idem, ← mul_assoc, ← mul_assoc, idem_mul_idem]

/-- A dot on `e(s)` absorbs `e(s)` on the right. -/
@[simp]
theorem dot_mul_idem (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    dot Q lam a s * idem Q lam s = dot Q lam a s := by
  rw [← idem_mul_dot_mul_idem, mul_assoc, idem_mul_idem]

/-- The crossing of the black strands `a`, `a + 1` of `e(s)` is a diagram from `s` to `s_a s`. -/
theorem idem_mul_cross_mul_idem (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) :
    idem Q lam (s.swap a) * cross Q lam a s h * idem Q lam s = cross Q lam a s h := by
  have h := mk_idemRel Q lam (p := idemF (s.swap a) * crossF a s h * idemF s)
    (q := crossF a s h) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, s, h, rfl, rfl⟩)))))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- A crossing of black strands absorbs the idempotent of its top triple on the left. -/
@[simp]
theorem idem_mul_cross (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) : idem Q lam (s.swap a) * cross Q lam a s h = cross Q lam a s h := by
  rw [← idem_mul_cross_mul_idem, ← mul_assoc, ← mul_assoc, idem_mul_idem]

/-- A crossing of black strands absorbs the idempotent of its bottom triple on the right. -/
@[simp]
theorem cross_mul_idem (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) : cross Q lam a s h * idem Q lam s = cross Q lam a s h := by
  rw [← idem_mul_cross_mul_idem, mul_assoc, idem_mul_idem]

/-- The crossing `up` of a step from `s` to `t` is a diagram from `s` to `t`. -/
theorem idem_mul_up_mul_idem {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    idem Q lam t * up Q lam h * idem Q lam s = up Q lam h := by
  have h := mk_idemRel Q lam (p := idemF t * upF h * idemF s) (q := upF h)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, s, t, h, rfl, rfl⟩))))))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- The crossing `up` of a step absorbs the idempotent of its top triple on the left. -/
@[simp]
theorem idem_mul_up {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    idem Q lam t * up Q lam h = up Q lam h := by
  rw [← idem_mul_up_mul_idem, ← mul_assoc, ← mul_assoc, idem_mul_idem]

/-- The crossing `up` of a step absorbs the idempotent of its bottom triple on the right. -/
@[simp]
theorem up_mul_idem {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    up Q lam h * idem Q lam s = up Q lam h := by
  rw [← idem_mul_up_mul_idem, mul_assoc, idem_mul_idem]

/-- The crossing `down` of a step from `s` to `t` is a diagram from `t` to `s`. -/
theorem idem_mul_down_mul_idem {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    idem Q lam s * down Q lam h * idem Q lam t = down Q lam h := by
  have h := mk_idemRel Q lam (p := idemF s * downF h * idemF t) (q := downF h)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m, s, t, h, rfl, rfl⟩))))))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- The crossing `down` of a step absorbs the idempotent of its top triple on the left. -/
@[simp]
theorem idem_mul_down {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    idem Q lam s * down Q lam h = down Q lam h := by
  rw [← idem_mul_down_mul_idem, ← mul_assoc, ← mul_assoc, idem_mul_idem]

/-- The crossing `down` of a step absorbs the idempotent of its bottom triple on the right. -/
@[simp]
theorem down_mul_idem {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    down Q lam h * idem Q lam t = down Q lam h := by
  rw [← idem_mul_down_mul_idem, mul_assoc, idem_mul_idem]

/-! ### Isotopies -/

/-- Dots on the same triple commute. -/
theorem dot_mul_dot_comm (a b : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    dot Q lam a s * dot Q lam b s = dot Q lam b s * dot Q lam a s := by
  have h := mk_isotopyRel Q lam (p := dotF a s * dotF b s) (q := dotF b s * dotF a s)
    (Or.inl ⟨a, b, s, rfl, rfl⟩)
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- A dot on a third black strand passes through a crossing of two black strands. -/
theorem cross_mul_dot_far {a : Fin (Multiset.card ν - 1)} {b : Fin (Multiset.card ν)}
    (s : StendhalTriple lam ν) (h : s.Adjacent a) (h1 : b ≠ lo a) (h2 : b ≠ hi a) :
    cross Q lam a s h * dot Q lam b s = dot Q lam b (s.swap a) * cross Q lam a s h := by
  have h := mk_isotopyRel Q lam (p := crossF a s h * dotF b s)
    (q := dotF b (s.swap a) * crossF a s h) (Or.inr (Or.inl ⟨a, b, s, h, h1, h2, rfl, rfl⟩))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- Crossings of two disjoint pairs of neighbouring black strands commute. -/
theorem cross_mul_cross_far {a b : Fin (Multiset.card ν - 1)} (s : StendhalTriple lam ν)
    (ha : s.Adjacent a) (hb : s.Adjacent b) (h1 : a ≠ b) (h2 : hi a ≠ lo b) (h3 : hi b ≠ lo a) :
    cross Q lam a (s.swap b) ha * cross Q lam b s hb =
      cross Q lam b (s.swap a) hb * cross Q lam a s ha := by
  have h := mk_isotopyRel Q lam (p := crossF a (s.swap b) ha * crossF b s hb)
    (q := crossF b (s.swap a) hb * crossF a s ha)
    (Or.inr (Or.inr (Or.inl ⟨a, b, s, ha, hb, h1, h2, h3, rfl, rfl⟩)))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- A dot passes through a crossing of a black and a red strand. -/
theorem up_mul_dot (b : Fin (Multiset.card ν)) {m : Fin l} {s t : StendhalTriple lam ν}
    (h : s.Step m t) : up Q lam h * dot Q lam b s = dot Q lam b t * up Q lam h := by
  have h := mk_isotopyRel Q lam (p := upF h * dotF b s) (q := dotF b t * upF h)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, m, s, t, h, rfl, rfl⟩))))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- A dot passes through a crossing of a black and a red strand. -/
theorem down_mul_dot (b : Fin (Multiset.card ν)) {m : Fin l} {s t : StendhalTriple lam ν}
    (h : s.Step m t) : down Q lam h * dot Q lam b t = dot Q lam b s * down Q lam h := by
  have h := mk_isotopyRel Q lam (p := downF h * dotF b t) (q := dotF b s * downF h)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, m, s, t, h, rfl, rfl⟩)))))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- A crossing of two black strands passes through a crossing `up` of another black strand with a
red strand. -/
theorem cross_mul_up (a : Fin (Multiset.card ν - 1)) {m : Fin l} {s t : StendhalTriple lam ν}
    (h : s.Step m t) (hs : s.Adjacent a) (ht : t.Adjacent a) :
    cross Q lam a t ht * up Q lam h = up Q lam (h.swap a) * cross Q lam a s hs := by
  have h := mk_isotopyRel Q lam (p := crossF a t ht * upF h)
    (q := upF (h.swap a) * crossF a s hs)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨a, m, s, t, h, h.swap a, hs, ht, rfl, rfl⟩))))))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- A crossing of two black strands passes through a crossing `down` of another black strand with a
red strand. -/
theorem cross_mul_down (a : Fin (Multiset.card ν - 1)) {m : Fin l} {s t : StendhalTriple lam ν}
    (h : s.Step m t) (hs : s.Adjacent a) (ht : t.Adjacent a) :
    cross Q lam a s hs * down Q lam h = down Q lam (h.swap a) * cross Q lam a t ht := by
  have h := mk_isotopyRel Q lam (p := crossF a s hs * downF h)
    (q := downF (h.swap a) * crossF a t ht)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨a, m, s, t, h, h.swap a, hs, ht, rfl, rfl⟩)))))))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- Crossings towards the left at two different red strands commute. -/
theorem up_mul_up_comm {m m' : Fin l} {s t t' u : StendhalTriple lam ν} (h1 : s.Step m t)
    (h2 : t.Step m' u) (h1' : s.Step m' t') (h2' : t'.Step m u) (hm : m ≠ m') :
    up Q lam h2 * up Q lam h1 = up Q lam h2' * up Q lam h1' := by
  have h := mk_isotopyRel Q lam (p := upF h2 * upF h1) (q := upF h2' * upF h1')
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩))))))))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- Crossings towards the right at two different red strands commute. -/
theorem down_mul_down_comm {m m' : Fin l} {s t t' u : StendhalTriple lam ν} (h1 : s.Step m t)
    (h2 : t.Step m' u) (h1' : s.Step m' t') (h2' : t'.Step m u) (hm : m ≠ m') :
    down Q lam h1 * down Q lam h2 = down Q lam h1' * down Q lam h2' := by
  have h := mk_isotopyRel Q lam (p := downF h1 * downF h2) (q := downF h1' * downF h2')
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩)))))))))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- A crossing towards the left at one red strand commutes with a crossing towards the right at
another red strand. -/
theorem down_mul_up_comm {m m' : Fin l} {s t t' u : StendhalTriple lam ν} (h1 : s.Step m t)
    (h2 : u.Step m' t) (h1' : t'.Step m' s) (h2' : t'.Step m u) (hm : m ≠ m') :
    down Q lam h2 * up Q lam h1 = up Q lam h2' * down Q lam h1' := by
  have h := mk_isotopyRel Q lam (p := downF h2 * upF h1) (q := upF h2' * downF h1')
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩)))))))))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-! ### The relations of the Khovanov–Lauda–Rouquier algebra -/

/-- For different labels a dot on the left strand slides through a crossing of two black strands. -/
theorem cross_mul_dot_lo_of_ne {a : Fin (Multiset.card ν - 1)} {s : StendhalTriple lam ν}
    (h : s.Adjacent a) (hne : s.seq (lo a) ≠ s.seq (hi a)) :
    cross Q lam a s h * dot Q lam (lo a) s = dot Q lam (hi a) (s.swap a) * cross Q lam a s h := by
  have h := mk_blackRel Q lam (p := crossF a s h * dotF (lo a) s)
    (q := dotF (hi a) (s.swap a) * crossF a s h) (Or.inl ⟨a, s, h, hne, rfl, rfl⟩)
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- For different labels a dot on the right strand slides through a crossing of two black
strands. -/
theorem cross_mul_dot_hi_of_ne {a : Fin (Multiset.card ν - 1)} {s : StendhalTriple lam ν}
    (h : s.Adjacent a) (hne : s.seq (lo a) ≠ s.seq (hi a)) :
    cross Q lam a s h * dot Q lam (hi a) s = dot Q lam (lo a) (s.swap a) * cross Q lam a s h := by
  have h := mk_blackRel Q lam (p := crossF a s h * dotF (hi a) s)
    (q := dotF (lo a) (s.swap a) * crossF a s h) (Or.inr (Or.inl ⟨a, s, h, hne, rfl, rfl⟩))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- For equal labels a dot on the left strand slides through a crossing of two black strands up to
`e(s)`. -/
theorem cross_mul_dot_lo_of_eq {a : Fin (Multiset.card ν - 1)} {s : StendhalTriple lam ν}
    (h : s.Adjacent a) (heq : s.seq (lo a) = s.seq (hi a)) :
    cross Q lam a s h * dot Q lam (lo a) s =
      dot Q lam (hi a) s * cross Q lam a s h + idem Q lam s := by
  have h := mk_blackRel Q lam (p := crossF a s h * dotF (lo a) s)
    (q := dotF (hi a) s * crossF a s h + idemF s)
    (Or.inr (Or.inr (Or.inl ⟨a, s, h, heq, rfl, rfl⟩)))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- For equal labels a dot on the right strand slides through a crossing of two black strands up to
`e(s)`. -/
theorem cross_mul_dot_hi_of_eq {a : Fin (Multiset.card ν - 1)} {s : StendhalTriple lam ν}
    (h : s.Adjacent a) (heq : s.seq (lo a) = s.seq (hi a)) :
    cross Q lam a s h * dot Q lam (hi a) s + idem Q lam s =
      dot Q lam (lo a) s * cross Q lam a s h := by
  have h := mk_blackRel Q lam (p := crossF a s h * dotF (hi a) s + idemF s)
    (q := dotF (lo a) s * crossF a s h)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, s, h, heq, rfl, rfl⟩))))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- The double crossing of two neighbouring black strands with the same label is zero. -/
theorem cross_mul_cross_of_eq {a : Fin (Multiset.card ν - 1)} {s : StendhalTriple lam ν}
    (h : s.Adjacent a) (heq : s.seq (lo a) = s.seq (hi a)) :
    cross Q lam a (s.swap a) h * cross Q lam a s h = 0 := by
  have h := mk_blackRel Q lam (p := crossF a (s.swap a) h * crossF a s h) (q := 0)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, s, h, heq, rfl, rfl⟩)))))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- The double crossing of two neighbouring black strands with different labels `i`, `j` is `Q_{ij}`
of the two dots. -/
theorem cross_mul_cross_of_ne {a : Fin (Multiset.card ν - 1)} {s : StendhalTriple lam ν}
    (h : s.Adjacent a) (hne : s.seq (lo a) ≠ s.seq (hi a)) :
    cross Q lam a (s.swap a) h * cross Q lam a s h =
      evalTwo (Q (s.seq (lo a)) (s.seq (hi a))) (idem Q lam s) (dot Q lam (lo a) s)
        (dot Q lam (hi a) s) := by
  have h := mk_blackRel Q lam
    (p := crossF a (s.swap a) h * crossF a s h)
    (q := evalTwo (Q (s.seq (lo a)) (s.seq (hi a))) (idemF s) (dotF (lo a) s) (dotF (hi a) s))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, s, h, hne, rfl, rfl⟩))))))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- The braid relation for three neighbouring black strands, when the labels are not `i`, `j`, `i`
with `i ≠ j`. -/
theorem braid {a b : Fin (Multiset.card ν - 1)} (s : StendhalTriple lam ν) (ha : s.Adjacent a)
    (hb : s.Adjacent b) (hab : hi a = lo b)
    (h : ¬ (s.seq (lo a) = s.seq (hi b) ∧ s.seq (lo a) ≠ s.seq (hi a))) :
    cross Q lam a ((s.swap a).swap b) ha * cross Q lam b (s.swap a) hb * cross Q lam a s ha =
      cross Q lam b ((s.swap b).swap a) hb * cross Q lam a (s.swap b) ha * cross Q lam b s hb := by
  have h := mk_blackRel Q lam
    (p := crossF a ((s.swap a).swap b) ha * crossF b (s.swap a) hb * crossF a s ha)
    (q := crossF b ((s.swap b).swap a) hb * crossF a (s.swap b) ha * crossF b s hb)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨a, b, s, ha, hb, hab, h, rfl, rfl⟩)))))))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- The braid relation for three neighbouring black strands with labels `i`, `j`, `i`, `i ≠ j`: the
two sides differ by the divided difference of `Q_{ij}`. -/
theorem braid_of_eq {a b : Fin (Multiset.card ν - 1)} {s : StendhalTriple lam ν}
    (ha : s.Adjacent a) (hb : s.Adjacent b) (hab : hi a = lo b)
    (h1 : s.seq (lo a) = s.seq (hi b)) (h2 : s.seq (lo a) ≠ s.seq (hi a)) :
    cross Q lam a ((s.swap a).swap b) ha * cross Q lam b (s.swap a) hb * cross Q lam a s ha =
      cross Q lam b ((s.swap b).swap a) hb * cross Q lam a (s.swap b) ha * cross Q lam b s hb +
        divDiff (Q (s.seq (lo a)) (s.seq (hi a))) (idem Q lam s) (dot Q lam (lo a) s)
          (dot Q lam (hi a) s) (dot Q lam (hi b) s) := by
  have h := mk_blackRel Q lam
    (p := crossF a ((s.swap a).swap b) ha * crossF b (s.swap a) hb * crossF a s ha)
    (q := crossF b ((s.swap b).swap a) hb * crossF a (s.swap b) ha * crossF b s hb +
      divDiff (Q (s.seq (lo a)) (s.seq (hi a))) (idemF s) (dotF (lo a) s) (dotF (hi a) s)
        (dotF (hi b) s))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨a, b, s, ha, hb, hab, h1, h2, rfl, rfl⟩)))))))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-! ### Relations with a red strand -/

/-- A black strand with label `i` that crosses the `m`-th red strand to the left and comes back
is the straight strand with `λ_m^i` dots. -/
theorem down_mul_up {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    down Q lam h * up Q lam h = dot Q lam h.strand s ^ lam m (s.seq h.strand) * idem Q lam s := by
  have h := mk_redRel Q lam (p := downF h * upF h)
    (q := dotF h.strand s ^ lam m (s.seq h.strand) * idemF s) (Or.inl ⟨m, s, t, h, rfl, rfl⟩)
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- A black strand with label `i` that crosses the `m`-th red strand to the right and comes
back is the straight strand with `λ_m^i` dots. -/
theorem up_mul_down {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    up Q lam h * down Q lam h = dot Q lam h.strand t ^ lam m (s.seq h.strand) * idem Q lam t := by
  have h := mk_redRel Q lam (p := upF h * downF h)
    (q := dotF h.strand t ^ lam m (s.seq h.strand) * idemF t)
    (Or.inr (Or.inl ⟨m, s, t, h, rfl, rfl⟩))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- Relation (4.1b): a crossing of two black strands passes through a red strand that both strands
cross towards the left. -/
theorem up_mul_up_mul_cross (a : Fin (Multiset.card ν - 1)) {m : Fin l}
    {s t u : StendhalTriple lam ν} (h1 : s.Step m t) (h2 : t.Step m u) (hs : s.Adjacent a)
    (hu : u.Adjacent a) (hc : h1.strand = lo a) :
    up Q lam (h2.swap a) * up Q lam (h1.swap a) * cross Q lam a s hs =
      cross Q lam a u hu * up Q lam h2 * up Q lam h1 := by
  have h := mk_redRel Q lam (p := upF (h2.swap a) * upF (h1.swap a) * crossF a s hs)
    (q := crossF a u hu * upF h2 * upF h1)
    (Or.inr (Or.inr (Or.inl ⟨a, m, s, t, u, h1, h2, h1.swap a, h2.swap a, hs, hu, hc, rfl, rfl⟩)))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- The mirror image of relation (4.1b): a crossing of two black strands passes through a red strand
that both strands cross towards the right. -/
theorem down_mul_down_mul_cross (a : Fin (Multiset.card ν - 1)) {m : Fin l}
    {s t u : StendhalTriple lam ν} (h1 : s.Step m t) (h2 : t.Step m u) (hs : s.Adjacent a)
    (hu : u.Adjacent a) (hc : h1.strand = lo a) :
    down Q lam (h1.swap a) * down Q lam (h2.swap a) * cross Q lam a u hu =
      cross Q lam a s hs * down Q lam h1 * down Q lam h2 := by
  have h := mk_redRel Q lam (p := downF (h1.swap a) * downF (h2.swap a) * crossF a u hu)
    (q := crossF a s hs * downF h1 * downF h2)
    (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨a, m, s, t, u, h1, h2, h1.swap a, h2.swap a, hs, hu, hc, rfl, rfl⟩))))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- A crossing of two black strands with different labels passes through a red strand that
stands between them. -/
theorem up_mul_cross_mul_down_of_ne (a : Fin (Multiset.card ν - 1)) {m : Fin l}
    {r s t : StendhalTriple lam ν} (h1 : r.Step m s) (h2 : s.Step m t) (hr : r.Adjacent a)
    (ht : t.Adjacent a) (hc : h1.strand = lo a) (hne : s.seq (lo a) ≠ s.seq (hi a)) :
    up Q lam (h1.swap a) * cross Q lam a r hr * down Q lam h1 =
      down Q lam (h2.swap a) * cross Q lam a t ht * up Q lam h2 := by
  have h := mk_redRel Q lam (p := upF (h1.swap a) * crossF a r hr * downF h1)
    (q := downF (h2.swap a) * crossF a t ht * upF h2)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨a, m, r, s, t, h1, h2, h1.swap a, h2.swap a, hr, ht, hc, hne, rfl, rfl⟩)))))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-- A crossing of two black strands with the same label `i` passes through a red strand that
stands between them, up to the sum of the straight diagrams with `a + b + 1 = λ_m^i` dots. -/
theorem up_mul_cross_mul_down_of_eq (a : Fin (Multiset.card ν - 1)) {m : Fin l}
    {r s t : StendhalTriple lam ν} (h1 : r.Step m s) (h2 : s.Step m t) (hr : r.Adjacent a)
    (ht : t.Adjacent a) (hc : h1.strand = lo a) (heq : s.seq (lo a) = s.seq (hi a)) :
    up Q lam (h1.swap a) * cross Q lam a r hr * down Q lam h1 =
      down Q lam (h2.swap a) * cross Q lam a t ht * up Q lam h2 +
        ∑ j ∈ range (lam m (s.seq (lo a))),
          idem Q lam s * dot Q lam (lo a) s ^ j *
            dot Q lam (hi a) s ^ (lam m (s.seq (lo a)) - 1 - j) := by
  have h := mk_redRel Q lam (p := upF (h1.swap a) * crossF a r hr * downF h1)
    (q := downF (h2.swap a) * crossF a t ht * upF h2 +
      ∑ j ∈ range (lam m (s.seq (lo a))),
        idemF s * dotF (lo a) s ^ j * dotF (hi a) s ^ (lam m (s.seq (lo a)) - 1 - j))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨a, m, r, s, t, h1, h2, h1.swap a, h2.swap a, hr, ht, hc, heq, rfl, rfl⟩)))))
  simp only [map_mul, map_add, map_zero, map_pow, map_sum, KLRAlgebra.map_evalTwo,
    KLRAlgebra.map_divDiff] at h
  exact h

/-! ### The universal property -/

section Lift

variable {A : Type w} [Semiring A] [Algebra k A]

/-- The universal property of `StendhalAlgebra Q lam ν`: a family of elements of a `k`-algebra
`A` indexed by the generators and satisfying the defining relations gives an algebra
homomorphism `StendhalAlgebra Q lam ν →ₐ[k] A`. -/
noncomputable def lift (g : Gen lam ν → A)
    (h : ∀ ⦃p q : FreeAlgebra k (Gen lam ν)⦄, Rel Q lam ν p q →
      FreeAlgebra.lift k g p = FreeAlgebra.lift k g q) : StendhalAlgebra Q lam ν →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k g, h⟩

/-- The homomorphism given by values of the generators that satisfy the relations sends the class of
a word to the value of the word. -/
@[simp]
theorem lift_mk (g : Gen lam ν → A) (h) (p : FreeAlgebra k (Gen lam ν)) :
    lift Q lam g h (mk Q lam p) = FreeAlgebra.lift k g p :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

variable {lam} in
/-- The family of images of the generators given by its five parts. -/
def genMap (E : StendhalTriple lam ν → A) (Y : Fin (Multiset.card ν) → StendhalTriple lam ν → A)
    (C : ∀ (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν), s.Adjacent a → A)
    (U D : ∀ (m : Fin l) (s t : StendhalTriple lam ν), s.Step m t → A) : Gen lam ν → A
  | Sum.inl s => E s
  | Sum.inr (Sum.inl (a, s)) => Y a s
  | Sum.inr (Sum.inr (Sum.inl ⟨(a, s), h⟩)) => C a s h
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(m, s, t), h⟩))) => U m s t h
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(m, s, t), h⟩))) => D m s t h

/-- The value of `lift` on an idempotent `e(s)`. -/
theorem lift_idem (g : Gen lam ν → A) (h) (s : StendhalTriple lam ν) :
    lift Q lam g h (idem Q lam s) = g (Sum.inl s) := by
  rw [idem, lift_mk, idemF, FreeAlgebra.lift_ι_apply]

/-- The value of `lift` on a dot. -/
theorem lift_dot (g : Gen lam ν → A) (h) (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    lift Q lam g h (dot Q lam a s) = g (Sum.inr (Sum.inl (a, s))) := by
  rw [dot, lift_mk, dotF, FreeAlgebra.lift_ι_apply]

/-- The value of `lift` on a crossing of two black strands. -/
theorem lift_cross (g : Gen lam ν → A) (h) (a : Fin (Multiset.card ν - 1))
    (s : StendhalTriple lam ν) (ha : s.Adjacent a) :
    lift Q lam g h (cross Q lam a s ha) = g (Sum.inr (Sum.inr (Sum.inl ⟨(a, s), ha⟩))) := by
  rw [cross, lift_mk, crossF, FreeAlgebra.lift_ι_apply]

/-- The value of `lift` on a crossing `up` of a black strand with a red strand. -/
theorem lift_up (g : Gen lam ν → A) (h) {m : Fin l} {s t : StendhalTriple lam ν}
    (hs : s.Step m t) :
    lift Q lam g h (up Q lam hs) = g (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(m, s, t), hs⟩)))) := by
  rw [up, lift_mk, upF, FreeAlgebra.lift_ι_apply]

/-- The value of `lift` on a crossing `down` of a black strand with a red strand. -/
theorem lift_down (g : Gen lam ν → A) (h) {m : Fin l} {s t : StendhalTriple lam ν}
    (hs : s.Step m t) :
    lift Q lam g h (down Q lam hs) =
      g (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(m, s, t), hs⟩)))) := by
  rw [down, lift_mk, downF, FreeAlgebra.lift_ι_apply]

/-- Two algebra homomorphisms out of `StendhalAlgebra Q lam ν` that agree on the generators are
equal. -/
theorem hom_ext {f g : StendhalAlgebra Q lam ν →ₐ[k] A}
    (h1 : ∀ s, f (idem Q lam s) = g (idem Q lam s))
    (h2 : ∀ a s, f (dot Q lam a s) = g (dot Q lam a s))
    (h3 : ∀ a s h, f (cross Q lam a s h) = g (cross Q lam a s h))
    (h4 : ∀ (m : Fin l) (s t : StendhalTriple lam ν) (h : s.Step m t),
      f (up Q lam h) = g (up Q lam h))
    (h5 : ∀ (m : Fin l) (s t : StendhalTriple lam ν) (h : s.Step m t),
      f (down Q lam h) = g (down Q lam h)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext x
  rcases x with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · exact h1 s
  · exact h2 a s
  · exact h3 a s h
  · exact h4 m s t h
  · exact h5 m s t h

end Lift

end StendhalAlgebra

/-! ### Powers of dots in the Khovanov–Lauda–Rouquier algebra -/

section KLRPowers

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {ν : Multiset I}

/-- In the Khovanov–Lauda–Rouquier algebra a dot commutes with the idempotent of its sequence. -/
theorem commute_idem_dot (a : Fin (Multiset.card ν)) (i : Seq ν) :
    Commute (KLRAlgebra.idem Q i) (KLRAlgebra.dot Q a i) := by
  rw [Commute, SemiconjBy, KLRAlgebra.idem_mul_dot, KLRAlgebra.dot_mul_idem]

/-- In the Khovanov–Lauda–Rouquier algebra a power of a dot commutes with the idempotent of its
sequence. -/
theorem idem_mul_dot_pow (a : Fin (Multiset.card ν)) (i : Seq ν) (n : ℕ) :
    KLRAlgebra.idem Q i * KLRAlgebra.dot Q a i ^ n =
      KLRAlgebra.dot Q a i ^ n * KLRAlgebra.idem Q i :=
  ((commute_idem_dot Q a i).pow_right n).eq

/-- A power of a dot on a strand away from a crossing slides through it. -/
theorem cross_mul_dot_pow_far {a : Fin (Multiset.card ν - 1)} {b : Fin (Multiset.card ν)}
    (i : Seq ν) (h1 : b ≠ lo a) (h2 : b ≠ hi a) (n : ℕ) :
    KLRAlgebra.cross Q a i * KLRAlgebra.dot Q b i ^ n =
      KLRAlgebra.dot Q b (i.swap a) ^ n * KLRAlgebra.cross Q a i := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, one_mul]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, KLRAlgebra.cross_mul_dot_far Q i h1 h2,
      ← mul_assoc, ← pow_succ]

/-- In the Khovanov–Lauda–Rouquier algebra, for different labels, a power of the dot on the left
strand slides through a crossing. -/
theorem cross_mul_dot_pow_lo_of_ne {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) ≠ i (hi a)) (n : ℕ) :
    KLRAlgebra.cross Q a i * KLRAlgebra.dot Q (lo a) i ^ n =
      KLRAlgebra.dot Q (hi a) (i.swap a) ^ n * KLRAlgebra.cross Q a i := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, one_mul]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, KLRAlgebra.cross_mul_dot_lo_of_ne Q h,
      ← mul_assoc, ← pow_succ]

/-- In the Khovanov–Lauda–Rouquier algebra, for different labels, a power of the dot on the right
strand slides through a crossing. -/
theorem cross_mul_dot_pow_hi_of_ne {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) ≠ i (hi a)) (n : ℕ) :
    KLRAlgebra.cross Q a i * KLRAlgebra.dot Q (hi a) i ^ n =
      KLRAlgebra.dot Q (lo a) (i.swap a) ^ n * KLRAlgebra.cross Q a i := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, one_mul]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, KLRAlgebra.cross_mul_dot_hi_of_ne Q h,
      ← mul_assoc, ← pow_succ]

/-- For two strands of the same label, a power of a dot passes through the crossing up to a
sum of products of dots: `τ x^n = y^n τ + ∑_{j < n} x^j y^(n - 1 - j)`. -/
theorem cross_mul_dot_pow_lo_of_eq {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) = i (hi a)) (n : ℕ) :
    KLRAlgebra.cross Q a i * KLRAlgebra.dot Q (lo a) i ^ n =
      KLRAlgebra.dot Q (hi a) i ^ n * KLRAlgebra.cross Q a i +
        ∑ j ∈ range n, KLRAlgebra.idem Q i * KLRAlgebra.dot Q (lo a) i ^ j *
          KLRAlgebra.dot Q (hi a) i ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : Commute (KLRAlgebra.dot Q (lo a) i) (KLRAlgebra.dot Q (hi a) i) :=
      KLRAlgebra.dot_mul_dot_comm Q _ _ i
    have h1 : KLRAlgebra.dot Q (hi a) i * KLRAlgebra.idem Q i =
        KLRAlgebra.idem Q i * KLRAlgebra.dot Q (hi a) i := by
      rw [KLRAlgebra.idem_mul_dot, KLRAlgebra.dot_mul_idem]
    have hy : ∀ j m : ℕ, KLRAlgebra.dot Q (hi a) i * (KLRAlgebra.idem Q i *
        KLRAlgebra.dot Q (lo a) i ^ j * KLRAlgebra.dot Q (hi a) i ^ m) =
        KLRAlgebra.idem Q i * KLRAlgebra.dot Q (lo a) i ^ j *
          KLRAlgebra.dot Q (hi a) i ^ (m + 1) := by
      intro j m
      rw [← mul_assoc, ← mul_assoc, h1, mul_assoc (KLRAlgebra.idem Q i),
        ← (hc.pow_left j).eq, ← mul_assoc, mul_assoc _ (KLRAlgebra.dot Q (hi a) i), ← pow_succ']
    have hs : ∑ j ∈ range (n + 1), KLRAlgebra.idem Q i * KLRAlgebra.dot Q (lo a) i ^ j *
          KLRAlgebra.dot Q (hi a) i ^ (n + 1 - 1 - j) =
        KLRAlgebra.dot Q (hi a) i * (∑ j ∈ range n, KLRAlgebra.idem Q i *
          KLRAlgebra.dot Q (lo a) i ^ j * KLRAlgebra.dot Q (hi a) i ^ (n - 1 - j)) +
        KLRAlgebra.idem Q i * KLRAlgebra.dot Q (lo a) i ^ n := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < n := Finset.mem_range.1 hj
        have e : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
        rw [e, hy]
      · have e : n + 1 - 1 - n = 0 := by omega
        rw [e, pow_zero, mul_one]
    rw [hs, pow_succ', ← mul_assoc, KLRAlgebra.cross_mul_dot_lo_of_eq Q h, add_mul, mul_assoc,
      ih, mul_add, ← mul_assoc, ← pow_succ', add_assoc]

/-- For two strands of the same label, the product of the dots on the two strands commutes
with their crossing. -/
theorem cross_mul_dot_mul_dot_of_eq {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) = i (hi a)) :
    KLRAlgebra.cross Q a i * (KLRAlgebra.dot Q (lo a) i * KLRAlgebra.dot Q (hi a) i) =
      KLRAlgebra.dot Q (lo a) i * KLRAlgebra.dot Q (hi a) i * KLRAlgebra.cross Q a i := by
  have h1 := KLRAlgebra.cross_mul_dot_lo_of_eq Q h
  have h2 := KLRAlgebra.cross_mul_dot_hi_of_eq Q h
  have h3 : KLRAlgebra.cross Q a i * KLRAlgebra.dot Q (hi a) i =
      KLRAlgebra.dot Q (lo a) i * KLRAlgebra.cross Q a i - KLRAlgebra.idem Q i :=
    eq_sub_of_add_eq h2
  rw [← mul_assoc, h1, add_mul, mul_assoc, h3, mul_sub, KLRAlgebra.idem_mul_dot,
    KLRAlgebra.dot_mul_idem, sub_add_cancel, ← mul_assoc,
    KLRAlgebra.dot_mul_dot_comm Q (hi a) (lo a) i]

/-- In the Khovanov–Lauda–Rouquier algebra, for equal labels, a crossing commutes with the product
of equal powers of the dots on its two strands. -/
theorem cross_mul_dot_pow_mul_dot_pow_of_eq {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) = i (hi a)) (n : ℕ) :
    KLRAlgebra.cross Q a i * (KLRAlgebra.dot Q (lo a) i ^ n * KLRAlgebra.dot Q (hi a) i ^ n) =
      KLRAlgebra.dot Q (lo a) i ^ n * KLRAlgebra.dot Q (hi a) i ^ n * KLRAlgebra.cross Q a i := by
  have hc : Commute (KLRAlgebra.dot Q (lo a) i) (KLRAlgebra.dot Q (hi a) i) :=
    KLRAlgebra.dot_mul_dot_comm Q _ _ i
  rw [← hc.mul_pow]
  have h1 : Commute (KLRAlgebra.cross Q a i)
      (KLRAlgebra.dot Q (lo a) i * KLRAlgebra.dot Q (hi a) i) :=
    cross_mul_dot_mul_dot_of_eq Q h
  exact (h1.pow_right n).eq

/-- In the Khovanov–Lauda–Rouquier algebra powers of dots on one sequence, multiplied with its
idempotent, commute. -/
theorem commute_dot_pow_mul_idem (a b : Fin (Multiset.card ν)) (i : Seq ν) (m n : ℕ) :
    Commute (KLRAlgebra.dot Q a i ^ m * KLRAlgebra.idem Q i)
      (KLRAlgebra.dot Q b i ^ n * KLRAlgebra.idem Q i) := by
  have hab : Commute (KLRAlgebra.dot Q a i ^ m) (KLRAlgebra.dot Q b i ^ n) :=
    (show Commute (KLRAlgebra.dot Q a i) (KLRAlgebra.dot Q b i) from
      KLRAlgebra.dot_mul_dot_comm Q a b i).pow_pow m n
  have ha : Commute (KLRAlgebra.dot Q a i ^ m) (KLRAlgebra.idem Q i) :=
    ((commute_idem_dot Q a i).pow_right m).symm
  have hb : Commute (KLRAlgebra.idem Q i) (KLRAlgebra.dot Q b i ^ n) :=
    (commute_idem_dot Q b i).pow_right n
  exact (hab.mul_right ha).mul_left (hb.mul_right (Commute.refl _))

/-- In the Khovanov–Lauda–Rouquier algebra the product of two powers of dots, each multiplied with
the idempotent of the sequence, is their product multiplied with the idempotent once. -/
theorem dot_pow_mul_idem_mul_dot_pow_mul_idem (a b : Fin (Multiset.card ν)) (i : Seq ν)
    (m n : ℕ) :
    KLRAlgebra.dot Q a i ^ m * KLRAlgebra.idem Q i *
        (KLRAlgebra.dot Q b i ^ n * KLRAlgebra.idem Q i) =
      KLRAlgebra.dot Q a i ^ m * KLRAlgebra.dot Q b i ^ n * KLRAlgebra.idem Q i := by
  rw [← mul_assoc, mul_assoc (KLRAlgebra.dot Q a i ^ m), idem_mul_dot_pow, ← mul_assoc, mul_assoc,
    KLRAlgebra.idem_mul_idem]

/-- The crossing of two strands exchanges the powers `x_a^p x_{a+1}^q` of the dots on the two
strands; for equal labels this needs `p = q`. -/
theorem cross_mul_dot_pow_mul_dot_pow {a : Fin (Multiset.card ν - 1)} {i : Seq ν} {p q : ℕ}
    (h : i (lo a) = i (hi a) → p = q) :
    KLRAlgebra.dot Q (lo a) (i.swap a) ^ q * KLRAlgebra.idem Q (i.swap a) *
        (KLRAlgebra.dot Q (hi a) (i.swap a) ^ p * KLRAlgebra.idem Q (i.swap a)) *
        KLRAlgebra.cross Q a i =
      KLRAlgebra.cross Q a i * (KLRAlgebra.dot Q (lo a) i ^ p * KLRAlgebra.idem Q i) *
        (KLRAlgebra.dot Q (hi a) i ^ q * KLRAlgebra.idem Q i) := by
  have key : KLRAlgebra.cross Q a i *
      (KLRAlgebra.dot Q (lo a) i ^ p * KLRAlgebra.dot Q (hi a) i ^ q) =
      KLRAlgebra.dot Q (lo a) (i.swap a) ^ q * KLRAlgebra.dot Q (hi a) (i.swap a) ^ p *
        KLRAlgebra.cross Q a i := by
    by_cases hi' : i (lo a) = i (hi a)
    · obtain rfl := h hi'
      rw [KLRAlgebra.Seq.swap_eq_self hi', cross_mul_dot_pow_mul_dot_pow_of_eq Q hi']
    · have hc : Commute (KLRAlgebra.dot Q (hi a) (i.swap a) ^ p)
          (KLRAlgebra.dot Q (lo a) (i.swap a) ^ q) :=
        (show Commute (KLRAlgebra.dot Q (hi a) (i.swap a)) (KLRAlgebra.dot Q (lo a) (i.swap a))
          from KLRAlgebra.dot_mul_dot_comm Q _ _ _).pow_pow p q
      rw [← mul_assoc, cross_mul_dot_pow_lo_of_ne Q hi', mul_assoc,
        cross_mul_dot_pow_hi_of_ne Q hi', ← mul_assoc, hc.eq]
  rw [dot_pow_mul_idem_mul_dot_pow_mul_idem, mul_assoc (KLRAlgebra.cross Q a i),
    dot_pow_mul_idem_mul_dot_pow_mul_idem, mul_assoc _ (KLRAlgebra.idem Q (i.swap a)),
    KLRAlgebra.idem_mul_cross, ← mul_assoc (KLRAlgebra.cross Q a i), key,
    mul_assoc _ (KLRAlgebra.cross Q a i), KLRAlgebra.cross_mul_idem]

end KLRPowers

/-! ### Representations from representations of the Khovanov–Lauda–Rouquier algebra -/

namespace StendhalAlgebra

section LiftKLR

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I} {B : Type w} [Semiring B] [Algebra k B]
  (ρ : KLRAlgebra Q ν →ₐ[k] B)
  (u : (Fin l →o Fin (Multiset.card ν + 1)) → (Fin l →o Fin (Multiset.card ν + 1)) → B)

/-- The images of the generators of `T̃^λ` built from a representation `ρ` of the
Khovanov–Lauda–Rouquier algebra and a system `u` of matrix units indexed by the maps `κ`. -/
noncomputable def klrGen : Gen lam ν → B :=
  genMap (fun s => u s.kappa s.kappa * ρ (KLRAlgebra.idem Q s.seq))
    (fun a s => u s.kappa s.kappa * ρ (KLRAlgebra.dot Q a s.seq))
    (fun a s _ => u s.kappa s.kappa * ρ (KLRAlgebra.cross Q a s.seq))
    (fun _ s t _ => u t.kappa s.kappa * ρ (KLRAlgebra.idem Q s.seq))
    (fun m s t h => u s.kappa t.kappa * ρ (KLRAlgebra.dot Q h.strand s.seq ^
      lam m (s.seq h.strand) * KLRAlgebra.idem Q s.seq))

variable {Q ρ u}

/-- Matrix units `u a b` that commute with a representation `ρ` multiply with it as matrix units
over it: `u_{ab} ρ(x) u_{bc} ρ(y) = u_{ac} ρ(xy)`. -/
theorem umul (hu1 : ∀ a b c, u a b * u b c = u a c) (hu4 : ∀ a b x, u a b * ρ x = ρ x * u a b)
    (a b c : Fin l →o Fin (Multiset.card ν + 1)) (x y : KLRAlgebra Q ν) :
    u a b * ρ x * (u b c * ρ y) = u a c * ρ (x * y) := by
  rw [mul_assoc, ← mul_assoc (ρ x), ← hu4, mul_assoc, ← mul_assoc, hu1, map_mul]

/-- For matrix units `u a b` that commute with the representation, `u_{ab} ρ(x) u_{b'c} ρ(y) = 0`
when `b ≠ b'`. -/
theorem umul_ne (hu2 : ∀ a b b' c, b ≠ b' → u a b * u b' c = 0)
    (hu4 : ∀ a b x, u a b * ρ x = ρ x * u a b)
    {b b' : Fin l →o Fin (Multiset.card ν + 1)} (h : b ≠ b')
    (a c : Fin l →o Fin (Multiset.card ν + 1)) (x y : KLRAlgebra Q ν) :
    u a b * ρ x * (u b' c * ρ y) = 0 := by
  rw [mul_assoc, ← mul_assoc (ρ x), ← hu4, mul_assoc, ← mul_assoc, hu2 _ _ _ _ h, zero_mul]

/-- Powers on the right under a diagonal matrix unit that commutes with the representation: `u_{aa}
ρ(x) (u_{aa} ρ(y))^n = u_{aa} ρ(x y^n)`. -/
theorem umul_pow (hu1 : ∀ a b c, u a b * u b c = u a c)
    (hu4 : ∀ a b x, u a b * ρ x = ρ x * u a b)
    (a : Fin l →o Fin (Multiset.card ν + 1)) (x y : KLRAlgebra Q ν) (n : ℕ) :
    u a a * ρ x * (u a a * ρ y) ^ n = u a a * ρ (x * y ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, mul_one]
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, umul hu1 hu4, pow_succ, mul_assoc]

/-- Powers on the left under a diagonal matrix unit that commutes with the representation: `(u_{aa}
ρ(x))^n u_{aa} ρ(y) = u_{aa} ρ(x^n y)`. -/
theorem pow_umul (hu1 : ∀ a b c, u a b * u b c = u a c)
    (hu4 : ∀ a b x, u a b * ρ x = ρ x * u a b)
    (a : Fin l →o Fin (Multiset.card ν + 1)) (x y : KLRAlgebra Q ν) (n : ℕ) :
    (u a a * ρ x) ^ n * (u a a * ρ y) = u a a * ρ (x ^ n * y) := by
  induction n generalizing y with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ n ih => rw [pow_succ, mul_assoc, umul hu1 hu4, ih, pow_succ, mul_assoc]

/-- A polynomial in two variables evaluated under a diagonal matrix unit that commutes with the
representation is the matrix unit times the value of the polynomial. -/
theorem evalTwo_umul (hu1 : ∀ a b c, u a b * u b c = u a c)
    (hu4 : ∀ a b x, u a b * ρ x = ρ x * u a b) (P : MvPolynomial (Fin 2) k)
    (a : Fin l →o Fin (Multiset.card ν + 1)) (e x y : KLRAlgebra Q ν) :
    evalTwo P (u a a * ρ e) (u a a * ρ x) (u a a * ρ y) = u a a * ρ (evalTwo P e x y) := by
  simp only [evalTwo, umul_pow hu1 hu4, map_sum, map_smul, Finset.mul_sum, mul_smul_comm]

/-- The divided difference of a polynomial evaluated under a diagonal matrix unit that commutes with
the representation is the matrix unit times its value. -/
theorem divDiff_umul (hu1 : ∀ a b c, u a b * u b c = u a c)
    (hu4 : ∀ a b x, u a b * ρ x = ρ x * u a b) (P : MvPolynomial (Fin 2) k)
    (a : Fin l →o Fin (Multiset.card ν + 1)) (e x y z : KLRAlgebra Q ν) :
    divDiff P (u a a * ρ e) (u a a * ρ x) (u a a * ρ y) (u a a * ρ z) =
      u a a * ρ (divDiff P e x y z) := by
  simp only [divDiff, umul_pow hu1 hu4, map_sum, map_smul, Finset.mul_sum, mul_smul_comm]

/-- The values `klrGen` of the generators, built from a representation `ρ` of `R(ν)` and matrix
units `u` that commute with it, satisfy the relations of `T̃^λ`. -/
theorem klrGen_rel (hu1 : ∀ a b c, u a b * u b c = u a c)
    (hu2 : ∀ a b b' c, b ≠ b' → u a b * u b' c = 0) (hu3 : ∑ᶠ κ, u κ κ = 1)
    (hu4 : ∀ a b x, u a b * ρ x = ρ x * u a b) ⦃p q : FreeAlgebra k (Gen lam ν)⦄
    (h : Rel Q lam ν p q) :
    FreeAlgebra.lift k (klrGen Q lam ρ u) p = FreeAlgebra.lift k (klrGen Q lam ρ u) q := by
  have Fi : ∀ s : StendhalTriple lam ν, FreeAlgebra.lift k (klrGen Q lam ρ u) (idemF s) =
      u s.kappa s.kappa * ρ (KLRAlgebra.idem Q s.seq) := fun s => by
    rw [idemF, FreeAlgebra.lift_ι_apply]; rfl
  have Fd : ∀ a (s : StendhalTriple lam ν), FreeAlgebra.lift k (klrGen Q lam ρ u) (dotF a s) =
      u s.kappa s.kappa * ρ (KLRAlgebra.dot Q a s.seq) := fun a s => by
    rw [dotF, FreeAlgebra.lift_ι_apply]; rfl
  have Fc : ∀ a (s : StendhalTriple lam ν) (h : s.Adjacent a),
      FreeAlgebra.lift k (klrGen Q lam ρ u) (crossF a s h) =
      u s.kappa s.kappa * ρ (KLRAlgebra.cross Q a s.seq) := fun a s h => by
    rw [crossF, FreeAlgebra.lift_ι_apply]; rfl
  have Fu : ∀ {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t),
      FreeAlgebra.lift k (klrGen Q lam ρ u) (upF h) =
      u t.kappa s.kappa * ρ (KLRAlgebra.idem Q s.seq) := fun h => by
    rw [upF, FreeAlgebra.lift_ι_apply]; rfl
  have Fn : ∀ {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t),
      FreeAlgebra.lift k (klrGen Q lam ρ u) (downF h) =
      u s.kappa t.kappa * ρ (KLRAlgebra.dot Q h.strand s.seq ^ lam m (s.seq h.strand) *
        KLRAlgebra.idem Q s.seq) := fun h => by
    rw [downF, FreeAlgebra.lift_ι_apply]; rfl
  have Fm : ∀ x y : FreeAlgebra k (Gen lam ν), FreeAlgebra.lift k (klrGen Q lam ρ u) (x * y) =
      FreeAlgebra.lift k (klrGen Q lam ρ u) x * FreeAlgebra.lift k (klrGen Q lam ρ u) y :=
    fun x y => map_mul _ x y
  have Fa : ∀ x y : FreeAlgebra k (Gen lam ν), FreeAlgebra.lift k (klrGen Q lam ρ u) (x + y) =
      FreeAlgebra.lift k (klrGen Q lam ρ u) x + FreeAlgebra.lift k (klrGen Q lam ρ u) y :=
    fun x y => map_add _ x y
  have Fp : ∀ (x : FreeAlgebra k (Gen lam ν)) (n : ℕ),
      FreeAlgebra.lift k (klrGen Q lam ρ u) (x ^ n) =
      FreeAlgebra.lift k (klrGen Q lam ρ u) x ^ n := fun x n => map_pow _ x n
  have Fz : FreeAlgebra.lift k (klrGen Q lam ρ u) 0 = 0 := map_zero _
  have um := umul hu1 hu4
  rcases h with h | h | h | h
  · rcases h with ⟨s, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, s, rfl, rfl⟩ |
      ⟨a, s, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩
    · simp only [Fm, Fi, um, KLRAlgebra.idem_mul_idem]
    · simp only [Fm, Fz, Fi]
      by_cases hκ : s.kappa = t.kappa
      · have hseq : s.seq ≠ t.seq := fun h' => hst (StendhalTriple.ext h' hκ)
        rw [hκ, um, KLRAlgebra.idem_mul_idem_of_ne Q hseq, map_zero, mul_zero]
      · exact umul_ne hu2 hu4 hκ _ _ _ _
    · classical
      have : Fintype (Seq ν) := Fintype.ofFinite _
      have : Finite (Fin l →o Fin (Multiset.card ν + 1)) :=
        Finite.of_injective (fun κ : Fin l →o Fin (Multiset.card ν + 1) => (κ : Fin l → _))
          DFunLike.coe_injective
      have : Fintype (Fin l →o Fin (Multiset.card ν + 1)) := Fintype.ofFinite _
      let e : Seq ν × (Fin l →o Fin (Multiset.card ν + 1)) ≃ StendhalTriple lam ν :=
        ⟨fun p => ⟨p.1, p.2⟩, fun s => (s.seq, s.kappa), fun p => rfl, fun s => rfl⟩
      have e1 := (AddMonoidHomClass.toAddMonoidHom
        (FreeAlgebra.lift k (klrGen Q lam ρ u))).map_finsum
        (f := fun s : StendhalTriple lam ν => (idemF s : FreeAlgebra k (Gen lam ν)))
        (Set.toFinite _)
      rw [AddMonoidHom.coe_coe] at e1
      rw [e1, map_one]
      simp only [Fi]
      rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
      have e2 : ∀ (i : Seq ν) (κ : Fin l →o Fin (Multiset.card ν + 1)),
          u (e (i, κ)).kappa (e (i, κ)).kappa * ρ (KLRAlgebra.idem Q (e (i, κ)).seq) =
          u κ κ * ρ (KLRAlgebra.idem Q i) := fun i κ => rfl
      have hu3' : ∑ κ, u κ κ = 1 := by rw [← finsum_eq_sum_of_fintype]; exact hu3
      simp only [e2, ← Finset.sum_mul, hu3', one_mul]
      rw [← map_sum, KLRAlgebra.sum_idem, map_one]
    · simp only [Fm, Fi, Fd, um, KLRAlgebra.idem_mul_dot, KLRAlgebra.dot_mul_idem]
    · simp only [Fm, Fi, Fc, um,
        KLRAlgebra.idem_mul_cross, KLRAlgebra.cross_mul_idem]
    · simp only [Fm, Fi, Fu, um, h.seq_eq, KLRAlgebra.idem_mul_idem]
    · simp only [Fm, Fi, Fn, um, h.seq_eq]
      rw [mul_assoc, mul_assoc, KLRAlgebra.idem_mul_idem, ← mul_assoc, idem_mul_dot_pow, mul_assoc,
        KLRAlgebra.idem_mul_idem]
  · rcases h with ⟨a, b, s, rfl, rfl⟩ | ⟨a, b, s, h, h1, h2, rfl, rfl⟩ |
      ⟨a, b, s, ha, hb, h1, h2, h3, rfl, rfl⟩ | ⟨b, m, s, t, h, rfl, rfl⟩ |
      ⟨b, m, s, t, h, rfl, rfl⟩ | ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ |
      ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ |
      ⟨m, m', s, t, t', w, h1, h2, h1', h2', hm, rfl, rfl⟩ |
      ⟨m, m', s, t, t', w, h1, h2, h1', h2', hm, rfl, rfl⟩ |
      ⟨m, m', s, t, t', w, h1, h2, h1', h2', hm, rfl, rfl⟩
    · simp only [Fm, Fd, um]
      rw [KLRAlgebra.dot_mul_dot_comm]
    · simp only [Fm, Fd, Fc, um]
      rw [KLRAlgebra.cross_mul_dot_far Q _ h1 h2]
    · simp only [Fm, Fc, um]
      have e1 : a.1 ≠ b.1 := fun e => h1 (Fin.ext e)
      have e2 : a.1 + 1 ≠ b.1 := fun e => h2 (Fin.ext e)
      have e3 : b.1 + 1 ≠ a.1 := fun e => h3 (Fin.ext e)
      rcases Nat.lt_or_gt_of_ne e1 with hlt | hlt
      · rw [KLRAlgebra.cross_mul_cross_far Q _ (by omega : a.1 + 1 < b.1)]
      · rw [← KLRAlgebra.cross_mul_cross_far Q _ (by omega : b.1 + 1 < a.1)]
    · simp only [Fm, Fd, Fu, um, h.seq_eq, KLRAlgebra.idem_mul_dot, KLRAlgebra.dot_mul_idem]
    · simp only [Fm, Fd, Fn, um, h.seq_eq]
      have hc : Commute (KLRAlgebra.dot Q b s.seq)
          (KLRAlgebra.dot Q h.strand s.seq ^ lam m (s.seq h.strand)) :=
        (show Commute _ _ from KLRAlgebra.dot_mul_dot_comm Q _ _ _).pow_right _
      rw [mul_assoc, KLRAlgebra.idem_mul_dot, ← mul_assoc, hc.eq, mul_assoc,
        KLRAlgebra.dot_mul_idem]
    · simp only [Fm, Fc, Fu, um, h.seq_eq,
        KLRAlgebra.idem_mul_cross, KLRAlgebra.cross_mul_idem]
    · have hne1 : h.strand ≠ lo a := fun e => by
        have e1 := congrArg Fin.val e
        have e2 := ht m
        have e3 := h.kappa_eq
        simp only [StendhalTriple.Step.strand_val, KLRAlgebra.lo, KLRAlgebra.hi] at e1 e2
        omega
      have hne2 : h.strand ≠ hi a := fun e => hs m (congrArg Fin.val e)
      have e1 : h'.strand = h.strand := rfl
      simp only [Fm, Fc, Fn, um, h.seq_eq, e1,
        KLRAlgebra.Seq.swap_apply_of_ne _ hne1 hne2]
      rw [← mul_assoc, cross_mul_dot_pow_far Q _ hne1 hne2, mul_assoc, mul_assoc,
        KLRAlgebra.idem_mul_cross, KLRAlgebra.cross_mul_idem]
    · simp only [Fm, Fu, um, h1.seq_eq, h1'.seq_eq]
    · have e1 : h2.strand = h1'.strand := Fin.ext (by
        rw [StendhalTriple.Step.strand_val, StendhalTriple.Step.strand_val,
          h1.kappa_eq_of_ne hm.symm])
      have e2 : h2'.strand = h1.strand := Fin.ext (by
        rw [StendhalTriple.Step.strand_val, StendhalTriple.Step.strand_val,
          h1'.kappa_eq_of_ne hm])
      simp only [Fm, Fn, um, h1.seq_eq, h1'.seq_eq, e1, e2]
      rw [(commute_dot_pow_mul_idem Q _ _ _ _ _).eq]
    · have e1 : h2.strand = h1'.strand := Fin.ext (by
        rw [StendhalTriple.Step.strand_val, StendhalTriple.Step.strand_val,
          h2'.kappa_eq_of_ne hm.symm])
      simp only [Fm, Fn, Fu, um, h1'.seq_eq, h2'.seq_eq, e1]
      rw [mul_assoc, KLRAlgebra.idem_mul_idem, ← mul_assoc, idem_mul_dot_pow, mul_assoc,
        KLRAlgebra.idem_mul_idem]
  · rcases h with ⟨a, s, h, hne, rfl, rfl⟩ | ⟨a, s, h, hne, rfl, rfl⟩ |
      ⟨a, s, h, heq, rfl, rfl⟩ | ⟨a, s, h, heq, rfl, rfl⟩ | ⟨a, s, h, heq, rfl, rfl⟩ |
      ⟨a, s, h, hne, rfl, rfl⟩ | ⟨a, b, s, ha, hb, hab, hn, rfl, rfl⟩ |
      ⟨a, b, s, ha, hb, hab, h1, h2, rfl, rfl⟩
    · simp only [Fm, Fd, Fc, um]
      rw [KLRAlgebra.cross_mul_dot_lo_of_ne Q hne]
    · simp only [Fm, Fd, Fc, um]
      rw [KLRAlgebra.cross_mul_dot_hi_of_ne Q hne]
    · simp only [Fm, Fa, Fd, Fc, Fi, um]
      rw [← mul_add, ← map_add, KLRAlgebra.cross_mul_dot_lo_of_eq Q heq]
    · simp only [Fm, Fa, Fd, Fc, Fi, um]
      rw [← mul_add, ← map_add, KLRAlgebra.cross_mul_dot_hi_of_eq Q heq]
    · simp only [Fm, Fz, Fc, um]
      rw [KLRAlgebra.cross_mul_cross_of_eq Q heq, map_zero, mul_zero]
    · simp only [Fm, Fc, um,
        KLRAlgebra.map_evalTwo, Fi, Fd]
      rw [KLRAlgebra.cross_mul_cross_of_ne Q hne, evalTwo_umul hu1 hu4]
    · have hab' : b.1 = a.1 + 1 := (congrArg Fin.val hab).symm
      simp only [Fm, Fc, um]
      rw [KLRAlgebra.braid Q _ hab' hn]
    · have hab' : b.1 = a.1 + 1 := (congrArg Fin.val hab).symm
      simp only [Fm, Fa, Fc, um,
        KLRAlgebra.map_divDiff, Fi, Fd]
      rw [KLRAlgebra.braid_of_eq Q hab' h1 h2, divDiff_umul hu1 hu4, ← mul_add, ← map_add]
  · rcases h with ⟨m, s, t, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩ |
      ⟨a, m, s, t, w, h1, h2, h1', h2', hs, hw, hlo, rfl, rfl⟩ |
      ⟨a, m, s, t, w, h1, h2, h1', h2', hs, hw, hlo, rfl, rfl⟩ |
      ⟨a, m, r, s, t, h1, h2, h1', h2', hr, ht, hlo, hne, rfl, rfl⟩ |
      ⟨a, m, r, s, t, h1, h2, h1', h2', hr, ht, hlo, heq, rfl, rfl⟩
    · simp only [Fm, Fp, Fn, Fu, Fd, Fi, um, pow_umul hu1 hu4]
      rw [mul_assoc, KLRAlgebra.idem_mul_idem]
    · simp only [Fm, Fp, Fn, Fu, Fd, Fi, um, pow_umul hu1 hu4, h.seq_eq]
      rw [← mul_assoc, idem_mul_dot_pow, mul_assoc, KLRAlgebra.idem_mul_idem]
    · simp only [Fm, Fc, Fu, um, h1.seq_eq, h2.seq_eq, KLRAlgebra.idem_mul_idem,
        KLRAlgebra.idem_mul_cross, KLRAlgebra.cross_mul_idem]
    · have e1 : h1'.strand = lo a := hlo
      have e2 : h2.strand = hi a := Fin.ext (by
        rw [h1.strand_succ h2, hlo]; rfl)
      have e3 : h2'.strand = hi a := e2
      simp only [Fm, Fc, Fn, um, h1.seq_eq, h2.seq_eq, hlo, e1, e2, e3,
        KLRAlgebra.Seq.swap_apply_lo, KLRAlgebra.Seq.swap_apply_hi]
      rw [cross_mul_dot_pow_mul_dot_pow Q fun h => congrArg (lam m) h]
    · have e2 : h2.strand = hi a := Fin.ext (by
        rw [h1.strand_succ h2, hlo]; rfl)
      have e3 : h2'.strand = hi a := e2
      have hne' : r.seq (lo a) ≠ r.seq (hi a) := by rw [← h1.seq_eq]; exact hne
      simp only [Fm, Fc, Fn, Fu, um, h1.seq_eq, h2.seq_eq, hlo, e3,
        KLRAlgebra.Seq.swap_apply_hi]
      rw [KLRAlgebra.idem_mul_cross, ← mul_assoc, cross_mul_dot_pow_lo_of_ne Q hne',
        mul_assoc, KLRAlgebra.cross_mul_idem, mul_assoc _ _ (KLRAlgebra.idem Q r.seq),
        KLRAlgebra.cross_mul_idem, mul_assoc, KLRAlgebra.idem_mul_cross]
    · have e2 : h2.strand = hi a := Fin.ext (by
        rw [h1.strand_succ h2, hlo]; rfl)
      have e3 : h2'.strand = hi a := e2
      simp only [Fm, Fa, Fc, Fn, Fu, Fi, Fd, Fp, um, h1.seq_eq, h2.seq_eq, hlo, e3,
        KLRAlgebra.Seq.swap_apply_hi, map_sum, umul_pow hu1 hu4]
      have heq' : r.seq (lo a) = r.seq (hi a) := by rw [← h1.seq_eq]; exact heq
      have hsum : ∀ j n : ℕ, KLRAlgebra.idem Q r.seq * KLRAlgebra.dot Q (lo a) r.seq ^ j *
          KLRAlgebra.dot Q (hi a) r.seq ^ n * KLRAlgebra.idem Q r.seq =
          KLRAlgebra.idem Q r.seq * KLRAlgebra.dot Q (lo a) r.seq ^ j *
            KLRAlgebra.dot Q (hi a) r.seq ^ n := fun j n => by
        rw [mul_assoc _ _ (KLRAlgebra.idem Q r.seq), ← idem_mul_dot_pow, ← mul_assoc,
          mul_assoc (KLRAlgebra.idem Q r.seq), ← idem_mul_dot_pow, ← mul_assoc,
          KLRAlgebra.idem_mul_idem]
      rw [KLRAlgebra.idem_mul_cross, mul_assoc _ _ (KLRAlgebra.idem Q r.seq),
        KLRAlgebra.cross_mul_idem, mul_assoc _ (KLRAlgebra.idem Q (Seq.swap a r.seq)),
        KLRAlgebra.idem_mul_cross, KLRAlgebra.Seq.swap_eq_self heq', ← Finset.mul_sum, ← map_sum,
        ← mul_add, ← map_add, ← mul_assoc, cross_mul_dot_pow_lo_of_eq Q heq', add_mul, mul_assoc,
        KLRAlgebra.cross_mul_idem, Finset.sum_mul]
      simp only [hsum]

variable (Q ρ u)

/-- Webster's representation of `T̃^λ` by matrices over a representation of the
Khovanov–Lauda–Rouquier algebra: for a homomorphism `ρ` from `KLRAlgebra Q ν` to an algebra `B`
and matrix units `u κ κ'` of `B` indexed by the maps `κ` and commuting with the image of `ρ`,
the homomorphism from `T̃^λ` to `B` with
`e(i, κ) ↦ u κ κ * ρ 1_i`, a dot or a crossing of black strands of `e(i, κ)` to `u κ κ` times
the image of the same diagram of `R(ν)`, a black strand with label `i` crossing the `m`-th red
strand towards the left, from `κ` to `κ'`, to `u κ' κ * ρ 1_i`, and crossing it towards the
right, from `κ'` to `κ`, to `u κ κ' * ρ (x^(λ_m^i) 1_i)` with the dot on that strand. -/
noncomputable def liftKLR (hu1 : ∀ a b c, u a b * u b c = u a c)
    (hu2 : ∀ a b b' c, b ≠ b' → u a b * u b' c = 0) (hu3 : ∑ᶠ κ, u κ κ = 1)
    (hu4 : ∀ a b x, u a b * ρ x = ρ x * u a b) : StendhalAlgebra Q lam ν →ₐ[k] B :=
  lift Q lam (klrGen Q lam ρ u) (klrGen_rel lam hu1 hu2 hu3 hu4)

/-- The value of `liftKLR` on an idempotent `e(s)`. -/
theorem liftKLR_idem (hu1 hu2 hu3 hu4) (s : StendhalTriple lam ν) :
    liftKLR Q lam ρ u hu1 hu2 hu3 hu4 (idem Q lam s) =
      u s.kappa s.kappa * ρ (KLRAlgebra.idem Q s.seq) := by
  rw [liftKLR, lift_idem]; rfl

/-- The value of `liftKLR` on a dot. -/
theorem liftKLR_dot (hu1 hu2 hu3 hu4) (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    liftKLR Q lam ρ u hu1 hu2 hu3 hu4 (dot Q lam a s) =
      u s.kappa s.kappa * ρ (KLRAlgebra.dot Q a s.seq) := by
  rw [liftKLR, lift_dot]; rfl

/-- The value of `liftKLR` on a crossing of two black strands. -/
theorem liftKLR_cross (hu1 hu2 hu3 hu4) (a : Fin (Multiset.card ν - 1))
    (s : StendhalTriple lam ν) (h : s.Adjacent a) :
    liftKLR Q lam ρ u hu1 hu2 hu3 hu4 (cross Q lam a s h) =
      u s.kappa s.kappa * ρ (KLRAlgebra.cross Q a s.seq) := by
  rw [liftKLR, lift_cross]; rfl

/-- The value of `liftKLR` on a crossing `up` of a black strand with a red strand. -/
theorem liftKLR_up (hu1 hu2 hu3 hu4) {m : Fin l} {s t : StendhalTriple lam ν}
    (h : s.Step m t) :
    liftKLR Q lam ρ u hu1 hu2 hu3 hu4 (up Q lam h) =
      u t.kappa s.kappa * ρ (KLRAlgebra.idem Q s.seq) := by
  rw [liftKLR, lift_up]; rfl

/-- The value of `liftKLR` on a crossing `down` of a black strand with label `i` and the `m`-th red
strand: the matrix unit times the `λ_m^i`-th power of the dot. -/
theorem liftKLR_down (hu1 hu2 hu3 hu4) {m : Fin l} {s t : StendhalTriple lam ν}
    (h : s.Step m t) :
    liftKLR Q lam ρ u hu1 hu2 hu3 hu4 (down Q lam h) =
      u s.kappa t.kappa * ρ (KLRAlgebra.dot Q h.strand s.seq ^ lam m (s.seq h.strand) *
        KLRAlgebra.idem Q s.seq) := by
  rw [liftKLR, lift_down]; rfl

end LiftKLR

end StendhalAlgebra

/-! ### Generation, the grading, and the quotient `T^λ` -/

namespace StendhalAlgebra

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- A subalgebra of `T̃^λ` that contains the generators is everything. -/
theorem mem_of_generators (S : Subalgebra k (StendhalAlgebra Q lam ν))
    (h1 : ∀ s, idem Q lam s ∈ S) (h2 : ∀ a s, dot Q lam a s ∈ S)
    (h3 : ∀ a s h, cross Q lam a s h ∈ S)
    (h4 : ∀ (m : Fin l) (s t : StendhalTriple lam ν) (h : s.Step m t), up Q lam h ∈ S)
    (h5 : ∀ (m : Fin l) (s t : StendhalTriple lam ν) (h : s.Step m t), down Q lam h ∈ S)
    (x : StendhalAlgebra Q lam ν) : x ∈ S := by
  obtain ⟨p, rfl⟩ := mk_surjective Q lam x
  induction p using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact S.algebraMap_mem c
  | grade1 g =>
    rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · exact h1 s
    · exact h2 a s
    · exact h3 a s h
    · exact h4 m s t h
    · exact h5 m s t h
  | mul p q hp hq => rw [map_mul]; exact S.mul_mem hp hq
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq

/-! ### The grading -/

section Grading

variable (c : I → I → ℤ) (d : I → ℤ)

/-- A product of generators of `T̃^λ` is homogeneous of the sum of their degrees. -/
theorem prod_mem_grading (w : List (Gen lam ν)) :
    (w.map fun g => mk Q lam (FreeAlgebra.ι k g)).prod ∈
      grading c d Q lam ν (w.map (genDegree c d lam)).sum :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

/-- The unit of `T̃^λ` has degree `0`. -/
theorem one_mem_grading : (1 : StendhalAlgebra Q lam ν) ∈ grading c d Q lam ν 0 := by
  simpa using prod_mem_grading Q lam c d ([] : List (Gen lam ν))

/-- A generator of `T̃^λ` is homogeneous of its degree. -/
theorem gen_mem_grading (g : Gen lam ν) :
    mk Q lam (FreeAlgebra.ι k g) ∈ grading c d Q lam ν (genDegree c d lam g) := by
  simpa using prod_mem_grading Q lam c d [g]

/-- An idempotent `e(s)` of `T̃^λ` has degree `0`. -/
theorem idem_mem_grading (s : StendhalTriple lam ν) : idem Q lam s ∈ grading c d Q lam ν 0 :=
  gen_mem_grading Q lam c d (Sum3.in₀ s)

/-- A dot on a black strand with label `i` has degree `2 * d i` in `T̃^λ`. -/
theorem dot_mem_grading (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    dot Q lam a s ∈ grading c d Q lam ν (2 * d (s.seq a)) :=
  gen_mem_grading Q lam c d (Sum3.in₁ (a, s))

/-- A crossing of black strands with labels `i`, `j` has degree `-c i j` in `T̃^λ`. -/
theorem cross_mem_grading (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) :
    cross Q lam a s h ∈ grading c d Q lam ν (-c (s.seq (lo a)) (s.seq (hi a))) :=
  gen_mem_grading Q lam c d (Sum3.in₂ (Sum3.in₀ ⟨(a, s), h⟩))

/-- A crossing `up` of a black strand with label `i` and the `m`-th red strand has degree `d i *
λ_m^i` in `T̃^λ`. -/
theorem up_mem_grading {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    up Q lam h ∈ grading c d Q lam ν (d (s.seq h.strand) * lam m (s.seq h.strand)) :=
  gen_mem_grading Q lam c d (Sum3.in₂ (Sum3.in₁ ⟨(m, s, t), h⟩))

/-- A crossing `down` of a black strand with label `i` and the `m`-th red strand has degree `d i *
λ_m^i` in `T̃^λ`. -/
theorem down_mem_grading {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    down Q lam h ∈ grading c d Q lam ν (d (s.seq h.strand) * lam m (s.seq h.strand)) :=
  gen_mem_grading Q lam c d (Sum3.in₂ (Sum3.in₂ ⟨(m, s, t), h⟩))

/-- The product of homogeneous elements is homogeneous, and the degrees add. -/
theorem mul_mem_grading {x y : StendhalAlgebra Q lam ν} {m n : ℤ}
    (hx : x ∈ grading c d Q lam ν m) (hy : y ∈ grading c d Q lam ν n) :
    x * y ∈ grading c d Q lam ν (m + n) := by
  have h : grading c d Q lam ν m * grading c d Q lam ν n ≤ grading c d Q lam ν (m + n) := by
    rw [grading, grading, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, _, ⟨w', hw', rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨w ++ w', ?_, ?_⟩
    · rw [List.map_append, List.sum_append, hw, hw']
    · simp only [List.map_append, List.prod_append]
  exact h (Submodule.mul_mem_mul hx hy)

/-- Every element of `T̃^λ` is a sum of homogeneous elements. -/
theorem iSup_grading : ⨆ n, grading c d Q lam ν n = ⊤ := by
  have key : ∀ x : StendhalAlgebra Q lam ν, x ∈ ⨆ n, grading c d Q lam ν n := by
    intro x
    obtain ⟨p, rfl⟩ := mk_surjective Q lam x
    induction p using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem 0 (one_mem_grading Q lam c d))
    | grade1 g => exact Submodule.mem_iSup_of_mem _ (gen_mem_grading Q lam c d g)
    | mul p q hp hq =>
      rw [map_mul]
      refine Submodule.iSup_induction
        (motive := fun x => x * mk Q lam q ∈ ⨆ n, grading c d Q lam ν n)
        _ hp (fun m x hx => ?_) (by simp) (fun x y hx hy => by rw [add_mul]; exact add_mem hx hy)
      refine Submodule.iSup_induction (motive := fun y => x * y ∈ ⨆ n, grading c d Q lam ν n)
        _ hq (fun n y hy => ?_) (by simp) (fun y z hy hz => by rw [mul_add]; exact add_mem hy hz)
      exact Submodule.mem_iSup_of_mem _ (mul_mem_grading Q lam c d hx hy)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
  exact top_unique fun x _ => key x

end Grading

end StendhalAlgebra

namespace TensorProductAlgebra

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- Every element of `T^λ` is the class of an element of `T̃^λ`. -/
theorem mk_surjective :
    Function.Surjective (mk Q lam : StendhalAlgebra Q lam ν → TensorProductAlgebra Q lam ν) :=
  RingQuot.mkAlgHom_surjective k _

/-- The class of the idempotent `e(s)` of `T̃^λ` is the idempotent `e(s)` of `T^λ`. -/
theorem mk_idem (s : StendhalTriple lam ν) :
    mk Q lam (StendhalAlgebra.idem Q lam s) = idem Q lam s :=
  rfl

/-- The idempotent of a violated triple vanishes in `T^λ`. -/
theorem idem_eq_zero_of_isViolated {s : StendhalTriple lam ν} (h : s.IsViolated) :
    idem Q lam s = 0 := by
  have := RingQuot.mkAlgHom_rel k (show Rel Q lam ν (StendhalAlgebra.idem Q lam s) 0 from
    ⟨s, h, rfl, rfl⟩)
  rw [map_zero] at this
  exact this

/-- The elements `e(s)` of `T^λ` are idempotents. -/
theorem idem_mul_idem (s : StendhalTriple lam ν) : idem Q lam s * idem Q lam s = idem Q lam s := by
  rw [idem, ← map_mul, StendhalAlgebra.idem_mul_idem]

/-- The idempotents of different triples are orthogonal in `T^λ`. -/
theorem idem_mul_idem_of_ne {s t : StendhalTriple lam ν} (h : s ≠ t) :
    idem Q lam s * idem Q lam t = 0 := by
  rw [idem, idem, ← map_mul, StendhalAlgebra.idem_mul_idem_of_ne Q lam h, map_zero]

/-- The idempotents `e(s)` of `T^λ` add up to `1`. -/
theorem sum_idem : ∑ s : StendhalTriple lam ν, idem Q lam s = 1 := by
  simp only [idem]
  rw [← map_sum, StendhalAlgebra.sum_idem, map_one]

/-- The idempotents of the triples that are not violated add up to `1`. -/
theorem sum_idem_not_isViolated [DecidablePred fun s : StendhalTriple lam ν => s.IsViolated] :
    ∑ s : StendhalTriple lam ν with ¬ s.IsViolated, idem Q lam s = 1 := by
  rw [← sum_idem Q lam, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : s.IsViolated
  · rw [if_neg (not_not.2 h), idem_eq_zero_of_isViolated Q lam h]
  · rw [if_pos h]

/-- A diagram that passes through a violated triple vanishes in `T^λ`. -/
theorem mk_mul_idem_mul_eq_zero {s : StendhalTriple lam ν} (h : s.IsViolated)
    (x y : StendhalAlgebra Q lam ν) :
    mk Q lam (x * StendhalAlgebra.idem Q lam s * y) = 0 := by
  rw [map_mul, map_mul, mk_idem, idem_eq_zero_of_isViolated Q lam h, mul_zero, zero_mul]

/-- A black strand with label `i` that crosses the `m`-th red strand into a violated triple and
back is zero in `T^λ`: the straight strand with `λ_m^i` dots vanishes. For the leftmost black
strand next to the first red strand this is the cyclotomic relation. -/
theorem mk_dot_pow_mul_idem_eq_zero {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t)
    (ht : t.IsViolated) :
    mk Q lam (StendhalAlgebra.dot Q lam h.strand s ^ lam m (s.seq h.strand) *
      StendhalAlgebra.idem Q lam s) = 0 := by
  rw [← StendhalAlgebra.down_mul_up, ← StendhalAlgebra.down_mul_idem,
    mk_mul_idem_mul_eq_zero Q lam ht]

section Lift

variable {A : Type w} [Semiring A] [Algebra k A]

/-- The universal property of `T^λ`: a homomorphism from `T̃^λ` that kills the idempotents of
the violated triples factors through `T^λ`. -/
noncomputable def lift (f : StendhalAlgebra Q lam ν →ₐ[k] A)
    (h : ∀ s : StendhalTriple lam ν, s.IsViolated → f (StendhalAlgebra.idem Q lam s) = 0) :
    TensorProductAlgebra Q lam ν →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨f, by
    rintro _ _ ⟨s, hs, rfl, rfl⟩
    rw [h s hs, map_zero]⟩

/-- The homomorphism induced on `T^λ` by a homomorphism from `T̃^λ` that kills the violated
idempotents sends the class of `x` to the value at `x`. -/
@[simp]
theorem lift_mk (f : StendhalAlgebra Q lam ν →ₐ[k] A) (h) (x : StendhalAlgebra Q lam ν) :
    lift Q lam f h (mk Q lam x) = f x :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- Two algebra homomorphisms out of `T^λ` that agree on the classes of the generators of
`T̃^λ` are equal. -/
theorem hom_ext {f g : TensorProductAlgebra Q lam ν →ₐ[k] A}
    (h : f.comp (mk Q lam) = g.comp (mk Q lam)) : f = g :=
  RingQuot.ringQuot_ext' _ _ _ h

end Lift

section Grading

variable (c : I → I → ℤ) (d : I → ℤ)

/-- The class in `T^λ` of a homogeneous element of `T̃^λ` is homogeneous of the same degree. -/
theorem mk_mem_grading {x : StendhalAlgebra Q lam ν} {n : ℤ}
    (hx : x ∈ StendhalAlgebra.grading c d Q lam ν n) : mk Q lam x ∈ grading c d Q lam ν n :=
  Submodule.mem_map_of_mem hx

/-- The unit of `T^λ` has degree `0`. -/
theorem one_mem_grading : (1 : TensorProductAlgebra Q lam ν) ∈ grading c d Q lam ν 0 := by
  rw [← map_one (mk Q lam)]
  exact mk_mem_grading Q lam c d (StendhalAlgebra.one_mem_grading Q lam c d)

/-- In `T^λ` the product of homogeneous elements of degrees `m` and `n` is homogeneous of degree `m
+ n`. -/
theorem mul_mem_grading {x y : TensorProductAlgebra Q lam ν} {m n : ℤ}
    (hx : x ∈ grading c d Q lam ν m) (hy : y ∈ grading c d Q lam ν n) :
    x * y ∈ grading c d Q lam ν (m + n) := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  have := mk_mem_grading Q lam c d (StendhalAlgebra.mul_mem_grading Q lam c d hx hy)
  rwa [map_mul] at this

/-- Every element of `T^λ` is a sum of homogeneous elements. -/
theorem iSup_grading : ⨆ n, grading c d Q lam ν n = ⊤ := by
  simp only [grading]
  rw [← Submodule.map_iSup, StendhalAlgebra.iSup_grading, Submodule.map_top,
    LinearMap.range_eq_top]
  exact mk_surjective Q lam

end Grading

end TensorProductAlgebra

namespace StendhalAlgebra

/-! ### One red strand: matrices over a representation of the Khovanov–Lauda–Rouquier algebra -/

section OneRed

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 1 → I → ℕ)
  {ν : Multiset I} {C : Type w} [Semiring C] [Algebra k C] (ρ : KLRAlgebra Q ν →ₐ[k] C)

/-- A matrix unit times the scalar matrix of `y` is the matrix whose only entry, at the place of the
unit, is `y`. -/
theorem single_one_mul_scalar {n : ℕ} (a b : Fin n) (y : C) :
    Matrix.single a b (1 : C) * Matrix.scalar (Fin n) y = Matrix.single a b y := by
  ext i j
  rw [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.single_apply, Matrix.single_apply]
  split_ifs <;> simp

/-- The scalar matrix of `y` times a matrix unit is the matrix whose only entry, at the place of the
unit, is `y`. -/
theorem scalar_mul_single_one {n : ℕ} (a b : Fin n) (y : C) :
    Matrix.scalar (Fin n) y * Matrix.single a b (1 : C) = Matrix.single a b y := by
  ext i j
  rw [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.single_apply, Matrix.single_apply]
  split_ifs <;> simp

/-- For one red strand, Webster's representation of `T̃^λ` by matrices of size `n + 1` over a
representation `ρ` of `R(ν)`, where `n` is the number of black strands: the matrix unit
`E_{a b}` stands for the passage from the triples with `b` black strands on the left of the red
strand to those with `a`. -/
noncomputable def matrixRep : StendhalAlgebra Q lam ν →ₐ[k]
    Matrix (Fin (Multiset.card ν + 1)) (Fin (Multiset.card ν + 1)) C :=
  liftKLR Q lam ((Matrix.scalarAlgHom (Fin (Multiset.card ν + 1)) k).comp ρ)
    (fun κ κ' => Matrix.single (κ 0) (κ' 0) 1)
    (fun a b c => by rw [Matrix.single_mul_single_same, one_mul])
    (fun a b b' c h => Matrix.single_mul_single_of_ne _ _ _ _
      (fun h' => h (OrderHom.ext _ _ (funext fun m => by rw [Subsingleton.elim m 0, h']))) _)
    (by
      let e : Fin (Multiset.card ν + 1) ≃ (Fin 1 →o Fin (Multiset.card ν + 1)) :=
        ⟨fun j => ⟨fun _ => j, monotone_const⟩, fun κ => κ 0, fun j => rfl,
          fun κ => OrderHom.ext _ _ (funext fun m => by
            show κ 0 = κ m
            rw [Subsingleton.elim m 0])⟩
      rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype]
      exact Matrix.sum_single_one)
    (fun a b x => by
      rw [AlgHom.comp_apply, Matrix.scalarAlgHom_apply, single_one_mul_scalar,
        scalar_mul_single_one])

/-- The value of the matrix representation, for one red strand, on an idempotent `e(s)`. -/
theorem matrixRep_idem (s : StendhalTriple lam ν) :
    matrixRep Q lam ρ (idem Q lam s) =
      Matrix.single (s.kappa 0) (s.kappa 0) (ρ (KLRAlgebra.idem Q s.seq)) := by
  rw [matrixRep, liftKLR_idem, AlgHom.comp_apply, Matrix.scalarAlgHom_apply,
    single_one_mul_scalar]

/-- The value of the matrix representation, for one red strand, on a dot. -/
theorem matrixRep_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    matrixRep Q lam ρ (dot Q lam a s) =
      Matrix.single (s.kappa 0) (s.kappa 0) (ρ (KLRAlgebra.dot Q a s.seq)) := by
  rw [matrixRep, liftKLR_dot, AlgHom.comp_apply, Matrix.scalarAlgHom_apply,
    single_one_mul_scalar]

/-- The value of the matrix representation, for one red strand, on a crossing of two black
strands. -/
theorem matrixRep_cross (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) :
    matrixRep Q lam ρ (cross Q lam a s h) =
      Matrix.single (s.kappa 0) (s.kappa 0) (ρ (KLRAlgebra.cross Q a s.seq)) := by
  rw [matrixRep, liftKLR_cross, AlgHom.comp_apply, Matrix.scalarAlgHom_apply,
    single_one_mul_scalar]

/-- The value of the matrix representation, for one red strand, on a crossing `up`: a matrix unit
off the diagonal. -/
theorem matrixRep_up {s t : StendhalTriple lam ν} (h : s.Step 0 t) :
    matrixRep Q lam ρ (up Q lam h) =
      Matrix.single (t.kappa 0) (s.kappa 0) (ρ (KLRAlgebra.idem Q s.seq)) := by
  rw [matrixRep, liftKLR_up, AlgHom.comp_apply, Matrix.scalarAlgHom_apply,
    single_one_mul_scalar]

/-- The value of the matrix representation, for one red strand of weight `λ`, on a crossing `down`
of a black strand with label `i`: a matrix unit off the diagonal times the `λ^i`-th power of the
dot. -/
theorem matrixRep_down {s t : StendhalTriple lam ν} (h : s.Step 0 t) :
    matrixRep Q lam ρ (down Q lam h) =
      Matrix.single (s.kappa 0) (t.kappa 0)
        (ρ (KLRAlgebra.dot Q h.strand s.seq ^ lam 0 (s.seq h.strand) *
          KLRAlgebra.idem Q s.seq)) := by
  rw [matrixRep, liftKLR_down, AlgHom.comp_apply, Matrix.scalarAlgHom_apply,
    single_one_mul_scalar]

end OneRed

end StendhalAlgebra

namespace TensorProductAlgebra

/-! ### One red strand: representations of the cyclotomic quotient -/

section Cyclotomic

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 1 → I → ℕ)
  {ν : Multiset I} {C : Type w} [Semiring C] [Algebra k C] (ρ : KLRAlgebra Q ν →ₐ[k] C)

variable (k C) in
/-- The square matrices whose first row vanishes outside the diagonal. -/
def firstRowSubalgebra (n : ℕ) : Subalgebra k (Matrix (Fin (n + 1)) (Fin (n + 1)) C) where
  carrier := {M | ∀ j, j ≠ 0 → M 0 j = 0}
  mul_mem' := by
    intro M N hM hN j hj
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x = 0
    · rw [hx, hN j hj, mul_zero]
    · rw [hM x hx, zero_mul]
  add_mem' := by
    intro M N hM hN j hj
    rw [Matrix.add_apply, hM j hj, hN j hj, add_zero]
  algebraMap_mem' := by
    intro r j hj
    rw [Matrix.algebraMap_matrix_apply, if_neg (Ne.symm hj)]

variable (k C) in
/-- The first diagonal entry, as a homomorphism on the matrices whose first row vanishes outside
the diagonal. -/
def cornerHom (n : ℕ) : firstRowSubalgebra k C n →ₐ[k] C where
  toFun M := M.1 0 0
  map_one' := by simp
  map_mul' := by
    intro M N
    show (M.1 * N.1) 0 0 = M.1 0 0 * N.1 0 0
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · intro x _ hx
      rw [M.2 x hx, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  map_zero' := by simp
  map_add' := by intro M N; simp
  commutes' := by
    intro r
    show (algebraMap k (Matrix (Fin (n + 1)) (Fin (n + 1)) C) r) 0 0 = algebraMap k C r
    rw [Matrix.algebraMap_matrix_apply, if_pos rfl]

/-- When the representation `ρ` of `R(ν)` kills the cyclotomic relation, the first row of every
matrix of the matrix representation vanishes outside the diagonal. -/
theorem matrixRep_mem_firstRowSubalgebra
    (hρ : ∀ (a : Fin (Multiset.card ν)) (i : Seq ν), (a : ℕ) = 0 →
      ρ (KLRAlgebra.dot Q a i ^ lam 0 (i a) * KLRAlgebra.idem Q i) = 0)
    (x : StendhalAlgebra Q lam ν) :
    StendhalAlgebra.matrixRep Q lam ρ x ∈ firstRowSubalgebra k C (Multiset.card ν) := by
  refine StendhalAlgebra.mem_of_generators Q lam
    ((firstRowSubalgebra k C (Multiset.card ν)).comap (StendhalAlgebra.matrixRep Q lam ρ))
    ?_ ?_ ?_ ?_ ?_ x
  · intro s
    rw [Subalgebra.mem_comap]
    intro j hj
    rw [StendhalAlgebra.matrixRep_idem, Matrix.single_apply, if_neg]
    rintro ⟨h1, h2⟩
    exact hj (h2.symm.trans h1)
  · intro a s
    rw [Subalgebra.mem_comap]
    intro j hj
    rw [StendhalAlgebra.matrixRep_dot, Matrix.single_apply, if_neg]
    rintro ⟨h1, h2⟩
    exact hj (h2.symm.trans h1)
  · intro a s h
    rw [Subalgebra.mem_comap]
    intro j hj
    rw [StendhalAlgebra.matrixRep_cross, Matrix.single_apply, if_neg]
    rintro ⟨h1, h2⟩
    exact hj (h2.symm.trans h1)
  · intro m s t h
    obtain rfl : m = 0 := Subsingleton.elim m 0
    rw [Subalgebra.mem_comap]
    intro j hj
    rw [StendhalAlgebra.matrixRep_up, Matrix.single_apply, if_neg]
    rintro ⟨h1, -⟩
    have h2 := h.kappa_eq
    rw [h1] at h2
    simp at h2
  · intro m s t h
    obtain rfl : m = 0 := Subsingleton.elim m 0
    rw [Subalgebra.mem_comap]
    intro j hj
    rw [StendhalAlgebra.matrixRep_down, Matrix.single_apply]
    split_ifs with h1
    · exact hρ h.strand s.seq (by rw [StendhalTriple.Step.strand_val, h1.1]; rfl)
    · rfl

/-- For one red strand with weight `λ`, a representation `ρ` of `R(ν)` in which the cyclotomic
relations `x_1^(λ^(i_1)) 1_i = 0` hold gives a representation of `T^λ`: the first diagonal entry
of Webster's matrix representation. -/
noncomputable def cycloRep
    (hρ : ∀ (a : Fin (Multiset.card ν)) (i : Seq ν), (a : ℕ) = 0 →
      ρ (KLRAlgebra.dot Q a i ^ lam 0 (i a) * KLRAlgebra.idem Q i) = 0) :
    TensorProductAlgebra Q lam ν →ₐ[k] C :=
  lift Q lam ((cornerHom k C (Multiset.card ν)).comp
    ((StendhalAlgebra.matrixRep Q lam ρ).codRestrict _
      (matrixRep_mem_firstRowSubalgebra Q lam ρ hρ)))
    (by
      rintro s ⟨a, ha⟩
      show (StendhalAlgebra.matrixRep Q lam ρ (StendhalAlgebra.idem Q lam s)) 0 0 = 0
      rw [StendhalAlgebra.matrixRep_idem, Matrix.single_apply, if_neg]
      rintro ⟨h1, -⟩
      have h2 := ha 0
      rw [h1] at h2
      simp at h2)

variable (hρ : ∀ (a : Fin (Multiset.card ν)) (i : Seq ν), (a : ℕ) = 0 →
  ρ (KLRAlgebra.dot Q a i ^ lam 0 (i a) * KLRAlgebra.idem Q i) = 0)

/-- The representation of `T^λ`, for one red strand, induced by a representation of `R(ν)` that
kills the cyclotomic relation, is the entry in the first row and first column of the matrix
representation. -/
theorem cycloRep_mk (x : StendhalAlgebra Q lam ν) :
    cycloRep Q lam ρ hρ (mk Q lam x) = StendhalAlgebra.matrixRep Q lam ρ x 0 0 := by
  rw [cycloRep, lift_mk]
  rfl

/-- The value of `cycloRep` on the idempotent of a triple with the red strand on the left of all
black strands. -/
theorem cycloRep_idem {s : StendhalTriple lam ν} (hs : s.kappa 0 = 0) :
    cycloRep Q lam ρ hρ (idem Q lam s) = ρ (KLRAlgebra.idem Q s.seq) := by
  rw [idem, cycloRep_mk, StendhalAlgebra.matrixRep_idem, hs, Matrix.single_apply_same]

/-- `cycloRep` kills the idempotent of a triple with a black strand on the left of the red
strand. -/
theorem cycloRep_idem_of_ne {s : StendhalTriple lam ν} (hs : s.kappa 0 ≠ 0) :
    cycloRep Q lam ρ hρ (idem Q lam s) = 0 := by
  rw [idem, cycloRep_mk, StendhalAlgebra.matrixRep_idem, Matrix.single_apply, if_neg]
  exact fun h => hs h.1

/-- The value of `cycloRep` on a dot on a triple with the red strand on the left of all black
strands. -/
theorem cycloRep_dot (a : Fin (Multiset.card ν)) {s : StendhalTriple lam ν} (hs : s.kappa 0 = 0) :
    cycloRep Q lam ρ hρ (mk Q lam (StendhalAlgebra.dot Q lam a s)) =
      ρ (KLRAlgebra.dot Q a s.seq) := by
  rw [cycloRep_mk, StendhalAlgebra.matrixRep_dot, hs, Matrix.single_apply_same]

/-- The value of `cycloRep` on a crossing of two black strands of a triple with the red strand on
the left of all black strands. -/
theorem cycloRep_cross (a : Fin (Multiset.card ν - 1)) {s : StendhalTriple lam ν}
    (h : s.Adjacent a) (hs : s.kappa 0 = 0) :
    cycloRep Q lam ρ hρ (mk Q lam (StendhalAlgebra.cross Q lam a s h)) =
      ρ (KLRAlgebra.cross Q a s.seq) := by
  rw [cycloRep_mk, StendhalAlgebra.matrixRep_cross, hs, Matrix.single_apply_same]

/-- `cycloRep` kills the crossings `up` of a black strand with the red strand. -/
theorem cycloRep_up {s t : StendhalTriple lam ν} (h : s.Step 0 t) :
    cycloRep Q lam ρ hρ (mk Q lam (StendhalAlgebra.up Q lam h)) = 0 := by
  rw [cycloRep_mk, StendhalAlgebra.matrixRep_up, Matrix.single_apply, if_neg]
  rintro ⟨h1, -⟩
  have h2 := h.kappa_eq
  rw [h1] at h2
  simp at h2

/-- `cycloRep` kills the crossings `down` of a black strand with the red strand. -/
theorem cycloRep_down {s t : StendhalTriple lam ν} (h : s.Step 0 t) :
    cycloRep Q lam ρ hρ (mk Q lam (StendhalAlgebra.down Q lam h)) = 0 := by
  rw [cycloRep_mk, StendhalAlgebra.matrixRep_down, Matrix.single_apply, if_neg]
  rintro ⟨-, h1⟩
  have h2 := h.kappa_eq
  rw [h1] at h2
  simp at h2

end Cyclotomic

end TensorProductAlgebra

/-! ### Homogeneous homomorphisms -/

namespace StendhalAlgebra

section GradedHom

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I} (c : I → I → ℤ) (d : I → ℤ)
  {B : Type w} [Semiring B] [Algebra k B]

/-- A homomorphism from `T̃^λ` to an algebra with a family `𝒜` of submodules that contains `1`
in degree `0` and is closed under products is homogeneous as soon as it sends every generator
into the submodule of its degree. -/
theorem map_mem_of_mem_grading (f : StendhalAlgebra Q lam ν →ₐ[k] B) (𝒜 : ℤ → Submodule k B)
    (h1 : (1 : B) ∈ 𝒜 0) (hmul : ∀ m n x y, x ∈ 𝒜 m → y ∈ 𝒜 n → x * y ∈ 𝒜 (m + n))
    (hgen : ∀ g : Gen lam ν, f (mk Q lam (FreeAlgebra.ι k g)) ∈ 𝒜 (genDegree c d lam g))
    {n : ℤ} {x : StendhalAlgebra Q lam ν} (hx : x ∈ grading c d Q lam ν n) : f x ∈ 𝒜 n := by
  have hw : ∀ w : List (Gen lam ν), f (w.map fun g => mk Q lam (FreeAlgebra.ι k g)).prod ∈
      𝒜 (w.map (genDegree c d lam)).sum := by
    intro w
    induction w with
    | nil => simpa using h1
    | cons g w ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul]
      exact hmul _ _ _ _ (hgen g) ih
  refine Submodule.span_induction (p := fun x _ => f x ∈ 𝒜 n) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, rfl, rfl⟩
    exact hw w
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [map_smul]; exact Submodule.smul_mem _ a hx

end GradedHom

end StendhalAlgebra

namespace TensorProductAlgebra

section GradedHom

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I} (c : I → I → ℤ) (d : I → ℤ)
  {B : Type w} [Semiring B] [Algebra k B]

/-- A homomorphism from `T^λ` to an algebra with a family `𝒜` of submodules that contains `1`
in degree `0` and is closed under products is homogeneous as soon as it sends the class of
every generator into the submodule of its degree. -/
theorem map_mem_of_mem_grading (f : TensorProductAlgebra Q lam ν →ₐ[k] B)
    (𝒜 : ℤ → Submodule k B) (h1 : (1 : B) ∈ 𝒜 0)
    (hmul : ∀ m n x y, x ∈ 𝒜 m → y ∈ 𝒜 n → x * y ∈ 𝒜 (m + n))
    (hgen : ∀ g : StendhalAlgebra.Gen lam ν,
      f (mk Q lam (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g))) ∈
        𝒜 (StendhalAlgebra.genDegree c d lam g))
    {n : ℤ} {x : TensorProductAlgebra Q lam ν} (hx : x ∈ grading c d Q lam ν n) : f x ∈ 𝒜 n := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact StendhalAlgebra.map_mem_of_mem_grading Q lam c d (f.comp (mk Q lam)) 𝒜 h1 hmul hgen hy

end GradedHom

section Cyclotomic

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 1 → I → ℕ)
  {ν : Multiset I} {C : Type w} [Semiring C] [Algebra k C] (ρ : KLRAlgebra Q ν →ₐ[k] C)
  (hρ : ∀ (a : Fin (Multiset.card ν)) (i : Seq ν), (a : ℕ) = 0 →
    ρ (KLRAlgebra.dot Q a i ^ lam 0 (i a) * KLRAlgebra.idem Q i) = 0)

/-- `cycloRep` kills the dots on a triple with a black strand on the left of the red strand. -/
theorem cycloRep_dot_of_ne (a : Fin (Multiset.card ν)) {s : StendhalTriple lam ν}
    (hs : s.kappa 0 ≠ 0) :
    cycloRep Q lam ρ hρ (mk Q lam (StendhalAlgebra.dot Q lam a s)) = 0 := by
  rw [cycloRep_mk, StendhalAlgebra.matrixRep_dot, Matrix.single_apply, if_neg]
  exact fun h => hs h.1

/-- `cycloRep` kills the crossings of two black strands of a triple with a black strand on the left
of the red strand. -/
theorem cycloRep_cross_of_ne (a : Fin (Multiset.card ν - 1)) {s : StendhalTriple lam ν}
    (h : s.Adjacent a) (hs : s.kappa 0 ≠ 0) :
    cycloRep Q lam ρ hρ (mk Q lam (StendhalAlgebra.cross Q lam a s h)) = 0 := by
  rw [cycloRep_mk, StendhalAlgebra.matrixRep_cross, Matrix.single_apply, if_neg]
  exact fun h => hs h.1

end Cyclotomic

end TensorProductAlgebra

/-! ### No red strands: the Khovanov–Lauda–Rouquier algebra -/

namespace StendhalTriple

variable {lam : Fin 0 → I → ℕ} {ν : Multiset I}

/-- The triple without red strands whose black strands have the labels `i`. -/
def ofSeq (i : Seq ν) : StendhalTriple lam ν := ⟨i, ⟨fun m => m.elim0, fun m => m.elim0⟩⟩

/-- The labels of the triple without red strands made from a sequence are this sequence. -/
@[simp] theorem ofSeq_seq (i : Seq ν) : (ofSeq i : StendhalTriple lam ν).seq = i := rfl

/-- Without red strands every triple is the one made from its sequence of labels. -/
theorem eq_ofSeq (s : StendhalTriple lam ν) : s = ofSeq s.seq :=
  ext rfl (OrderHom.ext _ _ (funext fun m => m.elim0))

/-- Without red strands different sequences give different triples. -/
theorem ofSeq_injective : Function.Injective (ofSeq : Seq ν → StendhalTriple lam ν) :=
  fun _ _ h => congrArg StendhalTriple.seq h

/-- Without red strands, any two neighbouring black strands may cross. -/
theorem adjacent_of_no_red (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν - 1)) :
    s.Adjacent a := fun m => m.elim0

end StendhalTriple

namespace StendhalAlgebra

section NoRed

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 0 → I → ℕ)
  {ν : Multiset I}

/-- Without red strands, a diagram of `T̃^λ` is a diagram of `R(ν)`. -/
noncomputable def toKLR : StendhalAlgebra Q lam ν →ₐ[k] KLRAlgebra Q ν :=
  liftKLR Q lam (AlgHom.id k (KLRAlgebra Q ν)) (fun _ _ => 1) (fun _ _ _ => one_mul 1)
    (fun _ b b' _ h => absurd (OrderHom.ext b b' (funext fun m => m.elim0)) h)
    (by
      have : Unique (Fin 0 →o Fin (Multiset.card ν + 1)) :=
        ⟨⟨⟨fun m => m.elim0, fun m => m.elim0⟩⟩,
          fun κ => OrderHom.ext _ _ (funext fun m => m.elim0)⟩
      exact finsum_unique _)
    (fun _ _ x => by rw [one_mul, mul_one])

/-- Without red strands the homomorphism to `R(ν)` sends `e(s)` to the idempotent of the sequence of
`s`. -/
@[simp] theorem toKLR_idem (s : StendhalTriple lam ν) :
    toKLR Q lam (idem Q lam s) = KLRAlgebra.idem Q s.seq := by
  rw [toKLR, liftKLR_idem, one_mul]; rfl

/-- Without red strands the homomorphism to `R(ν)` sends a dot to the dot on the same strand. -/
@[simp] theorem toKLR_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    toKLR Q lam (dot Q lam a s) = KLRAlgebra.dot Q a s.seq := by
  rw [toKLR, liftKLR_dot, one_mul]; rfl

/-- Without red strands the homomorphism to `R(ν)` sends a crossing to the crossing of the same
strands. -/
@[simp] theorem toKLR_cross (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) : toKLR Q lam (cross Q lam a s h) = KLRAlgebra.cross Q a s.seq := by
  rw [toKLR, liftKLR_cross, one_mul]; rfl

/-- The images in `T̃^λ` without red strands of the generators of `R(ν)`. -/
noncomputable def klrGenMap : KLRAlgebra.Gen ν → StendhalAlgebra Q lam ν :=
  Sum.elim (fun i => idem Q lam (StendhalTriple.ofSeq i))
    (Sum.elim (fun x => dot Q lam x.1 (StendhalTriple.ofSeq x.2))
      (fun x => cross Q lam x.1 (StendhalTriple.ofSeq x.2)
        (StendhalTriple.adjacent_of_no_red _ x.1)))

/-- Without red strands the generators of `T̃^λ` satisfy the relations of `R(ν)`. -/
theorem klrGenMap_rel ⦃p q : FreeAlgebra k (KLRAlgebra.Gen ν)⦄ (h : KLRAlgebra.Rel Q ν p q) :
    FreeAlgebra.lift k (klrGenMap Q lam) p = FreeAlgebra.lift k (klrGenMap Q lam) q := by
  have Fi : ∀ i : Seq ν, FreeAlgebra.lift k (klrGenMap Q lam) (KLRAlgebra.idemF i) =
      idem Q lam (StendhalTriple.ofSeq i) := fun i => by
    rw [KLRAlgebra.idemF, FreeAlgebra.lift_ι_apply]; rfl
  have Fd : ∀ a (i : Seq ν), FreeAlgebra.lift k (klrGenMap Q lam) (KLRAlgebra.dotF a i) =
      dot Q lam a (StendhalTriple.ofSeq i) := fun a i => by
    rw [KLRAlgebra.dotF, FreeAlgebra.lift_ι_apply]; rfl
  have Fc : ∀ a (i : Seq ν), FreeAlgebra.lift k (klrGenMap Q lam) (KLRAlgebra.crossF a i) =
      cross Q lam a (StendhalTriple.ofSeq i) (StendhalTriple.adjacent_of_no_red _ a) :=
    fun a i => by
      rw [KLRAlgebra.crossF, FreeAlgebra.lift_ι_apply]; rfl
  have ad : ∀ (s : StendhalTriple lam ν) a, s.Adjacent a := StendhalTriple.adjacent_of_no_red
  rcases h with ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, i, rfl, rfl⟩ |
    ⟨a, i, rfl, rfl⟩ | ⟨a, b, i, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ |
    ⟨a, b, i, h, rfl, rfl⟩ | ⟨a, b, i, h1, h2, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ |
    ⟨a, i, h, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ |
    ⟨a, b, i, hab, h, rfl, rfl⟩ | ⟨a, b, i, hab, h1, h2, rfl, rfl⟩
  · simp only [map_mul, Fi, idem_mul_idem]
  · simp only [map_mul, map_zero, Fi]
    exact idem_mul_idem_of_ne Q lam fun h => hij (StendhalTriple.ofSeq_injective h)
  · have e1 := (AddMonoidHomClass.toAddMonoidHom
      (FreeAlgebra.lift k (klrGenMap Q lam))).map_finsum
      (f := fun i : Seq ν => (KLRAlgebra.idemF i : FreeAlgebra k (KLRAlgebra.Gen ν)))
      (Set.toFinite _)
    rw [AddMonoidHom.coe_coe] at e1
    rw [e1, map_one]
    simp only [Fi]
    let e : Seq ν ≃ StendhalTriple lam ν :=
      ⟨StendhalTriple.ofSeq, StendhalTriple.seq, fun i => rfl,
        fun s => (StendhalTriple.eq_ofSeq s).symm⟩
    rw [← finsum_idem Q lam, ← finsum_comp_equiv e]
    rfl
  · simp only [map_mul, Fi, Fd, idem_mul_dot_mul_idem]
  · simp only [map_mul, Fi, Fc]
    exact idem_mul_cross_mul_idem Q lam a (StendhalTriple.ofSeq i) (ad _ a)
  · simp only [map_mul, Fd]
    exact dot_mul_dot_comm Q lam a b _
  · simp only [map_mul, map_zero, Fc]
    exact cross_mul_cross_of_eq Q lam (s := StendhalTriple.ofSeq i) (ad _ a) h
  · simp only [map_mul, Fc, Fi, Fd, KLRAlgebra.map_evalTwo]
    exact cross_mul_cross_of_ne Q lam (s := StendhalTriple.ofSeq i) (ad _ a) h
  · simp only [map_mul, Fc]
    exact cross_mul_cross_far Q lam (StendhalTriple.ofSeq i) (ad _ a) (ad _ b)
      (fun e => by rw [e] at h; omega)
      (fun e => by
        have := congrArg Fin.val e
        simp only [KLRAlgebra.lo, KLRAlgebra.hi] at this
        omega)
      (fun e => by
        have := congrArg Fin.val e
        simp only [KLRAlgebra.lo, KLRAlgebra.hi] at this
        omega)
  · simp only [map_mul, Fc, Fd]
    exact cross_mul_dot_far Q lam (StendhalTriple.ofSeq i) (ad _ a) h1 h2
  · simp only [map_mul, Fc, Fd]
    exact cross_mul_dot_lo_of_ne Q lam (s := StendhalTriple.ofSeq i) (ad _ a) h
  · simp only [map_mul, Fc, Fd]
    exact cross_mul_dot_hi_of_ne Q lam (s := StendhalTriple.ofSeq i) (ad _ a) h
  · simp only [map_mul, map_add, Fc, Fd, Fi]
    exact cross_mul_dot_lo_of_eq Q lam (s := StendhalTriple.ofSeq i) (ad _ a) h
  · simp only [map_mul, map_add, Fc, Fd, Fi]
    exact cross_mul_dot_hi_of_eq Q lam (s := StendhalTriple.ofSeq i) (ad _ a) h
  · simp only [map_mul, Fc]
    exact braid Q lam (StendhalTriple.ofSeq i) (ad _ a) (ad _ b) (Fin.ext hab.symm) h
  · simp only [map_mul, map_add, Fc, Fd, Fi, KLRAlgebra.map_divDiff]
    exact braid_of_eq Q lam (s := StendhalTriple.ofSeq i) (ad _ a) (ad _ b) (Fin.ext hab.symm)
      h1 h2

/-- Without red strands, a diagram of `R(ν)` is a diagram of `T̃^λ`. -/
noncomputable def ofKLR : KLRAlgebra Q ν →ₐ[k] StendhalAlgebra Q lam ν :=
  KLRAlgebra.lift Q (klrGenMap Q lam) (klrGenMap_rel Q lam)

/-- Without red strands the homomorphism from `R(ν)` sends the idempotent of a sequence to the
idempotent of its triple. -/
@[simp] theorem ofKLR_idem (i : Seq ν) :
    ofKLR Q lam (KLRAlgebra.idem Q i) = idem Q lam (StendhalTriple.ofSeq i) := by
  rw [ofKLR, KLRAlgebra.lift_idem]; rfl

/-- Without red strands the homomorphism from `R(ν)` sends a dot to the dot on the same strand. -/
@[simp] theorem ofKLR_dot (a : Fin (Multiset.card ν)) (i : Seq ν) :
    ofKLR Q lam (KLRAlgebra.dot Q a i) = dot Q lam a (StendhalTriple.ofSeq i) := by
  rw [ofKLR, KLRAlgebra.lift_dot]; rfl

/-- Without red strands the homomorphism from `R(ν)` sends a crossing to the crossing of the same
strands. -/
@[simp] theorem ofKLR_cross (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    ofKLR Q lam (KLRAlgebra.cross Q a i) =
      cross Q lam a (StendhalTriple.ofSeq i) (StendhalTriple.adjacent_of_no_red _ a) := by
  rw [ofKLR, KLRAlgebra.lift_cross]; rfl

/-- Without red strands, `T̃^λ` is the Khovanov–Lauda–Rouquier algebra `R(ν)`. -/
noncomputable def equivKLR : StendhalAlgebra Q lam ν ≃ₐ[k] KLRAlgebra Q ν :=
  AlgEquiv.ofAlgHom (toKLR Q lam) (ofKLR Q lam)
    (KLRAlgebra.hom_ext Q (fun i => by simp) (fun a i => by simp) (fun a i => by simp))
    (hom_ext Q lam
      (fun s => by
        rw [AlgHom.comp_apply, toKLR_idem, ofKLR_idem, ← StendhalTriple.eq_ofSeq]; rfl)
      (fun a s => by
        rw [AlgHom.comp_apply, toKLR_dot, ofKLR_dot, ← StendhalTriple.eq_ofSeq]; rfl)
      (fun a s h => by
        rw [AlgHom.comp_apply, toKLR_cross, ofKLR_cross]
        congr 1
        exact (StendhalTriple.eq_ofSeq s).symm)
      (fun m => m.elim0) (fun m => m.elim0))

end NoRed

end StendhalAlgebra

/-! ### No black strands: the ground ring -/

namespace StendhalTriple

variable {l : ℕ} {lam : Fin l → I → ℕ}

/-- Without black strands there is only one map `κ`. -/
theorem kappa_eq_of_zero (κ κ' : Fin l →o Fin (Multiset.card (0 : Multiset I) + 1)) : κ = κ' :=
  OrderHom.ext _ _ (funext fun m => Fin.ext (by
    have h1 : (κ m : ℕ) < 1 := (κ m).isLt
    have h2 : (κ' m : ℕ) < 1 := (κ' m).isLt
    omega))

/-- Without black strands there is only one triple. -/
theorem subsingleton_zero : Subsingleton (StendhalTriple lam (0 : Multiset I)) :=
  ⟨fun _ _ => ext
    ((KLRAlgebra.Seq.subsingleton_of_forall_eq KLRAlgebra.forall_eq_zero).elim _ _)
    (kappa_eq_of_zero _ _)⟩

/-- Without black strands no triple is violated. -/
theorem not_isViolated_zero (s : StendhalTriple lam (0 : Multiset I)) : ¬ s.IsViolated :=
  fun ⟨a, _⟩ => KLRAlgebra.not_fin_zero a

/-- Without black strands there is no step. -/
theorem not_step_zero {s t : StendhalTriple lam (0 : Multiset I)} {m : Fin l} : ¬ s.Step m t := by
  intro h
  have h1 := h.kappa_eq
  have h2 : (t.kappa m : ℕ) < 1 := (t.kappa m).isLt
  omega

end StendhalTriple

namespace StendhalAlgebra

section NoBlack

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ)

/-- Without black strands, the homomorphism `T̃^λ → k`. -/
noncomputable def toBase : StendhalAlgebra Q lam (0 : Multiset I) →ₐ[k] k :=
  liftKLR Q lam (KLRAlgebra.toBase Q) (fun _ _ => 1) (fun _ _ _ => one_mul 1)
    (fun _ b b' _ h => absurd (StendhalTriple.kappa_eq_of_zero b b') h)
    (by
      have : Unique (Fin l →o Fin (Multiset.card (0 : Multiset I) + 1)) :=
        ⟨⟨⟨fun _ => 0, monotone_const⟩⟩, fun κ => StendhalTriple.kappa_eq_of_zero _ _⟩
      exact finsum_unique _)
    (fun _ _ x => by rw [one_mul, mul_one])

/-- Without black strands the idempotent of the only triple is the unit of `T̃^λ`. -/
theorem idem_eq_one_zero (s : StendhalTriple lam (0 : Multiset I)) : idem Q lam s = 1 := by
  have : Subsingleton (StendhalTriple lam (0 : Multiset I)) := StendhalTriple.subsingleton_zero
  rw [← sum_idem Q lam]
  exact (Finset.sum_eq_single s (fun t _ ht => absurd (Subsingleton.elim t s) ht)
    (fun h => absurd (Finset.mem_univ s) h)).symm

/-- Without black strands, `T̃^λ` is the ground ring. -/
theorem algebraMap_zero_bijective :
    Function.Bijective (algebraMap k (StendhalAlgebra Q lam (0 : Multiset I))) := by
  constructor
  · intro c d h
    have := congrArg (toBase Q lam) h
    simpa using this
  · intro x
    have hx : x ∈ (⊥ : Subalgebra k (StendhalAlgebra Q lam (0 : Multiset I))) :=
      mem_of_generators Q lam ⊥
        (fun s => by rw [idem_eq_one_zero]; exact Subalgebra.one_mem _)
        (fun a => (KLRAlgebra.not_fin_zero a).elim)
        (fun a => (KLRAlgebra.not_fin_zero_pred a).elim)
        (fun m s t h => (StendhalTriple.not_step_zero h).elim)
        (fun m s t h => (StendhalTriple.not_step_zero h).elim) x
    exact Algebra.mem_bot.1 hx

end NoBlack

end StendhalAlgebra

namespace TensorProductAlgebra

section NoBlack

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ)

/-- Without black strands, `T^λ` is the ground ring. -/
theorem algebraMap_zero_bijective :
    Function.Bijective (algebraMap k (TensorProductAlgebra Q lam (0 : Multiset I))) := by
  constructor
  · intro c d h
    have := congrArg (lift Q lam (StendhalAlgebra.toBase Q lam)
      (fun s hs => (StendhalTriple.not_isViolated_zero s hs).elim)) h
    simpa using this
  · intro x
    obtain ⟨y, rfl⟩ := mk_surjective Q lam x
    obtain ⟨c, rfl⟩ := (StendhalAlgebra.algebraMap_zero_bijective Q lam).2 y
    exact ⟨c, (AlgHom.commutes _ c).symm⟩

end NoBlack

section NoRed

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 0 → I → ℕ)
  {ν : Multiset I}

/-- Without red strands, `T^λ` vanishes as soon as there is a black strand. -/
theorem subsingleton_of_no_red (hν : ν ≠ 0) : Subsingleton (TensorProductAlgebra Q lam ν) := by
  have h1 : (1 : TensorProductAlgebra Q lam ν) = 0 := by
    rw [← sum_idem Q lam]
    refine Finset.sum_eq_zero fun s _ => idem_eq_zero_of_isViolated Q lam ?_
    exact ⟨⟨0, Multiset.card_pos.2 hν⟩, fun m => m.elim0⟩
  exact subsingleton_of_zero_eq_one h1.symm

end NoRed

end TensorProductAlgebra

namespace TensorProductAlgebra

/-! ### One red strand of weight two and one black strand: the dual numbers -/

section DualNumber

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 1 → I → ℕ)
  (i : I)

/-- Every entry of a sequence with the single label `i` is `i`. -/
theorem seq_singleton_apply (s : Seq ({i} : Multiset I))
    (a : Fin (Multiset.card ({i} : Multiset I))) : s a = i :=
  Multiset.mem_singleton.1 (s.mem a)

/-- The representation of `R(i) = k[x]` on the dual numbers with `x ↦ ε`. -/
noncomputable def dualKLR : KLRAlgebra Q ({i} : Multiset I) →ₐ[k] DualNumber k :=
  (Polynomial.aeval (DualNumber.eps : DualNumber k)).comp (KLRAlgebra.toPolynomial Q i)

/-- The homomorphism from `R(i)` to the dual numbers sends the idempotent to `1`. -/
theorem dualKLR_idem (s : Seq ({i} : Multiset I)) : dualKLR Q i (KLRAlgebra.idem Q s) = 1 := by
  simp [dualKLR, KLRAlgebra.toPolynomial]

/-- The homomorphism from `R(i)` to the dual numbers sends the dot to `ε`. -/
theorem dualKLR_dot (a : Fin (Multiset.card ({i} : Multiset I))) (s : Seq ({i} : Multiset I)) :
    dualKLR Q i (KLRAlgebra.dot Q a s) = DualNumber.eps := by
  simp [dualKLR, KLRAlgebra.toPolynomial]

/-- For one red strand with `λ^i = 2` and one black strand with label `i`, the homomorphism
from `T^λ` to the dual numbers `k[y]/(y²)` that sends the dot to `y`. -/
noncomputable def dualRep (hlam : lam 0 i = 2) :
    TensorProductAlgebra Q lam ({i} : Multiset I) →ₐ[k] DualNumber k :=
  cycloRep Q lam (dualKLR Q i) (fun a s _ => by
    rw [map_mul, map_pow, dualKLR_dot, dualKLR_idem, seq_singleton_apply, hlam, mul_one, pow_two,
      DualNumber.eps_mul_eps])

variable (hlam : lam 0 i = 2)

/-- The representation of `T^λ` on the dual numbers, for one red strand of weight two and one black
strand, sends the idempotent of the triple with the black strand on the right to `1`. -/
theorem dualRep_idem {s : StendhalTriple lam ({i} : Multiset I)} (hs : s.kappa 0 = 0) :
    dualRep Q lam i hlam (idem Q lam s) = 1 := by
  rw [dualRep, cycloRep_idem _ _ _ _ hs, dualKLR_idem]

/-- The representation of `T^λ` on the dual numbers, for one red strand of weight two and one black
strand, sends the dot on the black strand on the right of the red strand to `ε`. -/
theorem dualRep_dot (a : Fin (Multiset.card ({i} : Multiset I)))
    {s : StendhalTriple lam ({i} : Multiset I)} (hs : s.kappa 0 = 0) :
    dualRep Q lam i hlam (mk Q lam (StendhalAlgebra.dot Q lam a s)) = DualNumber.eps := by
  rw [dualRep, cycloRep_dot _ _ _ _ _ hs, dualKLR_dot]

/-- The dual numbers `a + b ε` with `a = 0` unless `n = 0` and `b = 0` unless `n = e`: the
homogeneous elements of degree `n` when `ε` has degree `e`. -/
def dualGrading (k : Type v) [CommRing k] (e n : ℤ) : Submodule k (DualNumber k) where
  carrier := {z | (n ≠ 0 → TrivSqZeroExt.fst z = 0) ∧ (n ≠ e → TrivSqZeroExt.snd z = 0)}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨fun h => by rw [TrivSqZeroExt.fst_add, hx1 h, hy1 h, add_zero],
      fun h => by rw [TrivSqZeroExt.snd_add, hx2 h, hy2 h, add_zero]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro r x ⟨hx1, hx2⟩
    exact ⟨fun h => by rw [TrivSqZeroExt.fst_smul, hx1 h, smul_zero],
      fun h => by rw [TrivSqZeroExt.snd_smul, hx2 h, smul_zero]⟩

/-- In the dual numbers with `ε` of degree `e` the unit has degree `0`. -/
theorem one_mem_dualGrading (e : ℤ) : (1 : DualNumber k) ∈ dualGrading k e 0 :=
  ⟨fun h => absurd rfl h, fun _ => TrivSqZeroExt.snd_one⟩

/-- In the dual numbers with `ε` of degree `e` degrees add under multiplication. -/
theorem mul_mem_dualGrading (e m n : ℤ) (x y : DualNumber k) (hx : x ∈ dualGrading k e m)
    (hy : y ∈ dualGrading k e n) : x * y ∈ dualGrading k e (m + n) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [TrivSqZeroExt.fst_mul]
    by_cases hm : m = 0
    · rw [hy1 (fun hn => h (by rw [hm, hn, add_zero])), mul_zero]
    · rw [hx1 hm, zero_mul]
  · rw [DualNumber.snd_mul]
    have h1 : TrivSqZeroExt.fst x * TrivSqZeroExt.snd y = 0 := by
      by_cases hm : m = 0
      · rw [hy2 (fun hn => h (by rw [hm, hn, zero_add])), mul_zero]
      · rw [hx1 hm, zero_mul]
    have h2 : TrivSqZeroExt.snd x * TrivSqZeroExt.fst y = 0 := by
      by_cases hn : n = 0
      · rw [hx2 (fun hm => h (by rw [hm, hn, add_zero])), zero_mul]
      · rw [hy1 hn, mul_zero]
    rw [h1, h2, add_zero]

/-- The homomorphism to the dual numbers is homogeneous when `y` has the degree `2 * d i` of a
dot on a strand with label `i`. -/
theorem dualRep_mem_dualGrading (c : I → I → ℤ) (d : I → ℤ) {n : ℤ}
    {x : TensorProductAlgebra Q lam ({i} : Multiset I)}
    (hx : x ∈ grading c d Q lam ({i} : Multiset I) n) :
    dualRep Q lam i hlam x ∈ dualGrading k (2 * d i) n := by
  refine map_mem_of_mem_grading Q lam c d (dualRep Q lam i hlam) (dualGrading k (2 * d i))
    (one_mem_dualGrading _) (mul_mem_dualGrading _) ?_ hx
  rintro (s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩)
  · show dualRep Q lam i hlam (idem Q lam s) ∈ dualGrading k (2 * d i) 0
    by_cases hs : s.kappa 0 = 0
    · rw [dualRep_idem Q lam i hlam hs]
      exact one_mem_dualGrading _
    · rw [dualRep, cycloRep_idem_of_ne _ _ _ _ hs]
      exact Submodule.zero_mem _
  · show dualRep Q lam i hlam (mk Q lam (StendhalAlgebra.dot Q lam a s)) ∈
      dualGrading k (2 * d i) (2 * d (s.seq a))
    rw [seq_singleton_apply]
    by_cases hs : s.kappa 0 = 0
    · rw [dualRep_dot Q lam i hlam a hs]
      exact ⟨fun _ => DualNumber.fst_eps, fun h => absurd rfl h⟩
    · rw [dualRep, cycloRep_dot_of_ne _ _ _ _ _ hs]
      exact Submodule.zero_mem _
  · exact (KLRAlgebra.not_fin_singleton i a).elim
  · obtain rfl : m = 0 := Subsingleton.elim m 0
    show dualRep Q lam i hlam (mk Q lam (StendhalAlgebra.up Q lam h)) ∈ _
    rw [dualRep, cycloRep_up]
    exact Submodule.zero_mem _
  · obtain rfl : m = 0 := Subsingleton.elim m 0
    show dualRep Q lam i hlam (mk Q lam (StendhalAlgebra.down Q lam h)) ∈ _
    rw [dualRep, cycloRep_down]
    exact Submodule.zero_mem _

end DualNumber

end TensorProductAlgebra

end KLR
