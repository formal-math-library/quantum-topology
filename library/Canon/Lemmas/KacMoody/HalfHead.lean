/-
Rouquier's category `B`: the arrows between words with the same first letter, sorted by the
crossings of the first strand.
-/
import Canon.Lemmas.Bicategory.PresentedCalc
import Canon.Lemmas.KacMoody.HalfKLRGraded
import Canon.Lemmas.KLR.HeadSpanning

/-!
# The first strand of an arrow of `B`

An arrow of Rouquier's category `B` from `E_i E_x` to `E_i E_z` in which the first strand is
straight is a combination of arrows `x^m ⊗ p`: `m` dots on the first strand and an arrow `p`
from `E_x` to `E_z` on the others (`KacMoody.headArrows`). For a matrix `Q` with
`Q j i (u, v) = Q i j (v, u)`, every arrow from `E_i E_x` to `E_i E_y` is the sum of such an
arrow and of composites `f₂ ; (τ_ii E_w) ; f₁` of two such arrows with a crossing of the first
two strands, both of colour `i`, between them (`KacMoody.mem_headArrows_sup`). This is the
form of `KLRAlgebra.mem_headSub_sup` for the arrows of `B`, and the input of the computation
of the partial trace over the first strand in the Kac–Moody 2-categories.
-/

universe u w

open PresentedBicategory

namespace KacMoody

open KLRAlgebra

variable {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}

variable (k) in
/-- The spans of diagrams of `B` from the word `x` to the word `y`. -/
abbrev halfCells (x y : List I) : Submodule k (PreCell k I (HalfGen I)) :=
  cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod () x y

/-- The diagram `x^m ⊗ p`, with `m` dots on a first strand `E_i` and a span of diagrams `p`
on the other strands, is a span of diagrams. -/
theorem headCell_mem (i : I) {x z : List I} (m : ℕ) {p : PreCell k I (HalfGen I)}
    (hp : p ∈ halfCells k x z) :
    halfDot k [] i x ^ m * whisk k [i] [] p ∈ halfCells k (i :: x) (i :: z) :=
  mul_mem_cells (pow_mem_cells (halfDot_mem_cells [] i x) m) (whisk_left_mem_cells [i] hp)

variable (Q) in
/-- The arrows of `B` from the word `x'` to the word `z'` in which the first strand is
straight: the span of the classes of the diagrams `x^m ⊗ p` with `m` dots on the first strand
and a span of diagrams `p` on the other strands. It is zero unless the two words begin with
the same letter. -/
def headArrows (x' z' : List I) : Submodule k (HalfHom Q x' z') :=
  Submodule.span k {f | ∃ (i : I) (x z : List I) (m : ℕ) (p : PreCell k I (HalfGen I))
    (hm : halfDot k [] i x ^ m * whisk k [i] [] p ∈ halfCells k x' z'),
    x' = i :: x ∧ z' = i :: z ∧ p ∈ halfCells k x z ∧ f = Hom₂.mk _ _ hm}

/-- The class of `x^m ⊗ p` is an arrow with a straight first strand. -/
theorem mk_headCell_mem (i : I) {x z : List I} (m : ℕ) {p : PreCell k I (HalfGen I)}
    (hp : p ∈ halfCells k x z) :
    Hom₂.mk (fun _ x y => halfRel k Q x y) _ (headCell_mem i m hp) ∈
      headArrows Q (i :: x) (i :: z) :=
  Submodule.subset_span ⟨i, x, z, m, p, headCell_mem i m hp, rfl, rfl, hp, rfl⟩

/-- Dots on the first strand pass through a span of diagrams on the other strands. -/
theorem mk_whisk_mul_halfDot_pow (i : I) {x z : List I} (m : ℕ) {p : PreCell k I (HalfGen I)}
    (hp : p ∈ halfCells k x z) :
    Hom₂.mk (fun _ x y => halfRel k Q x y) (whisk k [i] [] p * halfDot k [] i z ^ m)
        (mul_mem_cells (whisk_left_mem_cells [i] hp) (pow_mem_cells (halfDot_mem_cells [] i z) m)) =
      Hom₂.mk _ _ (headCell_mem i m hp) := by
  rw [Hom₂.mk_eq_mk_iff]
  have h := exchange_mem_ideal (R := fun _ x y => halfRel k Q x y) hp
    (pow_mem_cells (halfDot_mem_cells (k := k) [] i []) m)
  have e1 : whisk k [] x (halfDot k [] i [] ^ m) = halfDot k [] i x ^ m := by
    simp [halfDot]
  have e2 : whisk k [] z (halfDot k [] i [] ^ m) = halfDot k [] i z ^ m := by
    simp [halfDot]
  rw [e1, e2] at h
  have h' := neg_mem h
  rwa [neg_sub] at h'

/-- There is no nonzero arrow with a straight first strand between two words with different
first letters. -/
theorem eq_zero_of_mem_headArrows_of_ne {i j : I} {x z : List I} (h : i ≠ j)
    {f : HalfHom Q (i :: x) (j :: z)} (hf : f ∈ headArrows Q (i :: x) (j :: z)) : f = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i', x', z', m, p, hm, hx, hz, -, -⟩ := hf
    exact absurd ((List.cons.inj hx).1.trans (List.cons.inj hz).1.symm) h
  | zero => rfl
  | add f g _ _ hf hg => rw [hf, hg, add_zero]
  | smul c f _ hf => rw [hf, smul_zero]

/-- The arrows with a straight first strand are closed under composition. -/
theorem comp_mem_headArrows {x' w' z' : List I} {f : HalfHom Q x' w'} {g : HalfHom Q w' z'}
    (hf : f ∈ headArrows Q x' w') (hg : g ∈ headArrows Q w' z') :
    Hom₂.comp f g ∈ headArrows Q x' z' := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, x, w, m, p, hm, rfl, rfl, hp, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨i', w₂, z, m', p', hm', hw, rfl, hp', rfl⟩ := hg
      obtain ⟨rfl, rfl⟩ := List.cons.inj hw
      have hd : halfDot k [] i x ^ m ∈ halfCells k (i :: x) (i :: x) :=
        pow_mem_cells (halfDot_mem_cells [] i x) m
      have hd' : halfDot k [] i x ^ m' ∈ halfCells k (i :: x) (i :: x) :=
        pow_mem_cells (halfDot_mem_cells [] i x) m'
      have hw1 : whisk k [i] [] p ∈ halfCells k (i :: x) (i :: w) := whisk_left_mem_cells [i] hp
      have hw2 : whisk k [i] [] p' ∈ halfCells k (i :: w) (i :: z) := whisk_left_mem_cells [i] hp'
      have key : Hom₂.comp (Hom₂.mk (fun _ x y => halfRel k Q x y) _ hm) (Hom₂.mk _ _ hm') =
          Hom₂.mk _ _ (headCell_mem i (m + m') (mul_mem_cells hp hp')) := by
        calc Hom₂.comp (Hom₂.mk (fun _ x y => halfRel k Q x y) _ hm) (Hom₂.mk _ _ hm')
            = Hom₂.comp (Hom₂.mk _ _ hd) (Hom₂.comp (Hom₂.mk _ (whisk k [i] [] p *
                halfDot k [] i w ^ m') (mul_mem_cells hw1
                  (pow_mem_cells (halfDot_mem_cells [] i w) m'))) (Hom₂.mk _ _ hw2)) := by
              rw [Hom₂.comp_mk, Hom₂.comp_mk, Hom₂.comp_mk]
              exact Hom₂.mk_congr (by simp only [mul_assoc])
          _ = Hom₂.comp (Hom₂.mk _ _ hd) (Hom₂.comp (Hom₂.mk _ _ (headCell_mem i m' hp))
                (Hom₂.mk _ _ hw2)) := by
              rw [mk_whisk_mul_halfDot_pow i m' hp]
          _ = Hom₂.mk _ _ (headCell_mem i (m + m') (mul_mem_cells hp hp')) := by
              rw [Hom₂.comp_mk, Hom₂.comp_mk]
              exact Hom₂.mk_congr (by rw [pow_add, map_mul]; simp only [mul_assoc])
      rw [key]
      exact mk_headCell_mem i (m + m') (mul_mem_cells hp hp')
    | zero =>
      rw [Hom₂.comp_zero]
      exact zero_mem _
    | add g g' _ _ ih ih' =>
      rw [Hom₂.comp_add]
      exact add_mem ih ih'
    | smul c g _ ih =>
      rw [Hom₂.comp_smul]
      exact Submodule.smul_mem _ c ih
  | zero =>
    rw [Hom₂.zero_comp]
    exact zero_mem _
  | add f f' _ _ ih ih' =>
    rw [Hom₂.add_comp]
    exact add_mem ih ih'
  | smul c f _ ih =>
    rw [Hom₂.smul_comp]
    exact Submodule.smul_mem _ c ih

/-- A dot between the words `u` and `v` is a diagram from `u ++ s :: v` to itself. -/
theorem halfDot_mem_halfCells (u : List I) (s : I) (v : List I) :
    halfDot k u s v ∈ halfCells k (u ++ s :: v) (u ++ s :: v) := by
  simpa using halfDot_mem_cells (k := k) u s v

/-- A crossing between the words `u` and `v` is a diagram from `u ++ s :: t :: v` to
`u ++ t :: s :: v`. -/
theorem halfCross_mem_halfCells (u : List I) (s t : I) (v : List I) :
    halfCross k u s t v ∈ halfCells k (u ++ s :: t :: v) (u ++ t :: s :: v) := by
  simpa using halfCross_mem_cells (k := k) u s t v

/-- A crossing of the first two strands is a diagram from `s :: t :: v` to `t :: s :: v`. -/
theorem halfCross_nil_mem_halfCells (s t : I) (v : List I) :
    halfCross k [] s t v ∈ halfCells k (s :: t :: v) (t :: s :: v) :=
  halfCross_mem_halfCells [] s t v

/-- The identity of a nonempty word has a straight first strand. -/
theorem one_mem_headArrows (i : I) (x : List I) :
    Hom₂.one (fun _ x y => halfRel k Q x y) () (i :: x) ∈ headArrows Q (i :: x) (i :: x) := by
  have h := mk_headCell_mem (Q := Q) i 0 (one_mem_cells (k := k) () x)
  have e : Hom₂.one (fun _ x y => halfRel k Q x y) () (i :: x) =
      Hom₂.mk _ _ (headCell_mem i 0 (one_mem_cells (k := k) () x)) :=
    Hom₂.mk_congr (by simp)
  rw [e]
  exact h

/-- A dot has a straight first strand. -/
theorem mk_halfDot_mem_headArrows (u : List I) (s : I) (v : List I) :
    Hom₂.mk (fun _ x y => halfRel k Q x y) _ (halfDot_mem_halfCells u s v) ∈
      headArrows Q (u ++ s :: v) (u ++ s :: v) := by
  cases u with
  | nil =>
    have h := mk_headCell_mem (Q := Q) s 1 (one_mem_cells (k := k) () v)
    have e : Hom₂.mk (fun _ x y => halfRel k Q x y) _ (halfDot_mem_halfCells [] s v) =
        Hom₂.mk _ _ (headCell_mem s 1 (one_mem_cells (k := k) () v)) :=
      Hom₂.mk_congr (by simp)
    rw [e]
    exact h
  | cons i u =>
    have h := mk_headCell_mem (Q := Q) i 0 (halfDot_mem_halfCells (k := k) u s v)
    have e : Hom₂.mk (fun _ x y => halfRel k Q x y) _ (halfDot_mem_halfCells (i :: u) s v) =
        Hom₂.mk _ _ (headCell_mem i 0 (halfDot_mem_halfCells (k := k) u s v)) :=
      Hom₂.mk_congr (by simp [halfDot])
    rw [e]
    exact h

/-- A crossing that does not touch the first strand has a straight first strand. -/
theorem mk_halfCross_mem_headArrows (i : I) (u : List I) (s t : I) (v : List I) :
    Hom₂.mk (fun _ x y => halfRel k Q x y) _ (halfCross_mem_halfCells (i :: u) s t v) ∈
      headArrows Q (i :: u ++ s :: t :: v) (i :: u ++ t :: s :: v) := by
  have h := mk_headCell_mem (Q := Q) i 0 (halfCross_mem_halfCells (k := k) u s t v)
  have e : Hom₂.mk (fun _ x y => halfRel k Q x y) _ (halfCross_mem_halfCells (i :: u) s t v) =
      Hom₂.mk _ _ (headCell_mem i 0 (halfCross_mem_halfCells (k := k) u s t v)) :=
    Hom₂.mk_congr (by simp [halfCross])
  rw [e]
  exact h

section Corner

variable {ν : Multiset I}

/-- The idempotents of the words with the letters of `ν` add up to `1`. -/
theorem sum_wordIdem [Fintype (WordOf ν)] : ∑ y : WordOf ν, wordIdem Q ν y.1 = 1 := by
  classical
  have : Fintype (Seq ν) := Fintype.ofFinite _
  rw [← sum_idem Q (ν := ν)]
  exact (Fintype.sum_equiv seqEquivWord _ _ fun i => (wordIdem_ofFn i).symm).symm

/-- The element of `R(ν)` of a dot. -/
theorem homKLR_mk_halfDot {u v : List I} {s : I}
    (hx : ((u ++ s :: v : List I) : Multiset I) = ν) (b : Fin (Multiset.card ν))
    (hb : b.1 = u.length) :
    homKLR Q ν _ _ (Hom₂.mk _ _ (halfDot_mem_halfCells u s v)) = dot Q b (Seq.ofWord _ hx) := by
  rw [homKLR_mk, halfDot, diagKLR_dot hx rfl b hb, wordIdem_of_eq hx, idem_mul_dot]

/-- The element of `R(ν)` of a crossing. -/
theorem homKLR_mk_halfCross {u v : List I} {s t : I}
    (hx : ((u ++ s :: t :: v : List I) : Multiset I) = ν) (a : Fin (Multiset.card ν - 1))
    (ha : a.1 = u.length) :
    homKLR Q ν _ _ (Hom₂.mk _ _ (halfCross_mem_halfCells u s t v)) =
      cross Q a (Seq.ofWord _ hx) := by
  have hx' := coe_swap_mid (u := u) (v := v) (s := s) (t := t) rfl rfl hx
  rw [homKLR_mk, halfCross, diagKLR_cross hx rfl a ha, wordIdem_of_eq hx',
    ← Seq.ofWord_swap hx hx' rfl rfl a ha, idem_mul_cross]

/-- The corners of an element of the subalgebra of `R(ν)` of the strands other than the first
one are the elements of arrows of `B` with a straight first strand. -/
theorem exists_mem_headArrows_homKLR (hν : ν ≠ 0) {h : KLRAlgebra Q ν} (hh : h ∈ headSub Q ν) :
    ∀ (x' z' : List I) (_ : (x' : Multiset I) = ν) (_ : (z' : Multiset I) = ν),
      ∃ f ∈ headArrows Q x' z',
        homKLR Q ν x' z' f = wordIdem Q ν z' * h * wordIdem Q ν x' := by
  classical
  have : Fintype (Seq ν) := Fintype.ofFinite _
  have : Fintype (WordOf ν) := Fintype.ofEquiv _ seqEquivWord
  refine Algebra.adjoin_induction (p := fun h _ => ∀ (x' z' : List I)
    (_ : (x' : Multiset I) = ν) (_ : (z' : Multiset I) = ν), ∃ f ∈ headArrows Q x' z',
      homKLR Q ν x' z' f = wordIdem Q ν z' * h * wordIdem Q ν x') ?_ ?_ ?_ ?_ hh
  · rintro _ ((⟨j, rfl⟩ | ⟨b, rfl⟩) | ⟨a, ha, rfl⟩) x' z' hx hz
    · -- an idempotent
      by_cases hj : j = Seq.ofWord x' hx
      · subst hj
        by_cases hzx : z' = x'
        · subst hzx
          obtain ⟨i, x, rfl⟩ : ∃ i x, z' = i :: x := by
            cases z' with
            | nil => exact absurd hx.symm hν
            | cons i x => exact ⟨i, x, rfl⟩
          refine ⟨_, one_mem_headArrows i x, ?_⟩
          rw [wordIdem_of_eq hx, idem_mul_idem, idem_mul_idem]
          exact (homKLR_mk _).trans (by rw [diagKLR_one, mul_one, wordIdem_of_eq hx])
        · refine ⟨0, zero_mem _, ?_⟩
          rw [map_zero, ← wordIdem_of_eq hx, mul_assoc, wordIdem_mul_self,
            wordIdem_mul_wordIdem_of_ne hzx]
      · refine ⟨0, zero_mem _, ?_⟩
        rw [map_zero, mul_assoc, wordIdem_of_eq hx, idem_mul_idem_of_ne Q hj, mul_zero]
    · -- a dot
      rw [mul_assoc, wordIdem_of_eq hx, dotSum_mul_idem]
      by_cases hzx : z' = x'
      · subst hzx
        have hb : b.1 < z'.length := by rw [← card_of_word hx]; exact b.2
        obtain ⟨u, s, v, rfl, hu⟩ := exists_split_one z' b hb
        refine ⟨_, mk_halfDot_mem_headArrows u s v, ?_⟩
        rw [homKLR_mk_halfDot hx b hu.symm, wordIdem_of_eq hx, idem_mul_dot]
      · refine ⟨0, zero_mem _, ?_⟩
        rw [map_zero, ← idem_mul_dot, ← wordIdem_of_eq hx, ← mul_assoc,
          wordIdem_mul_wordIdem_of_ne hzx, zero_mul]
    · -- a crossing that does not touch the first strand
      have ha1 : 1 ≤ a := ha
      by_cases hlt : a < Multiset.card ν - 1
      · rw [tau_of_lt Q hlt, mul_assoc, wordIdem_of_eq hx, crossSum_mul_idem]
        have hl : a + 1 < x'.length := by rw [← card_of_word hx]; omega
        obtain ⟨u, s, t, v, rfl, hu⟩ := exists_split_two x' a hl
        have hx'' := coe_swap_mid (u := u) (v := v) (s := s) (t := t) rfl rfl hx
        obtain ⟨i, u, rfl⟩ : ∃ i u', u = i :: u' := by
          cases u with
          | nil => exact absurd hu (by simp; omega)
          | cons i u' => exact ⟨i, u', rfl⟩
        by_cases hzx : z' = i :: u ++ t :: s :: v
        · subst hzx
          refine ⟨_, mk_halfCross_mem_headArrows i u s t v, ?_⟩
          rw [homKLR_mk_halfCross hx ⟨a, hlt⟩ hu.symm, wordIdem_of_eq hx'',
            ← Seq.ofWord_swap hx hx'' rfl rfl ⟨a, hlt⟩ hu.symm, idem_mul_cross]
        · refine ⟨0, zero_mem _, ?_⟩
          rw [map_zero, ← idem_mul_cross, Seq.ofWord_swap hx hx'' rfl rfl ⟨a, hlt⟩ hu.symm,
            ← wordIdem_of_eq hx'', ← mul_assoc, wordIdem_mul_wordIdem_of_ne hzx, zero_mul]
      · refine ⟨0, zero_mem _, ?_⟩
        rw [map_zero, tau_of_not_lt Q hlt, mul_zero, zero_mul]
  · -- a scalar
    intro c x' z' hx hz
    by_cases hzx : z' = x'
    · subst hzx
      obtain ⟨i, x, rfl⟩ : ∃ i x, z' = i :: x := by
        cases z' with
        | nil => exact absurd hx.symm hν
        | cons i x => exact ⟨i, x, rfl⟩
      refine ⟨c • Hom₂.one _ () (i :: x), Submodule.smul_mem _ c (one_mem_headArrows i x), ?_⟩
      rw [map_smul, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
        wordIdem_mul_self]
      congr 1
      exact (homKLR_mk _).trans (by rw [diagKLR_one, mul_one])
    · refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
        wordIdem_mul_wordIdem_of_ne hzx, smul_zero]
  · -- a sum
    intro h₁ h₂ _ _ ih₁ ih₂ x' z' hx hz
    obtain ⟨f₁, hf₁, e₁⟩ := ih₁ x' z' hx hz
    obtain ⟨f₂, hf₂, e₂⟩ := ih₂ x' z' hx hz
    exact ⟨f₁ + f₂, add_mem hf₁ hf₂, by rw [map_add, e₁, e₂, mul_add, add_mul]⟩
  · -- a product
    intro h₁ h₂ _ _ ih₁ ih₂ x' z' hx hz
    choose f₁ hf₁ e₁ using fun w : WordOf ν => ih₁ w.1 z' w.2 hz
    choose f₂ hf₂ e₂ using fun w : WordOf ν => ih₂ x' w.1 hx w.2
    refine ⟨∑ w : WordOf ν, Hom₂.comp (f₂ w) (f₁ w),
      Submodule.sum_mem _ fun w _ => comp_mem_headArrows (hf₂ w) (hf₁ w), ?_⟩
    rw [map_sum]
    simp only [homKLR_comp, e₁, e₂]
    have e : h₁ * h₂ = ∑ w : WordOf ν, h₁ * wordIdem Q ν w.1 * (wordIdem Q ν w.1 * h₂) := by
      have h1 : ∀ w : WordOf ν, h₁ * wordIdem Q ν w.1 * (wordIdem Q ν w.1 * h₂) =
          h₁ * wordIdem Q ν w.1 * h₂ := fun w => by
        rw [mul_assoc, ← mul_assoc (wordIdem Q ν w.1), wordIdem_mul_self, mul_assoc]
      simp only [h1]
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_wordIdem, mul_one]
    rw [e, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => by simp only [mul_assoc]

/-- The element of `R(ν)` of a crossing of the first two strands. -/
theorem homKLR_mk_halfCross_nil {v : List I} {s t : I}
    (hx : ((s :: t :: v : List I) : Multiset I) = ν) (a : Fin (Multiset.card ν - 1))
    (ha : a.1 = 0) :
    homKLR Q ν (s :: t :: v) (t :: s :: v) (Hom₂.mk _ _ (halfCross_nil_mem_halfCells s t v)) =
      cross Q a (Seq.ofWord _ hx) :=
  homKLR_mk_halfCross (u := []) hx a ha

end Corner

variable (Q) in
/-- The arrows of `B` from `E_i E_x` to `E_i E_y` in which the first strand crosses the second
one once: the span of the composites `f₂ ; (τ_ii E_w) ; f₁` of two arrows with a straight
first strand and the crossing of the first two strands, both of colour `i`, between them. -/
def headCrossArrows (i : I) (x y : List I) : Submodule k (HalfHom Q (i :: x) (i :: y)) :=
  Submodule.span k {g | ∃ (w : List I) (f₂ : HalfHom Q (i :: x) (i :: i :: w))
    (f₁ : HalfHom Q (i :: i :: w) (i :: y)), f₂ ∈ headArrows Q (i :: x) (i :: i :: w) ∧
      f₁ ∈ headArrows Q (i :: i :: w) (i :: y) ∧
      g = Hom₂.comp (Hom₂.comp f₂ (Hom₂.mk _ _ (halfCross_nil_mem_halfCells i i w))) f₁}

/-- The corner of a product `s τ_0 1_w s'`, with `s`, `s'` in the subalgebra of the strands
other than the first one, is the element of an arrow of `B` in which the first strand crosses
the second one once. -/
theorem exists_mem_headCrossArrows_homKLR {ν : Multiset I} {i : I} {x y : List I}
    (hx : ((i :: x : List I) : Multiset I) = ν) (hy : ((i :: y : List I) : Multiset I) = ν)
    {s s' : KLRAlgebra Q ν} (hs : s ∈ headSub Q ν) (hs' : s' ∈ headSub Q ν)
    (s₀ t₀ : I) (v : List I) (hw : ((s₀ :: t₀ :: v : List I) : Multiset I) = ν)
    (a : Fin (Multiset.card ν - 1)) (ha : a.1 = 0) :
    ∃ g ∈ headCrossArrows Q i x y, homKLR Q ν _ _ g =
      wordIdem Q ν (i :: y) * s * cross Q a (Seq.ofWord _ hw) *
        (wordIdem Q ν (s₀ :: t₀ :: v) * s' * wordIdem Q ν (i :: x)) := by
  have hν : ν ≠ 0 := fun h => List.cons_ne_nil i x ((Multiset.coe_eq_zero _).1 (hx.trans h))
  have hw' : ((t₀ :: s₀ :: v : List I) : Multiset I) = ν :=
    coe_swap_mid (u := []) (v := v) (s := s₀) (t := t₀) rfl rfl hw
  obtain ⟨f₂, hf₂, e₂⟩ := exists_mem_headArrows_homKLR hν hs' (i :: x) (s₀ :: t₀ :: v) hx hw
  obtain ⟨f₁, hf₁, e₁⟩ := exists_mem_headArrows_homKLR hν hs (t₀ :: s₀ :: v) (i :: y) hw' hy
  have ec := homKLR_mk_halfCross_nil (Q := Q) (v := v) (s := s₀) (t := t₀) hw a ha
  have e : homKLR Q ν _ _ (Hom₂.comp (Hom₂.comp f₂
      (Hom₂.mk _ _ (halfCross_nil_mem_halfCells s₀ t₀ v))) f₁) =
      wordIdem Q ν (i :: y) * s * cross Q a (Seq.ofWord _ hw) *
        (wordIdem Q ν (s₀ :: t₀ :: v) * s' * wordIdem Q ν (i :: x)) := by
    rw [homKLR_comp, homKLR_comp, e₁, e₂, ec, ← mul_assoc, mul_assoc (wordIdem Q ν (i :: y) * s),
      wordIdem_of_eq hw', ← Seq.ofWord_swap hw hw' (u := []) rfl rfl a ha, idem_mul_cross]
  by_cases h1 : s₀ = i
  · by_cases h2 : t₀ = i
    · subst h1 h2
      exact ⟨_, Submodule.subset_span ⟨v, f₂, f₁, hf₂, hf₁, rfl⟩, e⟩
    · refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero, ← e, eq_zero_of_mem_headArrows_of_ne h2 hf₁, Hom₂.comp_zero, map_zero]
  · refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero, ← e, eq_zero_of_mem_headArrows_of_ne (Ne.symm h1) hf₂, Hom₂.zero_comp,
      Hom₂.zero_comp, map_zero]

/-- For a matrix `Q` with `Q j i (u, v) = Q i j (v, u)`, every arrow of `B` from `E_i E_x` to
`E_i E_y` is the sum of an arrow with a straight first strand and of an arrow in which the
first strand crosses the second one once. -/
theorem mem_headArrows_sup (hQ : ∀ i j, Q j i = MvPolynomial.rename (Equiv.swap 0 1) (Q i j))
    (i : I) (x y : List I) (f : HalfHom Q (i :: x) (i :: y)) :
    f ∈ headArrows Q (i :: x) (i :: y) ⊔ headCrossArrows Q i x y := by
  classical
  by_cases hy : ((i :: y : List I) : Multiset I) = ((i :: x : List I) : Multiset I)
  · set ν : Multiset I := ((i :: x : List I) : Multiset I) with hν'
    have hx : ((i :: x : List I) : Multiset I) = ν := rfl
    have hν : ν ≠ 0 := fun h => List.cons_ne_nil i x ((Multiset.coe_eq_zero _).1 h)
    have : Fintype (Seq ν) := Fintype.ofFinite _
    have : Fintype (WordOf ν) := Fintype.ofEquiv _ seqEquivWord
    have key : ∀ r : KLRAlgebra Q ν,
        ∃ g ∈ headArrows Q (i :: x) (i :: y) ⊔ headCrossArrows Q i x y,
          homKLR Q ν _ _ g = wordIdem Q ν (i :: y) * r * wordIdem Q ν (i :: x) := by
      intro r
      obtain ⟨h, hh, t, ht, rfl⟩ := Submodule.mem_sup.1 (mem_headSub_sup Q hQ r)
      obtain ⟨g₁, hg₁, e₁⟩ := exists_mem_headArrows_homKLR hν hh (i :: x) (i :: y) hx hy
      have h2 : ∃ g ∈ headCrossArrows Q i x y,
          homKLR Q ν _ _ g = wordIdem Q ν (i :: y) * t * wordIdem Q ν (i :: x) := by
        induction ht using Submodule.span_induction with
        | mem t ht =>
          obtain ⟨s, hs, s', hs', rfl⟩ := ht
          by_cases hlt : 0 < Multiset.card ν - 1
          · have hterm : ∀ w : WordOf ν, ∃ g ∈ headCrossArrows Q i x y, homKLR Q ν _ _ g =
                wordIdem Q ν (i :: y) * s * (crossSum Q ⟨0, hlt⟩ * wordIdem Q ν w.1) *
                  (wordIdem Q ν w.1 * s' * wordIdem Q ν (i :: x)) := by
              rintro ⟨w1, hw2⟩
              have hl : 0 + 1 < w1.length := by rw [← card_of_word hw2]; omega
              obtain ⟨u, s₀, t₀, v, rfl, hu⟩ := exists_split_two w1 0 hl
              obtain rfl : u = [] := List.length_eq_zero_iff.1 hu
              simp only [List.nil_append] at hw2 ⊢
              obtain ⟨g, hg, e⟩ := exists_mem_headCrossArrows_homKLR hx hy hs hs' s₀ t₀ v hw2
                ⟨0, hlt⟩ rfl
              refine ⟨g, hg, ?_⟩
              rw [e, ← crossSum_mul_idem, ← wordIdem_of_eq hw2]
            choose g hg e using hterm
            refine ⟨∑ w : WordOf ν, g w, Submodule.sum_mem _ fun w _ => hg w, ?_⟩
            rw [map_sum]
            simp only [e]
            have e' : s * tau Q ν 0 * s' = ∑ w : WordOf ν,
                s * (crossSum Q ⟨0, hlt⟩ * wordIdem Q ν w.1) * (wordIdem Q ν w.1 * s') := by
              have h1 : ∀ w : WordOf ν,
                  s * (crossSum Q ⟨0, hlt⟩ * wordIdem Q ν w.1) * (wordIdem Q ν w.1 * s') =
                    s * crossSum Q ⟨0, hlt⟩ * wordIdem Q ν w.1 * s' := fun w => by
                rw [mul_assoc s, mul_assoc s, mul_assoc (crossSum Q ⟨0, hlt⟩),
                  ← mul_assoc (wordIdem Q ν w.1), wordIdem_mul_self]
                simp only [mul_assoc]
              simp only [h1]
              rw [← Finset.sum_mul, ← Finset.mul_sum, sum_wordIdem, mul_one, tau_of_lt Q hlt]
            rw [e', Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun w _ => by simp only [mul_assoc]
          · refine ⟨0, zero_mem _, ?_⟩
            rw [map_zero, tau_of_not_lt Q hlt, mul_zero, zero_mul, mul_zero, zero_mul]
        | zero => exact ⟨0, zero_mem _, by rw [map_zero, mul_zero, zero_mul]⟩
        | add t t' _ _ ih ih' =>
          obtain ⟨g, hg, e⟩ := ih
          obtain ⟨g', hg', e'⟩ := ih'
          exact ⟨g + g', add_mem hg hg', by rw [map_add, e, e', mul_add, add_mul]⟩
        | smul c t _ ih =>
          obtain ⟨g, hg, e⟩ := ih
          exact ⟨c • g, Submodule.smul_mem _ c hg, by
            rw [map_smul, e, mul_smul_comm, smul_mul_assoc]⟩
      obtain ⟨g₂, hg₂, e₂⟩ := h2
      exact ⟨g₁ + g₂, add_mem (Submodule.mem_sup_left hg₁) (Submodule.mem_sup_right hg₂), by
        rw [map_add, e₁, e₂, mul_add, add_mul]⟩
    obtain ⟨g, hg, e⟩ := key (homKLR Q ν _ _ f)
    rw [wordIdem_mul_homKLR, homKLR_mul_wordIdem] at e
    rw [← homKLR_injective hx hy e]
    exact hg
  · rw [halfHom_eq_zero_of_ne hy f]
    exact zero_mem _

end KacMoody
