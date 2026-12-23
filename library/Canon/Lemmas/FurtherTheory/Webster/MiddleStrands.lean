import Canon.Lemmas.FurtherTheory.Webster.DotMonomials
import Canon.Lemmas.KLR.StendhalBlock
import Canon.Lemmas.KLR.TensorProductFlip

/-!
# Strands of one colour between two red strands

Let all black strands have one colour and let there be two red strands. The diagrams of the triple
`t` with all black strands between the red ones that stay in this triple are those of the nilHecke
ring.

## Main definitions

* `FurtherTheory.Webster.middleHom`: the diagrams between the red strands.
-/

universe u v

namespace FurtherTheory.Webster

open KLR
open KLRAlgebra (Seq lo hi)

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {lam : Fin 2 → I → ℕ} {N : Multiset I} {i : I} (hN : ∀ x ∈ N, x = i) {t : StendhalTriple lam N}
  (h0 : (t.kappa 0 : ℕ) = 0) (h1 : (t.kappa 1 : ℕ) = Multiset.card N)

include hN

/-- With one colour an exchange of strands does not change a triple. -/
theorem swap_eq_of_forall_eq (s : StendhalTriple lam N) (a : Fin (Multiset.card N - 1)) :
    s.swap a = s :=
  StendhalTriple.swap_eq_self ((hN _ (s.seq.mem _)).trans (hN _ (s.seq.mem _)).symm)

/-- With one colour there is one sequence of labels. -/
theorem seq_eq_of_forall_eq (s s' : Seq N) : s = s' :=
  Subtype.ext (funext fun a => (hN _ (s.mem a)).trans (hN _ (s'.mem a)).symm)

include h0 h1

/-- All strands between the red ones form a block. -/
theorem isBlock_middle : StendhalAlgebra.IsBlock lam N {t} 0 := by
  have hp : 0 + Multiset.card N ≤ Multiset.card N := (zero_add _).le
  refine ⟨hp, fun s hs a m => ?_, fun s hs a => ?_, fun s _ => ?_⟩
  · obtain rfl := Finset.mem_singleton.1 hs
    have := a.isLt
    fin_cases m
    · show (s.kappa 0 : ℕ) ≠ 0 + a + 1
      omega
    · show (s.kappa 1 : ℕ) ≠ 0 + a + 1
      omega
  · rw [swap_eq_of_forall_eq hN]
    exact hs
  · have e : ∀ a, StendhalAlgebra.blockPos 0 hp a = a := fun a => Fin.ext (zero_add _)
    simp only [e]
    exact s.seq.2

/-- This block is in the one triple. -/
theorem blockTriples_middle (s : Seq N) :
    StendhalAlgebra.blockTriples {t} 0 (isBlock_middle hN h0 h1).le s = {t} := by
  ext u
  rw [StendhalAlgebra.mem_blockTriples, and_iff_left_iff_imp]
  exact fun _ a => (hN _ (u.seq.mem _)).trans (hN _ (s.mem a)).symm

/-- The diagrams of the nilHecke ring between the red strands. -/
noncomputable def middleHom : KLRAlgebra Q N →ₙₐ[k] StendhalAlgebra Q lam N :=
  StendhalAlgebra.blockHom Q (isBlock_middle hN h0 h1)

/-- The straight diagram. -/
theorem middleHom_one : middleHom Q hN h0 h1 1 = StendhalAlgebra.idem Q lam t :=
  (StendhalAlgebra.blockHom_one Q _).trans (Finset.sum_singleton _ _)

omit hN in
/-- The strands between the red ones are neighbours. -/
theorem adjacent_middle (a : Fin (Multiset.card N - 1)) : t.Adjacent a := fun m => by
  have := a.isLt
  fin_cases m
  · show (t.kappa 0 : ℕ) ≠ a + 1
    omega
  · show (t.kappa 1 : ℕ) ≠ a + 1
    omega

/-- A dot. -/
theorem middleHom_dotSum (a : Fin (Multiset.card N)) :
    middleHom Q hN h0 h1 (KLRAlgebra.dotSum Q a) = StendhalAlgebra.dot Q lam a t := by
  have : Subsingleton (Seq N) := ⟨seq_eq_of_forall_eq hN⟩
  rw [KLRAlgebra.dotSum, Fintype.sum_subsingleton _ t.seq]
  refine (StendhalAlgebra.blockHom_dot Q _ a t.seq).trans ?_
  rw [blockTriples_middle hN h0 h1, Finset.sum_singleton]
  exact congrArg (StendhalAlgebra.dot Q lam · t) (Fin.ext (zero_add _))

/-- A crossing. -/
theorem middleHom_crossSum (a : Fin (Multiset.card N - 1)) :
    middleHom Q hN h0 h1 (KLRAlgebra.crossSum Q a) =
      StendhalAlgebra.cross Q lam a t (adjacent_middle h0 h1 a) := by
  have : Subsingleton (Seq N) := ⟨seq_eq_of_forall_eq hN⟩
  rw [KLRAlgebra.crossSum, Fintype.sum_subsingleton _ t.seq]
  let f : StendhalTriple lam N → StendhalAlgebra Q lam N := fun s =>
    StendhalAlgebra.crossSum Q _ a * StendhalAlgebra.idem Q _ s
  have e : StendhalAlgebra.blockPair 0 (isBlock_middle hN h0 h1).le a = a := Fin.ext (zero_add _)
  refine (StendhalAlgebra.blockHom_cross Q _ a t.seq).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) ((Finset.sum_attach _ f).trans ?_)
  · rw [← StendhalAlgebra.crossSum_mul_idem, e]
  · rw [blockTriples_middle hN h0 h1, Finset.sum_singleton]
    exact StendhalAlgebra.crossSum_mul_idem Q _ _

/-- Diagrams between the red strands are reflected like those of the nilHecke ring. -/
theorem flip_middleHom (x : KLRAlgebra Q N) : StendhalAlgebra.flip Q lam (middleHom Q hN h0 h1 x) =
    middleHom Q hN h0 h1 (KLRAlgebra.psi Q N x) := by
  have h : ∀ s, KLRAlgebra.idem Q s = 1 := KLRAlgebra.idem_eq_one_of_forall_eq Q
    fun x hx y hy => (hN x hx).trans (hN y hy).symm
  let S : Subalgebra k (KLRAlgebra Q N) :=
    { carrier := {x | StendhalAlgebra.flip Q lam (middleHom Q hN h0 h1 x) =
        middleHom Q hN h0 h1 (KLRAlgebra.psi Q N x)}
      mul_mem' := fun {x y} hx hy => by
        show StendhalAlgebra.flip Q lam (middleHom Q hN h0 h1 (x * y)) = _
        rw [map_mul, StendhalAlgebra.flip_mul, hx, hy, ← map_mul, KLRAlgebra.psi_mul]
      add_mem' := fun {x y} hx hy => by
        show StendhalAlgebra.flip Q lam (middleHom Q hN h0 h1 (x + y)) = _
        rw [map_add, map_add, hx, hy, ← map_add, ← map_add]
      algebraMap_mem' := fun r => by
        show StendhalAlgebra.flip Q lam (middleHom Q hN h0 h1 (algebraMap k _ r)) = _
        rw [KLRAlgebra.psi_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
          middleHom_one, StendhalAlgebra.flip_idem] }
  refine KLRAlgebra.mem_of_generators Q S (fun s => ?_) (fun a s => ?_) (fun a s => ?_) x
  · rw [h]
    exact S.one_mem
  · show StendhalAlgebra.flip Q lam (middleHom Q hN h0 h1 _) = middleHom Q hN h0 h1 _
    rw [KLRAlgebra.psi_dot, ← KLRAlgebra.dotSum_mul_idem, h, mul_one, middleHom_dotSum,
      StendhalAlgebra.flip_dot]
  · show StendhalAlgebra.flip Q lam (middleHom Q hN h0 h1 _) = middleHom Q hN h0 h1 _
    rw [← KLRAlgebra.crossSum_mul_idem, h, mul_one, KLRAlgebra.psi_crossSum, middleHom_crossSum,
      StendhalAlgebra.flip_cross]
    exact StendhalAlgebra.cross_cast Q lam (swap_eq_of_forall_eq hN t a) _

omit hN h0 h1 in
variable (t) in
/-- The diagrams from `t` in which strands cross the right red strand, one after the other. -/
inductive IsSlide : StendhalTriple lam N → StendhalAlgebra Q lam N → Prop
  | refl : IsSlide t (StendhalAlgebra.idem Q lam t)
  | down {s u : StendhalTriple lam N} {D : StendhalAlgebra Q lam N} (h : s.Step 1 u)
    (hD : IsSlide u D) : IsSlide s (StendhalAlgebra.down Q lam h * D)

omit hN h1 in
/-- A strand that has crossed the right red strand stays on the right of the left one. -/
theorem IsSlide.kappa_zero {s : StendhalTriple lam N} {D : StendhalAlgebra Q lam N}
    (hD : IsSlide Q t s D) : (s.kappa 0 : ℕ) = 0 := by
  induction hD with
  | refl => exact h0
  | down h _ ih => rw [← h.kappa_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), ih]

omit hN h0 h1 in
/-- The triple at the top. -/
theorem IsSlide.idem_mul {s : StendhalTriple lam N} {D : StendhalAlgebra Q lam N}
    (hD : IsSlide Q t s D) : StendhalAlgebra.idem Q lam s * D = D := by
  cases hD with
  | refl => exact StendhalAlgebra.idem_mul_idem Q lam t
  | down h _ => rw [← mul_assoc, StendhalAlgebra.idem_mul_down]

/-- A dot slides to the bottom. -/
theorem IsSlide.dot_mul {s : StendhalTriple lam N} {D : StendhalAlgebra Q lam N}
    (hD : IsSlide Q t s D) (a : Fin (Multiset.card N)) :
    StendhalAlgebra.dot Q lam a s * D = D * middleHom Q hN h0 h1 (KLRAlgebra.dotSum Q a) := by
  induction hD with
  | refl => rw [middleHom_dotSum, StendhalAlgebra.dot_mul_idem, StendhalAlgebra.idem_mul_dot]
  | down h _ ih => rw [← mul_assoc, ← StendhalAlgebra.down_mul_dot, mul_assoc, ih, mul_assoc]

/-- A crossing slides to the bottom. -/
theorem IsSlide.cross_mul_aux {s : StendhalTriple lam N} {D : StendhalAlgebra Q lam N}
    (hD : IsSlide Q t s D) (a : Fin (Multiset.card N - 1)) :
    (∀ hs : s.Adjacent a, StendhalAlgebra.cross Q lam a s hs * D =
        D * middleHom Q hN h0 h1 (KLRAlgebra.crossSum Q a)) ∧
      ∀ (r : StendhalTriple lam N) (h : r.Step 1 s) (hr : r.Adjacent a), h.strand = lo a →
        StendhalAlgebra.cross Q lam a r hr * (StendhalAlgebra.down Q lam h * D) =
          StendhalAlgebra.down Q lam h * D * middleHom Q hN h0 h1 (KLRAlgebra.crossSum Q a) := by
  have hsw := swap_eq_of_forall_eq (lam := lam) hN
  induction hD with
  | refl =>
    refine ⟨fun hs => ?_, fun r h hr ha => ?_⟩
    · rw [middleHom_crossSum, StendhalAlgebra.cross_mul_idem]
      have h2 := StendhalAlgebra.idem_mul_cross Q lam a t hs
      rw [hsw] at h2
      exact h2.symm
    · have h2 := h.kappa_eq
      have h3 := congrArg Fin.val ha
      have h4 := a.isLt
      rw [StendhalTriple.Step.strand_val] at h3
      change (r.kappa 1 : ℕ) = a at h3
      omega
  | @down s u D h hD ih =>
    have hs0 := (hD.down h).kappa_zero Q h0
    have hu0 := hD.kappa_zero Q h0
    refine ⟨fun hs => ?_, fun r h' hr ha => ?_⟩
    · by_cases hu : u.Adjacent a
      · rw [← mul_assoc, StendhalAlgebra.cross_mul_down Q lam a h hs hu,
          StendhalAlgebra.down_cast Q lam (hsw _ _) (hsw _ _), mul_assoc, ih.1, mul_assoc]
      · refine ih.2 s h hs (Fin.ext ?_)
        simp only [StendhalTriple.Adjacent, not_forall, not_not] at hu
        obtain ⟨m, hm⟩ := hu
        have h2 := h.kappa_eq
        rw [StendhalTriple.Step.strand_val]
        fin_cases m
        · change (u.kappa 0 : ℕ) = a + 1 at hm
          omega
        · change (u.kappa 1 : ℕ) = a + 1 at hm
          show (s.kappa 1 : ℕ) = a
          omega
    · have hu : u.Adjacent a := fun m => by
        have h2 := h.kappa_eq
        have h3 := h'.kappa_eq
        have h4 := congrArg Fin.val ha
        rw [StendhalTriple.Step.strand_val] at h4
        change (r.kappa 1 : ℕ) = a at h4
        fin_cases m
        · show (u.kappa 0 : ℕ) ≠ a + 1
          omega
        · show (u.kappa 1 : ℕ) ≠ a + 1
          omega
      have h2 := StendhalAlgebra.down_mul_down_mul_cross Q lam a h' h hr hu ha
      rw [StendhalAlgebra.down_cast Q lam (hsw _ _) (hsw _ _) (h'.swap a),
        StendhalAlgebra.down_cast Q lam (hsw _ _) (hsw _ _) (h.swap a)] at h2
      rw [← mul_assoc, ← mul_assoc, ← h2, mul_assoc, ih.1]
      simp only [mul_assoc]

/-- The triple at the bottom. -/
theorem IsSlide.mul_middleHom_one {s : StendhalTriple lam N} {D : StendhalAlgebra Q lam N}
    (hD : IsSlide Q t s D) : D * middleHom Q hN h0 h1 1 = D := by
  rw [middleHom_one]
  induction hD with
  | refl => exact StendhalAlgebra.idem_mul_idem Q lam t
  | down h _ ih => rw [mul_assoc, ih]

/-- Dots slide to the bottom. -/
theorem IsSlide.dot_pow_mul {s : StendhalTriple lam N} {D : StendhalAlgebra Q lam N}
    (hD : IsSlide Q t s D) (a : Fin (Multiset.card N)) (m : ℕ) :
    StendhalAlgebra.dot Q lam a s ^ m * D =
      D * middleHom Q hN h0 h1 (KLRAlgebra.dotSum Q a ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_mul, hD.mul_middleHom_one]
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, hD.dot_mul Q hN h0 h1, mul_assoc, ← map_mul,
      ← pow_succ']

omit hN h0 h1 in
/-- A strand on the left of both red strands is violated. -/
theorem isViolated_of_kappa_zero_ne {s : StendhalTriple lam N} (hs : (s.kappa 0 : ℕ) ≠ 0) :
    s.IsViolated := by
  have h2 := (s.kappa 0).isLt
  have h3 : (s.kappa 0 : ℕ) ≤ s.kappa 1 := s.kappa.monotone (show (0 : Fin 2) ≤ 1 by decide)
  refine ⟨⟨0, by omega⟩, fun m => ?_⟩
  fin_cases m
  · show 0 < (s.kappa 0 : ℕ)
    omega
  · show 0 < (s.kappa 1 : ℕ)
    omega

/-- The combinations of the diagrams that slide to the triples with a given property. -/
noncomputable def slideSpan (p : StendhalTriple lam N → Prop) :
    Submodule k (TensorProductAlgebra Q lam N) :=
  Submodule.span k {z | ∃ s D, IsSlide Q t s D ∧ p s ∧
    ∃ y, z = TensorProductAlgebra.mk Q lam (D * middleHom Q hN h0 h1 y)}

/-- These combinations form a left ideal, if a strand that crosses back gives nothing new. -/
theorem mul_mem_slideSpan {p : StendhalTriple lam N → Prop}
    (hp : ∀ s u, StendhalTriple.Step s 1 u → p u → p s)
    (hp' : ∀ s u D y (h : StendhalTriple.Step s 1 u), IsSlide Q t u D → p s →
      p u ∨ TensorProductAlgebra.mk Q lam (D * middleHom Q hN h0 h1
        (KLRAlgebra.dotSum Q h.strand ^ lam 1 i * y)) = 0)
    (a : TensorProductAlgebra Q lam N) {z : TensorProductAlgebra Q lam N}
    (hz : z ∈ slideSpan Q hN h0 h1 p) : a * z ∈ slideSpan Q hN h0 h1 p := by
  let S : Subalgebra k (StendhalAlgebra Q lam N) :=
    { carrier := {a | ∀ z ∈ slideSpan Q hN h0 h1 p, TensorProductAlgebra.mk Q lam a * z ∈
        slideSpan Q hN h0 h1 p}
      mul_mem' := fun ha hb z hz => by
        rw [map_mul, mul_assoc]
        exact ha _ (hb z hz)
      add_mem' := fun ha hb z hz => by
        rw [map_add, add_mul]
        exact Submodule.add_mem _ (ha z hz) (hb z hz)
      algebraMap_mem' := fun r z hz => by
        rw [AlgHom.commutes, ← Algebra.smul_def]
        exact Submodule.smul_mem _ r hz }
  have key : ∀ g : StendhalAlgebra Q lam N, (∀ s D y, IsSlide Q t s D → p s →
      TensorProductAlgebra.mk Q lam (g * D * middleHom Q hN h0 h1 y) ∈ slideSpan Q hN h0 h1 p) →
        g ∈ S := by
    intro g hg z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨s, D, hD, hs, y, rfl⟩ := hz
      rw [← map_mul, ← mul_assoc]
      exact hg s D y hD hs
    | zero =>
      rw [mul_zero]
      exact Submodule.zero_mem _
    | add z z' _ _ hz hz' =>
      rw [mul_add]
      exact Submodule.add_mem _ hz hz'
    | smul r z _ hz =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r hz
  have hzero : ∀ (g : StendhalAlgebra Q lam N) (s u : StendhalTriple lam N)
      (D y : StendhalAlgebra Q lam N), g * StendhalAlgebra.idem Q lam u = g → u ≠ s →
      IsSlide Q t s D → TensorProductAlgebra.mk Q lam (g * D * y) ∈ slideSpan Q hN h0 h1 p := by
    intro g s u D y hg hu hD
    rw [← hD.idem_mul, ← hg, ← mul_assoc, mul_assoc g, StendhalAlgebra.idem_mul_idem_of_ne Q lam hu,
      mul_zero, zero_mul, zero_mul, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨a, rfl⟩ := TensorProductAlgebra.mk_surjective Q lam a
  refine StendhalAlgebra.mem_of_generators Q lam S (fun u => key _ fun s D y hD hs => ?_)
    (fun a u => key _ fun s D y hD hs => ?_) (fun a u h => key _ fun s D y hD hs => ?_)
    (fun m u v h => key _ fun s D y hD hs => ?_) (fun m u v h => key _ fun s D y hD hs => ?_) a z hz
  · by_cases hu : u = s
    · subst hu
      rw [hD.idem_mul]
      exact Submodule.subset_span ⟨u, D, hD, hs, y, rfl⟩
    · exact hzero _ s u D _ (StendhalAlgebra.idem_mul_idem Q lam u) hu hD
  · by_cases hu : u = s
    · subst hu
      rw [hD.dot_mul Q hN h0 h1, mul_assoc, ← map_mul]
      exact Submodule.subset_span ⟨u, D, hD, hs, _, rfl⟩
    · exact hzero _ s u D _ (StendhalAlgebra.dot_mul_idem Q lam a u) hu hD
  · by_cases hu : u = s
    · subst hu
      rw [(hD.cross_mul_aux Q hN h0 h1 a).1 h, mul_assoc, ← map_mul]
      exact Submodule.subset_span ⟨u, D, hD, hs, _, rfl⟩
    · exact hzero _ s u D _ (StendhalAlgebra.cross_mul_idem Q lam a u h) hu hD
  · by_cases hu : u = s
    · subst hu
      obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      · have hv : v.IsViolated := isViolated_of_kappa_zero_ne (by rw [h.kappa_eq]; omega)
        rw [← StendhalAlgebra.idem_mul_up Q lam h, map_mul, map_mul, map_mul,
          TensorProductAlgebra.mk_idem, TensorProductAlgebra.idem_eq_zero_of_isViolated Q lam hv,
          zero_mul, zero_mul, zero_mul]
        exact Submodule.zero_mem _
      · cases hD with
        | refl =>
          have h2 := h.kappa_eq
          have h3 := (v.kappa 1).isLt
          omega
        | @down _ v' D h' hD =>
          obtain rfl := h.unique h'
          have h2 : StendhalAlgebra.up Q lam h * (StendhalAlgebra.down Q lam h' * D) *
              middleHom Q hN h0 h1 y =
                D * middleHom Q hN h0 h1 (KLRAlgebra.dotSum Q h.strand ^ lam 1 i * y) := by
            rw [← mul_assoc, StendhalAlgebra.up_mul_down Q lam h, mul_assoc _ _ D, hD.idem_mul,
              hN _ (u.seq.mem _), hD.dot_pow_mul Q hN h0 h1, map_mul, mul_assoc]
          rw [h2]
          rcases hp' u v D y h hD hs with hv | hv
          · exact Submodule.subset_span ⟨v, D, hD, hv, _, rfl⟩
          · rw [hv]
            exact Submodule.zero_mem _
    · exact hzero _ s u D _ (StendhalAlgebra.up_mul_idem Q lam h) hu hD
  · by_cases hu : v = s
    · subst hu
      obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      · have h2 := h.kappa_eq
        have h3 := hD.kappa_zero Q h0
        omega
      · exact Submodule.subset_span ⟨u, _, hD.down h, hp u v h hs, y, rfl⟩
    · exact hzero _ s v D _ (StendhalAlgebra.down_mul_idem Q lam h) hu hD

/-- The first strand next to the left red strand carries fewer dots than the weight. -/
theorem mk_middleHom_dotAt_pow_eq_zero {m : ℕ} (hm : lam 0 i ≤ m) (hpos : 0 < Multiset.card N) :
    TensorProductAlgebra.mk Q lam (middleHom Q hN h0 h1 (KLRAlgebra.dotAt Q N 0 ^ m)) = 0 := by
  obtain ⟨u, hu⟩ := t.exists_step 0 (by omega) fun m hm => by
    obtain rfl : m = 1 := by omega
    rw [Fin.lt_def]
    omega
  have h2 := TensorProductAlgebra.mk_dot_pow_mul_idem_eq_zero Q lam hu
    (isViolated_of_kappa_zero_ne (by rw [hu.kappa_eq]; omega))
  have h3 := (IsSlide.refl (Q := Q) (t := t)).dot_pow_mul Q hN h0 h1 hu.strand (lam 0 i)
  rw [← middleHom_one Q hN h0 h1, ← map_mul, one_mul, middleHom_one] at h3
  have h4 : hu.strand = ⟨0, hpos⟩ := Fin.ext h0
  rw [hN _ (t.seq.mem _), h3, h4] at h2
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [KLRAlgebra.dotAt_of_lt Q hpos, pow_add, map_mul, map_mul, h2, zero_mul]

/-- The straight diagram slides nowhere. -/
theorem idem_mem_slideSpan : TensorProductAlgebra.idem Q lam t ∈
    slideSpan Q hN h0 h1 fun _ => True :=
  Submodule.subset_span ⟨t, _, IsSlide.refl, trivial, 1, by
    rw [middleHom_one, StendhalAlgebra.idem_mul_idem]; rfl⟩

/-- **The diagrams from `t` to itself are those of the nilHecke ring.** -/
theorem exists_idem_mul_mul_idem_eq (a : TensorProductAlgebra Q lam N) :
    ∃ y, TensorProductAlgebra.idem Q lam t * a * TensorProductAlgebra.idem Q lam t =
      TensorProductAlgebra.mk Q lam (middleHom Q hN h0 h1 y) := by
  have h2 := mul_mem_slideSpan Q hN h0 h1 (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ =>
    Or.inl trivial) a (idem_mem_slideSpan Q hN h0 h1)
  rw [mul_assoc]
  generalize a * TensorProductAlgebra.idem Q lam t = z at h2 ⊢
  induction h2 using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s, D, hD, -, y, rfl⟩ := hz
    by_cases hs : t = s
    · subst hs
      cases hD with
      | refl => exact ⟨y, by
          rw [← middleHom_one Q hN h0 h1, ← map_mul, one_mul, ← TensorProductAlgebra.mk_idem,
            ← map_mul, ← middleHom_one Q hN h0 h1, ← map_mul, one_mul]⟩
      | @down _ u D h _ =>
        have h3 := h.kappa_eq
        have h4 := (u.kappa 1).isLt
        omega
    · exact ⟨0, by
        rw [← hD.idem_mul, ← TensorProductAlgebra.mk_idem, ← map_mul, ← mul_assoc, ← mul_assoc,
          StendhalAlgebra.idem_mul_idem_of_ne Q lam hs, zero_mul, zero_mul, map_zero, map_zero,
          map_zero]⟩
  | zero => exact ⟨0, by simp⟩
  | add z z' _ _ hz hz' =>
    obtain ⟨y, hy⟩ := hz
    obtain ⟨y', hy'⟩ := hz'
    exact ⟨y + y', by rw [mul_add, hy, hy', map_add, map_add]⟩
  | smul r z _ hz =>
    obtain ⟨y, hy⟩ := hz
    exact ⟨r • y, by rw [mul_smul_comm, hy, map_smul, map_smul]⟩

/-- **No diagram from `t` to itself leaves the place between the red strands**, if the weight of the
right red strand is at least the number of strands, and that of the left one at most. -/
theorem idem_mul_mul_idem_mul_mul_idem_eq_zero (hl0 : lam 0 i ≤ Multiset.card N)
    (hl1 : Multiset.card N ≤ lam 1 i) {s : StendhalTriple lam N}
    (hs : (s.kappa 1 : ℕ) < Multiset.card N) (a b : TensorProductAlgebra Q lam N) :
    TensorProductAlgebra.idem Q lam t * a * TensorProductAlgebra.idem Q lam s * b *
      TensorProductAlgebra.idem Q lam t = 0 := by
  have hst : s ≠ t := fun h => by rw [h] at hs; omega
  have hall : ∀ x ∈ N, ∀ y ∈ N, x = y := fun x hx y hy => (hN x hx).trans (hN y hy).symm
  let f : KLRAlgebra Q N →ₙₐ[k] TensorProductAlgebra Q lam N :=
    (TensorProductAlgebra.mk Q lam).toNonUnitalAlgHom.comp (middleHom Q hN h0 h1)
  have hzero : ∀ b : Fin (Multiset.card N), TensorProductAlgebra.mk Q lam (middleHom Q hN h0 h1
      (KLRAlgebra.dotSum Q b ^ lam 1 i)) = 0 := fun b => by
    rw [← KLRAlgebra.dotAt_val]
    exact map_dot_pow_eq_zero (KLRAlgebra.isNilHecke Q hall)
      (f : KLRAlgebra Q N →ₙ+* TensorProductAlgebra Q lam N)
      (mk_middleHom_dotAt_pow_eq_zero Q hN h0 h1 (hl0.trans hl1) (by omega)) b.isLt
  have h2 : TensorProductAlgebra.idem Q lam s * (b * TensorProductAlgebra.idem Q lam t) ∈
      slideSpan Q hN h0 h1 (· ≠ t) := by
    have h3 := mul_mem_slideSpan Q hN h0 h1 (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ =>
      Or.inl trivial) b (idem_mem_slideSpan Q hN h0 h1)
    generalize b * TensorProductAlgebra.idem Q lam t = z at h3 ⊢
    induction h3 using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u, D, hD, -, y, rfl⟩ := hz
      rw [← TensorProductAlgebra.mk_idem, ← map_mul, ← mul_assoc]
      by_cases hu : s = u
      · subst hu
        rw [hD.idem_mul]
        exact Submodule.subset_span ⟨s, D, hD, hst, y, rfl⟩
      · rw [← hD.idem_mul, ← mul_assoc, StendhalAlgebra.idem_mul_idem_of_ne Q lam hu, zero_mul,
          zero_mul, map_zero]
        exact Submodule.zero_mem _
    | zero =>
      rw [mul_zero]
      exact Submodule.zero_mem _
    | add z z' _ _ hz hz' =>
      rw [mul_add]
      exact Submodule.add_mem _ hz hz'
    | smul r z _ hz =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r hz
  have h3 := mul_mem_slideSpan Q hN h0 h1 (p := (· ≠ t)) (fun s u h _ e => by
      have h4 := h.kappa_eq
      have h5 := (u.kappa 1).isLt
      rw [e] at h4
      omega) (fun s u D y h hD _ => or_iff_not_imp_left.2 fun hu => by
      rw [map_mul (middleHom Q hN h0 h1), map_mul, map_mul, hzero, zero_mul, mul_zero]) a h2
  have h4 : TensorProductAlgebra.idem Q lam t * a * TensorProductAlgebra.idem Q lam s * b *
      TensorProductAlgebra.idem Q lam t = TensorProductAlgebra.idem Q lam t *
        (a * (TensorProductAlgebra.idem Q lam s * (b * TensorProductAlgebra.idem Q lam t))) := by
    simp only [mul_assoc]
  rw [h4]
  generalize a * (TensorProductAlgebra.idem Q lam s * (b * TensorProductAlgebra.idem Q lam t)) = z
    at h3 ⊢
  induction h3 using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u, D, hD, hu, y, rfl⟩ := hz
    rw [← hD.idem_mul, ← TensorProductAlgebra.mk_idem, ← map_mul, ← mul_assoc, ← mul_assoc,
      StendhalAlgebra.idem_mul_idem_of_ne Q lam (Ne.symm hu), zero_mul, zero_mul, map_zero]
  | zero => exact mul_zero _
  | add z z' _ _ hz hz' => rw [mul_add, hz, hz', add_zero]
  | smul r z _ hz => rw [mul_smul_comm, hz, smul_zero]

end FurtherTheory.Webster
