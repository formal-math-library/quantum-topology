import Canon.FoamCategories.Webster.Coevaluation
import Canon.Lemmas.KLR.NilHeckeCorner
import Canon.Lemmas.KLR.StendhalJuxtapositionGrading

/-!
# Diagrams between the red ends of a cap

The diagrams of the strands that leave the maximum of a cap, all of them between its red ends, are
those of the algebra `R(g)` of Khovanov, Lauda and Rouquier without red strands. The weight of the
left end bounds the number of dots on the first strand, so a diagram that begins with more equal
letters than this weight is zero.

## Main definitions

* `FurtherTheory.Webster.between`: the arrangement of given strands between the red ends.
* `FurtherTheory.Webster.betweenHom`: the diagrams of `R(g)` between the red ends.
* `FurtherTheory.Webster.boxHom`: the same modulo violated diagrams.

## Main results

* `FurtherTheory.Webster.idem_between_eq_zero`: too many equal letters at the left end.
-/

universe u v

namespace FurtherTheory.Webster

open FoamCat.Webster KLR
open KLRAlgebra (Seq)

variable {I : Type u} {l : ℕ} (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) {g : Multiset I}

/-- The arrangement with the labels of `s` between the two red ends of the cap. -/
def between (s : Seq g) : StendhalTriple (capPair lamPlus j) g :=
  ⟨s, ⟨![0, Fin.last _], fun p q h => by fin_cases p <;> fin_cases q <;> simp at h ⊢⟩⟩

variable {lamPlus j}

/-- An arrangement with all black strands between the red ends. -/
theorem eq_between {s : StendhalTriple (capPair lamPlus j) g} (h0 : (s.kappa 0 : ℕ) = 0)
    (h1 : (s.kappa 1 : ℕ) = Multiset.card g) : s = between lamPlus j s.seq := by
  refine StendhalTriple.ext rfl (OrderHom.ext _ _ (funext fun m => Fin.ext ?_))
  fin_cases m
  · exact h0
  · exact h1

/-- All black strands between the red ends are neighbours. -/
theorem adjacent_between (s : Seq g) (b : Fin (Multiset.card g - 1)) :
    (between lamPlus j s).Adjacent b := fun m => by
  have := b.isLt
  fin_cases m
  · show (0 : ℕ) ≠ b + 1
    omega
  · show Multiset.card g ≠ b + 1
    omega

variable (lamPlus j g) in
/-- The arrangements with all black strands between the red ends. -/
noncomputable def betweenTriples : Finset (StendhalTriple (capPair lamPlus j) g) :=
  Finset.univ.map ⟨between lamPlus j, fun _ _ h => congrArg StendhalTriple.seq h⟩

/-- They are the arrangements of the sequences of labels. -/
theorem mem_betweenTriples {s : StendhalTriple (capPair lamPlus j) g} :
    s ∈ betweenTriples lamPlus j g ↔ ∃ t, between lamPlus j t = s :=
  Finset.mem_map.trans (exists_congr fun _ => and_iff_right (Finset.mem_univ _))

variable (lamPlus j g) in
/-- In these arrangements the black strands form a block. -/
theorem isBlock_betweenTriples :
    StendhalAlgebra.IsBlock (capPair lamPlus j) g (betweenTriples lamPlus j g) 0 := by
  have hp : 0 + Multiset.card g ≤ Multiset.card g := (zero_add _).le
  have e : ∀ a, StendhalAlgebra.blockPos 0 hp a = a := fun a => Fin.ext (zero_add _)
  refine ⟨hp, fun s hs a => ?_, fun s hs a => ?_, fun s _ => ?_⟩
  · obtain ⟨t, rfl⟩ := mem_betweenTriples.1 hs
    exact adjacent_between t _
  · obtain ⟨t, rfl⟩ := mem_betweenTriples.1 hs
    exact mem_betweenTriples.2 ⟨t.swap _, rfl⟩
  · simp only [e]
    exact s.seq.2

variable {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The labels of an arrangement between the red ends determine it. -/
theorem sum_blockTriples {M : Type*} [AddCommMonoid M] (s : Seq g)
    (f : StendhalTriple (capPair lamPlus j) g → M) :
    ∑ t ∈ StendhalAlgebra.blockTriples (betweenTriples lamPlus j g) 0
      (isBlock_betweenTriples lamPlus j g).le s, f t = f (between lamPlus j s) := by
  have h : StendhalAlgebra.blockTriples (betweenTriples lamPlus j g) 0
      (isBlock_betweenTriples lamPlus j g).le s = {between lamPlus j s} := by
    ext t
    rw [StendhalAlgebra.mem_blockTriples, Finset.mem_singleton, mem_betweenTriples]
    constructor
    · rintro ⟨⟨u, rfl⟩, hu⟩
      refine congrArg (between lamPlus j)
        (Subtype.ext (funext fun a => (congrArg u.1 ?_).trans (hu a)))
      exact Fin.ext (zero_add _).symm
    · rintro rfl
      exact ⟨⟨s, rfl⟩, fun a => congrArg s.1 (Fin.ext (zero_add _))⟩
  rw [h, Finset.sum_singleton]

variable (lamPlus j g) in
/-- The diagrams of `R(g)` between the red ends. -/
noncomputable def betweenHom : KLRAlgebra Q g →ₙₐ[k] StendhalAlgebra Q (capPair lamPlus j) g :=
  StendhalAlgebra.blockHom Q (isBlock_betweenTriples lamPlus j g)

variable {Q}

/-- The straight diagram of a sequence. -/
theorem betweenHom_idem (s : Seq g) : betweenHom lamPlus j g Q (KLRAlgebra.idem Q s) =
    StendhalAlgebra.idem Q _ (between lamPlus j s) :=
  (StendhalAlgebra.blockHom_idem Q _ s).trans (sum_blockTriples s _)

/-- A dot. -/
theorem betweenHom_dot (a : Fin (Multiset.card g)) (s : Seq g) :
    betweenHom lamPlus j g Q (KLRAlgebra.dot Q a s) =
      StendhalAlgebra.dot Q _ a (between lamPlus j s) := by
  refine (StendhalAlgebra.blockHom_dot Q _ a s).trans ((sum_blockTriples s _).trans ?_)
  congr 1
  exact Fin.ext (zero_add _)

/-- A crossing. -/
theorem betweenHom_cross (b : Fin (Multiset.card g - 1)) (s : Seq g) :
    betweenHom lamPlus j g Q (KLRAlgebra.cross Q b s) =
      StendhalAlgebra.cross Q _ b (between lamPlus j s) (adjacent_between s b) := by
  let f : StendhalTriple (capPair lamPlus j) g → StendhalAlgebra Q (capPair lamPlus j) g :=
    fun t => StendhalAlgebra.crossSum Q _ b * StendhalAlgebra.idem Q _ t
  have e : StendhalAlgebra.blockPair 0 (isBlock_betweenTriples lamPlus j g).le b = b :=
    Fin.ext (zero_add _)
  refine (StendhalAlgebra.blockHom_cross Q _ b s).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) ((Finset.sum_attach _ f).trans
    ((sum_blockTriples s f).trans (StendhalAlgebra.crossSum_mul_idem Q _ (adjacent_between s b))))
  rw [← StendhalAlgebra.crossSum_mul_idem, e]

variable (Q lamPlus j g) in
/-- The diagrams of `R(g)` between the red ends, modulo violated diagrams. -/
noncomputable def boxHom : KLRAlgebra Q g →ₙₐ[k] TensorProductAlgebra Q (capPair lamPlus j) g :=
  (TensorProductAlgebra.mk Q (capPair lamPlus j)).toNonUnitalAlgHom.comp (betweenHom lamPlus j g Q)

/-- The first strand next to the left red end carries fewer dots than the weight of this end. -/
theorem mk_dot_pow_between_eq_zero (s : Seq g) (a : Fin (Multiset.card g)) (ha : (a : ℕ) = 0) :
    TensorProductAlgebra.mk Q _ (StendhalAlgebra.dot Q _ a (between lamPlus j s) ^
      lamPlus j.castSucc (s.1 a) * StendhalAlgebra.idem Q _ (between lamPlus j s)) = 0 := by
  have := a.isLt
  obtain ⟨t, hst⟩ := (between lamPlus j s).exists_step 0 (show 0 < _ by omega) fun m hm => by
    fin_cases m
    · exact absurd hm (lt_irrefl _)
    · show 0 < Multiset.card g
      omega
  obtain rfl : hst.strand = a := Fin.ext ha.symm
  have h0 : (t.kappa 0 : ℕ) = 0 + 1 := hst.2.1
  have h1 : (t.kappa 0 : ℕ) ≤ t.kappa 1 := t.kappa.monotone (show (0 : Fin 2) ≤ 1 by decide)
  exact TensorProductAlgebra.mk_dot_pow_mul_idem_eq_zero Q _ hst ⟨⟨0, this⟩, fun m => by
    fin_cases m
    · show 0 < (t.kappa 0 : ℕ)
      omega
    · show 0 < (t.kappa 1 : ℕ)
      omega⟩

/-- **An arrangement that begins with more equal letters than the weight of the left red end
vanishes.** -/
theorem idem_between_eq_zero (s : Seq g) (i : I) (hn : lamPlus j.castSucc i < Multiset.card g)
    (hs : ∀ a : Fin (Multiset.card g), (a : ℕ) ≤ lamPlus j.castSucc i → s.1 a = i) :
    TensorProductAlgebra.idem Q _ (between lamPlus j s) = 0 := by
  set n := lamPlus j.castSucc i with hn'
  let ν : Multiset I := (n + 1) • {i}
  have hν : Multiset.card ν = n + 1 := by simp [ν]
  have hle : 0 + Multiset.card ν ≤ Multiset.card g := by omega
  have hmem : ∀ x ∈ ν, x = i := fun x hx => Multiset.mem_singleton.1 (Multiset.mem_nsmul.1 hx).2
  have hpos : ∀ a, s.1 (StendhalAlgebra.blockPos (ν := ν) 0 hle a) = i := fun a =>
    hs _ (by have := a.isLt; show 0 + (a : ℕ) ≤ n; omega)
  have hblock : StendhalAlgebra.IsBlock (capPair lamPlus j) ν {between lamPlus j s} 0 := by
    refine ⟨hle, fun t ht a => ?_, fun t ht a => ?_, fun t ht => ?_⟩ <;>
      obtain rfl := Finset.mem_singleton.1 ht
    · exact adjacent_between s _
    · refine Finset.mem_singleton.2 (StendhalTriple.swap_eq_self ?_)
      rw [StendhalAlgebra.lo_blockPair, StendhalAlgebra.hi_blockPair]
      exact (hpos _).trans (hpos _).symm
    · show Multiset.map (fun a => s.1 (StendhalAlgebra.blockPos 0 hle a)) _ = ν
      simp only [hpos, Multiset.map_const']
      rw [Finset.card_val, Finset.card_univ, Fintype.card_fin, hν]
      exact (Multiset.nsmul_singleton i (n + 1)).symm
  let ψ := StendhalAlgebra.blockHom Q hblock
  obtain ⟨ι, _, a, b, h1⟩ := KLRAlgebra.exists_sum_mul_stairDots_mul_longCross_mul_eq_one Q
    (ν := ν) fun x hx y hy => (hmem x hx).trans (hmem y hy).symm
  have h2 : ψ 1 = StendhalAlgebra.idem Q _ (between lamPlus j s) :=
    (StendhalAlgebra.blockHom_one Q hblock).trans (Finset.sum_singleton _ _)
  let a₀ : Fin (Multiset.card ν) := ⟨0, by omega⟩
  have h3 : ψ (KLRAlgebra.dotSum Q a₀) =
      StendhalAlgebra.dot Q _ ⟨0, by omega⟩ (between lamPlus j s) := by
    obtain ⟨t⟩ := Seq.nonempty ν
    have e : KLRAlgebra.dotSum Q a₀ = KLRAlgebra.dot Q a₀ t := by
      rw [← KLRAlgebra.dotSum_mul_idem, KLRAlgebra.idem_eq_one_of_forall_eq Q
        (fun x hx y hy => (hmem x hx).trans (hmem y hy).symm) t, mul_one]
    have ht : StendhalAlgebra.blockTriples {between lamPlus j s} 0 hblock.le t =
        {between lamPlus j s} := by
      ext u
      rw [StendhalAlgebra.mem_blockTriples, and_iff_left_iff_imp]
      intro hu
      obtain rfl := Finset.mem_singleton.1 hu
      exact fun a => (hpos a).trans (hmem _ (t.mem a)).symm
    rw [e]
    exact (StendhalAlgebra.blockHom_dot Q hblock a₀ t).trans (by rw [ht, Finset.sum_singleton]; rfl)
  have h4 : ∀ m, ψ (KLRAlgebra.dotSum Q a₀ ^ m) =
      StendhalAlgebra.dot Q _ ⟨0, by omega⟩ (between lamPlus j s) ^ m *
        StendhalAlgebra.idem Q _ (between lamPlus j s) := fun m => by
    induction m with
    | zero => rw [pow_zero, pow_zero, h2, one_mul]
    | succ m ih => rw [pow_succ', map_mul, ih, h3, ← mul_assoc, ← pow_succ']
  obtain ⟨r, hr⟩ : ∃ r, KLRAlgebra.stairDots Q ν = KLRAlgebra.dotSum Q a₀ ^ n * r := by
    rw [KLRAlgebra.stairDots_eq, KLRAlgebra.nilStair_eq_prod _ (Multiset.card ν)
      (fun a b ha hb => by
        rw [KLRAlgebra.dotAt_of_lt Q ha, KLRAlgebra.dotAt_of_lt Q hb, KLRAlgebra.dotSum_comm]) _
      le_rfl, hν, List.range_succ_eq_map, List.map_cons, List.prod_cons,
      KLRAlgebra.dotAt_of_lt Q a₀.isLt]
    exact ⟨_, rfl⟩
  have h5 : TensorProductAlgebra.mk Q _ (ψ (KLRAlgebra.stairDots Q ν)) = 0 := by
    have h := mk_dot_pow_between_eq_zero (Q := Q) (lamPlus := lamPlus) (j := j) s ⟨0, by omega⟩ rfl
    rw [hs _ (Nat.zero_le _)] at h
    rw [hr, map_mul, h4, map_mul, h, zero_mul]
  rw [TensorProductAlgebra.idem, ← h2, ← h1, map_sum, map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  simp only [map_mul, h5, zero_mul, mul_zero]

end FurtherTheory.Webster
