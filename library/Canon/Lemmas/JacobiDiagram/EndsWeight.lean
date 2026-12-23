import Canon.Lemmas.JacobiDiagram.ClosedCount
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Open
import Mathlib.Algebra.DualNumber

/-!
# A character of the algebra of Jacobi diagrams with values in the dual numbers

The algebra map `JacobiAlgebra R L → R[ε]` sending the empty diagram to `1`, a diagram with two
half-edges (a single strut) to `ε`, and every other diagram to `0`. It kills the diagrams of
degree at least `2` and not the strut, so the strut does not lie in the ideal spanned by the
diagrams of degree at least `2`.

The quotients of the algebra by the ideals spanned by the diagrams of degree at least `0`, `1`
and `2` follow: the first is zero, the second is the ground ring, and the third is larger.
-/

noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

variable {X : TangleSkeleton} {Y : Type*}

/-- A relabelling carries the half-edges of one diagram onto those of the other. -/
theorem mem_ends_iff_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (e : HalfEdge X Y) : σ e ∈ D'.ends ↔ e ∈ D.ends := by
  rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]

/-- Relabelled diagrams have the same number of half-edges. -/
theorem card_ends_eq_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') : D'.ends.card = D.ends.card := by
  have h' : D'.ends = D.ends.map σ.toEmbedding := by
    ext e
    rw [Finset.mem_map]
    constructor
    · intro he
      exact ⟨σ.symm e, (mem_ends_iff_of_isRelabel h _).1 (by rwa [σ.apply_symm_apply]),
        σ.apply_symm_apply e⟩
    · rintro ⟨a, ha, rfl⟩
      exact (mem_ends_iff_of_isRelabel h a).2 ha
  rw [h', Finset.card_map]

/-- A diagram with a trivalent vertex has at least three half-edges. -/
theorem three_le_card_ends {D : JacobiDiagram X Y} {v : ℕ} {k : Fin 3}
    (h : HalfEdge.inner v k ∈ D.ends) : 3 ≤ D.ends.card := by
  classical
  have hsub : (Finset.univ.image fun k : Fin 3 => (HalfEdge.inner v k : HalfEdge X Y)) ⊆
      D.ends := by
    intro e he
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 he
    exact D.inner_mem v k k' h
  have hcard : (Finset.univ.image fun k : Fin 3 => (HalfEdge.inner v k : HalfEdge X Y)).card =
      3 := by
    rw [Finset.card_image_of_injective _ fun a b hab => (HalfEdge.inner.inj hab).2]
    rfl
  exact hcard ▸ Finset.card_le_card hsub

/-- No diagram has exactly one half-edge. -/
theorem card_ends_ne_one (D : JacobiDiagram X Y) : D.ends.card ≠ 1 := by
  intro h
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 h
  have hmem : e ∈ D.ends := by rw [he]; exact Finset.mem_singleton_self e
  have hne : D.pair e ≠ e := fun h' => (D.pair_eq_self e).1 h' hmem
  have hp : D.pair e ∈ D.ends := by
    by_contra hn
    have h2 := (D.pair_eq_self (D.pair e)).2 hn
    rw [D.pair_pair] at h2
    exact hne h2.symm
  rw [he, Finset.mem_singleton] at hp
  exact hne hp

/-- A diagram of degree at least `2` has at least four half-edges. -/
theorem four_le_card_ends_of_two_le_degree {D : JacobiDiagram X Y} (h : 2 ≤ D.degree) :
    4 ≤ D.ends.card := by
  have hsum := Finset.card_filter_add_card_filter_not (s := D.ends) (fun e => e.isInner = true)
  unfold degree at h
  have h2 : (D.ends.filter fun e => ¬ e.isInner = true) =
      D.ends.filter fun e => (!e.isInner) = true := by
    refine Finset.filter_congr fun e _ => ?_
    cases e.isInner <;> simp
  rw [h2] at hsum
  omega

/-- A diagram of positive degree has a half-edge. -/
theorem ends_ne_empty_of_one_le_degree {D : JacobiDiagram X Y} (h : 1 ≤ D.degree) :
    D.ends ≠ ∅ := by
  intro h0
  unfold degree at h
  rw [h0, Finset.filter_empty, Finset.filter_empty, Finset.card_empty] at h
  omega

/-- There is a diagram without half-edges. -/
theorem exists_ends_eq_empty (X : TangleSkeleton) (Y : Type*) :
    ∃ D : JacobiDiagram X Y, D.ends = ∅ :=
  ⟨⟨∅, id, fun _ => rfl, fun e => by simp, fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩,
    rfl⟩

end JacobiDiagram

namespace JacobiAlgebra

open JacobiDiagram

variable (R : Type*) [CommRing R] (L : Type*)

/-- The weight of a diagram: `1` if it is empty, `ε` if it has two half-edges, and `0`
otherwise. -/
def endsWeight (D : JacobiDiagram (.twist 0) L) : DualNumber R :=
  if D.ends.card = 0 then 1 else if D.ends.card = 2 then DualNumber.eps else 0

variable {R L} in
/-- The weight of a diagram with at least three half-edges is `0`. -/
theorem endsWeight_eq_zero {D : JacobiDiagram (.twist 0) L} (h : 3 ≤ D.ends.card) :
    endsWeight R L D = 0 := by
  rw [endsWeight, if_neg (by omega), if_neg (by omega)]

variable {R L} in
/-- Two diagrams with the same number of half-edges have the same weight. -/
theorem endsWeight_eq_of_card_eq {D D' : JacobiDiagram (.twist 0) L}
    (h : D'.ends.card = D.ends.card) : endsWeight R L D' = endsWeight R L D := by
  rw [endsWeight, endsWeight, h]

/-- With the weight `1` for the number `0`, `ε` for the number `2` and `0` for the other numbers,
the weight of `d + e` is the product of the weights of `d` and of `e` when neither of them is `1`.
-/
theorem weight_add (d e : ℕ) (hd : d ≠ 1) (he : e ≠ 1) :
    (if d + e = 0 then (1 : DualNumber R) else if d + e = 2 then DualNumber.eps else 0) =
      (if d = 0 then 1 else if d = 2 then DualNumber.eps else 0) *
        (if e = 0 then 1 else if e = 2 then DualNumber.eps else 0) := by
  obtain rfl | rfl | hd3 : d = 0 ∨ d = 2 ∨ 3 ≤ d := by omega
  · simp
  · obtain rfl | rfl | he3 : e = 0 ∨ e = 2 ∨ 3 ≤ e := by omega
    · simp
    · simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (show ¬ e = 0 by omega),
        if_neg (show ¬ e = 2 by omega), mul_zero]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (show ¬ d = 0 by omega),
      if_neg (show ¬ d = 2 by omega), zero_mul]

/-- On a linear combination of diagrams in the free algebra, the algebra map that extends the weight
takes as value the same linear combination of the weights. -/
theorem lift_endsWeight_linearCombination (r : JacobiDiagram (.twist 0) L →₀ R) :
    FreeAlgebra.lift R (endsWeight R L) (Finsupp.linearCombination R (FreeAlgebra.ι R) r) =
      Finsupp.linearCombination R (endsWeight R L) r := by
  rw [← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination]
  refine congrArg (fun f => Finsupp.linearCombination R f r) (funext fun D => ?_)
  simp only [Function.comp_apply, AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply]

/-- The algebra map of the free algebra that extends the weight takes the same value on two elements
related by `AlgRel`. -/
theorem endsWeight_rel {x y : FreeAlgebra R (JacobiDiagram (.twist 0) L)}
    (h : AlgRel R L x y) :
    FreeAlgebra.lift R (endsWeight R L) x = FreeAlgebra.lift R (endsWeight R L) y := by
  classical
  cases h with
  | @union D E F hu =>
    have hF : F.ends = D.ends ∪ E.ends := by
      ext e
      rw [Finset.mem_union]
      exact hu.2.1 e
    have hcard : F.ends.card = D.ends.card + E.ends.card := by
      rw [hF, Finset.card_union_of_disjoint hu.1]
    simp only [map_mul, FreeAlgebra.lift_ι_apply, endsWeight, hcard]
    exact (weight_add R _ _ (card_ends_ne_one D) (card_ends_ne_one E)).symm
  | @empty D hD =>
    rw [FreeAlgebra.lift_ι_apply, map_one, endsWeight, if_pos (by rw [hD]; rfl)]
  | @relator r hr =>
    rw [map_zero, lift_endsWeight_linearCombination]
    cases hr with
    | iso h =>
      obtain ⟨σ, hσ, -⟩ := h
      simp only [map_sub, Finsupp.linearCombination_single, one_smul]
      rw [endsWeight_eq_of_card_eq (card_ends_eq_of_isRelabel hσ), sub_self]
    | as _ h =>
      obtain ⟨v, hv, hσ⟩ := h
      have h3 := three_le_card_ends hv
      simp only [map_add, Finsupp.linearCombination_single, one_smul]
      rw [endsWeight_eq_of_card_eq (card_ends_eq_of_isRelabel hσ), endsWeight_eq_zero h3,
        add_zero]
    | @ihx D₁ D₂ D₃ _ h =>
      obtain ⟨u, w, huw, hp, h12, h23⟩ := h
      have hmem : HalfEdge.inner u 0 ∈ D₁.ends := by
        by_contra hn
        rw [← JacobiDiagram.pair_eq_self, hp] at hn
        exact huw (HalfEdge.inner.inj hn).1.symm
      have h3 := three_le_card_ends hmem
      simp only [map_add, Finsupp.linearCombination_single, one_smul]
      rw [endsWeight_eq_of_card_eq (card_ends_eq_of_isRelabel h23),
        endsWeight_eq_of_card_eq (card_ends_eq_of_isRelabel h12), endsWeight_eq_zero h3,
        add_zero, add_zero]
    | @stu S T U h =>
      obtain ⟨v, j, t, t', -, hS, -, hTU, -⟩ := h
      have hmem : HalfEdge.inner v 0 ∈ S.ends := by
        by_contra hn
        rw [← JacobiDiagram.pair_eq_self, hS] at hn
        cases hn
      have h3 := three_le_card_ends hmem
      simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul]
      rw [endsWeight_eq_of_card_eq (card_ends_eq_of_isRelabel hTU), endsWeight_eq_zero h3,
        zero_sub, neg_add_cancel]

/-- The algebra map from the algebra of Jacobi diagrams to the dual numbers sending the empty
diagram to `1`, a diagram with two half-edges to `ε` and every other diagram to `0`. -/
def endsCharacter : JacobiAlgebra R L →ₐ[R] DualNumber R :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (endsWeight R L), fun _ _ h => endsWeight_rel R L h⟩

/-- On the class of a diagram the character `endsCharacter` takes as value the weight of the
diagram. -/
theorem endsCharacter_diagram (D : JacobiDiagram (.twist 0) L) :
    endsCharacter R L (RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D)) =
      endsWeight R L D := by
  rw [endsCharacter, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The character kills the ideal spanned by the diagrams of degree at least `2`. -/
theorem degreeIdeal_two_le_ker_endsCharacter :
    degreeIdeal R L 2 ≤ RingHom.ker (endsCharacter R L) := by
  rw [degreeIdeal, Ideal.span_le]
  rintro _ ⟨D, hD, rfl⟩
  have h4 := four_le_card_ends_of_two_le_degree hD
  rw [SetLike.mem_coe, RingHom.mem_ker, endsCharacter_diagram, endsWeight_eq_zero (by omega)]

/-- The character sends the strut to `ε`. -/
theorem endsCharacter_strut :
    endsCharacter R Unit (RingQuot.mkAlgHom R (AlgRel R Unit) (FreeAlgebra.ι R strut)) =
      DualNumber.eps := by
  have hcard : (strut : JacobiDiagram (.twist 0) Unit).ends.card = 2 := by decide
  rw [endsCharacter_diagram, endsWeight, if_neg (by omega), if_pos hcard]

/-- The strut does not lie in the ideal spanned by the diagrams of degree at least `2`. -/
theorem strut_notMem_degreeIdeal_two [Nontrivial R] :
    RingQuot.mkAlgHom R (AlgRel R Unit) (FreeAlgebra.ι R strut) ∉ degreeIdeal R Unit 2 := by
  intro h
  have h0 := RingHom.mem_ker.1 (degreeIdeal_two_le_ker_endsCharacter R Unit h)
  rw [endsCharacter_strut] at h0
  have h1 := congrArg TrivSqZeroExt.snd h0
  rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h1
  exact one_ne_zero h1

/-- The diagrams of degree at least `0` span the whole algebra. -/
theorem degreeIdeal_zero : degreeIdeal R L 0 = ⊤ := by
  obtain ⟨D, hD⟩ := exists_ends_eq_empty (.twist 0) L
  have h1 : RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D) = 1 := by
    rw [RingQuot.mkAlgHom_rel R (AlgRel.empty hD), map_one]
  rw [Ideal.eq_top_iff_one, ← h1]
  exact Ideal.subset_span ⟨D, Nat.zero_le _, rfl⟩

/-- The quotient of the algebra by the diagrams of degree at least `0` has one element. -/
theorem card_quotient_degreeIdeal_zero :
    Nat.card (JacobiAlgebra R L ⧸ degreeIdeal R L 0) = 1 := by
  have := Ideal.Quotient.subsingleton_iff.2 (degreeIdeal_zero R L)
  exact Nat.card_of_subsingleton 0

/-- The augmentation, sending the empty diagram to `1` and every other diagram to `0`, kills
the ideal spanned by the diagrams of degree at least `1`. -/
theorem fst_endsCharacter_eq_zero {a : JacobiAlgebra R L} (ha : a ∈ degreeIdeal R L 1) :
    (endsCharacter R L a).fst = 0 := by
  have hle : degreeIdeal R L 1 ≤
      RingHom.ker ((TrivSqZeroExt.fstHom R R R).comp (endsCharacter R L)) := by
    rw [degreeIdeal, Ideal.span_le]
    rintro _ ⟨D, hD, rfl⟩
    have h0 : D.ends.card ≠ 0 := fun h =>
      ends_ne_empty_of_one_le_degree hD (Finset.card_eq_zero.1 h)
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.comp_apply, endsCharacter_diagram, endsWeight,
      if_neg h0]
    split_ifs
    · exact DualNumber.fst_eps
    · exact map_zero _
  exact RingHom.mem_ker.1 (hle ha)

/-- Modulo the diagrams of degree at least `1` only the scalars survive: the quotient of the
algebra by the ideal they span is the ground ring. -/
theorem algebraMap_quotient_degreeIdeal_one_bijective :
    Function.Bijective (algebraMap R (JacobiAlgebra R L ⧸ degreeIdeal R L 1)) := by
  constructor
  · have hleft : Function.LeftInverse
        (Ideal.Quotient.liftₐ (degreeIdeal R L 1)
          ((TrivSqZeroExt.fstHom R R R).comp (endsCharacter R L))
          fun a ha => fst_endsCharacter_eq_zero R L ha)
        (algebraMap R (JacobiAlgebra R L ⧸ degreeIdeal R L 1)) := fun r => by
      rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    exact hleft.injective
  · intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective R (AlgRel R L) a
    induction f using FreeAlgebra.induction with
    | grade0 r =>
      exact ⟨r, by
        rw [AlgHom.commutes, ← Ideal.Quotient.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply]⟩
    | grade1 D =>
      by_cases hD : 1 ≤ D.degree
      · exact ⟨0, by
          rw [map_zero]
          exact Eq.symm (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨D, hD, rfl⟩))⟩
      · exact ⟨1, by
          rw [map_one, RingQuot.mkAlgHom_rel R
            (AlgRel.empty (ends_eq_empty_of_degree_eq_zero (by omega))), map_one, map_one]⟩
    | add f g hf hg =>
      obtain ⟨r, hr⟩ := hf
      obtain ⟨s, hs⟩ := hg
      exact ⟨r + s, by rw [map_add, map_add, map_add, hr, hs]⟩
    | mul f g hf hg =>
      obtain ⟨r, hr⟩ := hf
      obtain ⟨s, hs⟩ := hg
      exact ⟨r * s, by rw [map_mul, map_mul, map_mul, hr, hs]⟩

/-- The quotient of the algebra by the diagrams of degree at least `1` has as many elements
as the ground ring. -/
theorem card_quotient_degreeIdeal_one :
    Nat.card (JacobiAlgebra R L ⧸ degreeIdeal R L 1) = Nat.card R :=
  (Nat.card_congr (Equiv.ofBijective _ (algebraMap_quotient_degreeIdeal_one_bijective R L))).symm

/-- The quotient of the algebra on one label by the diagrams of degree at least `2` does not
have two elements: the classes of `0`, of `1` and of the strut are distinct. -/
theorem card_quotient_degreeIdeal_two_ne_two [Nontrivial R] :
    Nat.card (JacobiAlgebra R Unit ⧸ degreeIdeal R Unit 2) ≠ 2 := by
  intro h
  have hχ : ∀ a b : JacobiAlgebra R Unit,
      Ideal.Quotient.mk (degreeIdeal R Unit 2) a = Ideal.Quotient.mk (degreeIdeal R Unit 2) b →
        endsCharacter R Unit a = endsCharacter R Unit b := fun a b hab => by
    have hmem := degreeIdeal_two_le_ker_endsCharacter R Unit (Ideal.Quotient.eq.1 hab)
    rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
  have h01 : Ideal.Quotient.mk (degreeIdeal R Unit 2) 0 ≠
      Ideal.Quotient.mk (degreeIdeal R Unit 2) 1 := fun hab => by
    have h1 := congrArg TrivSqZeroExt.fst (hχ _ _ hab)
    rw [map_zero, map_one, TrivSqZeroExt.fst_zero, TrivSqZeroExt.fst_one] at h1
    exact zero_ne_one h1
  have h0s : Ideal.Quotient.mk (degreeIdeal R Unit 2) 0 ≠ Ideal.Quotient.mk (degreeIdeal R Unit 2)
      (RingQuot.mkAlgHom R (AlgRel R Unit) (FreeAlgebra.ι R strut)) := fun hab => by
    have h1 := congrArg TrivSqZeroExt.snd (hχ _ _ hab)
    rw [map_zero, endsCharacter_strut, TrivSqZeroExt.snd_zero, DualNumber.snd_eps] at h1
    exact zero_ne_one h1
  have h1s : Ideal.Quotient.mk (degreeIdeal R Unit 2) 1 ≠ Ideal.Quotient.mk (degreeIdeal R Unit 2)
      (RingQuot.mkAlgHom R (AlgRel R Unit) (FreeAlgebra.ι R strut)) := fun hab => by
    have h1 := congrArg TrivSqZeroExt.fst (hχ _ _ hab)
    rw [map_one, endsCharacter_strut, TrivSqZeroExt.fst_one, DualNumber.fst_eps] at h1
    exact one_ne_zero h1
  obtain ⟨x, y, -, huniv⟩ := Nat.card_eq_two_iff.1 h
  have mem : ∀ z : JacobiAlgebra R Unit ⧸ degreeIdeal R Unit 2, z = x ∨ z = y := fun z => by
    have hz : z ∈ ({x, y} : Set _) := huniv ▸ Set.mem_univ z
    exact hz
  rcases mem (Ideal.Quotient.mk _ 0) with h0 | h0 <;>
    rcases mem (Ideal.Quotient.mk _ 1) with h1 | h1 <;>
    rcases mem (Ideal.Quotient.mk _
      (RingQuot.mkAlgHom R (AlgRel R Unit) (FreeAlgebra.ι R strut))) with hs | hs <;>
    first
    | exact h01 (h0.trans h1.symm)
    | exact h0s (h0.trans hs.symm)
    | exact h1s (h1.trans hs.symm)

end JacobiAlgebra
