import Canon.KLR.BraidingBimoduleDegree
import Canon.Lemmas.KLR.BraidingBimoduleActions
import Canon.KLR.TensorProductGrading
import Canon.Lemmas.GradedModule.IdemModule
import Mathlib.Algebra.DirectSum.Algebra

/-!
# The grading of the bimodule `B_w`

For homogeneous parameters `Q` the local relations of `w`-Stendhal diagrams are homogeneous for
the degree of diagrams, so `B_w` is the internal direct sum of the spans of its diagrams of a
given degree, and the two algebras act homogeneously.

A local relation is an equality `p = q` in the algebra `T̃` for the red labels at its height.
This algebra is graded, so it also acts on the formal sums over the degrees of a module on which
it acts, a homogeneous element shifting the degree. Applied to the module of the pieces under
the relation this shows that `p` and `q` have the same part in each degree inside a diagram.

## Main results

* `KLR.BraidingBimodule.isInternal_deg`, `smul_mem_deg`, `op_smul_mem_deg`.
-/

universe u v

namespace KLR

namespace WStendhalDiagram

open KLRAlgebra (lo hi)
open StendhalAlgebra (Gen genTop genBottom genDegree)

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ} {lam : Fin l → I → ℕ}
  {ν : Multiset I} {A : Type*} [AddCommGroupWithOne A] (C : QuantumGroup.CartanDatum I)
  (pair : Fin l → Fin l → A)

/-- The two sides of a move through a crossing of red strands have the same degree and trace
the same permutation, when one of them is made of local pictures. -/
theorem crossingMove_degree (σ : Equiv.Perm (Fin l)) {p q : List (Piece lam ν)}
    (h : CrossingMove p q) (hv : (∀ x ∈ p, x.IsValid) ∨ (∀ x ∈ q, x.IsValid)) :
    stackDegree C pair σ p = stackDegree C pair σ q ∧ redPerm p = redPerm q := by
  have key : ∀ {m : Fin (l - 1)} {s u t : StendhalTriple lam ν}, s.Step (hi m) u →
      u.Step (lo m) t → ((redCross m s).IsValid ∨ (redCross m t).IsValid) →
      t.seq = s.seq ∧ u.seq = s.seq ∧ s.kappa (lo m) = s.kappa (hi m) ∧
        u.kappa (lo m) = s.kappa (lo m) := by
    intro m s u t h1 h2 hv
    have hne : lo m ≠ hi m := KLRAlgebra.lo_ne_hi m
    have e1 : u.kappa (lo m) = s.kappa (lo m) := h1.2.2 _ hne
    have e2 : t.kappa (hi m) = u.kappa (hi m) := h2.2.2 _ hne.symm
    refine ⟨h2.1.trans h1.1, h1.1, ?_, e1⟩
    rcases hv with hv | hv
    · exact hv
    · have hv' : (t.kappa (lo m) : ℕ) = t.kappa (hi m) := congrArg Fin.val hv
      have h3 := h2.2.1
      have h4 := h1.2.1
      have h5 := congrArg Fin.val e1
      have h6 := congrArg Fin.val e2
      apply Fin.ext
      omega
  rcases h with ⟨m, s, u, t, h1, h2, rfl, rfl⟩ | ⟨m, s, u, t, h1, h2, rfl, rfl⟩ |
    ⟨m, s, u, t, h1, h2, rfl, rfl⟩ | ⟨m, m', s, e, h1, h2, rfl, rfl⟩
  rotate_left 3
  · refine ⟨?_, ?_⟩
    · have n1 : lo m ≠ hi m' := fun h => by
        have := congrArg Fin.val h; have := congrArg Fin.val e; simp at *; omega
      have n2 : lo m ≠ lo m' := fun h => by
        have := congrArg Fin.val h; have := congrArg Fin.val e; simp at *; omega
      have n3 : hi m' ≠ hi m := fun h => by
        have := congrArg Fin.val h; have := congrArg Fin.val e; simp at *; omega
      simp only [stackDegree, Piece.degree, redCross, Piece.redPerm, Sum.elim_inr,
        Equiv.Perm.mul_apply, ← e, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne n1.symm n3,
        Equiv.swap_apply_of_ne_of_ne (KLRAlgebra.lo_ne_hi m) n1]
      abel
    · simp only [redPerm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        redCross, Piece.redPerm, Sum.elim_inr, ← e]
      have n1 : lo m ≠ hi m' := fun h => by
        have := congrArg Fin.val h; have := congrArg Fin.val e; simp at *; omega
      have n3 : hi m' ≠ hi m := fun h => by
        have := congrArg Fin.val h; have := congrArg Fin.val e; simp at *; omega
      rw [← mul_assoc, ← mul_assoc]
      have hzy : hi m' ≠ hi m := n3
      rw [Equiv.swap_mul_swap_mul_swap (KLRAlgebra.lo_ne_hi m) n1, Equiv.swap_comm (lo m),
        Equiv.swap_comm (hi m) (hi m'), Equiv.swap_mul_swap_mul_swap hzy n1.symm,
        Equiv.swap_comm]
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv
    obtain ⟨e1, e2, e3, e4⟩ := key h1 h2 (by tauto)
    have e5 : ∀ x : Fin (Multiset.card ν), (u.seq x = s.seq x ∧ t.seq x = s.seq x) := fun x => by
      rw [e1, e2]; exact ⟨rfl, rfl⟩
    have e6 : (s.kappa (hi m) : ℕ) < Multiset.card ν := h1.strand.isLt
    have e7 : (s.kappa (lo m) : ℕ) < Multiset.card ν := by rw [e3]; exact e6
    refine ⟨?_, by simp [redPerm, redCross, Piece.redPerm, StendhalDiagram.left,
      StendhalDiagram.right]⟩
    simp only [stackDegree, Piece.degree, redCross, Piece.redPerm, Sum.elim_inl, Sum.elim_inr,
      StendhalDiagram.left, StendhalDiagram.right, redBlackDegree, e4, e2, e3, e6,
      dif_pos, mul_one, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      add_zero]
    abel

section Shift

variable {M : Type*} [AddCommGroup M] [Module k M]

/-- An endomorphism of a module on formal sums over the degrees, raising the degree by `n`. -/
noncomputable def shift (n : ℤ) : Module.End k M →ₗ[k] Module.End k (A →₀ M) where
  toFun f := Finsupp.lsum k fun z => Finsupp.lsingle (z + (n : A)) ∘ₗ f
  map_add' f g := Finsupp.lhom_ext fun z x => by simp
  map_smul' r f := Finsupp.lhom_ext fun z x => by simp

/-- The value of a shifted endomorphism on an element placed in one degree. -/
theorem shift_single (n : ℤ) (f : Module.End k M) (z : A) (x : M) :
    shift n f (Finsupp.single z x) = Finsupp.single (z + (n : A)) (f x) := by
  simp [shift]

end Shift

variable (Q : I → I → MvPolynomial (Fin 2) k) (w : Equiv.Perm (Fin l))

variable (lam ν) in
/-- The lists of pieces that vanish in `B̃_w` under every stack that brings the red labels to
the order `σ`. -/
noncomputable def contextKer (σ : Equiv.Perm (Fin l)) : Submodule k (Raw lam ν →₀ k) :=
  ⨅ u : {u : List (Piece lam ν) // redPerm u = σ}, ⨅ t : StendhalTriple lam ν,
    (localRelationSpan Q lam w ν).comap (toSpan w ∘ₗ prepend u.1 t)

/-- A generating diagram under a stack is the stack with the pieces of the diagram below it. -/
theorem prepend_rawGen {lam' : Fin l → I → ℕ} (g : Gen lam' ν) (u : List (Piece lam ν))
    (t : StendhalTriple lam ν) (y : Raw lam ν →₀ k)
    [Decidable (IsStack u ((genTop g).relabel lam) t)] :
    prepend u t (rawGen g y) = if IsStack u ((genTop g).relabel lam) t then
      prepend (u ++ (genPieces lam g).map Sum.inl) t y else 0 := by
  classical
  split_ifs with hu
  · refine LinearMap.congr_fun (raw_ext (f := prepend u t ∘ₗ rawGen g)
      (g := prepend (u ++ (genPieces lam g).map Sum.inl) t) fun ⟨a, D, b⟩ => ?_) y
    simp only [LinearMap.comp_apply, rawGen, prepend, Finsupp.linearCombination_single, one_smul]
    by_cases hb : b = (genBottom g).relabel lam
    · rw [if_pos hb, Finsupp.linearCombination_single, one_smul, if_pos hu,
        if_pos (hu.append (hb ▸ isStack_genPieces lam g))]
      simp [List.append_assoc]
    · rw [if_neg hb, map_zero, if_neg]
      intro h
      obtain ⟨c, hc, hc'⟩ := IsStack.split h
      obtain rfl := hc.bottom_unique hu
      exact hb (hc'.bottom_unique (isStack_genPieces lam g))
  · refine LinearMap.congr_fun (raw_ext (f := prepend u t ∘ₗ rawGen g) (g := 0)
      fun ⟨a, D, b⟩ => ?_) y
    simp only [LinearMap.comp_apply, rawGen, prepend, Finsupp.linearCombination_single, one_smul]
    split_ifs <;> simp [Finsupp.linearCombination_single, hu]

/-- Generating diagrams keep `contextKer`. -/
theorem contextKer_le_comap (σ : Equiv.Perm (Fin l)) (g : Gen (lam ∘ ⇑σ) ν) :
    contextKer lam ν Q w σ ≤ (contextKer lam ν Q w σ).comap (rawGen g) := by
  classical
  intro y hy
  simp only [contextKer, Submodule.mem_comap, Submodule.mem_iInf, LinearMap.comp_apply] at hy ⊢
  intro u t
  rw [prepend_rawGen]
  split_ifs
  · exact hy ⟨_, by rw [redPerm_append, redPerm_map_inl, mul_one, u.2]⟩ t
  · simp

/-- The algebra `T̃` for the red labels in the order `σ` acting on the lists of pieces under a
stack that brings the labels to this order. -/
noncomputable def contextAction (σ : Equiv.Perm (Fin l)) :
    StendhalAlgebra Q (lam ∘ ⇑σ) ν →ₐ[k]
      Module.End k ((Raw lam ν →₀ k) ⧸ contextKer lam ν Q w σ) :=
  RingQuot.liftAlgHom k ⟨quotientHom _ rawWord
      (le_comap_lift _ _ (contextKer_le_comap Q w σ)),
    fun p q h => Submodule.linearMap_qext _ <| LinearMap.ext fun y => by
      refine (Submodule.Quotient.eq _).2 ?_
      simp only [contextKer, Submodule.mem_comap, Submodule.mem_iInf, LinearMap.comp_apply,
        map_sub]
      exact fun u t => mem_localRelationSpan u.1 u.2 t h y⟩

variable [hQ : Fact (KLRAlgebra.IsHomogeneous C.pairing Q)]

/-- The action of `T̃` on formal sums over the degrees, homogeneous elements shifting the
degree. -/
noncomputable def gradedContextAction (σ : Equiv.Perm (Fin l)) :
    StendhalAlgebra Q (lam ∘ ⇑σ) ν →ₐ[k]
      Module.End k (A →₀ ((Raw lam ν →₀ k) ⧸ contextKer lam ν Q w σ)) :=
  (DirectSum.toAlgebra k
    (fun n => StendhalAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q (lam ∘ ⇑σ) ν n)
    (fun n => shift n ∘ₗ (contextAction Q w σ).toLinearMap ∘ₗ Submodule.subtype _)
    (Finsupp.lhom_ext fun z x => by
      show shift 0 (contextAction Q w σ 1) (Finsupp.single z x) = Finsupp.single z x
      rw [map_one, shift_single]
      simp)
    (fun {i j} a b => Finsupp.lhom_ext fun z x => by
      show shift (i + j) (contextAction Q w σ
          ((a : StendhalAlgebra Q (lam ∘ ⇑σ) ν) * (b : StendhalAlgebra Q (lam ∘ ⇑σ) ν)))
          (Finsupp.single z x) =
        shift i (contextAction Q w σ a) (shift j (contextAction Q w σ b) (Finsupp.single z x))
      rw [map_mul, shift_single, shift_single, shift_single, Int.cast_add, add_comm (i : A),
        add_assoc]
      rfl)).comp (StendhalAlgebra.decomposeHom hQ.out (CartanPairing.pairing_self C))

variable (lam ν) in
/-- A list of pieces placed in its degree. -/
noncomputable def rawGraded (σ : Equiv.Perm (Fin l)) :
    (Raw lam ν →₀ k) →ₗ[k] A →₀ ((Raw lam ν →₀ k) ⧸ contextKer lam ν Q w σ) :=
  Finsupp.linearCombination k fun x =>
    Finsupp.single (stackDegree C pair σ x.2.1) (Submodule.Quotient.mk (Finsupp.single x 1))

/-- Placing lists in their degrees turns a word into its graded action. -/
theorem rawGraded_rawWord (σ : Equiv.Perm (Fin l)) (p : FreeAlgebra k (Gen (lam ∘ ⇑σ) ν))
    (y : Raw lam ν →₀ k) :
    rawGraded lam ν C pair Q w σ (rawWord p y) =
      gradedContextAction C Q w σ (StendhalAlgebra.mk Q (lam ∘ ⇑σ) p)
        (rawGraded lam ν C pair Q w σ y) := by
  classical
  induction p using FreeAlgebra.induction generalizing y with
  | grade0 r => simp
  | grade1 g =>
    refine LinearMap.congr_fun (raw_ext (f := rawGraded lam ν C pair Q w σ ∘ₗ
      rawWord (FreeAlgebra.ι k g)) (g := gradedContextAction C Q w σ
        (StendhalAlgebra.mk Q (lam ∘ ⇑σ) (FreeAlgebra.ι k g)) ∘ₗ
          rawGraded lam ν C pair Q w σ) fun ⟨a, D, b⟩ => ?_) y
    have hg := StendhalAlgebra.gen_mem_grading Q (lam ∘ ⇑σ) C.pairing (fun i => (C.d i : ℤ)) g
    have e : StendhalAlgebra.decomposeHom hQ.out (CartanPairing.pairing_self C)
        (StendhalAlgebra.mk Q (lam ∘ ⇑σ) (FreeAlgebra.ι k g)) =
        DirectSum.of _ _ ⟨_, hg⟩ :=
      (StendhalAlgebra.decomposeOf_of_mem hQ.out (CartanPairing.pairing_self C) (AlgHom.id k _)
        (StendhalAlgebra.gen_mem_grading Q _ _ _) hg).2.trans (StendhalAlgebra.homPart_of_mem hg)
    simp only [LinearMap.comp_apply, gradedContextAction, AlgHom.comp_apply, e]
    rw [rawGraded, Finsupp.linearCombination_single, one_smul]
    erw [DirectSum.toAddMonoid_of]
    show _ = shift _ (contextAction Q w σ _) _
    rw [shift_single]
    have ha : contextAction Q w σ (StendhalAlgebra.mk Q (lam ∘ ⇑σ) (FreeAlgebra.ι k g))
        (Submodule.Quotient.mk (Finsupp.single (a, D, b) 1)) =
        Submodule.Quotient.mk (rawGen g (Finsupp.single (a, D, b) 1)) := by
      unfold contextAction StendhalAlgebra.mk
      erw [RingQuot.liftAlgHom_mkAlgHom_apply]
      exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun (FreeAlgebra.lift_ι_apply _ _) _)
    erw [ha]
    rw [rawWord, FreeAlgebra.lift_ι_apply]
    simp only [rawGen, Finsupp.linearCombination_single, one_smul]
    by_cases hb : b = (genBottom g).relabel lam
    · simp only [if_pos hb]
      rw [Finsupp.linearCombination_single, one_smul, stackDegree_append,
        redPerm_map_inl, mul_one, stackDegree_genPieces, add_comm]
    · simp [hb]
  | mul p q hp hq => rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      hp, hq]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

variable (lam ν) in
/-- A diagram of `B̃̃_w` placed in its degree, in `B̃_w`. -/
noncomputable def placeSpan : WStendhalModule k lam w ν →ₗ[k] A →₀ LocalWQuotient Q lam w ν :=
  Finsupp.linearCombination k fun x : WStendhalModule.Index lam w ν =>
    Finsupp.single (pairDegree C pair x.2.2) (LocalWQuotient.mk (WStendhalModule.of x))

omit hQ in
/-- A list of pieces goes to its class, placed in its degree. -/
theorem placeSpan_toSpan (x : Raw lam ν) :
    placeSpan lam ν C pair Q w (toSpan w (Finsupp.single x 1)) =
      Finsupp.single (stackDegree C pair 1 x.2.1)
        (LocalWQuotient.mk (toSpan w (Finsupp.single x 1))) := by
  by_cases h : IsStack x.2.1 x.1 x.2.2 ∧ IsReducedFor w x.2.1
  · obtain ⟨a, D, b⟩ := x
    rw [toSpan_of h.1 h.2]
    exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  · rw [toSpan_of_not h, map_zero, map_zero, Finsupp.single_zero]

/-- Placing by degree is zero on the local relations. -/
theorem localRelationSpan_le_ker_placeSpan :
    localRelationSpan Q lam w ν ≤ (placeSpan lam ν C pair Q w).ker := by
  classical
  refine Submodule.span_le.2 ?_
  rintro y (⟨u, t, x, p, q, h, rfl⟩ | ⟨u, D, p, q, s, t, h, rfl⟩)
  · let G : (A →₀ ((Raw lam ν →₀ k) ⧸ contextKer lam ν Q w (redPerm u))) →ₗ[k]
        A →₀ LocalWQuotient Q lam w ν :=
      Finsupp.lsum k fun z => Finsupp.lsingle (stackDegree C pair 1 u + z) ∘ₗ
        (contextKer lam ν Q w (redPerm u)).liftQ
          (LocalWQuotient.mk ∘ₗ toSpan w ∘ₗ prepend u t) (fun v hv => by
            simp only [contextKer, Submodule.mem_iInf, Submodule.mem_comap] at hv
            exact (Submodule.Quotient.mk_eq_zero _).2 (hv ⟨u, rfl⟩ t))
    have key : placeSpan lam ν C pair Q w ∘ₗ toSpan w ∘ₗ prepend u t =
        G ∘ₗ rawGraded lam ν C pair Q w (redPerm u) := by
      refine raw_ext fun ⟨a, D, b⟩ => ?_
      simp only [LinearMap.comp_apply, rawGraded, Finsupp.linearCombination_single, one_smul, G,
        Finsupp.lsum_single, Finsupp.lsingle_apply]
      erw [Submodule.liftQ_apply]
      simp only [LinearMap.comp_apply, prepend, Finsupp.linearCombination_single, one_smul]
      split_ifs
      · rw [placeSpan_toSpan, stackDegree_append, one_mul]
      · simp
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, map_sub, map_sub, map_sub,
      sub_eq_zero]
    have e : ∀ v, placeSpan lam ν C pair Q w (toSpan w (prepend u t v)) =
        G (rawGraded lam ν C pair Q w (redPerm u) v) := LinearMap.congr_fun key
    rw [e, e, rawGraded_rawWord, rawGraded_rawWord,
      show StendhalAlgebra.mk Q (lam ∘ ⇑(redPerm u)) p =
        StendhalAlgebra.mk Q (lam ∘ ⇑(redPerm u)) q from RingQuot.mkAlgHom_rel k h]
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_sub, placeSpan_toSpan, placeSpan_toSpan,
      sub_eq_zero]
    have e : LocalWQuotient.mk (Q := Q) (toSpan (k := k) w (Finsupp.single (s, u ++ p ++ D, t) 1)) =
        LocalWQuotient.mk (toSpan w (Finsupp.single (s, u ++ q ++ D, t) 1)) := by
      refine (Submodule.Quotient.eq _).2 ?_
      rw [← map_sub]
      exact Submodule.subset_span (Or.inr ⟨u, D, p, q, s, t, h, rfl⟩)
    by_cases hv : (IsStack (u ++ p ++ D) s t) ∨ (IsStack (u ++ q ++ D) s t)
    · have hd := crossingMove_degree C pair (redPerm u) h (hv.imp
        (fun hh x hx => hh.isValid (by simp [hx])) (fun hh x hx => hh.isValid (by simp [hx])))
      rw [e]
      simp only [stackDegree_append, redPerm_append, one_mul, hd.1, hd.2]
    · rw [not_or] at hv
      rw [toSpan_of_not (fun h => hv.1 h.1), toSpan_of_not (fun h => hv.2 h.1)]
      simp

end WStendhalDiagram

namespace BraidingBimodule

open WStendhalDiagram (pairDegree stackDegree toSpan placeSpan)
open scoped TensorProduct

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ} {A : Type*} [AddCommGroupWithOne A]
  (C : QuantumGroup.CartanDatum I) (pair : Fin l → Fin l → A)
  (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin l → I → ℕ) (w : Equiv.Perm (Fin l))
  (ν : Multiset I)

variable {C pair Q lam w ν}

/-- A valid list of pieces gives an element of its degree. -/
theorem mk_toSpan_mem_deg (x : WStendhalDiagram.Raw lam ν) :
    mk Q lam w ν (LocalWQuotient.mk (toSpan w (Finsupp.single x 1))) ∈
      degreePiece Q lam w ν (fun x => WStendhalDiagram.pairDegree C pair x.2.2) (stackDegree C pair 1 x.2.1) := by
  classical
  rw [WStendhalDiagram.toSpan_single]
  split_ifs with h
  · exact Submodule.subset_span ⟨_, rfl, rfl⟩
  · simp

/-- Induction along linear combinations of classes of diagrams. -/
theorem induction_mk {P : BraidingBimodule Q lam w ν → Prop} (x : BraidingBimodule Q lam w ν)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ y (c : k), P (c • mk Q lam w ν (LocalWQuotient.mk (WStendhalModule.of y)))) : P x := by
  obtain ⟨x, rfl⟩ : ∃ v, mk Q lam w ν (LocalWQuotient.mk v) = x := by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨v, rfl⟩
  induction x using WStendhalModule.induction_linear with
  | zero => simpa using zero
  | add a b ha hb => rw [map_add, map_add]; exact add _ _ ha hb
  | smul y c => rw [map_smul, map_smul]; exact smul y c

section

variable [Fact (KLRAlgebra.IsHomogeneous C.pairing Q)]

variable (C pair Q lam w ν) in
/-- The components of an element of the quotient of `B̃_w` by the violated diagrams. -/
noncomputable def componentsAux :
    (LocalWQuotient Q lam w ν ⧸ LocalWQuotient.violated Q lam w ν) →ₗ[k]
      A →₀ BraidingBimodule Q lam w ν :=
  Submodule.liftQ (LocalWQuotient.violated Q lam w ν)
    (Finsupp.mapRange.linearMap (mk Q lam w ν) ∘ₗ
      (Submodule.liftQ _ (placeSpan lam ν C pair Q w)
        (WStendhalDiagram.localRelationSpan_le_ker_placeSpan C pair Q w) :
          LocalWQuotient Q lam w ν →ₗ[k] A →₀ LocalWQuotient Q lam w ν)) (by
    rintro _ ⟨v, hv, rfl⟩
    rw [LinearMap.mem_ker]
    refine (?_ : WStendhalDiagram.violatedSubmodule k lam w ν ≤
      ((Finsupp.mapRange.linearMap (mk Q lam w ν)) ∘ₗ placeSpan lam ν C pair Q w).ker) hv
    refine Submodule.span_le.2 ?_
    rintro y ⟨s, t, D, h, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
      WStendhalDiagram.placeSpan_toSpan, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single]
    have : mk Q lam w ν (LocalWQuotient.mk (toSpan w (Finsupp.single (s, D, t) 1))) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨_, Submodule.subset_span ⟨s, t, D, h, rfl⟩, rfl⟩
    rw [this, Finsupp.single_zero])

variable (C pair Q lam w ν) in
/-- An element of `B_w` as the formal sum of its components. -/
noncomputable def components :
    BraidingBimodule Q lam w ν →ₗ[k] A →₀ BraidingBimodule Q lam w ν where
  toFun x := componentsAux C pair Q lam w ν x
  map_add' x y := map_add (componentsAux C pair Q lam w ν) x y
  map_smul' r x := by
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective (LocalWQuotient.violatedSubbimodule Q lam w ν) x
    obtain ⟨y', rfl⟩ : ∃ y' : LocalWQuotient Q lam w ν, mk Q lam w ν y' = x := ⟨y, hy⟩
    exact (congrArg (componentsAux C pair Q lam w ν) ((mk Q lam w ν).map_smul r y').symm).trans
      (map_smul (componentsAux C pair Q lam w ν) r (Submodule.Quotient.mk y'))

/-- The components of the class of a diagram. -/
theorem components_mk (x : WStendhalModule.Index lam w ν) :
    components C pair Q lam w ν (mk Q lam w ν (LocalWQuotient.mk (WStendhalModule.of x))) =
      Finsupp.single (pairDegree C pair x.2.2) (mk Q lam w ν (LocalWQuotient.mk (WStendhalModule.of x))) := by
  show Finsupp.mapRange.linearMap (mk Q lam w ν) (placeSpan lam ν C pair Q w
    (WStendhalModule.of x)) = _
  rw [show placeSpan lam ν C pair Q w (WStendhalModule.of x) = Finsupp.single (pairDegree C pair x.2.2)
      (LocalWQuotient.mk (WStendhalModule.of x)) from
    (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)]
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]

/-- An element of degree `z` is its only component. -/
theorem components_of_mem {z : A} {x : BraidingBimodule Q lam w ν}
    (hx : x ∈ degreePiece Q lam w ν (fun x => WStendhalDiagram.pairDegree C pair x.2.2) z) :
    components C pair Q lam w ν x = Finsupp.single z x := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨y, rfl, rfl⟩ := h
    exact components_mk y
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, Finsupp.single_add]
  | smul r x _ hx => rw [map_smul, hx, Finsupp.smul_single]

/-- `B_w` is the internal direct sum of its pieces. -/
theorem isInternal_deg [DecidableEq A] :
    DirectSum.IsInternal fun z => (degreePiece Q lam w ν (fun x => WStendhalDiagram.pairDegree C pair x.2.2) z).toAddSubgroup := by
  refine IdemModule.isInternal_of_proj _
    (fun z => ((Finsupp.lapply z).comp (components C pair Q lam w ν)).toAddMonoidHom)
    (fun z x => ?_) (fun z x hx => ?_) (fun i j hij x hx => ?_) (fun x => ?_)
  · show components C pair Q lam w ν x z ∈ degreePiece Q lam w ν (fun x => WStendhalDiagram.pairDegree C pair x.2.2) z
    induction x using induction_mk with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | smul y c =>
      rw [map_smul, components_mk, Finsupp.smul_apply, Finsupp.single_apply]
      refine Submodule.smul_mem _ c ?_
      split_ifs with h
      · exact Submodule.subset_span ⟨y, h, rfl⟩
      · simp
  · show components C pair Q lam w ν x z = x
    rw [components_of_mem hx, Finsupp.single_eq_same]
  · show components C pair Q lam w ν x j = 0
    rw [components_of_mem hx, Finsupp.single_eq_of_ne hij.symm]
  · refine ⟨(components C pair Q lam w ν x).support, ?_⟩
    have e : Finsupp.lsum k (fun _ : A => LinearMap.id) ∘ₗ components C pair Q lam w ν =
        LinearMap.id := LinearMap.ext fun x => by
      induction x using induction_mk with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | smul y c =>
        rw [map_smul, map_smul, LinearMap.comp_apply, components_mk, Finsupp.lsum_single]
    exact LinearMap.congr_fun e x

end

/-- A scalar multiple of the left factor of a tensor acts as the scalar times the tensor. -/
theorem smul_tmul_one_smul {B C : Type*} [Ring B] [Algebra k B] [Ring C] [Algebra k C]
    {M : Type*} [AddCommGroup M] [Module (B ⊗[k] C) M] (r : k) (b : B) (m : M) :
    ((r • b) ⊗ₜ[k] (1 : C)) • m = algebraMap k (B ⊗[k] C) r • (b ⊗ₜ[k] (1 : C)) • m := by
  rw [← mul_smul, ← Algebra.smul_def, TensorProduct.smul_tmul']

/-- A scalar multiple of the right factor of a tensor acts as the scalar times the tensor. -/
theorem one_tmul_smul_smul {B C : Type*} [Ring B] [Algebra k B] [Ring C] [Algebra k C]
    {M : Type*} [AddCommGroup M] [Module (B ⊗[k] C) M] (r : k) (c : C) (m : M) :
    ((1 : B) ⊗ₜ[k] (r • c)) • m = algebraMap k (B ⊗[k] C) r • ((1 : B) ⊗ₜ[k] c) • m := by
  rw [← mul_smul, ← Algebra.smul_def, TensorProduct.tmul_smul]

/-- The scalars are central. -/
theorem smul_algebraMap_smul {R : Type*} [Ring R] [Algebra k R] {M : Type*} [AddCommGroup M]
    [Module R M] (r : k) (x : R) (m : M) :
    x • algebraMap k R r • m = algebraMap k R r • x • m := by
  rw [← mul_smul, ← mul_smul, Algebra.commutes]

/-- An element of `T̃` acts at the top as its image in `T^λ`. -/
theorem mk_smul_eq (a : StendhalAlgebra Q lam ν) (m : BraidingBimodule Q lam w ν) :
    TensorProductAlgebra.mk Q lam a • m =
      (a ⊗ₜ[k] (1 : (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ)) • m := by
  have e : TensorProductAlgebra.mk Q lam a = RingQuot.mkRingHom _ a :=
    RingHom.congr_fun (RingQuot.mkAlgHom_coe k _) a
  show topHom Q lam w ν (TensorProductAlgebra.mk Q lam a) m = _
  rw [e]
  unfold topHom
  erw [RingQuot.lift_mkRingHom_apply]
  rfl

/-- An element of `T̃` acts at the bottom as its image in `T^{w·λ}`. -/
theorem op_mk_smul_eq (b : StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν) (m : BraidingBimodule Q lam w ν) :
    MulOpposite.op (TensorProductAlgebra.mk Q (lam ∘ ⇑w⁻¹) b) • m =
      ((1 : StendhalAlgebra Q lam ν) ⊗ₜ[k] MulOpposite.op b) • m := by
  have e : TensorProductAlgebra.mk Q (lam ∘ ⇑w⁻¹) b = RingQuot.mkRingHom _ b :=
    RingHom.congr_fun (RingQuot.mkAlgHom_coe k _) b
  show (bottomHom Q lam w ν (TensorProductAlgebra.mk Q (lam ∘ ⇑w⁻¹) b)).unop m = _
  rw [e]
  unfold bottomHom
  erw [RingQuot.lift_mkRingHom_apply]
  rfl

/-- The action at the top is linear in the element of the algebra. -/
theorem smul_top_smul (r : k) (a : TensorProductAlgebra Q lam ν) (m : BraidingBimodule Q lam w ν) :
    (r • a) • m = r • a • m := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k _ a
  change (r • TensorProductAlgebra.mk Q lam a) • m = r • TensorProductAlgebra.mk Q lam a • m
  rw [← map_smul, mk_smul_eq, mk_smul_eq]
  exact smul_tmul_one_smul r a m

/-- The action at the bottom is linear in the element of the algebra. -/
theorem smul_bottom_smul (r : k) (b : TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν)
    (m : BraidingBimodule Q lam w ν) :
    MulOpposite.op (r • b) • m = r • MulOpposite.op b • m := by
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective k _ b
  change MulOpposite.op (r • TensorProductAlgebra.mk Q (lam ∘ ⇑w⁻¹) b) • m =
    r • MulOpposite.op (TensorProductAlgebra.mk Q (lam ∘ ⇑w⁻¹) b) • m
  rw [← map_smul, op_mk_smul_eq, op_mk_smul_eq, MulOpposite.op_smul]
  exact one_tmul_smul_smul r (MulOpposite.op b) m

/-- The action at the top commutes with the scalars. -/
theorem top_smul_comm (r : k) (a : TensorProductAlgebra Q lam ν) (m : BraidingBimodule Q lam w ν) :
    a • r • m = r • a • m := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k _ a
  change TensorProductAlgebra.mk Q lam a • r • m = r • TensorProductAlgebra.mk Q lam a • m
  rw [mk_smul_eq, mk_smul_eq]
  exact smul_algebraMap_smul
    (R := StendhalAlgebra Q lam ν ⊗[k] (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ) r _ m

/-- The action at the bottom commutes with the scalars. -/
theorem bottom_smul_comm (r : k) (b : TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν)
    (m : BraidingBimodule Q lam w ν) :
    MulOpposite.op b • r • m = r • MulOpposite.op b • m := by
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective k _ b
  change MulOpposite.op (TensorProductAlgebra.mk Q (lam ∘ ⇑w⁻¹) b) • r • m =
    r • MulOpposite.op (TensorProductAlgebra.mk Q (lam ∘ ⇑w⁻¹) b) • m
  rw [op_mk_smul_eq, op_mk_smul_eq]
  exact smul_algebraMap_smul
    (R := StendhalAlgebra Q lam ν ⊗[k] (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ) r _ m

/-- A product at the top acts as the composite. -/
theorem top_mul_smul (a b : TensorProductAlgebra Q lam ν) (m : BraidingBimodule Q lam w ν) :
    (a * b) • m = a • b • m :=
  DFunLike.congr_fun (map_mul (topHom Q lam w ν) a b) m

/-- A product at the bottom acts as the composite in the opposite order. -/
theorem bottom_mul_smul (a b : TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν)
    (m : BraidingBimodule Q lam w ν) :
    MulOpposite.op (a * b) • m = MulOpposite.op b • MulOpposite.op a • m :=
  DFunLike.congr_fun (congrArg MulOpposite.unop (map_mul (bottomHom Q lam w ν) a b)) m

/-- The scalars act alike from both sides. -/
theorem central (r : k) (m : BraidingBimodule Q lam w ν) :
    algebraMap k (TensorProductAlgebra Q lam ν) r • m =
      MulOpposite.op (algebraMap k (TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν) r) • m := by
  have hl : (1 : TensorProductAlgebra Q lam ν) • m = m :=
    DFunLike.congr_fun (map_one (topHom Q lam w ν)) m
  have hr : MulOpposite.op (1 : TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν) • m = m :=
    DFunLike.congr_fun (congrArg MulOpposite.unop (map_one (bottomHom Q lam w ν))) m
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_top_smul, hl,
    smul_bottom_smul, hr]

/-- A generating diagram at the top acts on the class of an element by stacking. -/
theorem gen_smul_mk (g : StendhalAlgebra.Gen lam ν) (v : WStendhalModule k lam w ν) :
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g)) •
        mk Q lam w ν (LocalWQuotient.mk v) =
      mk Q lam w ν (LocalWQuotient.mk ((WStendhalModule.topValue k lam w ν).gen g v)) := by
  rw [mk_smul_eq]
  refine congrArg (mk Q lam w ν) ?_
  show LocalWQuotient.topAction Q lam w ν _
    (AlgHom.opComm (LocalWQuotient.bottomAction Q lam w ν) 1 (LocalWQuotient.mk v)) = _
  rw [map_one]
  exact (LocalWQuotient.topAction_mk _ v).trans (by rw [FreeAlgebra.lift_ι_apply])

/-- A generating diagram at the bottom acts on the class of an element by attaching it. -/
theorem op_gen_smul_mk (g : StendhalAlgebra.Gen (lam ∘ ⇑w⁻¹) ν) (v : WStendhalModule k lam w ν) :
    MulOpposite.op (TensorProductAlgebra.mk Q (lam ∘ ⇑w⁻¹)
        (StendhalAlgebra.mk Q (lam ∘ ⇑w⁻¹) (FreeAlgebra.ι k g))) •
        mk Q lam w ν (LocalWQuotient.mk v) =
      mk Q lam w ν (LocalWQuotient.mk
        (((WStendhalModule.bottomValue k lam w ν).gen g).unop v)) := by
  rw [op_mk_smul_eq]
  refine congrArg (mk Q lam w ν) ?_
  show LocalWQuotient.topAction Q lam w ν 1
    ((LocalWQuotient.bottomAction Q lam w ν _).unop (LocalWQuotient.mk v)) = _
  rw [map_one]
  exact (LocalWQuotient.bottomAction_mk _ v).trans (by rw [FreeAlgebra.lift_ι_apply])

/-- A generating diagram at the top raises the degree by its degree. -/
theorem gen_smul_mem_deg (g : StendhalAlgebra.Gen lam ν) {z : A}
    {y : BraidingBimodule Q lam w ν} (hy : y ∈ degreePiece Q lam w ν (fun x => WStendhalDiagram.pairDegree C pair x.2.2) z) :
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g)) • y ∈
      degreePiece Q lam w ν (fun x => WStendhalDiagram.pairDegree C pair x.2.2)
        ((StendhalAlgebra.genDegree C.pairing (fun i => (C.d i : ℤ)) lam g : A) + z) := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add p q _ _ hp hq => rw [smul_add]; exact add_mem hp hq
  | smul r p _ hp =>
    rw [top_smul_comm]
    exact Submodule.smul_mem _ r hp
  | mem y h =>
    obtain ⟨⟨b, t, D⟩, hD, rfl⟩ := h
    induction D using Quot.ind with
    | mk D =>
      rw [gen_smul_mk, ← show toSpan (k := k) w (Finsupp.single (b.relabel lam, D.1, t) 1) =
          WStendhalModule.of ⟨b, t, Quot.mk _ D⟩ from
          (WStendhalDiagram.toSpan_of D.2.1 D.2.2).trans rfl,
        show ((WStendhalModule.topValue k lam w ν).gen g) (toSpan w
            (Finsupp.single (b.relabel lam, D.1, t) 1)) = _ from
          LinearMap.congr_fun (WStendhalDiagram.topGen_comp_toSpan g) _, LinearMap.comp_apply,
        WStendhalDiagram.rawGen, Finsupp.linearCombination_single, one_smul]
      split_ifs
      · have h := mk_toSpan_mem_deg (C := C) (pair := pair) (Q := Q) (w := w)
          (b.relabel lam, (WStendhalDiagram.genPieces lam g).map Sum.inl ++ D.1,
            (StendhalAlgebra.genTop g).relabel lam)
        rwa [WStendhalDiagram.stackDegree_append, WStendhalDiagram.redPerm_map_inl, mul_one,
          show stackDegree C pair 1 ((WStendhalDiagram.genPieces lam g).map Sum.inl) = _ from
            WStendhalDiagram.stackDegree_genPieces C pair 1 g,
          show stackDegree C pair 1 D.1 = z from hD] at h
      · simp

/-- A generating diagram at the bottom raises the degree by its degree. -/
theorem op_gen_smul_mem_deg (g : StendhalAlgebra.Gen (lam ∘ ⇑w⁻¹) ν) {z : A}
    {y : BraidingBimodule Q lam w ν} (hy : y ∈ degreePiece Q lam w ν (fun x => WStendhalDiagram.pairDegree C pair x.2.2) z) :
    MulOpposite.op (TensorProductAlgebra.mk Q (lam ∘ ⇑w⁻¹)
        (StendhalAlgebra.mk Q (lam ∘ ⇑w⁻¹) (FreeAlgebra.ι k g))) • y ∈
      degreePiece Q lam w ν (fun x => WStendhalDiagram.pairDegree C pair x.2.2) (z +
        (StendhalAlgebra.genDegree C.pairing (fun i => (C.d i : ℤ)) (lam ∘ ⇑w⁻¹) g : A)) := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add p q _ _ hp hq => rw [smul_add]; exact add_mem hp hq
  | smul r p _ hp =>
    rw [bottom_smul_comm]
    exact Submodule.smul_mem _ r hp
  | mem y h =>
    obtain ⟨⟨b, t, D⟩, hD, rfl⟩ := h
    induction D using Quot.ind with
    | mk D =>
      rw [op_gen_smul_mk, ← show toSpan (k := k) w (Finsupp.single (b.relabel lam, D.1, t) 1) =
          WStendhalModule.of ⟨b, t, Quot.mk _ D⟩ from
          (WStendhalDiagram.toSpan_of D.2.1 D.2.2).trans rfl,
        show ((WStendhalModule.bottomValue k lam w ν).gen g).unop (toSpan w
            (Finsupp.single (b.relabel lam, D.1, t) 1)) = _ from
          LinearMap.congr_fun (WStendhalDiagram.bottomGen_comp_toSpan g) _, LinearMap.comp_apply,
        WStendhalDiagram.rawGenBottom, Finsupp.linearCombination_single, one_smul]
      split_ifs
      · have h := mk_toSpan_mem_deg (C := C) (pair := pair) (Q := Q) (w := w)
          ((StendhalAlgebra.genBottom g).relabel lam,
            D.1 ++ (WStendhalDiagram.genPieces lam g).map Sum.inl, t)
        rwa [WStendhalDiagram.stackDegree_append, one_mul, D.2.2.1,
          WStendhalDiagram.stackDegree_genPieces C pair w⁻¹ g,
          show stackDegree C pair 1 D.1 = z from hD] at h
      · simp

/-- A homogeneous element of `T^λ` at the top raises the degree by its degree. -/
theorem smul_mem_deg {n : ℤ} {a : TensorProductAlgebra Q lam ν}
    (ha : a ∈ TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν n) {z : A}
    {x : BraidingBimodule Q lam w ν} (hx : x ∈ degreePiece Q lam w ν (fun x => WStendhalDiagram.pairDegree C pair x.2.2) z) :
    a • x ∈ degreePiece Q lam w ν (fun x => WStendhalDiagram.pairDegree C pair x.2.2) ((n : A) + z) := by
  obtain ⟨b, hb, rfl⟩ := ha
  induction hb using Submodule.span_induction generalizing z x with
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, add_smul]; exact add_mem (hp hx) (hq hx)
  | smul r p _ hp =>
    rw [map_smul, smul_top_smul]
    exact Submodule.smul_mem _ r (hp hx)
  | mem b h =>
    obtain ⟨v, rfl, rfl⟩ := h
    clear b
    induction v generalizing z x with
    | nil => simpa using hx
    | cons g v ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, AlgHom.toLinearMap_apply, map_mul,
        Int.cast_add]
      rw [add_assoc]
      rw [top_mul_smul]
      exact gen_smul_mem_deg g (ih hx)

/-- A homogeneous element of `T^{w·λ}` at the bottom raises the degree by its degree. -/
theorem op_smul_mem_deg {n : ℤ} {a : TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν}
    (ha : a ∈ TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q (lam ∘ ⇑w⁻¹) ν n)
    {z : A} {x : BraidingBimodule Q lam w ν} (hx : x ∈ degreePiece Q lam w ν (fun x => WStendhalDiagram.pairDegree C pair x.2.2) z) :
    MulOpposite.op a • x ∈ degreePiece Q lam w ν (fun x => WStendhalDiagram.pairDegree C pair x.2.2) (z + (n : A)) := by
  obtain ⟨b, hb, rfl⟩ := ha
  induction hb using Submodule.span_induction generalizing z x with
  | zero =>
    rw [map_zero, show MulOpposite.op (0 : TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν) • x = 0 from
      DFunLike.congr_fun (congrArg MulOpposite.unop (map_zero (bottomHom Q lam w ν))) x]
    exact zero_mem _
  | add p q _ _ hp hq =>
    rw [map_add, MulOpposite.op_add, add_smul]; exact add_mem (hp hx) (hq hx)
  | smul r p _ hp =>
    rw [map_smul, smul_bottom_smul]
    exact Submodule.smul_mem _ r (hp hx)
  | mem b h =>
    obtain ⟨v, rfl, rfl⟩ := h
    clear b
    induction v generalizing z x with
    | nil => simpa using hx
    | cons g v ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, AlgHom.toLinearMap_apply, map_mul,
        Int.cast_add]
      rw [← add_assoc]
      rw [bottom_mul_smul]
      exact ih (op_gen_smul_mem_deg g hx)

/-- The scalars keep each degree. -/
theorem algebraMap_smul_mem_deg (r : k) {z : A} {x : BraidingBimodule Q lam w ν}
    (hx : x ∈ degreePiece Q lam w ν (fun x => WStendhalDiagram.pairDegree C pair x.2.2) z) :
    algebraMap k (TensorProductAlgebra Q lam ν) r • x ∈ degreePiece Q lam w ν (fun x => WStendhalDiagram.pairDegree C pair x.2.2) z := by
  have hl : (1 : TensorProductAlgebra Q lam ν) • x = x :=
    DFunLike.congr_fun (map_one (topHom Q lam w ν)) x
  rw [Algebra.algebraMap_eq_smul_one, smul_top_smul, hl]
  exact Submodule.smul_mem _ r hx

end BraidingBimodule

end KLR
