/-
The antipode of the Borel algebra.
-/
import Canon.Lemmas.GarsideBaxter.Loop.AffineDatum
import Canon.Lemmas.GarsideBaxter.Loop.BorelPair
import Canon.Lemmas.QuantumGroup.Reducibility.WordsReverse

/-!
# Antipode and scalings of the Borel algebra

The hypothesis is that the linear relations between normal words lie componentwise in the radical
of the form of the affine datum and that this radical evaluates to zero.  As the radical is graded
and stable under reversal of words, the universal property then gives the maps below.

## Main statements

* `GarsideBaxter.Borel.exists_nodeScale`: rescalings of the letters extend to endomorphisms.
* `GarsideBaxter.Borel.exists_antipode`: the antipode, with `S e = -k⁻¹ e`.
* `GarsideBaxter.Borel.exists_antipode_generators`: the same on the generators.
-/

open QuantumGroup QuantumGroup.QuantumAffine MulOpposite

namespace GarsideBaxter.Borel

open Transfer Presentation Finsupp QuantumGroup.Words

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The linear relations between the normal words are exactly, componentwise, the radical. -/
structure HasRadicalKernel (D : CartanDatum (Option I))
    (p : {p : List I × I // IsHighestRootPath C p.1 p.2}) : Prop where
  /-- A combination that vanishes lies componentwise in the radical. -/
  mem_radical : ∀ x : (I → ℤ) →₀ List (Option I) →₀ ℂ,
    normalEval (nodeLetter (q := q) p) (torus C q) x = 0 → ∀ μ, x μ ∈ Words.radical q D
  /-- The radical evaluates to zero. -/
  eval_eq_zero : ∀ s ∈ Words.radical q D, Words.eval (nodeLetter (q := q) p) s = 0

section words

variable {k J A : Type*} [Field k] [Ring A] [Algebra k A]

/-- A linear map kills an element if it kills its weight components. -/
theorem map_eq_zero_of_comp (f : (List J →₀ k) →ₗ[k] A) {x : List J →₀ k}
    (h : ∀ ν, f (Words.comp ν x) = 0) : f x = 0 := by
  classical
  have hx : x = ∑ ν ∈ x.support.image (fun w : List J => (w : Multiset J)), Words.comp ν x := by
    ext w
    rw [Finsupp.finsetSum_apply]
    simp only [show ∀ ν, Words.comp ν x w = if (w : Multiset J) = ν then x w else 0 from
      fun ν => Finsupp.filter_apply _ x w, Finset.sum_ite_eq]
    split_ifs with hw
    · rfl
    · by_contra hne
      exact hw (Finset.mem_image.2 ⟨w, Finsupp.mem_support_iff.2 hne, rfl⟩)
  rw [hx, map_sum]
  exact Finset.sum_eq_zero fun ν _ => h ν

/-- Two linear maps agree on a weight space if they agree on its words. -/
theorem map_eq_of_mem_wt {f g : (List J →₀ k) →ₗ[k] A} {ν : Multiset J} {x : List J →₀ k}
    (hx : x ∈ Words.wt k ν)
    (h : ∀ w : List J, (w : Multiset J) = ν → f (single w 1) = g (single w 1)) : f x = g x := by
  refine (sub_eq_zero.1 ?_)
  rw [← LinearMap.sub_apply]
  refine LinearMap.mem_ker.1 (?_ : x ∈ LinearMap.ker (f - g))
  refine Submodule.span_le.2 ?_ hx
  rintro _ ⟨w, hw, rfl⟩
  simp [h w hw]

end words

variable {D : CartanDatum (Option I)} {p : {p : List I × I // IsHighestRootPath C p.1 p.2}}

/-- **Universal property of the Borel algebra**: a weight pair for the affine pairing whose words
kill the radical is the image of the letters and the torus under exactly one algebra map. -/
theorem HasRadicalKernel.existsUnique_hom (hK : HasRadicalKernel (q := q) D p)
    (hpath : PathsProportional C q) {A : Type*} [Ring A] [Algebra ℂ A] {E : Option I → A}
    {G : (I → ℤ) → A}
    (H : IsWeightPair (fun o μ => (pairQ C q μ (Loop.affineRoot C o) : ℂ)) E G)
    (hS : ∀ s ∈ Words.radical q D, Words.eval E s = 0) :
    ∃! φ : borel C q →ₐ[ℂ] A, (∀ o, φ (nodeLetter p o) = E o) ∧ ∀ μ, φ (torus C q μ) = G μ :=
  Presentation.existsUnique_algHom (adjoin_node_eq_top hpath p) (isWeightPair_node p)
    hK.mem_radical H hS

/-- A rescaling of the letters extends to an endomorphism. -/
theorem exists_nodeScale (hK : HasRadicalKernel (q := q) D p) (hpath : PathsProportional C q)
    (c : Option I → ℂ) :
    ∃ φ : borel C q →ₐ[ℂ] borel C q,
      (∀ o, φ (nodeLetter p o) = c o • nodeLetter p o) ∧ ∀ μ, φ (torus C q μ) = torus C q μ := by
  have h := isWeightPair_node (q := q) p
  refine (hK.existsUnique_hom hpath (E := fun o => c o • nodeLetter p o) (G := torus C q)
    ⟨h.g_zero, h.g_add, fun μ o => by rw [mul_smul_comm, h.g_e, smul_mul_assoc, smul_comm]⟩
    fun s hs => map_eq_zero_of_comp _ fun ν => ?_).exists
  have heq : Words.eval (fun o => c o • nodeLetter (q := q) p o) (Words.comp ν s) =
      ((ν.map c).prod • Words.eval (nodeLetter (q := q) p)) (Words.comp ν s) := by
    refine map_eq_of_mem_wt (Words.comp_mem_wt ν s) fun w hw => ?_
    rw [← hw, LinearMap.smul_apply, eval_single, eval_single, one_smul, one_smul,
      Multiset.map_coe, Multiset.prod_coe]
    clear hw
    induction w with
    | nil => simp
    | cons o w ih =>
      simp only [List.map_cons, List.prod_cons, ih, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [mul_comm (c o)]
  rw [heq, LinearMap.smul_apply, hK.eval_eq_zero _ (Words.comp_mem_radical q D ν hs), smul_zero]

/-- The exponent that collects the reordering in the antipode of a word. -/
noncomputable def antipodeScalar (C : CartanDatum I) (q : ℂˣ) : List (Option I) → ℂ
  | [] => 1
  | o :: w =>
    -((pairQ C q (Loop.affineRoot C o) (w.map (Loop.affineRoot C)).sum : ℂ) * antipodeScalar C q w)

/-- The scalar depends only on the letters with multiplicities. -/
theorem antipodeScalar_perm {v w : List (Option I)} (h : v.Perm w) :
    antipodeScalar C q v = antipodeScalar C q w := by
  induction h with
  | nil => rfl
  | cons o h ih => rw [antipodeScalar, antipodeScalar, ih, (h.map _).sum_eq]
  | swap a b w =>
    simp only [antipodeScalar, List.map_cons, List.sum_cons, pairQ_add_right, Units.val_mul]
    rw [pairQ_comm (Loop.affineRoot C a) (Loop.affineRoot C b)]
    ring
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- The value of the antipode on a word. -/
theorem prod_reverse_map_antipode (w : List (Option I)) :
    (w.reverse.map fun o => -(torus C q (-Loop.affineRoot C o) * nodeLetter p o)).prod =
      antipodeScalar C q w •
        (torus C q (-(w.map (Loop.affineRoot C)).sum) * (w.reverse.map (nodeLetter p)).prod) := by
  induction w with
  | nil => simp [antipodeScalar]
  | cons o w ih =>
    set h := isWeightPair_node (q := q) p
    have hmove : (w.reverse.map (nodeLetter p)).prod * torus C q (-Loop.affineRoot C o) =
        (pairQ C q (Loop.affineRoot C o) (w.map (Loop.affineRoot C)).sum : ℂ) •
          (torus C q (-Loop.affineRoot C o) * (w.reverse.map (nodeLetter p)).prod) := by
      have hc : ((w.reverse.map fun j =>
            (pairQ C q (-Loop.affineRoot C o) (Loop.affineRoot C j) : ℂ)).prod) =
          ((pairQ C q (Loop.affineRoot C o) (w.map (Loop.affineRoot C)).sum)⁻¹ : ℂˣ) := by
        clear ih h
        rw [List.map_reverse, List.prod_reverse, ← pairQ_neg_left]
        induction w with
        | nil => simp
        | cons b w ih => simp [pairQ_add_right, ih]
      rw [h.g_mul_prod (-Loop.affineRoot C o) w.reverse, hc, smul_smul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, one_smul]
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, antipodeScalar, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, List.map_cons, List.sum_cons]
    rw [mul_neg, smul_mul_assoc, neg_smul, mul_assoc, ← mul_assoc (List.prod _), hmove,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc (torus C q _),
      ← mul_assoc (torus C q _),
      torus_mul_torus, neg_add_rev, mul_assoc, mul_comm (antipodeScalar C q w)]

/-- **The antipode**: the algebra isomorphism with the opposite algebra that inverts the torus
and sends each letter `e_o` to `-k_o⁻¹ e_o`. -/
theorem exists_antipode (hK : HasRadicalKernel (q := q) D p) (hpath : PathsProportional C q) :
    ∃ S : borel C q ≃ₐ[ℂ] (borel C q)ᵐᵒᵖ,
      (∀ μ, S (torus C q μ) = op (torus C q (-μ))) ∧
        ∀ o, S (nodeLetter p o) = op (-(torus C q (-Loop.affineRoot C o) * nodeLetter p o)) := by
  set h := isWeightPair_node (q := q) p
  set E : Option I → (borel C q)ᵐᵒᵖ :=
    fun o => op (-(torus C q (-Loop.affineRoot C o) * nodeLetter p o))
  have H : IsWeightPair (fun o μ => (pairQ C q μ (Loop.affineRoot C o) : ℂ)) E
      (fun μ => op (torus C q (-μ))) := by
    refine ⟨by simp, fun μ ν => by simp [← op_mul, torus_mul_torus, add_comm], fun μ o => ?_⟩
    simp only [E, ← op_mul, ← op_smul]
    rw [mul_neg, neg_mul, smul_neg]
    congr 2
    rw [← mul_assoc, torus_mul_torus, add_comm (-μ), ← torus_mul_torus, mul_assoc, mul_assoc,
      h.g_e (-μ) o, mul_smul_comm, smul_smul, pairQ_neg_left, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_smul]
  have hS : ∀ s ∈ Words.radical q D, Words.eval E s = 0 := by
    intro s hs
    refine map_eq_zero_of_comp _ fun ν => ?_
    obtain ⟨v, rfl⟩ := Quot.exists_rep ν
    have heq : Words.eval E (Words.comp (Quot.mk _ v) s) =
        ((opLinearEquiv ℂ).toLinearMap.comp ((antipodeScalar C q v •
          LinearMap.mulLeft ℂ (torus C q (-(v.map (Loop.affineRoot C)).sum))).comp
            ((Words.eval (nodeLetter (q := q) p)).comp Words.rev)))
        (Words.comp (Quot.mk _ v) s) := by
      refine map_eq_of_mem_wt (Words.comp_mem_wt _ s) fun w hw => ?_
      have hperm : w.Perm v := Multiset.coe_eq_coe.1 hw
      have hop : (w.map E).prod =
          op ((w.reverse.map fun o =>
            -(torus C q (-Loop.affineRoot C o) * nodeLetter p o)).prod) := by
        rw [op_list_prod, List.map_map, List.map_reverse, List.reverse_reverse]
        rfl
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Words.rev_single,
        eval_single, eval_single, one_smul, one_smul, hop, prod_reverse_map_antipode,
        antipodeScalar_perm hperm, (hperm.map _).sum_eq, LinearMap.smul_apply,
        LinearMap.mulLeft_apply]
      rfl
    rw [heq]
    simp [hK.eval_eq_zero _ (Words.rev_mem_radical q D (Words.comp_mem_radical q D _ hs))]
  obtain ⟨S, hSe, hSg⟩ := (hK.existsUnique_hom hpath H hS).exists
  obtain ⟨P, hPe, hPg⟩ := exists_nodeScale hK hpath
    fun o => (pairQ C q (Loop.affineRoot C o) (Loop.affineRoot C o) : ℂ)
  have hSS : ∀ o, unop (S (unop (S (nodeLetter p o)))) =
      ((pairQ C q (Loop.affineRoot C o) (Loop.affineRoot C o))⁻¹ : ℂˣ) •
        nodeLetter (q := q) p o := by
    intro o
    rw [hSe, unop_op, map_neg, map_mul, hSe, hSg, neg_neg, unop_neg, unop_mul, unop_op, unop_op,
      neg_mul, neg_neg, h.g_e, ← pairQ_neg_left, smul_mul_assoc, mul_assoc, torus_mul_torus,
      neg_add_cancel, torus_zero, mul_one]
    rfl
  have hSSg : ∀ μ, unop (S (unop (S (torus C q μ)))) = torus C q μ := fun μ => by simp [hSg]
  let SS : borel C q →ₐ[ℂ] borel C q :=
    (AlgEquiv.opOp ℂ (borel C q)).symm.toAlgHom.comp ((AlgHom.op S).comp S)
  have hSSapply : ∀ b, SS b = unop (S (unop (S b))) := fun b => rfl
  have h₁ : P.comp SS = AlgHom.id ℂ _ := by
    refine node_hom_ext hpath p (fun o => ?_) (fun μ => by simp [hSSapply, hSSg, hPg])
    rw [AlgHom.comp_apply, hSSapply, hSS, Units.smul_def, map_smul, hPe, smul_smul,
      Units.inv_mul, one_smul, AlgHom.id_apply]
  have h₂ : SS.comp P = AlgHom.id ℂ _ := by
    refine node_hom_ext hpath p (fun o => ?_) (fun μ => by simp [hSSapply, hSSg, hPg])
    rw [AlgHom.comp_apply, hPe, map_smul, hSSapply, hSS, Units.smul_def, smul_smul,
      Units.mul_inv, one_smul, AlgHom.id_apply]
  refine ⟨AlgEquiv.ofBijective S ⟨fun a b hab => ?_, fun z => ?_⟩, fun μ => hSg μ, fun o => hSe o⟩
  · have := congrArg (fun x => P (unop (S (unop x)))) hab
    simpa [← hSSapply, ← AlgHom.comp_apply, h₁] using this
  · refine ⟨unop (S (P (unop z))), unop_injective (a₁ := _) ?_⟩
    rw [← hSSapply, ← AlgHom.comp_apply, h₂, AlgHom.id_apply]

/-- The antipode on the generators `k_i^s`, `e_i` and `e_0` along every path. -/
theorem exists_antipode_generators (hK : HasRadicalKernel (q := q) D p)
    (hpath : PathsProportional C q) :
    ∃ S : borel C q ≃ₐ[ℂ] (borel C q)ᵐᵒᵖ,
      (∀ s i, S (QuantumAffine.Borel.k C q s i) = op (QuantumAffine.Borel.k C q (-s) i)) ∧
      (∀ i, S (QuantumAffine.Borel.e C q i) =
        op (-(QuantumAffine.Borel.k C q (-1) i * QuantumAffine.Borel.e C q i))) ∧
      ∀ p', S (eNought C q p') =
        op (-(QuantumAffine.Borel.kZero C q (-1) * eNought C q p')) := by
  obtain ⟨S, hg, he⟩ := exists_antipode hK hpath
  have hk : ∀ (s : ℤˣ) (o : Option I), S (nodeK C q s o) = op (nodeK C q (-s) o) := fun s o => by
    rw [nodeK_eq_torus, nodeK_eq_torus, hg, Units.val_neg, neg_smul]
  have hneg : ∀ o, torus C q (-Loop.affineRoot C o) = nodeK C q (-1) o := fun o => by
    rw [nodeK_eq_torus, Units.val_neg, Units.val_one, neg_one_smul]
  refine ⟨S, fun s i => hk s (some i), fun i => ?_, fun p' => ?_⟩
  · exact (he (some i)).trans (by rw [hneg]; rfl)
  · obtain ⟨c, hc⟩ := hpath p.1.1 p.1.2 p'.1.1 p'.1.2 p.2 p'.2
    rw [show eNought C q p' = c • nodeLetter p none from Subtype.ext hc, map_smul, he, hneg,
      mul_smul_comm, ← smul_neg, op_smul]
    rfl

end GarsideBaxter.Borel
