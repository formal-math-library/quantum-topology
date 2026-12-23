import Canon.Lemmas.KhovanovStudies.WebsterCapDegree.Passes
import Canon.Lemmas.KLR.TensorProductFlip
import Canon.Lemmas.GradedModule.SimpleQuotient

/-!
# The relations of a cap are homogeneous in the case of the source

For a reduced word of the longest element and dual labels on the two ends of a cap each relation
on the generator of the bimodule of a coevaluation is a sum of homogeneous elements of the left
ideal of the relations. So the homogeneous parts that the bimodule kills span the same ideal as
the relations themselves.

## Main statements

* `KhovanovStudies.WebsterCapDegree.component_mem_span_isCapRelation`: the parts of a relation lie
  in the left ideal of the relations.
* `KhovanovStudies.WebsterCapDegree.span_capKilled_eq`: the parts span that ideal.
-/

universe u v

namespace KhovanovStudies.WebsterCapDegree

open FoamCat.Webster KLR KLR.CupCap QuantumGroup FloerLinks.Webster.InsertDescent
open KLRAlgebra (Seq lo hi)
open KLR.StendhalAlgebra (Gen genDegree)
open scoped TensorProduct

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν g : Multiset I}

section Degrees

/-- A tensor of two homogeneous elements of graded algebras is homogeneous. -/
theorem tmul_mem {R : Type v} [CommRing R] {A B : Type*} [Ring A] [Ring B] [Algebra R A]
    [Algebra R B] {P : ℤ → Submodule R A} {P' : ℤ → Submodule R B} {i i' : ℤ} {a : A} {b : B}
    (ha : a ∈ P i) (hb : b ∈ P' i') : a ⊗ₜ[R] b ∈ Submodule.tensorGrading P P' (i + i') :=
  Submodule.tmul_mem_tensorGrading ha hb

omit [Fintype I] [DecidableEq I] in
/-- Drawn below the maximum a generating diagram keeps its degree. -/
theorem genDegree_frameGen (c : I → I → ℤ) (d : I → ℤ) (x : CapPlace lamPlus j ν)
    (y : Gen (capPair lamPlus j) g) :
    genDegree c d lamPlus (frameGen x y) = genDegree c d (capPair lamPlus j) y := by
  rcases y with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · rfl
  · show 2 * d ((insertTriple x s).seq (place x a)) = 2 * d (s.seq a)
    rw [seq_place]
  · show -c ((insertTriple x s).seq (lo (pair x a))) ((insertTriple x s).seq (hi (pair x a))) =
      -c (s.seq (lo a)) (s.seq (hi a))
    rw [lo_pair, hi_pair, seq_place, seq_place]
  all_goals
    show d ((insertTriple x s).seq (step x h).strand) *
        lamPlus (redEnd j m) ((insertTriple x s).seq (step x h).strand) =
      d (s.seq h.strand) * capPair lamPlus j m (s.seq h.strand)
    rw [strand x h, seq_place, capPair_apply]

omit [Fintype I] [DecidableEq I] in
/-- The idempotent of a frame has degree `0`. -/
theorem frameIdem_mem (x : CapPlace lamPlus j ν) :
    frameIdem g Q x ∈ grading C Q D lamPlus (ν + g) 0 := by
  classical
  rw [frameIdem, finsum_eq_sum_of_fintype]
  exact sum_mem fun s _ => idem_mem _ _ _

omit [Fintype I] [DecidableEq I] in
/-- The idempotent between the red ends has degree `0`. -/
theorem capIdem_mem (x : CapPlace lamPlus j ν) :
    capIdem C Q w x ∈ grading C Q D lamPlus (ν + capContent C w lamPlus j) 0 := by
  classical
  rw [capIdem, finsum_eq_sum_of_fintype]
  exact sum_mem fun s _ => idem_mem _ _ _

omit [Fintype I] [DecidableEq I] in
/-- A homomorphism that extends the placed diagrams keeps the degree. -/
theorem hom_mem_grading {x : CapPlace lamPlus j ν}
    {Φ : StendhalAlgebra Q (capPair lamPlus j) g →ₙₐ[k] TensorProductAlgebra Q lamPlus (ν + g)}
    (hΦ : ∀ v, Φ (StendhalAlgebra.mk Q _ v) = insertDiagram x v * frameIdem g Q x) {e : ℤ}
    {u : StendhalAlgebra Q (capPair lamPlus j) g}
    (hu : u ∈ StendhalAlgebra.grading (form C D) (symmetrizer C D) Q (capPair lamPlus j) g e) :
    Φ u ∈ grading C Q D lamPlus (ν + g) e := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨L, hL, rfl⟩ := hu
    have e₁ : (L.map fun y => StendhalAlgebra.mk Q (capPair lamPlus j) (FreeAlgebra.ι k y)).prod =
        StendhalAlgebra.mk Q _ (L.map (FreeAlgebra.ι k)).prod := by
      rw [map_list_prod, List.map_map]
      rfl
    have e₂ : insertDiagram (Q := Q) x (L.map (FreeAlgebra.ι k)).prod =
        TensorProductAlgebra.mk Q lamPlus
          ((L.map (frameGen x)).map fun y =>
            StendhalAlgebra.mk Q lamPlus (FreeAlgebra.ι k y)).prod := by
      rw [map_list_prod, map_list_prod]
      simp only [List.map_map]
      refine congrArg List.prod (List.map_congr_left fun y _ => ?_)
      show insertDiagram (Q := Q) x (FreeAlgebra.ι k y) = _
      rw [insertDiagram_eq, frameValue, AlgHom.comp_apply, frameMap, FreeAlgebra.lift_ι_apply]
      rfl
    have h := TensorProductAlgebra.mk_mem_grading Q lamPlus (form C D) (symmetrizer C D)
      (StendhalAlgebra.prod_mem_grading Q lamPlus (form C D) (symmetrizer C D)
        (L.map (frameGen x)))
    have hsum : ((L.map (frameGen x)).map (genDegree (form C D) (symmetrizer C D) lamPlus)).sum =
        e := by
      rw [List.map_map, ← hL]
      exact congrArg List.sum (List.map_congr_left fun y _ => genDegree_frameGen _ _ x y)
    rw [hsum] at h
    rw [e₁, hΦ, e₂]
    have h' := TensorProductAlgebra.mul_mem_grading Q lamPlus _ _ h (frameIdem_mem x)
    rwa [add_zero] at h'
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

omit [Fintype I] [DecidableEq I] in
/-- An element under the maximum at `x` is homogeneous when both its sides are. -/
theorem capTensor_mem {x : CapPlace lamPlus j ν}
    {a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν} {e e' : ℤ}
    {z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (ha : a ∈ grading C Q D (lamPlus ∘ gapSkip j) ν e)
    (hz : capIdem C Q w x * z ∈ grading C Q D lamPlus (ν + capContent C w lamPlus j) e') :
    capTensor C Q w a x z ∈ capGrading C Q D w lamPlus j ν (e + e') := by
  have h₁ : a * TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip j) x.triple ∈
      grading C Q D (lamPlus ∘ gapSkip j) ν e := by
    have h := TensorProductAlgebra.mul_mem_grading Q _ _ _ ha
      (idem_mem (form C D) (symmetrizer C D) x.triple)
    rwa [add_zero] at h
  exact tmul_mem h₁ (TensorProductAlgebra.flip_mem_grading Q lamPlus _ _ (form_comm C D) hz)

/-- An element below the maximum at `x`, as an additive map. -/
noncomputable def capHom (x : CapPlace lamPlus j ν) :
    TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) →+
      TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) :=
  AddMonoidHom.mk' (capTensor C Q w 1 x) fun z z' => by
    rw [capTensor, capTensor, capTensor, mul_add, map_add, TensorProduct.tmul_add]

omit [Fintype I] [DecidableEq I] in
/-- A black crossing above the cap has the same degree below it. -/
theorem idem_crossAt_outerPlace_mem {x y : CapPlace lamPlus j ν}
    {b : Fin (Multiset.card ν - 1)} (hb : x.SameSide b) :
    capIdem C Q w y *
        (crossAt Q lamPlus (outerPlace x (capContent C w lamPlus j) b) * capIdem C Q w x) ∈
      grading C Q D lamPlus (ν + capContent C w lamPlus j)
        (-form C D (x.triple.seq (lo b)) (x.triple.seq (hi b))) := by
  have hne : (b : ℕ) + 1 ≠ x.pos := hb
  have hb' := b.isLt
  let B : Fin (Multiset.card (ν + capContent C w lamPlus j) - 1) :=
    ⟨outerPlace x (capContent C w lamPlus j) b, by
      rw [Multiset.card_add, outerPlace]; split_ifs <;> omega⟩
  rw [← zero_add (-form C D _ _)]
  refine TensorProductAlgebra.mul_mem_grading Q _ _ _ (capIdem_mem y)
    (mul_capIdem_mem fun s _ _ => ?_)
  rw [← seq_outerPlace x s (B := lo B) (b := lo b) (by
      rw [KLRAlgebra.lo_val, KLRAlgebra.lo_val]),
    ← seq_outerPlace x s (B := hi B) (b := hi b) (by
      rw [KLRAlgebra.hi_val, KLRAlgebra.hi_val]
      show outerPlace x _ b + 1 = outerPlace x _ (b + 1)
      simp only [outerPlace]
      split_ifs <;> omega)]
  exact crossAt_idem_mem_grading _ _ B _

omit [Fintype I] [DecidableEq I] in
/-- A red crossing above the cap has the same degree below it. -/
theorem idem_redAt_gapSkip_mem {x y : CapPlace lamPlus j ν} {m : Fin l}
    (h : x.triple.Step m y.triple) (hpos : y.pos = x.pos)
    (s t : StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j)) :
    TensorProductAlgebra.idem Q lamPlus (insertTriple y t) * redAt Q lamPlus (gapSkip j m) *
        TensorProductAlgebra.idem Q lamPlus (insertTriple x s) ∈
      grading C Q D lamPlus (ν + capContent C w lamPlus j)
        (symmetrizer C D (x.triple.seq h.strand) *
          lamPlus (gapSkip j m) (x.triple.seq h.strand)) ∧
    TensorProductAlgebra.idem Q lamPlus (insertTriple x s) * redAt Q lamPlus (gapSkip j m) *
        TensorProductAlgebra.idem Q lamPlus (insertTriple y t) ∈
      grading C Q D lamPlus (ν + capContent C w lamPlus j)
        (symmetrizer C D (x.triple.seq h.strand) *
          lamPlus (gapSkip j m) (x.triple.seq h.strand)) := by
  have hsucc : (y.triple.kappa m : ℕ) = (x.triple.kappa m : ℕ) + 1 := h.2.1
  have hk : ((insertTriple x s).kappa (gapSkip j m) : ℕ) =
        outerPlace x (capContent C w lamPlus j) h.strand ∧
      ((insertTriple y t).kappa (gapSkip j m) : ℕ) =
        outerPlace x (capContent C w lamPlus j) h.strand + 1 := by
    show insertKappa x s (gapSkip j m) = _ ∧ insertKappa y t (gapSkip j m) = _
    simp only [outerPlace, show (h.strand : ℕ) = x.triple.kappa m from rfl]
    rcases lt_or_ge (m : ℕ) j with hm | hm
    · have h1 : (y.triple.kappa m : ℕ) ≤ y.pos := (y.2 m).1 hm
      have h2 : (gapSkip j m : ℕ) = m := by rw [gapSkip_val, if_pos hm]
      simp only [insertKappa]
      rw [dif_pos (by omega), dif_pos (by omega), if_pos (by omega)]
      simp only [h2, Fin.eta]
      exact ⟨trivial, hsucc⟩
    · have h1 : x.pos ≤ (x.triple.kappa m : ℕ) := (x.2 m).2 hm
      have h2 : (gapSkip j m : ℕ) = m + 2 := by rw [gapSkip_val, if_neg (by omega)]
      simp only [insertKappa]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        if_neg (by omega)]
      simp only [h2, Nat.add_sub_cancel, Fin.eta]
      exact ⟨trivial, by omega⟩
  have key : ∀ H : (insertTriple x s).Step (gapSkip j m) (insertTriple y t),
      symmetrizer C D ((insertTriple x s).seq H.strand) *
          lamPlus (gapSkip j m) ((insertTriple x s).seq H.strand) =
        symmetrizer C D (x.triple.seq h.strand) *
          lamPlus (gapSkip j m) (x.triple.seq h.strand) := fun H => by
    rw [seq_outerPlace x s (B := H.strand) (b := h.strand) hk.1]
  have hback : ¬ (insertTriple y t).Step (gapSkip j m) (insertTriple x s) := fun H => by
    have := H.2.1; omega
  exact ⟨idem_redAt_idem_mem_grading _ _ key fun H => absurd H hback,
    idem_redAt_idem_mem_grading _ _ (fun H => absurd H hback) key⟩

omit [Fintype I] [DecidableEq I] in
/-- An element between two idempotents of cap arrangements is homogeneous if its parts are. -/
theorem capIdem_mul_mem {x y : CapPlace lamPlus j ν} {e : ℤ}
    {z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (h : ∀ s t, TensorProductAlgebra.idem Q lamPlus (insertTriple x t) * z *
      TensorProductAlgebra.idem Q lamPlus (insertTriple y s) ∈
        grading C Q D lamPlus (ν + capContent C w lamPlus j) e) :
    capIdem C Q w x * (z * capIdem C Q w y) ∈
      grading C Q D lamPlus (ν + capContent C w lamPlus j) e := by
  classical
  rw [← mul_assoc]
  refine mul_capIdem_mem fun s _ _ => ?_
  rw [capIdem, finsum_eq_sum_of_fintype, mul_assoc]
  refine (congrArg (· ∈ _) (Finset.sum_mul _ _ _)).mpr (sum_mem fun t _ => ?_)
  rw [← mul_assoc]
  exact h s t.1

end Degrees

variable [Fact (IsParameterPolynomials C Q)]

variable (C Q D w lamPlus j ν) in
/-- The span of the homogeneous elements of the left ideal of the relations. -/
noncomputable def homogeneousPart : Submodule
    (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
    (GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)).carrier :=
  Submodule.span _ {z : (GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)).carrier |
    (∃ e, z ∈ (GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)).deg e) ∧
      z ∈ Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
        {z | IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z}}

omit [Fintype I] in
/-- A homogeneous relation belongs to the homogeneous part. -/
theorem mem_homogeneousPart {e : ℤ}
    {z : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (hz : z ∈ capGrading C Q D w lamPlus j ν e)
    (hr : IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z) :
    z ∈ homogeneousPart C Q D w lamPlus j ν :=
  Submodule.subset_span ⟨⟨e, hz⟩, Submodule.subset_span hr⟩

omit [Fintype I] in
/-- A relation with two sides of one degree belongs to the homogeneous part. -/
theorem sub_mem_homogeneousPart {x y : CapPlace lamPlus j ν}
    {a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν}
    {z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)} {e : ℤ}
    (hr : IsCapRelation C Q D w (capTensor C Q w a x 1 - capTensor C Q w 1 y z))
    (ha : a ∈ grading C Q D (lamPlus ∘ gapSkip j) ν e)
    (hz : capIdem C Q w y * z ∈ grading C Q D lamPlus (ν + capContent C w lamPlus j) e) :
    capTensor C Q w a x 1 - capTensor C Q w 1 y z ∈ homogeneousPart C Q D w lamPlus j ν := by
  refine mem_homogeneousPart (e := e) (sub_mem ?_ ?_) hr
  · have h := capTensor_mem (C := C) (w := w) (x := x) (z := 1) ha (by rw [mul_one]; exact capIdem_mem x)
    rwa [add_zero] at h
  · have h := capTensor_mem (TensorProductAlgebra.one_mem_grading Q _ _ _) hz
    rwa [zero_add] at h

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- Below a cap the placed diagram may be read in the algebra of the two ends. -/
theorem capTensor_insertDiagram_mul {x : CapPlace lamPlus j ν}
    {Φ : StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j) →ₙₐ[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (hΦ : ∀ v, Φ (StendhalAlgebra.mk Q _ v) =
      insertDiagram x v * frameIdem (capContent C w lamPlus j) Q x)
    (v : FreeAlgebra k (Gen (capPair lamPlus j) (capContent C w lamPlus j)))
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    capTensor C Q w 1 x (insertDiagram x v * z) =
      capTensor C Q w 1 x (Φ (StendhalAlgebra.mk Q _ v) * z) := by
  rw [capTensor, capTensor, hΦ, insertDiagram_commute]
  simp only [← mul_assoc, capIdem_mul_frameIdem]

omit [Fintype I] in
/-- A relation of the box is a sum of homogeneous relations. -/
theorem box_mem_homogeneousPart (x : CapPlace lamPlus j ν)
    (v : FreeAlgebra k (Gen (capPair lamPlus j) (capContent C w lamPlus j)))
    (hv : TensorProductAlgebra.flip Q (capPair lamPlus j)
        (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v)) ∈
      Submodule.span (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ))
        (killed C Q D w (lamPlus j.castSucc) (lamPlus j.succ) :
          Set (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ)))) :
    capTensor C Q w 1 x (insertDiagram x v) ∈ homogeneousPart C Q D w lamPlus j ν := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_hom_insertDiagram Q x (g := capContent C w lamPlus j)
  have hins : ∀ u, capTensor C Q w 1 x (insertDiagram x u) =
      capHom x (Φ (StendhalAlgebra.mk Q _ u)) := fun u => by
    have h := capTensor_insertDiagram_mul hΦ u 1
    rwa [mul_one, mul_one] at h
  let M := GradedModuleCatB.regular (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
    ![lamPlus j.castSucc, lamPlus j.succ] (content C w (lamPlus j.castSucc)))
  let N : Submodule (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ)) M.carrier :=
    Submodule.span _ (killed C Q D w (lamPlus j.castSucc) (lamPlus j.succ))
  have hN : M.IsHomogeneous N :=
    GradedModuleCatB.isHomogeneous_span (exists_deg_of_mem_killed C Q D w _ _)
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _
    (StendhalAlgebra.mk Q (capPair lamPlus j) v)).1 (by
      rw [StendhalAlgebra.iSup_grading (c := form C D) (d := symmetrizer C D)]; trivial)
  let φ : StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j) → M.carrier := fun u =>
    TensorProductAlgebra.flip Q (capPair lamPlus j) (TensorProductAlgebra.mk Q _ u)
  have hφ : ∀ m, φ (f m) ∈ M.deg m := fun m =>
    TensorProductAlgebra.flip_mem_grading Q _ _ _ (form_comm C D)
      (TensorProductAlgebra.mk_mem_grading Q _ _ _ (hf m))
  have key : ∀ m ∈ f.support, φ (f m) ∈ N := by
    intro m hm
    have hc := (GradedModuleCatB.isHomogeneous_iff_component_mem N).1 hN m
      (φ (StendhalAlgebra.mk Q _ v)) hv
    have e : φ (StendhalAlgebra.mk Q _ v) = ∑ i ∈ f.support, φ (f i) := by
      simp only [φ, ← hsum, Finsupp.sum, map_sum]
      rfl
    rwa [e, map_sum, Finset.sum_eq_single_of_mem m hm
      (fun i _ hi => GradedModule.component_of_mem_ne _ (hφ i) hi),
      GradedModule.component_of_mem _ (hφ m)] at hc
  have hx : capTensor C Q w 1 x (insertDiagram x v) = ∑ m ∈ f.support, capHom x (Φ (f m)) := by
    rw [hins, ← hsum, Finsupp.sum, map_sum, map_sum]
  rw [hx]
  refine sum_mem fun m hm => ?_
  obtain ⟨u, hu⟩ := StendhalAlgebra.mk_surjective Q (capPair lamPlus j) (f m)
  rw [← hu, ← hins]
  refine mem_homogeneousPart (e := m) ?_ (IsCapRelation.box x u (by rw [hu]; exact key m hm))
  rw [hins, hu]
  have h := capTensor_mem (x := x) (TensorProductAlgebra.one_mem_grading Q (lamPlus ∘ gapSkip j)
    (form C D) (symmetrizer C D))
    (TensorProductAlgebra.mul_mem_grading Q _ _ _ (capIdem_mem x) (hom_mem_grading hΦ (hf m)))
  rwa [zero_add, zero_add] at h

omit [Fintype I] in
/-- A relation of a strand that passes below the cap is a sum of homogeneous relations, when the
strand has degree `0` there. -/
theorem pass_mem_homogeneousPart (x y : CapPlace lamPlus j ν) (c : k)
    (K : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
    (hK : ∀ t, TensorProductAlgebra.idem Q lamPlus (insertTriple x t) * K ∈
      grading C Q D lamPlus (ν + capContent C w lamPlus j) 0)
    (hr : ∀ v, IsCapRelation C Q D w
      (capTensor C Q w 1 x (insertDiagram x v * K) -
        c • capTensor C Q w 1 y (insertDiagram y v)))
    (v : FreeAlgebra k (Gen (capPair lamPlus j) (capContent C w lamPlus j))) :
    capTensor C Q w 1 x (insertDiagram x v * K) - c • capTensor C Q w 1 y (insertDiagram y v) ∈
      homogeneousPart C Q D w lamPlus j ν := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_hom_insertDiagram Q x (g := capContent C w lamPlus j)
  obtain ⟨Ψ, hΨ⟩ := exists_hom_insertDiagram Q y (g := capContent C w lamPlus j)
  let P : StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j) →
      TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) :=
    fun u => capHom x (Φ u * K) - c • capHom y (Ψ u)
  have hrel : ∀ v, capTensor C Q w 1 x (insertDiagram x v * K) -
      c • capTensor C Q w 1 y (insertDiagram y v) = P (StendhalAlgebra.mk Q _ v) := fun v => by
    have h := capTensor_insertDiagram_mul hΨ v 1
    rw [mul_one, mul_one] at h
    rw [h, capTensor_insertDiagram_mul hΦ v K]
    rfl
  have hfix : ∀ u, Φ u = Φ u * frameIdem (capContent C w lamPlus j) Q x := fun u => by
    obtain ⟨v, rfl⟩ := StendhalAlgebra.mk_surjective Q (capPair lamPlus j) u
    rw [hΦ, mul_assoc, frameIdem_mul_self]
  have hFK : frameIdem (capContent C w lamPlus j) Q x * K ∈
      grading C Q D lamPlus (ν + capContent C w lamPlus j) 0 := by
    rw [frameIdem, finsum_eq_sum_of_fintype]
    exact (congrArg (· ∈ _) (Finset.sum_mul _ _ _)).mpr (sum_mem fun t _ => hK t)
  rw [hrel]
  have hu : StendhalAlgebra.mk Q (capPair lamPlus j) v ∈ ⨆ n,
      StendhalAlgebra.grading (form C D) (symmetrizer C D) Q (capPair lamPlus j)
        (capContent C w lamPlus j) n := by
    rw [StendhalAlgebra.iSup_grading]; trivial
  refine Submodule.iSup_induction (motive := fun u => P u ∈ homogeneousPart C Q D w lamPlus j ν)
    _ hu (fun n u hu => ?_) ?_ ?_
  · obtain ⟨v, rfl⟩ := StendhalAlgebra.mk_surjective Q (capPair lamPlus j) u
    refine mem_homogeneousPart (e := n) (sub_mem ?_ (Submodule.smul_mem _ c ?_))
      (by rw [← hrel]; exact hr v)
    · rw [hfix, mul_assoc]
      have h := capTensor_mem (x := x) (TensorProductAlgebra.one_mem_grading Q
        (lamPlus ∘ gapSkip j) (form C D) (symmetrizer C D))
        (TensorProductAlgebra.mul_mem_grading Q _ _ _ (capIdem_mem x)
          (TensorProductAlgebra.mul_mem_grading Q _ _ _ (hom_mem_grading hΦ hu) hFK))
      simp only [zero_add, add_zero] at h
      exact h
    · have h := capTensor_mem (x := y) (TensorProductAlgebra.one_mem_grading Q
        (lamPlus ∘ gapSkip j) (form C D) (symmetrizer C D))
        (TensorProductAlgebra.mul_mem_grading Q _ _ _ (capIdem_mem y) (hom_mem_grading hΨ hu))
      rwa [zero_add, zero_add] at h
  · simp only [P, map_zero, zero_mul, smul_zero, sub_zero]
    exact zero_mem _
  · intro u u' hu hu'
    have e : P (u + u') = P u + P u' := by
      simp only [P, map_add, add_mul, smul_add]
      abel
    rw [e]
    exact add_mem hu hu'

variable (hw : C.IsLongestWord w) (hdual : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc))

include hw hdual

/-- Each relation is a sum of homogeneous elements of the left ideal of the relations. -/
theorem mem_homogeneousPart_of_isCapRelation
    {z : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (hz : IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z) :
    z ∈ homogeneousPart C Q D w lamPlus j ν := by
  classical
  cases hz with
  | unit =>
    refine mem_homogeneousPart (e := 0) (sub_mem SetLike.GradedOne.one_mem
      (finsum_induction _ (zero_mem _) (fun _ _ ha hb => add_mem ha hb) fun x => ?_))
      IsCapRelation.unit
    have h := capTensor_mem (C := C) (w := w) (x := x) (z := 1) (TensorProductAlgebra.one_mem_grading Q
      (lamPlus ∘ gapSkip j) (form C D) (symmetrizer C D)) (by rw [mul_one]; exact capIdem_mem x)
    rwa [zero_add] at h
  | box x v hv => exact box_mem_homogeneousPart x v hv
  | dot x b =>
    refine sub_mem_homogeneousPart (IsCapRelation.dot x b) (TensorProductAlgebra.mk_mem_grading Q
      _ _ _ (StendhalAlgebra.dot_mem_grading Q _ _ _ b x.triple)) ?_
    rw [← zero_add (2 * symmetrizer C D _)]
    refine TensorProductAlgebra.mul_mem_grading Q _ _ _ (capIdem_mem x)
      (mul_capIdem_mem fun s _ _ => ?_)
    let B : Fin (Multiset.card (ν + capContent C w lamPlus j)) :=
      ⟨outerPlace x (capContent C w lamPlus j) b, outerPlace_lt x b⟩
    rw [show outerPlace x (capContent C w lamPlus j) b = (B : ℕ) from rfl, dotAt_mul,
      ← seq_outerPlace x s (B := B) rfl]
    exact TensorProductAlgebra.mk_mem_grading Q _ _ _
      (StendhalAlgebra.dot_mem_grading Q _ _ _ B _)
  | cross x y b h hy hpos hb =>
    exact sub_mem_homogeneousPart (IsCapRelation.cross x y b h hy hpos hb)
      (TensorProductAlgebra.mk_mem_grading Q _ _ _
        (StendhalAlgebra.cross_mem_grading Q _ _ _ b x.triple h))
      (idem_crossAt_outerPlace_mem hb)
  | up x y m h hpos =>
    exact sub_mem_homogeneousPart (IsCapRelation.up x y m h hpos)
      (TensorProductAlgebra.mk_mem_grading Q _ _ _ (StendhalAlgebra.up_mem_grading Q _ _ _ h))
      (capIdem_mul_mem fun s t => (idem_redAt_gapSkip_mem h hpos s t).1)
  | down x y m h hpos =>
    exact sub_mem_homogeneousPart (IsCapRelation.down x y m h hpos)
      (TensorProductAlgebra.mk_mem_grading Q _ _ _ (StendhalAlgebra.down_mem_grading Q _ _ _ h))
      (capIdem_mul_mem fun s t => (idem_redAt_gapSkip_mem h hpos t s).2)
  | fromLeft x y b hy hp v =>
    exact pass_mem_homogeneousPart x y _ _ (idem_mul_chainLeft_mem_grading hw hdual hp)
      (fun v => IsCapRelation.fromLeft x y b hy hp v) v
  | fromRight x y b hy hp v =>
    have h := pass_mem_homogeneousPart (Q := Q) (D := D) x y (1 : k) _
      (idem_mul_chainRight_mem_grading hw hdual hp)
      (fun v => by rw [one_smul]; exact IsCapRelation.fromRight x y b hy hp v) v
    rwa [one_smul] at h

/-- For a reduced word of the longest element and dual labels the homogeneous parts of a relation
lie in the left ideal of the relations. -/
theorem component_mem_span_isCapRelation
    {z : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (hz : IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z) (n : ℤ) :
    GradedModule.component
        (GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)).isInternal n z ∈
      Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
        {z | IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z} :=
  (Submodule.span_le.2 fun _ h => h.2 : homogeneousPart C Q D w lamPlus j ν ≤ _)
    ((GradedModuleCatB.isHomogeneous_iff_component_mem _).1
      (GradedModuleCatB.isHomogeneous_span fun _ h => h.1) n z
      (mem_homogeneousPart_of_isCapRelation hw hdual hz))

/-- For a reduced word of the longest element and dual labels the parts that the bimodule of a
coevaluation kills span the left ideal of the relations. -/
theorem span_capKilled_eq :
    Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
        (capKilled C Q D w lamPlus j ν : Set (GradedModuleCatB.regular
          (capGrading C Q D w lamPlus j ν))) =
      Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
        {z | IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 fun z hz => ?_)
  · rintro _ ⟨z, hz, n, rfl⟩
    exact component_mem_span_isCapRelation hw hdual hz n
  · obtain ⟨s, hs⟩ := GradedModule.exists_sum_component
      (GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)).isInternal z
    rw [← hs]
    refine sum_mem fun n _ => ?_
    exact Submodule.subset_span
      (M := (GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)).carrier)
      (R := TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
      ⟨z, hz, n, rfl⟩

end KhovanovStudies.WebsterCapDegree
