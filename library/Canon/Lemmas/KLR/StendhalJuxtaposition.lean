import Canon.KLR.StendhalJuxtaposition

/-!
# Lemmas on diagrams placed between the red strands

Values of the map `℘_ν = KLR.StendhalAlgebra.ofTensorKLR Q lam ν`:

* a pure tensor goes to the ordered product of the diagrams of its factors
  (`ofTensorKLR_tprod`), and the unit to the sum of the idempotents of the triples in
  `splitTriples lam ν` (`ofTensorKLR_one`);
* an element of one factor, with units in the other factors, goes to its diagram
  (`ofTensorKLR_mulSingle`), which gives the values on idempotents, dots and crossings;
* every black strand belongs to exactly one of the diagrams
  (`ofTensorKLR.bijective_blockPos`), sequences of labels of the diagrams can be put one after
  the other (`ofTensorKLR.exists_mem_splitTriples`), and a tensor of idempotents goes to the
  idempotent of one triple (`ofTensorKLR_tprod_idem`, `ofTensorKLR_tprod_idem_of_seq`).
-/

universe u v

open Finset

open scoped TensorProduct

namespace KLR

open KLRAlgebra (Seq lo hi)

namespace StendhalAlgebra

open ofTensorKLR

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) (ν : Fin (l + 1) → Multiset I)

/-- The map `℘_ν` sends a pure tensor to the ordered product of the diagrams of its factors. -/
theorem ofTensorKLR_tprod (x : ∀ j, KLRAlgebra Q (ν j)) :
    ofTensorKLR Q lam ν (PiTensorProduct.tprod k x) =
      (List.ofFn fun j => segmentHom Q lam ν j (x j)).prod :=
  PiTensorProduct.liftNonUnitalAlgHom_tprod _ _ x

/-- The diagram of the unit of a factor is the sum of the idempotents of the triples in
`splitTriples lam ν`. -/
theorem ofTensorKLR.segmentHom_one (j : Fin (l + 1)) :
    segmentHom Q lam ν j 1 = ∑ s ∈ splitTriples lam ν, idem Q lam s :=
  blockHom_one Q _

/-- The map `℘_ν` sends the unit to the sum of the idempotents of the triples in
`splitTriples lam ν`. -/
theorem ofTensorKLR_one :
    ofTensorKLR Q lam ν 1 = ∑ s ∈ splitTriples lam ν, idem Q lam s :=
  PiTensorProduct.liftNonUnitalAlgHom_one _ _ _ (segmentHom_one Q lam ν)

/-- The map `℘_ν` sends an element of the `j`-th factor, with units in the other factors, to
its diagram among vertical strands. -/
theorem ofTensorKLR_mulSingle (j : Fin (l + 1)) (x : KLRAlgebra Q (ν j)) :
    ofTensorKLR Q lam ν (PiTensorProduct.tprod k (Pi.mulSingle j x)) = segmentHom Q lam ν j x :=
  PiTensorProduct.liftNonUnitalAlgHom_mulSingle _ _ _ (segmentHom_one Q lam ν) j x

/-- An idempotent of the `j`-th factor goes to the sum of the idempotents of the triples in
`splitTriples lam ν` in which the strands of the `j`-th diagram carry its labels. -/
theorem ofTensorKLR_mulSingle_idem (j : Fin (l + 1)) (i : Seq (ν j)) :
    ofTensorKLR Q lam ν (PiTensorProduct.tprod k (Pi.mulSingle j (KLRAlgebra.idem Q i))) =
      ∑ s ∈ blockTriples (splitTriples lam ν) (segStart ν j) (segStart_add_card_le ν j) i,
        idem Q lam s :=
  (ofTensorKLR_mulSingle Q lam ν j _).trans (blockHom_idem Q _ i)

/-- A dot on the strand `a` of the `j`-th factor goes to the sum of the dots on the black
strand number `segStart ν j + a`. -/
theorem ofTensorKLR_mulSingle_dot (j : Fin (l + 1)) (a : Fin (Multiset.card (ν j)))
    (i : Seq (ν j)) :
    ofTensorKLR Q lam ν (PiTensorProduct.tprod k (Pi.mulSingle j (KLRAlgebra.dot Q a i))) =
      ∑ s ∈ blockTriples (splitTriples lam ν) (segStart ν j) (segStart_add_card_le ν j) i,
        dot Q lam (blockPos (segStart ν j) (segStart_add_card_le ν j) a) s :=
  (ofTensorKLR_mulSingle Q lam ν j _).trans (blockHom_dot Q _ a i)

/-- A crossing of the strands `a`, `a + 1` of the `j`-th factor goes to the sum of the
crossings of the black strands number `segStart ν j + a` and `segStart ν j + a + 1`, without
a sign. -/
theorem ofTensorKLR_mulSingle_cross (j : Fin (l + 1)) (a : Fin (Multiset.card (ν j) - 1))
    (i : Seq (ν j)) :
    ofTensorKLR Q lam ν (PiTensorProduct.tprod k (Pi.mulSingle j (KLRAlgebra.cross Q a i))) =
      ∑ s ∈ (blockTriples (splitTriples lam ν) (segStart ν j)
          (segStart_add_card_le ν j) i).attach,
        cross Q lam (blockPair (segStart ν j) (segStart_add_card_le ν j) a) s.1
          ((isBlock_splitTriples lam ν j).adjacent s.1 (mem_of_mem_blockTriples s.2) a) :=
  (ofTensorKLR_mulSingle Q lam ν j _).trans (blockHom_cross Q _ a i)

/-- The strands of the diagrams placed side by side are exactly the black strands: sending the
`a`-th strand of the `j`-th diagram to the black strand number `segStart ν j + a` is a
bijection. -/
theorem ofTensorKLR.bijective_blockPos :
    Function.Bijective fun x : Σ j : Fin (l + 1), Fin (Multiset.card (ν j)) =>
      blockPos (segStart ν x.1) (segStart_add_card_le ν x.1) x.2 := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨j, a⟩ ⟨j', a'⟩ h
    have h' : segStart ν j + a = segStart ν j' + a' := congrArg Fin.val h
    have ha := a.isLt
    have ha' := a'.isLt
    rcases lt_trichotomy j j' with hlt | rfl | hlt
    · have := segStart_add_card_le_segStart ν hlt
      omega
    · have e : a = a' := Fin.ext (by omega)
      rw [e]
    · have := segStart_add_card_le_segStart ν hlt
      omega
  · rw [Fintype.card_sigma, Fintype.card_fin, Multiset.card_sum]
    exact Finset.sum_congr rfl fun j _ => Fintype.card_fin _

/-- Every black strand belongs to one of the diagrams placed side by side. -/
theorem ofTensorKLR.exists_blockPos_eq (c : Fin (Multiset.card (∑ j, ν j))) :
    ∃ (j : Fin (l + 1)) (a : Fin (Multiset.card (ν j))),
      blockPos (segStart ν j) (segStart_add_card_le ν j) a = c := by
  obtain ⟨⟨j, a⟩, h⟩ := (bijective_blockPos ν).2 c
  exact ⟨j, a, h⟩

/-- For sequences of labels of the diagrams there is a triple in `splitTriples lam ν` whose
strands carry them: the sequences one after the other, with the red strands between them. -/
theorem ofTensorKLR.exists_mem_splitTriples (i : ∀ j, Seq (ν j)) :
    ∃ s ∈ splitTriples lam ν, ∀ j a,
      s.seq (blockPos (segStart ν j) (segStart_add_card_le ν j) a) = i j a := by
  let e := Equiv.ofBijective _ (bijective_blockPos ν)
  have he : ∀ j a, e.symm (blockPos (segStart ν j) (segStart_add_card_le ν j) a) = ⟨j, a⟩ :=
    fun j a => e.symm_apply_apply ⟨j, a⟩
  have hseq : (Finset.univ : Finset (Fin (Multiset.card (∑ j, ν j)))).val.map
      (fun c => i (e.symm c).1 (e.symm c).2) = ∑ j, ν j := by
    rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]
    have h1 : ((fun c => i (e.symm c).1 (e.symm c).2) ∘ e) = fun x => i x.1 x.2 :=
      funext fun x => congrArg (fun y : Σ j : Fin (l + 1), Fin (Multiset.card (ν j)) =>
        i y.1 y.2) (e.symm_apply_apply x)
    rw [h1, ← Multiset.sum_map_singleton (Multiset.map _ _), Multiset.map_map]
    change ∑ x : Σ j : Fin (l + 1), Fin (Multiset.card (ν j)), ({i x.1 x.2} : Multiset I) = _
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : Multiset.map (fun a => ({i j a} : Multiset I)) Finset.univ.val =
        Multiset.map (fun x => ({x} : Multiset I)) (Multiset.map (i j).1 Finset.univ.val) :=
      (Multiset.map_map _ _ _).symm
    exact (congrArg Multiset.sum h2).trans ((Multiset.sum_map_singleton _).trans (i j).2)
  have hle : ∀ m : Fin l, segStart ν m.succ < Multiset.card (∑ j, ν j) + 1 := fun m =>
    Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans (segStart_add_card_le ν m.succ))
  let κ : Fin l →o Fin (Multiset.card (∑ j, ν j) + 1) :=
    ⟨fun m => ⟨segStart ν m.succ, hle m⟩, fun m m' h =>
      segStart_le_segStart ν (Fin.succ_le_succ_iff.2 h)⟩
  refine ⟨⟨⟨_, hseq⟩, κ⟩, mem_splitTriples.2 ⟨fun m => rfl, fun j => ?_⟩, fun j a => ?_⟩
  · refine Eq.trans ?_ (i j).2
    exact congrArg (fun f => Multiset.map f _) (funext fun a =>
      congrArg (fun y : Σ j : Fin (l + 1), Fin (Multiset.card (ν j)) => i y.1 y.2) (he j a))
  · exact congrArg (fun y : Σ j : Fin (l + 1), Fin (Multiset.card (ν j)) => i y.1 y.2) (he j a)

variable {lam ν} in
/-- A triple in `splitTriples lam ν` is determined by the labels of the strands of the
diagrams. -/
theorem ofTensorKLR.eq_of_mem_splitTriples {s t : StendhalTriple lam (∑ j, ν j)}
    (hs : s ∈ splitTriples lam ν) (ht : t ∈ splitTriples lam ν)
    (h : ∀ j a, t.seq (blockPos (segStart ν j) (segStart_add_card_le ν j) a) =
      s.seq (blockPos (segStart ν j) (segStart_add_card_le ν j) a)) : t = s := by
  refine StendhalTriple.ext (Seq.ext fun c => ?_) (OrderHom.ext _ _ (funext fun m => Fin.ext ?_))
  · obtain ⟨j, a, rfl⟩ := exists_blockPos_eq ν c
    exact h j a
  · rw [(mem_splitTriples.1 ht).1 m, (mem_splitTriples.1 hs).1 m]

/-- If `splitTriples lam ν` has only one triple, the map `℘_ν` sends the unit to its
idempotent. -/
theorem ofTensorKLR_one_eq_idem {s : StendhalTriple lam (∑ j, ν j)}
    (hs : s ∈ splitTriples lam ν) (h : ∀ t ∈ splitTriples lam ν, t = s) :
    ofTensorKLR Q lam ν 1 = idem Q lam s := by
  rw [ofTensorKLR_one]
  exact Finset.sum_eq_single_of_mem s hs fun t ht hts => absurd (h t ht) hts

/-- The product of the sums of the idempotents over a list of sets of triples is the sum of
the idempotents of the triples that lie in all the sets. -/
theorem prod_map_sum_idem [DecidableEq (StendhalTriple lam (∑ j, ν j))]
    (L : List (Finset (StendhalTriple lam (∑ j, ν j)))) :
    (L.map fun A => ∑ t ∈ A, idem Q lam t).prod =
      ∑ t ∈ L.foldr (· ∩ ·) Finset.univ, idem Q lam t := by
  induction L with
  | nil => rw [List.map_nil, List.prod_nil, List.foldr_nil, sum_idem]
  | cons A L ih => rw [List.map_cons, List.prod_cons, ih, sum_idem_mul_sum_idem, List.foldr_cons]

/-- The map `℘_ν` sends the tensor of the idempotents of the labels that a triple of
`splitTriples lam ν` carries on the strands of the diagrams to the idempotent of this
triple. -/
theorem ofTensorKLR_tprod_idem {s : StendhalTriple lam (∑ j, ν j)}
    (hs : s ∈ splitTriples lam ν) :
    ofTensorKLR Q lam ν (PiTensorProduct.tprod k fun j =>
      KLRAlgebra.idem Q ((isBlock_splitTriples lam ν j).seq hs)) = idem Q lam s := by
  classical
  rw [ofTensorKLR_tprod]
  have h1 : (fun j => segmentHom Q lam ν j
        (KLRAlgebra.idem Q ((isBlock_splitTriples lam ν j).seq hs))) =
      (fun A => ∑ t ∈ A, idem Q lam t) ∘ fun j =>
        blockTriples (splitTriples lam ν) (segStart ν j) (segStart_add_card_le ν j)
          ((isBlock_splitTriples lam ν j).seq hs) :=
    funext fun j => blockHom_idem Q _ _
  rw [h1, ← List.map_ofFn, prod_map_sum_idem]
  refine Finset.sum_eq_single_of_mem s ?_ fun t ht hts => absurd ?_ hts
  · have key : ∀ L : List (Finset (StendhalTriple lam (∑ j, ν j))), (∀ A ∈ L, s ∈ A) →
        s ∈ L.foldr (· ∩ ·) Finset.univ := fun L => by
      induction L with
      | nil => exact fun _ => Finset.mem_univ s
      | cons A L ih =>
        exact fun hL => Finset.mem_inter.2
          ⟨hL A List.mem_cons_self, ih fun B hB => hL B (List.mem_cons_of_mem A hB)⟩
    refine key _ fun A hA => ?_
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hA
    exact (isBlock_splitTriples lam ν j).mem_blockTriples_seq hs
  · have key : ∀ L : List (Finset (StendhalTriple lam (∑ j, ν j))),
        t ∈ L.foldr (· ∩ ·) Finset.univ → ∀ A ∈ L, t ∈ A := fun L => by
      induction L with
      | nil => exact fun _ A hA => absurd hA List.not_mem_nil
      | cons A L ih =>
        intro hL B hB
        rw [List.foldr_cons, Finset.mem_inter] at hL
        rcases List.mem_cons.1 hB with rfl | hB
        · exact hL.1
        · exact ih hL.2 B hB
    have ht' := fun j => mem_blockTriples.1 (key _ ht _ ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩))
    exact eq_of_mem_splitTriples hs (ht' 0).1 fun j a => (ht' j).2 a

/-- The map `℘_ν` sends a tensor of idempotents to the idempotent of the triple of
`splitTriples lam ν` whose strands carry their labels. -/
theorem ofTensorKLR_tprod_idem_of_seq {s : StendhalTriple lam (∑ j, ν j)}
    (hs : s ∈ splitTriples lam ν) (i : ∀ j, Seq (ν j))
    (h : ∀ j a, s.seq (blockPos (segStart ν j) (segStart_add_card_le ν j) a) = i j a) :
    ofTensorKLR Q lam ν (PiTensorProduct.tprod k fun j => KLRAlgebra.idem Q (i j)) =
      idem Q lam s := by
  have h1 : (fun j => (isBlock_splitTriples lam ν j).seq hs) = i :=
    funext fun j => Seq.ext fun a => h j a
  rw [← h1]
  exact ofTensorKLR_tprod_idem Q lam ν hs

end StendhalAlgebra

end KLR
