import Canon.Lemmas.Links3.Proofs.Crystal.Labelling
import Canon.Lemmas.Links3.Proofs.Crystal.LatticePart
import Canon.Published3.Crystal.InfinityCrystal

/-!
# Labellings of the crystal `B(∞)` and their data

A labelling of `B(∞)` is the same as a representative of every member of the official crystal: a
homogeneous vector of `L(∞)` in the class of the member, which is `1` for the class of `1`.  The
other data of a labelling, its degrees, operators and numbers `ε_i`, are those of the crystal.

## Main results

* `degree_member`, `onClasses_member`, `epsilon_member`: the data of a labelling.
* `vec_injective`: a labelling is determined by its vectors.
* `exists_vec_eq_iff`: the families of vectors that belong to a labelling.
-/

noncomputable section

open QuantumGroup Canon.CrystalLattice
open scoped Pointwise

namespace Published3.Links.CrystalLabelling

variable {I ι : Type*} {C : CartanDatum I}

/-- Two vectors of `L(∞)` have the same class exactly when they differ by an element of
`q L(∞)`. -/
theorem mk_latticeEquiv_eq_iff {x y : NegativeCrystal.otherLattice C} :
    (Submodule.Quotient.mk (NegativeCrystal.latticeEquiv C x) :
        LusztigAlgebraB.crystalLattice C ⧸ Submodule.comap
          (LusztigAlgebraB.crystalLattice C).subtype
            ((RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)) =
        Submodule.Quotient.mk (NegativeCrystal.latticeEquiv C y) ↔
      (x : Canon.NegativeHalf C.toOther) - y ∈
        qMul (Canon.NegativeHalf.crystalLattice C.toOther) := by
  rw [← NegativeCrystal.reductionEquiv_reduce, ← NegativeCrystal.reductionEquiv_reduce,
    (NegativeCrystal.reductionEquiv C).injective.eq_iff]
  exact reduce_eq_reduce_iff

section Data

variable (L : Canon.NegativeHalf.CrystalLabelling C.toOther ι)
  (hB : LusztigAlgebraB.IsCrystalBasis C (LusztigAlgebraB.crystalLattice C)
    (LusztigAlgebraB.crystal C))

/-- The member of a label is the class of its vector. -/
theorem member_eq (b : ι) : (member L b).1 =
    Submodule.Quotient.mk (NegativeCrystal.latticeEquiv C ⟨L.vec b, L.vec_mem b⟩) :=
  rfl

/-- The degree of a label is the degree of its member. -/
theorem degree_member (b : ι) : BasisCrystal.degree hB (member L b) = L.deg b :=
  BasisCrystal.degree_eq hB (x := NegativeCrystal.latticeEquiv C ⟨L.vec b, L.vec_mem b⟩)
    ((CanonicalBasis.ofOther_mem_weightSpace_iff C _ _).2 (L.vec_mem_weightSpace b)) rfl

/-- The operator `f̃_i` on the labels is the operator `f̃_i` of the crystal. -/
theorem onClasses_member (i : I) (b : ι) :
    BasisCrystal.onClasses (LusztigAlgebraB.kashiwaraF C i) (hB.stable_f i) (member L b).1 =
      (member L (L.next i b)).1 := by
  have hm : Canon.NegativeHalf.kashiwaraF C.toOther i (L.vec b) ∈ NegativeCrystal.otherLattice C :=
    map_mem_wordLattice i _ (L.vec_mem b)
  have h := (mk_latticeEquiv_eq_iff (C := C) (x := ⟨_, L.vec_mem (L.next i b)⟩)
    (y := ⟨_, hm⟩)).2 (L.vec_next i b)
  rw [member_eq, member_eq, h, BasisCrystal.onClasses_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (KashiwaraHalf.ofOther_kashiwaraF C i _).symm)

/-- The number `ε_i` of a label is the number `ε_i` of its member. -/
theorem epsilon_member (i : I) (b : ι) : BasisCrystal.epsilon hB i (member L b) = L.eps i b := by
  induction hn : L.eps i b generalizing b with
  | zero =>
    have hm := L.kashiwaraE_mem i _ (L.vec_mem b)
    have h0 : BasisCrystal.onClasses (LusztigAlgebraB.kashiwaraE C i) (hB.stable_e i)
        (member L b).1 = 0 := by
      have h := (mk_latticeEquiv_eq_iff (C := C) (x := ⟨_, hm⟩) (y := 0)).2
        (by simpa using L.kashiwaraE_vec i b hn)
      rw [map_zero, Submodule.Quotient.mk_zero] at h
      rw [← h, member_eq, BasisCrystal.onClasses_mk]
      exact congrArg Submodule.Quotient.mk
        (Subtype.ext (KashiwaraHalf.ofOther_kashiwaraE C i _).symm)
    refine le_antisymm (csSup_le' fun k hk => ?_) (Nat.zero_le _)
    cases k with
    | zero => exact le_rfl
    | succ k => exact absurd (by rw [pow_succ, Module.End.mul_apply, h0, map_zero]) hk
  | succ n ih =>
    obtain ⟨c, rfl⟩ := L.exists_next i b (by omega)
    have hc : BasisCrystal.onClasses (LusztigAlgebraB.kashiwaraE C i) (hB.stable_e i)
        (member L (L.next i c)).1 = (member L c).1 :=
      (BasisCrystal.onClasses_eq_iff hB i _ _).1 (onClasses_member L hB i c)
    have h0 : BasisCrystal.onClasses (LusztigAlgebraB.kashiwaraE C i) (hB.stable_e i)
        (member L (L.next i c)).1 ≠ 0 := fun h0 => hB.zero_notMem (h0 ▸ hc ▸ (member L c).2)
    have hε := BasisCrystal.sSup_pow_apply_ne_zero _ h0
      (BasisCrystal.exists_pow_onClasses_eq_zero hB i _)
    rw [hc] at hε
    have h1 := L.eps_next i c
    exact hε.trans (congrArg (· + 1) (ih c (by omega)))

include hB in
/-- **Uniqueness.**  A labelling is determined by its vectors. -/
theorem vec_injective : Function.Injective
    (Canon.NegativeHalf.CrystalLabelling.vec (D := C.toOther) (ι := ι)) := by
  intro L L' h
  have hm : member L = member L' := funext fun b => Subtype.ext <| by
    rw [member_eq, member_eq]
    exact congrArg (fun x => Submodule.Quotient.mk (NegativeCrystal.latticeEquiv C x))
      (Subtype.ext (congrFun h b))
  have hd : L.deg = L'.deg := funext fun b => by
    rw [← degree_member L hB, hm, degree_member]
  have hn : L.next = L'.next := funext fun i => funext fun b => (bijective_member L).1 <|
    Subtype.ext <| by rw [← onClasses_member L hB, hm, onClasses_member L' hB]
  have he : L.eps = L'.eps := funext fun i => funext fun b => by
    rw [← epsilon_member L hB, hm, epsilon_member]
  have h1 : L.one = L'.one := L'.eq_one_of_deg_eq_zero (by rw [← hd, L.deg_one])
  cases L
  cases L'
  simp only at h hd hn he h1
  subst h hd hn he h1
  rfl

omit hB in
/-- A homogeneous vector of `L(∞)` lies in the part of its weight. -/
theorem mem_latticePart {η : I →₀ ℕ} {x : Canon.NegativeHalf C.toOther}
    (hx : x ∈ Canon.NegativeHalf.crystalLattice C.toOther)
    (hw : LusztigAlgebraB.ofOther C x ∈ LusztigAlgebraB.weightSpace C η) :
    x ∈ Canon.NegativeHalf.latticePart C.toOther η := by
  have h : LusztigAlgebraB.ofOther C x ∈ QuantumCrystal.latticePart C η :=
    ⟨(KashiwaraHalf.ofOther_mem_crystalLattice_iff C x).2 hx, hw⟩
  rw [← LatticePart.map_latticePart] at h
  obtain ⟨y, hy, e⟩ := h
  rwa [← (LusztigAlgebraB.ofOther C).injective e]

/-- The vectors of weight `η` in `L(∞)` are spanned by representatives of the members of
`B(∞)`. -/
theorem latticePart_le_span {v : ι → Canon.NegativeHalf C.toOther}
    {β : ι ≃ LusztigAlgebraB.crystal C}
    (hm : ∀ b, v b ∈ Canon.NegativeHalf.crystalLattice C.toOther)
    (hv : ∀ b, Submodule.Quotient.mk (NegativeCrystal.latticeEquiv C ⟨v b, hm b⟩) = (β b).1)
    (hw : ∀ b, LusztigAlgebraB.ofOther C (v b) ∈
      LusztigAlgebraB.weightSpace C (BasisCrystal.degree hB (β b))) (η : I →₀ ℕ) :
    Canon.NegativeHalf.latticePart C.toOther η ≤
      Submodule.span Canon.regularAtZero (Set.range v) := by
  refine le_of_le_sup_qMul (Canon.NegativeHalf.fg_latticePart C.toOther η)
    (Submodule.span_le.2 ?_)
  rintro _ ⟨w, hη, rfl⟩
  have hx : Canon.NegativeHalf.wordVector C.toOther w ∈ NegativeCrystal.otherLattice C :=
    foldr_mem_wordLattice _ _ w
  have hxw : LusztigAlgebraB.ofOther C (Canon.NegativeHalf.wordVector C.toOther w) ∈
      LusztigAlgebraB.weightSpace C η :=
    (CanonicalBasis.ofOther_mem_weightSpace_iff C _ _).2
      (hη ▸ Canon.NegativeHalf.wordVector_mem_weightSpace w)
  have key {y : Canon.NegativeHalf C.toOther}
      (hy : y ∈ qMul (Canon.NegativeHalf.crystalLattice C.toOther))
      (hyw : LusztigAlgebraB.ofOther C y ∈ LusztigAlgebraB.weightSpace C η) :
      y ∈ qMul (Canon.NegativeHalf.latticePart C.toOther η) :=
    mem_latticePart hy (by rw [map_smul]; exact Submodule.smul_mem _ _ hyw)
  by_cases h0 : (Submodule.Quotient.mk (NegativeCrystal.latticeEquiv C ⟨_, hx⟩) :
      LusztigAlgebraB.crystalLattice C ⧸ Submodule.comap (LusztigAlgebraB.crystalLattice C).subtype
        ((RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)) = 0
  · refine Submodule.mem_sup_right (key ?_ hxw)
    rw [← Submodule.Quotient.mk_zero, ← map_zero (NegativeCrystal.latticeEquiv C),
      mk_latticeEquiv_eq_iff] at h0
    simpa using h0
  · obtain ⟨b, hb⟩ := β.surjective ⟨Submodule.Quotient.mk (NegativeCrystal.latticeEquiv C ⟨_, hx⟩),
      h0, w, _, KashiwaraHalf.ofOther_foldr_one C w, rfl⟩
    have hd : BasisCrystal.degree hB (β b) = η := by
      rw [hb]
      exact BasisCrystal.degree_eq hB hxw rfl
    have hs := mk_latticeEquiv_eq_iff.1 ((congrArg Subtype.val hb).symm.trans (hv b).symm)
    rw [← add_sub_cancel (v b) (Canon.NegativeHalf.wordVector C.toOther w)]
    refine Submodule.add_mem_sup (Submodule.subset_span ⟨b, rfl⟩) (key hs ?_)
    rw [map_sub]
    exact sub_mem hxw (hd ▸ hw b)

end Data

variable (hB : LusztigAlgebraB.IsCrystalBasis C (LusztigAlgebraB.crystalLattice C)
  (LusztigAlgebraB.crystal C))

/-- **Existence.**  A family of vectors belongs to a labelling exactly when it represents every
member of `B(∞)` once, by a vector of its degree, and the class of `1` by `1`. -/
theorem exists_vec_eq_iff (v : ι → Canon.NegativeHalf C.toOther) :
    (∃ L : Canon.NegativeHalf.CrystalLabelling C.toOther ι, L.vec = v) ↔
      ∃ β : ι ≃ LusztigAlgebraB.crystal C, ∀ b,
        (∃ x : LusztigAlgebraB.crystalLattice C, (x : LusztigAlgebraB C) =
          LusztigAlgebraB.ofOther C (v b) ∧ Submodule.Quotient.mk x = (β b).1) ∧
        LusztigAlgebraB.ofOther C (v b) ∈
          LusztigAlgebraB.weightSpace C (BasisCrystal.degree hB (β b)) ∧
        (BasisCrystal.degree hB (β b) = 0 → v b = 1) := by
  constructor
  · rintro ⟨L, rfl⟩
    refine ⟨Equiv.ofBijective _ (bijective_member L), fun b => ⟨⟨_, rfl, (member_eq L b).symm⟩,
      ?_, fun h => ?_⟩⟩
    · rw [Equiv.ofBijective_apply, degree_member]
      exact (CanonicalBasis.ofOther_mem_weightSpace_iff C _ _).2 (L.vec_mem_weightSpace b)
    · rw [Equiv.ofBijective_apply, degree_member] at h
      rw [L.eq_one_of_deg_eq_zero h, L.vec_one]
  · rintro ⟨β, hβ⟩
    have hm (b : ι) : v b ∈ Canon.NegativeHalf.crystalLattice C.toOther := by
      obtain ⟨x, hx, -⟩ := (hβ b).1
      exact (KashiwaraHalf.ofOther_mem_crystalLattice_iff C _).1 (hx ▸ x.2)
    have hv (b : ι) : Submodule.Quotient.mk (NegativeCrystal.latticeEquiv C ⟨v b, hm b⟩) =
        (β b).1 := by
      obtain ⟨x, hx, h⟩ := (hβ b).1
      exact (congrArg Submodule.Quotient.mk (Subtype.ext hx.symm)).trans h
    let M := Canon.QuantumGroup.crystalLabelling C.toOther
    let m : ι ≃ Canon.NegativeHalf.crystalSet C.toOther :=
      β.trans (Equiv.ofBijective _ (bijective_member M)).symm
    have hmβ (b : ι) : member M (m b) = β b :=
      (Equiv.ofBijective _ (bijective_member M)).apply_symm_apply _
    have hmv (b : ι) : v b - M.vec (m b) ∈ qMul (Canon.NegativeHalf.crystalLattice C.toOther) :=
      (mk_latticeEquiv_eq_iff (x := ⟨v b, hm b⟩) (y := ⟨_, M.vec_mem (m b)⟩)).1
        ((hv b).trans (congrArg Subtype.val (hmβ b)).symm)
    have hd (b : ι) : BasisCrystal.degree hB (β b) = M.deg (m b) := by
      rw [← hmβ b, degree_member]
    have hspan : Submodule.span Canon.regularAtZero (Set.range v) =
        Canon.NegativeHalf.crystalLattice C.toOther := by
      refine le_antisymm (Submodule.span_le.2 ?_) (M.span_eq.ge.trans (Submodule.span_le.2 ?_))
      · rintro _ ⟨b, rfl⟩
        exact hm b
      · rintro _ ⟨c, rfl⟩
        exact latticePart_le_span hB hm hv (fun b => (hβ b).2.1) (M.deg c)
          (mem_latticePart (M.vec_mem c)
            ((CanonicalBasis.ofOther_mem_weightSpace_iff C _ _).2 (M.vec_mem_weightSpace c)))
    exact ⟨{
      deg := fun b => M.deg (m b)
      vec := v
      one := m.symm M.one
      next := fun i b => m.symm (M.next i (m b))
      eps := fun i b => M.eps i (m b)
      vec_one := (hβ _).2.2 (by rw [hd, m.apply_symm_apply, M.deg_one])
      deg_one := by rw [m.apply_symm_apply, M.deg_one]
      deg_next := fun i b => by rw [m.apply_symm_apply, M.deg_next]
      vec_mem_weightSpace := fun b =>
        (CanonicalBasis.ofOther_mem_weightSpace_iff C _ _).1 (hd b ▸ (hβ b).2.1)
      span_eq := hspan
      span_top := top_unique <| M.span_top.ge.trans <| Submodule.span_le.2 <| by
        rintro _ ⟨c, rfl⟩
        exact Submodule.span_subset_span Canon.regularAtZero (RatFunc ℚ) _
          (hspan.ge (M.vec_mem c))
      orth := (M.orth.comp m.injective).of_congr (fun _ hx _ hy => M.bilin_mem hx hy)
        (fun b => M.vec_mem (m b)) hmv
      vec_next := fun i b => by
        have h := sub_mem (add_mem (hmv (m.symm (M.next i (m b))))
          (M.vec_next i (m b))) (map_mem_qMul _ (map_mem_wordLattice i) (hmv b))
        rw [m.apply_symm_apply, sub_add_sub_cancel, map_sub, sub_sub_sub_cancel_right] at h
        exact h
      eps_next := fun i b => by rw [m.apply_symm_apply, M.eps_next]
      exists_next := fun i b hb => by
        obtain ⟨c, hc⟩ := M.exists_next i (m b) hb
        exact ⟨m.symm c, by rw [m.apply_symm_apply, hc, m.symm_apply_apply]⟩
      exists_eps := fun b hb => M.exists_eps (m b) fun h => hb (by rw [← h, m.symm_apply_apply])
      kashiwaraE_mem := M.kashiwaraE_mem
      kashiwaraE_vec := fun i b hb => by
        have h := add_mem (M.kashiwaraE_mem_qMul i (hmv b)) (M.kashiwaraE_vec i (m b) hb)
        rwa [map_sub, sub_add_cancel] at h }, rfl⟩

end Published3.Links.CrystalLabelling
