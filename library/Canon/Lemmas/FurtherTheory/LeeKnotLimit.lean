/-
The end of the Lee spectral sequence of a knot diagram.
-/
import Canon.Lemmas.Khovanov.LeePageHomology
import Canon.Lemmas.Khovanov.Rasmussen
import Canon.Lemmas.Homology.PageComputation
import Canon.Lemmas.Lee.HomologicalGrading
import Canon.Lemmas.Lee.Oriented
import Canon.Lemmas.Lee.Positive
import Canon.Lemmas.Lee.ThinDiagonals

/-!
# The limit of the Lee spectral sequence of a knot

The two canonical classes of a diagram of a knot lie on the oriented smoothing, so Lee homology
sits in homological degree `0`.  With Rasmussen's gradings `s ± 1` of its classes this gives the
late pages: two lines, in the bidegrees `(0, s - 1)` and `(0, s + 1)`.

* `FurtherTheory.exists_forall_leePage_of_numComponentsB_eq_one`.
-/

namespace FurtherTheory

open KhovanovB Diagram FilteredComplex

variable {D : PD}

/-- The enhanced state with every label changed. -/
def oppositeLabels (x : EnhancedState D) : EnhancedState D :=
  ⟨x.state, fun C => !x.label C⟩

/-- A diagram with one component has a circle in every smoothing. -/
theorem nonempty_circle (h1 : D.numComponentsB = 1) (s : D.State) : Nonempty (D.Circle s) := by
  by_contra hne
  have hd : IsEmpty D.Dart := ⟨fun d => hne ⟨D.dartCircle s d⟩⟩
  have hl : D.loops = 0 := by
    by_contra h0
    exact hne ⟨D.loopCircle s ⟨0, by omega⟩⟩
  have h2 : numCycles (D.oppPerm * D.edgePerm) = 0 := by
    simp [numCycles]
  simp [PD.numComponentsB, h2, hl] at h1

/-- **Lee homology of a knot diagram lies in homological degree `0`.** -/
theorem leeHomologyPart_eq_zero (o : D.Orientation) (h1 : D.numComponentsB = 1) {h : ℤ}
    (hh : h ≠ ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) (v : LeeHomology D) :
    leeHomologyPart D h v = 0 := by
  classical
  obtain ⟨x, hx⟩ := exists_isAlternating_orientedState D.isPlanar o
  let x' : {x : EnhancedState D // x.IsAlternating} :=
    ⟨oppositeLabels x.1, fun c hc => x.2 c (Bool.not_inj hc)⟩
  have hne : x ≠ x' := fun he => by
    obtain ⟨⟨s, ℓ⟩, hℓ⟩ := x
    obtain ⟨C⟩ := nonempty_circle h1 s
    have h2 : (⟨s, ℓ⟩ : EnhancedState D) = ⟨s, fun C => !ℓ C⟩ := congrArg Subtype.val he
    simp only [EnhancedState.mk.injEq, heq_eq_eq, true_and] at h2
    exact absurd (congrFun h2 C) (by cases ℓ C <;> decide)
  have hcard : Fintype.card {x : EnhancedState D // x.IsAlternating} = 2 := by
    rw [← Module.finrank_fintype_fun_eq_card ℚ,
      ← (leeCoordEquiv D.isPlanar).finrank_eq]
    exact finrank_leeHomology_of_numComponents_eq_one D.isPlanar h1
  have hheight : ∀ y : {x : EnhancedState D // x.IsAlternating},
      y.1.height = ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) := by
    intro y
    have hy : y = x ∨ y = x' := by
      have h2 : ({x, x'} : Finset {x : EnhancedState D // x.IsAlternating}) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne, hcard])
      simpa [← h2] using Finset.mem_univ y
    have hys : y.1.state = D.orientedState o := by
      rcases hy with rfl | rfl <;> exact hx
    unfold EnhancedState.height
    rw [hys]
    congr 2
    ext c
    simp [Diagram.PD.orientedState_eq_decide_sign]
  rw [eq_sum_leeCanonical D.isPlanar v, map_sum]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [map_smul, leeCanonical_eq_mk, leeHomologyPart_mk,
    show heightPartKer D h ⟨leeCanonicalCycle y.1, _⟩ = 0 from
      Subtype.ext (heightPart_eq_zero hh fun z hz =>
        (leeCanonicalCycle_height y.1 z hz).trans (hheight y))]
  exact smul_zero _

/-- A cycle of one homological degree other than `0` of a knot diagram is a boundary. -/
theorem mem_range_of_ne_zero (o : D.Orientation) (h1 : D.numComponentsB = 1) {i n : ℤ}
    (hi : i ≠ 0) {z : EnhancedState D → ℚ} (hz : z ∈ qFiltrationDegree D o i n)
    (hzk : z ∈ LinearMap.ker (leeDifferential D)) : z ∈ LinearMap.range (leeDifferential D) := by
  set h : ℤ := i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) with hh
  have h0 := leeHomologyPart_eq_zero o h1 (h := h) (by omega)
    (Submodule.Quotient.mk ⟨z, hzk⟩ : LeeHomology D)
  rw [leeHomologyPart_mk] at h0
  have h2 := (Submodule.Quotient.mk_eq_zero _).1 h0
  have h3 : heightPart D h z = z := heightPart_eq_self fun y hy => by
    have := ((mem_qFiltrationDegree_iff o i n z).1 hz y hy).1
    unfold EnhancedState.homologicalDegree EnhancedState.height at *
    omega
  rw [← h3]
  exact h2

/-- The graded piece in homological degree `0` is that of the filtration of Lee homology. -/
theorem nonempty_grHomology_equiv (o : D.Orientation) (h1 : D.numComponentsB = 1) (j : ℤ) :
    Nonempty (grHomology (leeDifferential D) (leeDifferential D) (qFiltrationDegree D o 0) j
      ≃ₗ[ℚ] ↥(leeFiltration D o j) ⧸
        (leeFiltration D o (j + 1)).submoduleOf (leeFiltration D o j)) := by
  set n : ℤ := ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) with hn
  -- a class is that of its part of height `n₋`
  have hpart : ∀ z : LinearMap.ker (leeDifferential D),
      (Submodule.Quotient.mk (heightPartKer D n z) : LeeHomology D) =
        (Submodule.Quotient.mk z : LeeHomology D) := by
    intro z
    have e := sum_leeHomologyPart (Submodule.Quotient.mk z : LeeHomology D)
    rw [Finset.sum_eq_single n (fun h _ hne => leeHomologyPart_eq_zero o h1 hne _)] at e
    · exact e
    · intro hmem
      rw [leeHomologyPart_mk]
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨0, ?_⟩
      rw [map_zero]
      funext y
      show 0 = heightPart D n _ y
      rw [heightPart_apply, if_neg fun hy => hmem (Finset.mem_image.2
        ⟨y, Finset.mem_univ y, hy⟩)]
  have hmemdeg : ∀ (z : EnhancedState D → ℚ) (p : ℤ), z ∈ qFiltration D o p →
      heightPart D n z ∈ qFiltrationDegree D o 0 p := by
    intro z p hz
    refine (mem_qFiltrationDegree_iff o 0 p _).2 fun y hy => ?_
    rw [heightPart_apply] at hy
    split_ifs at hy with hy'
    · refine ⟨?_, (mem_qFiltration_iff _ _ _ _).1 hz y hy⟩
      unfold EnhancedState.homologicalDegree EnhancedState.height at *
      omega
    · exact absurd rfl hy
  let φ : ↥(qFiltrationDegree D o 0 j ⊓ LinearMap.ker (leeDifferential D)) →ₗ[ℚ]
      ↥(leeFiltration D o j) :=
    ((Submodule.mkQ _).comp (Submodule.inclusion inf_le_right)).codRestrict _ fun z =>
      (mem_inducedFiltration_iff (leeDifferential D) (qFiltration D o)).2
        ⟨⟨z.1, z.2.2⟩, (Submodule.mem_inf.1 z.2.1).1, rfl⟩
  have hsurj : Function.Surjective
      ((Submodule.mkQ ((leeFiltration D o (j + 1)).submoduleOf (leeFiltration D o j))).comp φ) := by
    refine (Submodule.mkQ_surjective _).comp fun x => ?_
    obtain ⟨z, hz, he⟩ :=
      (mem_inducedFiltration_iff (leeDifferential D) (qFiltration D o)).1 x.2
    exact ⟨⟨_, hmemdeg _ _ hz, heightPart_mem_ker n z.2⟩, Subtype.ext ((hpart z).trans he)⟩
  have hker : LinearMap.ker
      ((Submodule.mkQ ((leeFiltration D o (j + 1)).submoduleOf (leeFiltration D o j))).comp φ) =
      ((qFiltrationDegree D o 0 (j + 1) ⊓ LinearMap.ker (leeDifferential D)) ⊔
        (qFiltrationDegree D o 0 j ⊓ LinearMap.range (leeDifferential D))).submoduleOf _ := by
    ext ⟨z, hz, hzk⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    simp only [Submodule.submoduleOf, Submodule.mem_comap]
    change (Submodule.Quotient.mk ⟨z, hzk⟩ : LeeHomology D) ∈ leeFiltration D o (j + 1) ↔
      z ∈ _ ⊔ _
    constructor
    · intro h
      obtain ⟨z', hz', he⟩ :=
        (mem_inducedFiltration_iff (leeDifferential D) (qFiltration D o)).1 h
      have hsub := (Submodule.Quotient.eq _).1 ((hpart z').trans he)
      have h2 : heightPart D n z' - z ∈ LinearMap.range (leeDifferential D) := hsub
      have h3 := hmemdeg _ _ hz'
      refine Submodule.mem_sup.2 ⟨heightPart D n z', ⟨h3, heightPart_mem_ker n z'.2⟩,
        z - heightPart D n z', ⟨Submodule.sub_mem _ hz (qFiltrationDegree_antitone o 0
          (by omega) h3), ?_⟩, add_sub_cancel _ _⟩
      rw [← neg_sub]
      exact Submodule.neg_mem _ h2
    · intro h
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h
      refine (mem_inducedFiltration_iff (leeDifferential D) (qFiltration D o)).2
        ⟨⟨u, hu.2⟩, (Submodule.mem_inf.1 hu.1).1, (Submodule.Quotient.eq _).2 ?_⟩
      show u - z ∈ LinearMap.range (leeDifferential D)
      rw [← huv, sub_add_cancel_left]
      exact Submodule.neg_mem _ hv.2
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective _ hsurj)⟩

/-- The dimensions of the steps of the filtration of the Lee homology of a knot diagram. -/
theorem finrank_leeFiltration (o : D.Orientation) (h1 : D.numComponentsB = 1) (j : ℤ) :
    Module.finrank ℚ (leeFiltration D o j) =
      if j ≤ sMin D o then 2 else if j ≤ sMax D o then 1 else 0 := by
  obtain ⟨-, ⟨b, hb0, hb1⟩, hmax, -⟩ := leeHomology_of_isPlanar o D.isPlanar h1
  have hrank := finrank_leeHomology_of_numComponents_eq_one D.isPlanar h1
  have : FiniteDimensional ℚ (LeeHomology D) := Module.finite_of_finrank_eq_succ hrank
  have hanti : Antitone (leeFiltration D o) := inducedFiltration_antitone _ _
    fun p q hpq f hf => (mem_qFiltration_iff _ _ _ _).2 fun x hx =>
      hpq.trans ((mem_qFiltration_iff _ _ _ _).1 hf x hx)
  split_ifs with h2 h3
  · suffices leeFiltration D o j = ⊤ by rw [this, finrank_top]; exact hrank
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    fin_cases t
    · exact (hb0.mem_iff hanti).2 h2
    · exact (hb1.mem_iff hanti).2 (by omega)
  · have hlt : leeFiltration D o j < ⊤ := lt_top_iff_ne_top.2 fun e =>
      h2 ((hb0.mem_iff hanti).1 (e ▸ Submodule.mem_top))
    have hle : Module.finrank ℚ (leeFiltration D o j) < 2 :=
      (Submodule.finrank_lt hlt.ne).trans_eq hrank
    have hpos : 0 < Module.finrank ℚ (leeFiltration D o j) := by
      rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
      intro e
      exact hb1.ne_zero ((Submodule.mem_bot ℚ).1 (e ▸ (hb1.mem_iff hanti).2 h3))
    omega
  · suffices leeFiltration D o j = ⊥ by rw [this, finrank_bot]
    rw [eq_bot_iff]
    intro x hx
    by_contra hne
    have hc : ∀ t, b.repr x t = b.equivFun x t := fun t => rfl
    have hxe : b.equivFun x 0 • b 0 + b.equivFun x 1 • b 1 = x := by
      have := b.sum_equivFun x
      rwa [Fin.sum_univ_two] at this
    by_cases h0 : b.equivFun x 0 = 0
    · rw [h0, zero_smul, zero_add] at hxe
      have h5 : b.equivFun x 1 ≠ 0 := fun h5 => hne (by rw [← hxe, h5, zero_smul]; exact zero_mem _)
      rw [← hxe] at hx
      exact h3 ((hb1.mem_iff hanti).1 ((Submodule.smul_mem_iff _ h5).1 hx))
    · have hg := hb0.combination hanti hb1 (by omega) h0 (b.equivFun x 1)
      rw [hxe] at hg
      exact h2 ((hg.mem_iff hanti).1 hx)

/-- **The limit for a knot diagram**: from some page on there is a line in each of the bidegrees
`(0, s - 1)` and `(0, s + 1)` and nothing else. -/
theorem exists_forall_leePage_of_numComponentsB_eq_one (o : D.Orientation)
    (h1 : D.numComponentsB = 1) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ i j : ℤ,
      ((i = 0 ∧ (j = rasmussenS D o - 1 ∨ j = rasmussenS D o + 1)) →
        Module.finrank ℚ (leePage D o k i j) = 1) ∧
      (¬ (i = 0 ∧ (j = rasmussenS D o - 1 ∨ j = rasmussenS D o + 1)) →
        Subsingleton (leePage D o k i j)) := by
  choose K hK using fun i => exists_forall_nonempty_leePage_equiv_grHomology o i
  let I : Finset ℤ := Finset.univ.image fun x : EnhancedState D => x.homologicalDegree o
  refine ⟨(insert 0 I).sup K, fun k hk i j => ?_⟩
  obtain ⟨-, -, hmax, -, -, hs, -⟩ := leeHomology_of_isPlanar o D.isPlanar h1
  by_cases hi : i = 0
  · subst hi
    obtain ⟨e⟩ := hK 0 k (le_trans (Finset.le_sup (Finset.mem_insert_self _ _)) hk) j
    obtain ⟨e'⟩ := nonempty_grHomology_equiv o h1 j
    have hrank := finrank_leeHomology_of_numComponents_eq_one D.isPlanar h1
    have : FiniteDimensional ℚ (LeeHomology D) := Module.finite_of_finrank_eq_succ hrank
    have hanti : Antitone (leeFiltration D o) := inducedFiltration_antitone _ _
      fun p q hpq f hf => (mem_qFiltration_iff _ _ _ _).2 fun x hx =>
        hpq.trans ((mem_qFiltration_iff _ _ _ _).1 hf x hx)
    have hq := Submodule.finrank_quotient_add_finrank
      ((leeFiltration D o (j + 1)).submoduleOf (leeFiltration D o j))
    rw [(Submodule.submoduleOfEquivOfLe (hanti (show j ≤ j + 1 by omega))).finrank_eq,
      finrank_leeFiltration o h1, finrank_leeFiltration o h1] at hq
    have hdim := (e.trans e').finrank_eq
    refine ⟨fun hj => ?_, fun hj => ?_⟩
    · rw [hdim]
      split_ifs at hq <;> omega
    · have : FiniteDimensional ℚ (leePage D o k 0 j) :=
        Module.Finite.equiv (e.trans e').symm
      refine (Module.finrank_zero_iff (R := ℚ)).1 ?_
      rw [hdim]
      split_ifs at hq <;> omega
  · refine ⟨fun hc => absurd hc.1 hi, fun _ => ?_⟩
    by_cases hI : i ∈ I
    · obtain ⟨e⟩ := hK i k (le_trans (Finset.le_sup (Finset.mem_insert_of_mem hI)) hk) j
      have : Subsingleton
          (grHomology (leeDifferential D) (leeDifferential D) (qFiltrationDegree D o i) j) := by
        rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top]
        exact fun z hz => Submodule.mem_sup_right
          ⟨hz.1, mem_range_of_ne_zero o h1 hi hz.1 hz.2⟩
      exact e.injective.subsingleton
    · unfold leePage
      rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top]
      rintro z ⟨hz, -⟩
      have h0 : z = 0 := funext fun x => by_contra fun hx => hI (Finset.mem_image.2
        ⟨x, Finset.mem_univ x, ((mem_qFiltrationDegree_iff o i j z).1 hz x hx).1⟩)
      rw [h0]
      exact Submodule.zero_mem _

end FurtherTheory
