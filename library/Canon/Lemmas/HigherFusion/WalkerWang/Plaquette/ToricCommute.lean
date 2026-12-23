/-
The plaquette terms of the toric code commute.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.Projection
import Canon.Lemmas.HigherFusion.WalkerWang.ToricGroundState

/-!
# The plaquette terms of the toric code commute

On a configuration admissible on the loop of a plaquette the term is the average of the
configuration and of the one with the loop flipped.  Flips of two loops commute and neither spoils
admissibility on the other loop, so any two plaquette terms commute, in every volume that holds
them.  A configuration less its flip is killed.

## Main definitions

* `HigherFusion.WalkerWang.flipConfig`: a configuration with a loop flipped.

## Main results

* `HigherFusion.WalkerWang.commute_plaquetteTerm_toric`: the plaquette terms commute.
* `HigherFusion.WalkerWang.plaquetteTerm_toric_kills_flux`: a flux through a plaquette is killed.
-/

namespace HigherFusion.WalkerWang

open CombinatorialMapB LatticeConjectures LatticeConjectures.SignModel FusionTheory Quantum.Lattice

set_option synthInstance.maxSize 2000

variable {Λ : Finset Site}

/-- The labels of a configuration. -/
noncomputable def labelling (c : ∀ y : Λ, Fin (localDim (signTheory false) y)) : Edge → ℤˣ :=
  flowLabel exampleLattice (signTheory false) c

/-- A configuration is admissible on the loop of a plaquette. -/
def IsAdmissibleOn (P : Plaquette) (c : ∀ y : Λ, Fin (localDim (signTheory false) y)) : Prop :=
  ∀ i, IsAdmissibleAt exampleLattice (signTheory false) c (visit exampleLattice P i).node

open scoped Classical in
/-- A configuration with the loop of a plaquette multiplied by a sign. -/
noncomputable def flipConfig (P : Plaquette) (t : ℤˣ)
    (c : ∀ y : Λ, Fin (localDim (signTheory false) y)) :
    ∀ y : Λ, Fin (localDim (signTheory false) y) := fun y =>
  if (y : Site) ∈ plaquetteSites exampleLattice P then
    toricConfig (labelling c * loopFlip P t) Λ y
  else c y

/-- At the sites of the plaquette a flip gives the configuration of the multiplied labels. -/
theorem flipConfig_of_mem {P : Plaquette} {t : ℤˣ}
    (c : ∀ y : Λ, Fin (localDim (signTheory false) y)) {y : Λ}
    (hy : (y : Site) ∈ plaquetteSites exampleLattice P) :
    flipConfig P t c y = toricConfig (labelling c * loopFlip P t) Λ y :=
  if_pos hy

/-- Elsewhere a flip leaves the configuration. -/
theorem flipConfig_of_not_mem {P : Plaquette} {t : ℤˣ}
    (c : ∀ y : Λ, Fin (localDim (signTheory false) y)) {y : Λ}
    (hy : (y : Site) ∉ plaquetteSites exampleLattice P) :
    flipConfig P t c y = c y :=
  if_neg hy

/-- The sites of a node of the loop belong to the plaquette. -/
theorem nodeSites_visit_subset (P : Plaquette) (i : Fin (loopLength exampleLattice P)) :
    nodeSites exampleLattice (visit exampleLattice P i).node ⊆ plaquetteSites exampleLattice P :=
  fun y hy => by
    unfold plaquetteSites
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hy⟩

/-- A configuration admissible at a node has closed labels there. -/
theorem isClosedAt_labelling {x : Node} (hX : nodeSites exampleLattice x ⊆ Λ)
    {c : ∀ y : Λ, Fin (localDim (signTheory false) y)}
    (hc : IsAdmissibleAt exampleLattice (signTheory false) c x) : IsClosedAt (labelling c) x := by
  classical
  refine (isAdmissibleAt_toricConfig (labelling c) x hX).1
    ((isAdmissibleAt_semionConfig (labelling c) x hX).2 ?_)
  obtain ⟨⟨a, b, e, v⟩, -, hs⟩ := hc
  obtain ⟨hE, ho, huniq⟩ := orderedEnds_spec (decide (x.1.2.2 = 0))
    ⟨x.2, x.2.isLt.trans_eq (nodeTotal_eq x.1).symm⟩
  set t := orderedEnds (decide (x.1.2.2 = 0)) x.2
  have hends : exampleLattice.ends x = {t.1, t.2.1, t.2.2} := (ends_exampleLattice x).trans hE
  have hq : exampleLattice.IsCounterclockwise (exampleLattice.endVec t.1)
      (exampleLattice.endVec t.2.1) (exampleLattice.endVec t.2.2) ∧
      exampleLattice.leaves t.2.1 = exampleLattice.leaves t.2.2 ∧
        exampleLattice.leaves t.1 ≠ exampleLattice.leaves t.2.1 := by
    have hd := (huniq t.1 (by simp [hE]) t.2.1 (by simp [hE]) t.2.2 (by simp [hE])).1
    simp only [exampleLattice, endVec_latticeAlong, leaves_latticeAlong, isCounterclockwise_iff hd]
    simpa [inOrder, and_assoc] using ho
  have h := hs t.1 t.2.1 t.2.2 (by simp [hends]) (by simp [hends]) (by simp [hends]) hq.1 hq.2.1
    hq.2.2
  have habe : a * b = e := v.down
  simp only [labelling]
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h
  · exact habe
  · exact (mul_comm _ _).trans habe

/-- At the sites of a plaquette a configuration admissible on its loop is that of its labels. -/
theorem eq_toricConfig_of_isAdmissibleOn {P : Plaquette}
    (hP : plaquetteSites exampleLattice P ⊆ Λ) {c : ∀ y : Λ, Fin (localDim (signTheory false) y)}
    (hc : IsAdmissibleOn P c) :
    (∀ i, IsClosedAt (labelling c) (visit exampleLattice P i).node) ∧
      ∀ y : Λ, (y : Site) ∈ plaquetteSites exampleLattice P →
        c y = toricConfig (labelling c) Λ y := by
  classical
  have hedge : ∀ (e : Edge) (h : Sum.inl e ∈ Λ), c ⟨_, h⟩ = toricConfig (labelling c) Λ ⟨_, h⟩ :=
    fun e h => apply_eq_of_flowLabel_eq (S := exampleLattice) h
      (flowLabel_toricConfig (labelling c) e h).symm
  have hclosed : ∀ i, IsClosedAt (labelling c) (visit exampleLattice P i).node := fun i =>
    isClosedAt_labelling ((nodeSites_visit_subset P i).trans hP) (hc i)
  refine ⟨hclosed, ?_⟩
  rintro ⟨y, hyΛ⟩ hy
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ := mem_plaquetteSites_cases hy
  · have hst := stateOn_node_eq c (labelling c) ((nodeSites_visit_subset P i).trans hP) (hc i)
      (hclosed i) fun _ _ => rfl
    rw [nodeState, dif_pos hyΛ, nodeState, dif_pos hyΛ] at hst
    exact (Fintype.equivFin _).symm.injective (Option.some.inj hst)
  · exact hedge _ hyΛ
  · exact hedge _ hyΛ

/-- The label of an edge reads only its own site. -/
theorem flowLabel_congr_site {c d : ∀ y : Λ, Fin (localDim (signTheory false) y)} {e : Edge}
    (h : Sum.inl e ∈ Λ) (hcd : c ⟨_, h⟩ = d ⟨_, h⟩) :
    flowLabel exampleLattice (signTheory false) c e =
      flowLabel exampleLattice (signTheory false) d e := by
  simp only [flowLabel, stateOn, dif_pos h, hcd]

/-- The labels of a flipped configuration are the flipped labels. -/
theorem labelling_flipConfig {P : Plaquette} (hP : plaquetteSites exampleLattice P ⊆ Λ) (t : ℤˣ)
    (c : ∀ y : Λ, Fin (localDim (signTheory false) y)) :
    labelling (flipConfig P t c) = labelling c * loopFlip P t := by
  classical
  funext e
  by_cases hΛ : Sum.inl e ∈ Λ
  · by_cases he : Sum.inl e ∈ plaquetteSites exampleLattice P
    · exact (flowLabel_congr_site hΛ (if_pos he)).trans
        (flowLabel_toricConfig (labelling c * loopFlip P t) e hΛ)
    · rw [Pi.mul_apply, loopFlip_eq_one P t he, mul_one]
      exact flowLabel_congr_site hΛ (if_neg he)
  · rw [Pi.mul_apply, loopFlip_eq_one P t fun he => hΛ (hP he), mul_one]
    simp only [labelling, flowLabel, dif_neg hΛ]

/-- Away from the nodes of a loop a flip changes nothing that admissibility reads, and at them
both configurations are admissible. -/
theorem isAdmissibleOn_flipConfig {P Q : Plaquette} (hP : plaquetteSites exampleLattice P ⊆ Λ)
    (hQ : plaquetteSites exampleLattice Q ⊆ Λ) {c : ∀ y : Λ, Fin (localDim (signTheory false) y)}
    (hc : IsAdmissibleOn Q c) (t : ℤˣ) :
    IsAdmissibleOn P (flipConfig Q t c) ↔ IsAdmissibleOn P c := by
  classical
  obtain ⟨hclosed, heq⟩ := eq_toricConfig_of_isAdmissibleOn hQ hc
  refine forall_congr' fun i => ?_
  have hX := (nodeSites_visit_subset P i).trans hP
  by_cases hx : ∃ j, (visit exampleLattice P i).node = (visit exampleLattice Q j).node
  · obtain ⟨j, hj⟩ := hx
    rw [hj]
    refine iff_of_true ?_ (hc j)
    have hsub := nodeSites_visit_subset Q j
    refine ((isAdmissibleAt_congr (hsub.trans hQ) (hsub.trans hQ) fun y hy => ?_).1
      ((isAdmissibleAt_toricConfig (labelling c * loopFlip Q t) _ (hsub.trans hQ)).2
        ((hclosed j).mul (prod_loopFlip Q t _))))
    exact (if_pos (hsub hy)).symm
  · refine isAdmissibleAt_congr hX hX fun y hy => ?_
    by_cases hyQ : y ∈ plaquetteSites exampleLattice Q
    · refine (if_pos hyQ).trans ((heq ⟨y, _⟩ hyQ).trans ?_).symm
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exfalso
        obtain ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩ := mem_plaquetteSites_cases hyQ
        · exact hx ⟨j, Sum.inr.inj hj⟩
        · exact Sum.inr_ne_inl hj
        · exact Sum.inr_ne_inl hj
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
        have h1 : loopFlip Q t (endEdge (visit exampleLattice P i).node e) = 1 :=
          if_neg fun ⟨j, hj⟩ => by
            rcases eq_visit_of_endEdge_eq Q he hj with ⟨h, -⟩ | ⟨h, -⟩ <;> exact hx ⟨_, h⟩
        refine congrArg (Fintype.equivFin (SiteState (signTheory true) (Sum.inl _))) ?_
        exact (show (labelling c * loopFlip Q t) _ = labelling c _ by
          rw [Pi.mul_apply, h1, mul_one]).symm
    · exact if_neg hyQ

open scoped Classical in
/-- Where two flips lead: both loops are multiplied, the rest is left. -/
theorem flipConfig_flipConfig {P Q : Plaquette} (hQ : plaquetteSites exampleLattice Q ⊆ Λ)
    (c : ∀ y : Λ, Fin (localDim (signTheory false) y)) (s t : ℤˣ) (y : Λ) :
    flipConfig P s (flipConfig Q t c) y =
      if (y : Site) ∈ plaquetteSites exampleLattice P ∨ (y : Site) ∈ plaquetteSites exampleLattice Q
      then toricConfig (labelling c * loopFlip P s * loopFlip Q t) Λ y else c y := by
  by_cases hy : (y : Site) ∈ plaquetteSites exampleLattice P
  · rw [flipConfig_of_mem _ hy, labelling_flipConfig hQ, mul_right_comm, if_pos (Or.inl hy)]
  · rw [flipConfig_of_not_mem _ hy]
    by_cases hy' : (y : Site) ∈ plaquetteSites exampleLattice Q
    · rw [flipConfig_of_mem _ hy', if_pos (Or.inr hy'), mul_right_comm,
        toricConfig_mul_loopFlip_apply P s _ y hy]
    · rw [flipConfig_of_not_mem _ hy', if_neg fun h => h.elim hy hy']

/-- Flips of two loops commute. -/
theorem flipConfig_comm {P Q : Plaquette} (hP : plaquetteSites exampleLattice P ⊆ Λ)
    (hQ : plaquetteSites exampleLattice Q ⊆ Λ) (c : ∀ y : Λ, Fin (localDim (signTheory false) y))
    (s t : ℤˣ) :
    flipConfig P s (flipConfig Q t c) = flipConfig Q t (flipConfig P s c) := by
  classical
  funext y
  rw [flipConfig_flipConfig hQ, flipConfig_flipConfig hP, mul_right_comm]
  exact if_congr or_comm rfl rfl

/-- Configurations that agree on a set of sites restrict to one. -/
theorem restrict_eq {X : Finset Site} (h : X ⊆ Λ)
    {u v : ∀ y : Λ, Fin (localDim (signTheory false) y)}
    (huv : ∀ y : Λ, (y : Site) ∈ X → u y = v y) :
    (fun y : X => u ⟨y, h y.2⟩) = fun y : X => v ⟨y, h y.2⟩ :=
  funext fun y => huv _ y.2

/-- A configuration given on a set of sites by one configuration and off it by another. -/
theorem eq_iff_restrict {X : Finset Site} (h : X ⊆ Λ)
    {a c d f : ∀ y : Λ, Fin (localDim (signTheory false) y)}
    (hin : ∀ y : Λ, (y : Site) ∈ X → f y = d y) (hout : ∀ y : Λ, (y : Site) ∉ X → f y = c y) :
    ((∀ y : Λ, (y : Site) ∉ X → a y = c y) ∧
      (fun y : X => a ⟨y, h y.2⟩) = fun y : X => d ⟨y, h y.2⟩) ↔ a = f := by
  constructor
  · rintro ⟨h₁, h₂⟩
    funext y
    by_cases hy : (y : Site) ∈ X
    · exact (congrFun h₂ ⟨y, hy⟩).trans (hin y hy).symm
    · exact (h₁ y hy).trans (hout y hy).symm
  · rintro rfl
    exact ⟨hout, funext fun y => hin _ y.2⟩

/-- Admissibility is read on the sites of the node. -/
theorem isAdmissibleAt_restrict {X : Finset Site} (h : X ⊆ Λ) {x : Node}
    {c : ∀ y : Λ, Fin (localDim (signTheory false) y)}
    (hx : nodeSites exampleLattice x ⊆ X) :
    IsAdmissibleAt exampleLattice (signTheory false) (fun y : X => c ⟨y, h y.2⟩) x ↔
      IsAdmissibleAt exampleLattice (signTheory false) c x :=
  isAdmissibleAt_congr hx (hx.trans h) fun _ _ => rfl

open scoped Classical in
/-- **A column of a plaquette term at any configuration.** -/
theorem opMatrix_includeOp_plaquetteTerm_toric {P : Plaquette}
    (hP : plaquetteSites exampleLattice P ⊆ Λ)
    (a c : ∀ y : Λ, Fin (localDim (signTheory false) y)) :
    opMatrix (includeOp hP (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P))
        a c =
      if IsAdmissibleOn P c then 2⁻¹ * ∑ t : ℤˣ, if a = flipConfig P t c then 1 else 0 else 0 := by
  have hsub := nodeSites_visit_subset P
  rw [opMatrix_includeOp]
  by_cases hc : IsAdmissibleOn P c
  · obtain ⟨hclosed, heq⟩ := eq_toricConfig_of_isAdmissibleOn hP hc
    rw [if_pos hc, (restrict_eq hP heq).trans (toricConfig_restrict (labelling c) hP),
      plaquetteTerm_toric_apply P (labelling c) hclosed]
    have hflip : ∀ t, _ ↔ a = flipConfig P t c := fun t =>
      eq_iff_restrict hP (d := toricConfig (labelling c * loopFlip P t) Λ)
        (fun _ => flipConfig_of_mem c) (fun _ => flipConfig_of_not_mem c)
    simp only [toricConfig_restrict _ hP] at hflip
    by_cases hout : ∀ y : Λ, (y : Site) ∉ plaquetteSites exampleLattice P → a y = c y
    · rw [if_pos hout]
      exact congrArg _ (Finset.sum_congr rfl fun t _ =>
        if_congr ⟨fun h => (hflip t).1 ⟨hout, h⟩, fun h => ((hflip t).2 h).2⟩ rfl rfl)
    · rw [if_neg hout, Finset.sum_eq_zero fun t _ => if_neg fun h => hout ((hflip t).2 h).1,
        mul_zero]
  · rw [if_neg hc]
    split_ifs
    · refine (plaquetteTerm_entries _ _ _).trans (if_neg fun h => hc fun i => ?_)
      exact (isAdmissibleAt_restrict hP (hsub i)).1 (h.2 i)
    · rfl

open scoped Classical in
/-- **The plaquette terms of the toric code commute**, adjacent ones included. -/
theorem commute_plaquetteTerm_toric {P Q : Plaquette}
    (hP : plaquetteSites exampleLattice P ⊆ Λ) (hQ : plaquetteSites exampleLattice Q ⊆ Λ) :
    Commute
      (includeOp hP (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P))
      (includeOp hQ (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) Q)) := by
  have key : ∀ {P Q : Plaquette} (hP : plaquetteSites exampleLattice P ⊆ Λ)
      (hQ : plaquetteSites exampleLattice Q ⊆ Λ)
      (a c : ∀ y : Λ, Fin (localDim (signTheory false) y)),
      ∑ m, opMatrix (includeOp hP (plaquetteTerm exampleLattice (signTheory false)
          (signBraiding false) P)) a m *
        opMatrix (includeOp hQ (plaquetteTerm exampleLattice (signTheory false)
          (signBraiding false) Q)) m c =
      if IsAdmissibleOn P c ∧ IsAdmissibleOn Q c then
        4⁻¹ * ∑ s : ℤˣ, ∑ t : ℤˣ, if a = flipConfig P s (flipConfig Q t c) then 1 else 0
      else 0 := by
    intro P Q hP hQ a c
    simp only [opMatrix_includeOp_plaquetteTerm_toric]
    by_cases hq : IsAdmissibleOn Q c
    · simp only [if_pos hq, Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, isAdmissibleOn_flipConfig hP hQ hq]
      by_cases hp : IsAdmissibleOn P c
      · simp only [if_pos hp, if_pos (And.intro hp hq), ite_mul, zero_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        norm_num
      · simp only [if_neg hp, if_neg (fun h : _ ∧ _ => hp h.1), zero_mul, Finset.sum_const_zero]
    · simp only [if_neg hq, if_neg (fun h : _ ∧ _ => hq h.2), mul_zero, Finset.sum_const_zero]
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm ?_
  rw [map_mul, map_mul]
  refine Matrix.ext fun a c => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (key hP hQ a c).trans (Eq.trans ?_ (key hQ hP a c).symm)
  by_cases h : IsAdmissibleOn P c ∧ IsAdmissibleOn Q c
  · rw [if_pos h, if_pos h.symm, Finset.sum_comm]
    simp only [flipConfig_comm hP hQ c]
  · rw [if_neg h, if_neg fun h' => h h'.symm]

open scoped Classical in
/-- **A flux is killed**: the term annihilates a configuration less the one with the loop
flipped, and this difference is not zero. -/
theorem plaquetteTerm_toric_kills_flux {P : Plaquette}
    (hP : plaquetteSites exampleLattice P ⊆ Λ) {c : ∀ y : Λ, Fin (localDim (signTheory false) y)}
    (hc : IsAdmissibleOn P c) :
    includeOp hP (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P)
        (EuclideanSpace.single c 1 - EuclideanSpace.single (flipConfig P (-1) c) 1) = 0 ∧
      flipConfig P (-1) c ≠ c := by
  obtain ⟨-, heq⟩ := eq_toricConfig_of_isAdmissibleOn hP hc
  have h1 : flipConfig P 1 c = c := by
    funext y
    by_cases hy : (y : Site) ∈ plaquetteSites exampleLattice P
    · have hmul : labelling c * loopFlip P 1 = labelling c := funext fun e => by simp [loopFlip]
      exact (if_pos hy).trans ((congrArg (fun l => toricConfig l Λ y) hmul).trans (heq y hy).symm)
    · exact if_neg hy
  have hff : ∀ s, flipConfig P s (flipConfig P (-1) c) = flipConfig P (-s) c := fun s => by
    funext y
    rw [flipConfig_flipConfig hP, mul_assoc, ← loopFlip_mul, mul_neg, mul_one]
    exact if_congr (or_self_iff) rfl rfl
  refine ⟨PiLp.ext fun a => ?_, fun h => ?_⟩
  · have happly : ∀ d, includeOp hP (plaquetteTerm exampleLattice (signTheory false)
        (signBraiding false) P) (EuclideanSpace.single d 1) a =
          opMatrix (includeOp hP (plaquetteTerm exampleLattice (signTheory false)
            (signBraiding false) P)) a d := fun d => by
      rw [opMatrix]
      conv_lhs => rw [← (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply
        (includeOp hP (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P))]
      rw [EuclideanSpace.single, ← PiLp.toLp_single, Matrix.toEuclideanCLM_toLp,
        Matrix.mulVec_single_one]
      rfl
    rw [map_sub]
    change _ - _ = (0 : ℂ)
    refine sub_eq_zero.2 ((happly c).trans (Eq.trans ?_ (happly (flipConfig P (-1) c)).symm))
    rw [opMatrix_includeOp_plaquetteTerm_toric,
      opMatrix_includeOp_plaquetteTerm_toric, if_pos hc,
      if_pos ((isAdmissibleOn_flipConfig hP hP hc (-1)).2 hc)]
    simp only [hff]
    exact congrArg _ (Equiv.sum_comp (Equiv.neg ℤˣ) fun t =>
      if a = flipConfig P t c then (1 : ℂ) else 0).symm
  · have hl := congrFun ((labelling_flipConfig hP (-1) c).symm.trans (congrArg labelling h))
      (endEdge (visit exampleLattice P ⟨0, NeZero.pos _⟩).node
        (visit exampleLattice P ⟨0, NeZero.pos _⟩).forth)
    rw [Pi.mul_apply, show loopFlip P (-1) _ = -1 from if_pos ⟨_, rfl⟩] at hl
    exact absurd hl (by
      generalize labelling c _ = u
      revert u; decide)

end HigherFusion.WalkerWang
