/-
A bare tower with `Vₛ = 0` kills the part of the plane beyond the column.
-/
import Canon.Lemmas.KnotFloer.PlusCone.TauBound
import Canon.Lemmas.KnotFloer.SurgeryFormula.DeltaHomology

/-!
# The kernel of `vₛ` when `A⁺ₛ` is a bare tower

When the part of `A⁺ₛ` killed by `U` has homology of rank one, `A⁺ₛ` has no class outside its
tower.  If moreover `Vₛ = 0` then `vₛ` is injective on homology and, being onto, the kernel
`C{i < 0, j ≥ s}` is acyclic.  For `s` one less than the greatest Alexander grading that kernel is
the top group of knot Floer homology, as in the proof that an L-space knot with `V₀ = 0` is the
unknot.

## Main results

* `KnotFloer.PlusCone.IsTowerLift.span_of_isSphereClass`: the bare tower.
* `KnotFloer.PlusCone.mem_range_of_belowColumn_cycle`: the acyclicity.
* `KnotFloer.PlusCone.regionBasis_belowColumn_eq`: the top group.
-/

noncomputable section

open Finsupp

namespace KnotFloer.SurgeryFormula.Tower

variable {B : Type*}

/-- A tower with its grading lowered by `m`. -/
def shift (T : Tower B) (m : ℤ) : Tower B where
  d := T.d
  U := T.U
  S := T.S
  gr p := T.gr p - m
  d_sq := T.d_sq
  U_d := T.U_d
  U_S := T.U_S
  exists_pow_eq_zero := T.exists_pow_eq_zero
  d_hom p q hq := by
    have := T.d_hom p q hq
    simp only [] at *
    omega
  U_hom p q hq := by
    have := T.U_hom p q hq
    simp only [] at *
    omega
  S_hom p q hq := by
    have := T.S_hom p q hq
    simp only [] at *
    omega

/-- The degrees of a lowered tower. -/
theorem shift_deg (T : Tower B) (m e : ℤ) : (T.shift m).deg e = T.deg (e + m) := by
  refine congrArg (supported (ZMod 2) (ZMod 2)) (Set.ext fun p => ?_)
  simp only [shift, Set.mem_ofPred_eq]
  omega

end KnotFloer.SurgeryFormula.Tower

namespace KnotFloer.PlusCone

open SurgeryFormula HatCone

variable {G : Type*} {C : KnotComplex G} {s : ℤ} {b : ℤ → (bComplex C).Chain}
  {t : ℤ → (aComplex C s).Chain}

/-- **A bare tower**: when one class, in some degree, spans the homology of the part of `A⁺ₛ`
killed by `U`, every homogeneous cycle of `A⁺ₛ` is a boundary or homologous to a class of the
tower. -/
theorem IsTowerLift.span_of_isSphereClass (ht : IsTowerLift C s b t)
    (hb : (columnTower C).IsSphereSeq b) {m : ℤ} {c : (aComplex C s).Chain}
    (hc : ((aTower C s).shift m).IsSphereClass c) {e : ℤ} {z : (aComplex C s).Chain}
    (hz : z ∈ (aTower C s).deg e) (hd : (aTower C s).d z = 0) :
    z ∈ LinearMap.range (aTower C s).d ∨
      ∃ k, e = 2 * k ∧ z - t k ∈ LinearMap.range (aTower C s).d := by
  obtain ⟨b', hb', -⟩ := hc.exists_sphereSeq
  have hspan : ∀ e', ∀ w ∈ (aTower C s).deg e', (aTower C s).d w = 0 →
      w ∈ LinearMap.range (aTower C s).d ∨
        ∃ j, e' - m = 2 * j ∧ w - b' j ∈ LinearMap.range (aTower C s).d := fun e' w hw hwd =>
    hb'.span (e' - m) w (by rw [Tower.shift_deg, sub_add_cancel]; exact hw) hwd
  obtain ⟨j₀, hj₀, h₀⟩ := (hspan 0 (t 0) (by simpa using ht.mem_deg 0) (ht.d_eq 0)).resolve_left
    (ht.notMem_range_of_nonneg hb le_rfl)
  have hj₀' : 0 ≤ j₀ := by
    by_contra hlt
    rw [hb'.eq_zero j₀ (not_le.1 hlt), sub_zero] at h₀
    exact ht.notMem_range_of_nonneg hb le_rfl h₀
  have hbot : t (-j₀) ∉ LinearMap.range (aTower C s).d := fun hmem => by
    have h := (aTower C s).pow_U_mem_range j₀.toNat h₀
    have e1 : ((aTower C s).U ^ j₀.toNat) (t 0) = t (-j₀) := by
      conv_rhs => rw [← Tower.pow_U_seq ht.U_eq j₀.toNat (-j₀)]
      rw [show -j₀ + (j₀.toNat : ℤ) = 0 by omega]
    have e2 : ((aTower C s).U ^ j₀.toNat) (b' j₀) = b' 0 := by
      conv_rhs => rw [← Tower.pow_U_seq hb'.U_eq j₀.toNat 0]
      rw [show 0 + (j₀.toNat : ℤ) = j₀ by omega]
      rfl
    rw [map_sub, e1, e2] at h
    exact hb'.notMem_range 0 le_rfl
      (show _ ∈ LinearMap.range (aTower C s).d by simpa using sub_mem hmem h)
  rcases hspan e z hz hd with h | ⟨j, hj, h⟩
  · exact Or.inl h
  rcases lt_or_ge j 0 with hneg | hpos
  · rw [hb'.eq_zero j hneg, sub_zero] at h
    exact Or.inl h
  refine Or.inr ⟨j - j₀, by omega, ?_⟩
  obtain ⟨j', hj', h'⟩ := (hspan _ _ (ht.mem_deg (j - j₀)) (ht.d_eq _)).resolve_left fun hmem =>
    hbot (ht.mem_range_of_le (by omega) hmem)
  obtain rfl : j' = j := by omega
  simpa using sub_mem h h'

/-- With `Vₛ = 0` a bare tower maps injectively to that of `B⁺`. -/
theorem mem_range_of_vertical_mem_range (ht : IsTowerLift C s b t)
    (hb : (columnTower C).IsSphereSeq b) (hV : vee C s = 0) {e : ℤ} {z : (aComplex C s).Chain}
    (hspan : z ∈ LinearMap.range (aTower C s).d ∨
      ∃ k, e = 2 * k ∧ z - t k ∈ LinearMap.range (aTower C s).d)
    (hv : (verticalMap C s).1 z ∈ LinearMap.range (columnTower C).d) :
    z ∈ LinearMap.range (aTower C s).d := by
  rcases hspan with h | ⟨k, -, h⟩
  · exact h
  rcases lt_or_ge k 0 with hneg | hpos
  · have hk : t k ∈ LinearMap.range (aTower C s).d := by
      by_contra hne
      have := (ht.isLeast_vee hb).2 hne
      omega
    simpa using add_mem h hk
  · obtain ⟨u, hu⟩ := h
    have h' := sub_mem hv (LinearMap.mem_range_self (columnTower C).d ((verticalMap C s).1 u))
    rw [← isChainMap_vertical.map_d, hu, map_sub, ht.map_v, sub_sub_cancel] at h'
    exact absurd h' (hb.notMem_range k hpos)

/-- The levels of `A⁺ₛ` outside `B⁺`: `i < 0` and `j ≥ s`. -/
def belowColumn (s : ℤ) : Set (ℤ × ℤ) :=
  {p | p.1 < 0 ∧ s ≤ p.2}

/-- For `s` one less than a bound of the Alexander grading the levels outside `B⁺` are the top
Alexander grading at `i = -1`. -/
theorem regionBasis_belowColumn_eq (h : ∀ x, C.alexander x ≤ s + 1) :
    regionBasis C.alexander (belowColumn s) =
      {p | p.2 = -1 ∧ C.alexander p.1 = s + 1} := by
  ext ⟨x, a⟩
  have := h x
  simp only [regionBasis, belowColumn, Set.mem_ofPred_eq]
  omega

/-- **The kernel of `vₛ` is acyclic**, when `A⁺ₛ` is a bare tower and `Vₛ = 0`. -/
theorem mem_range_of_belowColumn_cycle (hcol : HasSphereColumn C) (hV : vee C s = 0) {m : ℤ}
    {c : (aComplex C s).Chain} (hc : ((aTower C s).shift m).IsSphereClass c)
    {ζ : regionBasis C.alexander (belowColumn s) →₀ ZMod 2}
    (hζ : regionDifferential C (belowColumn s) ζ = 0) :
    ζ ∈ LinearMap.range (regionDifferential C (belowColumn s)) := by
  classical
  obtain ⟨c₀, hc₀⟩ := hcol
  obtain ⟨b, hb, -⟩ := hc₀.exists_sphereSeq
  obtain ⟨t, ht⟩ := exists_towerLift hb s
  let S := regionBasis C.alexander (belowColumn s)
  let gr : S → ℤ := fun p => infinityGrading C.maslov p.1
  have hdS : IsHomogeneous gr gr (-1) (regionDifferential C (belowColumn s)) :=
    isHomogeneous_projection _ _ _ fun p q hq => (C.mem_support_infinityDifferential hq).2
  suffices h : ∀ e, ∀ w ∈ supported (ZMod 2) (ZMod 2) {p | gr p = e},
      regionDifferential C (belowColumn s) w = 0 →
        w ∈ LinearMap.range (regionDifferential C (belowColumn s)) by
    rw [← sum_filter_degree (gr := gr) ζ]
    exact sum_mem fun e _ => h e _ (filter_mem_degree (gr := gr) ζ e)
      (by rw [← filter_apply hdS, hζ, Finsupp.filter_zero])
  intro e w hw hwd
  have hSA : S ⊆ regionBasis C.alexander (aRegion s) := fun p hp => by
    simp only [S, regionBasis, aRegion, belowColumn, Set.mem_ofPred_eq, le_max_iff] at *
    omega
  have hcomm := projection_id_comm (C := C) (S := belowColumn s) (T := aRegion s)
    fun p hp r hr hle => by
      simp only [belowColumn, aRegion, Set.mem_ofPred_eq, le_max_iff] at hp hr ⊢
      have := Prod.le_def.1 hle
      omega
  let ι : (S →₀ ZMod 2) →ₗ[ZMod 2] (aComplex C s).Chain := projection LinearMap.id S _
  have hιd : ∀ v, ι (regionDifferential C (belowColumn s) v) = (aTower C s).d (ι v) :=
    LinearMap.congr_fun hcomm
  have hιhom : IsHomogeneous gr (aTower C s).gr 0 ι :=
    isHomogeneous_projection (infinityGrading C.maslov) (infinityGrading C.maslov) 0 fun p q hq => by
      rw [Finset.mem_singleton.1 (support_single_subset hq), add_zero]
  have hιv : ∀ v, (verticalMap C s).1 (ι v) = 0 := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => exact (congrArg _ (map_zero ι)).trans (map_zero _)
    | add u w hu hw => rw [map_add, map_add, hu, hw, add_zero]
    | single p a =>
      rw [← smul_single_one p a, map_smul, map_smul]
      refine smul_eq_zero_of_right _ ?_
      rw [verticalMap_eq_shift, show ι (single p 1) = projection (infinityShift G 0) S _ (single p 1)
        by rw [infinityShift_zero],
        projection_shift_single 0 S _ p (by rw [sub_zero]; exact hSA p.2),
        projection_shift_single_eq_zero]
      intro h'
      have h1 : p.1.2 < 0 := p.2.1
      have h2 : (0 : ℤ) ≤ p.1.2 - 0 - 0 := h'
      omega
  have hιw : ι w ∈ (aTower C s).deg e := by simpa using apply_mem_supported hιhom hw
  have hιwd : (aTower C s).d (ι w) = 0 := by rw [← hιd, hwd, map_zero]
  have hr := mem_range_of_vertical_mem_range ht hb hV (ht.span_of_isSphereClass hb hc hιw hιwd)
    (by rw [hιv]; exact zero_mem _)
  obtain ⟨u, hu, hdu⟩ := (aTower C s).exists_preimage_deg hιw hr
  have hvu : (verticalMap C s).1 u ∈ (columnTower C).deg (e + 1) := by
    simpa using apply_mem_supported isChainMap_vertical.hom hu
  have hvud : (columnTower C).d ((verticalMap C s).1 u) = 0 := by
    rw [← isChainMap_vertical.map_d, hdu, hιv]
  obtain ⟨y, hyd, hy⟩ : ∃ y, (aTower C s).d y = 0 ∧
      (verticalMap C s).1 y = (verticalMap C s).1 u := by
    rcases hb.span _ _ hvu hvud with h | ⟨k, hk, h⟩
    · obtain ⟨x, hx, hxu⟩ := (columnTower C).exists_preimage_deg hvu h
      obtain ⟨x', -, rfl⟩ := exists_vertical_preimage (s := s) hx
      exact ⟨(aTower C s).d x', (aTower C s).d_sq _, by rw [isChainMap_vertical.map_d, hxu]⟩
    · obtain ⟨x, hx, hxu⟩ := (columnTower C).exists_preimage_deg
        (sub_mem hvu (hk ▸ hb.mem_deg k)) h
      obtain ⟨x', -, rfl⟩ := exists_vertical_preimage (s := s) hx
      exact ⟨(aTower C s).d x' + t k, by rw [map_add, (aTower C s).d_sq, ht.d_eq, add_zero],
        by rw [map_add, isChainMap_vertical.map_d, hxu, ht.map_v, sub_add_cancel]⟩
  have hu' : (verticalMap C s).1 (u - y) = 0 := by rw [map_sub, hy, sub_self]
  refine ⟨projection LinearMap.id _ S (u - y), projection_id_injective_of_subset hSA ?_⟩
  rw [show projection LinearMap.id S _ (regionDifferential C (belowColumn s)
      (projection LinearMap.id _ S (u - y))) = (aTower C s).d (ι (projection LinearMap.id _ S (u - y)))
    from hιd _]
  have hsupp : ι (projection LinearMap.id _ S (u - y)) = u - y := by
    refine projection_id_projection_id _ fun p hp => ?_
    by_contra hne
    refine hp ?_
    have hB : (p.1.1, p.1.2 - 0) ∈ (bComplex C).basis := by
      rw [sub_zero]
      have h0 : (0 : ℤ) ≤ max p.1.2 (p.1.2 + C.alexander p.1.1 - s) := p.2
      have h1 : ¬ (p.1.2 < 0 ∧ s ≤ p.1.2 + C.alexander p.1.1) := hne
      show (0 : ℤ) ≤ p.1.2
      omega
    rw [← PlusCone.projection_shift_apply 0 _ _ (u - y) p hB, ← verticalMap_eq_shift, hu']
    rfl
  exact (congrArg (aTower C s).d hsupp).trans (by rw [map_sub, hyd, sub_zero, hdu])

end KnotFloer.PlusCone
