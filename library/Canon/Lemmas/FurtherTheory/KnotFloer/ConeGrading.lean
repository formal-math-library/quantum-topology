/-
The degrees of the surgery cones: an explicit formula and their uniqueness.
-/
import Canon.Lemmas.HeegaardFloer.HomogeneousClasses
import Canon.Lemmas.KnotFloer.PlusCone.ConeParts
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereAxes

/-!
# The grading of the surgery cones

On the cone with the labels themselves and step `n > 0` the grading adds `2 l σ + n l (l - 1)` to
the Maslov grading of the copies with the label `σ + l n`, for `0 ≤ σ < n`, and one less on those of
`B⁺`. For every step other than zero a grading which is the Maslov grading up to a constant on every
copy and which the differential lowers by one is this one up to a constant on each class of labels
modulo the step, and so are the degrees of the homology.

## Main results

* `FurtherTheory.SurgeryCone.coneShift_id`: the formula.
* `FurtherTheory.SurgeryCone.exists_periodic_of_isHomogeneous`: uniqueness of the grading.
* `FurtherTheory.SurgeryCone.exists_periodic_forall_mem_iff`: uniqueness of the degrees of the
  homology. -/

noncomputable section

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology KnotFloer KnotFloer.SurgeryFormula
  KnotFloer.PlusCone FurtherNotions.KnotFloer
open scoped Polynomial

namespace FurtherTheory.SurgeryCone

section Differential

variable {G : Type*} (C : KnotComplex G) (e : FlipEquivalence C) (s : ℤ → ℤ) (step : ℤ)

/-- The variable commutes with the differential of the cone of any flip. -/
theorem commute_coneU : Commute (coneU C s) (coneDifferential C e s step) :=
  commute_coneU_coneDifferential C e s step

/-- The differential of the cone of any flip squares to zero. -/
theorem differential_differential (v : ConeBasis C s →₀ ZMod 2) :
    coneDifferential C e s step (coneDifferential C e s step v) = 0 :=
  coneDifferential_coneDifferential C e s step v

end Differential

variable {G : Type*} {C : KnotComplex G} {s : ℤ → ℤ} {step : ℤ}

/-- The shift of the copies grows by `2 s n` from the label `n` to `n + step`. -/
theorem coneShift_add_step (hstep : step ≠ 0) (n : ℤ) :
    coneShift s step (n + step) = coneShift s step n + 2 * s n := by
  have h := coneShift_succ (fun k => s (n.fmod step + step * k)) (n.fdiv step)
  simp only [coneShift, Int.fdiv_one, Int.fmod_one, one_mul, zero_add, Int.fmod_add_mul_fdiv] at h
  rw [coneShift, coneShift, Int.add_fdiv_of_dvd_right (dvd_refl step), Int.fdiv_self hstep,
    Int.add_fmod_right]
  exact h

/-- The shift of the copy with the label `σ + l n`, for `σ` between `0`, included, and `n`. -/
theorem coneShift_id {n σ : ℤ} (hn : n ≠ 0) (hσ : σ.fdiv n = 0) (l : ℤ) :
    coneShift id n (σ + l * n) = 2 * l * σ + n * l * (l - 1) := by
  induction l using Int.induction_on with
  | zero => simp [coneShift, hσ]
  | succ l ih =>
    rw [show σ + ((l : ℤ) + 1) * n = σ + l * n + n by ring, coneShift_add_step hn, ih, id]
    ring
  | pred l ih =>
    have h := coneShift_add_step (s := id) hn (σ + (-(l : ℤ) - 1) * n)
    rw [show σ + (-(l : ℤ) - 1) * n + n = σ + -l * n by ring, ih, id] at h
    linear_combination -h

variable (e : FlipEquivalence C)

/-- The label of the copy that contains a basis element of the cone. -/
def coneLabel (s : ℤ → ℤ) : ConeBasis C s → ℤ :=
  Sum.elim (fun p => p.1) fun q => q.1

/-- The differential of the cone keeps the class of the label modulo the step. -/
theorem dvd_coneLabel_sub {x y : ConeBasis C s}
    (h : coneDifferential C e s step (single x 1) y ≠ 0) :
    step ∣ coneLabel s y - coneLabel s x := by
  classical
  have hy := mem_support_iff.2 h
  rcases x with ⟨n, p⟩ | ⟨n, p⟩
  · rw [show single (Sum.inl ⟨n, p⟩ : ConeBasis C s) (1 : ZMod 2) = coneInclA C s n (single p 1) by
      simp [coneInclA], coneDifferential_inclA] at hy
    rcases Finset.mem_union.1 (support_add hy) with h | h
    · rcases Finset.mem_union.1 (support_add h) with h' | h' <;>
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support h') <;> simp [coneLabel]
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support h)
      simp [coneLabel]
  · rw [show single (Sum.inr (n, p) : ConeBasis C s) (1 : ZMod 2) = coneInclB C s n (single p 1) by
      simp [coneInclB], coneDifferential_inclB] at hy
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hy)
    simp [coneLabel]

/-- For a step other than zero the differential of the cone lowers the grading by one. -/
theorem isHomogeneous_coneDifferential_of_ne_zero (hstep : step ≠ 0) :
    IsHomogeneous (coneGrading C s step) (coneGrading C s step) (-1)
      (coneDifferential C e s step) := by
  classical
  rintro (⟨n, p⟩ | ⟨n, p⟩) y hy
  · rw [show single (Sum.inl ⟨n, p⟩ : ConeBasis C s) (1 : ZMod 2) = coneInclA C s n (single p 1) by
      simp [coneInclA], coneDifferential_inclA] at hy
    rcases Finset.mem_union.1 (support_add hy) with h | h
    · rcases Finset.mem_union.1 (support_add h) with h' | h' <;>
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support h')
      · have h1 := (aComplex C (s n)).differential_homogeneous p q hq
        simp only [coneGrading, Sum.elim_inl] at h1 ⊢
        omega
      · have h1 := (verticalMap C (s n)).2.2.2 p q hq
        simp only [coneGrading, Sum.elim_inl, Sum.elim_inr] at h1 ⊢
        omega
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support h)
      have h1 := (horizontalMap C (s n) e).2.2.2 p q hq
      simp only [coneGrading, Sum.elim_inl, Sum.elim_inr, coneShift_add_step hstep] at h1 ⊢
      omega
  · rw [show single (Sum.inr (n, p) : ConeBasis C s) (1 : ZMod 2) = coneInclB C s n (single p 1) by
      simp [coneInclB], coneDifferential_inclB] at hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support hy)
    have h1 := (bComplex C).differential_homogeneous p q hq
    simp only [coneGrading, Sum.elim_inr] at h1 ⊢
    omega

/-- When the column has the homology of the three-sphere, every flip is canonical. -/
theorem isCanonicalFlip_of_hasSphereColumn (hcol : HasSphereColumn C) (e : FlipEquivalence C) :
    IsCanonicalFlip C e.1 :=
  isCanonicalFlip hcol e.2.1

/-- When the column has the homology of the three-sphere, any two flips are homotopic. -/
theorem isHomotopic_of_hasSphereColumn (hcol : HasSphereColumn C) (e₁ e₂ : FlipEquivalence C) :
    IsHomotopic (bComplex' C) (bComplex C) 0 e₁.1 e₂.1 :=
  (isCanonicalFlip_of_hasSphereColumn hcol e₁).2.1 e₂.1 e₂.2.1

/-- The maps `vₛ` and `hₛ` of a knot complex over the sphere are not zero, for any flip. -/
theorem exists_map_ne_zero (hcol : HasSphereColumn C) (m : ℤ) :
    (∃ p, (verticalMap C m).1 (single p 1) ≠ 0) ∧
      ∃ p, (horizontalMap C m e).1 (single p 1) ≠ 0 := by
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨b, hb, -⟩ := hc.exists_sphereSeq
  obtain ⟨t, ht⟩ := exists_towerLift hb m
  have key : ∀ f : (aComplex C m).Chain →ₗ[ZMod 2] (bComplex C).Chain, f ≠ 0 →
      ∃ p, f (single p 1) ≠ 0 := fun f hf => by
    by_contra hall
    push Not at hall
    exact hf (Finsupp.lhom_ext fun p c => by
      rw [← smul_single_one, map_smul, hall, smul_zero, LinearMap.zero_apply])
  refine ⟨key _ fun h => ?_, key _ fun h => ?_⟩
  · have := ht.map_v 0
    rw [h, LinearMap.zero_apply] at this
    exact hb.notMem_range 0 le_rfl (this ▸ zero_mem _)
  · have he : e.1 = 0 := Finsupp.lhom_ext fun p c => by
      have hp : (p.1.1, p.1.2 + m) ∈ regionBasis C.alexander (aRegion m) := by
        have : 0 ≤ p.1.2 + C.alexander p.1.1 := p.2
        exact le_max_of_le_right (show 0 ≤ p.1.2 + m + C.alexander p.1.1 - m by omega)
      rw [← smul_single_one, map_smul, LinearMap.zero_apply]
      refine smul_eq_zero_of_right c ?_
      refine Eq.trans (congrArg e.1 ?_) (LinearMap.congr_fun h (single ⟨_, hp⟩ 1))
      refine Finsupp.ext fun q => ?_
      rw [projection_apply_single]
      simp only [infinityShift, lmapDomain_apply, mapDomain_single, add_sub_cancel_right]
      exact (single_apply_left Subtype.val_injective p q 1).symm
    obtain ⟨-, e', -, ⟨H, -, -, hH⟩, -⟩ := e.2.1
    have := LinearMap.congr_fun hH (b 0)
    rw [he, LinearMap.zero_comp, zero_add, LinearMap.id_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.comp_apply,
      show (bComplex C).differential (b 0) = 0 from hb.d_eq 0, map_zero, zero_add] at this
    exact hb.notMem_range 0 le_rfl ⟨H (b 0), this.symm⟩

/-- **Uniqueness of the grading.**  For a knot over the sphere and a step other than zero, a grading
of the cone which is the Maslov grading up to a constant on every copy and which the differential
lowers by one differs from `KnotFloer.coneGrading` by one constant on each class of labels modulo
the step. -/
theorem exists_periodic_of_isHomogeneous (hcol : HasSphereColumn C) (hstep : step ≠ 0)
    {gr : ConeBasis C s → ℤ} {a b : ℤ → ℤ}
    (ha : ∀ n p, gr (Sum.inl ⟨n, p⟩) = (aComplex C (s n)).grading p + a n)
    (hb : ∀ n q, gr (Sum.inr (n, q)) = (bComplex C).grading q + b n)
    (hgr : IsHomogeneous gr gr (-1) (coneDifferential C e s step)) :
    ∃ c : ℤ → ℤ, (∀ n, c (n + step) = c n) ∧
      ∀ x, gr x = coneGrading C s step x + c (coneLabel s x) := by
  have key : ∀ n m p q,
      readB C s m (coneDifferential C e s step (coneInclA C s n (single p 1))) q ≠ 0 →
        (bComplex C).grading q + b m = (aComplex C (s n)).grading p + a n - 1 := fun n m p q h => by
    have := hgr (Sum.inl ⟨n, p⟩) (Sum.inr (m, q)) (mem_support_iff.2 (by
      rwa [readB_apply, show coneInclA C s n (single p 1) = single (Sum.inl ⟨n, p⟩) 1 by
        simp [coneInclA]] at h))
    rw [ha, hb] at this
    exact this
  have hne : ∀ n : ℤ, n + step ≠ n := fun n h => hstep (by omega)
  have hv : ∀ n, b n = a n - 1 := fun n => by
    obtain ⟨p, hp⟩ := (exists_map_ne_zero e hcol (s n)).1
    obtain ⟨q, hq⟩ := support_nonempty_iff.2 hp
    have h1 := key n n p q (by
      rw [coneDifferential_inclA, map_add, map_add, readB_inclA, readB_inclB,
        readB_inclB_ne (hne n), zero_add, add_zero]
      exact mem_support_iff.1 hq)
    have h2 := (verticalMap C (s n)).2.2.2 p q hq
    omega
  have hh : ∀ n, b (n + step) = a n + 2 * s n - 1 := fun n => by
    obtain ⟨p, hp⟩ := (exists_map_ne_zero e hcol (s n)).2
    obtain ⟨q, hq⟩ := support_nonempty_iff.2 hp
    have h1 := key n (n + step) p q (by
      rw [coneDifferential_inclA, map_add, map_add, readB_inclA, readB_inclB,
        readB_inclB_ne (hne n).symm, zero_add, zero_add]
      exact mem_support_iff.1 hq)
    have h2 := (horizontalMap C (s n) e).2.2.2 p q hq
    omega
  refine ⟨fun n => a n - coneShift s step n - if step < 0 then 1 else 0, fun n => ?_, ?_⟩
  · have h1 := hv (n + step)
    have h2 := hh n
    have h3 := coneShift_add_step (s := s) hstep n
    simp only
    omega
  · rintro (⟨n, p⟩ | ⟨n, q⟩)
    · rw [ha]
      simp only [coneGrading, coneLabel, Sum.elim_inl]
      ring
    · rw [hb, hv]
      simp only [coneGrading, coneLabel, Sum.elim_inr]
      ring

section Restriction

variable {B : Type*} {U δ : Module.End (ZMod 2) (B →₀ ZMod 2)} {S : Set B}
  (hS : ∀ x y, δ (single x 1) y ≠ 0 → (x ∈ S ↔ y ∈ S))
include hS

open Classical in
/-- An endomorphism that respects a set of basis elements commutes with the restriction to it. -/
theorem map_filter_of_respects (v : B →₀ ZMod 2) : δ (v.filter (· ∈ S)) = (δ v).filter (· ∈ S) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [filter_zero, map_zero, filter_zero]
  | add v w hv hw => rw [filter_add, map_add, map_add, filter_add, hv, hw]
  | single x r =>
    rw [← smul_single_one, filter_smul, map_smul, map_smul, filter_smul]
    refine congrArg (r • ·) ?_
    by_cases hx : x ∈ S
    · rw [filter_single_of_pos _ hx]
      exact ((filter_eq_self_iff _ _).2 fun y hy => (hS x y hy).1 hx).symm
    · rw [filter_single_of_neg _ hx, map_zero]
      exact ((filter_eq_zero_iff _ _).2 fun y hy => by_contra fun h => hx ((hS x y h).2 hy)).symm

/-- Two gradings with a constant difference on a set of basis elements give the classes of this set
the same degrees up to this constant. -/
theorem cycleClass_mem_piece_add (h : Commute U δ) {gr gr' : B → ℤ} {c k : ℤ}
    (hgr : ∀ x ∈ S, gr' x = gr x + c) {v : B →₀ ZMod 2} (hv : δ v = 0)
    (hvS : v ∈ supported (ZMod 2) (ZMod 2) S) (hk : cycleClass h v hv ∈ homologyPiece U δ gr k) :
    cycleClass h v hv ∈ homologyPiece U δ gr' (k + c) := by
  classical
  obtain ⟨w, hw, hwk, hwv⟩ := exists_of_mem_piece h hk
  obtain ⟨u, hu⟩ := FloerAnalysis.PolynomialHomology.sub_mem_range h hwv.symm
  have hwS : δ (w.filter (· ∈ S)) = 0 := by rw [map_filter_of_respects hS, hw, filter_zero]
  rw [show cycleClass h v hv = cycleClass h (w.filter (· ∈ S)) hwS from cycleClass_eq h
    ⟨u.filter (· ∈ S), by
      rw [map_filter_of_respects hS, hu, filter_sub,
        (filter_eq_self_iff _ _).2 fun x hx => hvS (mem_support_iff.2 hx)]⟩]
  refine cycleClass_mem_piece h fun x hx => ?_
  have hx' := mem_support_iff.1 hx
  have hxS : x ∈ S := by_contra fun hn => hx' (filter_apply_neg _ _ hn)
  rw [filter_apply_pos _ _ hxS] at hx'
  show gr' x = k + c
  rw [hgr x hxS]
  exact congrArg (· + c) (hwk (mem_support_iff.2 hx'))

end Restriction

/-- **Uniqueness of the degrees of the homology.**  For a knot over the sphere and a step other than
zero, every grading of the cone which is the Maslov grading up to a constant on every copy and which
the differential lowers by one gives the homology the degrees of `KnotFloer.coneHomologyDegree`, up
to one constant on each class of labels modulo the step. -/
theorem exists_periodic_forall_mem_iff (hcol : HasSphereColumn C) (hstep : step ≠ 0)
    {gr : ConeBasis C s → ℤ} {a b : ℤ → ℤ}
    (ha : ∀ n p, gr (Sum.inl ⟨n, p⟩) = (aComplex C (s n)).grading p + a n)
    (hb : ∀ n q, gr (Sum.inr (n, q)) = (bComplex C).grading q + b n)
    (hgr : IsHomogeneous gr gr (-1) (coneDifferential C e s step)) :
    ∃ c : ℤ → ℤ, (∀ n, c (n + step) = c n) ∧
      ∀ r v (hv : coneDifferential C e s step v = 0),
        v ∈ supported (ZMod 2) (ZMod 2) {x | step ∣ coneLabel s x - r} → ∀ k,
          (cycleClass (commute_coneU C e s step) v hv ∈
              coneHomologyDegree C e s step k ↔
            cycleClass (commute_coneU C e s step) v hv ∈
              homologyPiece (coneU C s) (coneDifferential C e s step) gr (k + c r)) := by
  obtain ⟨c, hc, hgc⟩ := exists_periodic_of_isHomogeneous e hcol hstep ha hb hgr
  have hmul : ∀ r m : ℤ, c (r + step * m) = c r := fun r m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [← ih, ← hc (r + step * m)]; congr 1; ring
    | pred m ih => rw [← ih, ← hc (r + step * (-(m : ℤ) - 1))]; congr 1; ring
  have hS : ∀ r, ∀ x y, coneDifferential C e s step (single x 1) y ≠ 0 →
      (x ∈ {x | step ∣ coneLabel s x - r} ↔ y ∈ {x | step ∣ coneLabel s x - r}) := fun r x y h => by
    have := dvd_coneLabel_sub e h
    show step ∣ coneLabel s x - r ↔ step ∣ coneLabel s y - r
    rw [show coneLabel s y - r = coneLabel s x - r + (coneLabel s y - coneLabel s x) by ring]
    exact (dvd_add_left this).symm
  have hcr : ∀ r, ∀ x ∈ {x : ConeBasis C s | step ∣ coneLabel s x - r}, c (coneLabel s x) = c r :=
    fun r x ⟨m, hm⟩ => by rw [← hmul r m, ← hm, add_sub_cancel]
  refine ⟨c, hc, fun r v hv hvr k => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact cycleClass_mem_piece_add (hS r) _ (fun x hx => by rw [hgc, hcr r x hx]) hv hvr h
  · have := cycleClass_mem_piece_add (hS r) (gr' := coneGrading C s step) (c := -c r) _
      (fun x hx => by rw [hgc, hcr r x hx]; ring) hv hvr h
    rwa [add_neg_cancel_right] at this

end FurtherTheory.SurgeryCone
