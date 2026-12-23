/-
Changes of the labels of the surgery mapping cones.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.BasisMaps
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConeBasics

/-!
# Labels of the surgery cones

A map `φ` of labels that commutes with the two steps induces a map of cone bases that commutes
with `U` and the differentials.  So the cone with the labels moved by a constant has the same
relatively graded homology, the cone with a step `n ≠ 0` is the sum over the residues modulo `n`
of cones with consecutive labels, and reversing the labels changes the sign of the step.

## Main results

* `KnotFloer.SurgeryFormula.hasRelativelyGradedEquiv_translate`: labels moved by a constant.
* `KnotFloer.SurgeryFormula.hasRelativelyGradedEquiv_congruent`: the cones `X⁺_i(n)` depend only
  on the residue of `i`.
* `KnotFloer.SurgeryFormula.nonempty_coneHomology_classes`: the splitting along residues.
* `KnotFloer.SurgeryFormula.nonempty_coneHomology_neg`: reversed labels.
-/

noncomputable section

open scoped DirectSum Polynomial

namespace KnotFloer.SurgeryFormula

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology

variable {G : Type*} (C : KnotComplex G) (hC : HasFlipEquivalence C) (s : ℤ → ℤ)

/-- The map of cone bases that renames the label `k` into `φ k`. -/
def relabel (φ : ℤ → ℤ) : ConeBasis C (fun k => s (φ k)) → ConeBasis C s :=
  Sum.map (fun b => ⟨φ b.1, b.2⟩) fun b => (φ b.1, b.2)

variable (φ : ℤ → ℤ)

/-- Renaming carries the copy of `A⁺` with label `k` to that with label `φ k`. -/
theorem mapDomain_relabel_inclA (k : ℤ) (v : (aComplex C (s (φ k))).Chain) :
    mapDomain (relabel C s φ) (coneInclA C (fun k => s (φ k)) k v) = coneInclA C s (φ k) v := by
  simp only [coneInclA, lmapDomain_apply, ← mapDomain_comp]
  rfl

/-- Renaming carries the copy of `B⁺` with label `k` to that with label `φ k`. -/
theorem mapDomain_relabel_inclB (k : ℤ) (v : (bComplex C).Chain) :
    mapDomain (relabel C s φ) (coneInclB C (fun k => s (φ k)) k v) = coneInclB C s (φ k) v := by
  simp only [coneInclB, lmapDomain_apply, ← mapDomain_comp]
  rfl

/-- Renaming commutes with the variable. -/
theorem mapDomain_relabel_coneU (v : ConeBasis C (fun k => s (φ k)) →₀ ZMod 2) :
    mapDomain (relabel C s φ) (coneU C (fun k => s (φ k)) v) =
      coneU C s (mapDomain (relabel C s φ) v) := by
  suffices h : lmapDomain (ZMod 2) (ZMod 2) (relabel C s φ) ∘ₗ coneU C (fun k => s (φ k)) =
      coneU C s ∘ₗ lmapDomain (ZMod 2) (ZMod 2) (relabel C s φ) from LinearMap.congr_fun h v
  refine cone_hom_ext C _ (fun k v => ?_) fun k v => ?_ <;>
    simp only [LinearMap.comp_apply, lmapDomain_apply]
  · rw [coneU_inclA, mapDomain_relabel_inclA, mapDomain_relabel_inclA, coneU_inclA]
  · rw [coneU_inclB, mapDomain_relabel_inclB, mapDomain_relabel_inclB, coneU_inclB]

variable {φ} {step step' : ℤ}

/-- Renaming commutes with the differentials when it commutes with the steps. -/
theorem mapDomain_relabel_coneDifferential (hφ : ∀ k, φ (k + step') = φ k + step)
    (v : ConeBasis C (fun k => s (φ k)) →₀ ZMod 2) :
    mapDomain (relabel C s φ) (coneDifferential C hC (fun k => s (φ k)) step' v) =
      coneDifferential C hC s step (mapDomain (relabel C s φ) v) := by
  suffices h : lmapDomain (ZMod 2) (ZMod 2) (relabel C s φ) ∘ₗ
      coneDifferential C hC (fun k => s (φ k)) step' =
        coneDifferential C hC s step ∘ₗ lmapDomain (ZMod 2) (ZMod 2) (relabel C s φ) from
    LinearMap.congr_fun h v
  refine cone_hom_ext C _ (fun k v => ?_) fun k v => ?_ <;>
    simp only [LinearMap.comp_apply, lmapDomain_apply]
  · rw [coneDifferential_inclA, mapDomain_add, mapDomain_add, mapDomain_relabel_inclA,
      mapDomain_relabel_inclB, mapDomain_relabel_inclB, mapDomain_relabel_inclA,
      coneDifferential_inclA, hφ]
  · rw [coneDifferential_inclB, mapDomain_relabel_inclB, mapDomain_relabel_inclB,
      coneDifferential_inclB]

/-- Renaming by an injective map of labels is injective. -/
theorem relabel_injective (hφ : Function.Injective φ) : Function.Injective (relabel C s φ) := by
  rintro (⟨k, p⟩ | ⟨k, p⟩) (⟨l, q⟩ | ⟨l, q⟩) h <;>
    simp only [relabel, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · obtain rfl := hφ (congrArg Sigma.fst h)
    rw [eq_of_heq (Sigma.mk.inj_iff.1 h).2]
  · obtain rfl := hφ (congrArg Prod.fst h)
    exact congrArg (fun q => Sum.inr (k, q)) (congrArg Prod.snd h)

/-- Renaming by a surjective map of labels is surjective. -/
theorem relabel_surjective (hφ : Function.Surjective φ) : Function.Surjective (relabel C s φ) := by
  rintro (⟨n, p⟩ | ⟨n, p⟩) <;> obtain ⟨k, rfl⟩ := hφ n
  · exact ⟨Sum.inl ⟨k, p⟩, rfl⟩
  · exact ⟨Sum.inr (k, p), rfl⟩

/-- A bijection of labels that commutes with the steps gives an isomorphism of cone homologies. -/
theorem nonempty_coneHomology_relabel (hφ : Function.Bijective φ)
    (hstep : ∀ k, φ (k + step') = φ k + step) :
    Nonempty (coneHomology C hC (fun k => s (φ k)) step' ≃ₗ[(ZMod 2)[X]]
      coneHomology C hC s step) :=
  let ⟨Φ, _⟩ := exists_equiv_of_basisEquiv (commute_coneU_coneDifferential C hC _ step')
    (commute_coneU_coneDifferential C hC s step)
    (Equiv.ofBijective _ ⟨relabel_injective C s hφ.1, relabel_surjective C s hφ.2⟩)
    (mapDomain_relabel_coneU C s φ) (mapDomain_relabel_coneDifferential C hC s hstep)
  ⟨Φ⟩

/-- Moving the labels by `a` changes the shift of consecutive labels by a constant. -/
theorem coneShift_translate (a k : ℤ) :
    coneShift s 1 (k + a) = coneShift (fun j => s (j + a)) 1 k + coneShift s 1 a := by
  induction k using Int.induction_on with
  | zero => simp [coneShift]
  | succ k ih =>
    rw [show (k : ℤ) + 1 + a = (k + a) + 1 by ring, coneShift_succ, coneShift_succ, ih]
    ring
  | pred k ih =>
    have h1 := coneShift_succ s (-(k : ℤ) - 1 + a)
    have h2 := coneShift_succ (fun j => s (j + a)) (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + a + 1 = -(k : ℤ) + a by ring] at h1
    rw [sub_add_cancel] at h2
    linarith

/-- Moving the labels by a constant keeps the relatively graded homology of the cone. -/
theorem hasRelativelyGradedEquiv_translate (a : ℤ) :
    HasRelativelyGradedEquiv (R := ZMod 2) (coneHomologyDegree C hC (fun k => s (k + a)) 1)
      (coneHomologyDegree C hC s 1) :=
  hasRelativelyGradedEquiv_of_basisEquiv (commute_coneU_coneDifferential C hC _ 1)
    (commute_coneU_coneDifferential C hC s 1)
    (Equiv.ofBijective _ ⟨relabel_injective C s (Equiv.addRight a).injective,
      relabel_surjective C s (Equiv.addRight a).surjective⟩)
    (mapDomain_relabel_coneU C s _)
    (mapDomain_relabel_coneDifferential C hC s fun k => show k + 1 + a = k + a + 1 by ring)
    (c := coneShift s 1 a) (by
      rintro (⟨k, p⟩ | ⟨k, p⟩)
      · show _ + coneShift s 1 (k + a) + _ = _
        rw [coneShift_translate s a k]
        simp only [coneGrading, Sum.elim_inl, Equiv.coe_addRight]
        ring
      · show _ + coneShift s 1 (k + a) - 1 + _ = _
        rw [coneShift_translate s a k]
        simp only [coneGrading, Sum.elim_inr, Equiv.coe_addRight]
        ring)

/-- The cone with the labels `f (i + n k)` depends only on `i` modulo `n`. -/
theorem hasRelativelyGradedEquiv_congruent (f : ℤ → ℤ) {n i j : ℤ} (h : n ∣ j - i) :
    HasRelativelyGradedEquiv (R := ZMod 2) (coneHomologyDegree C hC (fun k => f (j + n * k)) 1)
      (coneHomologyDegree C hC (fun k => f (i + n * k)) 1) := by
  obtain ⟨a, ha⟩ := h
  have : (fun k => f (j + n * k)) = fun k => (fun k => f (i + n * k)) (k + a) :=
    funext fun k => congrArg f (by linear_combination ha)
  rw [this]
  exact hasRelativelyGradedEquiv_translate C hC (fun k => f (i + n * k)) a

/-- For a step `n ≠ 0` the cone is the sum over the residues `i` of those with the consecutive
labels `i + n k`. -/
theorem nonempty_coneHomology_classes {n : ℤ} (hn : n ≠ 0) :
    Nonempty (coneHomology C hC s n ≃ₗ[(ZMod 2)[X]]
      ⨁ i : Fin n.natAbs, coneHomology C hC (fun k => s ((i : ℤ) + n * k)) 1) := by
  have hinj : ∀ i : Fin n.natAbs, Function.Injective fun k : ℤ => (i : ℤ) + n * k :=
    fun i k l h => mul_left_cancel₀ hn (add_left_cancel h)
  have huniq : ∀ (i j : Fin n.natAbs) (k l : ℤ), (i : ℤ) + n * k = (j : ℤ) + n * l → i = j :=
    fun i j k l h => by
      have hd : n ∣ (i : ℤ) - j := ⟨l - k, by linear_combination h⟩
      have hlt : ((i : ℤ) - j).natAbs < n.natAbs := by have := i.isLt; have := j.isLt; omega
      exact Fin.ext (by have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt; omega)
  have hex : ∀ m : ℤ, ∃ (i : Fin n.natAbs) (k : ℤ), m = (i : ℤ) + n * k := fun m => by
    refine ⟨⟨(m % n).toNat, ?_⟩, m / n, ?_⟩
    · have := Int.emod_lt m hn
      have := Int.emod_nonneg m hn
      omega
    · simp only [Int.toNat_of_nonneg (Int.emod_nonneg m hn)]
      exact (Int.emod_add_mul_ediv m n).symm
  refine nonempty_homology_partition (commute_coneU_coneDifferential C hC s n)
    (fun i : Fin n.natAbs => relabel C s fun k => (i : ℤ) + n * k) ⟨?_, ?_⟩
    (fun i => mapDomain_relabel_coneU C s _)
    fun i => mapDomain_relabel_coneDifferential C hC s fun k => by ring
  · rintro ⟨i, b⟩ ⟨j, b'⟩ h
    obtain rfl : i = j := by
      rcases b with ⟨k, p⟩ | ⟨k, p⟩ <;> rcases b' with ⟨l, q⟩ | ⟨l, q⟩ <;>
        simp only [relabel, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq] at h
      · exact huniq i j k l (congrArg Sigma.fst h)
      · exact huniq i j k l (congrArg Prod.fst h)
    exact congrArg _ (relabel_injective C s (hinj i) h)
  · rintro (⟨m, p⟩ | ⟨m, p⟩) <;> obtain ⟨i, k, rfl⟩ := hex m
    · exact ⟨⟨i, Sum.inl ⟨k, p⟩⟩, rfl⟩
    · exact ⟨⟨i, Sum.inr (k, p)⟩, rfl⟩

/-- Reversing the labels changes the sign of the step. -/
theorem nonempty_coneHomology_neg (step : ℤ) :
    Nonempty (coneHomology C hC (fun k => s (-k)) step ≃ₗ[(ZMod 2)[X]]
      coneHomology C hC s (-step)) :=
  nonempty_coneHomology_relabel C hC s (Equiv.neg ℤ).bijective fun k => by simp [add_comm]

end KnotFloer.SurgeryFormula
