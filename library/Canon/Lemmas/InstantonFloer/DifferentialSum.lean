/-
The differential of the singular instanton complex is a finite sum over signed trajectories.
-/
import Canon.Lemmas.FurtherNotions.InstantonSigns.Tame
import Canon.Lemmas.FurtherProofs.SingularSigns.Slices

/-!
# The differential is a finite sum

The differential of the Floer complex of a link with an arc is the sum of the homomorphisms of the
orbits of trajectories of index one.  There are finitely many such orbits, and each of them carries
the chain of a critical point to plus or minus that of another one, so that no default value enters.

## Main results

* `SingularInstanton.exists_floerDifferential_eq_sum`: the differential is a finite sum.
* `SingularInstanton.exists_trajectoryHom_single`: the homomorphism of a trajectory.
-/

open scoped Quaternion

noncomputable section

namespace SingularInstanton

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form}

/-- **A trajectory of index one has one sign** for the framings of its ends, and its orbit carries
the chain of its start to that multiple of the chain of its end. -/
theorem exists_trajectoryHom_single (a : AuxData Γ A₀) (J : TangentField Γ.link)
    (p q : Generator Γ.complement a.tame.metric A₀ a.tame.perturbation
      (unitField a.tame.metric J.toFun) a.tame.basepoint) {A : ℝ → Form}
    (hA : IsFlowLine Γ.complement a.tame.metric A₀ a.tame.perturbation p.1.1 q.1.1 A)
    (hb : ∃ b : Border PairPath PairPath, (b.n : ℤ) - b.m = 1 ∧
      (cylinderData Γ.complement a.tame.metric).IsFraming
        (linearizedOperator Γ.complement a.tame.metric a.tame.perturbation A) b)
    (hθ : q.1.2.1 = p.1.2.1) :
    ∃ σ : ℤˣ, (∀ τ : ℤ, IsTrajectorySign Γ.complement a.tame.metric a.tame.perturbation
        (unitField a.tame.metric J.toFun) p.1.2.2 q.1.2.2 A τ ↔ τ = σ) ∧
      trajectoryHom Γ.complement a.tame.metric A₀ a.tame.perturbation
        (unitField a.tame.metric J.toFun) a.tame.basepoint (trajectoryOrbit Γ.complement A)
          (QuotientAddGroup.mk (Finsupp.single p 1)) =
        (σ : ℤ) • QuotientAddGroup.mk (Finsupp.single q 1) := by
  obtain ⟨C, -, cls, σ₀, σ, ε, k, h, hn⟩ :=
    (FurtherNotions.InstantonSigns.isTame_tame a).exists_isCountedBy ⟨_, p.mem_criticalSet⟩ J
  obtain ⟨e, he⟩ := h.exists_equiv
  have hi : IsIsolated Γ.complement a.tame.metric A₀ a.tame.perturbation cls (cls p.1.1)
      (cls q.1.1) p.1.1 q.1.1 A := ⟨p.mem_criticalSet, q.mem_criticalSet, rfl, rfl, hA, hb⟩
  have hO := hn.isUnit ⟨_, _, A, hi, rfl⟩
  have hp := h.isUnit p.mem_criticalSet p.2.2.2.2
  have hq := h.isUnit q.mem_criticalSet q.2.2.2.2
  obtain ⟨τ, hτ⟩ := (hp.mul hq).mul hO
  refine ⟨τ, fun δ => hτ ▸ hn.isTrajectorySign_iff hi p.2.2.2.2 q.2.2.2.2,
    e.injective (Finsupp.ext fun t => ?_)⟩
  classical
  have h1 := Int.isUnit_mul_self hq
  rw [h.trajectoryHom_apply hn (fun x hx => GaugeAnalysis.InstantonChain.posDef_metric a.tame hx) he,
    map_zsmul, he, Finsupp.smul_single, smul_eq_mul, Finsupp.single_apply]
  by_cases ht : cls q.1.1 = t
  · rw [if_pos ht, if_pos (ht ▸ ⟨_, _, A, hi, rfl⟩), hτ, Generator.sign, Generator.sign, hθ]
    linear_combination (-σ₀ p.1.2.1 * σ p.1.1 p.1.2.2 * ε (trajectoryOrbit Γ.complement A)) * h1
  · rw [if_neg ht, if_neg]
    rintro ⟨α, β, B, hB, hAB⟩
    exact ht ((h.cls_eq_of_trajectoryOrbit_eq
      (fun x hx => GaugeAnalysis.InstantonChain.posDef_metric a.tame hx) hi.1 hi.2.1 hB.1 hB.2.1 hA
      hB.2.2.2.2.1 hAB).2.trans hB.2.2.2.1)

/-- **The differential is a finite sum** over the orbits of the trajectories of index one between
critical points, of which there are finitely many. -/
theorem exists_floerDifferential_eq_sum (a : AuxData Γ A₀) (J : TangentField Γ.link) :
    ∃ s : Finset (Set (ℝ → Form)), floerDifferential a J = ∑ O ∈ s,
        trajectoryHom Γ.complement a.tame.metric A₀ a.tame.perturbation
          (unitField a.tame.metric J.toFun) a.tame.basepoint O ∧
      ∀ O, O ∈ s ↔ ∃ α ∈ criticalSet Γ.complement a.tame.metric A₀ a.tame.perturbation,
        ∃ β ∈ criticalSet Γ.complement a.tame.metric A₀ a.tame.perturbation, ∃ A,
          IsFlowLine Γ.complement a.tame.metric A₀ a.tame.perturbation α β A ∧
          (∃ b : Border PairPath PairPath, (b.n : ℤ) - b.m = 1 ∧
            (cylinderData Γ.complement a.tame.metric).IsFraming
              (linearizedOperator Γ.complement a.tame.metric a.tame.perturbation A) b) ∧
          O = trajectoryOrbit Γ.complement A := by
  classical
  rcases (criticalSet Γ.complement a.tame.metric A₀ a.tame.perturbation).eq_empty_or_nonempty with
    h0 | h0
  · have : Subsingleton (FloerChain a J) :=
      _root_.SingularInstanton.subsingleton_chain (Set.not_nonempty_iff_eq_empty.2 h0)
    exact ⟨∅, AddMonoidHom.ext fun _ => Subsingleton.elim _ _, fun O => by simp [h0]⟩
  obtain ⟨C, _, cls, σ₀, σ, ε, k, h, hn⟩ :=
    (FurtherNotions.InstantonSigns.isTame_tame a).exists_isCountedBy h0 J
  obtain ⟨e, he⟩ := h.exists_equiv
  have hf := Set.finite_iUnion fun s => Set.finite_iUnion fun t => hn.finite s t
  refine ⟨hf.toFinset, finsum_eq_sum_of_support_subset _ fun O hO => ?_, fun O => ?_⟩
  · by_contra h1
    simp only [Set.Finite.coe_toFinset, Set.mem_iUnion, not_exists] at h1
    refine hO (QuotientAddGroup.addMonoidHom_ext _ (Finsupp.addHom_ext' fun p =>
      AddMonoidHom.ext_int (e.injective (Finsupp.ext fun t => ?_))))
    have h2 := h.trajectoryHom_apply hn (fun x hx =>
      GaugeAnalysis.InstantonChain.posDef_metric a.tame hx) he O p t
    rw [if_neg (h1 _ _)] at h2
    simpa using h2
  · simp only [Set.Finite.mem_toFinset, Set.mem_iUnion]
    constructor
    · rintro ⟨s, t, α, β, A, ⟨hα, hβ, -, -, hA, hb⟩, rfl⟩
      exact ⟨α, hα, β, hβ, A, hA, hb, rfl⟩
    · rintro ⟨α, hα, β, hβ, A, hA, hb, rfl⟩
      exact ⟨_, _, α, β, A, ⟨hα, hβ, rfl, rfl, hA, hb⟩, rfl⟩

end SingularInstanton

end
