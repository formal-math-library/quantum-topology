/-
The residues at the discs and the values of sections there.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CentredForms
import Canon.Lemmas.GromovWitten.FixedMaps.DiscSections
import Canon.Lemmas.GromovWitten.FixedMaps.MarkDuality

/-!
# Residues and values at the discs

Discs can be joined to the domain of a stable map `f` to the resolved conifold `X` at some of its
marked points.  The residues there of the differentials with values in `f^*T^*X` are the linear
forms that vanish on the values of all sections of `f^*TX`.

## Main results

* `GromovWitten.FixedMaps.mem_range_markResidues`: for a line bundle on a nodal curve.
* `GromovWitten.FixedMaps.range_discResidues`: for the tangent bundle of the resolved conifold.
-/

open Filter Function Module RiemannSurface Set Topology GromovWitten.TorusKnotBrane
open Canon.Models.RiemannSphereOnePoint StableMappingClass.Moduli
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

section

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]
  [Finite κ] {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {l : ℤ} {S : Set Y} [Fintype S]

/-- **The residues** of differentials with poles in `S` are the families of numbers that are
orthogonal to the values of all sections. -/
theorem mem_range_markResidues (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hn : ∀ k, φ (node k).1 = φ (node k).2)
    (hinj : Injective fun p : κ × Bool => if p.2 then (node p.1).2 else (node p.1).1)
    (hS : Disjoint (branches node) S) {r : S → ℂ} :
    r ∈ LinearMap.range (markResidues node φ (-l) S) ↔
      ∀ σ ∈ lineSections node φ l, ∑ x : S, r x * σ (frameAt φ x) x = 0 := by
  classical
  obtain ⟨D, rfl⟩ : ∃ D : Finset Y, (D : Set Y) = S := ⟨S.toFinset, S.coe_toFinset⟩
  have hc := hφ.continuous
  constructor
  · rintro ⟨θ, rfl⟩ σ hσ
    have h0 : σ ∈ polarSections node φ l ∅ :=
      ((lineSections_eq_inf (l := l) (node := node) hc (disjoint_empty ∅)).le hσ).1
    rw [← sum_residueAt_markProduct (T := D) hc hn hinj hS subset_rfl
      (polarSections_mono (empty_subset _) h0) θ.2]
    refine (Finset.sum_congr rfl fun x _ => ?_).trans ((Finset.sum_set_coe (D : Set Y)).trans
      (congrArg (Finset.sum · _) (Finset.toFinset_coe D)))
    rw [mul_comm, residueAt_markProduct hc D.finite_toSet finite_empty h0 θ.2 (notMem_empty _)
      (ne_framePole_frameAt φ x) (hasSimpleResidue_markResidues θ x)]
  · intro h
    obtain ⟨θ, hθ⟩ := exists_markForms_eq hφ hn hinj hS
      (r := fun x => if hx : x ∈ D then r ⟨x, hx⟩ else 0) fun σ hσ => by
        refine Eq.trans ?_ (h σ hσ)
        refine Eq.symm ((Finset.sum_congr rfl fun x _ => ?_).trans
          ((Finset.sum_set_coe (D : Set Y)).trans (congrArg (Finset.sum · _)
            (Finset.toFinset_coe D))))
        rw [dif_pos (Finset.mem_coe.1 x.2)]
    exact ⟨θ, funext fun x => (hθ x).trans (dif_pos x.2)⟩

end

variable {g d h n : ℕ}

/-- The values of a section at all discs. -/
def StableMap.discValues (F : StableMap g (h + n) d) :
    (∀ i : Fin 3, lineSections F.curve.node F.toFun (lineDegree i)) →ₗ[ℂ] Fin h → Fin 3 → ℂ :=
  LinearMap.pi F.discValue

/-- **The residues at the discs** of the differentials with values in `F^*T^*X` are the linear forms
that vanish on the values of all sections of `F^*TX`. -/
theorem range_discResidues {F : StableMap g (h + n) d}
    (hF : ∀ j : Fin h, F.toFun (F.curve.mark (j.castAdd n)) ≠ ∞) :
    LinearMap.range F.discResidues = (LinearMap.range F.discValues).dualAnnihilator := by
  classical
  set ν : Fin h → F.curve.carrier := fun j => F.curve.mark (j.castAdd n)
  have hν : Injective ν := F.curve.injective_mark.comp (Fin.castAdd_injective h n)
  have hd : Disjoint (branches F.curve.node) (discMarks F) := disjoint_left.2 fun x => by
    rintro (⟨k, rfl⟩ | ⟨k, rfl⟩) ⟨j, hj⟩
    exacts [F.curve.mark_ne_branch _ (k, false) hj, F.curve.mark_ne_branch _ (k, true) hj]
  have hf (j : Fin h) : frameAt F.toFun (ν j) = false := decide_eq_false (hF j)
  have key (i : Fin 3) (r : Fin h → ℂ) :
      (∃ θ : markForms F.curve.node F.toFun (-lineDegree i) (discMarks F),
        ∀ j, markResidues _ _ _ _ θ ⟨ν j, mem_range_self j⟩ = r j) ↔
      ∀ σ ∈ lineSections F.curve.node F.toFun (lineDegree i), ∑ j, r j * σ false (ν j) = 0 := by
    have h1 := mem_range_markResidues (l := lineDegree i) F.mdifferentiable F.toFun_node
      F.curve.injective_branch hd (r := r ∘ (Equiv.ofInjective ν hν).symm)
    have h2 (j : Fin h) : (Equiv.ofInjective ν hν).symm ⟨ν j, mem_range_self j⟩ = j :=
      (Equiv.ofInjective ν hν).symm_apply_apply j
    refine Iff.trans ⟨?_, ?_⟩ (h1.trans (forall₂_congr fun σ _ => ?_))
    · rintro ⟨θ, hθ⟩
      refine ⟨θ, funext ?_⟩
      rintro ⟨_, j, rfl⟩
      exact (hθ j).trans (congrArg r (h2 j).symm)
    · rintro ⟨θ, hθ⟩
      exact ⟨θ, fun j => (congrFun hθ _).trans (congrArg r (h2 j))⟩
    · rw [← (Equiv.ofInjective ν hν).sum_comp]
      refine iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun j _ => ?_))
      rw [comp_apply, Equiv.symm_apply_apply]
      exact congrArg (r j * σ · (ν j)) (hf j)
  ext ψ
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · rintro ⟨θ, rfl⟩ _ ⟨σ, rfl⟩
    rw [F.discResidues_apply]
    exact Finset.sum_comm.trans (Finset.sum_eq_zero fun i _ =>
      (key i.rev _).1 ⟨θ i.rev, fun j => rfl⟩ _ (σ i.rev).2)
  · intro h
    have h1 (i : Fin 3) (σ : lineSections F.curve.node F.toFun (lineDegree i)) :
        F.discValues (Pi.single i σ) =
          ∑ j, σ.1 false (ν j) • Pi.single j (Pi.single i.rev (1 : ℂ)) := by
      ext k l
      simp only [Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun j _ hj => by
        rw [Pi.single_eq_of_ne hj.symm, Pi.zero_apply, smul_zero], Pi.single_eq_same]
      have h2 (τ : ∀ i, lineSections F.curve.node F.toFun (lineDegree i)) :
        F.discValues τ k l = (τ l.rev).1 false (ν k) := rfl
      rw [h2]
      obtain rfl | hl := eq_or_ne i l.rev
      · rw [Pi.single_eq_same, Fin.rev_rev, Pi.single_eq_same, smul_eq_mul, mul_one]
      · rw [Pi.single_eq_of_ne hl.symm, Pi.single_eq_of_ne fun h => hl (Fin.rev_eq_iff.1 h.symm),
          smul_zero]
        rfl
    choose θ hθ using fun i => (key i fun j => ψ (Pi.single j (Pi.single i.rev 1))).2 fun σ hσ => by
      refine Eq.trans ?_ (h _ ⟨Pi.single i ⟨σ, hσ⟩, rfl⟩)
      rw [h1, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    refine ⟨θ, LinearMap.pi_ext' fun j => LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_⟩
    exact (F.discResidues_single θ j _).trans ((dotProduct_single_one _ i).trans
      ((hθ i.rev j).trans (by rw [Fin.rev_rev]; rfl)))

end GromovWitten.FixedMaps
