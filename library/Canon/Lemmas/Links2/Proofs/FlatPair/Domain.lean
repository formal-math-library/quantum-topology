import Canon.Lemmas.TopManifold.FlatSide
import Canon.Other.Proofs.Lemmas.Manifold.FlatSide
import Canon.TopManifold.Submanifold

/-!
# Subsets with locally flat boundary

The proofs use half-space charts of `ℝⁿ × ℝ`, with the half-space coordinate last, and for open
subsets of three-manifolds charts of `ℝ³`.  These are the charts of the submanifolds of full
dimension, where the half-space coordinate comes first.

## Main results

* `Published2.Links.FlatDomain.isFlatSideAt_iff`: locally flat boundary at a point.
* `Published2.Links.FlatDomain.isFlatSide_iff`: domains with locally flat frontier are the open
  complements of submanifolds of full dimension.
-/

open Set Topology TopManifold

namespace Published2.Links.FlatDomain

variable {X : Type*} [TopologicalSpace X]

/-- In full dimension the model plane is the whole space. -/
theorem coordPlane_self (n : ℕ) : coordPlane n n = univ :=
  eq_univ_of_forall fun _ i hi => absurd i.2 hi.not_gt

/-- **Locally flat boundary at a point**: for subsets of any space and charts of any dimension, the
condition of the proofs is that there is a submanifold chart of type (γ) in full dimension. -/
theorem isFlatSideAt_iff {n : ℕ} {P : Set X} {x : X} :
    IsFlatSideAt n P x ↔ HasInteriorBoundaryChartAt (n + 1) (n + 1) P x := by
  refine ⟨fun ⟨e, hx, h0, he⟩ => ⟨n.succ_pos, e.transHomeomorph (consCoord n), hx, ?_, ?_⟩,
    fun ⟨_, e, hx, h0, he⟩ => ⟨e.transHomeomorph (consCoord n).symm, hx, ?_, ?_⟩⟩
  · simp [consCoord_apply_zero, h0]
  · refine OpenPartialHomeomorph.IsImage.image_eq fun y hy => ?_
    simpa [coordPlane_self, consCoord_apply_zero] using he hy
  · simp [← consCoord_apply_zero, h0]
  · intro y hy
    have := OpenPartialHomeomorph.IsImage.of_image_eq he hy
    simpa [coordPlane_self, ← consCoord_apply_zero] using this

/-- **Domains with locally flat frontier**: the flat sides of the proofs are the open subsets whose
complement is a submanifold of dimension three. -/
theorem isFlatSide_iff [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [T2Space X]
    [SecondCountableTopology X] {U : Set X} :
    Canon.IsFlatSide U ↔ IsOpen U ∧ IsSubmanifold 3 3 Uᶜ := by
  have hflat {x : X} (hU : IsOpen U) (hx : x ∈ frontier U) : IsFlatSideAt 2 Uᶜ x ↔
      ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)),
        x ∈ e.source ∧ ∀ y ∈ e.source, y ∈ U ↔ 0 < e y 0 := by
    let σ : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) × ℝ :=
      (Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)
    have hσ : ∀ z, (σ z).2 = -z.2 := fun _ => rfl
    have hc : ∀ y, ((consCoord 2).symm y).2 = y 0 := fun y => by
      rw [← consCoord_apply_zero, Homeomorph.apply_symm_apply]
    constructor
    · rintro ⟨φ, hφ, -, h⟩
      refine ⟨φ.transHomeomorph (σ.trans (consCoord 2)), hφ, fun y hy => ?_⟩
      have := (h hy).not
      simpa [consCoord_apply_zero, hσ] using this.symm
    · rintro ⟨e, he, h⟩
      refine ⟨e.transHomeomorph ((consCoord 2).symm.trans σ), he, ?_, fun y hy => ?_⟩
      · have h1 : ¬ 0 < e x 0 := fun h' => (hU.frontier_eq ▸ hx).2 ((h x he).2 h')
        have h2 := (Canon.IsFlatSide.mem_closure_iff h he).1 hx.1
        simp [hσ, hc, le_antisymm (not_lt.1 h1) h2]
      · simpa [hσ, hc] using (h y hy).not.symm
  refine ⟨fun h => ⟨h.1, ⟨inferInstance, inferInstance, fun x => .inl
    ⟨chartAt _ x, mem_chart_source _ x⟩⟩, le_rfl, fun x hx => ?_⟩, fun ⟨hU, _, _, h⟩ =>
    ⟨hU, fun x hx => (hflat hU hx).1 ?_⟩⟩
  · by_cases hf : x ∈ frontier U
    · exact .inr ⟨inferInstance, .inr (isFlatSideAt_iff.1 ((hflat h.1 hf).2 (h.2 x hf)))⟩
    · have hx' : x ∈ (closure U)ᶜ := fun hc => hf ⟨hc, by rwa [h.1.interior_eq]⟩
      refine .inl ⟨(chartAt _ x).restrOpen _ isClosed_closure.isOpen_compl,
        ⟨mem_chart_source _ x, hx'⟩, OpenPartialHomeomorph.IsImage.image_eq fun y hy => ?_⟩
      simpa [coordPlane_self] using fun hU => hy.2 (subset_closure hU)
  · have hxU : x ∉ U := fun h' => (hU.frontier_eq ▸ hx).2 h'
    have hno {V : Set X} (hV : IsOpen V) (hxV : x ∈ V) (hVU : V ⊆ Uᶜ) : False := by
      obtain ⟨y, hy, hyU⟩ := mem_closure_iff.1 hx.1 V hV hxV
      exact hVU hy hyU
    rcases h x hxU with ⟨Φ, hΦ, hS⟩ | ⟨_, ⟨-, Φ, hΦ, -, hS⟩ | h⟩
    · refine (hno Φ.open_source hΦ fun y hy => ?_).elim
      exact (OpenPartialHomeomorph.IsImage.of_image_eq hS hy).1 (by simp [coordPlane_self])
    · refine (hno Φ.open_source hΦ fun y hy => ?_).elim
      exact (OpenPartialHomeomorph.IsImage.of_image_eq hS hy).1 (by simp [coordPlane_self])
    · exact isFlatSideAt_iff.2 h

end Published2.Links.FlatDomain
