/-
Extension of differentials with values in the cotangent bundle of a toric threefold.
-/
import Canon.Lemmas.GromovWitten.ToricSpace.ChangeOfFrame

/-!
# Extension of differentials with values in the cotangent bundle

Let `f` be a map of a nodal curve to the toric threefold `X` of a triangulation.  A differential
with values in `f^*T^*X` off a finite set is a regular differential of the curve, with other values
on the set, if it has no residues off the nodes and opposite ones at the branches of a node.  These
residues may be taken in one frame.

## Main results

* `GromovWitten.ToricTriangulation.hasSimpleResidue_changeOfFrame`: the residues in another frame.
* `GromovWitten.ToricTriangulation.exists_mem_tangentForms_of_residues`
-/

open Filter Set Topology RiemannSurface StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation} {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [RiemannSurface Y] {node : κ → Y × Y} {f : Y → X.ComplexPoints}
  {θ : Fin X.numTriangles → Fin 3 → atlas ℂ Y → ℂ → ℂ}
  (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
  (ht : ∀ σ τ (e : atlas ℂ Y), ∀ z ∈ e.1.target, f (e.1.symm z) ∈ (chart σ).source →
    f (e.1.symm z) ∈ (chart τ).source → ∀ w : Fin 3 → ℂ,
      ∑ i, θ σ i e z * w i = ∑ i, θ τ i e z * changeOfFrame σ τ (f (e.1.symm z)) w i)

include ht

omit [RiemannSurface Y] in
/-- A coefficient in one frame by those in another. -/
theorem eq_sum_changeOfFrame {σ τ : Fin X.numTriangles} {e : atlas ℂ Y} {z : ℂ}
    (hz : z ∈ e.1.target) (hσ : f (e.1.symm z) ∈ (chart σ).source)
    (hτ : f (e.1.symm z) ∈ (chart τ).source) (i : Fin 3) : θ σ i e z =
      ∑ j, θ τ j e z * changeOfFrame σ τ (f (e.1.symm z)) (Pi.single i 1) j := by
  rw [← ht σ τ e z hz hσ hτ, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by
    rw [Pi.single_eq_of_ne hj, mul_zero], Pi.single_eq_same, mul_one]

include hf

omit [RiemannSurface Y] in
/-- **The residues in another frame.** -/
theorem hasSimpleResidue_changeOfFrame {σ τ : Fin X.numTriangles} {x : Y}
    (hσ : f x ∈ (chart σ).source) (hτ : f x ∈ (chart τ).source) {r : Fin 3 → ℂ}
    (hr : ∀ j, HasSimpleResidue (θ τ j) x (r j)) (i : Fin 3) : HasSimpleResidue (θ σ i) x
      (∑ j, r j * changeOfFrame σ τ (f x) (Pi.single i 1) j) := by
  have hx := (tendsto_chartAt_symm_punctured x).mono_right nhdsWithin_le_nhds
  refine (tendsto_finsetSum _ fun j _ => (hr j).mul
    ((mdifferentiableAt_changeOfFrame hf hσ hτ (Pi.single i 1) j).continuousAt.tendsto.comp
      hx)).congr' ?_
  filter_upwards [hx.eventually (eventually_mem_source hf.continuous hσ),
    hx.eventually (eventually_mem_source hf.continuous hτ),
    mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))]
    with z h1 h2 h3
  rw [eq_sum_changeOfFrame ht (e := ⟨_, chart_mem_atlas ℂ x⟩) h3 h1 h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

/-- **A differential with values in `f^*T^*X` off a finite set `A`** is a regular differential, with
other values on `A`, if its residues are zero off the nodes and opposite at the branches of a node.
They are taken in the frame of a triangle `τ x` at the point `x`. -/
theorem exists_mem_tangentForms_of_residues {A : Set Y} (hA : A.Finite) (hnA : branches node ⊆ A)
    (hθ : ∀ σ i, θ σ i ∈ formsOn (f ⁻¹' (chart σ).source \ A)) {τ : Y → Fin X.numTriangles}
    (hτ : ∀ x, f x ∈ (chart (τ x)).source) (hn : ∀ k, f (node k).1 = f (node k).2)
    (h0 : ∀ x ∈ A \ branches node, ∀ i, HasSimpleResidue (θ (τ x) i) x 0)
    (hk : ∀ k, ∃ r : Fin 3 → ℂ, ∀ i, HasSimpleResidue (θ (τ (node k).1) i) (node k).1 (r i) ∧
      HasSimpleResidue (θ (τ (node k).1) i) (node k).2 (-r i)) :
    ∃ θ' ∈ tangentForms node f, ∀ σ i (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ A →
      θ' σ i e z = θ σ i e z := by
  have hO : ∀ σ, IsOpen (f ⁻¹' (chart σ).source) := fun σ =>
    (chart σ).open_source.preimage hf.continuous
  have hV : ∀ σ, IsOpen (f ⁻¹' (chart σ).source \ branches node) := fun σ =>
    (hO σ).sdiff (hA.subset hnA).isClosed
  have hz : ∀ {x σ}, x ∈ A \ branches node → f x ∈ (chart σ).source → ∀ i,
      HasSimpleResidue (θ σ i) x 0 := fun {x σ} hx hσ i => by
    simpa using hasSimpleResidue_changeOfFrame hf ht hσ (hτ x) (h0 x hx) i
  choose θ' hθ' heq using fun σ i => exists_mem_formsOn ((hO σ).sdiff hA.isClosed) (hV σ)
    (hA.subset fun x hx => by_contra fun h => hx.2 ⟨hx.1.1, h⟩) (hθ σ i) fun x hx =>
      hz ⟨by_contra fun h => hx.2 ⟨hx.1.1, h⟩, hx.1.2⟩ hx.1.1 i
  have hval : ∀ σ i (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ A →
      θ' σ i e z = θ σ i e z := fun σ i e z hz hzA => by
    by_cases hσ : f (e.1.symm z) ∈ (chart σ).source
    · exact heq σ i e z hz ⟨hσ, hzA⟩ ⟨hσ, fun h => hzA (hnA h)⟩
    · rw [(hθ' σ i e e).2.1 fun h => hσ h.2.1, (hθ σ i e e).2.1 fun h => hσ h.2.1]
  have hres : ∀ {σ i x r}, HasSimpleResidue (θ σ i) x r → HasSimpleResidue (θ' σ i) x r :=
    fun {σ i x r} h => hasSimpleResidue_congr hA (hval σ i) h
  have hnode : ∀ σ i k, f (node k).1 ∈ (chart σ).source → ∃ r,
      HasSimpleResidue (θ' σ i) (node k).1 r ∧ HasSimpleResidue (θ' σ i) (node k).2 (-r) :=
    fun σ i k hσ => by
    obtain ⟨r, hr⟩ := hk k
    refine ⟨_, hres (hasSimpleResidue_changeOfFrame hf ht hσ (hτ _) (fun j => (hr j).1) i), ?_⟩
    have h1 := hres (hasSimpleResidue_changeOfFrame hf ht (hn k ▸ hσ) (hn k ▸ hτ (node k).1)
      (fun j => (hr j).2) i)
    simpa only [neg_mul, Finset.sum_neg_distrib, hn k] using h1
  refine ⟨θ', ⟨⟨hθ', fun σ ρ e z hz h1 h2 w => ?_, fun σ i x hx hσ => ?_⟩, hnode⟩, hval⟩
  · by_cases hzn : e.1.symm z ∈ branches node
    · have h3 : ∀ σ i, θ' σ i e z = 0 := fun σ i => (hθ' σ i e e).2.1 fun h => h.2.2 hzn
      simp only [h3, zero_mul]
    · have hc : ∀ {σ}, f (e.1.symm z) ∈ (chart σ).source → ∀ i, ContinuousAt (θ' σ i e) z :=
        fun {σ} h i => ((hθ' σ i e e).1.differentiableAt
          ((e.1.isOpen_inter_preimage_symm (hV σ)).mem_nhds ⟨hz, h, hzn⟩)).continuousAt
      have hs := e.1.continuousAt_symm hz
      have h3 : ContinuousAt (fun z => ∑ i, θ' σ i e z * w i) z :=
        tendsto_finsetSum _ fun i _ => (hc h1 i).mul continuousAt_const
      have h4 : ContinuousAt (fun z => ∑ i, θ' ρ i e z *
          changeOfFrame σ ρ (f (e.1.symm z)) w i) z := tendsto_finsetSum _ fun i _ =>
        (hc h2 i).mul (ContinuousAt.comp (g := fun x => changeOfFrame σ ρ (f x) w i)
          (mdifferentiableAt_changeOfFrame hf h1 h2 w i).continuousAt hs)
      refine ((h3.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE h4).1 ?_).self_of_nhds
      filter_upwards [mem_nhdsWithin_of_mem_nhds (e.1.open_target.mem_nhds hz),
        mem_nhdsWithin_of_mem_nhds (hs.eventually (eventually_mem_source hf.continuous h1)),
        mem_nhdsWithin_of_mem_nhds (hs.eventually (eventually_mem_source hf.continuous h2)),
        mem_nhdsWithin_of_mem_nhds (hs.preimage_mem_nhds
          ((hA.sdiff (t := {e.1.symm z})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)),
        self_mem_nhdsWithin] with v h5 h6 h7 h8 h9
      have h10 : e.1.symm v ∉ A := fun h => h8 ⟨h, fun h => h9 (e.1.symm.injOn h5 hz h)⟩
      simp only [hval _ _ _ _ h5 h10]
      exact ht σ ρ e v h5 h6 h7 w
  · obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := hx
    · exact (hnode σ i k hσ).imp fun r h => h.1
    · obtain ⟨r, -, hr⟩ := hnode σ i k (hn k ▸ hσ)
      exact ⟨_, hr⟩

end GromovWitten.ToricTriangulation
