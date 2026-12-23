/-
A change of the field away from the trajectories of a generator keeps its Spin^c structure.
-/
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Basic
import Canon.Lemmas.Sutured.GeneratorSpinc.SameHeight
import Canon.Sutured.DiagramMove

/-!
# Fields changed away from the trajectories

If the fields of two diagrams differ only on a closed set on which their segment
has no zero and which the trajectories of a generator miss, then a generator of the second diagram
with the same crossings has the same `Spin^c` structure.

## Main results

* `FarFloer.Sutured.isGeneratorSpinc_of_field_change`: the two structures agree.
* `FarFloer.Sutured.exists_generator_of_points`: points on the circles give a generator.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D E : BalancedDiagram γ}

/-- **A change of the field away from the trajectories.**  The fields differ only on a closed set
where their segment has no zero.  If the trajectories of a generator miss it, the
generator of the other diagram with the same crossings has its structure. -/
theorem isGeneratorSpinc_of_field_change (hsize : E.size = D.size) {C : Set M} (hC : IsClosed C)
    (hoff : ∀ q ∉ C, E.field q = D.field q)
    (hseg : ∀ q ∈ C, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • D.field q + t • E.field q ≠ 0)
    {x : D.Generator} {p : Fin D.size → D.Surface}
    (hp : SymmetricProductSpace.mk p = (x : D.SymProduct)) {c : Fin D.size → ℝ → M}
    (hc : ∀ k, IsMIntegralCurve (c k) D.field) (hc0 : ∀ k, c k 0 = D.inclusion (p k))
    (hcC : ∀ k, Disjoint (closure (range (c k))) C)
    {x' : E.Generator} {p' : Fin E.size → E.Surface}
    (hp' : SymmetricProductSpace.mk p' = (x' : E.SymProduct))
    (hpp : ∀ k, E.inclusion (p' k) = D.inclusion (p (Fin.cast hsize k)))
    {s : γ.Spinc} (hs : D.IsGeneratorSpinc x s) : E.IsGeneratorSpinc x' s := by
  obtain ⟨B, hB, hBc, hBd, v, hv, hvB⟩ := D.exists_balls_of_generator hp hc hc0
    (N := fun _ => Cᶜ) (fun _ => hC.isOpen_compl) fun k => subset_compl_iff_disjoint_right.2 (hcC k)
  have hvs : SuturedManifold.Spinc.mk γ v hv = s := (D.existsUnique_isGeneratorSpinc x).unique
    ⟨p, B, c, hp, hB, hBd, fun k => ⟨hc k, hc0 k, (hBc k).2⟩, v, hv, hvB, rfl⟩ hs
  have hBC : ∀ q ∈ C, v q = D.field q := fun q hq =>
    hvB q fun h => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact (hBc k).1 hk hq
  set v' : ∀ q : M, TangentSpace (𝓡∂ 3) q :=
    fun q => (1 : ℝ) • v q + (1 : ℝ) • ((1 : ℝ) • E.field q + (-1 : ℝ) • D.field q) with hv'def
  have hin : ∀ q ∈ C, v' q = E.field q := fun q hq => by
    simp only [hv'def, hBC q hq]
    module
  have hout : ∀ q ∉ C, v' q = v q := fun q hq => by
    simp only [hv'def, hoff q hq]
    module
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, (1 - t) • v q + t • v' q ≠ 0 := fun t ht q => by
    by_cases hq : q ∈ C
    · rw [hBC q hq, hin q hq]
      exact hseg q hq t ht
    · rw [hout q hq, ← add_smul, sub_add_cancel, one_smul]
      exact hv.2.1 q
  have hv' : γ.IsBoundaryCompatible v' :=
    ⟨Manifold.continuous_tangent_smul_add_smul (p := fun q : M => q) (σ := v)
      (τ := fun q => (1 : ℝ) • E.field q + (-1 : ℝ) • D.field q) hv.1
      (Manifold.continuous_tangent_smul_add_smul (p := fun q : M => q) (σ := E.field)
        (τ := D.field) E.isGradientLike.1.continuous D.isGradientLike.1.continuous
        continuous_const continuous_const) continuous_const continuous_const,
      fun q => by simpa using hne 1 (by simp) q,
      fun q => by
        by_cases hq : q ∈ C
        · rw [hin q hq]
          exact E.isGradientLike.2.2.2.2.2.2.2.2 q
        · rw [hout q hq]
          exact hv.2.2.1 q,
      D.tori_eq_empty⟩
  have hhom : γ.AreHomologousFields v v' :=
    SuturedManifold.areHomologousFields_of_segment_ne_zero hv hv' hne
  refine ⟨p', fun k => B (Fin.cast hsize k), fun k => c (Fin.cast hsize k), hp', fun k => hB _,
    fun k l hkl => hBd fun e => hkl (Fin.cast_injective _ e), fun k => ⟨fun t => ?_, ?_, (hBc _).2⟩,
    v', hv', fun q hq => ?_, ((SuturedManifold.Spinc.mk_eq_mk_iff hv hv').2 hhom).symm.trans hvs⟩
  · rw [hoff _ (disjoint_left.1 (hcC _) (subset_closure (mem_range_self t)))]
    exact hc _ t
  · exact (hc0 _).trans (hpp k).symm
  · by_cases hqC : q ∈ C
    · exact hin q hqC
    · rw [hout q hqC, hoff q hqC]
      refine hvB q fun h => hq ?_
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨Fin.cast hsize.symm k, by simpa using hk⟩

/-- Points of the surface on circles of the families, one on each, give a generator of every
diagram with that surface and these circles in the manifold. -/
theorem exists_generator_of_points (hsize : E.size = D.size)
    (hr : range E.inclusion = range D.inclusion) {α β : Fin D.size → Circle → D.Surface}
    (hlow : ∀ i, E.lowerInM i = D.inclusion ∘ α (Fin.cast hsize i))
    (hupp : ∀ i, E.upperInM i = D.inclusion ∘ β (Fin.cast hsize i))
    {p : Fin D.size → D.Surface} {σ τ : Equiv.Perm (Fin D.size)}
    (hσ : ∀ k, p k ∈ range (α (σ k))) (hτ : ∀ k, p k ∈ range (β (τ k))) :
    ∃ (x' : E.Generator) (p' : Fin E.size → E.Surface),
      SymmetricProductSpace.mk p' = (x' : E.SymProduct) ∧
        ∀ k, E.inclusion (p' k) = D.inclusion (p (Fin.cast hsize k)) := by
  choose p' hp' using fun k =>
    hr.symm.subset (mem_range_self (f := D.inclusion) (p (Fin.cast hsize k)))
  have key : ∀ {δ : Fin D.size → Circle → D.Surface} {c : Fin E.size → Circle → E.Surface}
      {π : Equiv.Perm (Fin D.size)}, (∀ k, p k ∈ range (δ (π k))) →
      (∀ i, E.inclusion ∘ c i = D.inclusion ∘ δ (Fin.cast hsize i)) →
      SymmetricProductSpace.mk p' ∈ HeegaardFloer.torus (range ∘ c) := by
    intro δ c π hπ hc
    set e : Equiv.Perm (Fin E.size) :=
      (finCongr hsize).trans (π.trans (finCongr hsize).symm) with he
    refine ⟨p' ∘ e.symm, fun i => ?_, (SymmetricProductSpace.mk_eq_mk_iff _ _).2
      ⟨e, funext fun k => (congrArg p' (e.symm_apply_apply k)).symm⟩⟩
    obtain ⟨t, ht⟩ := hπ (Fin.cast hsize (e.symm i))
    refine ⟨t, E.isEmbedding.injective ?_⟩
    have hi : Fin.cast hsize i = π (Fin.cast hsize (e.symm i)) := by
      conv_lhs => rw [← e.apply_symm_apply i]
      simp [he]
    show (E.inclusion ∘ c i) t = E.inclusion (p' (e.symm i))
    rw [hc, hp', comp_apply, hi, ht]
  exact ⟨⟨_, key hσ hlow, key hτ hupp⟩, p', rfl, hp'⟩

end FarFloer.Sutured

end
