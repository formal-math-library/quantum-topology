/-
Reparametrizations of links.
-/
import Canon.Knot.OrientedSkeinTriple
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.SumPrinciple.LevelShift

/-!
# Reparametrizations of links

The relation `Knot.Link.IsReparametrization`, "the same oriented link with another
parametrization", is an equivalence relation, and two links in this relation are equivalent as
oriented links.

## Main results

* `Knot.Link.IsReparametrization.refl`, `Knot.Link.IsReparametrization.symm`,
  `Knot.Link.IsReparametrization.trans`: the relation is an equivalence relation.
* `Knot.Link.IsReparametrization.equivalent`: a link and a reparametrization of it are equivalent
  as oriented links.
* `Knot.Link.IsReparametrization.carrier_eq`: they have the same image.
-/

open scoped Manifold ContDiff

namespace Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- Every link is a reparametrization of itself. -/
theorem IsReparametrization.refl (L : Link I M n) : L.IsReparametrization L :=
  ⟨1, fun _ => id, fun _ => ⟨contDiff_id, fun t => by rw [deriv_id]; exact one_pos,
    fun _ => rfl, fun _ => rfl⟩⟩

/-- A reparametrization of a reparametrization of a link is a reparametrization of the link. -/
theorem IsReparametrization.trans {L L' L'' : Link I M n} (h : L.IsReparametrization L')
    (h' : L'.IsReparametrization L'') : L.IsReparametrization L'' := by
  obtain ⟨σ, θ, hθ⟩ := h
  obtain ⟨σ', θ', hθ'⟩ := h'
  refine ⟨σ * σ', fun i => θ (σ' i) ∘ θ' i, fun i => ⟨(hθ (σ' i)).1.comp (hθ' i).1, fun t => ?_,
    fun t => ?_, fun t => ?_⟩⟩
  · rw [deriv_comp t ((hθ (σ' i)).1.differentiable (by simp) _)
      ((hθ' i).1.differentiable (by simp) _)]
    exact mul_pos ((hθ (σ' i)).2.1 _) ((hθ' i).2.1 t)
  · simp only [Function.comp_apply]
    rw [(hθ' i).2.2.1, (hθ (σ' i)).2.2.1]
  · rw [(hθ' i).2.2.2, (hθ (σ' i)).2.2.2]
    rfl

/-- If `L'` is a reparametrization of `L`, then `L` is a reparametrization of `L'`: the changes of
parameter have inverses of the same kind. -/
theorem IsReparametrization.symm {L L' : Link I M n} (h : L.IsReparametrization L') :
    L'.IsReparametrization L := by
  obtain ⟨σ, θ, hθ⟩ := h
  choose ψ hψ using fun i => exists_inverse_reparam (hθ i).1 (hθ i).2.1 (hθ i).2.2.1
  refine ⟨σ⁻¹, fun j => ψ (σ⁻¹ j), fun j => ⟨(hψ _).1, (hψ _).2.1, (hψ _).2.2.1, fun s => ?_⟩⟩
  rw [(hθ (σ⁻¹ j)).2.2.2, (hψ _).2.2.2.1]
  simp

/-- A link with its components renumbered is a reparametrization of the link. -/
theorem isReparametrization_reindex (L : Link I M n) (σ : Equiv.Perm (Fin n)) :
    L.IsReparametrization (L.reindex σ) :=
  ⟨σ, fun _ => id, fun _ => ⟨contDiff_id, fun t => by rw [deriv_id]; exact one_pos,
    fun _ => rfl, fun _ => rfl⟩⟩

/-- A link and a reparametrization of it are equivalent as oriented links. -/
theorem IsReparametrization.equivalent {L L' : Link I M n} (h : L.IsReparametrization L') :
    L.Equivalent L' := by
  obtain ⟨σ, θ, hθ⟩ := h
  exact ⟨σ, isotopic_of_reparam θ (fun i => (hθ i).1) (fun i => (hθ i).2.1)
    (fun i => (hθ i).2.2.1) fun i t => (hθ i).2.2.2 t⟩

/-- A link and a reparametrization of it have the same image. -/
theorem IsReparametrization.carrier_eq {L L' : Link I M n} (h : L.IsReparametrization L') :
    L'.carrier = L.carrier := by
  have key : ∀ {K K' : Link I M n}, K.IsReparametrization K' → K'.carrier ⊆ K.carrier := by
    rintro K K' ⟨σ, θ, hθ⟩ x hx
    obtain ⟨i, t, rfl⟩ := mem_carrier.1 hx
    rw [(hθ i).2.2.2]
    exact apply_mem_carrier K _ _
  exact Set.Subset.antisymm (key h) (key h.symm)

/-- The velocity of a component of a reparametrization of a link is a positive multiple of the
velocity of the corresponding component of the link at the corresponding point. -/
theorem mfderiv_comp_reparam [IsManifold I ∞ M] (L : Link I M n) (j : Fin n) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s => L j (θ s)) t (1 : ℝ) =
      deriv θ t • mfderiv 𝓘(ℝ, ℝ) I (L j) (θ t) (1 : ℝ) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I (L j) (θ t) := (L.contMDiff j).mdifferentiable (by simp) _
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ t := hθ.contMDiff.mdifferentiable (by simp) _
  have h3 : mfderiv 𝓘(ℝ, ℝ) I (L j ∘ θ) t =
      (mfderiv 𝓘(ℝ, ℝ) I (L j) (θ t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ t) := mfderiv_comp t h1 h2
  have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ t = deriv θ t • ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    have e : fderiv ℝ θ t v = v • deriv θ t := by
      rw [← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
    rw [e]
    simp [mul_comm]
  have h5 : mfderiv 𝓘(ℝ, ℝ) I (fun s => L j (θ s)) t (1 : ℝ) =
      (mfderiv 𝓘(ℝ, ℝ) I (L j) (θ t)) ((deriv θ t • ContinuousLinearMap.id ℝ ℝ) (1 : ℝ)) :=
    congrArg (fun φ => φ (1 : ℝ)) (h3.trans (by rw [h4]))
  have h6 : (deriv θ t • ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = deriv θ t • (1 : ℝ) := rfl
  rw [h5, h6]
  exact ContinuousLinearMap.map_smul_of_tower (mfderiv 𝓘(ℝ, ℝ) I (L j) (θ t)) (deriv θ t) (1 : ℝ)

end Knot.Link
