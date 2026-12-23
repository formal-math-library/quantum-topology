import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.Star
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.VertexLink

/-!
# Charts at the vertices of a cellulated space

With the entries of the flags numbered in another order the star of a vertex is the star of a
last entry, so a sphere as link makes it an open three-space.

## Main results

* `LatticeConjectures.SimplexGluing.exists_homeomorph_reindex`: a renaming of flags and entries
  gives homeomorphic glued spaces.
* `LatticeConjectures.PlaquetteCurves.exists_vertexChart`: the star of a vertex of a cellulation is
  an open three-space.
-/

noncomputable section

namespace LatticeConjectures.SimplexGluing

open Topology

variable {ι ι' Φ Ψ : Type*} [Fintype ι] [Fintype ι'] {c : ι → Φ → Φ} {d : ι' → Ψ → Ψ}

/-- A renaming of flags and entries that respects the changes gives homeomorphic glued spaces,
each point keeping its coordinates. -/
theorem exists_homeomorph_reindex (ψ : Φ ≃ Ψ) (σ : ι ≃ ι')
    (h : ∀ i f, d (σ i) (ψ f) = ψ (c i f)) :
    ∃ e : Space c ≃ₜ Space d, ∀ (f : Φ) (t : stdSimplex ℝ ι) (u : stdSimplex ℝ ι'),
      (∀ i, (u : ι' → ℝ) (σ i) = (t : ι → ℝ) i) → e (mk c f t) = mk d (ψ f) u := by
  let ρ : stdSimplex ℝ ι → stdSimplex ℝ ι' := fun t =>
    ⟨fun j => t.1 (σ.symm j), fun j => t.2.1 _, (Equiv.sum_comp σ.symm t.1).trans t.2.2⟩
  let ρ' : stdSimplex ℝ ι' → stdSimplex ℝ ι := fun u =>
    ⟨fun i => u.1 (σ i), fun i => u.2.1 _, (Equiv.sum_comp σ u.1).trans u.2.2⟩
  let fwd : Space c → Space d := Quot.lift (fun a => mk d (ψ a.1) (ρ a.2)) <| by
    rintro ⟨f, t⟩ ⟨g, t'⟩ ⟨i, rfl, rfl, hi⟩
    exact Quot.sound ⟨σ i, (h i f).symm, rfl, (congrArg t.1 (σ.symm_apply_apply i)).trans hi⟩
  let bwd : Space d → Space c := Quot.lift (fun a => mk c (ψ.symm a.1) (ρ' a.2)) <| by
    rintro ⟨f, t⟩ ⟨g, t'⟩ ⟨j, rfl, rfl, hj⟩
    refine Quot.sound ⟨σ.symm j, ?_, rfl, (congrArg t.1 (σ.apply_symm_apply j)).trans hj⟩
    refine ψ.injective ?_
    rw [← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hρ : Continuous ρ := Continuous.subtype_mk (continuous_pi fun j =>
    continuous_simplexCoord (σ.symm j)) _
  have hρ' : Continuous ρ' := Continuous.subtype_mk (continuous_pi fun i =>
    continuous_simplexCoord (σ i)) _
  refine ⟨{
      toFun := fwd
      invFun := bwd
      left_inv := fun y => ?_
      right_inv := fun y => ?_
      continuous_toFun :=
        continuous_quot_lift _ (continuous_sigma fun f => (continuous_mk d (ψ f)).comp hρ)
      continuous_invFun :=
        continuous_quot_lift _ (continuous_sigma fun f => (continuous_mk c (ψ.symm f)).comp hρ') },
    fun f t u hu => congrArg (mk d (ψ f)) (Subtype.ext (funext fun j => ?_))⟩
  · obtain ⟨f, t, rfl⟩ := exists_mk_eq c y
    exact congrArg₂ (mk c) (ψ.symm_apply_apply f)
      (Subtype.ext (funext fun i => congrArg (t : ι → ℝ) (σ.symm_apply_apply i)))
  · obtain ⟨f, u, rfl⟩ := exists_mk_eq d y
    exact congrArg₂ (mk d) (ψ.apply_symm_apply f)
      (Subtype.ext (funext fun j => congrArg (u : ι' → ℝ) (σ.apply_symm_apply j)))
  · change (t : ι → ℝ) (σ.symm j) = (u : ι' → ℝ) j
    rw [← hu, σ.apply_symm_apply]

end LatticeConjectures.SimplexGluing

namespace LatticeConjectures.PlaquetteCurves

open SimplexGluing Topology

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Finite V]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)

/-- Near a vertex of a cellulation, and at every point of positive first coordinate, the space is
an open three-space. -/
theorem exists_vertexChart (h : ∀ d, L.HasPassage d) (f : L.Flag) (t : stdSimplex ℝ (Fin 4))
    (ht : 0 < (t : Fin 4 → ℝ) 0) :
    ∃ b : EuclideanSpace ℝ (Fin 3) → L.cellulatedSpace,
      IsOpenEmbedding b ∧ L.toCellulatedSpace f t ∈ Set.range b := by
  let σ := finRotate 4
  let c : Fin 4 → L.Flag → L.Flag := fun i => L.change (σ i)
  have hσ : ∀ i : Fin 3, σ i.castSucc = i.succ := by decide
  have hset : changeSetoid c {i | i ≠ 3} = changeSetoid L.change {i | i ≠ 0} := by
    refine (changeSetoid_comp L.change σ _).trans (congrArg (changeSetoid L.change) ?_)
    ext i
    revert i
    simp only [Set.mem_image_equiv, Set.mem_ofPred_eq, σ]
    decide
  let K' : Quotient (changeSetoid c {i | i ≠ 3}) := Quotient.mk _ f
  let K : Quotient (changeSetoid L.change {i | i ≠ 0}) := Quotient.mk _ f
  let ψ : ClassFlag c {i | i ≠ 3} K' ≃ ClassFlag L.change {i | i ≠ 0} K :=
    Equiv.subtypeEquivRight fun g => by
      simp only [K, K', Quotient.eq]
      rw [hset]
  obtain ⟨e₁⟩ := L.nonempty_homeomorph_vertexLink_sphere h K
  obtain ⟨e₂, -⟩ := exists_homeomorph_reindex
    (c := classChange c {i | i ≠ 3} K' Fin.castSucc castSucc_ne_three)
    (d := classChange L.change {i | i ≠ 0} K Fin.succ succ_mem_ne_zero) ψ (Equiv.refl _)
    fun i g => Subtype.ext (congrArg (fun j => L.change j g.1) (hσ i)).symm
  obtain ⟨b, hb, hrange, -⟩ := exists_coneChart (c := c) (K := K') (e₂.trans e₁)
  obtain ⟨e, he⟩ := exists_homeomorph_reindex (c := c) (d := L.change) (Equiv.refl _) σ
    fun i g => rfl
  refine ⟨fun x => e (b x), e.isOpenEmbedding.comp hb, ?_⟩
  let u : stdSimplex ℝ (Fin 4) :=
    ⟨fun i => t.1 (σ i), fun i => t.2.1 _, (Equiv.sum_comp σ t.1).trans t.2.2⟩
  have hu : SimplexGluing.mk c f u ∈ Set.range b := by
    rw [hrange]
    exact ⟨f, u, rfl, ht, rfl⟩
  obtain ⟨x, hx⟩ := hu
  exact ⟨x, (congrArg e hx).trans (he f u t fun i => rfl)⟩

end LatticeConjectures.PlaquetteCurves
