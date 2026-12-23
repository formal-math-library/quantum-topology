/-
Closed curves with a length on the boundary of a cusp neighbourhood: general facts.
-/
import Canon.Hyperbolic.Cusp
import Canon.Lemmas.Hyperbolic.CuspModel

/-!
# Lengths of closed curves on the boundary of a cusp neighbourhood

Let `S` be a complete hyperbolic structure on `X`, `C` a cusp neighbourhood and `ι : X → M` a map
into a space `M`. `Hyperbolic.CompleteStructure.IsCurveLength S C ι c ℓ` says that the closed
curve `c` of `M` is freely homotopic in `M` to the image under `ι` of a closed geodesic of
Euclidean length `ℓ` of the boundary of `C`. This file proves the facts about it that do not
depend on `M` being a manifold:

* `Hyperbolic.CompleteStructure.pos_of_isCurveLength`,
  `Hyperbolic.CompleteStructure.isCuspNeighbourhood_of_isCurveLength`: the length is positive, and
  `C` is a cusp neighbourhood.
* `Hyperbolic.CompleteStructure.isCurveLength_of_homotopy`,
  `Hyperbolic.CompleteStructure.isCurveLength_comp`: the length depends only on the free homotopy
  class of the curve, and passes to the image under a continuous map.
* `Hyperbolic.CompleteStructure.isCurveLength_of_translation`: the closed geodesic of a
  translation by `w ≠ 0` in the group of the cusp has length `|w|`.
* `Hyperbolic.CompleteStructure.isCurveLength_unique`,
  `Hyperbolic.CompleteStructure.isCurveLength_unique_of_homotopy_leftInverse`: a closed curve of
  `X`, or of a space that deforms into `X`, has at most one length.
-/

open Complex Matrix

namespace Hyperbolic

namespace CompleteStructure

open UpperHalfSpace

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {M : Type*}
  [TopologicalSpace M]

/-- The length of a closed curve on the boundary of a cusp neighbourhood is positive. -/
theorem pos_of_isCurveLength {C : Set X} {ι : X → M} {c : Circle → M} {ℓ : ℝ}
    (hℓ : S.IsCurveLength C ι c ℓ) : 0 < ℓ := by
  obtain ⟨g, γ, z₀, w, H, -, -, -, -, hw, -, -, rfl⟩ := hℓ
  exact norm_pos_iff.2 hw

/-- Lengths of closed curves are measured on cusp neighbourhoods only. -/
theorem isCuspNeighbourhood_of_isCurveLength {C : Set X} {ι : X → M} {c : Circle → M} {ℓ : ℝ}
    (hℓ : S.IsCurveLength C ι c ℓ) : S.IsCuspNeighbourhood C := by
  obtain ⟨g, γ, z₀, w, H, hg, hC, -⟩ := hℓ
  exact ⟨g, hg, hC⟩

/-- The length of a closed curve depends only on its free homotopy class: a closed curve that is
freely homotopic to a curve of length `ℓ` has length `ℓ`. -/
theorem isCurveLength_of_homotopy {C : Set X} {ι : X → M} {c c' : Circle → M} {ℓ : ℝ}
    (hℓ : S.IsCurveLength C ι c ℓ) (F : C(Circle × unitInterval, M))
    (hF0 : ∀ u, F (u, 0) = c u) (hF1 : ∀ u, F (u, 1) = c' u) : S.IsCurveLength C ι c' ℓ := by
  obtain ⟨g, γ, z₀, w, H, hg, hC, hγ, hγw, hw, hH0, hH1, rfl⟩ := hℓ
  let G₁ : ContinuousMap.Homotopy (F.comp ⟨fun u => (u, 1), by fun_prop⟩)
      (F.comp ⟨fun u => (u, 0), by fun_prop⟩) :=
    { toFun := fun x => F (x.2, unitInterval.symm x.1)
      continuous_toFun := F.continuous.comp
        (continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst))
      map_zero_left := fun u => by
        change F (u, unitInterval.symm 0) = F (u, 1)
        rw [unitInterval.symm_zero]
      map_one_left := fun u => by
        change F (u, unitInterval.symm 1) = F (u, 0)
        rw [unitInterval.symm_one] }
  let G₂ : ContinuousMap.Homotopy (F.comp ⟨fun u => (u, 0), by fun_prop⟩)
      (H.comp ⟨fun u => (u, 1), by fun_prop⟩) :=
    { toFun := fun x => H (x.2, x.1)
      continuous_toFun := H.continuous.comp (continuous_snd.prodMk continuous_fst)
      map_zero_left := fun u => by
        change H (u, 0) = F (u, 0)
        rw [hH0, hF0]
      map_one_left := fun u => rfl }
  refine ⟨g, γ, z₀, w, ⟨fun x => (G₁.trans G₂) (x.2, x.1),
    (G₁.trans G₂).continuous.comp (continuous_snd.prodMk continuous_fst)⟩, hg, hC, hγ, hγw, hw,
    fun u => ?_, fun s => ?_, rfl⟩
  · change (G₁.trans G₂) (0, u) = c' u
    rw [ContinuousMap.Homotopy.apply_zero]
    exact hF1 u
  · change (G₁.trans G₂) (1, Circle.exp (2 * Real.pi * s)) = _
    rw [ContinuousMap.Homotopy.apply_one]
    exact hH1 s

/-- Every translation of the group of a cusp gives a closed curve with a length: if an element of
the group is the translation by `w ≠ 0` in the coordinate `g` of the horoball of a cusp, then a
closed curve that passes through the point `g (z₀ + s w, 1)` at `e^{2πis}`, for every `s`, has
length `|w|` on the boundary of the cusp neighbourhood. -/
theorem isCurveLength_of_translation {g : SpecialLinearGroup (Fin 2) ℂ}
    (hg : S.IsCuspHoroball g) {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) {w : ℂ}
    (hγw : ∀ p, γ (g • p) = g • UpperHalfSpace.shift w p) (hw : w ≠ 0) (z₀ : ℂ) (c : Circle → X)
    (hc : ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
      S.proj (g • UpperHalfSpace.mk (z₀ + s * w) 1 one_pos)) :
    S.IsCurveLength (S.proj '' closedHoroball g) id c ‖w‖ := by
  have hper : Function.Periodic
      (fun s : ℝ => S.proj (g • UpperHalfSpace.mk (z₀ + s * w) 1 one_pos)) 1 := by
    intro s
    change S.proj (g • UpperHalfSpace.mk (z₀ + ((s + 1 : ℝ) : ℂ) * w) 1 one_pos) = _
    rw [smul_horizontalLine_add_one hγw z₀ s, S.proj_apply_of_mem hγ]
  have hcont : Continuous fun s : ℝ => S.proj (g • UpperHalfSpace.mk (z₀ + s * w) 1 one_pos) :=
    S.proj_continuous.comp ((continuous_const_smul g).comp (continuous_horizontalLine z₀ w))
  rw [eq_circleLoop hc]
  refine ⟨g, γ, z₀, w, ⟨fun x => circleLoop (fun s : ℝ =>
      S.proj (g • UpperHalfSpace.mk (z₀ + s * w) 1 one_pos)) x.1,
      (continuous_circleLoop hcont hper).comp continuous_fst⟩, hg, rfl, hγ, hγw, hw,
    fun u => rfl, fun s => ?_, rfl⟩
  rw [ContinuousMap.coe_mk, circleLoop_exp hper]
  rfl

/-- The elements of the group that preserve the horoball of a cusp preserve the heights of its
coordinate: they are translations along the horoball. -/
theorem inv_smul_apply_t_of_image_eq {g : SpecialLinearGroup (Fin 2) ℂ}
    (hg : S.IsCuspHoroball g) {η : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hη : η ∈ S.Γ)
    (hfix : η '' closedHoroball g = closedHoroball g) (p : UpperHalfSpace) :
    (g⁻¹ • η (g • p)).t = p.t := by
  obtain ⟨-, γ₁, γ₂, v₁, v₂, h₁, h₂, -, hstab⟩ := hg
  exact inv_smul_apply_t_of_mem_closure h₁ h₂ ((hstab η).1 ⟨hη, hfix⟩) p

/-- The length of a closed curve on the boundary of a cusp neighbourhood is well defined: a
closed curve of `X` has at most one length on the boundary of a cusp neighbourhood, whatever the
coordinate of the horoball, the translation and the homotopy that are chosen. -/
theorem isCurveLength_unique {C : Set X} {c : Circle → X} {ℓ ℓ' : ℝ}
    (hℓ : S.IsCurveLength C id c ℓ) (hℓ' : S.IsCurveLength C id c ℓ') : ℓ = ℓ' := by
  obtain ⟨g, γ, z₀, w, H, hg, hC, hγ, hγw, hw, hH0, hH1, rfl⟩ := hℓ
  obtain ⟨g', γ', z₀', w', H', hg', hC', hγ', hγw', hw', hH0', hH1', rfl⟩ := hℓ'
  have hcont : ∀ (g : SpecialLinearGroup (Fin 2) ℂ) (z₀ w : ℂ),
      Continuous fun s : ℝ => g • UpperHalfSpace.mk (z₀ + s * w) 1 one_pos := fun g z₀ w =>
    (continuous_const_smul g).comp (continuous_horizontalLine z₀ w)
  obtain ⟨δ, hδ, hconj⟩ := S.exists_mem_mul_eq_mul_of_homotopy (hcont g z₀ w) (hcont g' z₀' w')
    hγ hγ' (smul_horizontalLine_add_one hγw z₀) (smul_horizontalLine_add_one hγw' z₀') H H'
    (fun u => by rw [hH0, hH0']) hH1 hH1'
  have hconj' : γ' * δ⁻¹ = δ⁻¹ * γ := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hconj, mul_inv_cancel_right]
  have hsub : S.proj '' closedHoroball g = S.proj '' closedHoroball g' := hC.symm.trans hC'
  exact le_antisymm
    (S.norm_le_norm_of_mul_eq_mul hδ hconj hw hw' hγw hγw' hg.1
      (fun η hη hfix p => inv_smul_apply_t_of_image_eq S hg hη hfix p) hsub.subset)
    (S.norm_le_norm_of_mul_eq_mul (S.Γ.inv_mem hδ) hconj' hw' hw hγw' hγw hg'.1
      (fun η hη hfix p => inv_smul_apply_t_of_image_eq S hg' hη hfix p) hsub.symm.subset)

/-- The closed geodesic of a curve with a length: a curve of `M` with length `ℓ` is freely
homotopic in `M` to the image under `ι` of a continuous closed curve `σ` of `X` that has length
`ℓ` as a curve of `X` itself. -/
theorem exists_isCurveLength_id_of_isCurveLength {C : Set X} {ι : X → M} {c : Circle → M}
    {ℓ : ℝ} (hℓ : S.IsCurveLength C ι c ℓ) :
    ∃ (σ : Circle → X) (H : C(Circle × unitInterval, M)), Continuous σ ∧
      S.IsCurveLength C id σ ℓ ∧ (∀ u, H (u, 0) = c u) ∧ ∀ u, H (u, 1) = ι (σ u) := by
  obtain ⟨g, γ, z₀, w, H, hg, rfl, hγ, hγw, hw, hH0, hH1, rfl⟩ := hℓ
  have hper : Function.Periodic
      (fun s : ℝ => S.proj (g • UpperHalfSpace.mk (z₀ + s * w) 1 one_pos)) 1 := by
    intro s
    change S.proj (g • UpperHalfSpace.mk (z₀ + ((s + 1 : ℝ) : ℂ) * w) 1 one_pos) = _
    rw [smul_horizontalLine_add_one hγw z₀ s, S.proj_apply_of_mem hγ]
  have hcont : Continuous fun s : ℝ => S.proj (g • UpperHalfSpace.mk (z₀ + s * w) 1 one_pos) :=
    S.proj_continuous.comp ((continuous_const_smul g).comp (continuous_horizontalLine z₀ w))
  refine ⟨circleLoop fun s : ℝ => S.proj (g • UpperHalfSpace.mk (z₀ + s * w) 1 one_pos), H,
    continuous_circleLoop hcont hper,
    isCurveLength_of_translation S hg hγ hγw hw z₀ _ fun s => circleLoop_exp hper s, hH0,
    fun u => ?_⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have e : θ = 2 * Real.pi * (θ / (2 * Real.pi)) := by
    have := Real.pi_pos
    field_simp
  rw [e, hH1, circleLoop_exp hper]

/-- A space that deforms into `X`: let `r : M → X` be a continuous map such that `r ∘ ι` is
homotopic to the identity of `X`, as for the inclusion `ι` of `X` into a space that retracts onto
it by a deformation. Then `r` carries a closed curve of `M` with length `ℓ` to a closed curve of
`X` with length `ℓ`. -/
theorem isCurveLength_comp_of_homotopy_leftInverse {C : Set X} {ι : X → M} {c : Circle → M}
    {ℓ : ℝ} (hℓ : S.IsCurveLength C ι c ℓ) (r : C(M, X)) (K : C(X × unitInterval, X))
    (hK0 : ∀ x, K (x, 0) = r (ι x)) (hK1 : ∀ x, K (x, 1) = x) :
    S.IsCurveLength C id (fun u => r (c u)) ℓ := by
  obtain ⟨σ, H, hσc, hσ, hH0, hH1⟩ := exists_isCurveLength_id_of_isCurveLength S hℓ
  have h1 : S.IsCurveLength C id (fun u => r (ι (σ u))) ℓ :=
    isCurveLength_of_homotopy S hσ
      ⟨fun x => K (σ x.1, unitInterval.symm x.2), K.continuous.comp
        ((hσc.comp continuous_fst).prodMk (unitInterval.continuous_symm.comp continuous_snd))⟩
      (fun u => by
        change K (σ u, unitInterval.symm 0) = σ u
        rw [unitInterval.symm_zero, hK1])
      (fun u => by
        change K (σ u, unitInterval.symm 1) = r (ι (σ u))
        rw [unitInterval.symm_one, hK0])
  exact isCurveLength_of_homotopy S h1
    ⟨fun x => r (H (x.1, unitInterval.symm x.2)), r.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)))⟩
    (fun u => by
      change r (H (u, unitInterval.symm 0)) = r (ι (σ u))
      rw [unitInterval.symm_zero, hH1])
    (fun u => by
      change r (H (u, unitInterval.symm 1)) = r (c u)
      rw [unitInterval.symm_one, hH0])

/-- The length of a closed curve is well defined in every space that deforms into `X`: if
`r : M → X` is continuous and `r ∘ ι` is homotopic to the identity of `X`, then a closed curve of
`M` has at most one length on the boundary of a cusp neighbourhood. -/
theorem isCurveLength_unique_of_homotopy_leftInverse {C : Set X} {ι : X → M} {c : Circle → M}
    {ℓ ℓ' : ℝ} (hℓ : S.IsCurveLength C ι c ℓ) (hℓ' : S.IsCurveLength C ι c ℓ') (r : C(M, X))
    (K : C(X × unitInterval, X)) (hK0 : ∀ x, K (x, 0) = r (ι x)) (hK1 : ∀ x, K (x, 1) = x) :
    ℓ = ℓ' :=
  isCurveLength_unique S (isCurveLength_comp_of_homotopy_leftInverse S hℓ r K hK0 hK1)
    (isCurveLength_comp_of_homotopy_leftInverse S hℓ' r K hK0 hK1)

/-- Lengths pass to the image under a continuous map: if `f : M → N` is continuous, a closed
curve `c` of `M` with length `ℓ` gives the closed curve `f ∘ c` of `N` with length `ℓ`, the space
`N` receiving `X` through `f ∘ ι`. -/
theorem isCurveLength_comp {N : Type*} [TopologicalSpace N] {C : Set X} {ι : X → M}
    {c : Circle → M} {ℓ : ℝ} (hℓ : S.IsCurveLength C ι c ℓ) (f : C(M, N)) :
    S.IsCurveLength C (fun x => f (ι x)) (fun u => f (c u)) ℓ := by
  obtain ⟨g, γ, z₀, w, H, hg, hC, hγ, hγw, hw, hH0, hH1, rfl⟩ := hℓ
  exact ⟨g, γ, z₀, w, f.comp H, hg, hC, hγ, hγw, hw, fun u => congrArg f (hH0 u),
    fun s => congrArg f (hH1 s), rfl⟩

end CompleteStructure

end Hyperbolic
