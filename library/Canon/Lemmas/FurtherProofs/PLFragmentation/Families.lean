/-
Piecewise linear families of homeomorphisms, and their change of parameter by a function of the
moving point.
-/
import Canon.Lemmas.FurtherProofs.PLFragmentation.Selection
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Piecewise linear families of homeomorphisms

A piecewise linear family of homeomorphisms of `X` over a parameter space `Q` is a homeomorphism of
`Q × X` over `Q` that is, like its inverse, a selection among finitely many affine maps.  These
families form a group; over a simplex they are the simplices of the simplicial group of piecewise
linear homeomorphisms of `X`.

* `PLFamily.families κ ι`: the group of piecewise linear families, for coordinates `κ` of `Q` and
  `ι` of `X`.
* `PLFamily.exists_reparametrization`: the parameter of a family may be replaced by a piecewise
  linear function of the moving point, if this function varies slowly.  No compactness is needed:
  the inverse is found as a fixed point of a contraction of the line.
-/

open Set Filter Topology NNReal

namespace PLFamily

variable {Q X V W : Type*} [TopologicalSpace Q] [TopologicalSpace X] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- The group of piecewise linear families over `Q` of homeomorphisms of `X`, for a parameter space
`Q` with coordinate `κ` and a space `X` with coordinate `ι`: a family is a homeomorphism of `Q × X`
over `Q` which, like its inverse, is a selection among finitely many affine maps. -/
def families (κ : Q → W) (ι : X → V) : Subgroup ((Q × X) ≃ₜ (Q × X)) where
  carrier := {Φ | (∀ z, (Φ z).1 = z.1) ∧ IsSelection (Prod.map κ ι) (fun z => ι (Φ z).2) ∧
    IsSelection (Prod.map κ ι) fun z => ι (Φ.symm z).2}
  mul_mem' := by
    rintro Φ Ψ ⟨hΦ, hΦs, hΦi⟩ ⟨hΨ, hΨs, hΨi⟩
    have hfst : IsSelection (Prod.map κ ι) fun z : Q × X => κ z.1 :=
      isSelection_affine (Prod.map κ ι) (LinearMap.fst ℝ W V).toAffineMap
    have hΨ' : ∀ z, (Φ.symm z).1 = z.1 := fun z => by
      conv_rhs => rw [← Φ.apply_symm_apply z]
      exact (hΦ _).symm
    refine ⟨fun z => (hΦ (Ψ z)).trans (hΨ z), ?_, ?_⟩
    · refine hΦs.comp (f := Ψ) (hfst.prodMk hΨs |> fun h => ?_)
      simpa only [Prod.map, hΨ] using h
    · refine hΨi.comp (f := Φ.symm) (hfst.prodMk hΦi |> fun h => ?_)
      simpa only [Prod.map, hΨ'] using h
  one_mem' := by
    have h : IsSelection (Prod.map κ ι) fun z : Q × X => ι z.2 :=
      isSelection_affine (Prod.map κ ι) (LinearMap.snd ℝ W V).toAffineMap
    exact ⟨fun _ => rfl, h, h⟩
  inv_mem' := by
    rintro Φ ⟨hΦ, hΦs, hΦi⟩
    refine ⟨fun z => ?_, hΦi, hΦs⟩
    conv_rhs => rw [← Φ.apply_symm_apply z]
    exact (hΦ _).symm

variable {κ : Q → W} {ι : X → V}

/-- A member of a family keeps the parameter. -/
theorem fst_apply (Φ : families κ ι) (z : Q × X) : (Φ.1 z).1 = z.1 :=
  Φ.2.1 z

/-- A member of a family is given by its second component. -/
theorem mk_snd_apply (Φ : families κ ι) (q : Q) (x : X) : (q, (Φ.1 (q, x)).2) = Φ.1 (q, x) :=
  Prod.ext (fst_apply Φ (q, x)).symm rfl

/-- The inverse of a member of a family is given by its second component. -/
theorem mk_snd_symm_apply (Φ : families κ ι) (q : Q) (x : X) :
    (q, (Φ.1.symm (q, x)).2) = Φ.1.symm (q, x) :=
  mk_snd_apply Φ⁻¹ q x

/-- **Change of parameter by a function of the moving point.**  Let `Φ` be a family over `Q`, let
`ρ` be a piecewise linear path `s ↦ ρ (s, q)` in `Q` that depends on `q`, and let `t` be a
piecewise linear function on `X`.  If `N` is large, then for every constant `c` the maps
`x ↦ Φ (ρ ((c + t x) / N, q), x)` form again a family of homeomorphisms over `Q`. -/
theorem exists_reparametrization (Φ : families κ ι) {ρ : ℝ × Q → Q} (hρ : Continuous ρ)
    (hρs : IsSelection (Prod.map (id : ℝ → ℝ) κ) fun p => κ (ρ p)) {t : X → ℝ}
    (ht : Continuous t) (hts : IsSelection ι t) :
    ∃ L : ℝ, ∀ N : ℝ, L < N → ∀ c : ℝ, ∃ Ψ : families κ ι, ∀ q x,
      Ψ.1 (q, x) = (q, (Φ.1 (ρ ((c + t x) / N, q), x)).2) := by
  classical
  have hfst : IsSelection (Prod.map κ ι) fun z : Q × X => κ z.1 :=
    isSelection_affine (Prod.map κ ι) (LinearMap.fst ℝ W V).toAffineMap
  have hsnd : IsSelection (Prod.map κ ι) fun z : Q × X => ι z.2 :=
    isSelection_affine (Prod.map κ ι) (LinearMap.snd ℝ W V).toAffineMap
  have key : ∀ Ξ : families κ ι, IsSelection (Prod.map (id : ℝ → ℝ) (Prod.map κ ι))
      fun p : ℝ × Q × X => ι (Ξ.1 (ρ (p.1, p.2.1), p.2.2)).2 := fun Ξ => by
    have h1 : IsSelection (Prod.map (id : ℝ → ℝ) (Prod.map κ ι)) fun p : ℝ × Q × X =>
        Prod.map (id : ℝ → ℝ) κ (p.1, p.2.1) :=
      isSelection_affine (Prod.map (id : ℝ → ℝ) (Prod.map κ ι))
        ((LinearMap.fst ℝ ℝ (W × V)).prod
          ((LinearMap.fst ℝ W V).comp (LinearMap.snd ℝ ℝ (W × V)))).toAffineMap
    have h2 : IsSelection (Prod.map (id : ℝ → ℝ) (Prod.map κ ι)) fun p : ℝ × Q × X => ι p.2.2 :=
      isSelection_affine (Prod.map (id : ℝ → ℝ) (Prod.map κ ι))
        ((LinearMap.snd ℝ W V).comp (LinearMap.snd ℝ ℝ (W × V))).toAffineMap
    exact Ξ.2.2.1.comp (f := fun p : ℝ × Q × X => (ρ (p.1, p.2.1), p.2.2))
      ((hρs.comp h1).prodMk h2)
  obtain ⟨A, hA⟩ := hts.comp (key Φ⁻¹)
  refine ⟨∑ a ∈ A, |a.linear (1, 0)|, fun N hN c => ?_⟩
  have hL : ∀ a ∈ A, |a.linear (1, 0)| ≤ ∑ a ∈ A, |a.linear (1, 0)| := fun a ha =>
    Finset.single_le_sum (f := fun a : ℝ × W × V →ᵃ[ℝ] ℝ => |a.linear (1, 0)|)
      (fun _ _ => abs_nonneg _) ha
  have hL0 : 0 ≤ ∑ a ∈ A, |a.linear (1, 0)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hN0 : 0 < N := hL0.trans_lt hN
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, (K : ℝ) = (∑ a ∈ A, |a.linear (1, 0)|) / N :=
    ⟨_, Real.coe_toNNReal _ (div_nonneg hL0 hN0.le)⟩
  obtain ⟨τ, hτ, hτs, hτf⟩ := exists_fixedPoint (Z := Q × X) (ι := Prod.map κ ι)
    (φ := fun p => (c + t (Φ.1.symm (ρ (p.1, p.2.1), p.2.2)).2) / N) (by fun_prop)
    (A := A.image fun a => N⁻¹ • (AffineMap.const ℝ _ c + a)) (fun p => by
      obtain ⟨a, ha, hpa⟩ := hA p
      refine ⟨_, Finset.mem_image_of_mem _ ha, ?_⟩
      have hpa' : t (Φ.1.symm (ρ (p.1, p.2.1), p.2.2)).2 = a (p.1, Prod.map κ ι p.2) := hpa
      simp [hpa', div_eq_inv_mul, mul_add])
    (K := K) (by rw [← NNReal.coe_lt_coe, hK]; exact (div_lt_one hN0).2 hN) (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      have h : |N⁻¹ * b.linear (1, 0)| ≤ (∑ a ∈ A, |a.linear (1, 0)|) / N := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hN0), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hL b hb) (inv_pos.2 hN0).le
      rw [hK]
      simpa using h)
  have hleft : ∀ q x, τ (q, (Φ.1 (ρ ((c + t x) / N, q), x)).2) = (c + t x) / N := fun q x => by
    refine ((hτf _ _).1 ?_).symm
    dsimp only
    rw [mk_snd_apply, Φ.1.symm_apply_apply]
  have hright : ∀ q y, (c + t (Φ.1.symm (ρ (τ (q, y), q), y)).2) / N = τ (q, y) := fun q y =>
    (hτf (τ (q, y)) (q, y)).2 rfl
  refine ⟨⟨⟨⟨fun z => (z.1, (Φ.1 (ρ ((c + t z.2) / N, z.1), z.2)).2),
    fun z => (z.1, (Φ.1.symm (ρ (τ z, z.1), z.2)).2), fun z => ?_, fun z => ?_⟩, by fun_prop,
    by fun_prop⟩, fun z => rfl, ?_, ?_⟩, fun q x => rfl⟩
  · refine Prod.ext rfl ?_
    dsimp only
    rw [hleft, mk_snd_apply, Φ.1.symm_apply_apply]
  · refine Prod.ext rfl ?_
    dsimp only
    rw [hright, mk_snd_symm_apply, Φ.1.apply_symm_apply]
  · have h : IsSelection (Prod.map κ ι) fun z : Q × X => (c + t z.2) / N := by
      refine ((hts.comp hsnd).affine_comp
        (N⁻¹ • (AffineMap.const ℝ ℝ c + AffineMap.id ℝ ℝ))).congr fun z => ?_
      simp [div_eq_inv_mul, mul_add]
    exact (key Φ).comp (f := fun z : Q × X => ((c + t z.2) / N, z.1, z.2))
      (h.prodMk (hfst.prodMk hsnd))
  · exact (key Φ⁻¹).comp (f := fun z : Q × X => (τ z, z.1, z.2))
      (hτs.prodMk (hfst.prodMk hsnd))

end PLFamily
