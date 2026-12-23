/-
Families of functions over a chart of a quotient of the upper half-plane.
-/
import Canon.Lemmas.FurtherProofs.UnitaryBundles.BoundedPoles

/-!
# Families of functions over a chart

A group acts on the families of functions on the upper half-plane that depend on a representation.
Those that do not change are the functions of the representation and of the point of the chart.

## Main definitions

* `UnitaryBundles.baseFamilies`: the functions of the representation and of the point as families.
* `UnitaryBundles.moveFamilies`: the action of the group.

## Main results

* `UnitaryBundles.injective_baseFamilies`, `UnitaryBundles.exists_baseFamilies_eq`: the invariants.
-/

noncomputable section

open Filter Topology TensorProduct UpperHalfPlane LowDimensionalTopology.TwistedHodge
open HopfAlgebra (AffineTorsor)
open scoped ContDiff MatrixGroups

namespace UnitaryBundles

section Smooth

variable {X X' V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {c : X → V} {c' : X' → V'} {x' : X'} {f : X → ℂ}

/-- Smooth functions after a map that is smooth in the coordinates. -/
theorem IsSmoothIn.comp {π : X' → X} {r : V' → V} (hr : ContDiffAt ℝ ∞ r (c' x'))
    (h : ∀ᶠ x in comap c' (𝓝 (c' x')), r (c' x) = c (π x)) (hf : IsSmoothIn c (π x') f) :
    IsSmoothIn c' x' (f ∘ π) := by
  obtain ⟨F, hF, e⟩ := hf
  rw [eventually_comap] at h e
  have hx := h.self_of_nhds x' rfl
  refine ⟨F ∘ r, ContDiffAt.comp (c' x') (hx ▸ hF) hr, eventually_comap.2 ?_⟩
  have hr' := hr.continuousAt.tendsto
  rw [hx] at hr'
  filter_upwards [hr' e, h] with v hv hv' x hx
  exact (hv _ (by rw [← hv' x hx, hx])).trans (congrArg F (hv' x hx).symm)

end Smooth

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {K : Type} [Group K] (ι : K →* WithConv (A →ₐ[ℂ] ℂ)) (ρ₀ : Γ →* K) (D : Set ℍ)

/-- The functions of the representation as families of constants. -/
def constantFamilies : smoothAt ι ρ₀ →ₐ[ℂ] smoothFamilies ι ρ₀ D where
  toFun f := ⟨fun p => f.1 p.1, fun z => by
    obtain ⟨s, hs⟩ := f.2
    exact ⟨s, hs.comp (x' := (ρ₀, z)) (c' := pointCoefficients ι D s) (π := Prod.fst)
      contDiffAt_fst (.of_forall fun _ => rfl)⟩, 0, fun ρ => hasPoles_const (f.1 ρ)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable {D} {E : Type} [CommRing E] [Algebra ℂ E] {v : {z // z ∉ D} → E →ₐ[ℂ] ℂ}

/-- The functions on a chart as constant families. -/
def chartFamilies (h : IsChart j D v) : E →ₐ[ℂ] smoothFamilies ι ρ₀ D where
  toFun e := ⟨fun p => v p.2 e, by
    obtain ⟨n, hn⟩ := h.exists_hasPoles e
    obtain ⟨f, hf, ha, hm⟩ := id hn
    exact ⟨fun z => ⟨∅, f ∘ Prod.snd, ContDiffAt.comp (pointCoefficients ι D ∅ (ρ₀, z))
      ((ha z z.2).contDiffAt.restrict_scalars ℝ) contDiffAt_snd, .of_forall fun p => hf p.2⟩,
      n, fun _ => hn⟩⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  commutes' c := Subtype.ext (funext fun p => (v p.2).commutes c)

/-- The functions of the representation and of the point of the chart. -/
def baseFamilies (h : IsChart j D v) : smoothAt ι ρ₀ ⊗[ℂ] E →ₐ[ℂ] smoothFamilies ι ρ₀ D :=
  Algebra.TensorProduct.lift (constantFamilies ι ρ₀ D) (chartFamilies ι ρ₀ h) fun _ _ => .all _ _

/-- Moebius transformations are analytic. -/
theorem analyticAt_moebius (a : SL(2, ℝ)) (z : ℍ) : AnalyticAt ℂ (moebius a) z :=
  (differentiableOn_halfPlane_moebius a).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

/-- The group keeps the points over a chart. -/
theorem IsChart.smul_notMem (h : IsChart j D v) (γ : Γ) (z : {z // z ∉ D}) : j γ • z.1 ∉ D :=
  mt (h.smul_mem_iff γ z).1 z.2

/-- Translates of functions with poles. -/
theorem IsChart.hasPoles_comp_smul (h : IsChart j D v) (γ : Γ) {n : ℕ} {u : {z // z ∉ D} → ℂ}
    (hu : HasPoles n u) : HasPoles n fun z => u ⟨j γ • z.1, h.smul_notMem γ z⟩ := by
  obtain ⟨f, hf, ha, hm⟩ := hu
  refine ⟨f ∘ moebius (j γ), fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [Function.comp_apply, moebius_coe]
    exact hf ⟨_, h.smul_notMem γ z⟩
  · exact AnalyticAt.comp_of_eq (ha _ (h.smul_notMem γ ⟨z, hz⟩)) (analyticAt_moebius _ z)
      (moebius_coe _ _)
  · have hd : deriv (moebius (j γ)) z ≠ 0 := by
      rw [(hasDerivAt_moebius (j γ) z.im_pos).deriv]
      exact inv_ne_zero (pow_ne_zero _ (denom_moebius_ne_zero (j γ) z.im_pos))
    have h2 := hm _ ((h.smul_mem_iff γ z).2 hz)
    rw [← moebius_coe] at h2
    rw [meromorphicOrderAt_comp_of_deriv_ne_zero (analyticAt_moebius _ z) hd]
    exact ⟨(meromorphicAt_comp_iff_of_deriv_ne_zero (analyticAt_moebius _ z) hd).2 h2.1, h2.2⟩

/-- The families translated by the group. -/
def moveFamilies (h : IsChart j D v) (γ : Γ) :
    smoothFamilies ι ρ₀ D →ₐ[ℂ] smoothFamilies ι ρ₀ D where
  toFun F := ⟨fun p => F.1 (p.1, ⟨j γ • p.2.1, h.smul_notMem γ p.2⟩), fun z => by
    obtain ⟨s, hs⟩ := F.2.1 ⟨j γ • z.1, h.smul_notMem γ z⟩
    have hz : ContDiffAt ℝ ∞ (moebius (j γ)) z.1 :=
      (analyticAt_moebius _ z.1).contDiffAt.restrict_scalars ℝ
    let π (p : (Γ →* K) × {z // z ∉ D}) : (Γ →* K) × {z // z ∉ D} :=
      (p.1, ⟨j γ • p.2.1, h.smul_notMem γ p.2⟩)
    exact ⟨s, IsSmoothIn.comp (c := pointCoefficients ι D s) (x' := (ρ₀, z)) (π := π)
      (r := Prod.map id (moebius (j γ))) (contDiffAt_id.prodMap hz)
      (.of_forall fun p => congrArg (Prod.mk _) (moebius_coe (j γ) p.2.1)) hs⟩, by
    obtain ⟨n, hn⟩ := F.2.2
    exact ⟨n, fun ρ => h.hasPoles_comp_smul γ (hn ρ)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The values of the functions of the representation and of the point. -/
theorem baseFamilies_tmul (h : IsChart j D v) (f : smoothAt ι ρ₀) (e : E) (p) :
    (baseFamilies ι ρ₀ h (f ⊗ₜ e)).1 p = f.1 p.1 * v p.2 e := by
  rw [baseFamilies, Algebra.TensorProduct.lift_tmul]
  rfl

/-- The functions of the representation and of the point do not change under the group. -/
theorem moveFamilies_baseFamilies (h : IsChart j D v) (γ : Γ) (b : smoothAt ι ρ₀ ⊗[ℂ] E) :
    moveFamilies ι ρ₀ h γ (baseFamilies ι ρ₀ h b) = baseFamilies ι ρ₀ h b := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul f e =>
    refine Subtype.ext (funext fun p => ?_)
    rw [baseFamilies_tmul, ← h.apply_smul γ p.2 ⟨_, h.smul_notMem γ p.2⟩ rfl]
    exact baseFamilies_tmul ι ρ₀ h f e _

/-- The values of a family at a point, as functions of the representation. -/
def restrictPoint (z : {z // z ∉ D}) (F : smoothFamilies ι ρ₀ D) : smoothAt ι ρ₀ :=
  ⟨fun ρ => F.1 (ρ, z), by
    obtain ⟨s, hs⟩ := F.2.1 z
    exact ⟨s, IsSmoothIn.comp (c := pointCoefficients ι D s) (x' := ρ₀) (c' := coefficients ι s)
      (π := fun ρ => (ρ, z)) (r := fun w => (w, z.1)) (contDiffAt_id.prodMk contDiffAt_const)
      (.of_forall fun _ => rfl) hs⟩⟩

/-- The values of the functions of the representation and of the point. -/
theorem familyEval_baseFamilies (h : IsChart j D v) (ρ : Γ →* K) (z : {z // z ∉ D})
    (b : smoothAt ι ρ₀ ⊗[ℂ] E) : familyEval ι ρ₀ D ρ z (baseFamilies ι ρ₀ h b) =
      Algebra.TensorProduct.lift (evalAt ι ρ₀ ρ) (v z) (fun _ _ => .all _ _) b := by
  refine DFunLike.congr_fun (f := (familyEval ι ρ₀ D ρ z).comp (baseFamilies ι ρ₀ h))
    (Algebra.TensorProduct.ext' fun f e => ?_) b
  rw [Algebra.TensorProduct.lift_tmul]
  exact baseFamilies_tmul ι ρ₀ h f e (ρ, z)

/-- The functions of the representation and of the point are determined by their values. -/
theorem injective_baseFamilies (h : IsChart j D v) : Function.Injective (baseFamilies ι ρ₀ h) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
  let e := Module.Basis.ofVectorSpace ℂ E
  obtain ⟨c, rfl⟩ :=
    (TensorProduct.equivFinsuppOfBasisRight (M := smoothAt ι ρ₀) e).symm.surjective b
  have hc (ρ : Γ →* K) : c.mapRange (evalAt ι ρ₀ ρ) (map_zero _) = 0 := by
    refine e.repr.symm.injective (h.eq_of_forall fun z => ?_)
    have h1 := familyEval_baseFamilies ι ρ₀ h ρ z (c.sum fun i f => f ⊗ₜ e i)
    rw [← TensorProduct.equivFinsuppOfBasisRight_symm_apply, hb, map_zero,
      TensorProduct.equivFinsuppOfBasisRight_symm_apply, map_finsuppSum] at h1
    rw [map_zero, map_zero, h1, e.repr_symm_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index fun i => zero_smul ℂ (e i), map_finsuppSum]
    exact Finsupp.sum_congr fun i _ => by simp
  have hc0 : c = 0 := Finsupp.ext fun i => Subtype.ext (funext fun ρ => DFunLike.congr_fun (hc ρ) i)
  rw [hc0, map_zero]

/-- **The families that do not change under the group** are the functions of the representation and
of the point. -/
theorem exists_baseFamilies_eq (hj : IsProperCocompact j) (h : IsChart j D v)
    {F : smoothFamilies ι ρ₀ D} (hF : ∀ γ, moveFamilies ι ρ₀ h γ F = F) :
    ∃ b, baseFamilies ι ρ₀ h b = F := by
  obtain ⟨n, hn⟩ := F.2.2
  obtain ⟨r, e, c, hc⟩ := h.exists_eq_sum hj n
  refine ⟨∑ i, (c i).sum (fun z t => t • restrictPoint ι ρ₀ z F) ⊗ₜ e i,
    Subtype.ext (funext fun p => ?_)⟩
  obtain ⟨a, ha, -⟩ := h.existsUnique n _ (hn p.1) fun γ z z' hz => by
    have h1 := congrFun (congrArg Subtype.val (hF γ)) (p.1, z)
    obtain ⟨z', hz'⟩ := z'
    subst hz
    exact h1
  have h1 := hc a (by simpa only [ha] using hn p.1)
  simp only [ha] at h1
  refine (familyEval_baseFamilies ι ρ₀ h p.1 p.2 _).trans (Eq.trans ?_ (ha p.2))
  rw [h1, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.TensorProduct.lift_tmul, map_smul, smul_eq_mul, map_finsuppSum]
  rfl

end UnitaryBundles
