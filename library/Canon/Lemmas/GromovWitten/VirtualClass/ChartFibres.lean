/-
When the stable maps of two points in the charts of numbered graphs are isomorphic.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GraphSymmetry
import Canon.Lemmas.GromovWitten.VirtualClass.RootVelocity
import Canon.Lemmas.GromovWitten.VirtualClass.VertexModelLaws

/-!
# The fibres of the chart of a graph

The stable maps of two points in the charts of numbered graphs are isomorphic exactly when the
points differ by a renumbering and by roots of unity at the edges.

## Main results

* `GromovWitten.isRootIso_iff`: isomorphisms respect the roots if they respect their velocities.
* `GromovWitten.FixedMaps.IsChartMap.eq_of_equiv`, `GromovWitten.FixedMaps.IsChartMap.equiv_iff`
-/

open Function Set OnePoint Manifold StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {n n' : ℕ} {μ : Fin n → ℕ} {μ' : Fin n' → ℕ} {P : PolarMap μ} {P' : PolarMap μ'} {R : ℝ}
  {D : Fin n → ℂ → P.curve.carrier} {D' : Fin n' → ℂ → P'.curve.carrier} {σ : Fin n ≃ Fin n'}
  {ζ : Fin n → ℂ} {c : RiemannSurface.Biholomorph P.curve.carrier P'.curve.carrier}

/-- A composite of isomorphisms of polar maps is one. -/
theorem PolarMap.IsIso.trans {P Q S : PolarMap μ}
    {e : RiemannSurface.Biholomorph P.curve.carrier Q.curve.carrier}
    {e' : RiemannSurface.Biholomorph Q.curve.carrier S.curve.carrier} (h : P.IsIso Q e)
    (h' : Q.IsIso S e') : P.IsIso S (biholTrans e e') :=
  ⟨by
    rw [← h'.1, ← h.1, image_image]
    refine image_congr fun z _ => ?_
    rw [Sym2.map_map]
    rfl,
    fun i => (congrArg e'.toEquiv (h.2.1 i)).trans (h'.2.1 i), fun x => (h'.2.2 _).trans (h.2.2 x)⟩

/-- **An isomorphism of polar maps respects the roots** exactly when it respects the poles and the
velocities of the roots. -/
theorem isRootIso_iff (hR : 0 < R) (hD : P.IsRoots R D) (hD' : P'.IsRoots R D')
    (hμ : ∀ i, μ' (σ i) = μ i) (hζ : ∀ i, ζ i ^ μ i = 1) :
    IsRootIso P P' R D D' σ ζ c ↔ (P.relabel hμ).IsIso P' c ∧ ∀ i,
      curveDeriv c.toEquiv (P.curve.mark i) (curveDeriv (D i) 0 1) =
        ζ i * curveDeriv (D' (σ i)) 0 1 := by
  have h0 : ∀ i, (0 : ℂ) ∈ rootDisc (μ i) R := fun i => by
    rwa [mem_rootDisc, norm_zero, zero_pow (P.order_pos i).ne']
  have hc : ∀ i, curveDeriv c.toEquiv (P.curve.mark i) (curveDeriv (D i) 0 1) =
      curveDeriv (c.toEquiv ∘ D i) 0 1 := fun i => by
    rw [← hD.apply_zero]
    exact (curveDeriv_comp_at (c.mdifferentiable_toFun _) (hD.mdifferentiableAt_zero hR i) 1).symm
  constructor
  · refine fun h => ⟨⟨h.isMapIso.1, fun k => ?_, h.isMapIso.2⟩, fun i => ?_⟩
    · obtain ⟨i, rfl⟩ := σ.surjective k
      have h1 := h.apply_root i 0 (h0 i)
      rw [mul_zero, hD.apply_zero, hD'.apply_zero] at h1
      rw [← h1]
      exact congrArg (fun i => c.toEquiv (P.curve.mark i)) (σ.symm_apply_apply i)
    · rw [hc, ← curveDeriv_comp_mul (hD'.mdifferentiableAt_zero hR _)]
      have h1 : c.toEquiv ∘ D i =ᶠ[nhds 0] fun u => D' (σ i) (ζ i * u) := by
        filter_upwards [(isOpen_rootDisc (μ i) R).mem_nhds (h0 i)] with u hu
        exact h.apply_root i u hu
      exact DFunLike.congr_fun (h1.mfderiv_eq (I := 𝓘(ℂ)) (I' := 𝓘(ℂ))) (1 : ℂ)
  · rintro ⟨h, ht⟩
    refine ⟨⟨h.1, h.2.2⟩, fun i u hu => ?_⟩
    have h1 := (hD.relabel hμ).map h
    have h2 := hD'.mul (ζ := fun k => ζ (σ.symm k)) fun k => by
      obtain ⟨i, rfl⟩ := σ.surjective k
      rw [σ.symm_apply_apply, hμ, hζ]
    have h3 := h1.eqOn_of_curveDeriv_eq hR h2 (i := σ i) (by
      simp only [σ.symm_apply_apply]
      rw [curveDeriv_comp_mul (hD'.mdifferentiableAt_zero hR _), ← ht, hc]
      rfl)
    have h4 := h3 (hμ i ▸ hu)
    simp only [σ.symm_apply_apply] at h4
    exact h4

/-- **The polar maps of two vectors** are isomorphic, where the isomorphism turns the roots by the
numbers `ζ i`, exactly when new labels and root vectors carry the polar maps of one vector to those
of the other. -/
theorem VertexModel.IsComplete.exists_isRootIso_iff {g g' m m' r r' N N' : ℕ}
    {X : VertexModel g m N r μ} {X' : VertexModel g' m' N' r' μ'} (hX : X.IsComplete)
    (hX' : X'.IsComplete) (hg : g' = g) (hR : 0 < R) (hD : P.IsRoots R D) (hD' : P'.IsRoots R D')
    {x : X.bundle.Total} {x' : X'.bundle.Total} (hP : X.IsMap x P fun i => curveDeriv (D i) 0 1)
    (hP' : X'.IsMap x' P' fun i => curveDeriv (D' i) 0 1) (hμ : ∀ i, μ' (σ i) = μ i)
    (hζ : ∀ i, ζ i ^ μ i = 1) : (∃ c, IsRootIso P P' R D D' σ ζ c) ↔ ∀ {Q t}, X.IsMap x Q t →
      X'.IsMap x' (Q.relabel hμ) fun i => (ζ (σ.symm i))⁻¹ * t (σ.symm i) := by
  have hL : ∀ (L : ℂ →L[ℂ] ℂ) (z w : ℂ), L (z * w) = z * L w := fun L z w => by
    rw [← smul_eq_mul, _root_.map_smul, smul_eq_mul]
  have h0 : ∀ i, ζ i ≠ 0 := fun i h0 => by
    have := hζ i
    rw [h0, zero_pow (P.order_pos i).ne'] at this
    exact zero_ne_one this
  constructor
  · rintro ⟨c, hc⟩ Q u hQ
    obtain ⟨hc, hct⟩ := (isRootIso_iff hR hD hD' hμ hζ).1 hc
    obtain ⟨b, hb, hbt⟩ := (hX.eq_iff hQ hP).1 rfl
    obtain ⟨z, hz⟩ := hX'.exists_of_isStable (P := Q.relabel hμ)
      (t := fun i => (ζ (σ.symm i))⁻¹ * u (σ.symm i))
      (hg ▸ (PolarMap.isStable_relabel_iff _).2 (hX.isStable hQ)) fun k => by
      obtain ⟨i, rfl⟩ := σ.surjective k
      rw [PolarMap.isRootVector_relabel_iff, Equiv.symm_apply_apply, PolarMap.IsRootVector, mul_pow,
        inv_pow, hζ, inv_one, one_mul]
      exact hX.isRootVector hQ i
    have hb' : (Q.relabel hμ).IsIso (P.relabel hμ) b := (PolarMap.isIso_relabel_iff _).2 hb
    rwa [(hX'.eq_iff hz hP').2 ⟨biholTrans b c, hb'.trans hc, fun k => ?_⟩] at hz
    obtain ⟨i, rfl⟩ := σ.surjective k
    have h1 : (Q.relabel hμ).curve.mark (σ i) = Q.curve.mark i :=
      congrArg Q.curve.mark (σ.symm_apply_apply i)
    rw [h1, σ.symm_apply_apply, hL, inv_mul_eq_iff_eq_mul₀ (h0 i), ← hct, ← hbt, ← hb.2.1]
    exact curveDeriv_comp_at (c.mdifferentiable_toFun _) (b.mdifferentiable_toFun _) _
  · intro hc
    obtain ⟨c, hc, hct⟩ := (hX'.eq_iff (hc hP) hP').1 rfl
    refine ⟨c, (isRootIso_iff hR hD hD' hμ hζ).2 ⟨hc, fun i => ?_⟩⟩
    have h1 := hct (σ i)
    have h2 : (P.relabel hμ).curve.mark (σ i) = P.curve.mark i :=
      congrArg P.curve.mark (σ.symm_apply_apply i)
    rw [σ.symm_apply_apply, h2, hL, inv_mul_eq_iff_eq_mul₀ (h0 i)] at h1
    exact h1

namespace FixedMaps

variable {g d a b e : ℕ} {Γ Γ' : FixedGraph g d 0 a b e} {ζ : Fin e → ℂ}

theorem placeRoot_pow (hζ : ∀ k, ζ k ^ (Γ.degree k : ℕ) = 1) (v : Fin a ⊕ Fin b)
    (i : Fin (slots Γ ![] v).length) : placeRoot Γ ζ v i ^ placeDegree Γ v i = 1 := by
  rw [placeRoot, ← degree_slotEdge]
  cases v.isRight <;> simp [hζ]

theorem placeRoot_inv (v : Fin a ⊕ Fin b) (i : Fin (slots Γ ![] v).length) :
    placeRoot Γ (fun k => (ζ k)⁻¹) v i = (placeRoot Γ ζ v i)⁻¹ := by
  rw [placeRoot, placeRoot]
  cases v.isRight <;> simp

variable {hd : 0 < d} {y : GraphChart Γ hd}

/-- **A symmetry carries a point to another** exactly when it comes from isomorphisms of the polar
maps at the vertices that turn the roots. -/
theorem GraphChart.isCarried_inv_iff {y' : GraphChart Γ' hd} {R : ℝ} (hR : 1 < R)
    {P : ∀ v, PolarMap fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i}
    {P' : ∀ v, PolarMap fun i : Fin (slots Γ' ![] v).length => placeDegree Γ' v i}
    {D : ∀ v, Fin (slots Γ ![] v).length → ℂ → (P v).curve.carrier}
    {D' : ∀ v, Fin (slots Γ' ![] v).length → ℂ → (P' v).curve.carrier}
    (hD : ∀ v, (P v).IsRoots R (D v)) (hD' : ∀ v, (P' v).IsRoots R (D' v))
    (hP : ∀ v, (graphModel Γ hd v).IsMap (y.1 v) (P v) fun i => curveDeriv (D v i) 0 1)
    (hP' : ∀ v, (graphModel Γ' hd v).IsMap (y'.1 v) (P' v) fun i => curveDeriv (D' v i) 0 1)
    {ρ : Renumbering a b e} (hρ : IsRenumbering ρ Γ ![] Γ' ![])
    (hζ : ∀ k, ζ k ^ (Γ.degree k : ℕ) = 1) :
    GraphChart.IsCarried hρ y y' (fun k => (ζ k)⁻¹) ↔ ∀ v, ∃ c,
      IsRootIso (P v) (P' (ρ.vertex v)) R (D v) (D' (ρ.vertex v)) (hρ.place v)
        (placeRoot Γ ζ v) c := by
  refine forall_congr' fun v => Iff.trans ?_ ((isComplete_graphModel hd).exists_isRootIso_iff
    (isComplete_graphModel hd) (congrArg Fin.val (hρ.genus v)) (one_pos.trans hR) (hD v) (hD' _)
      (hP v) (hP' (ρ.vertex v)) (hρ.placeDegree_place v) (placeRoot_pow hζ v)).symm
  simp only [placeRoot_inv]

variable {f f' : StableMap g 0 d}

/-- The charts of graphs of different size have no stable maps in common. -/
theorem IsChartMap.eq_of_equiv {a' b' e' : ℕ} {Γ' : FixedGraph g d 0 a' b' e'}
    {y' : GraphChart Γ' hd} (hy : IsChartMap y f) (hy' : IsChartMap y' f') (hf : f ≈ f') :
    a = a' ∧ b = b' ∧ e = e' := by
  obtain ⟨P, t, R, D, j, hR, hP, hD, -, h⟩ := hy
  obtain ⟨P', t', R', D', j', hR', hP', hD', -, h'⟩ := hy'
  exact IsGraphGlued.eq_of_equiv (lt_min hR hR') (fun v => (hD v).mono (min_le_left R R'))
    (fun v => (hD' v).mono (min_le_right R R'))
    (fun v => (isComplete_graphModel hd).isStable (hP v))
    (fun v => (isComplete_graphModel hd).isStable (hP' v)) (IsGlued.mono (min_le_left R R') h)
    (IsGlued.mono (min_le_right R R') h') hf

/-- **The fibres of the chart of a graph.**  The stable maps of two points are isomorphic exactly
when a renumbering of the graph and roots of unity at its edges carry one point to the other. -/
theorem IsChartMap.equiv_iff {y' : GraphChart Γ' hd} (hy : IsChartMap y f)
    (hy' : IsChartMap y' f') : f ≈ f' ↔ ∃ (ρ : Renumbering a b e)
      (hρ : IsRenumbering ρ Γ ![] Γ' ![]) (ζ : Fin e → ℂ), (∀ k, ζ k ^ (Γ.degree k : ℕ) = 1) ∧
        GraphChart.IsCarried hρ y y' ζ := by
  obtain ⟨P, t, R, D, j, hR, hP, hD, ht, h⟩ := hy
  obtain ⟨P', t', R', D', j', hR', hP', hD', ht', h'⟩ := hy'
  have hS : 1 < min R R' := lt_min hR hR'
  have hE := fun v => (hD v).mono (min_le_left R R')
  have hE' := fun v => (hD' v).mono (min_le_right R R')
  rw [IsGraphGlued.equiv_iff hS hE hE' (fun v => (isComplete_graphModel hd).isStable (hP v))
    (fun v => (isComplete_graphModel hd).isStable (hP' v)) (IsGlued.mono (min_le_left R R') h)
    (IsGlued.mono (min_le_right R R') h')]
  obtain rfl : (fun v i => curveDeriv (D v i) 0 1) = t := funext₂ ht
  obtain rfl : (fun v i => curveDeriv (D' v i) 0 1) = t' := funext₂ ht'
  refine exists_congr fun ρ => exists_congr fun hρ => (Involutive.toPerm
    (fun (ζ : Fin e → ℂ) k => (ζ k)⁻¹) fun ζ => by simp).exists_congr fun ζ => ?_
  refine (and_congr_right fun hζ =>
    (GraphChart.isCarried_inv_iff hS hE hE' hP hP' hρ hζ).symm).trans
      (and_congr_left' (forall_congr' fun k => ?_))
  rw [← inv_eq_one, ← inv_pow]
  rfl

end FixedMaps

end GromovWitten
