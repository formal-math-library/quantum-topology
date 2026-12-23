/-
A map that carries a link with an arc to the Hopf link gives a model connection.
-/
import Canon.Lemmas.FurtherProofs.SingularModel.PullDisc
import Canon.Lemmas.FurtherProofs.SingularModel.Submersion

/-!
# Model connections from maps to the Hopf link

A smooth map of the quaternions to `ℂ × ℂ` that carries a neighbourhood of a link with an arc to one
of the Hopf link with its arc, transversely, pulls the flat model of the Hopf link back to a model
connection of the link with the arc.

## Main definition

* `FurtherProofs.SingularModel.IsModelMap`: maps that carry a link with an arc to the Hopf link.

## Main results

* `FurtherProofs.SingularModel.IsModelMap.isSingularModel`: the pullback is a model connection if
  the map is the right one on the whole complement.
* `FurtherProofs.SingularModel.IsModelMap.exists_isSingularModel_eqOn`,
  `FurtherProofs.SingularModel.IsModelMap.exists_isSingularModel`: model connections.
-/

open scoped Quaternion ContDiff Topology Real Manifold
open Metric Filter SingularInstanton

noncomputable section

namespace FurtherProofs.SingularModel

variable {n : ℕ}

/-- Near the link and the arc of `Γ` the map `Ψ` carries them to the Hopf link with its arc, and at
their points it is a submersion transversely to them. -/
structure IsModelMap (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Ψ : ℍ[ℝ] → ℂ × ℂ) : Prop where
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ ∞ Ψ
  /-- The map has no zero on the link and the arc. -/
  ne_zero : ∀ x ∈ Γ.singularSet, Ψ x ≠ 0
  /-- Near the link and the arc the points of the complement are mapped to the domain. -/
  eventually_mem : ∀ x ∈ Γ.singularSet, ∀ᶠ y in 𝓝 x, y ∈ Γ.complement → Ψ y ∈ twoCone
  /-- On the link one of the two numbers vanishes, in the simplest way. -/
  link : ∀ i t, ∃ T : ℂ × ℂ →L[ℝ] ℂ,
    (T = ContinuousLinearMap.snd ℝ ℂ ℂ ∨ T = ContinuousLinearMap.fst ℝ ℂ ℂ) ∧
      T (Ψ (toQuaternion (Γ.link i t))) = 0 ∧
      ∀ v, inner ℝ (toQuaternion (Γ.link i t)) v = 0 →
        T (fderiv ℝ Ψ (toQuaternion (Γ.link i t)) v) = 0 →
        ∃ l : ℝ, v = l • toQuaternion (deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) t)
  /-- On the arc both numbers are positive, and their imaginary parts vanish in the simplest way. -/
  arc : ∀ s ∈ Set.Ioo (0 : ℝ) 1, (0 < (Ψ (toQuaternion (Γ.arcCoe s))).1.re ∧
      0 < (Ψ (toQuaternion (Γ.arcCoe s))).2.re) ∧ imPair (Ψ (toQuaternion (Γ.arcCoe s))) = 0 ∧
      ∀ v, inner ℝ (toQuaternion (Γ.arcCoe s)) v = 0 →
        imPair (fderiv ℝ Ψ (toQuaternion (Γ.arcCoe s)) v) = 0 →
        ∃ l : ℝ, v = l • toQuaternion (deriv Γ.arcCoe s)

/-- The link and the arc form a compact set. -/
theorem isCompact_singularSet (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsCompact Γ.singularSet :=
  (isCompact_sphere (0 : ℍ[ℝ]) 1).of_isClosed_subset Γ.isClosed_singularSet fun x hx => by
    rcases hx with ⟨i, t, rfl⟩ | ⟨s, -, rfl⟩
    · exact mem_sphere_zero_iff_norm.2 ((norm_toQuaternion _).trans
        (mem_sphere_zero_iff_norm.1 (Γ.link i t).2))
    · exact mem_sphere_zero_iff_norm.2 ((norm_toQuaternion _).trans
        (mem_sphere_zero_iff_norm.1 (Γ.arcCoe_mem_sphere s)))

variable {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Ψ : ℍ[ℝ] → ℂ × ℂ}

/-- The pullback of the Hopf model, cut off where the map leaves the domain. -/
private theorem IsModelMap.isSingularModel_smul (h : IsModelMap Γ Ψ) {χ : ℍ[ℝ] → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (h0 : ∀ x ∈ Γ.complement, Ψ x ∈ twoCone ∨ ∀ᶠ y in 𝓝 x, χ y = 0)
    (h1 : ∀ x ∈ Γ.singularSet, ∀ᶠ y in 𝓝 x, χ y = 1) :
    IsSingularModel Γ fun a x => χ x • pullModel Ψ a x := by
  set U : Set ℍ[ℝ] := {x | ∀ᶠ y in 𝓝 x, y ∈ Γ.complement → Ψ y ∈ twoCone} with hUdef
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun x hx => eventually_eventually_nhds.2 hx
  have hUm {x : ℍ[ℝ]} (hx : x ∈ U) (hx' : x ∈ Γ.complement) : Ψ x ∈ twoCone :=
    Eventually.self_of_nhds hx hx'
  set A : Form := fun a x => χ x • pullModel Ψ a x with hA
  have hsm {x : ℍ[ℝ]} (hx : x ∈ Γ.complement) (a : Fin 3) : ContDiffAt ℝ ∞ (A a) x := by
    obtain hb | hb := h0 x hx
    · exact hχ.contDiffAt.smul (contDiffAt_pullModel h.contDiff hb a)
    · refine (contDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [hb] with y hy
      simp [hA, hy]
  obtain ⟨ε, hε, hsub⟩ : ∃ ε > 0, thickening ε Γ.singularSet ⊆ interior {x | χ x = 1} ∩ U :=
    (isCompact_singularSet Γ).exists_thickening_subset_open (isOpen_interior.inter hU) fun x hx =>
      ⟨mem_interior_iff_mem_nhds.2 (h1 x hx), h.eventually_mem x hx⟩
  refine ⟨fun a y hy => ?_, fun a x _ => by simp [hA, re_pullModel], ε, hε, fun a x hx => ?_,
    fun δ hδ hball => ?_⟩
  · have hy0 : y ≠ 0 := fun h => by simp [h, ArcLink.complement] at hy
    have hn : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) y :=
      ((contDiffAt_norm ℝ hy0).inv (norm_ne_zero_iff.2 hy0)).smul contDiffAt_id
    exact (ContDiffAt.comp (g := A a) (f := fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) y
      (hsm (x := ‖y‖⁻¹ • y) hy a) hn).contDiffWithinAt
  · have he (b) : A b =ᶠ[𝓝 x] pullModel Ψ b := by
      filter_upwards [mem_interior_iff_mem_nhds.1 (hsub hx.2).1] with y (hy : χ y = 1)
      simp [hA, hy]
    rw [← curvatureForm_pullModel h.contDiff (hUm (hsub hx.2).2 hx.1) a]
    simp only [curvatureForm, frameDeriv_congr_of_eventuallyEq _ (he _), (he _).self_of_nhds]
  have hδ1 (y) (hy : ‖y‖ ≤ 1) : ‖δ y‖ = 1 := (hball y (mem_closedBall_zero_iff.2 hy)).1
  have hhol : holonomyAround A (fun τ => δ !₂[Real.cos τ, Real.sin τ]) =
      holonomyAround (pullModel Ψ) fun τ => δ !₂[Real.cos τ, Real.sin τ] :=
    holonomyAround_eq_of_alongCurve fun τ => alongCurve_congr fun a => by
      have h2 : χ (δ !₂[Real.cos τ, Real.sin τ]) = 1 := interior_subset (s := {x | χ x = 1})
        (hsub (hball _ (mem_closedBall_zero_iff.2 (norm_circlePoint τ).le)).2.1).1
      simp only [hA, h2, one_smul]
  have hd (h0 : δ 0 ∈ Γ.singularSet) : IsPullDisc Ψ δ :=
    ⟨hδ, hδ1, h.ne_zero _ h0, fun y hy hy0 => by
      obtain ⟨h2, h3, h4⟩ := hball y (mem_closedBall_zero_iff.2 hy)
      exact hUm (hsub h3).2 ⟨h2, h4 hy0⟩⟩
  have horth := inner_fderiv_eq_zero (hδ.differentiable (by simp) 0)
    (Filter.eventually_of_mem (closedBall_mem_nhds 0 one_pos) fun z hz =>
      hδ1 z (mem_closedBall_zero_iff.1 hz))
  rw [hhol]
  refine ⟨fun i t h2 hind => ?_, fun s hs h2 hind => ?_⟩
  · obtain ⟨T, hT, hT0, hT1⟩ := h.link i t
    rw [← h2] at hT0 hT1
    refine (hd (h2 ▸ Or.inl ⟨i, t, rfl⟩)).re_holonomyAround_eq_zero h.contDiff hT hT0 fun y hy => ?_
    obtain ⟨l, hl⟩ := hT1 _ (horth y) hy
    exact eq_zero_of_linearIndependent hind hl
  · obtain ⟨hre, him, hT1⟩ := h.arc s hs
    rw [← h2] at hre him hT1
    refine (hd (h2 ▸ Or.inr ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩)).holonomyAround_eq_neg_one h.contDiff hre
      him fun y hy => ?_
    obtain ⟨l, hl⟩ := hT1 _ (horth y) hy
    exact eq_zero_of_linearIndependent hind hl

/-- **A model connection**: the pullback of the Hopf model along a map that carries the whole
complement of the link and the arc to the domain. -/
theorem IsModelMap.isSingularModel (h : IsModelMap Γ Ψ) (hΨ : ∀ x ∈ Γ.complement, Ψ x ∈ twoCone) :
    IsSingularModel Γ (pullModel Ψ) := by
  have h1 := h.isSingularModel_smul (χ := fun _ => 1) contDiff_const (fun x hx => .inl (hΨ x hx))
    fun x _ => .of_forall fun y => rfl
  simpa only [one_smul] using h1

/-- **A model connection**: the pullback of the Hopf model, cut off near the link, the arc and a
closed set near which the map carries the complement to the domain. -/
theorem IsModelMap.exists_isSingularModel_eqOn (h : IsModelMap Γ Ψ) {K : Set ℍ[ℝ]}
    (hK : IsClosed K) (hKΨ : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ Γ.complement → Ψ y ∈ twoCone) :
    ∃ A, IsSingularModel Γ A ∧ ∀ a, Set.EqOn (A a) (pullModel Ψ a) K := by
  set U : Set ℍ[ℝ] := {x | ∀ᶠ y in 𝓝 x, y ∈ Γ.complement → Ψ y ∈ twoCone}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun x hx => eventually_eventually_nhds.2 hx
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℍ[ℝ])
    (n := (⊤ : ℕ∞)) hU.isClosed_compl (Γ.isClosed_singularSet.union hK)
    (Set.disjoint_left.2 fun x hx hx' => hx (hx'.elim (h.eventually_mem x) (hKΨ x)))
  have h2 := eventually_nhdsSet_iff_forall.1 h1
  refine ⟨_, h.isSingularModel_smul χ.contMDiff.contDiff (fun x hx => ?_) fun x hx =>
    h2 x (.inl hx), fun a x hx => by simp [(h2 x (.inr hx)).self_of_nhds]⟩
  by_cases hb : x ∈ U
  · exact .inl (Eventually.self_of_nhds hb hx)
  · exact .inr (eventually_nhdsSet_iff_forall.1 h0 x hb)

/-- **A model connection**: the pullback of the Hopf model, cut off near the link and the arc. -/
theorem IsModelMap.exists_isSingularModel (h : IsModelMap Γ Ψ) : ∃ A, IsSingularModel Γ A :=
  (h.exists_isSingularModel_eqOn isClosed_empty fun _ hx => hx.elim).imp fun _ hA => hA.1

end FurtherProofs.SingularModel
