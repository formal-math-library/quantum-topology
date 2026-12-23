/-
Links whose components turn monotonically about the axis of the thickened annulus.
-/
import Canon.Lemmas.Diagram.ClosedBraid.TurningCurve
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Khovanov.AnnularBraidInvariance
import Mathlib.Algebra.Field.ZMod
import Mathlib.Topology.Compactness.Compact

/-!
# Links turning monotonically about the axis

Let every component of an annular link turn monotonically about the axis, in either direction, and
let every half-plane at the axis meet the link in `n` points.  A small shear makes the vertical
projection regular and keeps both properties, so the projection is, with the clockwise components
reversed, a closed `n`-braid diagram, and the homology in annular degree `n` of every diagram of
the link is of dimension one.

## Main results

* `Knot.Link.IsAnnular.exists_closedBraidProjection`: the projection after a small shear.
* `KhovanovB.finrank_skhWeightPiece_eq_one_of_annularIsotopic`: rank one for every diagram of a
  link annularly isotopic to such a link.
-/

open Set Filter Topology

open scoped Manifold ContDiff RealInnerProductSpace

namespace Knot.Link

open Diagram

variable {m n : ℕ} {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- The velocity of the vertical projection of a sheared component. -/
theorem deriv_vertProj_shear (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (w : EuclideanSpace ℝ (Fin 3)) (i : Fin m) (t : ℝ) :
    deriv (fun s => vertProj (RegularProjection.shear w 1 (L i s))) t =
      vertProj (RegularProjection.shear w 1 (deriv (L i) t)) := by
  have hd : DifferentiableAt ℝ (L i) t := (L.contDiff i).differentiable (by simp) t
  exact (deriv_vertProj_comp (γ := fun s => RegularProjection.shear w 1 (L i s))
    ((RegularProjection.shear w 1).differentiableAt.comp t hd)).trans
    (congrArg vertProj (RegularProjection.deriv_shear_comp w 1 hd))

/-- The determinant of two continuously varying plane vectors varies continuously. -/
theorem continuous_planeDet_pair {X : Type*} [TopologicalSpace X]
    {f g : X → EuclideanSpace ℝ (Fin 2)} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => planeDet (f x) (g x) := by
  have hj : ∀ (j : Fin 2) {h : X → EuclideanSpace ℝ (Fin 2)}, Continuous h →
      Continuous fun x => h x j := fun j h hh => (EuclideanSpace.proj j).continuous.comp hh
  exact ((hj 0 hf).mul (hj 1 hg)).sub ((hj 1 hf).mul (hj 0 hg))

/-- The shear and the projection of a continuous curve vary continuously with the vector. -/
theorem continuous_vertProj_shear {g : ℝ → EuclideanSpace ℝ (Fin 3)} (hg : Continuous g) :
    Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      vertProj (RegularProjection.shear p.1 1 (g p.2)) := by
  simp only [RegularProjection.shear_apply, one_smul, ← vertProjL_apply]
  exact vertProjL.continuous.comp ((hg.comp continuous_snd).sub
    (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp (hg.comp continuous_snd)).smul
      continuous_fst))

/-- For all sufficiently short vectors the sheared link still turns positively, at an acute angle
with the link itself. -/
theorem eventually_shear_turning
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hW : ∀ i t, 0 < planeDet (vertProj (L i t)) (vertProj (deriv (L i) t))) :
    ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), ∀ i t,
      0 < planeDet (vertProj (RegularProjection.shear w 1 (L i t)))
          (vertProj (RegularProjection.shear w 1 (deriv (L i) t))) ∧
        0 < ⟪vertProj (L i t), vertProj (RegularProjection.shear w 1 (L i t))⟫ := by
  rw [eventually_all]
  intro i
  have hp0 : Continuous (L i) := (L.contDiff i).continuous
  have hp1 : Continuous (deriv (L i)) :=
    (contDiff_infty_iff_deriv.1 (L.contDiff i)).2.continuous
  have hdet : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      planeDet (vertProj (RegularProjection.shear p.1 1 (L i p.2)))
        (vertProj (RegularProjection.shear p.1 1 (deriv (L i) p.2))) :=
    continuous_planeDet_pair (continuous_vertProj_shear hp0) (continuous_vertProj_shear hp1)
  have hproj : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => vertProj (L i p.2) :=
    vertProjL.continuous.comp (hp0.comp continuous_snd)
  have hinner : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      ⟪vertProj (L i p.2), vertProj (RegularProjection.shear p.1 1 (L i p.2))⟫ :=
    hproj.inner (continuous_vertProj_shear hp0)
  have hz : ∀ q, RegularProjection.shear (0 : EuclideanSpace ℝ (Fin 3)) 1 q = q := fun q => by
    simp [RegularProjection.shear_apply]
  have hnear : ∀ t₀ : ℝ, ∀ᶠ p : EuclideanSpace ℝ (Fin 3) × ℝ in 𝓝 (0, t₀),
      0 < planeDet (vertProj (RegularProjection.shear p.1 1 (L i p.2)))
          (vertProj (RegularProjection.shear p.1 1 (deriv (L i) p.2))) ∧
        0 < ⟪vertProj (L i p.2), vertProj (RegularProjection.shear p.1 1 (L i p.2))⟫ := by
    intro t₀
    refine (hdet.continuousAt.eventually (lt_mem_nhds ?_)).and
      (hinner.continuousAt.eventually (lt_mem_nhds ?_))
    · simp only [hz]
      exact hW i t₀
    · simp only [hz]
      refine real_inner_self_pos.2 fun h0 => (hW i t₀).ne' ?_
      simp [planeDet, h0]
  have hIcc := (isCompact_Icc (a := (0 : ℝ))
    (b := 2 * Real.pi)).eventually_forall_of_forall_eventually
    (P := fun w t => 0 < planeDet (vertProj (RegularProjection.shear w 1 (L i t)))
          (vertProj (RegularProjection.shear w 1 (deriv (L i) t))) ∧
        0 < ⟪vertProj (L i t), vertProj (RegularProjection.shear w 1 (L i t))⟫)
    fun t₀ _ => hnear t₀
  have hderiv : Function.Periodic (deriv (L i)) (2 * Real.pi) := fun s => by
    have h : (fun u => L i (u + 2 * Real.pi)) = L i := funext (L.periodic i)
    have h2 := deriv_comp_add_const (f := L i) (a := 2 * Real.pi) (x := s)
    rw [h] at h2
    exact h2.symm
  filter_upwards [hIcc] with w hw t
  set z := ⌊t / (2 * Real.pi)⌋
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (t / (2 * Real.pi))) Real.two_pi_pos.le
  have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / (2 * Real.pi))) Real.two_pi_pos
  rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h1 h2
  rw [← (L.periodic i).sub_int_mul_eq (x := t) z, ← hderiv.sub_int_mul_eq (x := t) z]
  exact hw _ ⟨by linarith, by linarith⟩

/-- **A monotonically turning annular link has, after a small shear, a projection that is a closed
braid diagram** up to the directions of its components, with as many strands as the points in
which the half-plane of angle `0` meets the link. -/
theorem IsAnnular.exists_closedBraidProjection (hK : K.IsAnnular)
    (hturn : ∀ j t, planeDet (vertProj (K j t)) (deriv (fun s => vertProj (K j s)) t) ≠ 0)
    (hcount : {q | q ∈ K.carrier ∧
      ∃ r > 0, vertProj q = AnnularPD.rayPoint 0 r}.encard = n) :
    ∃ (K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (P : PlaneDiagram m) (ε : Fin m → Bool),
      K.AnnularIsotopic K' ∧ P.IsProjectionOf K' ∧ (P.reorient ε).IsClosedBraidDiagram 0 n := by
  classical
  -- the turning of each component has a constant sign
  have hcW : ∀ j, Continuous fun t =>
      planeDet (vertProj (K j t)) (deriv (fun s => vertProj (K j s)) t) := fun j => by
    have h0 : Continuous fun t => vertProj (K j t) :=
      vertProjL.continuous.comp (K.contDiff j).continuous
    have h1 : Continuous fun t => deriv (fun s => vertProj (K j s)) t :=
      (contDiff_infty_iff_deriv.1 (vertProjL.contDiff.comp (K.contDiff j))).2.continuous
    exact continuous_planeDet_pair h0 h1
  set ε : Fin m → Bool := fun j =>
    decide (planeDet (vertProj (K j 0)) (deriv (fun s => vertProj (K j s)) 0) < 0) with hε
  set K₀ := K.reorient ε with hK₀
  have hpos : ∀ j t, 0 < planeDet (vertProj (K₀ j t)) (vertProj (deriv (K₀ j) t)) := by
    intro j t
    rw [← deriv_vertProj_comp ((K₀.contDiff j).differentiable (by simp) t)]
    have hsame : ∀ u, 0 < planeDet (vertProj (K j 0)) (deriv (fun s => vertProj (K j s)) 0) ↔
        0 < planeDet (vertProj (K j u)) (deriv (fun s => vertProj (K j s)) u) := by
      intro u
      constructor <;> intro h <;> by_contra h'
      · obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := 0) (b := u) (hcW j).continuousOn
          (mem_uIcc.2 (Or.inr ⟨not_lt.1 h', h.le⟩))
        exact hturn j s hs
      · obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := 0) (b := u) (hcW j).continuousOn
          (mem_uIcc.2 (Or.inl ⟨not_lt.1 h', h.le⟩))
        exact hturn j s hs
    have hfun : (fun s => vertProj (K₀ j s)) =
        fun s => (fun r => vertProj (K j r)) (PlaneDiagram.flipParam (ε j) s) := rfl
    rw [hfun, PlaneDiagram.deriv_comp_flipParam (fun r => vertProj (K j r))]
    show 0 < planeDet (vertProj (K j (PlaneDiagram.flipParam (ε j) t))) _
    by_cases hneg : planeDet (vertProj (K j 0)) (deriv (fun s => vertProj (K j s)) 0) < 0
    · have hεj : ε j = true := decide_eq_true hneg
      have h := mt (hsame (PlaneDiagram.flipParam (ε j) t)).2 (not_lt.2 hneg.le)
      have h' := lt_of_le_of_ne (not_lt.1 h) (hturn j _)
      simp only [hεj, cond_true] at h' ⊢
      unfold planeDet at h' ⊢
      simp only [PiLp.smul_apply, smul_eq_mul]
      linarith
    · have hεj : ε j = false := decide_eq_false hneg
      have h := (hsame (PlaneDiagram.flipParam (ε j) t)).1
        (lt_of_le_of_ne (not_lt.1 hneg) (hturn j 0).symm)
      simpa [hεj] using h
  -- the shear
  obtain ⟨η, hη, hnear⟩ := Metric.eventually_nhds_iff.1 (K₀.eventually_shear_turning hpos)
  obtain ⟨w, K', hw, happ, hiso, -, h1, h2, h3⟩ := hK.exists_annularIsotopic_regular_near hη
  have hgood := hnear (show dist w 0 < η by rwa [dist_zero_right])
  set P := PlaneDiagram.ofLink K' h1 h2 h3
  have hPapp : ∀ j t, P.reorient ε j t =
      vertProj (RegularProjection.shear w 1 (K₀ j t)) := fun j t => by
    show vertProj (K' j (PlaneDiagram.flipParam (ε j) t)) = _
    rw [happ]
    rfl
  -- the angles of the link and of its shear
  have hsm : ∀ j, ContDiff ℝ ∞ fun t => vertProj (K₀ j t) := fun j =>
    vertProjL.contDiff.comp (K₀.contDiff j)
  have hper : ∀ j, Function.Periodic (fun t => vertProj (K₀ j t)) (2 * Real.pi) := fun j t =>
    congrArg vertProj (K₀.periodic j t)
  choose Θ d hd hΘc hΘ hstep hpol using fun j => exists_turning_angle (hsm j) (hper j) fun t => by
    rw [deriv_vertProj_comp ((K₀.contDiff j).differentiable (by simp) t)]
    exact hpos j t
  choose Θ' d' hd' hΘc' hΘ' hstep' hpol' using fun j =>
    exists_turning_angle ((P.reorient ε).contDiff j) ((P.reorient ε).periodic j) fun t => by
      rw [show (P.reorient ε j) = fun s => vertProj (RegularProjection.shear w 1 (K₀ j s)) from
        funext (hPapp j), K₀.deriv_vertProj_shear]
      exact (hgood j t).1
  have hdd : ∀ j, d j = d' j := fun j =>
    turns_eq_of_inner_pos (hΘc j) (hΘc' j) (hstep j) (hstep' j) (hpol j) (hpol' j) fun t => by
      rw [hPapp]
      exact (hgood j t).2
  -- the count
  have hn : ∑ j, d j = n := by
    have h := encard_rayPoints (f := fun j t => K₀ j t) (fun j => K₀.periodic j) hper hΘc hΘ
      hstep hpol 0 fun i j s t _ he => K₀.injective he
    rw [show {q | ∃ i t, K₀ i t = q ∧ ∃ r > 0, vertProj (K₀ i t) = AnnularPD.rayPoint 0 r} =
      {q | q ∈ K.carrier ∧ ∃ r > 0, vertProj q = AnnularPD.rayPoint 0 r} from ?_, hcount] at h
    · exact_mod_cast h.symm
    ext q
    simp only [mem_ofPred_eq, Link.carrier, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, t, rfl, hr⟩
      exact ⟨⟨i, PlaneDiagram.flipParam (ε i) t, rfl⟩, hr⟩
    · rintro ⟨⟨i, t, rfl⟩, hr⟩
      have he : K₀ i (PlaneDiagram.flipParam (ε i) t) = K i t :=
        congrArg (K i) (PlaneDiagram.flipParam_flipParam (ε i) t)
      exact ⟨i, _, he, by rw [he]; exact hr⟩
  refine ⟨K', P, ε, hiso, PlaneDiagram.isProjectionOf_ofLink K' h1 h2 h3, ?_⟩
  rw [← hn, Finset.sum_congr rfl fun j _ => hdd j]
  exact (P.reorient ε).isClosedBraidDiagram_of_turning hΘc' hΘ' hstep' hpol'

end Knot.Link

namespace KhovanovB

open Diagram Knot

/-- **Links that turn monotonically have rank one in the top annular degree.**  If `L` is
annularly isotopic to a link `K` whose components turn monotonically about the axis, each in
either direction, and the half-plane of angle `0` meets `K` in `n` points, then for every diagram
of `L` the homology in annular degree `n` has dimension one over the field with two elements. -/
theorem finrank_skhWeightPiece_eq_one_of_annularIsotopic {m n : ℕ}
    {L K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (h : L.AnnularIsotopic K)
    (hturn : ∀ j t, planeDet (vertProj (K j t)) (deriv (fun s => vertProj (K j s)) t) ≠ 0)
    (hcount : {q | q ∈ K.carrier ∧
      ∃ r > 0, vertProj q = AnnularPD.rayPoint 0 r}.encard = n)
    {A : AnnularPD} {o : A.toPD.Orientation} (hA : A.IsDiagramOf o L) :
    Module.finrank (ZMod 2) (skhWeightPiece (ZMod 2) A n) = 1 := by
  have hK : K.IsAnnular := by
    obtain ⟨σ, F, -, -, h1, hF⟩ := id h
    exact h1 ▸ hF 1
  obtain ⟨K', P, ε, hiso, hP, hD⟩ := hK.exists_closedBraidProjection hturn hcount
  exact finrank_skhWeightPiece_eq_one_of_closedBraidProjection (ZMod 2) (h.trans hiso) hP hD hA

end KhovanovB
