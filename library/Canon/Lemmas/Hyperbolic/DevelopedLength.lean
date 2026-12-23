/-
The distance on the base of a covering defined by the lengths of developed paths.
-/
import Canon.Lemmas.Hyperbolic.Detour
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Lengths of developed paths

Let `π : E → X` be a map (a covering projection in the applications) and `dev : E → M` a map to a
space `M` with a distance. A path in `X` that lifts to a path `a` in `E` has the developed length
`eVariationOn (fun t => dev (a t)) univ`, and the infimum of these lengths over the lifts that
join the fibres of two points `x` and `y` of `X` is a distance function on `X`. This file proves
that it vanishes on the diagonal, is symmetric and, when the fibres of `π` are the orbits of a
group that `dev` intertwines with isometries of `M`, satisfies the triangle inequality; and it
computes it when `dev` is the identity of a space in which any two points are joined by a path
whose length is their distance.

## Main results

* `iInf_eVariationOn_lift_self`, `iInf_eVariationOn_lift_comm`, `iInf_eVariationOn_lift_triangle`:
  the infimum of the developed lengths is zero on the diagonal, symmetric and satisfies the
  triangle inequality.
* `iInf_eVariationOn_lift_eq_iInf_edist_smul`: for the orbit map of an isometric action on a
  space with shortest paths, it is the infimum of the distances between the orbits.
* `iInf_eVariationOn_lift_eq_iInf_path`: when `π` is the identity, it is the infimum over the
  paths from `x` to `y`.
* `iInf_eVariationOn_path_lt_top`: in a connected space developed into hyperbolic 3-space by a
  local homeomorphism, two points are joined by a path of finite developed length.
-/

open Set unitInterval
open scoped ENNReal

variable {E X M : Type*} [TopologicalSpace E] [PseudoEMetricSpace M]

/-- The total variation of a map does not change when the map is followed by an isometry. -/
theorem eVariationOn.comp_isometry {α N : Type*} [LinearOrder α] [PseudoEMetricSpace N]
    {g : M → N} (hg : Isometry g) (f : α → M) (s : Set α) :
    eVariationOn (fun t => g (f t)) s = eVariationOn f s := by
  simp only [eVariationOn, hg.edist_eq]

/-- The infimum of the developed lengths of the paths from a point to itself is zero. -/
theorem iInf_eVariationOn_lift_self {π : E → X} (hπ : Function.Surjective π) (dev : E → M)
    (x : X) :
    ⨅ (a : C(I, E)) (_ : π (a 0) = x) (_ : π (a 1) = x),
      eVariationOn (fun t => dev (a t)) univ = 0 := by
  obtain ⟨p, rfl⟩ := hπ x
  refine le_antisymm ?_ bot_le
  refine iInf_le_of_le (ContinuousMap.const I p) (iInf_le_of_le rfl (iInf_le_of_le rfl ?_))
  refine le_of_eq (eVariationOn.constant_on ?_)
  rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
  rfl

/-- Half of the symmetry of the infimum of the developed lengths: a path run backwards has the
same developed length. -/
theorem iInf_eVariationOn_lift_le_swap (π : E → X) (dev : E → M) (x y : X) :
    ⨅ (a : C(I, E)) (_ : π (a 0) = x) (_ : π (a 1) = y),
        eVariationOn (fun t => dev (a t)) univ ≤
      ⨅ (a : C(I, E)) (_ : π (a 0) = y) (_ : π (a 1) = x),
        eVariationOn (fun t => dev (a t)) univ := by
  refine le_iInf fun a => le_iInf fun h0 => le_iInf fun h1 => ?_
  refine iInf_le_of_le (a.comp ⟨σ, continuous_symm⟩) (iInf_le_of_le (by simpa using h1)
    (iInf_le_of_le (by simpa using h0) ?_))
  have h := eVariationOn.comp_eq_of_antitoneOn (fun t => dev (a t)) (t := univ) σ
    (strictAnti_symm.antitone.antitoneOn _)
  rw [image_univ, (symm_bijective).surjective.range_eq] at h
  exact le_of_eq h

/-- The infimum of the developed lengths of the paths between two points is symmetric. -/
theorem iInf_eVariationOn_lift_comm (π : E → X) (dev : E → M) (x y : X) :
    ⨅ (a : C(I, E)) (_ : π (a 0) = x) (_ : π (a 1) = y),
        eVariationOn (fun t => dev (a t)) univ =
      ⨅ (a : C(I, E)) (_ : π (a 0) = y) (_ : π (a 1) = x),
        eVariationOn (fun t => dev (a t)) univ :=
  le_antisymm (iInf_eVariationOn_lift_le_swap π dev x y) (iInf_eVariationOn_lift_le_swap π dev y x)

/-- The infimum of the developed lengths of the paths between two points satisfies the triangle
inequality, when the fibres of the projection `π` are the orbits of a group `Γ` acting on `E`
and the developing map intertwines each element of `Γ` with an isometry. -/
theorem iInf_eVariationOn_lift_triangle {Γ : Type*} [Group Γ] [MulAction Γ E]
    [ContinuousConstSMul Γ E] {π : E → X} (hπ : ∀ p q, π p = π q ↔ ∃ γ : Γ, γ • p = q)
    {dev : E → M} (hdev : Continuous dev)
    (hol : ∀ γ : Γ, ∃ g : M → M, Isometry g ∧ ∀ p, dev (γ • p) = g (dev p)) (x y z : X) :
    ⨅ (a : C(I, E)) (_ : π (a 0) = x) (_ : π (a 1) = z),
        eVariationOn (fun t => dev (a t)) univ ≤
      (⨅ (a : C(I, E)) (_ : π (a 0) = x) (_ : π (a 1) = y),
          eVariationOn (fun t => dev (a t)) univ) +
        ⨅ (a : C(I, E)) (_ : π (a 0) = y) (_ : π (a 1) = z),
          eVariationOn (fun t => dev (a t)) univ := by
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun b => le_iInf fun hb0 => le_iInf fun hb1 => le_iInf fun a => le_iInf fun ha0 =>
    le_iInf fun ha1 => ?_
  obtain ⟨γ, hγ⟩ := (hπ (a 1) (b 0)).1 (ha1.trans hb0.symm)
  obtain ⟨g, hg, hgdev⟩ := hol γ
  let a' : Path (γ • a 0) (b 0) :=
    ⟨⟨fun t => γ • a t, (continuous_const_smul γ).comp a.continuous⟩, rfl, hγ⟩
  let b' : Path (b 0) (b 1) := ⟨b, rfl, rfl⟩
  have hx : π ((a'.trans b' : C(I, E)) 0) = x := by
    rw [show (a'.trans b' : C(I, E)) 0 = γ • a 0 from (a'.trans b').source, ← ha0]
    exact ((hπ _ _).2 ⟨γ, rfl⟩).symm
  have hz : π ((a'.trans b' : C(I, E)) 1) = z := by
    rw [show (a'.trans b' : C(I, E)) 1 = b 1 from (a'.trans b').target, hb1]
  refine iInf_le_of_le (a'.trans b' : C(I, E)) (iInf_le_of_le hx (iInf_le_of_le hz ?_))
  have h1 : eVariationOn (fun t => dev ((a'.trans b' : C(I, E)) t)) univ ≤
      eVariationOn (a'.map hdev) univ + eVariationOn (b'.map hdev) univ := by
    have h := Path.eVariationOn_trans_le (a'.map hdev) (b'.map hdev)
    rwa [← Path.map_trans] at h
  have h2 : eVariationOn (a'.map hdev) univ = eVariationOn (fun t => dev (a t)) univ := by
    rw [← eVariationOn.comp_isometry hg (fun t => dev (a t)) univ]
    exact eVariationOn.congr fun t _ => hgdev (a t)
  rw [h2] at h1
  exact h1

/-- When the projection is the identity, the infimum of the developed lengths is taken over the
paths between the two points. -/
theorem iInf_eVariationOn_lift_eq_iInf_path (dev : E → M) (x y : E) :
    ⨅ (a : C(I, E)) (_ : a 0 = x) (_ : a 1 = y), eVariationOn (fun t => dev (a t)) univ =
      ⨅ c : Path x y, eVariationOn (fun t => dev (c t)) univ :=
  le_antisymm
    (le_iInf fun c => iInf_le_of_le (c : C(I, E)) (iInf_le_of_le c.source
      (iInf_le_of_le c.target le_rfl)))
    (le_iInf fun a => le_iInf fun h0 => le_iInf fun h1 =>
      iInf_le_of_le (⟨a, h0, h1⟩ : Path x y) le_rfl)

/-- Let a group `Γ` act by isometries on a space `M` in which any two points are joined by a path
whose length is at most their distance, and let `π` be a map whose fibres are the orbits. The
infimum of the lengths of the paths of `M` from the fibre of `π p` to the fibre of `π q` is the
infimum of the distances from `p` to the points of the orbit of `q`: the distance of the two
orbits. -/
theorem iInf_eVariationOn_lift_eq_iInf_edist_smul {M : Type*} [PseudoEMetricSpace M]
    {Γ : Type*} [Group Γ] [MulAction Γ M] [IsIsometricSMul Γ M] {π : M → X}
    (hπ : ∀ p q, π p = π q ↔ ∃ γ : Γ, γ • p = q)
    (hM : ∀ p q : M, ∃ c : Path p q, eVariationOn c univ ≤ edist p q) (p q : M) :
    ⨅ (a : C(I, M)) (_ : π (a 0) = π p) (_ : π (a 1) = π q),
        eVariationOn (fun t => a t) univ = ⨅ γ : Γ, edist p (γ • q) := by
  refine le_antisymm (le_iInf fun γ => ?_) (le_iInf fun a => le_iInf fun h0 => le_iInf fun h1 => ?_)
  · obtain ⟨c, hc⟩ := hM p (γ • q)
    refine iInf_le_of_le (c : C(I, M)) (iInf_le_of_le (congrArg π c.source)
      (iInf_le_of_le ?_ hc))
    exact (congrArg π c.target).trans ((hπ q (γ • q)).2 ⟨γ, rfl⟩).symm
  · obtain ⟨γ₀, hγ₀⟩ := (hπ _ _).1 h0
    obtain ⟨γ₁, hγ₁⟩ := (hπ _ _).1 h1
    refine (iInf_le _ (γ₀ * γ₁⁻¹)).trans ?_
    rw [← hγ₀, ← hγ₁, mul_smul, inv_smul_smul, edist_smul_left]
    exact eVariationOn.edist_le _ (mem_univ _) (mem_univ _)

/-- The infimum of the developed lengths of the paths of `E` between two points satisfies the
triangle inequality. -/
theorem iInf_eVariationOn_path_triangle {dev : E → M} (hdev : Continuous dev) (p q r : E) :
    ⨅ (a : C(I, E)) (_ : a 0 = p) (_ : a 1 = r), eVariationOn (fun t => dev (a t)) univ ≤
      (⨅ (a : C(I, E)) (_ : a 0 = p) (_ : a 1 = q), eVariationOn (fun t => dev (a t)) univ) +
        ⨅ (a : C(I, E)) (_ : a 0 = q) (_ : a 1 = r), eVariationOn (fun t => dev (a t)) univ := by
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun b => le_iInf fun hb0 => le_iInf fun hb1 => le_iInf fun a => le_iInf fun ha0 =>
    le_iInf fun ha1 => ?_
  let a' : Path p q := ⟨a, ha0, ha1⟩
  let b' : Path q r := ⟨b, hb0, hb1⟩
  refine iInf_le_of_le (a'.trans b' : C(I, E)) (iInf_le_of_le (a'.trans b').source
    (iInf_le_of_le (a'.trans b').target ?_))
  have h := Path.eVariationOn_trans_le (a'.map hdev) (b'.map hdev)
  rwa [← Path.map_trans] at h

section Finite

open Hyperbolic Topology

/-- In a connected space that a local homeomorphism develops into hyperbolic 3-space, any two
points are joined by a path whose developed image has finite length. -/
theorem iInf_eVariationOn_path_lt_top {E : Type*} [TopologicalSpace E] [ConnectedSpace E]
    {dev : E → UpperHalfSpace} (hdev : IsLocalHomeomorph dev) (p q : E) :
    ⨅ (a : C(I, E)) (_ : a 0 = p) (_ : a 1 = q), eVariationOn (fun t => dev (a t)) univ < ⊤ := by
  set D : E → E → ℝ≥0∞ := fun p q =>
    ⨅ (a : C(I, E)) (_ : a 0 = p) (_ : a 1 = q), eVariationOn (fun t => dev (a t)) univ with hD
  have htri : ∀ p q r, D p r ≤ D p q + D q r := iInf_eVariationOn_path_triangle hdev.continuous
  have hsymm : ∀ p q, D p q = D q p := iInf_eVariationOn_lift_comm id dev
  have hself : ∀ p, D p p = 0 := iInf_eVariationOn_lift_self Function.surjective_id dev
  -- near each point the developed distance is finite
  have hloc : ∀ q : E, ∃ W ∈ 𝓝 q, ∀ q' ∈ W, D q q' < ⊤ := by
    intro q
    obtain ⟨ε, hq, hε⟩ := hdev q
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ε.open_target (ε q) (ε.map_source hq)
    refine ⟨ε.source ∩ ε ⁻¹' Metric.ball (ε q) r,
      Filter.inter_mem (ε.open_source.mem_nhds hq)
        ((ε.continuousAt hq).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)), fun q' hq' => ?_⟩
    obtain ⟨-, -, c, -, hc⟩ := exists_path_eVariationOn_le (ε q) (ε q')
    have hlt : edist (ε q) (ε q') < ENNReal.ofReal r := by
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr, dist_comm]
      exact hq'.2
    have hmem : ∀ t, c t ∈ ε.target := fun t => by
      refine hball ?_
      have h1 := eVariationOn.edist_le c (mem_univ (0 : I)) (mem_univ t)
      rw [c.source] at h1
      have h2 : edist (ε q) (c t) < ENNReal.ofReal r := h1.trans_lt (hc.trans_lt hlt)
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at h2
      rw [Metric.mem_ball, dist_comm]
      exact h2
    let a : C(I, E) := ⟨fun t => ε.symm (c t), ε.continuousOn_symm.comp_continuous c.continuous hmem⟩
    have ha0 : a 0 = q := by
      change ε.symm (c 0) = q
      rw [c.source, ε.left_inv hq]
    have ha1 : a 1 = q' := by
      change ε.symm (c 1) = q'
      rw [c.target, ε.left_inv hq'.1]
    refine lt_of_le_of_lt (iInf_le_of_le a (iInf_le_of_le ha0 (iInf_le_of_le ha1 le_rfl))) ?_
    have hdeva : (fun t => dev (a t)) = c := by
      funext t
      change dev (ε.symm (c t)) = c t
      rw [hε, ε.right_inv (hmem t)]
    rw [hdeva]
    exact hc.trans_lt (hlt.trans ENNReal.ofReal_lt_top)
  have hopen : IsOpen {q | D p q < ⊤} := isOpen_iff_mem_nhds.2 fun q hq => by
    obtain ⟨W, hW, hWq⟩ := hloc q
    exact Filter.mem_of_superset hW fun q' hq' =>
      lt_of_le_of_lt (htri p q q') (ENNReal.add_lt_top.2 ⟨hq, hWq q' hq'⟩)
  have hclosed : IsClosed {q | D p q < ⊤} := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.2 fun q hq => ?_
    obtain ⟨W, hW, hWq⟩ := hloc q
    refine Filter.mem_of_superset hW fun q' hq' hq'' => hq ?_
    refine lt_of_le_of_lt (htri p q' q) (ENNReal.add_lt_top.2 ⟨hq'', ?_⟩)
    rw [hsymm]
    exact hWq q' hq'
  have huniv : {q | D p q < ⊤} = univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨p, by
      change D p p < ⊤
      rw [hself]
      exact ENNReal.zero_lt_top⟩
  exact (huniv ▸ mem_univ q : q ∈ {q | D p q < ⊤})

end Finite
