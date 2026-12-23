/-
The four-dimensional bodies spun from planar domains.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Extends
import Canon.Lemmas.Manifold.SpunDomain.Basic
import Canon.Lemmas.Manifold.SublevelOfLevelSet

/-!
# Bodies spun from planar domains

A function `f` which defines a compact planar domain spins to the compact 4-manifold with boundary
`f p + ‖w‖² ≤ 0` of `ℝ² × ℝ²`, whose boundary is the spun domain of `f`.  A diffeomorphism of
`ℝ² × ℝ²` which multiplies one spinning function into another by a positive factor carries one
body to the other, and bodies which agree on an open set are diffeomorphic there.

## Main definitions

* `HandleCalculus.SpunBody h`: the body, with its inclusion `SpunBody.val` and the inclusion
  `SpunBody.incl` of its boundary.

## Main results

* `HandleCalculus.SpunBody.isBoundaryMap_incl`
* `HandleCalculus.SpunBody.extends_of_ambient`
* `HandleCalculus.SpunBody.isLocalDiffeomorphAt_of_eventuallyEq`
-/

open Set Filter Function Topology Module Manifold Manifold.SpunDomain
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {f g : Plane → ℝ}

/-- The body spun from the planar domain of `f`. -/
@[nolint unusedArguments]
def SpunBody (_h : IsDefining f) : Type :=
  {q : Ambient | spinFun f q ≤ 0}

namespace SpunBody

variable (h : IsDefining f) {hg : IsDefining g}

/-- The inclusion of the body in `ℝ² × ℝ²`. -/
def val (x : SpunBody h) : Ambient :=
  Subtype.val x

/-- The point of the body with given coordinates. -/
def point (q : Ambient) (hq : spinFun f q ≤ 0) : SpunBody h :=
  ⟨q, hq⟩

/-- The coordinates of `point`. -/
@[simp] theorem val_point (q : Ambient) (hq : spinFun f q ≤ 0) : val h (point h q hq) = q :=
  rfl

/-- A point of the body satisfies its inequality. -/
theorem spinFun_val (x : SpunBody h) : spinFun f (val h x) ≤ 0 :=
  Subtype.property x

/-- The inclusion is injective. -/
theorem val_injective : Injective (val h) :=
  Subtype.val_injective

instance instTopologicalSpace : TopologicalSpace (SpunBody h) :=
  inferInstanceAs (TopologicalSpace {q : Ambient | spinFun f q ≤ 0})

/-- The inclusion is an embedding. -/
theorem isEmbedding_val : IsEmbedding (val h) :=
  IsEmbedding.subtypeVal

instance instT2Space : T2Space (SpunBody h) :=
  inferInstanceAs (T2Space {q : Ambient | spinFun f q ≤ 0})

include h in
/-- The body is compact. -/
theorem isCompact_sublevel : IsCompact {q : Ambient | spinFun f q ≤ 0} := by
  obtain ⟨C, hC⟩ := h.isCompact.exists_bound_of_continuousOn h.contDiff.continuous.continuousOn
  refine (h.isCompact.prod (isCompact_closedBall (0 : Plane) (Real.sqrt C))).of_isClosed_subset
    (isClosed_le h.contDiff_spinFun.continuous continuous_const) fun q hq => ?_
  have hq' : f q.1 + ‖q.2‖ ^ 2 ≤ 0 := hq
  have hp : f q.1 ≤ 0 := by nlinarith [norm_nonneg q.2]
  refine ⟨hp, mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le ?_)⟩
  have := hC q.1 hp
  rw [Real.norm_eq_abs, abs_of_nonpos hp] at this
  linarith

instance instCompactSpace : CompactSpace (SpunBody h) :=
  isCompact_iff_compactSpace.1 (isCompact_sublevel h)

include h in
/-- The differential of the spinning function does not vanish on the spun domain. -/
theorem fderiv_spinFun_ne_zero {q : Ambient} (hq : spinFun f q = 0) :
    fderiv ℝ (spinFun f) q ≠ 0 :=
  h.isRegularLevelSet.fderiv_ne_zero q hq

include h in
/-- Where the spinning function is negative the body has interior. -/
theorem mem_interior_of_lt {q : Ambient} (hq : spinFun f q < 0) :
    q ∈ interior {q : Ambient | spinFun f q ≤ 0} :=
  interior_maximal (fun y (hy : spinFun f y < 0) => le_of_lt hy)
    (isOpen_lt h.contDiff_spinFun.continuous continuous_const) hq

include h in
/-- Each point of the body has a parametrisation by the half-space. -/
theorem exists_domainChart (x : {q : Ambient | spinFun f q ≤ 0}) :
    ∃ c : DomainChart (𝓡∂ 4) {q : Ambient | spinFun f q ≤ 0}, (x : Ambient) ∈ c.source := by
  rcases (show spinFun f x ≤ 0 from x.2).lt_or_eq with h0 | h0
  · exact DomainChart.exists_of_mem_interior IsDefining.finrank_ambient
      (mem_interior_of_lt h h0)
  · refine DomainChart.exists_of_regular IsDefining.finrank_ambient isOpen_univ (mem_univ _)
      h.contDiff_spinFun.neg.contDiffOn ?_ fun y _ =>
      (neg_nonneg (a := spinFun f y)).symm
    rw [fderiv_fun_neg]
    exact neg_ne_zero.2 (fderiv_spinFun_ne_zero h h0)

instance instChartedSpace : ChartedSpace (EuclideanHalfSpace 4) (SpunBody h) :=
  DomainChart.chartedSpace (exists_domainChart h)

instance instIsManifold : IsManifold (𝓡∂ 4) ∞ (SpunBody h) :=
  DomainChart.isManifold (exists_domainChart h)

/-- The inclusion is smooth. -/
theorem contMDiff_val : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Ambient) ∞ (val h) :=
  DomainChart.contMDiff_val (exists_domainChart h)

/-- The differential of the inclusion is injective. -/
theorem injective_mfderiv_val (x : SpunBody h) :
    Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, Ambient) (val h) x) :=
  DomainChart.injective_mfderiv_val (exists_domainChart h) x

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {X : Type} [TopologicalSpace X] [ChartedSpace H' X]

/-- A map into the body is smooth at a point as soon as it is smooth there into `ℝ² × ℝ²`. -/
theorem contMDiffAt_of_comp_val {F : X → SpunBody h} {x : X}
    (hF : ContMDiffAt J 𝓘(ℝ, Ambient) ∞ (fun y => val h (F y)) x) :
    ContMDiffAt J (𝓡∂ 4) ∞ F x :=
  DomainChart.contMDiffAt_of_comp_val (exists_domainChart h) J F x hF

/-- The interior points are those where the spinning function is negative. -/
theorem isInteriorPoint_iff (x : SpunBody h) :
    (𝓡∂ 4).IsInteriorPoint x ↔ spinFun f (val h x) < 0 := by
  have hH : ContDiff ℝ ∞ fun q => -spinFun f q := h.contDiff_spinFun.neg
  obtain ⟨c, hc, hcx⟩ := Manifold.exists_domainChart_sublevel (m := 3)
    (F := EuclideanSpace ℝ (Fin 0)) (Φ := fun _ => 0) (H := fun q => -spinFun f q)
    (K := {q : Ambient | spinFun f q ≤ 0}) contDiff_const
    (fun _ _ y => ⟨0, Subsingleton.elim _ _⟩) hH
    (fun y => by simp)
    (fun y _ h0 => by
      have hne := fderiv_spinFun_ne_zero h (neg_eq_zero.1 h0)
      obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (spinFun f) y v ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hne (ContinuousLinearMap.ext hcon)
      rw [DifferentiableAt.fderiv_prodMk (differentiableAt_const _)
        (hH.differentiable (by simp) y)]
      rintro ⟨a, t⟩
      refine ⟨(t / -(fderiv ℝ (spinFun f) y v)) • v, Prod.ext (Subsingleton.elim _ _) ?_⟩
      simp [fderiv_fun_neg]
      field_simp)
    (by simp) x
  refine (DomainChart.isInteriorPoint_iff (exists_domainChart h) c x hc).trans ?_
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  exact hcx.trans neg_pos

/-- The inclusion of the boundary. -/
def incl (x : h.Carrier) : SpunBody h :=
  point h (h.val x) (h.spinFun_val x).le

/-- The coordinates of a point of the boundary. -/
@[simp] theorem val_incl (x : h.Carrier) : val h (incl h x) = h.val x :=
  rfl

/-- The inclusion of the boundary is a boundary map. -/
theorem isBoundaryMap_incl : IsBoundaryMap (incl h) where
  contMDiff x := contMDiffAt_of_comp_val h (h.contMDiff_val x)
  injective x y hxy := h.val_injective (congrArg (val h) hxy)
  injective_mfderiv x := by
    have hd : MDifferentiableAt (𝓡 3) (𝓡∂ 4) (incl h) x :=
      (contMDiffAt_of_comp_val h (F := incl h) (h.contMDiff_val x)).mdifferentiableAt (by simp)
    intro u v huv
    apply h.injective_mfderiv_val x
    rw [show h.val = val h ∘ incl h from rfl,
      mfderiv_comp x ((contMDiff_val h _).mdifferentiableAt (by simp)) hd]
    exact congrArg (mfderiv (𝓡∂ 4) 𝓘(ℝ, Ambient) (val h) (incl h x)) huv
  range_eq := by
    ext x
    change _ ↔ (𝓡∂ 4).IsBoundaryPoint x
    rw [(𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint, isInteriorPoint_iff h, not_lt]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ (h.spinFun_val y).ge,
      fun hx => ⟨h.point (val h x) ((spinFun_val h x).antisymm hx), rfl⟩⟩

/-- The orientation of the boundary by the outer normal. -/
def boundaryOrientation : Canon.ManifoldOrientation (𝓡 3) h.Carrier :=
  h.orientation.toOther

variable {h}

/-- A diffeomorphism of `ℝ² × ℝ²` which multiplies one spinning function into the other by a
positive factor carries body to body and boundary to boundary. -/
theorem exists_diffeomorph_of_ambient (A : Ambient ≃ₘ⟮𝓘(ℝ, Ambient), 𝓘(ℝ, Ambient)⟯ Ambient)
    (hA : ∀ q, ∃ u : ℝ, 0 < u ∧ spinFun g (A q) = u * spinFun f q) :
    ∃ (D : SpunBody h ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ SpunBody hg) (d : h.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ hg.Carrier),
      (∀ x, val hg (D x) = A (val h x)) ∧ (∀ x, hg.val (d x) = A (h.val x)) ∧
        ∀ x, D (incl h x) = incl hg (d x) := by
  have hz : ∀ q, spinFun f q = 0 ↔ spinFun g (A q) = 0 := fun q => by
    obtain ⟨u, hu, e⟩ := hA q
    rw [e, mul_eq_zero, or_iff_right hu.ne']
  have hl : ∀ q, spinFun f q ≤ 0 ↔ spinFun g (A q) ≤ 0 := fun q => by
    obtain ⟨u, hu, e⟩ := hA q
    rw [e]
    exact ⟨fun hq => mul_nonpos_of_nonneg_of_nonpos hu.le hq,
      fun hq => by nlinarith⟩
  let D : SpunBody h ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ SpunBody hg :=
    { toFun := fun x => point hg (A (val h x)) ((hl _).1 (spinFun_val h x))
      invFun := fun y => point h (A.symm (val hg y))
        ((hl _).2 (by rw [A.apply_symm_apply]; exact spinFun_val hg y))
      left_inv := fun x => val_injective h (A.symm_apply_apply _)
      right_inv := fun y => val_injective hg (A.apply_symm_apply _)
      contMDiff_toFun := fun x => contMDiffAt_of_comp_val hg
        ((A.contMDiff.comp (contMDiff_val h)) x)
      contMDiff_invFun := fun y => contMDiffAt_of_comp_val h
        ((A.symm.contMDiff.comp (contMDiff_val hg)) y) }
  let d : h.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ hg.Carrier :=
    { toFun := fun x => hg.point (A (h.val x)) ((hz _).1 (h.spinFun_val x))
      invFun := fun y => h.point (A.symm (hg.val y))
        ((hz _).2 (by rw [A.apply_symm_apply]; exact hg.spinFun_val y))
      left_inv := fun x => h.val_injective (A.symm_apply_apply _)
      right_inv := fun y => hg.val_injective (A.apply_symm_apply _)
      contMDiff_toFun := fun x => hg.contMDiffAt_of_comp_val
        ((A.contMDiff.comp h.contMDiff_val) x)
      contMDiff_invFun := fun y => h.contMDiffAt_of_comp_val
        ((A.symm.contMDiff.comp hg.contMDiff_val) y) }
  exact ⟨D, d, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

variable (h)

/-- A symmetry of the spinning function restricts to a diffeomorphism of the boundary which
extends over the body. -/
theorem extends_of_ambient (A : Ambient ≃ₘ⟮𝓘(ℝ, Ambient), 𝓘(ℝ, Ambient)⟯ Ambient)
    (hA : ∀ q, spinFun f (A q) = spinFun f q) :
    ∃ φ : h.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ h.Carrier,
      (∀ x, h.val (φ x) = A (h.val x)) ∧ Extends (incl h) φ := by
  obtain ⟨D, d, -, hd, hDd⟩ := exists_diffeomorph_of_ambient (h := h) (hg := h) A
    fun q => ⟨1, one_pos, by rw [hA, one_mul]⟩
  exact ⟨d, hd, D, hDd⟩

variable {h}

/-- A map between bodies which keeps the coordinates is a local diffeomorphism where the two
bodies agree nearby. -/
theorem isLocalDiffeomorphAt_of_eventuallyEq {κ : SpunBody hg → SpunBody h}
    (hκ : ∀ x, val h (κ x) = val hg x) {x : SpunBody hg}
    (hx : ∀ᶠ q in 𝓝 (val hg x), spinFun f q ≤ 0 ↔ spinFun g q ≤ 0) :
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ κ x := by
  classical
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hx
  let κ' : SpunBody h → SpunBody hg := fun y =>
    if hy : spinFun g (val h y) ≤ 0 then point hg (val h y) hy else x
  have hκ' : ∀ y, val h y ∈ O → val hg (κ' y) = val h y := fun y hy => by
    simp only [κ', dif_pos ((hO _ hy).1 (spinFun_val h y)), val_point]
  have hs : IsOpen {y : SpunBody hg | val hg y ∈ O} :=
    hOo.preimage (isEmbedding_val hg).continuous
  have ht : IsOpen {y : SpunBody h | val h y ∈ O} := hOo.preimage (isEmbedding_val h).continuous
  have hsm : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ κ := fun y => contMDiffAt_of_comp_val h
    ((contMDiff_val hg y).congr_of_eventuallyEq (Eventually.of_forall hκ))
  let Ψ : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (SpunBody hg) (SpunBody h) ∞ :=
    { toFun := κ
      invFun := κ'
      source := {y | val hg y ∈ O}
      target := {y | val h y ∈ O}
      map_source' := fun y (hy : val hg y ∈ O) => by
        change val h (κ y) ∈ O
        rwa [hκ]
      map_target' := fun y (hy : val h y ∈ O) => by
        change val hg (κ' y) ∈ O
        rwa [hκ' y hy]
      left_inv' := fun y (hy : val hg y ∈ O) => val_injective hg (by
        rw [hκ' _ (by rwa [hκ]), hκ])
      right_inv' := fun y (hy : val h y ∈ O) => val_injective h (by rw [hκ, hκ' y hy])
      open_source := hs
      open_target := ht
      contMDiffOn_toFun := hsm.contMDiffOn
      contMDiffOn_invFun := fun y hy => (contMDiffAt_of_comp_val hg
        ((contMDiff_val h y).congr_of_eventuallyEq (eventually_of_mem (ht.mem_nhds hy)
          fun z hz => hκ' z hz))).contMDiffWithinAt }
  exact ⟨Ψ, hxO, fun _ _ => rfl⟩

/-- A map between spun domains which keeps the coordinates near a point is a local
diffeomorphism there if the two spinning functions vanish at the same nearby points. -/
theorem isLocalDiffeomorphAt_boundary {a : hg.Carrier → h.Carrier} {O : Set Ambient}
    (hO : IsOpen O) (hz : ∀ q ∈ O, spinFun f q = 0 ↔ spinFun g q = 0)
    (ha : ∀ y, hg.val y ∈ O → h.val (a y) = hg.val y) {y : hg.Carrier} (hy : hg.val y ∈ O) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ a y := by
  classical
  let a' : h.Carrier → hg.Carrier := fun z =>
    if hz : spinFun g (h.val z) = 0 then hg.point (h.val z) hz else y
  have ha' : ∀ z, h.val z ∈ O → hg.val (a' z) = h.val z := fun z hzO => by
    simp only [a', dif_pos ((hz _ hzO).1 (h.spinFun_val z)), IsDefining.val_point]
  have hs : IsOpen {z : hg.Carrier | hg.val z ∈ O} := hO.preimage hg.isEmbedding_val.continuous
  have ht : IsOpen {z : h.Carrier | h.val z ∈ O} := hO.preimage h.isEmbedding_val.continuous
  let Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) hg.Carrier h.Carrier ∞ :=
    { toFun := a
      invFun := a'
      source := {z | hg.val z ∈ O}
      target := {z | h.val z ∈ O}
      map_source' := fun z (hzO : hg.val z ∈ O) => by
        change h.val (a z) ∈ O
        rwa [ha z hzO]
      map_target' := fun z (hzO : h.val z ∈ O) => by
        change hg.val (a' z) ∈ O
        rwa [ha' z hzO]
      left_inv' := fun z (hzO : hg.val z ∈ O) => hg.val_injective (by
        rw [ha' _ (by rwa [ha z hzO]), ha z hzO])
      right_inv' := fun z (hzO : h.val z ∈ O) => h.val_injective (by
        rw [ha _ (by rwa [ha' z hzO]), ha' z hzO])
      open_source := hs
      open_target := ht
      contMDiffOn_toFun := fun z hzO => (h.contMDiffAt_of_comp_val
        ((hg.contMDiff_val z).congr_of_eventuallyEq (eventually_of_mem (hs.mem_nhds hzO)
          fun w hw => ha w hw))).contMDiffWithinAt
      contMDiffOn_invFun := fun z hzO => (hg.contMDiffAt_of_comp_val
        ((h.contMDiff_val z).congr_of_eventuallyEq (eventually_of_mem (ht.mem_nhds hzO)
          fun w hw => ha' w hw))).contMDiffWithinAt }
  exact ⟨Ψ, hy, fun _ _ => rfl⟩

end SpunBody

end HandleCalculus
