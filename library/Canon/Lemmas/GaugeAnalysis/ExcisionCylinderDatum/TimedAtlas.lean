/-
The line times a bifold as a manifold over four-space with two product ends.
-/
import Canon.TopologicalTheories.Excision.CylindricalEnd
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Atlas
import Canon.Lemmas.GaugeAnalysis.ExcisionCylinderDatum.FieldStructure

/-!
# The product of the line with a bifold, with its two ends

Let `e` be a diffeomorphism from the line times a three-dimensional bifold to a manifold charted
on four-space.  The products of the charts with all times, with the times before `-1` and with
those after `1` make it a bifold with two product ends for the product metric, and a unit field of
the bifold gives the translation invariant almost complex structure that sends time to the field.

## Main definitions

* `GaugeAnalysis.ExcisionCylinderDatum.timedAtlas`, `timedMetric`, `timedEnd`: the bifold and ends.
* `GaugeAnalysis.ExcisionCylinderDatum.timedField`: the almost complex structure of a field.

## Main results

* `GaugeAnalysis.ExcisionCylinderDatum.timedField_time`: it sends time to the field.
-/

noncomputable section

namespace GaugeAnalysis.ExcisionCylinderDatum

open scoped Manifold ContDiff Matrix Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open FarTopology.Excision
open GaugeAnalysis.WebProductCylinder (chartMap mem_signGroup_map isFree_map spaceProj_signAct)

/-- All times, those before `-1` and those after `1`. -/
def span : Option Bool → Set ℝ
  | none => univ
  | some false => Iio (-1)
  | some true => Ioi 1

/-- They are open. -/
theorem isOpen_span : ∀ o, IsOpen (span o)
  | none => isOpen_univ
  | some false => isOpen_Iio
  | some true => isOpen_Ioi

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  (A : BifoldAtlas 3 (𝓡 3) M S)
  (e : (ℝ × M) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓡 4⟯ W)

/-- The domain of a timed chart. -/
def timedDomain (p : Option Bool × A.Index) : Set (Coord 4) :=
  {z | z 0 ∈ span p.1 ∧ spaceProj z ∈ A.domain p.2}

/-- Timed domains lie in the domains of the product. -/
theorem timedDomain_subset (p : Option Bool × A.Index) :
    timedDomain A p ⊆ (WebProductCylinder.atlas A).domain (none, p.2) :=
  fun _ hz => ⟨trivial, hz.2⟩

/-- Timed domains are open. -/
theorem isOpen_timedDomain (p : Option Bool × A.Index) : IsOpen (timedDomain A p) :=
  ((isOpen_span p.1).preimage (PiLp.continuous_apply 2 _ 0)).inter
    ((A.isOpen_domain p.2).preimage spaceProj.continuous)

/-- The charts of the line times the bifold, moved by `e`. -/
def timedAtlas : BifoldAtlas 4 (𝓡 4) W (e '' (univ ×ˢ S)) where
  Index := Option Bool × A.Index
  axes p := (A.axes p.2).map (Fin.succEmb 3)
  card_axes p := by simpa using A.card_axes p.2
  domain := timedDomain A
  isOpen_domain := isOpen_timedDomain A
  stable_domain p s hs z hz := by
    obtain ⟨h0, hs'⟩ := mem_signGroup_map.1 hs
    refine ⟨?_, ?_⟩
    · simpa [h0] using hz.1
    · rw [spaceProj_signAct]
      exact A.stable_domain p.2 _ hs' hz.2
  chart p := e ∘ chartMap A p.2
  continuousOn_chart p := e.continuous.comp_continuousOn
    (((WebProductCylinder.atlas A).continuousOn_chart (none, p.2)).mono (timedDomain_subset A p))
  isOpen_image p U hU hUd := by
    rw [image_comp]
    exact e.toHomeomorph.isOpenMap _ ((WebProductCylinder.atlas A).isOpen_image (none, p.2) U hU
      (hUd.trans (timedDomain_subset A p)))
  chart_eq_iff p x hx y hy := e.injective.eq_iff.trans
    ((WebProductCylinder.atlas A).chart_eq_iff (none, p.2) x (timedDomain_subset A p hx) y
      (timedDomain_subset A p hy))
  chart_mem_iff p x hx := by
    refine (e.injective.mem_set_image).trans ?_
    exact (WebProductCylinder.atlas A).chart_mem_iff (none, p.2) x (timedDomain_subset A p hx)
  exists_chart w := by
    obtain ⟨i, x, hx, h⟩ := A.exists_chart (e.symm w).2
    refine ⟨(none, i), joinTime (e.symm w).1 x, ⟨trivial, by simpa using hx⟩, ?_⟩
    conv_rhs => rw [← e.apply_symm_apply w]
    exact congrArg e (Prod.ext rfl (by simpa [chartMap] using h))
  contMDiffAt_chart p z hz hf :=
    (e.contMDiff _).comp z (WebProductCylinder.contMDiffAt_chartMap hz.2 (isFree_map.1 hf))
  bijective_mfderiv p z hz hf := by
    have hc := WebProductCylinder.contMDiffAt_chartMap (A := A) hz.2 (isFree_map.1 hf)
    rw [mfderiv_comp z ((e.contMDiff _).mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))]
    exact ((e.isLocalDiffeomorph _).bijective_mfderiv (by simp)).comp
      (WebProductCylinder.bijective_mfderiv_chartMap hz.2 (isFree_map.1 hf))
  exists_lift p q x hx y hy h := by
    obtain ⟨U, ψ, hU, hxU, hsub, hψx, hm, hψ, hc⟩ := (WebProductCylinder.atlas A).exists_lift
      (none, p.2) (none, q.2) x (timedDomain_subset A p hx) y (timedDomain_subset A q hy)
      (e.injective h)
    exact ⟨(U ∩ timedDomain A p) ∩ ψ ⁻¹' timedDomain A q, ψ,
      (hψ.continuousOn.mono inter_subset_left).isOpen_inter_preimage
        (hU.inter (isOpen_timedDomain A p)) (isOpen_timedDomain A q),
      ⟨⟨hxU, hx⟩, show ψ x ∈ timedDomain A q from hψx ▸ hy⟩, fun r hr => hr.1.2, hψx,
      fun r hr => hr.2, hψ.mono fun r hr => hr.1.1, fun r hr => congrArg e (hc r hr.1.1)⟩

variable {A e}

/-- A change of timed charts is one of the product. -/
theorem isLift_timed {p q : (timedAtlas A e).Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (h : (timedAtlas A e).IsLift p q U ψ) :
    (WebProductCylinder.atlas A).IsLift (none, p.2) (none, q.2) U ψ :=
  ⟨h.1, h.2.1.trans (timedDomain_subset A p), fun _ hr => timedDomain_subset A q (h.2.2.1 hr),
    h.2.2.2.1, fun r hr => e.injective (h.2.2.2.2 r hr)⟩

/-- The line times an oriented bifold is oriented. -/
theorem isOriented_timed (hA : A.IsOriented) : (timedAtlas A e).IsOriented :=
  fun _ _ _ _ hl r hr => WebProductCylinder.isOriented hA _ _ _ _ (isLift_timed hl) r hr

/-- The product metric. -/
def timedMetric (g : BifoldMetric A) (e : (ℝ × M) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓡 4⟯ W) :
    BifoldMetric (timedAtlas A e) where
  gram p z := blockOne (g.gram p.2 (spaceProj z))
  contDiffOn_gram p μ ν := ((WebProductCylinder.metric g).contDiffOn_gram (none, p.2) μ ν).mono
    (timedDomain_subset A p)
  posDef_gram p z hz :=
    (WebProductCylinder.metric g).posDef_gram (none, p.2) z (timedDomain_subset A p hz)
  gram_lift p q U ψ hl r hr :=
    (WebProductCylinder.metric g).gram_lift (none, p.2) (none, q.2) U ψ (isLift_timed hl) r hr

/-- The end over a half line of times. -/
def timedEnd (g : BifoldMetric A) (e : (ℝ × M) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓡 4⟯ W) (b : Bool) :
    CylindricalEnd (timedMetric g e) g e (span (some b)) where
  index i := (some b, i)
  index_injective _ _ h := congrArg Prod.snd h
  injOn := e.injective.injOn
  axes_index _ := rfl
  domain_index _ := rfl
  chart_index i t _ x _ :=
    congrArg e (Prod.ext rfl (congrArg (A.chart i) (WebProductCylinder.spaceProj_joinTime t x)))
  gram_index i t _ x _ :=
    congrArg (fun y => blockOne (g.gram i y)) (WebProductCylinder.spaceProj_joinTime t x)
  isHalfLine := by
    cases b
    exacts [⟨-1, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩]

/-- A differential applied to a vector is the Jacobian matrix applied to its components. -/
theorem jacobian_mulVec {n : ℕ} (ψ : Coord n → Coord n) (x v : Coord n) :
    (jacobian ψ x *ᵥ fun μ => v μ) = fun ν => fderiv ℝ ψ x v ν := by
  funext ν
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  simp [map_sum, jacobian, Matrix.mulVec, dotProduct, mul_comm]

/-- A unit field has length one. -/
theorem field_length {g : BifoldMetric A} (ξ : OrbifoldField g) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) :
    (fun k => ξ.toFun i x k) ⬝ᵥ g.gram i x *ᵥ (fun k => ξ.toFun i x k) = 1 := by
  rw [← ξ.unit i x hx]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

/-- The structure of a smooth vector field for smooth inner products is smooth. -/
theorem contDiffOn_structureOf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    {G : E → Matrix (Fin 3) (Fin 3) ℝ} {ξ : E → Fin 3 → ℝ}
    (hG : ∀ a b, ContDiffOn ℝ ∞ (fun z => G z a b) U) (hU : ∀ z ∈ U, (G z).PosDef)
    (hξ : ∀ k, ContDiffOn ℝ ∞ (fun z => ξ z k) U) (μ ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => structureOf (G z) (ξ z) μ ν) U := by
  have hflat : ∀ a, ContDiffOn ℝ ∞ (fun z => (G z *ᵥ ξ z) a) U := fun a => by
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffOn.sum fun b _ => (hG a b).mul (hξ b)
  have hd : ContDiffOn ℝ ∞ (fun z => (Real.sqrt (G z).det)⁻¹) U := by
    refine ContDiffOn.inv (ContDiffOn.sqrt ?_ fun z hz => (hU z hz).det_pos.ne')
      fun z hz => (Real.sqrt_pos.2 (hU z hz).det_pos).ne'
    simp only [Matrix.det_fin_three]
    exact ((((((hG 0 0).mul (hG 1 1)).mul (hG 2 2)).sub (((hG 0 0).mul (hG 1 2)).mul (hG 2 1))).sub
      (((hG 0 1).mul (hG 1 0)).mul (hG 2 2))).add (((hG 0 1).mul (hG 1 2)).mul (hG 2 0))).add
      (((hG 0 2).mul (hG 1 0)).mul (hG 2 1)) |>.sub (((hG 0 2).mul (hG 1 1)).mul (hG 2 0))
  have hc : ∀ a b, ContDiffOn ℝ ∞ (fun z => crossMatrix (G z *ᵥ ξ z) a b) U := fun a b => by
    fin_cases a <;> fin_cases b <;> simp [crossMatrix] <;>
      first | exact contDiffOn_const | exact hflat _ | exact (hflat _).neg
  cases μ using Fin.cases with
  | zero =>
    cases ν using Fin.cases with
    | zero => simpa [structureOf] using contDiffOn_const
    | succ l => simpa [structureOf] using (hflat l).neg
  | succ k =>
    cases ν using Fin.cases with
    | zero => simpa [structureOf] using hξ k
    | succ l =>
      simpa [structureOf, Matrix.mul_apply] using
        hd.mul (ContDiffOn.sum (s := Finset.univ) fun m _ => (hc k m).mul (hG m l))

/-- The almost complex structure that sends time to the field. -/
def timedField (hA : A.IsOriented) {g : BifoldMetric A} (ξ : OrbifoldField g)
    (e : (ℝ × M) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓡 4⟯ W) : ComplexField (timedMetric g e) where
  toFun p z := structureOf (g.gram p.2 (spaceProj z)) fun k => ξ.toFun p.2 (spaceProj z) k
  contDiffOn_toFun p := by
    have hs : MapsTo spaceProj (timedDomain A p) (A.domain p.2) := fun z hz => hz.2
    exact contDiffOn_structureOf
      (fun a b => (g.contDiffOn_gram p.2 a b).comp spaceProj.contDiff.contDiffOn hs)
      (fun z hz => g.posDef_gram p.2 _ hz.2)
      fun k => (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := k)).comp_contDiffOn
        ((ξ.contDiffOn_toFun p.2).comp spaceProj.contDiff.contDiffOn hs)
  square p z hz := structureOf_sq (g.posDef_gram p.2 _ hz.2) (field_length ξ hz.2)
  orthogonal p z hz := structureOf_orthogonal (g.posDef_gram p.2 _ hz.2) (field_length ξ hz.2)
  positive p z hz := structureOf_positive (g.posDef_gram p.2 _ hz.2) _
  comm_lift p q U ψ hl r hr := by
    have hl' := isLift_timed hl
    have hs := WebProductCylinder.isLift_slice hl' (r 0)
    have hr' : joinTime (r 0) (spaceProj r) ∈ U :=
      (WebProductCylinder.joinTime_spaceProj r).symm ▸ hr
    have hg := g.gram_lift _ _ _ _ hs (spaceProj r) hr'
    have hξ := ξ.fderiv_lift _ _ _ _ hs (spaceProj r) hr'
    simp only [WebProductCylinder.joinTime_spaceProj] at hg hξ
    rw [WebProductCylinder.jacobian_lift hl' hr,
      blockOne_mul_structureOf (g.posDef_gram q.2 _ (hl.2.2.1 hr).2)
        (hA _ _ _ _ hs _ hr') hg, jacobian_mulVec, hξ]

/-- The structure of a field sends time to the field. -/
theorem timedField_time (hA : A.IsOriented) {g : BifoldMetric A} (ξ : OrbifoldField g)
    (o : Option Bool) (i : A.Index) (t : ℝ) (x : Coord 3) :
    (timedField hA ξ e).toFun (o, i) (timeCons t x) 0 0 = 0 ∧
      ∀ k : Fin 3, (timedField hA ξ e).toFun (o, i) (timeCons t x) k.succ 0 = ξ.toFun i x k := by
  have h := structureOf_time (g.gram i x) fun k => ξ.toFun i x k
  constructor
  · show structureOf (g.gram i (spaceProj (joinTime t x)))
      (fun k => ξ.toFun i (spaceProj (joinTime t x)) k) 0 0 = 0
    rw [WebProductCylinder.spaceProj_joinTime]
    exact h.1
  · intro k
    show structureOf (g.gram i (spaceProj (joinTime t x)))
      (fun k => ξ.toFun i (spaceProj (joinTime t x)) k) k.succ 0 = ξ.toFun i x k
    rw [WebProductCylinder.spaceProj_joinTime]
    exact h.2 k

end GaugeAnalysis.ExcisionCylinderDatum

end
