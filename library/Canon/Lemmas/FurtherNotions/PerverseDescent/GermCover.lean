/-
Equivalences of functions near a critical point are maps of families of charts.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SingleChart
import Canon.Lemmas.FurtherNotions.ChartMonodromy.GradientComparison
import Canon.Lemmas.FurtherNotions.PerverseDescent.ChartGerms
import Canon.Lemmas.FurtherNotions.PerverseDescent.FamilyModels
import Canon.Lemmas.FurtherNotions.PerverseFamilies.Admissible

/-!
# Maps from a family of `L₀`-charts to a chart

An equivalence of functions near a critical point, which agrees on `L₀` with the change of charts
modulo the partial derivatives, lifts to the double covers.
-/

noncomputable section

namespace FurtherNotions.PerverseDescent

/-!
### Maps from a family to a chart

Near a critical point a family of `L₀`-charts has an admissible map to every chart that contains the
point.
-/

section GermMaps

open Bundle TopologicalSpace Topology Set Filter Matrix
open FurtherTheory.LagrangianFloer FurtherNotions.PerverseFamilies

variable {n d : ℕ} {L : LagrangianPair n} {F : LZeroChartFamily L d} {c : LZeroChart L}

/-- A part of a family has the same points of `L₀`. -/
theorem zeroPt_restrictFamily (F : LZeroChartFamily L d) (N : Opens (Coord d × Coord n)) :
    zeroPt (restrictFamily F N) = zeroPt F :=
  rfl

/-- A part of a family has the same function. -/
theorem potential_restrictFamily (F : LZeroChartFamily L d) (N : Opens (Coord d × Coord n)) :
    (restrictFamily F N).potential = F.potential :=
  rfl

/-- A change of coordinates up to the partial derivatives, with a map of the double covers, is an
admissible map from a part of the family. -/
theorem exists_familyMap_of_cover {z : F.base} (hc : zeroPt F z ∈ c.toChart.source)
    (hz : z ∈ F.critical) {ψ : Coord d × Coord n → Coord n}
    {A : Coord d × Coord n → Fin n → Fin n → ℂ} (hψ : AnalyticAt ℂ ψ z)
    (hu : IsUnit (fibreDeriv ψ z)) (hA : AnalyticAt ℂ A z)
    (hf : ∀ᶠ u in 𝓝 z.1, c.potential (ψ u) = F.potential u)
    (h : ∀ᶠ u in 𝓝 z.1,
      ψ u = (c.toChart (zeroPt F u)).1 + of (A u) *ᵥ gradient F.potential u)
    {N : Opens (Coord d × Coord n)} (hN : z.1 ∈ N)
    (m : C({p : F.rootCover // (p.1.1 : Coord d × Coord n) ∈ N}, c.toFamily.rootCover))
    (hm : ∀ p, ((m p).1.1 : Coord 0 × Coord n) = (0, ψ p.1.1.1))
    (hm' : ∀ p q, p.1.1.1 = q.1.1.1 → m p = m q → p = q)
    (hm'' : ∀ p, p.1.1.1 ∈ F.critical → (m p).1.2 = scaleHom (zeroDet c.toFamily (m p).1.1 *
      (fibreDeriv ψ p.1.1.1).det / zeroDet F p.1.1.1) p.1.1.2) :
    ∃ N' : Opens (Coord d × Coord n), z.1 ∈ N' ∧
      Nonempty (FamilyMap (restrictFamily F N') c.toFamily) := by
  have hψz : (0, ψ z) ∈ c.toFamily.base := by
    have h1 : c.toChart (zeroPt F z) = (ψ z, 0) := by
      refine Prod.ext ?_ ((c.mem_fst_iff _ hc).1 (zeroPt_mem z))
      have h2 : gradient F.potential z = 0 := by
        ext i
        exact congrArg (fun l : Coord n →L[ℂ] ℂ ↦ l (Pi.single i 1)) (mem_critical_iff.1 hz)
      rw [h.self_of_nhds, h2, mulVec_zero, add_zero]
    have h2 := c.toChart.map_source hc
    rwa [h1] at h2
  have h1 : ∀ᶠ u in 𝓝 z.1, (0, ψ u) ∈ c.toFamily.base :=
    (continuousAt_const.prodMk hψ.continuousAt).preimage_mem_nhds
      (c.toFamily.base.isOpen.mem_nhds hψz)
  obtain ⟨O, hO, hO'⟩ := (mem_nhds_subtype _ _ _).1 (eventually_isAdmissibleAt hc hψ hu hA h)
  have h2 : ∀ᶠ u in 𝓝 z.1, u ∈ N ∧ u ∈ O := inter_mem (N.isOpen.mem_nhds hN) hO
  obtain ⟨N', hN', hoN, hzN⟩ := eventually_nhds_iff.1
    (h1.and (hf.and (hψ.eventually_analyticAt.and h2)))
  let N₀ : Opens (Coord d × Coord n) := ⟨N', hoN⟩
  have hN₀ : ∀ u ∈ (restrictFamily F N₀).base, u ∈ N' := fun u hu ↦ (mem_base_restrictFamily.1 hu).2
  let r : C((restrictFamily F N₀).rootCover,
      {p : F.rootCover // (p.1.1 : Coord d × Coord n) ∈ N}) :=
    ⟨fun p ↦ ⟨(restrictHom F N₀).rootMap p, (hN' _ (hN₀ _ p.1.1.2)).2.2.2.1⟩,
      (restrictHom F N₀).rootMap.continuous.subtype_mk _⟩
  refine ⟨N₀, hzN, ⟨⟨fun u ↦ (0, ψ u), m.comp r, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · exact fun u hu ↦ (continuousAt_const.prodMk
      (hN' u (hN₀ u hu)).2.2.1.continuousAt).continuousWithinAt
  · exact fun u hu ↦ (hN' u (hN₀ u hu)).1
  · exact fun u hu ↦ (hN' u (hN₀ u hu)).2.1.symm
  · exact fun p ↦ hm _
  · intro p q hpq e
    have h := hm' (r p) (r q) (congrArg (restrictHom F N₀).baseMap hpq) e
    exact Subtype.ext (Prod.ext hpq (congrArg (fun x ↦ x.1.1.2) h))
  · intro w hw
    have h := hO' (a := (restrictHom F N₀).baseMap w) (hN' w (hN₀ w w.2)).2.2.2.2
      ((restrictHom F N₀).mapsTo_critical hw)
    refine ⟨h.exists_param, h.analyticAt, h.isUnit, h.zeroPt_eq, ?_⟩
    rw [zeroPt_restrictFamily, potential_restrictFamily]
    exact h.isMultiple
  · intro p hp
    refine (hm'' (r p) ((restrictHom F N₀).mapsTo_critical hp)).trans ?_
    rw [← zeroDet_baseMap (restrictHom F N₀)]
    rfl

end GermMaps

/-!
### The double covers over an equivalence of functions

Near a critical point let the function of a family of `L₀`-charts be that of a chart after a change
of coordinates `ψ`, which agrees on `L₀` with the change of charts modulo the partial derivatives.
Then `ψ` lifts to a map of the double covers which, over the critical points, multiplies the roots
by a determinant.

Proof: sections of the two spin structures identify the double covers with the square roots of two
functions.  At the critical points the quotient of these functions is the square of the determinant,
so a square root of the quotient gives the map.

#### Main results

* `FurtherNotions.PerverseDescent.det_germ`: the quotient of the two functions at the critical points.
* `FurtherNotions.PerverseDescent.exists_familyMap_of_germ`: the map of families of charts.
-/

section GermCover

open Bundle Topology Set Filter Matrix
open FurtherTheory.LagrangianFloer
open scoped Manifold ContDiff Matrix.Norms.Operator

variable {n d d' : ℕ} {L : LagrangianPair n}

section Change

variable {c c' : LZeroChart L} {a : Coord n × Coord n}

/-- A change of charts is analytic. -/
theorem analyticAt_change (ha : a ∈ c'.toChart.target)
    (ha' : c'.toChart.symm a ∈ c.toChart.source) :
    AnalyticAt ℂ (fun b => c.toChart (c'.toChart.symm b)) a :=
  (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas c.mem_maximalAtlas ha').comp a
    (contMDiffAt_symm_of_mem_maximalAtlas c'.mem_maximalAtlas ha))).analyticAt

/-- A change of charts is symplectic. -/
theorem canonicalForm_fderiv_change (ha : a ∈ c'.toChart.target)
    (ha' : c'.toChart.symm a ∈ c.toChart.source) (u v : Coord n × Coord n) :
    canonicalForm (fderiv ℂ (fun b => c.toChart (c'.toChart.symm b)) a u)
      (fderiv ℂ (fun b => c.toChart (c'.toChart.symm b)) a v) = canonicalForm u v := by
  have hm (c : LZeroChart L) : c.toChart.MDifferentiable 𝓘(ℂ, Coord n × Coord n)
      𝓘(ℂ, Coord n × Coord n) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas c.mem_maximalAtlas).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas c.mem_maximalAtlas).mdifferentiableOn (by simp)⟩
  let D : Coord n × Coord n →L[ℂ] TangentSpace 𝓘(ℂ, Coord n × Coord n) (c'.toChart.symm a) :=
    mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) c'.toChart.symm a
  have h1 : ∀ u : Coord n × Coord n, fderiv ℂ (fun b => c.toChart (c'.toChart.symm b)) a u =
      mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) c.toChart (c'.toChart.symm a) (D u) :=
    fun u => congrArg (fun l : Coord n × Coord n →L[ℂ] Coord n × Coord n => l u)
      (hasMFDerivAt_unique (analyticAt_change ha ha').differentiableAt.hasFDerivAt.hasMFDerivAt
          (((hm c).mdifferentiableAt ha').hasMFDerivAt.comp a
            ((hm c').mdifferentiableAt_symm ha).hasMFDerivAt))
  have h2 : ∀ u : Coord n × Coord n, (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n)
      c'.toChart (c'.toChart.symm a) (D u) : Coord n × Coord n) = u :=
    fun u => congrArg (fun l : Coord n × Coord n →L[ℂ] Coord n × Coord n => l u)
      ((hm c').comp_symm_deriv ha)
  rw [h1, h1]
  refine (c.form_eq _ ha' _ _).symm.trans
    ((c'.form_eq _ (c'.toChart.map_target ha) _ _).trans ?_)
  rw [h2, h2]

/-- The determinants, at a critical point, of the changes of coordinates on the two Lagrangians
between two charts, and of an equivalence of the functions which agrees with the first one modulo
the partial derivatives. -/
theorem det_change {q : Coord n} (hq : q ∈ c'.base) (hq0 : differential c'.potential q = 0)
    (hs : c'.toChart.symm (q, 0) ∈ c.toChart.source) {A : Coord n → Matrix (Fin n) (Fin n) ℂ}
    (hA : AnalyticAt ℂ A q) {ψ : Coord n → Coord n}
    (hψ : ∀ᶠ a in 𝓝 q, ψ a = (c.toChart (c'.toChart.symm (a, 0))).1 +
      A a *ᵥ differential c'.potential a)
    (hf : ∀ᶠ a in 𝓝 q, c.potential (ψ a) = c'.potential a) :
    (fderiv ℂ (fun a => (c.toChart (c'.toChart.symm (a, 0))).1) q).det ≠ 0 ∧
      (fderiv ℂ (fun a => (c.toChart (c'.toChart.symm
        (a, differential c'.potential a))).1) q).det ≠ 0 ∧
      (fderiv ℂ ψ q).det ^ 2 =
        (fderiv ℂ (fun a => (c.toChart (c'.toChart.symm (a, 0))).1) q).det *
        (fderiv ℂ (fun a => (c.toChart (c'.toChart.symm
          (a, differential c'.potential a))).1) q).det := by
  have hf' : AnalyticAt ℂ c'.potential q := c'.analyticOn_potential q hq
  have hT : ∀ᶠ b in 𝓝 (q, (0 : Coord n)), b ∈ c'.toChart.target ∧
      c'.toChart.symm b ∈ c.toChart.source :=
    (c'.toChart.open_target.eventually_mem hq).and
      ((c'.toChart.continuousAt_symm hq).eventually (c.toChart.open_source.eventually_mem hs))
  have h0 : Tendsto (fun a : Coord n => (a, (0 : Coord n))) (𝓝 q) (𝓝 (q, 0)) :=
    (Continuous.prodMk_left (0 : Coord n)).tendsto q
  have h1 : Tendsto (fun a => (a, differential c'.potential a)) (𝓝 q) (𝓝 (q, 0)) := by
    have h := (continuousAt_id (x := q)).prodMk
      (ChartMonodromy.analyticAt_differential hf').continuousAt
    rwa [ContinuousAt, hq0] at h
  refine ChartMonodromy.det_fderiv_sq_eq (T := fun b => c.toChart (c'.toChart.symm b))
    (c.analyticOn_potential _ (c.zero_mem _ (c.toChart.map_source hs))) hf' hq0
    (analyticAt_change hq hs) (canonicalForm_fderiv_change hq hs) ?_ ?_ hA hψ hf
  · filter_upwards [h0.eventually hT] with a ha
    rw [← c.mem_fst_iff _ ha.2, c'.mem_fst_iff _ (c'.toChart.map_target ha.1),
      c'.toChart.right_inv ha.1]
  · filter_upwards [h1.eventually hT] with a ha
    rw [← c.mem_snd_iff _ ha.2, c'.mem_snd_iff _ (c'.toChart.map_target ha.1),
      c'.toChart.right_inv ha.1]

end Change

section Frames

variable {F : LZeroChartFamily L d} {F' : LZeroChartFamily L d'} {Λ : SpinLagrangian L.isSymplectic}
  {g : F.base → Λ.carrier} {g' : F'.base → Λ.carrier} {z : F.base} {z' : F'.base}

/-- The derivative of a map to a Lagrangian along the fibre is its derivative in the direction of
the coordinates. -/
theorem hasMFDerivAt_extend
    (hg : ContMDiffAt 𝓘(ℂ, Coord d × Coord n) 𝓘(ℂ, Coord n) ω (F.extend g z) z) :
    HasMFDerivAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) (fun q => F.extend g z (z.1.1, q)) z.1.2
      (F.pointDeriv g z) :=
  (hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp (f := fun q : Coord n => (z.1.1, q)) z.1.2
    (hasFDerivAt_prodMk_right z.1.1 z.1.2).hasMFDerivAt

/-- The derivatives of two maps to a Lagrangian which differ by a change of coordinates. -/
theorem pointDeriv_comp
    (hg : ContMDiffAt 𝓘(ℂ, Coord d × Coord n) 𝓘(ℂ, Coord n) ω (F.extend g z) z)
    (hg' : ContMDiffAt 𝓘(ℂ, Coord d' × Coord n) 𝓘(ℂ, Coord n) ω (F'.extend g' z') z')
    {κ : Coord n → Coord n} (hκ : DifferentiableAt ℂ κ z.1.2) (hz : κ z.1.2 = z'.1.2)
    (h : ∀ᶠ q in 𝓝 z.1.2, F.extend g z (z.1.1, q) = F'.extend g' z' (z'.1.1, κ q)) :
    (F.pointDeriv g z : Coord n →L[ℂ] Coord n) =
      (F'.pointDeriv g' z' : Coord n →L[ℂ] Coord n).comp (fderiv ℂ κ z.1.2) := by
  have h1 := hasMFDerivAt_extend hg'
  rw [← hz] at h1
  have h2 := (h1.comp z.1.2 hκ.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq h
  exact (hasMFDerivAt_extend hg).mfderiv.symm.trans h2.mfderiv

/-- An alternating form of top degree on the images of the basis vectors under `κ` is the
determinant of `κ` times its value on the basis vectors. -/
theorem apply_comp_single (α : (Coord n) [⋀^Fin n]→ₗ[ℂ] ℂ) (κ : Coord n →L[ℂ] Coord n) :
    α (fun i => κ (Pi.single i 1)) = κ.det * α fun i => Pi.single i 1 := by
  have e : ⇑(Pi.basisFun ℂ (Fin n)) = fun i => Pi.single i 1 :=
    funext fun i => Pi.basisFun_apply ℂ (Fin n) i
  have h := (Pi.basisFun ℂ (Fin n)).det_comp κ.toLinearMap (Pi.basisFun ℂ (Fin n))
  rw [Module.Basis.det_self, mul_one, e] at h
  rw [α.eq_smul_basis_det (Pi.basisFun ℂ (Fin n)), e]
  simp only [AlternatingMap.smul_apply, smul_eq_mul]
  have h' := (Pi.basisFun ℂ (Fin n)).det_self
  rw [e] at h'
  rw [h', mul_one, mul_comm]
  exact congrArg (· * _) h

/-- The squares of a section of a spin structure on the frames of two maps to a Lagrangian which
differ by a change of coordinates. -/
theorem square_frame_comp (σ : ∀ x, Λ.spin.fibre x) (hz : g z = g' z') {κ : Coord n →L[ℂ] Coord n}
    (h : (F.pointDeriv g z : Coord n →L[ℂ] Coord n) =
      (F'.pointDeriv g' z' : Coord n →L[ℂ] Coord n).comp κ) :
    Λ.spin.square (g z) (σ (g z)) (F.frame g z) =
      κ.det * Λ.spin.square (g' z') (σ (g' z')) (F'.frame g' z') := by
  have h1 : ∀ x, x = g' z' → ∀ v : Fin n → Coord n,
      Λ.spin.square x (σ x) v = Λ.spin.square (g' z') (σ (g' z')) v := by
    rintro _ rfl _
    rfl
  refine (h1 _ hz _).trans (Eq.trans (congrArg _ (funext fun i => ?_))
    (apply_comp_single ((Λ.spin.square (g' z') (σ (g' z'))).toAlternatingMap.compLinearMap
      (F'.pointDeriv g' z').toLinearMap) κ))
  exact congrArg (fun l : Coord n →L[ℂ] Coord n => l (Pi.single i 1)) h

end Frames

section Member

variable {F : LZeroChartFamily L d} {c : LZeroChart L} {Λ : SpinLagrangian L.isSymplectic}

/-- The point of the base of a chart under a point of its source. -/
def basePoint (c : LZeroChart L) {x : L.ambient} (hx : x ∈ c.toChart.source) : c.toFamily.base :=
  ⟨(0, (c.toChart x).1), c.zero_mem _ (c.toChart.map_source hx)⟩

/-- The point of the first Lagrangian over the base point of `y` is `y`. -/
theorem zeroPoint_basePoint (y : L.fst.carrier) (hy : y.1 ∈ c.toChart.source) :
    c.toFamily.zeroPoint (basePoint c hy) = y := by
  refine Subtype.ext ?_
  have h : ((c.toChart y).1, (0 : Coord n)) = c.toChart y :=
    Prod.ext rfl ((c.mem_fst_iff _ hy).1 y.2).symm
  exact (congrArg c.toChart.symm h).trans (c.toChart.left_inv hy)

/-- The point of the second Lagrangian over the base point of `y` is `y`. -/
theorem graphPoint_basePoint (y : L.snd.carrier) (hy : y.1 ∈ c.toChart.source) :
    c.toFamily.graphPoint (basePoint c hy) = y := by
  refine Subtype.ext ?_
  have h : ((c.toChart y).1, differential c.potential (c.toChart y).1) = c.toChart y :=
    Prod.ext rfl ((c.mem_snd_iff _ hy).1 y.2).symm
  exact (congrArg c.toChart.symm h).trans (c.toChart.left_inv hy)

/-- At a critical point the points of the two Lagrangians agree. -/
theorem graphPoint_basePoint_of_critical {z : F.base} (hz : z ∈ F.critical)
    (hs : zeroPt F z ∈ c.toChart.source) :
    c.toFamily.graphPoint (basePoint c hs) = F.graphPoint z := by
  have h : (F.graphPoint z).1 = zeroPt F z :=
    congrArg (fun p => (F.chart z.1.1).toChart.symm (z.1.2, p)) hz
  exact (congrArg c.toFamily.graphPoint (Subtype.ext (congrArg
    (fun x => ((0 : Coord 0), (c.toChart x).1)) h.symm))).trans
      (graphPoint_basePoint (F.graphPoint z) (h ▸ hs))

variable {g : F.base → Λ.carrier} {z : F.base} {G : Coord d × Coord n → L.ambient}

/-- In a chart the values of a holomorphic map to a Lagrangian depend analytically on the parameter
and the coordinates. -/
theorem analyticAt_toChart
    (hg : ContMDiffAt 𝓘(ℂ, Coord d × Coord n) 𝓘(ℂ, Coord n) ω (F.extend g z) z)
    (hG : ∀ u : F.base, G u = g u) (hs : G z ∈ c.toChart.source) :
    AnalyticAt ℂ (fun u => c.toChart (G u)) z.1 := by
  have h1 : F.extend g z z = g z := F.extend_apply g z z
  have h2 : ContMDiffAt 𝓘(ℂ, Coord d × Coord n) 𝓘(ℂ, Coord n × Coord n) ω
      (fun u => c.toChart (F.extend g z u).1) z.1 :=
    (contMDiffAt_of_mem_maximalAtlas c.mem_maximalAtlas
      (show (F.extend g z z).1 ∈ c.toChart.source by rw [h1, ← hG]; exact hs)).comp z.1
      ((Λ.isSmoothEmbedding.contMDiff _).comp z.1 hg)
  refine (contMDiffAt_iff_contDiffAt.1 h2).analyticAt.congr ?_
  filter_upwards [F.base.isOpen.mem_nhds z.2] with u hu
  rw [F.extend_apply g z ⟨u, hu⟩, ← hG]

/-- The derivative of the points of a Lagrangian in a family, in the coordinates of a chart. -/
theorem pointDeriv_eq_comp {g' : c.toFamily.base → Λ.carrier}
    (hg : ContMDiffAt 𝓘(ℂ, Coord d × Coord n) 𝓘(ℂ, Coord n) ω (F.extend g z) z)
    (hg' : ∀ w : c.toFamily.base,
      ContMDiffAt 𝓘(ℂ, Coord 0 × Coord n) 𝓘(ℂ, Coord n) ω (c.toFamily.extend g' w) w)
    (hG : ∀ u : F.base, G u = g u) (hs : G z ∈ c.toChart.source)
    (hc : ∀ (y : Λ.carrier) (hy : y.1 ∈ c.toChart.source), g' (basePoint c hy) = y) :
    (F.pointDeriv g z : Coord n →L[ℂ] Coord n) =
      (c.toFamily.pointDeriv g' (basePoint c hs) : Coord n →L[ℂ] Coord n).comp
        (fibreDeriv (fun u => (c.toChart (G u)).1) z.1) := by
  have h1 := (analyticAt_fst.comp (analyticAt_toChart hg hG hs)).differentiableAt
  have h2 := PerverseFamilies.hasFDerivAt_fibre h1
  have h3 : ContinuousAt G z.1 := by
    refine (continuous_subtype_val.continuousAt.comp hg.continuousAt).congr ?_
    filter_upwards [F.base.isOpen.mem_nhds z.2] with u hu
    exact (congrArg Subtype.val (F.extend_apply g z ⟨u, hu⟩)).trans (hG ⟨u, hu⟩).symm
  refine (pointDeriv_comp hg (hg' (basePoint c hs)) h2.differentiableAt rfl ?_).trans
    (congrArg _ h2.fderiv)
  have h4 : Tendsto (fun q => (z.1.1, q)) (𝓝 z.1.2) (𝓝 z.1) :=
    (Continuous.prodMk_right z.1.1).tendsto z.1.2
  filter_upwards [h4.eventually ((F.base.isOpen.eventually_mem z.2).and
    (h3.eventually (c.toChart.open_source.eventually_mem hs)))] with q hq
  have h5 := hG ⟨_, hq.1⟩
  have h6 : (g ⟨_, hq.1⟩).1 ∈ c.toChart.source := h5 ▸ hq.2
  refine (F.extend_apply g z ⟨_, hq.1⟩).trans ((hc _ h6).symm.trans ?_)
  refine (c.toFamily.extend_apply g' (basePoint c hs) _).symm.trans (congrArg _ ?_)
  exact Prod.ext (Subsingleton.elim _ _) (congrArg (fun x => (c.toChart x).1) h5.symm)

end Member

section Germ

variable {F : LZeroChartFamily L d} {c : LZeroChart L} {ψ : Coord d × Coord n → Coord n}
  {A : Coord d × Coord n → Fin n → Fin n → ℂ}

/-- The functions whose square roots are the points of the double covers, at a critical point. -/
theorem det_germ {z : F.base} (hz : z ∈ F.critical) (hs : zeroPt F z ∈ c.toChart.source)
    (hψ : AnalyticAt ℂ ψ z) (hA : AnalyticAt ℂ A z)
    (h : ∀ᶠ u in 𝓝 z.1, c.potential (ψ u) = F.potential u ∧ ψ u = (c.toChart (zeroPt F u)).1 +
      of (A u) *ᵥ PerverseFamilies.gradient F.potential u)
    (σ₀ : ∀ x, L.fst.spin.fibre x) (σ₁ : ∀ x, L.snd.spin.fibre x) :
    (fibreDeriv ψ z.1).det ≠ 0 ∧
      (fibreDeriv (fun u => (c.toChart (zeroPt F u)).1) z.1).det ≠ 0 ∧
      zeroDet F z = zeroDet c.toFamily (basePoint c hs) *
        (fibreDeriv (fun u => (c.toChart (zeroPt F u)).1) z.1).det ∧
      c.toFamily.squareRatio (fun w => σ₀ (c.toFamily.zeroPoint w))
          (fun w => σ₁ (c.toFamily.graphPoint w)) (basePoint c hs) =
        ((fibreDeriv ψ z.1).det / (fibreDeriv (fun u => (c.toChart (zeroPt F u)).1) z.1).det) ^ 2 *
          F.squareRatio (fun z => σ₀ (F.zeroPoint z)) (fun z => σ₁ (F.graphPoint z)) z := by
  have hz' : differential (F.chart z.1.1).potential z.1.2 = 0 := hz
  let G₁ : Coord d × Coord n → L.ambient := fun u =>
    (F.chart u.1).toChart.symm (u.2, differential (F.chart u.1).potential u.2)
  have hG₁ : G₁ z = zeroPt F z := congrArg (fun p => (F.chart z.1.1).toChart.symm (z.1.2, p)) hz'
  have hs₁ : G₁ z ∈ c.toChart.source := hG₁ ▸ hs
  have e₀ := pointDeriv_eq_comp (F.contMDiffAt_zeroPoint z z.2)
    (fun w => c.toFamily.contMDiffAt_zeroPoint w w.2) (G := zeroPt F) (fun _ => rfl) hs
    zeroPoint_basePoint
  have e₁ := pointDeriv_eq_comp (F.contMDiffAt_graphPoint z z.2)
    (fun w => c.toFamily.contMDiffAt_graphPoint w w.2) (G := G₁) (fun _ => rfl) hs₁
    graphPoint_basePoint
  have hb : basePoint c hs₁ = basePoint c hs :=
    Subtype.ext (congrArg (fun x => ((0 : Coord 0), (c.toChart x).1)) hG₁)
  rw [hb] at e₁
  have ht : Tendsto (fun q => (z.1.1, q)) (𝓝 z.1.2) (𝓝 z.1) :=
    (Continuous.prodMk_right z.1.1).tendsto z.1.2
  have hd := det_change (c := c) (c' := F.chart z.1.1) (A := fun q => of (A (z.1.1, q)))
    (ψ := fun q => ψ (z.1.1, q)) z.2 hz' hs
    (ChartMonodromy.analyticAt_of (hA.comp (f := fun q => (z.1.1, q))
      (analyticAt_const.prod analyticAt_id)))
    (by
      filter_upwards [ht.eventually (h.and (F.base.isOpen.eventually_mem z.2))] with q hq
      exact hq.1.2.trans (congrArg (fun v => _ + _ *ᵥ v)
        (PerverseFamilies.gradient_potential hq.2)))
    (ht.eventually (h.mono fun _ h => h.1))
  have d₀ := (PerverseFamilies.hasFDerivAt_fibre (analyticAt_fst.comp (analyticAt_toChart
    (F.contMDiffAt_zeroPoint z z.2) (G := zeroPt F) (fun _ => rfl) hs)).differentiableAt).fderiv
  have d₁ := (PerverseFamilies.hasFDerivAt_fibre (analyticAt_fst.comp (analyticAt_toChart
    (F.contMDiffAt_graphPoint z z.2) (G := G₁) (fun _ => rfl) hs₁)).differentiableAt).fderiv
  have d₂ := (PerverseFamilies.hasFDerivAt_fibre hψ.differentiableAt).fderiv
  have q₀ := square_frame_comp σ₀ (zeroPoint_basePoint (F.zeroPoint z) hs).symm e₀
  have q₁ := square_frame_comp σ₁ (graphPoint_basePoint_of_critical hz hs).symm e₁
  set P := fibreDeriv ψ z.1
  set K₀ := fibreDeriv (fun u => (c.toChart (zeroPt F u)).1) z.1
  set K₁ := fibreDeriv (fun u => (c.toChart (G₁ u)).1) z.1
  have hd' : K₀.det ≠ 0 ∧ K₁.det ≠ 0 ∧ P.det ^ 2 = K₀.det * K₁.det := by
    rw [← show fderiv ℂ _ _ = K₀ from d₀, ← show fderiv ℂ _ _ = K₁ from d₁,
      ← show fderiv ℂ _ _ = P from d₂]
    exact hd
  obtain ⟨h₀, h₁, h₂⟩ := hd'
  refine ⟨fun hP => ?_, h₀, ?_, ?_⟩
  · rw [hP] at h₂
    exact mul_ne_zero h₀ h₁ (h₂.symm.trans (by simp))
  · exact (congrArg ContinuousLinearMap.det e₀).trans (LinearMap.det_comp _ _)
  · rw [LZeroChartFamily.squareRatio, LZeroChartFamily.squareRatio, q₀, q₁, div_pow, h₂,
      mul_div_mul_comm K₀.det]
    field_simp
    rfl

/-- A continuous function with a nonzero value has a continuous square root near the point. -/
theorem exists_sqrt {X : Type*} [TopologicalSpace X] {r : X → ℂ} {x₀ : X} {a : ℂ} (ha : a ≠ 0)
    (h₀ : r x₀ = a ^ 2) (hr : ∀ᶠ x in 𝓝 x₀, ContinuousAt r x) :
    ∃ h : X → ℂ, h x₀ = a ∧ ∀ᶠ x in 𝓝 x₀, ContinuousAt h x ∧ h x ^ 2 = r x := by
  have ha2 := pow_ne_zero 2 ha
  refine ⟨fun x => a * Complex.exp (Complex.log (r x / a ^ 2) / 2), by simp [h₀, ha2], ?_⟩
  have h1 : ∀ᶠ x in 𝓝 x₀, r x / a ^ 2 ∈ Complex.slitPlane := by
    refine (hr.self_of_nhds.div_const _).eventually (Complex.isOpen_slitPlane.eventually_mem ?_)
    dsimp only
    rw [h₀, div_self ha2]
    exact Complex.one_mem_slitPlane
  filter_upwards [hr, h1] with x h2 h3
  refine ⟨continuousAt_const.mul (((h2.div_const _).clog h3).div_const _).cexp, ?_⟩
  rw [mul_pow, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (two_ne_zero' ℂ),
    Complex.exp_log (Complex.slitPlane_ne_zero h3), mul_div_cancel₀ _ ha2]

/-- Sections of the two spin structures give frames for every family. -/
theorem isFrame_of_section (F : LZeroChartFamily L d) {σ₀ : ∀ x, L.fst.spin.fibre x}
    {σ₁ : ∀ x, L.snd.spin.fibre x} {U₀ : Set L.fst.carrier} {U₁ : Set L.snd.carrier}
    (h₀ : ∀ x ∈ U₀, σ₀ x ≠ 0 ∧ ContinuousAt (fun x => TotalSpace.mk' ℂ x (σ₀ x)) x)
    (h₁ : ∀ x ∈ U₁, σ₁ x ≠ 0 ∧ ContinuousAt (fun x => TotalSpace.mk' ℂ x (σ₁ x)) x) :
    F.IsFrame (F.zeroPoint ⁻¹' U₀ ∩ F.graphPoint ⁻¹' U₁) (fun z => σ₀ (F.zeroPoint z))
      fun z => σ₁ (F.graphPoint z) :=
  ⟨fun _ hz => (h₀ _ hz.1).1, fun _ hz => (h₁ _ hz.2).1,
    fun _ hz => (h₀ _ hz.1).2.comp F.zeroPoint.continuous.continuousAt,
    fun _ hz => (h₁ _ hz.2).2.comp F.graphPoint.continuous.continuousAt⟩

/-- Homomorphisms of spin structures are equal if they agree on a nonzero element. -/
theorem mk_eq_mk {σ₀ : ∀ x, L.fst.spin.fibre x} {σ₁ : ∀ x, L.snd.spin.fibre x}
    {x y : L.fst.carrier × L.snd.carrier} (hxy : x = y) (h₀ : σ₀ y.1 ≠ 0) {φ : spinHom L x}
    {φ' : spinHom L y} {t : ℂ} (h : φ (σ₀ x.1) = t • σ₁ x.2) (h' : φ' (σ₀ y.1) = t • σ₁ y.2) :
    (⟨x, φ⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (spinHom L)) = ⟨y, φ'⟩ := by
  subst hxy
  exact congrArg (TotalSpace.mk x) (spinHom_ext h₀ (h.trans h'.symm))

/-- Near a critical point the functions whose square roots are the points of the double covers
differ by the square of a continuous function, which is the determinant at the critical points. -/
theorem exists_branch {z₀ : F.base} (hz₀ : z₀ ∈ F.critical) (hs : zeroPt F z₀ ∈ c.toChart.source)
    (hψ : AnalyticAt ℂ ψ z₀) (hA : AnalyticAt ℂ A z₀)
    (h : ∀ᶠ u in 𝓝 z₀.1, c.potential (ψ u) = F.potential u ∧ ψ u = (c.toChart (zeroPt F u)).1 +
      of (A u) *ᵥ PerverseFamilies.gradient F.potential u)
    {σ₀ : ∀ x, L.fst.spin.fibre x} {σ₁ : ∀ x, L.snd.spin.fibre x} {U₀ : Set L.fst.carrier}
    {U₁ : Set L.snd.carrier} (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (hxU₀ : F.zeroPoint z₀ ∈ U₀)
    (hxU₁ : F.graphPoint z₀ ∈ U₁)
    (hF : F.IsFrame (F.zeroPoint ⁻¹' U₀ ∩ F.graphPoint ⁻¹' U₁) (fun z => σ₀ (F.zeroPoint z))
      fun z => σ₁ (F.graphPoint z))
    (hc : c.toFamily.IsFrame (c.toFamily.zeroPoint ⁻¹' U₀ ∩ c.toFamily.graphPoint ⁻¹' U₁)
      (fun z => σ₀ (c.toFamily.zeroPoint z)) fun z => σ₁ (c.toFamily.graphPoint z)) :
    ∃ (w : F.base → c.toFamily.base) (κ : F.base → ℂ), ∀ᶠ u : F.base in 𝓝 z₀,
      (w u : Coord 0 × Coord n) = (0, ψ u) ∧ (ContinuousAt w u ∧ ContinuousAt κ u ∧ κ u ≠ 0 ∧
        u ∈ F.zeroPoint ⁻¹' U₀ ∩ F.graphPoint ⁻¹' U₁ ∧
        w u ∈ c.toFamily.zeroPoint ⁻¹' U₀ ∩ c.toFamily.graphPoint ⁻¹' U₁ ∧
        κ u ^ 2 * F.squareRatio (fun z => σ₀ (F.zeroPoint z)) (fun z => σ₁ (F.graphPoint z)) u =
          c.toFamily.squareRatio (fun w => σ₀ (c.toFamily.zeroPoint w))
            (fun w => σ₁ (c.toFamily.graphPoint w)) (w u)) ∧
      (u ∈ F.critical → c.toFamily.zeroPoint (w u) = F.zeroPoint u ∧
        c.toFamily.graphPoint (w u) = F.graphPoint u ∧
        zeroDet c.toFamily (w u) * (fibreDeriv ψ u).det / zeroDet F u = κ u) := by
  have hval : Tendsto ((↑) : F.base → Coord d × Coord n) (𝓝 z₀) (𝓝 z₀.1) :=
    continuous_subtype_val.tendsto z₀
  classical
  -- the map of the bases
  let w : F.base → c.toFamily.base := fun u =>
    if h : ((0 : Coord 0), ψ u) ∈ c.toFamily.base then ⟨_, h⟩ else basePoint c hs
  have hs' : ∀ᶠ u : F.base in 𝓝 z₀, zeroPt F u ∈ c.toChart.source :=
    (continuous_subtype_val.comp F.zeroPoint.continuous).continuousAt.eventually
      (c.toChart.open_source.eventually_mem hs)
  have hcrit : ∀ᶠ u : F.base in 𝓝 z₀, u ∈ F.critical → ∃ hu : zeroPt F u ∈ c.toChart.source,
      ((0 : Coord 0), ψ u) = basePoint c hu := by
    filter_upwards [hs', hval.eventually h] with u h1 h2 h3
    refine ⟨h1, Prod.ext rfl (h2.2.trans ?_)⟩
    rw [PerverseFamilies.gradient_potential u.2, show differential _ _ = 0 from h3, mulVec_zero,
      add_zero]
    rfl
  have hψ₀ : ((0 : Coord 0), ψ z₀) = basePoint c hs := (hcrit.self_of_nhds hz₀).2
  have hψc : ∀ᶠ u : F.base in 𝓝 z₀, AnalyticAt ℂ ψ u := hval.eventually hψ.eventually_analyticAt
  have hbase : ∀ᶠ u : F.base in 𝓝 z₀, ((0 : Coord 0), ψ u) ∈ c.toFamily.base := by
    have h1 : ContinuousAt (fun u : F.base => ((0 : Coord 0), ψ u)) z₀ :=
      continuousAt_const.prodMk (hψ.continuousAt.comp continuousAt_subtype_val)
    refine h1.eventually (c.toFamily.base.isOpen.eventually_mem ?_)
    dsimp only
    rw [hψ₀]
    exact (basePoint c hs).2
  have hwe : ∀ u : F.base, ((0 : Coord 0), ψ u) ∈ c.toFamily.base →
      (w u : Coord 0 × Coord n) = (0, ψ u) := fun u hu => by simp only [w, dif_pos hu]
  have hw : ∀ᶠ u : F.base in 𝓝 z₀, (w u : Coord 0 × Coord n) = (0, ψ u) ∧ ContinuousAt w u := by
    filter_upwards [hbase.eventually_nhds, hψc] with u h1 h2
    refine ⟨hwe u h1.self_of_nhds, IsInducing.subtypeVal.continuousAt_iff.2 ?_⟩
    refine (continuousAt_const.prodMk (h2.continuousAt.comp continuousAt_subtype_val)).congr
      (f := fun u : F.base => ((0 : Coord 0), ψ u)) ?_
    filter_upwards [h1] with v hv using (hwe v hv).symm
  have hwc : ∀ᶠ u : F.base in 𝓝 z₀, u ∈ F.critical → ∃ hu : zeroPt F u ∈ c.toChart.source,
      w u = basePoint c hu := by
    filter_upwards [hcrit, hw] with u h1 h2 h3
    obtain ⟨hu, h4⟩ := h1 h3
    exact ⟨hu, Subtype.ext (h2.1.trans h4)⟩
  have hw₀ : w z₀ = basePoint c hs := (hwc.self_of_nhds hz₀).2
  have hW : ∀ᶠ u : F.base in 𝓝 z₀, u ∈ F.zeroPoint ⁻¹' U₀ ∩ F.graphPoint ⁻¹' U₁ ∧
      w u ∈ c.toFamily.zeroPoint ⁻¹' U₀ ∩ c.toFamily.graphPoint ⁻¹' U₁ := by
    have ho (d : ℕ) (F : LZeroChartFamily L d) :
        IsOpen (F.zeroPoint ⁻¹' U₀ ∩ F.graphPoint ⁻¹' U₁) :=
      (hU₀.preimage F.zeroPoint.continuous).inter (hU₁.preimage F.graphPoint.continuous)
    refine ((ho d F).eventually_mem ⟨hxU₀, hxU₁⟩).and
      (hw.self_of_nhds.2.eventually ((ho 0 c.toFamily).eventually_mem ?_))
    rw [hw₀]
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, show c.toFamily.zeroPoint (basePoint c hs) = F.zeroPoint z₀ from
        zeroPoint_basePoint (F.zeroPoint z₀) hs]
      exact hxU₀
    · rw [mem_preimage, graphPoint_basePoint_of_critical hz₀ hs]
      exact hxU₁
  -- the function whose square root changes the coordinates of the double covers
  let r : F.base → ℂ := fun u =>
    c.toFamily.squareRatio (fun w => σ₀ (c.toFamily.zeroPoint w))
      (fun w => σ₁ (c.toFamily.graphPoint w)) (w u) /
    F.squareRatio (fun z => σ₀ (F.zeroPoint z)) (fun z => σ₁ (F.graphPoint z)) u
  have hr : ∀ᶠ u : F.base in 𝓝 z₀, ContinuousAt r u := by
    filter_upwards [hw, hW] with u h1 h2
    exact ((hc.continuousAt_squareRatio h2.2).comp h1.2).div (hF.continuousAt_squareRatio h2.1)
      (hF.squareRatio_ne_zero h2.1)
  have hr0 : ∀ᶠ u : F.base in 𝓝 z₀, r u ≠ 0 := hW.mono fun u h1 =>
    div_ne_zero (hc.squareRatio_ne_zero h1.2) (hF.squareRatio_ne_zero h1.1)
  let δ : F.base → ℂ := fun u => (fibreDeriv ψ u).det /
    (fibreDeriv (fun u => (c.toChart (zeroPt F u)).1) u).det
  have hrδ : ∀ᶠ u : F.base in 𝓝 z₀, u ∈ F.critical → δ u ≠ 0 ∧ r u = δ u ^ 2 ∧
      zeroDet c.toFamily (w u) * (fibreDeriv ψ u).det / zeroDet F u = δ u := by
    filter_upwards [hwc, hW, hψc, hval.eventually hA.eventually_analyticAt,
      hval.eventually h.eventually_nhds] with u h1 h2 h3 h4 h5 h6
    obtain ⟨hu, h7⟩ := h1 h6
    obtain ⟨h8, h9, h10, h11⟩ := det_germ h6 hu h3 h4 h5 σ₀ σ₁
    refine ⟨div_ne_zero h8 h9, ?_, ?_⟩
    · simp only [r, h7]
      rw [h11, mul_div_cancel_right₀ _ (hF.squareRatio_ne_zero h2.1)]
    · rw [h7, h10, mul_div_mul_left _ _ (zeroDet_ne_zero _ _)]
  have hδ : ContinuousAt δ z₀ := by
    have h1 := ContinuousLinearMap.continuous_det.continuousAt.comp
      (analyticAt_fibreDeriv hψ).continuousAt
    have h2 := ContinuousLinearMap.continuous_det.continuousAt.comp (analyticAt_fibreDeriv
      (analyticAt_fst.comp (analyticAt_toChart (F.contMDiffAt_zeroPoint z₀ z₀.2) (G := zeroPt F)
        (fun _ => rfl) hs))).continuousAt
    exact (h1.div h2 (det_germ hz₀ hs hψ hA h σ₀ σ₁).2.1).comp continuousAt_subtype_val
  obtain ⟨κ, hκ₀, hκ⟩ := exists_sqrt (hrδ.self_of_nhds hz₀).1 (hrδ.self_of_nhds hz₀).2.1 hr
  have hκδ : ∀ᶠ u : F.base in 𝓝 z₀, u ∈ F.critical → κ u = δ u := by
    have h1 : κ z₀ + δ z₀ ≠ 0 := by
      rw [hκ₀, ← two_mul]
      exact mul_ne_zero two_ne_zero (hrδ.self_of_nhds hz₀).1
    filter_upwards [hκ, hrδ, (hκ.self_of_nhds.1.add hδ).eventually_ne h1] with u h2 h3 h4 h5
    have h6 := h2.2.trans (h3 h5).2.1
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 h6).resolve_right fun h7 => h4 (by simp [h7])
  refine ⟨w, κ, ?_⟩
  filter_upwards [hw, hW, hwc, hrδ, hκ, hκδ, hr0] with u h1 h2 h3 h4 h5 h6 h7
  refine ⟨h1.1, ⟨h1.2, h5.1, fun h8 => h7 ?_, h2.1, h2.2, ?_⟩, fun h8 => ?_⟩
  · rw [← h5.2, h8, zero_pow two_ne_zero]
  · rw [h5.2]
    exact div_mul_cancel₀ _ (hF.squareRatio_ne_zero h2.1)
  · obtain ⟨hu, h9⟩ := h3 h8
    refine ⟨?_, ?_, (h4 h8).2.2.trans (h6 h8).symm⟩
    · rw [h9]
      exact zeroPoint_basePoint (F.zeroPoint u) hu
    · rw [h9, graphPoint_basePoint_of_critical h8 hu]

end Germ

section Cover

variable {F : LZeroChartFamily L d} {F' : LZeroChartFamily L d'}

/-- A map of the double covers of two families, from the square root of a function. -/
theorem exists_coverMap {W : Set F.base} {s₀ : ∀ z, L.fst.spin.fibre (F.zeroPoint z)}
    {s₁ : ∀ z, L.snd.spin.fibre (F.graphPoint z)} (h : F.IsFrame W s₀ s₁) {W' : Set F'.base}
    {s₀' : ∀ z, L.fst.spin.fibre (F'.zeroPoint z)} {s₁' : ∀ z, L.snd.spin.fibre (F'.graphPoint z)}
    (h' : F'.IsFrame W' s₀' s₁') {w : F.base → F'.base} {κ : F.base → ℂ}
    {N : Set (Coord d × Coord n)}
    (hN : ∀ u : F.base, u.1 ∈ N → ContinuousAt w u ∧ ContinuousAt κ u ∧ κ u ≠ 0 ∧ u ∈ W ∧
      w u ∈ W' ∧ κ u ^ 2 * F.squareRatio s₀ s₁ u = F'.squareRatio s₀' s₁' (w u)) :
    ∃ m : C({p : F.rootCover // (p.1.1 : Coord d × Coord n) ∈ N}, F'.rootCover),
      (∀ p, (m p).1.1 = w p.1.1.1) ∧
      (∀ p, F'.rootCoord s₀' s₁' (m p) = κ p.1.1.1 * F.rootCoord s₀ s₁ p.1) ∧
      ∀ p q, p.1.1.1 = q.1.1.1 → m p = m q → p = q := by
  have ht : ∀ p : {p : F.rootCover // (p.1.1 : Coord d × Coord n) ∈ N},
      (κ p.1.1.1 * F.rootCoord s₀ s₁ p.1) ^ 2 = F'.squareRatio s₀' s₁' (w p.1.1.1) := fun p => by
    obtain ⟨-, -, -, h1, -, h2⟩ := hN _ p.2
    rw [mul_pow, h.rootCoord_sq h1, h2]
  have hz : Continuous fun p : {p : F.rootCover // (p.1.1 : Coord d × Coord n) ∈ N} => p.1.1.1 := by
    fun_prop
  have hw : Continuous fun p : {p : F.rootCover // (p.1.1 : Coord d × Coord n) ∈ N} =>
      w p.1.1.1 := continuous_iff_continuousAt.2 fun p => (hN _ p.2).1.comp (f := fun p :
        {p : F.rootCover // (p.1.1 : Coord d × Coord n) ∈ N} => p.1.1.1) hz.continuousAt
  have hκ : Continuous fun p : {p : F.rootCover // (p.1.1 : Coord d × Coord n) ∈ N} =>
      κ p.1.1.1 * F.rootCoord s₀ s₁ p.1 := continuous_iff_continuousAt.2 fun p =>
    ((hN _ p.2).2.1.comp (f := fun p : {p : F.rootCover // (p.1.1 : Coord d × Coord n) ∈ N} =>
      p.1.1.1) hz.continuousAt).mul
        ((h.continuousAt_rootCoord (hN _ p.2).2.2.2.1).comp continuousAt_subtype_val)
  let m : C({p : F.rootCover // (p.1.1 : Coord d × Coord n) ∈ N}, F'.rootCover) :=
    ⟨fun p => h'.root (hN _ p.2).2.2.2.2.1 (ht p), h'.continuous_root hw hκ _ _⟩
  have hm : ∀ p, F'.rootCoord s₀' s₁' (m p) = κ p.1.1.1 * F.rootCoord s₀ s₁ p.1 := fun p =>
    h'.rootCoord_root (hN _ p.2).2.2.2.2.1 (ht p)
  refine ⟨m, fun _ => rfl, hm, fun p q hpq e => ?_⟩
  have e' := congrArg (F'.rootCoord s₀' s₁') e
  rw [hm, hm, hpq] at e'
  have e'' := mul_left_cancel₀ (hN _ q.2).2.2.1 e'
  have h1 := h.homeomorph.injective (a₁ := ⟨p.1, (hN _ p.2).2.2.2.1⟩)
    (a₂ := ⟨q.1, (hN _ q.2).2.2.2.1⟩) (Subtype.ext (Prod.ext (Subtype.ext hpq) e''))
  have h2 : p.1 = q.1 := congrArg (fun x => x.1) h1
  exact Subtype.ext h2

end Cover

/-- **An equivalence of functions near a critical point is a map of families of charts**: there is a
map of the double covers over it which, over the critical points, multiplies the roots by the
determinant. -/
theorem exists_familyMap_of_germ {F : LZeroChartFamily L d} {c : LZeroChart L}
    {ψ : Coord d × Coord n → Coord n} {A : Coord d × Coord n → Fin n → Fin n → ℂ} {z₀ : F.base}
    (hs : zeroPt F z₀ ∈ c.toChart.source) (hz₀ : z₀ ∈ F.critical) (hψ : AnalyticAt ℂ ψ z₀)
    (hA : AnalyticAt ℂ A z₀) (hf : ∀ᶠ u in 𝓝 z₀.1, c.potential (ψ u) = F.potential u)
    (h : ∀ᶠ u in 𝓝 z₀.1, ψ u = (c.toChart (zeroPt F u)).1 +
      of (A u) *ᵥ PerverseFamilies.gradient F.potential u) :
    ∃ N : TopologicalSpace.Opens (Coord d × Coord n), z₀.1 ∈ N ∧
      Nonempty (FamilyMap (restrictFamily F N) c.toFamily) := by
  obtain ⟨σ₀, U₀, hU₀, hxU₀, hσ₀⟩ := exists_section L.fst.spin.fibre (F.zeroPoint z₀)
  obtain ⟨σ₁, U₁, hU₁, hxU₁, hσ₁⟩ := exists_section L.snd.spin.fibre (F.graphPoint z₀)
  have hF := isFrame_of_section F hσ₀ hσ₁
  have hc := isFrame_of_section c.toFamily hσ₀ hσ₁
  obtain ⟨w, κ, hwκ⟩ := exists_branch hz₀ hs hψ hA (hf.and h) hU₀ hU₁ hxU₀ hxU₁ hF hc
  have hu := (det_germ hz₀ hs hψ hA (hf.and h) σ₀ σ₁).1
  obtain ⟨N, hN, hNo, hzN⟩ := eventually_nhds_iff.1 hwκ
  have hNo' := F.base.isOpen.isOpenEmbedding_subtypeVal.isOpenMap N hNo
  have hN' : ∀ u : F.base, u.1 ∈ ((↑) : F.base → Coord d × Coord n) '' N → u ∈ N := by
    rintro u ⟨v, hv, e⟩
    exact Subtype.ext e ▸ hv
  obtain ⟨m, h1, h2, h3⟩ := exists_coverMap hF hc (w := w) (κ := κ) (N := (↑) '' N)
    fun u hu => (hN u (hN' u hu)).2.1
  refine exists_familyMap_of_cover (N := ⟨_, hNo'⟩) hs hz₀ hψ
    ⟨((fibreDeriv ψ z₀).toContinuousLinearEquivOfDetNeZero hu).toUnit, rfl⟩ hA hf h
    ⟨z₀, hzN, rfl⟩ m (fun p => ?_) h3 fun p hp => ?_
  · rw [h1]
    exact (hN _ (hN' _ p.2)).1
  · obtain ⟨-, ⟨-, -, -, h4, h5, -⟩, h6⟩ := hN _ (hN' _ p.2)
    obtain ⟨h7, h8, h9⟩ := h6 hp
    have e₁ := hc.rootAt_apply (p := m p) ((h1 p).symm ▸ h5)
    have e₂ := hF.rootAt_apply (p := p.1) h4
    rw [h2] at e₁
    rw [h1, h9, ← c.toFamily.mk_rootAt (m p), ← F.mk_rootAt p.1]
    refine mk_eq_mk (σ₀ := σ₀) (σ₁ := σ₁) (Prod.ext ?_ ?_) (hF.ne_zero₀ _ h4) e₁ ?_
    · rw [h1, h7]
    · rw [h1, h8]
    · exact (congrArg (κ p.1.1.1 • ·) e₂).trans (smul_smul _ _ _)

end GermCover

end FurtherNotions.PerverseDescent

end
