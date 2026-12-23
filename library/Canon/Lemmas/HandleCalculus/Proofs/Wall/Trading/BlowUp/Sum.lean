/-
The sum with a projective plane blows up a point.
-/
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.GluckCriterion.ClosedModels
import Canon.Lemmas.Bordism.GluckCriterion.ProjectivePlaneTubes
import Canon.Lemmas.Bordism.GluckCriterion.SumExists
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Trading.BlowUp.Model
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Manifold.ModelChangeEuclidean

/-!
# The sum with a projective plane blows up a point

Four-space about the summed point is glued by the inversion to the complement of the point
`[0 : 0 : 1]` of the plane.  Read in the charts `[1 : u : *]` and `[s : 1 : *]` the projection
onto four-space is `(u, z) ↦ (z, u z)` and `(s, w) ↦ (s w, w)`.  If the coordinates at the point
are positive for the complex orientation, the plane is summed with its opposite orientation.

## Main definitions

* `HandleCalculus.Wall.BlowUp.IsBlowUpAt`: a map blowing up the centre of a chart.

## Main results

* `HandleCalculus.Wall.BlowUp.exists_blowUp`: a sum with a plane is such a blow-up.
-/

open Set Function Filter Topology
open Kirby (ProjectivePlane toR4)
open Kirby.ProjectivePlane (chartInv chartFun affine vec)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace HandleCalculus.Wall.BlowUp

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M P : Type*} [TopologicalSpace M] [ChartedSpace R4 M] [TopologicalSpace P]
  [ChartedSpace R4 P]

/-- The map `π` blows up the point `ψ 0`: over the chart `ψ` it is covered by the two charts
`bA` and `bB`, and off the point it is a diffeomorphism. -/
structure IsBlowUpAt (ψ : C2 → M) (π : P → M) (bA bB : C2 → P) : Prop where
  contMDiff : ContMDiff (𝓡 4) (𝓡 4) ∞ π
  localA : IsLocalDiffeomorph 𝓘(ℝ, C2) (𝓡 4) ∞ bA
  injA : Injective bA
  localB : IsLocalDiffeomorph 𝓘(ℝ, C2) (𝓡 4) ∞ bB
  injB : Injective bB
  commA : ∀ q, π (bA q) = ψ (collapseA q)
  commB : ∀ q, π (bB q) = ψ (collapseB q)
  cover : π ⁻¹' range ψ ⊆ range bA ∪ range bB
  injOn : InjOn π (π ⁻¹' {ψ 0})ᶜ
  localOff : ∀ p, π p ≠ ψ 0 → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ π p
  surjective : Surjective π

/-- The coordinates of the two charts on the affine charts of the plane. -/
def affineCoord : C2 ≃ₘ^∞⟮𝓘(ℝ, C2), 𝓡 4⟯ R4 where
  toFun p := toR4 (p.1, ((1 + Complex.normSq p.1 : ℝ) : ℂ) * conj p.2)
  invFun x := ((toR4.symm x).1,
    (((1 + Complex.normSq (toR4.symm x).1)⁻¹ : ℝ) : ℂ) * conj (toR4.symm x).2)
  left_inv p := by
    have h : (1 + Complex.normSq p.1) ≠ 0 :=
      (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg p.1)).ne'
    refine Prod.ext ?_ ?_
    · simp
    · simp only [ContinuousLinearEquiv.symm_apply_apply, map_mul, Complex.conj_ofReal,
        Complex.conj_conj]
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h, Complex.ofReal_one, one_mul]
  right_inv x := by
    have h : (1 + Complex.normSq (toR4.symm x).1) ≠ 0 :=
      (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)).ne'
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h, Complex.ofReal_one, one_mul]
    exact toR4.apply_symm_apply x
  contMDiff_toFun := (toR4.contDiff.comp (contDiff_fst.prodMk
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add
      (contDiff_normSq.comp contDiff_fst))).mul
      (Complex.conjCLE.contDiff.comp contDiff_snd)))).contMDiff
  contMDiff_invFun := by
    refine ContDiff.contMDiff ?_
    have h : ContDiff ℝ ∞ fun x : R4 => toR4.symm x := toR4.symm.contDiff
    exact (contDiff_fst.comp h).prodMk ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.add (contDiff_normSq.comp (contDiff_fst.comp h))).inv fun x =>
        (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)).ne')).mul
      (Complex.conjCLE.contDiff.comp (contDiff_snd.comp h)))

/-- The affine coordinates. -/
theorem affineCoord_apply (p : C2) :
    affineCoord p = toR4 (p.1, ((1 + Complex.normSq p.1 : ℝ) : ℂ) * conj p.2) :=
  rfl

/-- The chart of the index `i` on the plane. -/
def planeChart (i : Fin 3) (p : C2) : ProjectivePlane :=
  chartInv i (affineCoord p)

/-- The collapse which belongs to a chart. -/
def collapseAt (i : Fin 3) : C2 → C2 :=
  if i = 1 then collapseA else collapseB

/-- A chart misses the summed point. -/
theorem planeChart_ne {i : Fin 3} (hi : i ≠ 2) (p : C2) : planeChart i p ≠ chartInv 2 0 :=
  fun h => ProjectivePlane.chartInv_two_zero_notMem hi
    (h ▸ ProjectivePlane.chartInv_mem_affine i _)

/-- Every other point lies in one of the two charts. -/
theorem exists_planeChart {y : ProjectivePlane} (hy : y ≠ chartInv 2 0) :
    ∃ p, planeChart 1 p = y ∨ planeChart 0 p = y := by
  have key : ∀ {i : Fin 3}, y ∈ affine i → planeChart i (affineCoord.symm (chartFun i y)) = y :=
    fun {i} h => by
      rw [planeChart, affineCoord.apply_symm_apply, ProjectivePlane.chartInv_chartFun h]
  by_cases h1 : y ∈ affine 1
  · exact ⟨_, Or.inl (key h1)⟩
  by_cases h0 : y ∈ affine 0
  · exact ⟨_, Or.inr (key h0)⟩
  refine absurd ?_ hy
  obtain ⟨v, rfl⟩ := ProjectivePlane.surjective_mk y
  rw [ProjectivePlane.mk_mem_affine, not_not] at h0 h1
  refine ProjectivePlane.mk_eq_mk_iff.2 ⟨v.1 2, funext fun k => ?_⟩
  simp only [map_zero, ProjectivePlane.vec_two, Pi.smul_apply, smul_eq_mul]
  fin_cases k <;> simp [h0, h1]

/-- A chart of the plane at a point whose collapse is not zero is the inverted collapse. -/
theorem planeChart_eq_inversion {i : Fin 3} (hi : i ≠ 2) {p : C2} (hp : p.2 ≠ 0) :
    toR4 (collapseAt i p) ≠ 0 ∧ planeChart i p =
      chartInv 2 (EuclideanGeometry.inversion 0 1 (toR4 (collapseAt i p))) := by
  obtain ⟨u, z⟩ := p
  have hc : ‖toR4 (collapseAt i (u, z))‖ ^ 2 = Complex.normSq z * (1 + Complex.normSq u) := by
    rw [Kirby.norm_toR4_sq, Complex.sq_norm, Complex.sq_norm]
    fin_cases i
    · exact rad_collapseB (u, z)
    · exact rad_collapseA (u, z)
    · exact absurd rfl hi
  have hu : 0 < 1 + Complex.normSq u :=
    add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg u)
  have hz : 0 < Complex.normSq z := Complex.normSq_pos.2 hp
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0, norm_zero, zero_pow two_ne_zero] at hc
    exact (mul_pos hz hu).ne hc
  rw [Manifold.inversion_eq_div_sq_smul, div_pow, one_pow, hc]
  simp only [planeChart, chartInv, affineCoord_apply, map_smul,
    ContinuousLinearEquiv.symm_apply_apply]
  refine ProjectivePlane.mk_eq_mk_iff.2
    ⟨((1 + Complex.normSq u : ℝ) : ℂ) * conj z, funext fun k => ?_⟩
  have hzc : (Complex.normSq z : ℂ) = z * conj z := (Complex.mul_conj z).symm
  have hu' : (1 + (Complex.normSq u : ℂ)) ≠ 0 := by exact_mod_cast hu.ne'
  have hz' : z * conj z ≠ 0 := by rw [← hzc]; exact_mod_cast hz.ne'
  have hzn : (z : ℂ) ≠ 0 := hp
  have hcz : conj z ≠ 0 := right_ne_zero_of_mul hz'
  fin_cases i
  · fin_cases k <;>
      simp [ProjectivePlane.vec_zero, ProjectivePlane.vec_two, collapseAt, collapseB, hzc] <;>
      field_simp
  · fin_cases k <;>
      simp [ProjectivePlane.vec_one, ProjectivePlane.vec_two, collapseAt, collapseA, hzc] <;>
      field_simp
  · exact absurd rfl hi

/-- A chart at a point whose collapse is zero is off the inverted four-space. -/
theorem planeChart_ne_inversion {i : Fin 3} (hi : i ≠ 2) {p : C2} (hp : p.2 = 0) (x : R4) :
    planeChart i p ≠ chartInv 2 x := fun h => by
  have := ProjectivePlane.chartInv_mem_affine 2 x
  rw [← h, planeChart, chartInv, ProjectivePlane.mk_mem_affine] at this
  refine this ?_
  show vec i (toR4.symm (affineCoord p)) 2 = 0
  rw [ProjectivePlane.vec_last hi]
  simp [affineCoord_apply, hp]

open scoped Classical in
/-- Four-space about a point of `M` glued by the inversion to the plane less a point blows up
the point of `M`. -/
theorem exists_isBlowUpAt [T1Space M]
    {ψ : C2 → M}
    (hψ : IsLocalDiffeomorph 𝓘(ℝ, C2) (𝓡 4) ∞ ψ) (hψi : Injective ψ)
    {j : M → P} {g : ProjectivePlane → P}
    (hj : ∀ x, x ≠ ψ 0 → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x) (hji : InjOn j {ψ 0}ᶜ)
    (hg : ∀ y, y ≠ chartInv 2 0 → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ g y)
    (hgi : InjOn g {chartInv 2 0}ᶜ)
    (hcov : ∀ p, (∃ x, x ≠ ψ 0 ∧ j x = p) ∨ ∃ y, y ≠ chartInv 2 0 ∧ g y = p)
    (hmeet : ∀ x, x ≠ ψ 0 → ∀ y, y ≠ chartInv 2 0 → j x = g y → ∃ v : R4,
      v ≠ 0 ∧ x = ψ (toR4.symm v) ∧ y = chartInv 2 (EuclideanGeometry.inversion 0 1 v))
    (hglue : ∀ v : R4, v ≠ 0 →
      j (ψ (toR4.symm v)) = g (chartInv 2 (EuclideanGeometry.inversion 0 1 v))) :
    ∃ π : P → M, IsBlowUpAt ψ π (g ∘ planeChart 1) (g ∘ planeChart 0) ∧
      (∀ x, x ≠ ψ 0 → π (j x) = x) ∧ ∀ p, π p ≠ ψ 0 → ∃ x, x ≠ ψ 0 ∧ j x = p := by
  let π : P → M := fun p => if h : ∃ x, x ≠ ψ 0 ∧ j x = p then h.choose else ψ 0
  have hπj : ∀ x, x ≠ ψ 0 → π (j x) = x := fun x hx => by
    have h : ∃ x', x' ≠ ψ 0 ∧ j x' = j x := ⟨x, hx, rfl⟩
    exact (dif_pos h).trans (hji h.choose_spec.1 hx h.choose_spec.2)
  have hπne : ∀ p, π p ≠ ψ 0 → ∃ x, x ≠ ψ 0 ∧ j x = p := fun p hp => by
    by_contra h
    exact hp (dif_neg h)
  have hcomm : ∀ {i : Fin 3}, i ≠ 2 → ∀ q, π (g (planeChart i q)) = ψ (collapseAt i q) := by
    intro i hi q
    by_cases hq : q.2 = 0
    · have h0 : collapseAt i q = 0 := by
        unfold collapseAt
        split_ifs <;> simp [collapseA, collapseB, hq]
      rw [h0]
      refine dif_neg ?_
      rintro ⟨x, hx, e⟩
      obtain ⟨v, -, -, hv⟩ := hmeet x hx _ (planeChart_ne hi q) e
      exact planeChart_ne_inversion hi hq _ hv
    · obtain ⟨h0, he⟩ := planeChart_eq_inversion hi hq
      rw [he, ← hglue _ h0, toR4.symm_apply_apply]
      exact hπj _ fun e => h0 (by rw [hψi e, map_zero])
  have hloc : ∀ {i : Fin 3}, i ≠ 2 →
      IsLocalDiffeomorph 𝓘(ℝ, C2) (𝓡 4) ∞ (g ∘ planeChart i) := fun {i} hi q =>
    IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ (affineCoord.isLocalDiffeomorph q)
      (ProjectivePlane.isLocalDiffeomorph_chartInv i _)) (hg _ (planeChart_ne hi q))
  have hinj : ∀ {i : Fin 3}, i ≠ 2 → Injective (g ∘ planeChart i) := fun {i} hi q q' e =>
    affineCoord.injective ((LeftInverse.injective (ProjectivePlane.chartFun_chartInv i))
      (hgi (planeChart_ne hi q) (planeChart_ne hi q') e))
  have hside : ∀ y, y ≠ chartInv 2 0 →
      g y ∈ range (g ∘ planeChart 1) ∪ range (g ∘ planeChart 0) := fun y hy => by
    obtain ⟨q, rfl | rfl⟩ := exists_planeChart hy
    exacts [Or.inl ⟨q, rfl⟩, Or.inr ⟨q, rfl⟩]
  have hleft : ∀ x, x ≠ ψ 0 → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ π (j x) := fun x hx => by
    obtain ⟨Φ, hΦx, hΦ⟩ := hj x hx
    have hs : Φ.symm (j x) = x := by
      rw [hΦ hΦx]
      exact Φ.left_inv hΦx
    refine ⟨{ Φ.symm with
      source := Φ.target ∩ Φ.symm ⁻¹' {ψ 0}ᶜ
      target := Φ.source ∩ {ψ 0}ᶜ
      map_source' := fun p hp => ⟨Φ.map_target hp.1, hp.2⟩
      map_target' := fun z hz => ⟨Φ.map_source hz.1, by
        show Φ.symm (Φ z) ≠ ψ 0
        exact (Φ.left_inv hz.1).symm ▸ hz.2⟩
      left_inv' := fun p hp => Φ.right_inv hp.1
      right_inv' := fun z hz => Φ.left_inv hz.1
      open_source := Φ.symm.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
        Φ.open_target isOpen_compl_singleton
      open_target := Φ.open_source.inter isOpen_compl_singleton
      contMDiffOn_toFun := Φ.contMDiffOn_invFun.mono inter_subset_left
      contMDiffOn_invFun := Φ.contMDiffOn_toFun.mono inter_subset_left }, ?_, fun p hp => ?_⟩
    · exact ⟨(hΦ hΦx).symm ▸ Φ.map_source hΦx, by rw [mem_preimage, hs]; exact hx⟩
    · show π p = Φ.symm p
      have e : j (Φ.symm p) = p := (hΦ (Φ.map_target hp.1)).trans (Φ.right_inv hp.1)
      exact (congrArg π e).symm.trans (hπj _ hp.2)
  refine ⟨π, ⟨fun p => ?_, hloc (by decide), hinj (by decide), hloc (by decide),
    hinj (by decide), hcomm (by decide), hcomm (by decide), ?_, ?_, ?_, ?_⟩, hπj, hπne⟩
  · rcases hcov p with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact (hleft x hx).contMDiffAt
    · have key : ∀ {i : Fin 3}, i ≠ 2 → ContDiff ℝ ∞ (collapseAt i) → ∀ q,
          ContMDiffAt (𝓡 4) (𝓡 4) ∞ π (g (planeChart i q)) := fun {i} hi hs q => by
        obtain ⟨Φ, hΦq, hΦ⟩ := hloc hi q
        have e : (g ∘ planeChart i) q = Φ q := hΦ hΦq
        have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (ψ ∘ collapseAt i ∘ Φ.symm) (Φ q) :=
          (hψ.contMDiff.comp hs.contMDiff).contMDiffAt.comp _
            (Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hΦq)))
        show ContMDiffAt (𝓡 4) (𝓡 4) ∞ π ((g ∘ planeChart i) q)
        rw [e]
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hΦq)] with p hp
        show π p = ψ (collapseAt i (Φ.symm p))
        rw [← hcomm hi]
        exact congrArg π ((hΦ (Φ.map_target hp)).trans (Φ.right_inv hp)).symm
      obtain ⟨q, rfl | rfl⟩ := exists_planeChart hy
      · exact key (by decide) ((contDiff_fst.mul contDiff_snd).prodMk contDiff_snd) q
      · exact key (by decide) (contDiff_snd.prodMk (contDiff_fst.mul contDiff_snd)) q
  · rintro p ⟨q, hq⟩
    rcases hcov p with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hπj x hx] at hq
      subst hq
      have hq0 : toR4 q ≠ 0 := fun e =>
        hx (congrArg ψ (toR4.injective (e.trans (map_zero toR4).symm)))
      rw [← toR4.symm_apply_apply q, hglue _ hq0]
      refine hside _ fun e => hq0 ?_
      have := congrArg (chartFun 2) e
      rwa [ProjectivePlane.chartFun_chartInv, ProjectivePlane.chartFun_chartInv,
        EuclideanGeometry.inversion_eq_center one_ne_zero] at this
    · exact hside y hy
  · intro p hp p' hp' e
    obtain ⟨x, hx, rfl⟩ := hπne p hp
    obtain ⟨x', hx', rfl⟩ := hπne p' hp'
    rw [hπj x hx, hπj x' hx'] at e
    rw [e]
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := hπne p hp
    exact hleft x hx
  · intro x
    by_cases hx : x = ψ 0
    · exact ⟨g (planeChart 0 0), (hcomm (by decide) 0).trans
        (hx ▸ by simp [collapseAt, collapseB, Prod.mk_zero_zero])⟩
    · exact ⟨j x, hπj x hx⟩

variable {X : ClosedFour}

/-- **A sum with a projective plane blows up a point.**  Positive coordinates at the point go
with the opposite of the complex orientation, negative ones with the complex one. -/
theorem exists_blowUp (oS : Manifold.Orientation (𝓡 4) ProjectivePlane)
    {ψ : C2 → Manifold.OverEuclidean 4 X.carrier}
    (hψ : IsLocalDiffeomorph 𝓘(ℝ, C2) (𝓡 4) ∞ ψ) (hψi : Injective ψ)
    (hor : (Manifold.Orientation.euclidean 4).Preserves
        (Manifold.OverEuclidean.orientation 4 X.orientation) (ψ ∘ toR4.symm) ∧
          oS = -ProjectivePlane.orientation ∨
      (Manifold.Orientation.euclidean 4).Reverses
        (Manifold.OverEuclidean.orientation 4 X.orientation) (ψ ∘ toR4.symm) ∧
          oS = ProjectivePlane.orientation) :
    ∃ (X' : ClosedFour) (π : Manifold.OverEuclidean 4 X'.carrier →
        Manifold.OverEuclidean 4 X.carrier) (bA bB : C2 → Manifold.OverEuclidean 4 X'.carrier),
      BordismB.IsProjectivePlaneSum oS X X' ∧ IsBlowUpAt ψ π bA bB ∧
      ∀ p, π p ≠ ψ 0 → (Manifold.OverEuclidean.orientation 4 X'.orientation).PreservesAt
        (Manifold.OverEuclidean.orientation 4 X.orientation) π p := by
  let e := Manifold.OverEuclidean.diffeomorph 4 X.carrier ∞
  have he : X.orientation.Preserves (Manifold.OverEuclidean.orientation 4 X.orientation) e :=
    Manifold.ModelChange.preserves_equiv _ _ _
  let i₁ : R4 → X.carrier := e.symm ∘ ψ ∘ toR4.symm
  have hψR : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (ψ ∘ toR4.symm) := fun v =>
    IsLocalDiffeomorphAt.comp _ _ (toR4.symm.toDiffeomorph.isLocalDiffeomorph v) (hψ _)
  have h1 : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ i₁ := fun v =>
    IsLocalDiffeomorphAt.comp _ _ (hψR v) (e.symm.isLocalDiffeomorph _)
  have h1i : Injective i₁ := e.symm.injective.comp (hψi.comp toR4.symm.injective)
  -- the orientation of the model which is positive at the point
  obtain ⟨o₄, hp₀, hr₀⟩ : ∃ o₄,
      (Manifold.Orientation.ofModel (𝓡 4) o₄).Preserves
        (Manifold.OverEuclidean.orientation 4 X.orientation) (ψ ∘ toR4.symm) ∧
      (Manifold.Orientation.ofModel (𝓡 4) o₄).Reverses oS (chartInv 2) := by
    rcases hor with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · refine ⟨BordismB.stdOrientation, h, fun v => ?_⟩
      show Manifold.Orientation.PreservesAt _ (- -ProjectivePlane.orientation) _ _
      rw [Manifold.Orientation.neg_neg]
      exact ProjectivePlane.preservesAt_chartInv 2 v
    · refine ⟨-BordismB.stdOrientation, fun v => ?_, fun v => ?_⟩
      · rw [← Manifold.Orientation.neg_ofModel]
        exact (h v).of_neg_right
      · rw [← Manifold.Orientation.neg_ofModel]
        exact (ProjectivePlane.preservesAt_chartInv 2 v).neg
  let ψS := BordismB.projectivePlaneModelDiffeo oS
  have hψS := BordismB.preserves_projectivePlaneModelDiffeo oS
  obtain ⟨X', j₁, j₂, hd⟩ := BordismB.exists_isSumData (o := o₄) (W := X)
    (S := BordismB.projectivePlaneModel oS) (i₁ := i₁) (i₂ := ψS.symm ∘ chartInv 2) h1 h1i
    (fun v => IsLocalDiffeomorphAt.comp _ _ (ProjectivePlane.isLocalDiffeomorph_chartInv 2 v)
      (ψS.symm.isLocalDiffeomorph _))
    (ψS.symm.injective.comp (LeftInverse.injective (ProjectivePlane.chartFun_chartInv 2)))
    (fun v => Manifold.Orientation.PreservesAt.comp (he.diffeomorph_symm _) (hp₀ v)
      (e.symm.contMDiff.mdifferentiableAt (by simp))
      ((hψR v).contMDiffAt.mdifferentiableAt (by simp)))
    (fun v => Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preserves_neg_neg_iff.2 hψS.diffeomorph_symm _) (hr₀ v)
      (ψS.symm.contMDiff.mdifferentiableAt (by simp))
      ((ProjectivePlane.isLocalDiffeomorph_chartInv 2 v).contMDiffAt.mdifferentiableAt (by simp)))
  let e' := Manifold.OverEuclidean.diffeomorph 4 X'.carrier ∞
  have he' : X'.orientation.Preserves (Manifold.OverEuclidean.orientation 4 X'.orientation) e' :=
    Manifold.ModelChange.preserves_equiv _ _ _
  have hi0 : i₁ 0 = e.symm (ψ 0) := by simp [i₁]
  have hne₁ : ∀ {x}, x ≠ ψ 0 → e.symm x ≠ i₁ 0 := fun hx h =>
    hx (e.symm.injective (h.trans hi0))
  have hne₂ : ∀ {y}, y ≠ chartInv 2 0 → ψS.symm y ≠ (ψS.symm ∘ chartInv 2) 0 := fun hy h =>
    hy (ψS.symm.injective h)
  obtain ⟨π, hπ, hπj, hπne⟩ := exists_isBlowUpAt hψ hψi (j := e' ∘ j₁ ∘ e.symm)
    (g := e' ∘ j₂ ∘ ψS.symm)
    (fun x hx => IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (e.symm.isLocalDiffeomorph x) (hd.smooth₁ ⟨_, hne₁ hx⟩)) (e'.isLocalDiffeomorph _))
    (fun x hx y hy h => e.symm.injective (hd.injOn₁ (hne₁ hx) (hne₁ hy) (e'.injective h)))
    (fun y hy => IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (ψS.symm.isLocalDiffeomorph y) (hd.smooth₂ ⟨_, hne₂ hy⟩)) (e'.isLocalDiffeomorph _))
    (fun x hx y hy h => ψS.symm.injective (hd.injOn₂ (hne₂ hx) (hne₂ hy) (e'.injective h)))
    (fun p => by
      rcases hd.cover.ge (mem_univ (e'.symm p)) with ⟨x, hx, h⟩ | ⟨y, hy, h⟩
      · refine Or.inl ⟨e x, fun h' => hx ?_, ?_⟩
        · show x = i₁ 0
          rw [hi0, ← h', e.symm_apply_apply]
        · simp [h]
      · refine Or.inr ⟨ψS y, fun h' => hy ?_, ?_⟩
        · show y = (ψS.symm ∘ chartInv 2) 0
          rw [Function.comp_apply, ← h', ψS.symm_apply_apply]
        · simp [h])
    (fun x hx y hy h => by
      obtain ⟨v, hv, hxv, hyv⟩ := hd.exists_of_eq (hne₁ hx) (hne₂ hy) (e'.injective h)
      exact ⟨v, hv, e.symm.injective hxv, ψS.symm.injective hyv⟩)
    (fun v hv => congrArg e' (hd.glue v hv))
  refine ⟨X', π, _, _, BordismB.isProjectivePlaneSum_of_isInteriorSum hd.isInteriorSum, hπ,
    fun p hp => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hπne p hp
  have hlocj : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (e' ∘ j₁ ∘ e.symm) x :=
    IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (e.symm.isLocalDiffeomorph x) (hd.smooth₁ ⟨_, hne₁ hx⟩)) (e'.isLocalDiffeomorph _)
  have hpj : (Manifold.OverEuclidean.orientation 4 X.orientation).PreservesAt
      (Manifold.OverEuclidean.orientation 4 X'.orientation) (e' ∘ j₁ ∘ e.symm) x :=
    Manifold.Orientation.PreservesAt.comp (he' _)
      (Manifold.Orientation.PreservesAt.comp (hd.preserves₁ _ (hne₁ hx)) (he.diffeomorph_symm x)
        ((hd.smooth₁ ⟨_, hne₁ hx⟩).contMDiffAt.mdifferentiableAt (by simp))
        (e.symm.contMDiff.mdifferentiableAt (by simp)))
      (e'.contMDiff.mdifferentiableAt (by simp))
      ((IsLocalDiffeomorphAt.comp _ _ (e.symm.isLocalDiffeomorph x)
        (hd.smooth₁ ⟨_, hne₁ hx⟩)).contMDiffAt.mdifferentiableAt (by simp))
  refine Manifold.Orientation.PreservesAt.of_comp_right hpj
    (((Manifold.OverEuclidean.orientation 4 X.orientation).preservesAt_id x).congr_of_eventuallyEq
      ?_) (hπ.contMDiff.mdifferentiableAt (by simp)) (hlocj.contMDiffAt.mdifferentiableAt (by simp))
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
  exact (hπj z hz).symm

end HandleCalculus.Wall.BlowUp

end
