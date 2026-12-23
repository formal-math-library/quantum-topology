/-
The value of a ring whose disc avoids a graph.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Union
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.PushData
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.SlabRing
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.TiltedCircle
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The value of a ring

A flat cube fits round the disc of a ring inside every open set that contains the disc. So a ring
whose disc avoids a graph counts beside it with the dimension of its colour, in either direction
and with any constant framing angle.

## Main definitions

* `LatticeConjectures.Skein.ringCube`: the flat cube round a disc.

## Main results

* `LatticeConjectures.Skein.IsRegionInvariant.map_sup_framedRing`: the value of a ring.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Exists RibbonSkein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-- The factor by which the flat cube divides the two coordinates of the plane, so that the whole
plane goes into a disc. -/
def ringRoot (A u v : ℝ) : ℝ :=
  Real.sqrt (1 + A ^ 2 * (u ^ 2 + v ^ 2))

/-- The map of space onto the open cylinder of radius `K / A` and half height `ε π / 2` round
the point at the height `w` of the axis. -/
def ringCube (K A ε w : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (K * ((p.1 - 1 / 2) / ringRoot A (p.1 - 1 / 2) (p.2.1 - 1 / 2)),
    K * ((p.2.1 - 1 / 2) / ringRoot A (p.1 - 1 / 2) (p.2.1 - 1 / 2)),
    w + ε * Real.arctan (p.2.2 - 1 / 2))

/-- The root is positive. -/
theorem ringRoot_pos (A u v : ℝ) : 0 < ringRoot A u v :=
  Real.sqrt_pos.2 (by positivity)

/-- The square of the root. -/
theorem sq_ringRoot (A u v : ℝ) : ringRoot A u v ^ 2 = 1 + A ^ 2 * (u ^ 2 + v ^ 2) :=
  Real.sq_sqrt (by positivity)

/-- The flat cube is smooth. -/
theorem contDiff_ringCube (K A ε w : ℝ) : ContDiff ℝ ∞ (ringCube K A ε w) := by
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 - 1 / 2 := contDiff_fst.sub contDiff_const
  have hv : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 - 1 / 2 :=
    (contDiff_fst.comp contDiff_snd).sub contDiff_const
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ringRoot A (p.1 - 1 / 2) (p.2.1 - 1 / 2) :=
    (contDiff_const.add (contDiff_const.mul ((hu.pow 2).add (hv.pow 2)))).sqrt fun p => by
      positivity
  exact (contDiff_const.mul (hu.div hs fun p => (ringRoot_pos _ _ _).ne')).prodMk
    ((contDiff_const.mul (hv.div hs fun p => (ringRoot_pos _ _ _).ne')).prodMk
      (contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp
        ((contDiff_snd.comp contDiff_snd).sub contDiff_const)))))

/-- The root is symmetric in its two coordinates. -/
theorem ringRoot_comm (A u v : ℝ) : ringRoot A u v = ringRoot A v u := by
  simp only [ringRoot, add_comm (u ^ 2)]

/-- The derivatives of the planar coordinates of the flat cube along one of them. -/
theorem hasDerivAt_div_ringRoot (A u v : ℝ) :
    HasDerivAt (fun t => t / ringRoot A t v) ((1 + A ^ 2 * v ^ 2) / ringRoot A u v ^ 3) u ∧
      HasDerivAt (fun t => v / ringRoot A t v) (-(A ^ 2 * u * v) / ringRoot A u v ^ 3) u := by
  have hs := ringRoot_pos A u v
  have hne : 1 + A ^ 2 * (u ^ 2 + v ^ 2) ≠ 0 := by positivity
  have h : HasDerivAt (fun t => ringRoot A t v) (A ^ 2 * u / ringRoot A u v) u := by
    have h := ((((hasDerivAt_id u).fun_pow 2).add_const (v ^ 2)).const_mul (A ^ 2)).const_add 1
    refine (h.sqrt hne).congr_deriv ?_
    change A ^ 2 * (2 * u ^ (2 - 1) * 1) / (2 * ringRoot A u v) = _
    simp only [show 2 - 1 = 1 from rfl, pow_one]
    field_simp
  refine ⟨((hasDerivAt_id u).fun_div h hs.ne').congr_deriv ?_,
    ((hasDerivAt_const u v).fun_div h hs.ne').congr_deriv ?_⟩
  · simp only [id]
    field_simp
    linear_combination sq_ringRoot A u v
  · field_simp
    ring

/-- The differential of the flat cube on the three basis vectors. -/
theorem fderiv_ringCube (K A ε w : ℝ) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (ringCube K A ε w) p (1, 0, 0) =
        (K * ((1 + A ^ 2 * (p.2.1 - 1 / 2) ^ 2) / ringRoot A (p.1 - 1 / 2) (p.2.1 - 1 / 2) ^ 3),
          K * (-(A ^ 2 * (p.1 - 1 / 2) * (p.2.1 - 1 / 2)) /
            ringRoot A (p.1 - 1 / 2) (p.2.1 - 1 / 2) ^ 3), 0) ∧
      fderiv ℝ (ringCube K A ε w) p (0, 1, 0) =
        (K * (-(A ^ 2 * (p.1 - 1 / 2) * (p.2.1 - 1 / 2)) /
            ringRoot A (p.1 - 1 / 2) (p.2.1 - 1 / 2) ^ 3),
          K * ((1 + A ^ 2 * (p.1 - 1 / 2) ^ 2) / ringRoot A (p.1 - 1 / 2) (p.2.1 - 1 / 2) ^ 3), 0) ∧
      fderiv ℝ (ringCube K A ε w) p (0, 0, 1) =
        (0, 0, ε * (1 / (1 + (p.2.2 - 1 / 2) ^ 2))) := by
  obtain ⟨x, y, z⟩ := p
  have hd := (contDiff_ringCube K A ε w).differentiable (by simp) (x, y, z)
  set u := x - 1 / 2
  set v := y - 1 / 2
  obtain ⟨hu₁, hu₂⟩ := hasDerivAt_div_ringRoot A u v
  obtain ⟨hv₁, hv₂⟩ := hasDerivAt_div_ringRoot A v u
  refine ⟨?_, ?_, ?_⟩
  · exact (hd.hasFDerivAt.comp_hasDerivAt x (f := fun t : ℝ => (t, y, z))
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x (y, z)))).unique
      (((hu₁.comp_sub_const x (1 / 2)).const_mul K).prodMk
        (((hu₂.comp_sub_const x (1 / 2)).const_mul K).prodMk
          (hasDerivAt_const x (w + ε * Real.arctan (z - 1 / 2)))))
  · simp only [ringRoot_comm A v u] at hv₁ hv₂
    refine (hd.hasFDerivAt.comp_hasDerivAt y (f := fun t : ℝ => (x, t, z))
      ((hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y z)))).unique ?_
    have h := ((hv₂.comp_sub_const y (1 / 2)).const_mul K).prodMk
      (((hv₁.comp_sub_const y (1 / 2)).const_mul K).prodMk
        (hasDerivAt_const y (w + ε * Real.arctan (z - 1 / 2))))
    simp only [ringRoot_comm A _ u, show A ^ 2 * v * u = A ^ 2 * u * v by ring] at h
    exact h
  · refine (hd.hasFDerivAt.comp_hasDerivAt z (f := fun t : ℝ => (x, y, t))
      ((hasDerivAt_const z x).prodMk ((hasDerivAt_const z y).prodMk (hasDerivAt_id z)))).unique ?_
    refine (hasDerivAt_const z (K * (u / ringRoot A u v))).prodMk
      ((hasDerivAt_const z (K * (v / ringRoot A u v))).prodMk ?_)
    refine (((((hasDerivAt_id z).sub_const (1 / 2))).arctan.const_mul ε).const_add w).congr_deriv ?_
    simp

/-- The flat cube keeps the orientation of space. -/
theorem det3_fderiv_ringCube_pos {K ε : ℝ} (hK : K ≠ 0) (hε : 0 < ε) (A w : ℝ)
    (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (ringCube K A ε w) p (1, 0, 0)) (fderiv ℝ (ringCube K A ε w) p (0, 1, 0))
      (fderiv ℝ (ringCube K A ε w) p (0, 0, 1)) := by
  obtain ⟨e1, e2, e3⟩ := fderiv_ringCube K A ε w p
  rw [e1, e2, e3]
  set u := p.1 - 1 / 2
  set v := p.2.1 - 1 / 2
  set z := p.2.2 - 1 / 2
  have hs := ringRoot_pos A u v
  have hsq := sq_ringRoot A u v
  have e : det3 (K * ((1 + A ^ 2 * v ^ 2) / ringRoot A u v ^ 3),
      K * (-(A ^ 2 * u * v) / ringRoot A u v ^ 3), 0)
      (K * (-(A ^ 2 * u * v) / ringRoot A u v ^ 3),
        K * ((1 + A ^ 2 * u ^ 2) / ringRoot A u v ^ 3), 0) (0, 0, ε * (1 / (1 + z ^ 2))) =
      K ^ 2 / ringRoot A u v ^ 4 * (ε * (1 / (1 + z ^ 2))) := by
    simp only [det3]
    field_simp
    linear_combination -(K * ε) * hsq
  rw [e]
  positivity

/-- The flat cube is injective. -/
theorem injective_ringCube {K ε : ℝ} (hK : K ≠ 0) (hε : ε ≠ 0) (A w : ℝ) :
    Function.Injective (ringCube K A ε w) := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  simp only [ringCube, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hz : z = z' := by
    have := Real.arctan_injective (mul_left_cancel₀ hε (add_left_cancel h3))
    linarith
  have h1' := mul_left_cancel₀ hK h1
  have h2' := mul_left_cancel₀ hK h2
  set u := x - 1 / 2
  set v := y - 1 / 2
  set u' := x' - 1 / 2
  set v' := y' - 1 / 2
  have hs := ringRoot_pos A u v
  have hs' := ringRoot_pos A u' v'
  rw [div_eq_div_iff hs.ne' hs'.ne'] at h1' h2'
  have hs2 : ringRoot A u v ^ 2 = ringRoot A u' v' ^ 2 := by
    linear_combination ringRoot A u' v' ^ 2 * sq_ringRoot A u v -
      ringRoot A u v ^ 2 * sq_ringRoot A u' v' +
      A ^ 2 * (u * ringRoot A u' v' + u' * ringRoot A u v) * h1' +
      A ^ 2 * (v * ringRoot A u' v' + v' * ringRoot A u v) * h2'
  have hss : ringRoot A u v = ringRoot A u' v' :=
    (pow_left_inj₀ hs.le hs'.le two_ne_zero).1 hs2
  rw [hss] at h1' h2'
  have hu := mul_right_cancel₀ hs'.ne' h1'
  have hv := mul_right_cancel₀ hs'.ne' h2'
  simp only [u, u', v, v', sub_left_inj] at hu hv
  rw [hu, hv, hz]

/-- The flat cube lies in its cylinder. -/
theorem ringCube_mem {K A ε : ℝ} (hK : 0 < K) (hA : 0 < A) (hε : 0 < ε) (w : ℝ)
    (p : ℝ × ℝ × ℝ) :
    planarNorm (ringCube K A ε w p) ≤ K / A ∧
      |(ringCube K A ε w p).2.2 - w| ≤ ε * (Real.pi / 2) := by
  refine ⟨?_, ?_⟩
  · rw [planarNorm, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    simp only [ringCube]
    set u := p.1 - 1 / 2
    set v := p.2.1 - 1 / 2
    have hs := ringRoot_pos A u v
    have hsq := sq_ringRoot A u v
    rw [mul_pow, mul_pow, div_pow, div_pow, ← mul_add, ← add_div, div_pow, hsq]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · simp only [ringCube, add_sub_cancel_left, abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left
      (abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩) hε.le

/-- A closed disc inside an open set has a closed cylinder round it inside the set. -/
theorem exists_cylinder_subset {G : Set (ℝ × ℝ × ℝ)} (hG : IsOpen G) {r : ℝ} (hr : 0 < r) {w : ℝ}
    (hdisc : ∀ q, planarNorm q ≤ r → q.2.2 = w → q ∈ G) :
    ∃ δ > 0, ∀ q, planarNorm q ≤ r + δ → |q.2.2 - w| ≤ δ → q ∈ G := by
  have hK : IsCompact {q : ℝ × ℝ × ℝ | planarNorm q ≤ r ∧ q.2.2 = w} :=
    (isCompact_planarNorm_le r |w|).of_isClosed_subset
      ((isClosed_le continuous_planarNorm continuous_const).inter
        (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const))
      fun q hq => ⟨hq.1, hq.2.symm ▸ le_rfl⟩
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hG fun q hq => hdisc q hq.1 hq.2
  refine ⟨δ, hδ, fun q hq hw => hsub ?_⟩
  rcases le_or_gt (planarNorm q) r with h | h
  · refine Metric.mem_cthickening_of_dist_le q (q.1, q.2.1, w) δ _ ⟨h, rfl⟩ ?_
    simp only [Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_le hδ.le (max_le hδ.le hw)
  · have hn : 0 < planarNorm q := hr.trans h
    set μ := r / planarNorm q
    have hμ : μ ≤ 1 := ((div_lt_one hn).2 h).le
    refine Metric.mem_cthickening_of_dist_le q (μ * q.1, μ * q.2.1, w) δ _ ⟨?_, rfl⟩ ?_
    · rw [planarNorm_mul (by positivity), div_mul_cancel₀ _ hn.ne']
    · have key : ∀ x : ℝ, |x| ≤ planarNorm q → |x - μ * x| ≤ δ := fun x hx => by
        rw [show x - μ * x = (1 - μ) * x by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 hμ)]
        refine (mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hμ)).trans ?_
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hn.ne']
        linarith
      simp only [Prod.dist_eq, Real.dist_eq]
      exact max_le (key _ (abs_le_planarNorm q).1) (max_le (key _ (abs_le_planarNorm q).2) hw)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The flat cube carries the round annulus to the ring framed by the axis. -/
theorem shapeFigure_roundAnnulus_ringCube (X : C) (d : Bool) {K ε r : ℝ} (hε : 0 < ε) (A w : ℝ)
    (hr : K / 4 / Real.sqrt (1 + A ^ 2 / 16) = r) :
    shapeFigure ((Diagram.roundAnnulus X d).shape.move (ringCube K A ε w)) =
      shapeFigure (slabRing X d r w) := by
  have hs : (fun s => ringCube K A ε w (roundStrand s)) = ringStrand r w := by
    funext s
    have hroot : ringRoot A (1 / 4 * Real.cos (2 * Real.pi * s))
        (1 / 4 * Real.sin (2 * Real.pi * s)) = Real.sqrt (1 + A ^ 2 / 16) := by
      rw [ringRoot]
      congr 1
      linear_combination A ^ 2 / 16 * Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    simp only [ringCube, roundStrand, add_sub_cancel_left, sub_self, Real.arctan_zero, hroot,
      ringStrand, ← hr]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have hf : ∀ s, fderiv ℝ (ringCube K A ε w) (roundStrand s) (0, 0, 1) =
      ε • ringFraming 0 s := fun s => by
    rw [(fderiv_ringCube K A ε w (roundStrand s)).2.2]
    simp [roundStrand, ringFraming]
  refine Prod.ext ?_ (Set.ext fun x => ⟨fun ⟨c, _⟩ => (id c : Fin 0).elim0,
    fun ⟨c, _⟩ => (id c : Fin 0).elim0⟩)
  ext z
  simp only [shapeFigure, mem_ofPred_eq]
  constructor
  · rintro ⟨i, s, hs', a, ha, b, hb, c, rfl⟩
    refine ⟨i, s, hs', a, ha, b * ε, mul_pos hb hε, c, ?_⟩
    change (ringCube K A ε w (roundStrand s), (a * outward d) • deriv (fun s =>
      ringCube K A ε w (roundStrand s)) s, b • fderiv ℝ (ringCube K A ε w) (roundStrand s) (0, 0, 1)
      + c • deriv (fun s => ringCube K A ε w (roundStrand s)) s, X) = _
    rw [hf, hs, smul_smul]
    exact Prod.ext (congrFun hs s) rfl
  · rintro ⟨i, s, hs', a, ha, b, hb, c, rfl⟩
    refine ⟨i, s, hs', a, ha, b / ε, div_pos hb hε, c, ?_⟩
    change _ = (ringCube K A ε w (roundStrand s), (a * outward d) • deriv (fun s =>
      ringCube K A ε w (roundStrand s)) s, (b / ε) • fderiv ℝ (ringCube K A ε w) (roundStrand s)
      (0, 0, 1) + c • deriv (fun s => ringCube K A ε w (roundStrand s)) s, X)
    rw [hf, hs, smul_smul, div_mul_cancel₀ _ hε.ne']
    exact Prod.ext (congrFun hs s).symm rfl

variable [BraidedCategory C] {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : Manifold.Orientation I M} {X : Type*} [AddCommGroup X] [Module k X]
  {θ : 𝟭 C ≅ 𝟭 C} {U : Set M} {f : InManifold C o → X} {ψ : ℝ × ℝ × ℝ → M}
  {N : Set (ℝ × ℝ × ℝ)} {T T' : InManifold C o}

omit [CompleteSpace E] in
/-- **A ring whose disc avoids a graph counts with the dimension of its colour**, in either
direction and framed at any constant angle to the axis. -/
theorem IsRegionInvariant.map_sup_framedRing (hf : IsRegionInvariant k θ U f)
    (hθ : TensorCat.IsRibbon θ) (hψ : IsSpaceChart o ψ N) (hU : IsOpen U) (hT : T.support ⊆ U)
    {r : ℝ} (hr : 0 < r) {w : ℝ}
    (hdisc : ∀ q, planarNorm q ≤ r → q.2.2 = w → q ∈ N ∧ ψ q ∈ U ∧ ψ q ∉ T.support)
    {V : C} {e : k} (he : TensorCat.ribbonDim θ V = e • 𝟙 (𝟙_ C)) (d : Bool) (a : ℝ)
    (hT' : T'.figure = T.figure ⊔ Figure.image I ψ (shapeFigure (framedRing V d r w a))) :
    f T' = e • f T := by
  have hclosed : IsClosed T.support := T.isCompact_support.isClosed
  set G : Set (ℝ × ℝ × ℝ) := N ∩ ψ ⁻¹' (U ∩ T.supportᶜ) with hGdef
  have hG : IsOpen G :=
    hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen (hU.inter hclosed.isOpen_compl)
  obtain ⟨δ, hδ, hcyl⟩ := exists_cylinder_subset hG hr (w := w) fun q hq hw =>
    ⟨(hdisc q hq hw).1, (hdisc q hq hw).2⟩
  have hk : 0 < (r + δ) ^ 2 - r ^ 2 := by nlinarith
  set A : ℝ := 4 * r / Real.sqrt ((r + δ) ^ 2 - r ^ 2) with hAdef
  set K : ℝ := (r + δ) * A with hKdef
  set ε : ℝ := δ * (2 / Real.pi) with hεdef
  have hA : 0 < A := by positivity
  have hK : 0 < K := by positivity
  have hε : 0 < ε := by positivity
  have hrad : K / 4 / Real.sqrt (1 + A ^ 2 / 16) = r := by
    have h1 : Real.sqrt (1 + A ^ 2 / 16) = (r + δ) / Real.sqrt ((r + δ) ^ 2 - r ^ 2) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), div_mul_div_comm,
        Real.mul_self_sqrt hk.le, hAdef, div_pow, Real.sq_sqrt hk.le]
      field_simp
      ring
    rw [h1, hKdef, hAdef]
    field_simp
  have hmem : ∀ p, ringCube K A ε w p ∈ G := fun p => by
    obtain ⟨h1, h2⟩ := ringCube_mem hK hA hε w p
    refine hcyl _ (h1.trans (le_of_eq ?_)) (h2.trans (le_of_eq ?_))
    · rw [hKdef]
      field_simp
    · rw [hεdef]
      field_simp
  have hrc := contDiff_ringCube K A ε w
  have hβ : IsOrientedCube o (ψ ∘ ringCube K A ε w) := by
    refine ⟨fun p => (hψ.contMDiffOn.contMDiffAt (hψ.isOpen.mem_nhds (hmem p).1)).comp p
      hrc.contMDiff.contMDiffAt, fun p => (hψ.preservesAt _ (hmem p).1).comp
        (preservesAt_space_of_det3_pos (det3_fderiv_ringCube_pos hK.ne' hε A w p))
        (hψ.mdifferentiableAt (hmem p).1) (hrc.differentiable (by simp) p).mdifferentiableAt, ?_⟩
    intro p _ q _ h
    exact injective_ringCube hK.ne' hε.ne' A w (hψ.injOn (hmem p).1 (hmem q).1 h)
  have hcubeU : (ψ ∘ ringCube K A ε w) '' Icc 0 1 ⊆ U :=
    image_subset_iff.2 fun p _ => (hmem p).2.1
  have hdisj : Disjoint T.support ((ψ ∘ ringCube K A ε w) '' Icc 0 1) :=
    disjoint_right.2 (forall_mem_image.2 fun p _ => (hmem p).2.2)
  -- the ring framed by the axis
  have haxis : ∀ {T₀ : InManifold C o},
      T₀.figure = T.figure ⊔ Figure.image I ψ (shapeFigure (slabRing V d r w)) →
        f T₀ = e • f T := fun {T₀} h₀ => by
    refine hf.map_sup_tiltedCircle hθ hβ hcubeU hT hdisj he d 0 0 (h₀.trans ?_)
    rw [figure_tiltedCircle_zero, ← shapeFigure_roundAnnulus_ringCube V d hε A w hrad]
    exact congrArg (T.figure ⊔ ·) (image_shapeFigure_move_eq
      (Diagram.roundAnnulus V d).isLoose_shape (fun p _ => hψ.mdifferentiableAt (hmem p).1)
      (fun p _ => hrc.differentiable (by simp) p) fun p _ => Filter.EventuallyEq.rfl)
  -- turning the framing beside the graph
  have hring : ∀ q, planarNorm q ∈ uIcc r r → q.2.2 ∈ uIcc w w →
      q ∈ N ∧ ψ q ∈ U \ T.support := fun q hq hw => by
    simp only [uIcc_self, mem_singleton_iff] at hq hw
    exact hdisc q hq.le hw
  have hN : ∀ b, shapePoints (framedRing V d r w b) ⊆ N := fun b => by
    rw [shapePoints_framedRing V d hr]
    exact fun q hq => (hdisc q hq.1.le hq.2).1
  obtain ⟨R, hR⟩ := exists_looseGraph hψ (isLoose_framedRing V d hr w a) (hN a)
  obtain ⟨R₀, hR₀⟩ := exists_looseGraph hψ (isLoose_framedRing V d hr w 0) (hN 0)
  have hmove := isLooseMove_framedRing hψ V d hr hr hring a 0 hR hR₀
  have hd1 : Disjoint R.support T.support :=
    disjoint_left.2 fun x hx => (hmove.support_subset.1 hx).2
  have hd2 : Disjoint R₀.support T.support :=
    disjoint_left.2 fun x hx => (hmove.support_subset.2 hx).2
  have h := hmove.unionGraph (K := T) disjoint_sdiff_self_left
  have e1 : unionGraph R T = T' := InManifold.ext_figure (by
    rw [figure_unionGraph hd1, hT', hR, sup_comm])
  rw [← e1, hf.map_move _ _ (h.mono (union_subset sdiff_subset hT))]
  exact haxis (by rw [figure_unionGraph hd2, hR₀, sup_comm])

end LatticeConjectures.Skein
