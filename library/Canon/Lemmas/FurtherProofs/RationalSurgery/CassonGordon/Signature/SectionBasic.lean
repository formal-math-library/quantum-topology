/-
Elementary properties of a section with a tube, and the two open parts it defines.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Signature.SectionData
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Signature.TubePush

/-!
# The tube and the body of a section

Polar coordinates of the tube, the invariant parts `1/4 < ‖s‖` and `‖s‖ < 1/4` of the manifold,
and the push of the annulus between them.

## Main results

* `AlgebraicTopology.TubedSection.exists_polar`.
* `AlgebraicTopology.TubedSection.exists_homotopic_outward`.
* `AlgebraicTopology.TubedSection.exists_homotopic_displace_core`.
-/

open Set Topology Pointwise

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology.TubedSection

open FurtherProofs.RationalSurgery

variable {G : Type} [CommGroup G] {χ : G →* Circle} {M : Type} [TopologicalSpace M]
  [MulAction G M] {F : Type} [TopologicalSpace F] [MulAction G F] (S : TubedSection χ M F)

/-- The norm of the value is invariant. -/
theorem norm_fn_smul (g : G) (x : M) : ‖S.fn (g • x)‖ = ‖S.fn x‖ := by
  rw [S.fn_smul, norm_mul, Circle.norm_coe, one_mul]

/-- A point of small value is on the tube. -/
theorem exists_tube {x : M} (h : ‖S.fn x‖ < 1) :
    ∃ a, ∃ z : Metric.ball (0 : ℂ) 1, S.tube (a, z) = x := by
  obtain ⟨p, hp⟩ := S.range_tube.ge h
  exact ⟨p.1, p.2, hp⟩

/-- The value at a polar point. -/
theorem fn_polar (x : F) (r : Ioo (0 : ℝ) 1) (θ : Circle) :
    S.fn (S.polar (x, r, θ) : M) = ((r : ℝ) : ℂ) * (θ : ℂ) :=
  S.fn_tube _

/-- The radius of a polar point. -/
theorem norm_fn_polar (x : F) (r : Ioo (0 : ℝ) 1) (θ : Circle) :
    ‖S.fn (S.polar (x, r, θ) : M)‖ = r := by
  rw [fn_polar, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg r.2.1.le]

/-- A nonzero point of small value is a polar point. -/
theorem exists_polar (y : S.Punctured) (h : ‖S.fn (y : M)‖ < 1) :
    ∃ (x : F) (r : Ioo (0 : ℝ) 1) (θ : Circle),
      y = S.polar (x, r, θ) ∧ (r : ℝ) = ‖S.fn (y : M)‖ := by
  obtain ⟨a, z, hz⟩ := S.exists_tube h
  have hn := norm_pos_iff.2 y.2
  refine ⟨a, ⟨‖S.fn (y : M)‖, hn, h⟩, S.phase y, Subtype.ext ?_, rfl⟩
  show (y : M) = S.tube (polarCoords (a, _, S.phase y))
  refine hz.symm.trans (congrArg S.tube (Prod.ext rfl (Subtype.ext ?_)))
  show (z : ℂ) = ((‖S.fn (y : M)‖ : ℝ) : ℂ) * (S.fn (y : M) / ((‖S.fn (y : M)‖ : ℝ) : ℂ))
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn.ne'), ← hz, S.fn_tube]

/-- The part away from the zeros. -/
def outer : Set M := {x | 1 / 4 < ‖S.fn x‖}

/-- The part near the zeros. -/
def core : Set M := {x | ‖S.fn x‖ < 1 / 4}

/-- The annulus between them. -/
def seam : Set M := {x | 1 / 5 < ‖S.fn x‖ ∧ ‖S.fn x‖ < 3 / 10}

/-- The part away from the zeros is open. -/
theorem isOpen_outer : IsOpen S.outer := isOpen_lt continuous_const S.fn.continuous.norm

/-- The part near the zeros is open. -/
theorem isOpen_core : IsOpen S.core := isOpen_lt S.fn.continuous.norm continuous_const

/-- The annulus is open. -/
theorem isOpen_seam : IsOpen S.seam :=
  (isOpen_lt continuous_const S.fn.continuous.norm).inter
    (isOpen_lt S.fn.continuous.norm continuous_const)

/-- The three parts cover. -/
theorem outer_union_core_union_seam : S.outer ∪ S.core ∪ S.seam = univ := by
  refine eq_univ_of_forall fun x => ?_
  rcases lt_trichotomy ‖S.fn x‖ (1 / 4) with h | h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨by rw [h]; norm_num, by rw [h]; norm_num⟩
  · exact Or.inl (Or.inl h)

/-- The two parts are disjoint. -/
theorem disjoint_outer_core : Disjoint S.outer S.core :=
  disjoint_left.2 fun _ h h' => lt_asymm (show (1 : ℝ) / 4 < _ from h) h'

/-- The part away from the zeros is invariant. -/
theorem smul_outer (g : G) : g • S.outer = S.outer := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem]
  show 1 / 4 < ‖S.fn (g⁻¹ • x)‖ ↔ 1 / 4 < ‖S.fn x‖
  rw [norm_fn_smul]

/-- The part near the zeros is invariant. -/
theorem smul_core (g : G) : g • S.core = S.core := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem]
  show ‖S.fn (g⁻¹ • x)‖ < 1 / 4 ↔ ‖S.fn x‖ < 1 / 4
  rw [norm_fn_smul]

/-- The inclusion of the punctured disc bundle in the disc bundle. -/
def puncturedDisc : C(F × {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1}, F × Metric.ball (0 : ℂ) 1) :=
  ⟨fun p => (p.1, ⟨p.2.1, mem_ball_zero_iff.2 p.2.2.2⟩), by fun_prop⟩

/-- The tube has nonzero values off its core. -/
theorem fn_puncturedDisc_ne_zero (p : F × {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1}) :
    S.fn (S.tube (puncturedDisc p)) ≠ 0 := by
  rw [S.fn_tube]
  exact p.2.2.1

/-- The tube without its core as a set of points with nonzero value. -/
def puncturedTube : C(F × {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1}, S.Punctured) :=
  ⟨fun p => ⟨S.tube (puncturedDisc p), S.fn_puncturedDisc_ne_zero p⟩,
    Continuous.subtype_mk (S.tube.continuous.comp puncturedDisc.continuous) _⟩

/-- The punctured tube is openly embedded. -/
theorem isOpenEmbedding_puncturedTube : IsOpenEmbedding S.puncturedTube := by
  have hd : IsOpen {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1} :=
    isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  have hi : IsOpenEmbedding fun z : {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1} =>
      (⟨z.1, mem_ball_zero_iff.2 z.2.2⟩ : Metric.ball (0 : ℂ) 1) :=
    IsOpenEmbedding.of_comp _ Metric.isOpen_ball.isOpenEmbedding_subtypeVal
      hd.isOpenEmbedding_subtypeVal
  exact IsOpenEmbedding.of_comp _
    ((isOpen_ne_fun S.fn.continuous continuous_const).isOpenEmbedding_subtypeVal)
    (S.isOpenEmbedding_tube.comp (IsOpenEmbedding.id.prodMap hi))

/-- In any manifold in which the nonzero values sit openly, a map homotopic to the identity
pushes the annulus to the part away from the zeros. -/
theorem exists_homotopic_outward [CompactSpace F] {X : Type*} [TopologicalSpace X] [T2Space X]
    {j : C(S.Punctured, X)} (hj : IsOpenEmbedding j) :
    ∃ h : C(X, X), h.Homotopic (ContinuousMap.id X) ∧
      ∀ y : S.Punctured, (y : M) ∈ S.seam → ∃ y' : S.Punctured, (y' : M) ∈ S.outer ∧
        h (j y) = j y' := by
  obtain ⟨h, hh, hpush⟩ := exists_homotopic_radial_push (T := j.comp S.puncturedTube)
    (hj.comp S.isOpenEmbedding_puncturedTube)
  refine ⟨h, hh, fun y hy => ?_⟩
  obtain ⟨a, z, hz⟩ := S.exists_tube (x := (y : M)) (by linarith [hy.2])
  have hval : (z : ℂ) = S.fn (y : M) := by rw [← hz, S.fn_tube]
  have hy' : y = S.puncturedTube (a, ⟨z, by rw [hval]; exact y.2, mem_ball_zero_iff.1 z.2⟩) :=
    Subtype.ext hz.symm
  obtain ⟨z', hz', hzz'⟩ := hpush a ⟨z, by rw [hval]; exact y.2, mem_ball_zero_iff.1 z.2⟩
    (show 1 / 5 < ‖(z : ℂ)‖ by rw [hval]; exact hy.1)
    (show ‖(z : ℂ)‖ < 3 / 10 by rw [hval]; exact hy.2)
  refine ⟨S.puncturedTube (a, z'), ?_, ?_⟩
  · show 1 / 4 < ‖S.fn (S.tube (puncturedDisc (a, z')))‖
    rw [S.fn_tube]
    exact hz'
  · rw [hy']
    exact hzz'

/-- A map homotopic to the identity displaces the part near the zeros. -/
theorem exists_homotopic_displace_core [CompactSpace F] [T2Space M] :
    ∃ h : C(M, M), h.Homotopic (ContinuousMap.id M) ∧ Disjoint S.core (h ⁻¹' S.core) := by
  obtain ⟨h, hh, hdisj⟩ := exists_homotopic_displacement S.isOpenEmbedding_tube
  have hsub : S.core ⊆ S.tube '' {p | ‖(p.2 : ℂ)‖ < 1 / 4} := fun x hx => by
    obtain ⟨a, z, rfl⟩ := S.exists_tube (x := x) (by linarith [show ‖S.fn x‖ < 1 / 4 from hx])
    exact ⟨(a, z), by simpa [core, S.fn_tube] using hx, rfl⟩
  exact ⟨h, hh, hdisj.mono hsub (preimage_mono hsub)⟩

end FurtherProofs.RationalSurgery.AlgebraicTopology.TubedSection
