/-
The regions of a sewn surface.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Topology.Seam
import Canon.Lemmas.Manifold3.CrossingChart
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Mirror

/-!
# Regions across a seam

Off the curves a sewn surface consists of the two sides and the four open quarters of the middle
circle, and the quarter `j` joins the corner `j` of the first side to the corner `-j` of the
second.  Such parts are open, and connected when the sides are.

## Main definitions

* `FloerTheory.BorderedUniqueness.seamPiece`: parts of the two sides with some quarters of the band.

## Main statements

* `FloerTheory.BorderedUniqueness.connectedComponentIn_eq_of_isOpenIn`: components.
* `FloerTheory.BorderedUniqueness.isPreconnected_seamPiece`: connectedness.
-/

open Set Metric Topology Function BorderedFloer BorderedFloer.CodeGluing HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {X : Type*} [TopologicalSpace X]

/-- The set `A` is open relative to `S`. -/
def IsOpenIn (S A : Set X) : Prop :=
  ∃ O, IsOpen O ∧ A = O ∩ S

theorem IsOpenIn.union {S A B : Set X} (hA : IsOpenIn S A) (hB : IsOpenIn S B) :
    IsOpenIn S (A ∪ B) := by
  obtain ⟨O, hO, rfl⟩ := hA
  obtain ⟨O', hO', rfl⟩ := hB
  exact ⟨O ∪ O', hO.union hO', (union_inter_distrib_right O O' S).symm⟩

theorem IsOpenIn.iUnion {ι : Sort*} {S : Set X} {A : ι → Set X} (hA : ∀ i, IsOpenIn S (A i)) :
    IsOpenIn S (⋃ i, A i) := by
  choose O hO he using hA
  exact ⟨⋃ i, O i, isOpen_iUnion hO, by rw [iUnion_inter, iUnion_congr he]⟩

theorem IsOpenIn.inter_isOpen {S A V : Set X} (hA : IsOpenIn S A) (hV : IsOpen V) :
    IsOpenIn S (A ∩ V) := by
  obtain ⟨O, hO, rfl⟩ := hA
  exact ⟨O ∩ V, hO.inter hV, inter_right_comm O S V⟩

/-- **A component is a connected piece that is open with open rest.** -/
theorem connectedComponentIn_eq_of_isOpenIn {S F C C' : Set X} (hFS : F ⊆ S) (hC : IsOpenIn S C)
    (hC' : IsOpenIn S C') (hF : F = C ∪ C') (hd : Disjoint C C') (hpre : IsPreconnected C) {y : X}
    (hy : y ∈ C) : connectedComponentIn F y = C := by
  have hyF : y ∈ F := hF ▸ Or.inl hy
  refine subset_antisymm ?_ (hpre.subset_connectedComponentIn hy (hF ▸ subset_union_left))
  obtain ⟨O, hO, rfl⟩ := hC
  obtain ⟨O', hO', rfl⟩ := hC'
  intro z hz
  have hsub := connectedComponentIn_subset F y
  by_contra hzC
  have hzO' : z ∈ O' := ((hF ▸ hsub hz : z ∈ O ∩ S ∪ O' ∩ S).resolve_left hzC).1
  obtain ⟨w, hw, hwO, hwO'⟩ := isPreconnected_connectedComponentIn O O' hO hO'
    (fun w hw => (hF ▸ hsub hw : w ∈ O ∩ S ∪ O' ∩ S).imp And.left And.left)
    ⟨y, mem_connectedComponentIn hyF, hy.1⟩ ⟨z, hz, hzO'⟩
  exact disjoint_left.1 hd ⟨hwO, hFS (hsub hw)⟩ ⟨hwO', hFS (hsub hw)⟩

/-- The directions of a quarter. -/
def quarterArc (j : ZMod 4) : Set Circle :=
  {u | (u : ℂ) / 2 ∈ sector j}

/-- The direction of a point. -/
def unitDir (z : ℂ) : Circle :=
  ⟨if z = 0 then 1 else z / ‖z‖, mem_sphere_zero_iff_norm.2 (by split_ifs with h <;> simp [h])⟩

theorem norm_mul_unitDir (z : ℂ) : (‖z‖ : ℂ) * (unitDir z : ℂ) = z := by
  show (‖z‖ : ℂ) * (if z = 0 then 1 else z / ‖z‖) = z
  split_ifs with h
  · simp [h]
  · exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))

theorem unitDir_mul {r : ℝ} (hr : 0 < r) (u : Circle) : unitDir ((r : ℂ) * u) = u := by
  have h := norm_mul_unitDir ((r : ℂ) * u)
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le] at h
  exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h)

theorem continuousOn_unitDir : ContinuousOn unitDir {0}ᶜ := by
  refine (show IsInducing ((↑) : Circle → ℂ) from ⟨rfl⟩).continuousOn_iff.2
    (ContinuousOn.congr (f := fun z : ℂ => z / ‖z‖) ?_ fun z hz => ?_)
  · exact continuousOn_id.div (by fun_prop) fun z hz =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  · show (unitDir z : ℂ) = z / ‖z‖
    rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)), mul_comm, norm_mul_unitDir]

theorem isOpen_sector (j : ZMod 4) : IsOpen (sector j) := by
  rw [show sector j = {z | ‖z‖ < 1 ∧ 0 < (z * (-Complex.I) ^ j.val).re ∧
    0 < (z * (-Complex.I) ^ j.val).im} from rfl]
  exact (isOpen_lt continuous_norm continuous_const).and
    ((isOpen_lt continuous_const (by fun_prop)).and (isOpen_lt continuous_const (by fun_prop)))

theorem isOpen_quarterArc (j : ZMod 4) : IsOpen (quarterArc j) :=
  (isOpen_sector j).preimage (by fun_prop)

theorem mul_mem_sector {j : ZMod 4} {u : Circle} (hu : u ∈ quarterArc j) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : (r : ℂ) * (u : ℂ) ∈ sector j := by
  obtain ⟨-, h1, h2⟩ := (Manifold3.mem_sector_iff j _).1 hu
  rw [Manifold3.mem_sector_iff]
  refine ⟨by simp [Circle.norm_coe, abs_of_pos hr.1, hr.2], ?_, ?_⟩
  · simp only [Complex.div_ofNat_re] at h1
    rw [Complex.re_ofReal_mul, mul_left_comm]
    exact mul_pos hr.1 (by linarith)
  · simp only [Complex.div_ofNat_im] at h2
    rw [Complex.im_ofReal_mul, mul_left_comm]
    exact mul_pos hr.1 (by linarith)

theorem unitDir_mem_quarterArc {j : ZMod 4} {z : ℂ} (hz : z ∈ sector j) :
    unitDir z ∈ quarterArc j := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => Manifold3.re_ne_zero_of_mem_sector hz (by simp [h])
  obtain ⟨-, h1, h2⟩ := (Manifold3.mem_sector_iff j z).1 hz
  rw [← norm_mul_unitDir z] at h1 h2
  rw [Complex.re_ofReal_mul, mul_left_comm] at h1
  rw [Complex.im_ofReal_mul, mul_left_comm] at h2
  refine (Manifold3.mem_sector_iff j _).2 ⟨by simp [Circle.norm_coe]; norm_num, ?_, ?_⟩
  · rw [Complex.div_ofNat_re]
    linarith [(mul_pos_iff_of_pos_left hz0).1 h1]
  · rw [Complex.div_ofNat_im]
    linarith [(mul_pos_iff_of_pos_left hz0).1 h2]

theorem turnSide_mem_quarterArc {j : ZMod 4} {u : Circle} (hu : u ∈ quarterArc j) :
    turnSide u ∈ quarterArc (-j) := by
  have h := mirror_mem_sector hu
  rwa [show mirror ((u : ℂ) / 2) = (turnSide u : ℂ) / 2 by
    simp [mirror, turnSide, mul_div_assoc, map_ofNat]]
    at h

variable {M₁ M₂ Y : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace Y]
  {S₁ : Set M₁} {c₁ : OpenPartialHomeomorph S₁ ℂ} {S₂ : Set M₂}
  {c₂ : OpenPartialHomeomorph S₂ ℂ} {σ₁ : M₁ → Y} {σ₂ : M₂ → Y} {N : Circle × ℝ → Y}

/-- A quarter of the band. -/
def cornerBand (N : Circle × ℝ → Y) (j : ZMod 4) : Set Y :=
  N '' (quarterArc j ×ˢ Ioo (-1) 1)

/-- Parts of the two sides and some quarters of the band. -/
def seamPiece (σ₁ : M₁ → Y) (σ₂ : M₂ → Y) (N : Circle × ℝ → Y) (A₁ : Set M₁) (A₂ : Set M₂)
    (J : Set (ZMod 4)) : Set Y :=
  σ₁ '' A₁ ∪ σ₂ '' A₂ ∪ ⋃ j ∈ J, cornerBand N j

/-- The image of an open part of the chart is open in the surface. -/
theorem isOpenIn_chart_image (c : OpenPartialHomeomorph S₁ ℂ) {V : Set ℂ} (hV : IsOpen V)
    (hsub : V ⊆ c.target) : IsOpenIn S₁ ((fun z => ((c.symm z : S₁) : M₁)) '' V) := by
  obtain ⟨O, hO, he⟩ := isOpen_induced_iff.1 (c.symm.isOpen_image_of_subset_source hV hsub)
  refine ⟨O, hO, ?_⟩
  rw [← image_image, ← he, Subtype.image_preimage_coe, inter_comm]

variable (h : IsSeam S₁ c₁ S₂ c₂ σ₁ σ₂ N)

include h

theorem neck_mem_left_corner {j : ZMod 4} {u : Circle} (hu : u ∈ quarterArc j) {t : ℝ}
    (ht : t ∈ Ico (-1 : ℝ) 0) : N (u, t) ∈ σ₁ '' cornerSet c₁ j := by
  rw [h.neck_neg u t ht]
  refine mem_image_of_mem σ₁ ⟨((-t / 2 : ℝ) : ℂ) * u,
    mul_mem_sector hu ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  exact congrArg (fun z => ((c₁.symm z : S₁) : M₁)) (by push_cast; ring)

theorem neck_mem_right_corner {j : ZMod 4} {u : Circle} (hu : u ∈ quarterArc j) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : N (u, t) ∈ σ₂ '' cornerSet c₂ (-j) := by
  rw [h.neck_pos u t ht]
  refine mem_image_of_mem σ₂ ⟨((t / 2 : ℝ) : ℂ) * turnSide u,
    mul_mem_sector (turnSide_mem_quarterArc hu) ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  exact congrArg (fun z => ((c₂.symm z : S₂) : M₂)) (by push_cast; ring)

theorem cornerSet_subset_left (j : ZMod 4) : cornerSet c₁ j ⊆ S₁ \ {centre c₁} := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨(c₁.symm z).2, fun e => ?_⟩
  have hzb := Manifold3.sector_subset_ball j hz
  rw [← h.target_left] at hzb
  have h0 : (0 : ℂ) ∈ c₁.target := by rw [h.target_left]; exact mem_ball_self one_pos
  have := c₁.symm.injOn hzb h0 (Subtype.ext e)
  exact Manifold3.re_ne_zero_of_mem_sector hz (by simp [this])

variable [T2Space Y]

theorem isOpenIn_image_left {A : Set M₁} (hA : IsOpenIn S₁ A)
    (hsub : A ⊆ S₁ \ {centre c₁}) : IsOpenIn (sewn c₁ c₂ σ₁ σ₂ N) (σ₁ '' A) := by
  obtain ⟨V, hV, rfl⟩ := hA
  obtain ⟨O, hO, he⟩ := h.exists_isOpen_left hV
  refine ⟨O, hO, he ▸ congrArg (σ₁ '' ·) ?_⟩
  exact Set.ext fun x => ⟨fun hx => ⟨hsub hx, hx.1⟩, fun hx => ⟨hx.2, hx.1.1⟩⟩

theorem isOpenIn_image_right {A : Set M₂} (hA : IsOpenIn S₂ A)
    (hsub : A ⊆ S₂ \ {centre c₂}) : IsOpenIn (sewn c₁ c₂ σ₁ σ₂ N) (σ₂ '' A) := by
  have := isOpenIn_image_left h.symm hA hsub
  rwa [IsSeam.sewn_symm] at this

theorem isOpenIn_cornerBand (j : ZMod 4) :
    IsOpenIn (sewn c₁ c₂ σ₁ σ₂ N) (cornerBand N j) := by
  obtain ⟨O, hO, he⟩ := h.exists_isOpen_neck ((isOpen_quarterArc j).prod isOpen_univ)
  refine ⟨O, hO, he ▸ congrArg (N '' ·) ?_⟩
  ext p
  simp [and_comm]

theorem isOpenIn_seamPiece {A₁ : Set M₁} {A₂ : Set M₂} (h₁ : IsOpenIn S₁ A₁)
    (h₁' : A₁ ⊆ S₁ \ {centre c₁}) (h₂ : IsOpenIn S₂ A₂) (h₂' : A₂ ⊆ S₂ \ {centre c₂})
    (J : Set (ZMod 4)) : IsOpenIn (sewn c₁ c₂ σ₁ σ₂ N) (seamPiece σ₁ σ₂ N A₁ A₂ J) :=
  ((isOpenIn_image_left h h₁ h₁').union (isOpenIn_image_right h h₂ h₂')).union
    (IsOpenIn.iUnion fun j => IsOpenIn.iUnion fun _ => isOpenIn_cornerBand h j)

omit [T2Space Y] in
/-- **A connected part of the second side with the quarters it meets and the sides beside them is
connected.** -/
theorem isPreconnected_seamPiece {A₂ : Set M₂} (hA : IsPreconnected A₂)
    (hsub : A₂ ⊆ S₂ \ {centre c₂}) {J : Set (ZMod 4)} {C : ZMod 4 → Set M₁}
    (hC : ∀ j ∈ J, IsPreconnected (C j) ∧ C j ⊆ S₁ \ {centre c₁} ∧ cornerSet c₁ j ⊆ C j)
    (hJ : ∀ j ∈ J, cornerSet c₂ (-j) ⊆ A₂) (hne : A₂.Nonempty) :
    IsPreconnected (seamPiece σ₁ σ₂ N (⋃ j ∈ J, C j) A₂ J) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hM : IsPreconnected (σ₂ '' A₂) := hA.image σ₂ (h.continuousOn_right.mono hsub)
  have hcovers : seamPiece σ₁ σ₂ N (⋃ j ∈ J, C j) A₂ J =
      ⋃₀ insert (σ₂ '' A₂) ((fun j => σ₂ '' A₂ ∪ (cornerBand N j ∪ σ₁ '' C j)) '' J) := by
    ext y
    simp only [seamPiece, sUnion_insert, sUnion_image, image_iUnion, mem_union, mem_iUnion,
      exists_prop]
    grind
  rw [hcovers]
  refine isPreconnected_sUnion (σ₂ x₀) _ ?_ ?_
  · rintro s (rfl | ⟨j, -, rfl⟩)
    · exact mem_image_of_mem σ₂ hx₀
    · exact .inl (mem_image_of_mem σ₂ hx₀)
  rintro s (rfl | ⟨j, hj, rfl⟩)
  · exact hM
  obtain ⟨hCp, hCs, hCc⟩ := hC j hj
  obtain ⟨z, hz⟩ := Manifold3.sector_nonempty j
  have hu := unitDir_mem_quarterArc hz
  have hband : IsPreconnected (cornerBand N j) := by
    refine IsPreconnected.image ?_ N (h.continuousOn_neck.mono fun p hp =>
      ⟨trivial, Ioo_subset_Icc_self hp.2⟩)
    refine IsPreconnected.prod ?_ isPreconnected_Ioo
    have e : quarterArc j = unitDir '' sector j :=
      Subset.antisymm (fun u hu => ⟨((1 / 2 : ℝ) : ℂ) * u,
          mul_mem_sector hu ⟨by norm_num, by norm_num⟩, unitDir_mul (by norm_num) u⟩)
        (image_subset_iff.2 fun z hz => unitDir_mem_quarterArc hz)
    rw [e]
    exact (Manifold3.convex_sector j).isPreconnected.image _
      (continuousOn_unitDir.mono fun z hz e =>
      Manifold3.re_ne_zero_of_mem_sector hz (by rw [mem_singleton_iff.1 e, Complex.zero_re]))
  obtain ⟨b, hb, hb'⟩ := neck_mem_right_corner h hu (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨a, ha, ha'⟩ := neck_mem_left_corner h hu (t := -(1 / 2))
    ⟨by norm_num, by norm_num⟩
  refine hM.union (N (unitDir z, 1 / 2)) ⟨b, hJ j hj hb, hb'⟩
    (.inl ⟨_, ⟨hu, by norm_num⟩, rfl⟩) (hband.union (N (unitDir z, -(1 / 2)))
      ⟨_, ⟨hu, by norm_num⟩, rfl⟩ ⟨a, hCc ha, ha'⟩
      (hCp.image σ₁ (h.continuousOn_left.mono hCs)))

end FloerTheory.BorderedUniqueness
