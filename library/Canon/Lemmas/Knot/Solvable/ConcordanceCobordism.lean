/-
The cobordism between the zero surgeries of two concordant knots.
-/
import Canon.Lemmas.Knot.Solvable.ConcordanceSeam
import Canon.Lemmas.Manifold.SphereRadialMap
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.OpenEmbedding
import Canon.Lemmas.Topology.GluedSpaceOpen

/-!
# The cobordism of a concordance of knots

The shell between two far spheres without the cylinder, glued along the seam to
`S¹ × [0,1] × D°` with `D°` the open disc, is a compact connected topological `4`-manifold whose
boundary consists of the levels of the two spheres.

## Main definitions and results

* `Knot.CylinderTubes.IsHeights.Cobordism`: the glued space.
* `Knot.CylinderTubes.IsHeights.isTopologicalManifold_cobordism`,
  `Knot.CylinderTubes.IsHeights.boundary_cobordism`: it is a manifold, and its boundary.
* `Knot.CylinderTubes.IsHeights.compactSpace_cobordism`,
  `Knot.CylinderTubes.IsHeights.connectedSpace_cobordism`: it is compact and connected.
-/

open Set Metric Topology
open scoped unitInterval

namespace Knot

/-- The band between the heights `a` and `b`. -/
def heightBand (a b : ℝ) : Set ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) :=
  {v | a ≤ logNorm v ∧ logNorm v ≤ b}

/-- The band is the sphere times the interval, the height read affinely. -/
theorem exists_homeomorph_heightBand {a b : ℝ} (hab : a < b) :
    ∃ e : heightBand a b ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × I,
      ∀ v, ((e v).2 = 0 ↔ logNorm v.1 = a) ∧ ((e v).2 = 1 ↔ logNorm v.1 = b) := by
  have hpos : 0 < b - a := sub_pos.2 hab
  have hlog : ∀ (c : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Real.log ‖Real.exp c • (x : EuclideanSpace ℝ (Fin 4))‖ = c := fun c x => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos c).le,
      Real.log_exp]
  let e : heightBand a b ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × I :=
    { toFun := fun v => (⟨‖(v.1 : EuclideanSpace ℝ (Fin 4))‖⁻¹ • (v.1 : EuclideanSpace ℝ (Fin 4)),
          mem_sphere_zero_iff_norm.2 (by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 v.1.2)])⟩,
        ⟨(logNorm v.1 - a) / (b - a), div_nonneg (sub_nonneg.2 v.2.1) hpos.le,
          (div_le_one hpos).2 (by linarith [v.2.2])⟩)
      invFun := fun x => ⟨⟨Real.exp (a + x.2 * (b - a)) • (x.1 : EuclideanSpace ℝ (Fin 4)),
          smul_ne_zero (Real.exp_pos _).ne' (ne_zero_of_mem_unit_sphere x.1)⟩, by
        simp only [heightBand, mem_ofPred_eq, logNorm, hlog]
        constructor <;> nlinarith [x.2.2.1, x.2.2.2]⟩
      left_inv := fun v => by
        have hn : 0 < ‖(v.1 : EuclideanSpace ℝ (Fin 4))‖ := norm_pos_iff.2 v.1.2
        refine Subtype.ext (Subtype.ext ?_)
        simp only [div_mul_cancel₀ _ hpos.ne', add_sub_cancel, logNorm, Real.exp_log hn,
          smul_inv_smul₀ hn.ne']
      right_inv := fun x => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · simp only [norm_smul, norm_eq_of_mem_sphere, mul_one,
            Real.norm_of_nonneg (Real.exp_pos _).le, inv_smul_smul₀ (Real.exp_pos _).ne']
        · simp only [logNorm, hlog, add_sub_cancel_left, mul_div_cancel_right₀ _ hpos.ne']
      continuous_toFun := by
        have hc : Continuous fun v : heightBand a b => (v.1 : EuclideanSpace ℝ (Fin 4)) := by
          fun_prop
        exact (((hc.norm.inv₀ fun v => norm_ne_zero_iff.2 v.1.2).smul hc).subtype_mk _).prodMk
          ((((continuous_logNorm.comp continuous_subtype_val).sub continuous_const).div_const
            _).subtype_mk _)
      continuous_invFun := by fun_prop }
  refine ⟨e, fun v => ⟨?_, ?_⟩⟩
  · show (⟨_, _⟩ : I) = 0 ↔ _
    rw [Subtype.ext_iff]
    show (logNorm v.1 - a) / (b - a) = 0 ↔ _
    rw [div_eq_zero_iff, or_iff_left hpos.ne', sub_eq_zero]
  · show (⟨_, _⟩ : I) = 1 ↔ _
    rw [Subtype.ext_iff]
    show (logNorm v.1 - a) / (b - a) = 1 ↔ _
    rw [div_eq_one_iff_eq hpos.ne', sub_left_inj]

/-- The band is a manifold with the two spheres as boundary. -/
theorem isTopologicalManifold_heightBand {a b : ℝ} (hab : a < b) :
    TopManifold.IsTopologicalManifold 4 (heightBand a b) ∧
      TopManifold.boundary 4 (heightBand a b) = {v | logNorm v.1 = a ∨ logNorm v.1 = b} := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨e, he⟩ := exists_homeomorph_heightBand hab
  have hS : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∃ φ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (EuclideanSpace ℝ (Fin 3)), x ∈ φ.source := fun x => ⟨chartAt _ x, mem_chart_source _ x⟩
  have hI : TopManifold.IsTopologicalManifold (1 + 3)
      (I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    TopManifold.IsTopologicalManifold.prod TopManifold.isTopologicalManifold_unitInterval hS
  refine ⟨hI.of_homeomorph ((Homeomorph.prodComm _ _).trans e.symm), ?_⟩
  ext v
  rw [← TopManifold.preimage_boundary e, mem_preimage]
  have h := TopManifold.mem_boundary_prod_iff' (k := 1) (m := 3) (x := (e v).1) (y := (e v).2)
    (hS _) ⟨chartAt (EuclideanHalfSpace 1) (e v).2, mem_chart_source _ _⟩
  change e v ∈ TopManifold.boundary 4 _ ↔ _ at h
  rw [h, TopManifold.boundary_unitInterval]
  exact or_congr (he v).1 (he v).2

/-- The open disc has charts into the plane. -/
theorem exists_chart_openDisc (w : ball (0 : ℂ) 1) :
    ∃ φ : OpenPartialHomeomorph (ball (0 : ℂ) 1) (EuclideanSpace ℝ (Fin 2)), w ∈ φ.source := by
  have : Nonempty (ball (0 : ℂ) 1) := ⟨w⟩
  exact ⟨(isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans
    Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, by simp⟩

/-- The punctured discs are open in the discs. -/
theorem isOpenEmbedding_puncturedTorusInterval :
    IsOpenEmbedding (Subtype.val : PuncturedTorusInterval → Circle × I × ball (0 : ℂ) 1) :=
  (isOpen_ne.preimage
    (show Continuous fun x : Circle × I × ball (0 : ℂ) 1 => (x.2.2 : ℂ) by
      fun_prop)).isOpenEmbedding_subtypeVal

/-- The solid tori times the interval form a manifold with the two ends as boundary. -/
theorem isTopologicalManifold_solidTorusInterval :
    TopManifold.IsTopologicalManifold 4 (Circle × I × ball (0 : ℂ) 1) ∧
      TopManifold.boundary 4 (Circle × I × ball (0 : ℂ) 1) = {x | x.2.1 = 0 ∨ x.2.1 = 1} := by
  let e : I × (Circle × ball (0 : ℂ) 1) ≃ₜ Circle × I × ball (0 : ℂ) 1 :=
    { toFun := fun x => (x.2.1, x.1, x.2.2)
      invFun := fun x => (x.2.1, x.1, x.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hX : ∀ x : Circle × ball (0 : ℂ) 1,
      ∃ φ : OpenPartialHomeomorph (Circle × ball (0 : ℂ) 1) (EuclideanSpace ℝ (Fin 3)),
        x ∈ φ.source := fun x =>
    TopManifold.exists_chart_prod (k := 1) (m := 2) (TopManifold.exists_chart_circle x.1)
      (exists_chart_openDisc x.2)
  have hI : TopManifold.IsTopologicalManifold (1 + 3) (I × (Circle × ball (0 : ℂ) 1)) :=
    TopManifold.IsTopologicalManifold.prod TopManifold.isTopologicalManifold_unitInterval hX
  refine ⟨hI.of_homeomorph e, ?_⟩
  ext x
  rw [← TopManifold.preimage_boundary e.symm, mem_preimage]
  have h := TopManifold.mem_boundary_prod_iff (k := 1) (m := 3) (y := x.2.1) (x := (x.1, x.2.2))
    ⟨chartAt (EuclideanHalfSpace 1) x.2.1, mem_chart_source _ _⟩ (hX _)
  change e.symm x ∈ TopManifold.boundary 4 _ ↔ _ at h
  rw [h, TopManifold.boundary_unitInterval]
  rfl

namespace CylinderTubes

variable {p q : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 4)} {C : ConcordanceCylinders p q}
  {T : CylinderTubes C} {a b : ℝ}

/-- **The cobordism of a concordance**: the shell without the cylinder and `S¹ × [0,1] × D°`,
glued along the seam. -/
abbrev IsHeights.Cobordism (h : T.IsHeights a b) : Type :=
  GluedSpace h.seamPoint (Subtype.val : PuncturedTorusInterval → Circle × I × ball (0 : ℂ) 1)

variable (T) in
/-- The shell lies in the band. -/
theorem shell_subset_heightBand (a b : ℝ) : T.shell a b ⊆ heightBand a b := fun _ hv => hv.2

/-- The lower height is below the upper one. -/
theorem IsHeights.lt (h : T.IsHeights a b) : a < b := by linarith [h.1, h.2.1]

/-- The part of the shell in the cobordism is open. -/
theorem IsHeights.isOpenEmbedding_inl (h : T.IsHeights a b) :
    IsOpenEmbedding (GluedSpace.inl h.seamPoint
      (Subtype.val : PuncturedTorusInterval → Circle × I × ball (0 : ℂ) 1)) :=
  GluedSpace.isOpenEmbedding_inl_of_isOpen h.isOpenEmbedding_seamPoint
    isOpenEmbedding_puncturedTorusInterval

/-- The solid tori in the cobordism form an open set. -/
theorem IsHeights.isOpenEmbedding_inr (h : T.IsHeights a b) :
    IsOpenEmbedding (GluedSpace.inr h.seamPoint
      (Subtype.val : PuncturedTorusInterval → Circle × I × ball (0 : ℂ) 1)) :=
  GluedSpace.isOpenEmbedding_inr_of_isOpen h.isOpenEmbedding_seamPoint
    isOpenEmbedding_puncturedTorusInterval

/-- A point of the solid tori lies in the part of the shell exactly when it is off the cores. -/
theorem IsHeights.inr_mem_range_inl (h : T.IsHeights a b) (x : Circle × I × ball (0 : ℂ) 1) :
    GluedSpace.inr h.seamPoint Subtype.val x ∈ range (GluedSpace.inl h.seamPoint
      (Subtype.val : PuncturedTorusInterval → Circle × I × ball (0 : ℂ) 1)) ↔
        (x.2.2 : ℂ) ≠ 0 := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, -, rfl⟩ := (GluedSpace.inl_eq_inr_iff h.isOpenEmbedding_seamPoint.injective
      Subtype.val_injective).1 hy
    exact z.2
  · exact fun hx => ⟨h.seamPoint ⟨x, hx⟩, GluedSpace.inl_seam _⟩

/-- A point of the tube between the spheres that lies off the core is on the seam. -/
theorem IsHeights.mem_range_seamPoint (h : T.IsHeights a b) (v : T.shell a b)
    {x : Circle × I × ℂ} (hx : ‖x.2.2‖ < 1) (hv : T.tubeBetween a b x = v.1) :
    v ∈ range h.seamPoint := by
  rw [h.range_seamPoint]
  exact ⟨_, ⟨(TubeCores.apply_mem_compl_iff T.isOpenEmbedding_embedding
    T.pairwise_disjoint_embedding).1 (hv ▸ v.2.1 : T.tubeBetween a b x ∈ _), hx⟩, hv⟩

/-- The cobordism is Hausdorff. -/
theorem IsHeights.t2Space_cobordism (h : T.IsHeights a b) : T2Space h.Cobordism := by
  refine GluedSpace.t2Space_of_isOpen h.isOpenEmbedding_seamPoint
    isOpenEmbedding_puncturedTorusInterval fun v hv x hx => ?_
  have hx0 : (x.2.2 : ℂ) = 0 := by
    by_contra h0
    exact hx ⟨⟨x, h0⟩, rfl⟩
  let K : Set ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) :=
    T.tubeBetween a b '' (univ ×ˢ univ ×ˢ closedBall (0 : ℂ) (1 / 2))
  have hK : IsCompact K := (isCompact_univ.prod (isCompact_univ.prod
    (isCompact_closedBall (0 : ℂ) (1 / 2)))).image (T.continuous_tubeBetween a b)
  refine ⟨Subtype.val ⁻¹' Kᶜ, {x | ‖(x.2.2 : ℂ)‖ < 1 / 2},
    hK.isClosed.isOpen_compl.preimage continuous_subtype_val,
    isOpen_lt (by fun_prop) continuous_const, ?_, ?_, fun y hy hy' => hy ?_⟩
  · rintro ⟨y, ⟨-, -, hy⟩, hyv⟩
    exact hv (h.mem_range_seamPoint v (by linarith [mem_closedBall_zero_iff.1 hy]) hyv)
  · simp [hx0]
  · refine ⟨_, ⟨trivial, trivial, mem_closedBall_zero_iff.2 ?_⟩, (h.coe_seamPoint y).symm⟩
    rw [norm_smul, norm_norm, Circle.norm_coe, mul_one]
    exact le_of_lt (show ‖(y.1.2.2 : ℂ)‖ < 1 / 2 from hy')

/-- **The cobordism is compact.** -/
theorem IsHeights.compactSpace_cobordism (h : T.IsHeights a b) : CompactSpace h.Cobordism := by
  let O : Set ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) := T.embedding 0 '' {x | ‖x.2.2‖ < 1 / 2}
  have hO : IsOpen O :=
    (T.isOpenEmbedding_embedding 0).isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨e, -⟩ := exists_homeomorph_heightBand h.lt
  have : CompactSpace (heightBand a b) := e.symm.compactSpace
  have hA : IsCompact {v : T.shell a b | v.1 ∉ O} := by
    rw [Subtype.isCompact_iff]
    refine ((isCompact_iff_compactSpace.2 ‹CompactSpace (heightBand a b)›).diff
      hO).of_isClosed_subset ?_ fun v ⟨y, hy, hyv⟩ => hyv ▸ ⟨y.2.2, hy⟩
    convert (isClosed_le continuous_const continuous_logNorm).inter
      ((isClosed_le continuous_logNorm continuous_const).inter hO.isClosed_compl) using 1
    ext v
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2.2.1, y.2.2.2, hy⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨v, fun hv => ?_, h1, h2⟩, h3, rfl⟩
      obtain ⟨i, x, hx, hxv⟩ := mem_iUnion.1 hv
      rw [Subsingleton.elim i 0] at hxv
      exact h3 ⟨x, by simp [show x.2.2 = 0 from hx], hxv⟩
  have hB : IsCompact {x : Circle × I × ball (0 : ℂ) 1 | ‖(x.2.2 : ℂ)‖ ≤ 1 / 2} := by
    have hd : IsCompact {w : ball (0 : ℂ) 1 | ‖(w : ℂ)‖ ≤ 1 / 2} := by
      rw [Subtype.isCompact_iff]
      convert isCompact_closedBall (0 : ℂ) (1 / 2) using 1
      ext w
      rw [mem_closedBall_zero_iff]
      exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy,
        fun hw => ⟨⟨w, mem_ball_zero_iff.2 (by linarith)⟩, hw, rfl⟩⟩
    convert (isCompact_univ (X := Circle)).prod ((isCompact_univ (X := I)).prod hd) using 1
    ext x
    simp
  refine isCompact_univ_iff.1 ?_
  convert (hA.image (GluedSpace.continuous_inl (a := h.seamPoint)
    (b := (Subtype.val : PuncturedTorusInterval → _)))).union
    (hB.image GluedSpace.continuous_inr) using 1
  refine (eq_univ_of_forall fun P => ?_).symm
  rcases GluedSpace.exists_inl_or_inr P with ⟨v, rfl⟩ | ⟨x, rfl⟩
  · by_cases hv : v.1 ∈ O
    · obtain ⟨⟨z, u, w⟩, hy, hyv⟩ := hv
      have hy' : ‖w‖ < 1 / 2 := hy
      obtain ⟨y, rfl⟩ : v ∈ range h.seamPoint := by
        rw [h.range_seamPoint]
        exact ⟨(z, u, w), ⟨(TubeCores.apply_mem_compl_iff T.isOpenEmbedding_embedding
          T.pairwise_disjoint_embedding).1 (hyv ▸ v.2.1 : T.embedding 0 (z, u, w) ∈ _),
          show ‖w‖ < 1 by linarith⟩, hyv⟩
      refine Or.inr ⟨y.1, ?_, (GluedSpace.inl_seam y).symm⟩
      have he := congrArg (fun r : Circle × ℝ × ℂ => ‖r.2.2‖)
        ((T.isOpenEmbedding_embedding 0).injective (hyv.trans (h.coe_seamPoint y)))
      simp only [norm_smul, norm_norm, Circle.norm_coe, mul_one] at he
      show ‖(y.1.2.2 : ℂ)‖ ≤ 1 / 2
      linarith
    · exact Or.inl ⟨v, hv, rfl⟩
  · by_cases hx : ‖(x.2.2 : ℂ)‖ ≤ 1 / 2
    · exact Or.inr ⟨x, hx, rfl⟩
    · have h0 : (x.2.2 : ℂ) ≠ 0 := fun e => hx (by rw [e, norm_zero]; norm_num)
      refine Or.inl ⟨h.seamPoint ⟨x, h0⟩, fun ⟨y, hy, hyv⟩ => hx ?_, GluedSpace.inl_seam _⟩
      have hy' : ‖y.2.2‖ < 1 / 2 := hy
      have he := congrArg (fun r : Circle × ℝ × ℂ => ‖r.2.2‖)
        ((T.isOpenEmbedding_embedding 0).injective (hyv.trans (h.coe_seamPoint ⟨x, h0⟩)))
      simp only [norm_smul, norm_norm, Circle.norm_coe, mul_one] at he
      linarith

/-- The shell is open in the band. -/
theorem IsHeights.isOpenEmbedding_shell_inclusion (_h : T.IsHeights a b) :
    IsOpenEmbedding (inclusion (T.shell_subset_heightBand a b)) := by
  refine ⟨IsEmbedding.inclusion _, ?_⟩
  rw [range_inclusion]
  have hc : IsOpen (TubeCores.compl T.embedding) :=
    (isClosed_iUnion_of_finite T.isClosed_image_core).isOpen_compl
  convert hc.preimage (continuous_subtype_val (p := (· ∈ heightBand a b))) using 1
  ext v
  exact ⟨fun hv => hv.1, fun hv => ⟨hv, v.2⟩⟩

/-- **The cobordism is a manifold.** -/
theorem IsHeights.isTopologicalManifold_cobordism (h : T.IsHeights a b) :
    TopManifold.IsTopologicalManifold 4 h.Cobordism := by
  have := h.t2Space_cobordism
  have : SecondCountableTopology h.Cobordism := GluedSpace.secondCountableTopology_of_isOpen
    h.isOpenEmbedding_seamPoint isOpenEmbedding_puncturedTorusInterval
  refine TopManifold.isTopologicalManifold_of_forall_exists_chart fun P => ?_
  rcases GluedSpace.exists_inl_or_inr P with ⟨v, rfl⟩ | ⟨x, rfl⟩
  · exact ((isTopologicalManifold_heightBand h.lt).1.of_isOpenEmbedding
      h.isOpenEmbedding_shell_inclusion).exists_halfSpace_chart_apply h.isOpenEmbedding_inl v
  · exact isTopologicalManifold_solidTorusInterval.1.exists_halfSpace_chart_apply
      h.isOpenEmbedding_inr x

/-- A point of the shell is on the boundary of the cobordism exactly on the two spheres. -/
theorem IsHeights.inl_mem_boundary_iff (h : T.IsHeights a b) (v : T.shell a b) :
    GluedSpace.inl h.seamPoint Subtype.val v ∈ TopManifold.boundary 4 h.Cobordism ↔
      logNorm v.1 = a ∨ logNorm v.1 = b := by
  rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding h.isOpenEmbedding_inl,
    ← TopManifold.mem_boundary_iff_of_isOpenEmbedding h.isOpenEmbedding_shell_inclusion,
    (isTopologicalManifold_heightBand h.lt).2]
  rfl

/-- A point of the solid tori is on the boundary of the cobordism exactly at the two ends. -/
theorem IsHeights.inr_mem_boundary_iff (h : T.IsHeights a b)
    (x : Circle × I × ball (0 : ℂ) 1) :
    GluedSpace.inr h.seamPoint Subtype.val x ∈ TopManifold.boundary 4 h.Cobordism ↔
      x.2.1 = 0 ∨ x.2.1 = 1 := by
  rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding h.isOpenEmbedding_inr,
    isTopologicalManifold_solidTorusInterval.2]
  rfl

/-- The part of the cobordism over the end at the height `c` and the parameter `ε`. -/
def IsHeights.cobordismEnd (h : T.IsHeights a b) (ε : I) (c : ℝ) : Set h.Cobordism :=
  GluedSpace.inl h.seamPoint Subtype.val '' {y | logNorm y.1 = c} ∪
    range fun x : Circle × ball (0 : ℂ) 1 =>
      GluedSpace.inr h.seamPoint Subtype.val (x.1, ε, x.2)

/-- On the seam the level of a sphere is the level of an end. -/
theorem IsHeights.logNorm_seamPoint (h : T.IsHeights a b) (y : PuncturedTorusInterval) :
    (logNorm (h.seamPoint y).1 = a ↔ y.1.2.1 = 0) ∧
      (logNorm (h.seamPoint y).1 = b ↔ y.1.2.1 = 1) := by
  rw [h.coe_seamPoint y]
  refine (h.logNorm_tubeBetween (Circle.direction (y.1.2.2 : ℂ) y.2, y.1.2.1,
    ‖(y.1.2.2 : ℂ)‖ • (y.1.1 : ℂ)) ?_).2
  rw [norm_smul, norm_norm, Circle.norm_coe, mul_one]
  exact (mem_ball_zero_iff.1 y.1.2.2.2).le

/-- **The boundary of the cobordism** consists of the two ends. -/
theorem IsHeights.boundary_cobordism (h : T.IsHeights a b) :
    TopManifold.boundary 4 h.Cobordism = h.cobordismEnd 0 a ∪ h.cobordismEnd 1 b := by
  ext P
  constructor
  · intro hP
    rcases GluedSpace.exists_inl_or_inr P with ⟨v, rfl⟩ | ⟨x, rfl⟩
    · rcases (h.inl_mem_boundary_iff v).1 hP with hv | hv
      exacts [Or.inl (Or.inl ⟨v, hv, rfl⟩), Or.inr (Or.inl ⟨v, hv, rfl⟩)]
    · obtain ⟨z, s, w⟩ := x
      rcases (h.inr_mem_boundary_iff _).1 hP with hs | hs <;> obtain rfl : s = _ := hs
      exacts [Or.inl (Or.inr ⟨(z, w), rfl⟩), Or.inr (Or.inr ⟨(z, w), rfl⟩)]
  · rintro ((⟨v, hv, rfl⟩ | ⟨x, rfl⟩) | ⟨v, hv, rfl⟩ | ⟨x, rfl⟩)
    exacts [(h.inl_mem_boundary_iff v).2 (Or.inl hv), (h.inr_mem_boundary_iff _).2 (Or.inl rfl),
      (h.inl_mem_boundary_iff v).2 (Or.inr hv), (h.inr_mem_boundary_iff _).2 (Or.inr rfl)]

/-- The two ends are disjoint. -/
theorem IsHeights.disjoint_cobordismEnd (h : T.IsHeights a b) :
    Disjoint (h.cobordismEnd 0 a) (h.cobordismEnd 1 b) := by
  have hinj := h.isOpenEmbedding_seamPoint.injective
  have h01 : (0 : I) ≠ 1 := zero_ne_one
  refine Set.disjoint_left.2 ?_
  rintro P (⟨v, hv, rfl⟩ | ⟨x, rfl⟩) (⟨w, hw, he⟩ | ⟨y, he⟩)
  · rw [h.isOpenEmbedding_inl.injective he] at hw
    exact h.lt.ne (hv.symm.trans hw)
  · obtain ⟨z, hz, hzy⟩ := (GluedSpace.inl_eq_inr_iff hinj Subtype.val_injective).1 he.symm
    refine h01 (((h.logNorm_seamPoint z).1.1 ?_).symm.trans (congrArg (fun r => r.2.1) hzy).symm)
    rw [← hz]
    exact hv
  · obtain ⟨z, hz, hzy⟩ := (GluedSpace.inl_eq_inr_iff hinj Subtype.val_injective).1 he
    refine h01 ((congrArg (fun r => r.2.1) hzy).trans ((h.logNorm_seamPoint z).2.1 ?_))
    rw [← hz]
    exact hw
  · exact h01 (congrArg (fun r => r.2.1) (h.isOpenEmbedding_inr.injective he)).symm

/-- **The cobordism is connected.** -/
theorem IsHeights.connectedSpace_cobordism (h : T.IsHeights a b) :
    ConnectedSpace h.Cobordism := by
  have hball : ConnectedSpace (ball (0 : ℂ) 1) :=
    Subtype.connectedSpace ⟨⟨0, mem_ball_self one_pos⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
  have : PreconnectedSpace (heightBand a b) := by
    obtain ⟨e, -⟩ := exists_homeomorph_heightBand h.lt
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank _ _)
    exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  have hS : IsPreconnected (range (GluedSpace.inr h.seamPoint
      (Subtype.val : PuncturedTorusInterval → Circle × I × ball (0 : ℂ) 1))) :=
    isPreconnected_range GluedSpace.continuous_inr
  let x₀ : Circle × I × ball (0 : ℂ) 1 := (1, 0, ⟨0, mem_ball_self one_pos⟩)
  -- a clopen set that contains the solid tori is everything
  have key : ∀ s : Set h.Cobordism, IsClopen s →
      range (GluedSpace.inr h.seamPoint Subtype.val) ⊆ s → s = univ := by
    intro s hs hsub
    have hι := h.isOpenEmbedding_shell_inclusion
    set ι := inclusion (T.shell_subset_heightBand a b)
    let N : Set (heightBand a b) := Subtype.val ⁻¹' (T.embedding 0 '' {x | ‖x.2.2‖ < 1})
    let O : Set (heightBand a b) := ι '' (GluedSpace.inl h.seamPoint Subtype.val ⁻¹' s) ∪ N
    have hN : ∀ v : T.shell a b, ι v ∈ N → GluedSpace.inl h.seamPoint Subtype.val v ∈ s := by
      rintro v ⟨y, hy, hyv⟩
      obtain ⟨z, rfl⟩ : v ∈ range h.seamPoint := by
        rw [h.range_seamPoint]
        exact ⟨y, ⟨(TubeCores.apply_mem_compl_iff T.isOpenEmbedding_embedding
          T.pairwise_disjoint_embedding).1 (hyv ▸ v.2.1 : T.embedding 0 y ∈ _), hy⟩, hyv⟩
      rw [GluedSpace.inl_seam]
      exact hsub ⟨_, rfl⟩
    have hOc : Oᶜ = ι '' (GluedSpace.inl h.seamPoint Subtype.val ⁻¹' sᶜ) := by
      ext v
      constructor
      · intro hv
        have hc : v.1 ∈ TubeCores.compl T.embedding := by
          intro hc
          obtain ⟨i, y, hy, hyv⟩ := mem_iUnion.1 hc
          rw [Subsingleton.elim i 0] at hyv
          exact hv (Or.inr ⟨y, by simp [show y.2.2 = 0 from hy], hyv⟩)
        exact ⟨⟨v.1, hc, v.2⟩, fun hs' => hv (Or.inl ⟨_, hs', rfl⟩), rfl⟩
      · rintro ⟨y, hy, rfl⟩ (⟨y', hy', he⟩ | hn)
        · exact hy (hι.injective he ▸ hy')
        · exact hy (hN y hn)
    have hO : IsClopen O := by
      refine ⟨⟨hOc ▸ hι.isOpenMap _ (hs.compl.isOpen.preimage GluedSpace.continuous_inl)⟩,
        (hι.isOpenMap _ (hs.isOpen.preimage GluedSpace.continuous_inl)).union ?_⟩
      exact ((T.isOpenEmbedding_embedding 0).isOpenMap _
        (isOpen_lt (by fun_prop) continuous_const)).preimage continuous_subtype_val
    let P₀ : heightBand a b := ⟨T.tubeBetween a b (1, 0, 0),
      (h.logNorm_tubeBetween (1, 0, 0) (by simp)).1⟩
    have hOu : O = univ := hO.eq_univ ⟨P₀, Or.inr ⟨_, show ‖(0 : ℂ)‖ < 1 by simp, rfl⟩⟩
    refine eq_univ_of_forall fun P => ?_
    rcases GluedSpace.exists_inl_or_inr P with ⟨v, rfl⟩ | ⟨x, rfl⟩
    · rcases hOu.symm ▸ mem_univ (ι v) with ⟨v', hv', he⟩ | hn
      · rwa [← hι.injective he]
      · exact hN v hn
    · exact hsub ⟨x, rfl⟩
  have : Nonempty h.Cobordism := ⟨GluedSpace.inr _ _ x₀⟩
  refine { toPreconnectedSpace := preconnectedSpace_iff_clopen.2 fun s hs => ?_,
           toNonempty := this }
  by_cases hx : GluedSpace.inr h.seamPoint Subtype.val x₀ ∈ s
  · exact Or.inr (key s hs (hS.subset_isClopen hs ⟨_, ⟨x₀, rfl⟩, hx⟩))
  · exact Or.inl (compl_univ_iff.1
      (key sᶜ hs.compl (hS.subset_isClopen hs.compl ⟨_, ⟨x₀, rfl⟩, hx⟩)))

end CylinderTubes

end Knot
