/-
The homology of the shell cut open along the cylinder of a concordance.
-/
import Canon.Lemmas.Knot.Solvable.ConcordanceShell
import Canon.Lemmas.SingularHomology.CoverSquareMap

/-!
# The homology of the shell without the cylinder

A sphere far out meets the complement of the cylinder of a concordance of knots in the complement
of a knot. The cover of the sphere by this complement and an open tube maps to the cover of `ℝ⁴`
minus the origin by the complement of the cylinder and the open tube, and by homotopy equivalences
on the spaces, the tubes and the intersections. So the inclusion of either end into the shell
without the cylinder is bijective on homology.

## Main definitions and results

* `Knot.rescale`: the point of the same ray at another height.
* `Knot.CylinderTubes.IsEnd`: the two ends.
* `Knot.CylinderTubes.bijective_homology_end_shell`: the inclusion of an end into the shell.
-/

open CategoryTheory AlgebraicTopology Set Metric Topology Function SingularHomology
open scoped unitInterval

noncomputable section

namespace Knot

/-- The point on the ray of `v` at the height `l`. -/
def rescale (l : ℝ) (v : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4)))) :
    ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) :=
  ⟨Real.exp (l - logNorm v) • (v : EuclideanSpace ℝ (Fin 4)),
    smul_ne_zero (Real.exp_pos _).ne' v.2⟩

/-- The new point has the new height. -/
theorem logNorm_rescale (l : ℝ) (v : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4)))) :
    logNorm (rescale l v) = l := by
  rw [logNorm, rescale, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 v.2), Real.log_exp, logNorm]
  ring

/-- At its own height a point stays. -/
@[simp]
theorem rescale_logNorm (v : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4)))) :
    rescale (logNorm v) v = v :=
  Subtype.ext (by simp [rescale])

/-- Rescaling twice is rescaling once. -/
theorem rescale_rescale (l l' : ℝ) (v : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4)))) :
    rescale l (rescale l' v) = rescale l v := by
  refine Subtype.ext ?_
  show Real.exp (l - logNorm (rescale l' v)) • Real.exp (l' - logNorm v) •
    (v : EuclideanSpace ℝ (Fin 4)) = Real.exp (l - logNorm v) • (v : EuclideanSpace ℝ (Fin 4))
  rw [logNorm_rescale, smul_smul, ← Real.exp_add]
  ring_nf

/-- Rescaling is continuous. -/
theorem continuous_rescale {Y : Type*} [TopologicalSpace Y] {l : Y → ℝ}
    {v : Y → ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4)))} (hl : Continuous l) (hv : Continuous v) :
    Continuous fun y => rescale (l y) (v y) :=
  ((Real.continuous_exp.comp (hl.sub (continuous_logNorm.comp hv))).smul
    (continuous_subtype_val.comp hv)).subtype_mk _

namespace CylinderTubes

variable {p q : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 4)} {C : ConcordanceCylinders p q}
  (T : CylinderTubes C)

/-- The end of the height `c` of the shell between `a` and `b`, with the parameter `u` of its cone
and the side `s`. -/
def IsEnd (a b c u s : ℝ) : Prop :=
  u = 0 ∧ s = -1 ∧ c = a ∨ u = 1 ∧ s = 1 ∧ c = b

variable {a b c u s : ℝ}

/-- The parameter at which a line of the tube reaches the height `l` in the end at `u`. -/
def heightParam (u l : ℝ) (z : Circle) (w : ℂ) : ℝ :=
  u + (l - logNorm (T.embedding 0 (z, u, w)))

/-- Along an end the points of a line of the tube are rescalings of one another. -/
theorem embedding_eq_rescale (he : IsEnd a b c u s) (z : Circle) (w : ℂ) {v : ℝ}
    (hv : 0 ≤ s * (v - u)) :
    T.embedding 0 (z, v, w) =
      rescale (v - u + logNorm (T.embedding 0 (z, u, w))) (T.embedding 0 (z, u, w)) := by
  have hu : u = 0 ∧ s = -1 ∨ u = 1 ∧ s = 1 := he.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩
  have hw := mem_ball_zero_iff.1 (Homeomorph.unitBall w).2
  refine Subtype.ext ?_
  have h := T.apply_add 0 hu (z := z) hw hv
  rw [add_sub_cancel] at h
  simp only [rescale, embedding, add_sub_cancel_right]
  exact h

/-- A point of the tube of radius one at a height beyond an end lies on that end, at the parameter
of its height. -/
theorem eq_heightParam (h : T.IsHeights a b) (he : IsEnd a b c u s) {z : Circle} {w : ℂ}
    (hw : ‖w‖ ≤ 1) {v : ℝ} {l : ℝ} (hl : 0 ≤ s * (l - c))
    (hv : logNorm (T.embedding 0 (z, v, w)) = l) :
    0 ≤ s * (v - u) ∧ v = T.heightParam u l z w := by
  have h0 := h.2.2 0 z 0 w (left_mem_Icc.2 zero_le_one) hw
  have h1 := h.2.2 0 z 1 w (right_mem_Icc.2 zero_le_one) hw
  rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain hle : v ≤ 0 := by
      by_contra hv'
      rcases le_total v 1 with h' | h'
      · linarith [(h.2.2 0 z v w ⟨(not_le.1 hv').le, h'⟩ hw).1]
      · rw [T.logNorm_embedding_of_one_le 0 z w h'] at hv
        linarith
    rw [T.logNorm_embedding_of_nonpos 0 z w hle] at hv
    exact ⟨by linarith, by rw [heightParam]; linarith⟩
  · obtain hle : 1 ≤ v := by
      by_contra hv'
      rcases le_total 0 v with h' | h'
      · linarith [(h.2.2 0 z v w ⟨h', (not_le.1 hv').le⟩ hw).2]
      · rw [T.logNorm_embedding_of_nonpos 0 z w h'] at hv
        linarith
    rw [T.logNorm_embedding_of_one_le 0 z w hle] at hv
    exact ⟨by linarith, by rw [heightParam]; linarith⟩

/-- The parameter of a height beyond an end lies on that end. -/
theorem heightParam_mem (h : T.IsHeights a b) (he : IsEnd a b c u s) {z : Circle} {w : ℂ}
    (hw : ‖w‖ ≤ 1) {l : ℝ} (hl : 0 ≤ s * (l - c)) :
    0 ≤ s * (T.heightParam u l z w - u) := by
  have h0 := h.2.2 0 z 0 w (left_mem_Icc.2 zero_le_one) hw
  have h1 := h.2.2 0 z 1 w (right_mem_Icc.2 zero_le_one) hw
  rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rw [heightParam] <;> linarith

/-- The point of the tube at the parameter of a height has this height. -/
theorem logNorm_embedding_heightParam (h : T.IsHeights a b) (he : IsEnd a b c u s) {z : Circle}
    {w : ℂ} (hw : ‖w‖ ≤ 1) {l : ℝ} (hl : 0 ≤ s * (l - c)) :
    logNorm (T.embedding 0 (z, T.heightParam u l z w, w)) = l := by
  rw [T.embedding_eq_rescale he z w (T.heightParam_mem h he hw hl), logNorm_rescale, heightParam]
  ring

/-- Moving along a ray beyond an end does not lead into the cylinder. -/
theorem rescale_mem_compl (h : T.IsHeights a b) (he : IsEnd a b c u s)
    {v : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4)))} (hv : v ∈ TubeCores.compl T.embedding) {l : ℝ}
    (hl : 0 ≤ s * (l - c)) (hv' : 0 ≤ s * (logNorm v - c)) :
    rescale l v ∈ TubeCores.compl T.embedding := by
  intro hmem
  obtain ⟨i, ⟨z, x, w⟩, hw, hx⟩ := mem_iUnion.1 hmem
  obtain rfl : w = 0 := hw
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hw : ‖(0 : ℂ)‖ ≤ 1 := by simp
  obtain ⟨hx', -⟩ := T.eq_heightParam h he (z := z) (v := x) hw hl
    (by rw [hx, logNorm_rescale])
  refine hv (mem_iUnion.2 ⟨0, (z, T.heightParam u (logNorm v) z 0, 0), rfl, ?_⟩)
  have h1 := T.embedding_eq_rescale he z 0 hx'
  have h2 : rescale (logNorm v) (rescale l v) = v := by rw [rescale_rescale, rescale_logNorm]
  conv_rhs => rw [← h2, ← hx, h1, rescale_rescale]
  rw [T.embedding_eq_rescale he z 0 (T.heightParam_mem h he hw hv'), heightParam]
  ring_nf

/-- The part of the tube with disc coordinate in `D`. -/
def tubePart (D : Set ℂ) : Set ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) :=
  T.embedding 0 '' {x | x.2.2 ∈ D}

/-- A sphere far out meets a part of the tube in a set with the homology of this part. -/
theorem bijective_level_tubePart {R : Type} [CommRing R] (M : ModuleCat.{0} R)
    (h : T.IsHeights a b) (he : IsEnd a b c u s) {D : Set ℂ} (hD : ∀ w ∈ D, ‖w‖ ≤ 1)
    {Y : Set ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4)))} (hY : Y = T.tubePart D)
    {A : Set {v : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) // logNorm v = c}}
    (hA : A = Subtype.val ⁻¹' Y) (hmaps : MapsTo (Subtype.val :
      {v : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) // logNorm v = c} → _) A Y) (k : ℕ) :
    Bijective (subspaceHomologyMap M
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C({v : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) // logNorm v = c}, _)) hmaps k) := by
  subst hY hA
  have hc : 0 ≤ s * (c - c) := by simp
  have hemb := (T.isOpenEmbedding_embedding 0).isEmbedding
  let co : C(↥(T.tubePart D), Circle × ℝ × ℂ) :=
    ⟨fun y => hemb.toHomeomorph.symm ⟨y.1, image_subset_range _ _ y.2⟩,
      hemb.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hco : ∀ y, T.embedding 0 (co y) = y.1 := fun y =>
    congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply _)
  have hcoD : ∀ y, (co y).2.2 ∈ D := fun y => by
    obtain ⟨x, hx, hxy⟩ := y.2
    rw [show co y = x from hemb.injective ((hco y).trans hxy.symm)]
    exact hx
  let H : C(I × ↥(T.tubePart D), Circle × ℝ × ℂ) :=
    ⟨fun r => ((co r.2).1, (1 - (r.1 : ℝ)) * T.heightParam u c (co r.2).1 (co r.2).2.2 +
      r.1 * (co r.2).2.1, (co r.2).2.2), by
      have h1 : Continuous fun y : ↥(T.tubePart D) =>
          T.heightParam u c (co y).1 (co y).2.2 :=
        continuous_const.add (continuous_const.sub ((continuous_logNorm.comp
          (T.isOpenEmbedding_embedding 0).continuous).comp (by fun_prop)))
      exact Continuous.prodMk (by fun_prop) (Continuous.prodMk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (h1.comp continuous_snd)).add (by fun_prop)) (by fun_prop))⟩
  let P : C(I × ↥(T.tubePart D), ↥(T.tubePart D)) :=
    ⟨fun r => ⟨T.embedding 0 (H r), H r, hcoD r.2, rfl⟩,
      ((T.isOpenEmbedding_embedding 0).continuous.comp H.continuous).subtype_mk _⟩
  have hP0 : ∀ y, logNorm (P (0, y)).1 = c := fun y => by
    show logNorm (T.embedding 0 (H (0, y))) = c
    rw [show H (0, y) = ((co y).1, T.heightParam u c (co y).1 (co y).2.2, (co y).2.2) by simp [H]]
    exact T.logNorm_embedding_heightParam h he (hD _ (hcoD y)) hc
  let g : C(↥(T.tubePart D), ↥(Subtype.val ⁻¹' T.tubePart D :
      Set {v : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) // logNorm v = c})) :=
    ⟨fun y => ⟨⟨(P (0, y)).1, hP0 y⟩, (P (0, y)).2⟩,
      ((continuous_subtype_val.comp (P.continuous.comp (by fun_prop))).subtype_mk _).subtype_mk _⟩
  refine bijective_map_of_homotopyInverse M _ g ?_ ?_ k
  · refine ⟨(ContinuousMap.Homotopy.refl _).cast rfl (ContinuousMap.ext fun y => ?_)⟩
    refine Subtype.ext (Subtype.ext ?_)
    show T.embedding 0 (H (0, ⟨y.1.1, hmaps y.2⟩)) = y.1.1
    set x := co ⟨y.1.1, hmaps y.2⟩
    have hx : T.embedding 0 x = y.1.1 := hco _
    have hv : x.2.1 = T.heightParam u c x.1 x.2.2 :=
      (T.eq_heightParam h he (hD _ (hcoD _)) hc (by rw [hx]; exact y.1.2)).2
    refine (congrArg (T.embedding 0) ?_).trans hx
    simp [H, x, ← hv]
  · refine ⟨⟨P, fun y => rfl, fun y => Subtype.ext ?_⟩⟩
    show T.embedding 0 (H (1, y)) = y.1
    simp [H, hco]

/-- A sphere far out is a deformation retract of `ℝ⁴` minus the origin. -/
theorem bijective_level {R : Type} [CommRing R] (M : ModuleCat.{0} R) (c : ℝ) (k : ℕ) :
    Bijective (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C({v : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) // logNorm v = c},
          ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))))))) := by
  refine bijective_map_of_homotopyInverse M _
    ⟨fun v => ⟨rescale c v, logNorm_rescale c v⟩,
      (continuous_rescale continuous_const continuous_id).subtype_mk _⟩ ?_ ?_ k
  · refine ⟨(ContinuousMap.Homotopy.refl _).cast rfl (ContinuousMap.ext fun y => ?_)⟩
    refine Subtype.ext ?_
    show rescale c y.1 = y.1
    exact (congrArg (rescale · y.1) y.2.symm).trans (rescale_logNorm _)
  · refine ⟨⟨⟨fun r => rescale ((1 - (r.1 : ℝ)) * c + r.1 * logNorm r.2) r.2,
      continuous_rescale (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_logNorm.comp continuous_snd))) continuous_snd⟩, fun v => ?_, fun v => ?_⟩⟩
    · simp
    · simp

/-- The inclusion of the shell into the complement of the cylinder is a homotopy equivalence. -/
theorem bijective_shell_compl {R : Type} [CommRing R] (M : ModuleCat.{0} R)
    (h : T.IsHeights a b) (k : ℕ) :
    Bijective (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map (TopCat.ofHom
      (⟨fun y => ⟨y.1, y.2.1⟩, continuous_subtype_val.subtype_mk _⟩ :
        C(↥(T.shell a b), ↥(TubeCores.compl T.embedding))))) := by
  have hab : a ≤ b := by linarith [h.1, h.2.1]
  let L : I × ↥(TubeCores.compl T.embedding) → ℝ := fun r =>
    (1 - (r.1 : ℝ)) * max a (min b (logNorm r.2.1)) + r.1 * logNorm r.2.1
  have hLc : Continuous L :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_const.max (continuous_const.min
        (continuous_logNorm.comp (continuous_subtype_val.comp continuous_snd))))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_logNorm.comp (continuous_subtype_val.comp continuous_snd)))
  have hmem : ∀ r, rescale (L r) r.2.1 ∈ TubeCores.compl T.embedding := by
    rintro ⟨t, v⟩
    have ht := t.2
    rcases le_total (logNorm v.1) a with hl | hl
    · have hL : L (t, v) ≤ a := by
        simp only [L, min_eq_right (hl.trans hab), max_eq_left hl]
        nlinarith [ht.1, ht.2]
      exact T.rescale_mem_compl h (Or.inl ⟨rfl, rfl, rfl⟩) v.2 (by linarith) (by linarith)
    rcases le_total b (logNorm v.1) with hl' | hl'
    · have hL : b ≤ L (t, v) := by
        simp only [L, min_eq_left hl', max_eq_right hab]
        nlinarith [ht.1, ht.2]
      exact T.rescale_mem_compl h (Or.inr ⟨rfl, rfl, rfl⟩) v.2 (by linarith) (by linarith)
    · rw [show L (t, v) = logNorm v.1 by
        simp only [L, min_eq_right hl', max_eq_right hl]; ring, rescale_logNorm]
      exact v.2
  let P : C(I × ↥(TubeCores.compl T.embedding), ↥(TubeCores.compl T.embedding)) :=
    ⟨fun r => ⟨rescale (L r) r.2.1, hmem r⟩,
      (continuous_rescale hLc (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have hP0 : ∀ v, (P (0, v)).1 ∈ T.shell a b := fun v =>
    ⟨(P (0, v)).2, by
      show a ≤ logNorm (rescale _ _)
      rw [logNorm_rescale]
      simp [L], by
      show logNorm (rescale _ _) ≤ b
      rw [logNorm_rescale]
      simp [L, hab]⟩
  refine bijective_map_of_homotopyInverse M _
    ⟨fun v => ⟨(P (0, v)).1, hP0 v⟩,
      (continuous_subtype_val.comp (P.continuous.comp (by fun_prop))).subtype_mk _⟩ ?_ ?_ k
  · refine ⟨(ContinuousMap.Homotopy.refl _).cast rfl (ContinuousMap.ext fun y => ?_)⟩
    refine Subtype.ext ?_
    show rescale (L (0, ⟨y.1, y.2.1⟩)) y.1 = y.1
    rw [show L (0, ⟨y.1, y.2.1⟩) = logNorm y.1 by simp [L, y.2.2.1, y.2.2.2], rescale_logNorm]
  · refine ⟨⟨P, fun v => rfl, fun v => Subtype.ext ?_⟩⟩
    show rescale (L (1, v)) v.1 = v.1
    simp [L]

/-- A sphere far out meets the complement of the cylinder in a set with the homology of this
complement. -/
theorem bijective_level_compl {R : Type} [CommRing R] (M : ModuleCat.{0} R)
    (h : T.IsHeights a b) (he : IsEnd a b c u s) (k : ℕ) :
    Bijective (subspaceHomologyMap M
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C({v : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) // logNorm v = c}, _))
      (mapsTo_preimage Subtype.val (TubeCores.compl T.embedding)) k) := by
  set X := TubeCores.compl T.embedding
  let f : C({v : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) // logNorm v = c},
      ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4)))) := ⟨Subtype.val, continuous_subtype_val⟩
  have hX : IsOpen X := TubeCores.isOpen_compl fun i => T.isClosed_image_core i
  have hB : IsOpen (T.tubePart (ball 0 1)) :=
    (T.isOpenEmbedding_embedding 0).isOpenMap _
      (isOpen_ball.preimage (continuous_snd.comp continuous_snd))
  have hcov : X ∪ T.tubePart (ball 0 1) = univ := eq_univ_of_forall fun v => by
    by_cases hv : v ∈ X
    · exact Or.inl hv
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 (notMem_compl_iff.1 hv)
      obtain rfl : i = 0 := Subsingleton.elim _ _
      refine Or.inr ⟨x, ?_, rfl⟩
      show x.2.2 ∈ ball (0 : ℂ) 1
      rw [show x.2.2 = 0 from hx]
      exact mem_ball_self one_pos
  have hinter : X ∩ T.tubePart (ball 0 1) = T.tubePart (ball 0 1 \ {0}) := by
    ext v
    constructor
    · rintro ⟨hv, x, hx, rfl⟩
      exact ⟨x, ⟨hx, (TubeCores.apply_mem_compl_iff T.isOpenEmbedding_embedding
        T.pairwise_disjoint_embedding).1 hv⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(TubeCores.apply_mem_compl_iff T.isOpenEmbedding_embedding
        T.pairwise_disjoint_embedding).2 hx.2, x, hx.1, rfl⟩
  -- the five lemma
  exact bijective_map_left_of_openCover M f (A := f ⁻¹' X) (B := f ⁻¹' T.tubePart (ball 0 1))
      (mapsTo_preimage f X) (mapsTo_preimage f _) (hX.preimage f.continuous)
      (hB.preimage f.continuous) hX hB (by rw [← preimage_union, hcov, preimage_univ]) hcov
      (T.bijective_level_tubePart M h he (fun w hw => (mem_ball_zero_iff.1 hw.1).le) hinter rfl _)
      (bijective_level M c) k

/-- **The inclusion of an end into the shell without the cylinder is bijective on homology.** -/
theorem bijective_homology_end_shell {R : Type} [CommRing R] (M : ModuleCat.{0} R)
    (h : T.IsHeights a b) (he : IsEnd a b c u s) (k : ℕ) :
    Bijective (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C({y : ↥(T.shell a b) // logNorm y.1 = c}, ↥(T.shell a b))))) := by
  have hcab : a ≤ c ∧ c ≤ b := by
    rcases he with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> constructor <;> linarith [h.1, h.2.1]
  let ι : C({y : ↥(T.shell a b) // logNorm y.1 = c}, ↥(T.shell a b)) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let κ : C(↥(T.shell a b), ↥(TubeCores.compl T.embedding)) :=
    ⟨fun y => ⟨y.1, y.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  let P : Set {v : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) // logNorm v = c} :=
    Subtype.val ⁻¹' TubeCores.compl T.embedding
  let g : C(↥P, ↥(TubeCores.compl T.embedding)) :=
    restrictPair ⟨Subtype.val, continuous_subtype_val⟩ (mapsTo_preimage Subtype.val _)
  let e : {y : ↥(T.shell a b) // logNorm y.1 = c} ≃ₜ ↥P :=
    { toFun := fun y => ⟨⟨y.1.1, y.2⟩, y.1.2.1⟩
      invFun := fun y =>
        ⟨⟨y.1.1, y.2, hcab.1.trans_eq y.1.2.symm, y.1.2.trans_le hcab.2⟩, y.1.2⟩
      left_inv := fun y => rfl
      right_inv := fun y => rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        _).subtype_mk _ }
  have hg : ∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map
      (TopCat.ofHom g)) := fun k => T.bijective_level_compl M h he k
  have hκι : ∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map
      (TopCat.ofHom (κ.comp ι))) :=
    bijective_map_of_conj M (κ.comp ι) g e (Homeomorph.refl _) (fun y => rfl) hg
  exact bijective_map_of_comp M ι κ (T.bijective_shell_compl M h) hκι k

end CylinderTubes

end Knot
