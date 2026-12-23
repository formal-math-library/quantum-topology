/-
Cylinders over a marked point whose arcs run up.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.BeadedComposite
import Canon.Lemmas.FurtherTheory.GraphHQFT.Reverse

/-!
# Cylinders with arcs that run up

Over a marked point of sign `-` the arc of a cylinder runs up.  Two such cylinders are composed to
the cylinder with two arcs and a coupon, whose colour is the inverse of the one that it has if the
arcs run down.

## Main definitions

* `FurtherTheory.GraphHQFT.rising`: the cylinder with one arc that runs up.
* `FurtherTheory.GraphHQFT.risingBeaded`: the cylinder with two such arcs and a coupon between them.
* `FurtherTheory.GraphHQFT.risingComposite`: the composite.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

open DefectTQFT.SurfaceModel (toProd_sub cylGluing)

/-- A vertical line in a box that is turned upside down. -/
theorem subBox_flip (t z : ℝ) : subBox 1 (-1) 1 (-1) (1 / 2, 1 - t, z) = (1 / 2, t, z) := by
  norm_num [subBox]

/-- The end of a vertical line in a box that is turned upside down. -/
theorem subBox_level (e : Bool) (z : ℝ) :
    subBox 1 (-1) 1 (-1) (1 / 2, level (!e), z) = (1 / 2, level e, z) := by
  rw [level_not, subBox_flip]

/-- The isomorphism of the duals of two lines is the inverse of that of the lines. -/
theorem signedIso_false_hom_val {A : Type} [CommGroup A] {X Y : PointedSkel ℚ A}
    (f : X ≅ (𝟭 (PointedSkel ℚ A)).obj Y) :
    (signedIso (𝟭 (PointedSkel ℚ A)) f (ε := false) (ε' := false) rfl).hom.1 = f.inv.1 := by
  simp only [signedIso, rightDualIso, rightAdjointMate, PointedSkel.comp_val,
    PointedSkel.rightUnitor_inv_val, PointedSkel.whiskerLeft_val, PointedSkel.whiskerRight_val,
    PointedSkel.id_val, PointedSkel.associator_inv_val, PointedSkel.evaluation_val,
    PointedSkel.leftUnitor_hom_val, one_mul, mul_one]
  change (1 * (1 * 1)) * f.inv.1 = f.inv.1
  ring

variable {M : HQFT.XManifold.{0} PUnit.{1} PUnit.unit 2} {i : ℝ × ℝ → M.M}
  (hi : IsThick M.cylinderCobordism.toCobordism univ (upright M i))
  (h : ∀ e, upright M i (1 / 2, level e, 0) ∉ boundaryPoints M.cylinderCobordism.toCobordism)
  {X : Type*} [TopologicalSpace X] {x : X} {G A : Type} [CommGroup G] [CommGroup A]
  (φ : FundamentalGroup.Concat X x ≃* G) (a : A) (f : C(M.M, X)) (hf : ∀ m ∈ M.basepoints, f m = x)

/-- The map of the surface, on the complement of a ribbon graph in the cylinder. -/
def offGraph (Γ : RibbonGraph M.cylinderCobordism.toCobordism) : BasedMap X x ↥Γ.supportᶜ
    (Subtype.val ⁻¹' (boundaryPoints M.cylinderCobordism.toCobordism ∪ ∅)) :=
  ⟨(cylMap f).comp ⟨Subtype.val, continuous_subtype_val⟩, by
    rintro ⟨_, _⟩ ((⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | h)
    exacts [hf m hm, hf m hm, h.elim]⟩

/-- The cylinder with one arc that runs up, coloured by a line. -/
def risingLine : ColouredXGraph (lines (1 : A →* G)) φ where
  toXGraph := overMap (column (isThick_third hi) (third_notMem h)).reverse (offGraph f hf _)
  colouring :=
    { lineColours φ a ⟨_, rfl⟩ (cylMap f) fun _ => rfl with
      hom := fun {_ c} => c.elim0
      hom_natural := fun {_ _ c} => c.elim0 }

/-- The cylinder with two arcs that run up and a coupon between them, coloured by a line and the
scalar `c`. -/
def risingSeam (c : ℚ) : ColouredXGraph (lines (1 : A →* G)) φ where
  toXGraph := overMap (seam hi h).reverse (offGraph f hf _)
  colouring :=
    { lineColours φ a ⟨_, rfl⟩ (cylMap f) fun _ => rfl with
      hom := fun _ => PointedSkel.ofScalar rfl c
      hom_natural := fun _ _ _ _ _ _ => PointedSkel.hom_ext (mul_comm _ _) }

/-- The surface with one marked point of sign `-`. -/
abbrev negativePin : ColouredSurface (lines (1 : A →* G)) φ :=
  pinned h φ a f hf (framing_ne_zero hi) false

/-- The cylinder with one arc that runs up.  The surface below is identified with its colours by the
scalar `u`. -/
def rising (u : ℚˣ) : ColouredCobordism (negativePin hi h φ a f hf) (negativePin hi h φ a f hf)
    where
  toColouredXGraph := risingLine hi h φ a f hf
  source :=
    { toDiffeomorph := .refl (𝓡 2) M.M ∞
      isPreserving := M.orientation.isPreserving_id
      image_basepoints := image_id _
      mem_marks := fun _ =>
        (Set.ext_iff.1 (RibbonGraph.support_reverse _) _).trans (slice_mem_column hi h)
      tip := fun _ => ((0 : Fin 1), true)
      apply_mark := by
        rintro ⟨_, rfl⟩
        exact (congrArg₂ M.slice (projIcc_left _).symm (third_half 0).symm).trans
          (congrArg (upright M (third i)) (subBox_level false 0).symm)
      direction_eq := by
        rintro ⟨_, rfl⟩
        exact sameRay_framing hi ⊥ fun z => (congrArg (upright M (third i))
          (subBox_level false z)).trans (congrArg₂ M.slice (projIcc_left _) (third_half z))
      sign_eq := fun _ => rfl
      mapClass_eq := ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun _ _ hw =>
        congrArg (fun w => f (pair (M := M) w).2) hw.symm⟩
      colourIso := fun _ _ _ => PointedSkel.scalarIso rfl u
      colourIso_comp := by
        intros
        ext
        exact PointedSkel.hom_ext (mul_comm _ _) }
  target :=
    { toDiffeomorph := .refl (𝓡 2) M.M ∞
      isPreserving := M.orientation.isPreserving_id
      image_basepoints := image_id _
      mem_marks := fun _ =>
        (Set.ext_iff.1 (RibbonGraph.support_reverse _) _).trans (slice_mem_column hi h)
      tip := fun _ => ((0 : Fin 1), false)
      apply_mark := by
        rintro ⟨_, rfl⟩
        exact (congrArg₂ M.slice (projIcc_right _).symm (third_half 0).symm).trans
          (congrArg (upright M (third i)) (subBox_level true 0).symm)
      direction_eq := by
        rintro ⟨_, rfl⟩
        exact sameRay_framing hi ⊤ fun z => (congrArg (upright M (third i))
          (subBox_level true z)).trans (congrArg₂ M.slice (projIcc_right _) (third_half z))
      sign_eq := fun _ => rfl
      mapClass_eq := ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun _ _ hw =>
        congrArg (fun w => f (pair (M := M) w).2) hw.symm⟩
      colourIso := fun _ _ _ => PointedSkel.scalarIso rfl 1
      colourIso_comp := by
        intros
        ext
        exact PointedSkel.hom_ext (mul_comm _ _) }

/-- The cylinder with two arcs that run up and a coupon between them, coloured by the scalar `c`. -/
def risingBeaded (c : ℚ) :
    ColouredCobordism (negativePin hi h φ a f hf) (negativePin hi h φ a f hf) where
  toColouredXGraph := risingSeam hi h φ a f hf c
  source :=
    { toDiffeomorph := .refl (𝓡 2) M.M ∞
      isPreserving := M.orientation.isPreserving_id
      image_basepoints := image_id _
      mem_marks := fun _ =>
        (Set.ext_iff.1 (RibbonGraph.support_reverse _) _).trans (slice_mem_seam hi h (.inl rfl))
      tip := fun _ => ((0 : Fin 2), true)
      apply_mark := by
        rintro ⟨_, rfl⟩
        exact (seam_arc_level hi h (t := ⊥) (o := false) rfl 0).symm.trans
          (congrArg ((seam hi h).arc (0 : Fin 2)) (subBox_level false 0).symm)
      direction_eq := by
        rintro ⟨_, rfl⟩
        exact sameRay_framing hi ⊥ fun z => (congrArg ((seam hi h).arc (0 : Fin 2))
          (subBox_level false z)).trans (seam_arc_level hi h (t := ⊥) (o := false) rfl z)
      sign_eq := fun _ => rfl
      mapClass_eq := ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun _ _ hw =>
        congrArg (fun w => f (pair (M := M) w).2) hw.symm⟩
      colourIso := fun _ _ _ => PointedSkel.scalarIso rfl 1
      colourIso_comp := by
        intros
        ext
        exact PointedSkel.hom_ext (mul_comm _ _) }
  target :=
    { toDiffeomorph := .refl (𝓡 2) M.M ∞
      isPreserving := M.orientation.isPreserving_id
      image_basepoints := image_id _
      mem_marks := fun _ =>
        (Set.ext_iff.1 (RibbonGraph.support_reverse _) _).trans (slice_mem_seam hi h (.inr rfl))
      tip := fun _ => ((1 : Fin 2), false)
      apply_mark := by
        rintro ⟨_, rfl⟩
        exact (seam_arc_level hi h (t := ⊤) (o := true) rfl 0).symm.trans
          (congrArg ((seam hi h).arc (1 : Fin 2)) (subBox_level true 0).symm)
      direction_eq := by
        rintro ⟨_, rfl⟩
        exact sameRay_framing hi ⊤ fun z => (congrArg ((seam hi h).arc (1 : Fin 2))
          (subBox_level true z)).trans (seam_arc_level hi h (t := ⊤) (o := true) rfl z)
      sign_eq := fun _ => rfl
      mapClass_eq := ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun _ _ hw =>
        congrArg (fun w => f (pair (M := M) w).2) hw.symm⟩
      colourIso := fun _ _ _ => PointedSkel.scalarIso rfl 1
      colourIso_comp := by
        intros
        ext
        exact PointedSkel.hom_ext (mul_comm _ _) }

/-- An arc that is shortened at one end is shortened at the other one when it is turned round. -/
theorem exists_flipped {W W' : Type*} {A : ℝ × ℝ × ℝ → W'} {B : ℝ × ℝ × ℝ → W} {j : W → W'}
    {e : Bool} {p : ℝ × ℝ × ℝ}
    (h : ∃ t ∈ Icc (0 : ℝ) 1,
      A (subBox 1 (-1) 1 (-1) p) = j (B ((subBox 1 (-1) 1 (-1) p).1, t, p.2.2)) ∧
      (t = (subBox 1 (-1) 1 (-1) p).2.1 ∨
        |(subBox 1 (-1) 1 (-1) p).2.1 - level e| < 1 / 2 ∧ |t - level e| < 1 / 2)) :
    ∃ t ∈ Icc (0 : ℝ) 1, A (subBox 1 (-1) 1 (-1) p) = j (B (subBox 1 (-1) 1 (-1) (p.1, t, p.2.2))) ∧
      (t = p.2.1 ∨ |p.2.1 - level (!e)| < 1 / 2 ∧ |t - level (!e)| < 1 / 2) := by
  obtain ⟨t, ht, h₁, h₂⟩ := h
  refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    h₁.trans (congrArg j (congrArg B ?_)), ?_⟩
  · exact Prod.ext rfl (Prod.ext (by simp only [subBox]; ring) rfl)
  · simp only [subBox] at h₂
    refine h₂.imp (fun h => by linarith) fun h => ?_
    rw [level_not, abs_sub_comm, abs_sub_comm (1 - t)]
    exact ⟨by convert h.1 using 2; ring, by convert h.2 using 2; ring⟩

/-- The cylinder with one arc is the lower half of the cylinder with a coupon. -/
def lowerRising (s : ℚˣ) (c : ℚ) :
    (risingLine hi h φ a f hf).Part (risingSeam hi h φ a f hf c) ⟨_, rfl⟩ (cylGluing _ M).j₀ where
  isClosedEmbedding := (cylGluing _ M).isClosedEmbedding₀
  contMDiff := (cylGluing _ M).contMDiff₀
  isPreserving := (cylGluing _ M).isPreserving₀
  keepsBoundary := keepsBoundary_gluing₀ (cylGluing _ M)
  mapsTo_points := mapsTo_empty _ _
  map := ⟨_, rfl⟩
  arc _ := (0 : Fin 2)
  coupon c := c.elim0
  isPart := ⟨fun c => c.elim0, fun c => c.elim0, fun _ _ hp =>
    (exists_flipped (seam_arc_false hi h (mapsTo_flip hp))).imp
    fun _ => And.imp_right <| And.imp_right <| Or.imp_right fun h => ⟨false,
      (congrArg (fun q => upright M (third i) q ∈ (𝓡∂ (2 + 1)).boundary M.cylinderCobordism.W)
        (subBox_level true 0)).mpr (upright_mem_boundary true),
      (congrArg (fun q => (cylGluing _ M).j₀ (upright M (third i) q) ∈
        (𝓡∂ (2 + 1)).interior M.cylinderCobordism.W) (subBox_level true 0)).mpr
          (sub_upright_mem (.inl rfl) (by norm_num [level])), h⟩,
        fun w _ hw => congrArg f
          ((congrArg (fun w => (pair (M := M) w).2) hw).trans (toProd_sub _ M 0 (.inl rfl) w.1).2)⟩
  colourIso _ _ _ _ _ _ _ := PointedSkel.scalarIso rfl s
  colourIso_detour := by
    intros
    ext
    exact PointedSkel.hom_ext (show (s : ℚ) = 1 * (s * 1) by ring)
  colourIso_detour' := by
    intros
    ext
    exact PointedSkel.hom_ext (show (s : ℚ) = s * (1 * 1) by ring)
  hom_eq := fun {_ _ c} => c.elim0

/-- The cylinder with one arc is the upper half of the cylinder with a coupon. -/
def upperRising (s : ℚˣ) (c : ℚ) :
    (risingLine hi h φ a f hf).Part (risingSeam hi h φ a f hf c) ⟨_, rfl⟩ (cylGluing _ M).j₁ where
  isClosedEmbedding := (cylGluing _ M).isClosedEmbedding₁
  contMDiff := (cylGluing _ M).contMDiff₁
  isPreserving := (cylGluing _ M).isPreserving₁
  keepsBoundary := keepsBoundary_gluing₁ (cylGluing _ M)
  mapsTo_points := mapsTo_empty _ _
  map := ⟨_, rfl⟩
  arc _ := (1 : Fin 2)
  coupon c := c.elim0
  isPart := ⟨fun c => c.elim0, fun c => c.elim0, fun _ _ hp =>
    (exists_flipped (seam_arc_true hi h (mapsTo_flip hp))).imp
    fun _ => And.imp_right <| And.imp_right <| Or.imp_right fun h => ⟨true,
      (congrArg (fun q => upright M (third i) q ∈ (𝓡∂ (2 + 1)).boundary M.cylinderCobordism.W)
        (subBox_level false 0)).mpr (upright_mem_boundary false),
      (congrArg (fun q => (cylGluing _ M).j₁ (upright M (third i) q) ∈
        (𝓡∂ (2 + 1)).interior M.cylinderCobordism.W) (subBox_level false 0)).mpr
          (sub_upright_mem (.inr rfl) (by norm_num [level])), h⟩,
        fun w _ hw => congrArg f ((congrArg (fun w => (pair (M := M) w).2) hw).trans
          (toProd_sub _ M (1 / 2) (.inr rfl) w.1).2)⟩
  colourIso _ _ _ _ _ _ _ := PointedSkel.scalarIso rfl s
  colourIso_detour := by
    intros
    ext
    exact PointedSkel.hom_ext (show (s : ℚ) = 1 * (s * 1) by ring)
  colourIso_detour' := by
    intros
    ext
    exact PointedSkel.hom_ext (show (s : ℚ) = s * (1 * 1) by ring)
  hom_eq := fun {_ _ c} => c.elim0

/-- Two cylinders with an arc that runs up make up the cylinder with a coupon, which has the inverse
of the colour that it has if the arcs run down. -/
def risingComposite (s u : ℚˣ) : (rising hi h φ a f hf s).Composite (rising hi h φ a f hf u)
    (risingBeaded hi h φ a f hf ((s * u)⁻¹ : ℚˣ)) where
  toManifoldGluing := cylGluing _ M
  gluedMap := ⟨_, rfl⟩
  part₀ := lowerRising hi h φ a f hf s _
  part₁ := upperRising hi h φ a f hf 1 _
  map_eq w w' hw := congrArg f ((toProd_sub _ M 0 (.inl rfl) w.1).2.symm.trans
    ((congrArg (fun w => (pair (M := M) w).2) hw).trans (toProd_sub _ M (1 / 2) (.inr rfl) w'.1).2))
  junction a :=
    { coupon := (0 : Fin 1)
      coupon_mid := by
        obtain ⟨_, rfl⟩ := a
        exact seam_coupon_mid hi h
      legs_bottom := rfl
      legs_top := rfl
      bottom_eq := fun t ht => by
        have e := fun z => (seam_coupon_false hi h (z := z) ht).trans
          (congrArg (fun q => (cylGluing _ M).j₀ (upright M (third i) q)) (subBox_flip _ z).symm)
        exact ⟨_, ⟨by linarith [ht.2], by linarith [ht.1]⟩, e 0,
          (congrArg velocity (funext e)) ▸ .rfl⟩
      top_eq := fun t ht => by
        have e := fun z => (seam_coupon_true hi h (z := z) ht).trans
          (congrArg (fun q => (cylGluing _ M).j₁ (upright M (third i) q)) (subBox_flip _ z).symm)
        exact ⟨_, ⟨by linarith [ht.2], by linarith [ht.1]⟩, e 0,
          (congrArg velocity (funext e)) ▸ .rfl⟩
      hom_eq := by
        intros
        refine PointedSkel.hom_ext
          (Eq.trans ?_ (congrArg (· * 1 * 1) (signedIso_false_hom_val _)).symm)
        refine show (((s * u)⁻¹ : ℚˣ) : ℚ) = ((1 : ℚˣ) : ℚ) * (((u⁻¹ : ℚˣ) : ℚ) * ((1 : ℚˣ) : ℚ)) *
          ((s⁻¹ : ℚˣ) : ℚ) * 1 * 1 from ?_
        simp }
  bijective_arc := by
    refine ⟨?_, fun r => ?_⟩
    · rintro (r | r) (r' | r') h
      · exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) r r')
      · exact absurd (show (0 : Fin 2) = 1 from h) (by decide)
      · exact absurd (show (1 : Fin 2) = 0 from h) (by decide)
      · exact congrArg Sum.inr (Subsingleton.elim (α := Fin 1) r r')
    · rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
      exacts [⟨.inl (0 : Fin 1), rfl⟩, ⟨.inr (0 : Fin 1), rfl⟩]
  bijective_coupon := by
    refine ⟨?_, fun c => ⟨.inl ⟨_, rfl⟩, Subsingleton.elim (α := Fin 1) _ _⟩⟩
    rintro (⟨_, rfl⟩ | c | c) (⟨_, rfl⟩ | c' | c') _
    all_goals first | exact c.elim0 | exact c'.elim0 | rfl
  points_eq := ⟨∅, empty_subset _, by
    refine (eq_empty_of_forall_notMem ?_).symm
    rintro w ((⟨_, h, _⟩ | ⟨_, h, _⟩) | h) <;> exact h.elim⟩
  source_eq := by
    refine ⟨fun m => ((cylGluing _ M).incl₀_comp m).symm, ?_⟩
    rintro _ _ _ _ _ _ _ _ _ g ⟨_, _, hg⟩
    ext
    exact PointedSkel.hom_ext ((congrArg (· * (1 : ℚ))
      (PointedSkel.eqToHom_val (rfl : (⟨a⟩ : PointedSkel ℚ A) = ⟨a⟩))).trans
      ((mul_one 1).trans (mul_hom_eq_one hg).symm))
  target_eq := by
    refine ⟨fun m => ((cylGluing _ M).incl₁_comp m).symm, ?_⟩
    rintro _ _ _ _ _ _ _ _ _ g ⟨_, _, hg⟩
    ext
    exact PointedSkel.hom_ext ((congrArg (· * (1 : ℚ))
      (PointedSkel.eqToHom_val (rfl : (⟨a⟩ : PointedSkel ℚ A) = ⟨a⟩))).trans
      ((mul_one 1).trans (mul_hom_eq_one hg).symm))

end FurtherTheory.GraphHQFT
