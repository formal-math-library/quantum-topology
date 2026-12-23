import Canon.Lemmas.Manifold.DiscreteSheets
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.End
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PullbackFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Index.RelatedFrame

/-!
# The slices of the torus ends

The three-tori of several torus ends together form one closed three-manifold with a frame of unit
fields in the directions of the sides, and the group of the covering translates them.

## Main definitions

* `TorusSlices`: the tori of the ends, with their coordinates `TorusSlices.point` and their frame
  `TorusSlices.frame`.

## Main results

* `TorusSlices.structureFunction_frame`: the fields of the frame commute.
* `TorusSlices.isTwist`: the group preserves the frame.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {κ : Type}

/-- The tori of the ends `Φ k`, one for each end. -/
def TorusSlices (_Φ : κ → TorusEnd e G) : Type := Sheets κ (FlatTorus 3)

namespace TorusSlices

variable {Φ : κ → TorusEnd e G}

instance : TopologicalSpace (TorusSlices Φ) :=
  inferInstanceAs (TopologicalSpace (Sheets κ (FlatTorus 3)))

instance : T2Space (TorusSlices Φ) := inferInstanceAs (T2Space (Sheets κ (FlatTorus 3)))

instance [Finite κ] : CompactSpace (TorusSlices Φ) :=
  inferInstanceAs (CompactSpace (Sheets κ (FlatTorus 3)))

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (TorusSlices Φ) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Sheets κ (FlatTorus 3)))

instance (n : WithTop ℕ∞) : IsManifold (𝓡 3) n (TorusSlices Φ) :=
  inferInstanceAs (IsManifold (𝓡 3) n (Sheets κ (FlatTorus 3)))

instance : MeasurableSpace (TorusSlices Φ) := borel _

instance : BorelSpace (TorusSlices Φ) := ⟨rfl⟩

/-- The end of a point. -/
def index (y : TorusSlices Φ) : κ := Sheets.index y

/-- The point on the torus. -/
def proj (y : TorusSlices Φ) : FlatTorus 3 := Sheets.proj y

variable (Φ) in
/-- The point of the torus of the end `k` with the coordinates `x`. -/
def point (k : κ) (x : Fin 3 → ℝ) : TorusSlices Φ :=
  Sheets.mk k (FlatTorus.proj (WithLp.toLp 2 x))

/-- Every point has coordinates. -/
theorem exists_point_eq (y : TorusSlices Φ) : ∃ k x, point Φ k x = y := by
  obtain ⟨x, hx⟩ := FlatTorus.proj_surjective y.proj
  refine ⟨y.index, WithLp.ofLp x, ?_⟩
  show Sheets.mk (Sheets.index y) (FlatTorus.proj x) = y
  rw [hx]
  exact Sheets.mk_index_proj y

/-- Points agree if their coordinates differ by integers. -/
theorem point_eq_iff {k l : κ} {x y : Fin 3 → ℝ} :
    point Φ k x = point Φ l y ↔ k = l ∧ ∃ n : Fin 3 → ℤ, ∀ i, x i = y i + n i := by
  have h1 : FlatTorus.proj (WithLp.toLp 2 y) = FlatTorus.proj (WithLp.toLp 2 x) ↔
      ∃ n : Fin 3 → ℤ, ∀ i, x i = y i + n i := by
    rw [FlatTorus.proj_eq_proj_iff]
    refine ⟨fun h => ?_, fun ⟨n, hn⟩ i => ⟨n i, by simp [hn i]⟩⟩
    choose n hn using h
    exact ⟨n, fun i => by
      have := hn i
      simp at this
      linarith⟩
  rw [← h1]
  refine ⟨fun h => ⟨congrArg index h, (congrArg proj h).symm⟩, fun ⟨h, h'⟩ => ?_⟩
  subst h
  exact congrArg (Sheets.mk k) h'.symm

/-- The inclusion of a torus is a local diffeomorphism. -/
theorem isLocalDiffeomorph_mk (k : κ) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Sheets.mk k : FlatTorus 3 → Sheets κ (FlatTorus 3)) :=
  fun x => ⟨{ toFun := Sheets.mk k
              invFun := Sheets.proj
              source := univ
              target := range (Sheets.mk k)
              map_source' := fun y _ => mem_range_self y
              map_target' := fun _ _ => mem_univ _
              left_inv' := fun _ _ => rfl
              right_inv' := by rintro _ ⟨y, rfl⟩; rfl
              open_source := isOpen_univ
              open_target := (Sheets.isOpenEmbedding_mk k).isOpen_range
              contMDiffOn_toFun := (Sheets.contMDiff_mk k).contMDiffOn
              contMDiffOn_invFun := Sheets.isLocalDiffeomorph_proj.contMDiff.contMDiffOn },
    mem_univ x, eqOn_refl _ _⟩

/-- The coordinates are local diffeomorphisms. -/
theorem isLocalDiffeomorph_point (k : κ) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ (point Φ k) := fun x =>
  (((EuclideanSpace.equiv (Fin 3) ℝ).symm.toDiffeomorph.isLocalDiffeomorph x).comp _ _
    (FlatTorus.isLocalDiffeomorph_proj ∞ _)).comp _ _ (isLocalDiffeomorph_mk k _)

/-- The projection to the torus is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (proj : TorusSlices Φ → FlatTorus 3) :=
  Sheets.isLocalDiffeomorph_proj (ι := κ) (N := FlatTorus 3)

/-- The end is locally constant. -/
theorem eventually_index_eq (y : TorusSlices Φ) : ∀ᶠ z in 𝓝 y, z.index = y.index :=
  (Sheets.isOpen_index (N := FlatTorus 3) y.index).mem_nhds rfl

variable (Φ) in
/-- The fields of length one in the directions of the sides of the tori. -/
def frame (i : Fin 3) (y : TorusSlices Φ) : TangentSpace (𝓡 3) y :=
  ((Φ y.index).length i)⁻¹ • VectorField.mpullback (𝓡 3) (𝓡 3) proj (FlatTorus.torusFrame i) y

/-- The fields form a frame. -/
theorem isLocalFrameOn_frame :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (frame Φ) univ := by
  have h := isLocalFrameOn_mpullback (isLocalDiffeomorph_proj (Φ := Φ))
    (FlatTorus.isLocalFrameOn_torusFrame (d := 3))
  have hl : ∀ (y : TorusSlices Φ) (i : Fin 3), IsUnit ((Φ y.index).length i)⁻¹ := fun y i =>
    (inv_ne_zero ((Φ y.index).length_pos i).ne').isUnit
  have h1 : ∀ y, LinearIndependent ℝ fun i => frame Φ i y := fun y =>
    (h.linearIndependent (mem_univ y)).units_smul fun i => (hl y i).unit
  refine ⟨fun {y} _ => h1 y, fun {y} _ => ?_, fun i => contMDiffOn_univ.2 fun y => ?_⟩
  · have : FiniteDimensional ℝ (TangentSpace (𝓡 3) y) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    exact ((h1 y).span_eq_top_of_card_eq_finrank' (by
      rw [Fintype.card_fin]
      exact finrank_euclideanSpace_fin.symm)).ge
  · have h2 := (contMDiffOn_univ.1 (h.contMDiffOn i) y).const_smul_section
      (a := ((Φ y.index).length i)⁻¹)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [eventually_index_eq y] with z hz
    rw [frame, hz]
    rfl

/-- The fields in the coordinates. -/
theorem mfderiv_point (k : κ) (x : Fin 3 → ℝ) (i : Fin 3) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (point Φ k) x (Pi.single i 1) =
      (Φ k).length i • frame Φ i (point Φ k x) := by
  have hP := isLocalDiffeomorph_proj (Φ := Φ) (point Φ k x)
  have h1 := (hP.mfderivToContinuousLinearEquiv (by simp)).injective
  refine h1 ?_
  have h2 : mfderiv (𝓡 3) (𝓡 3) proj (point Φ k x) (frame Φ i (point Φ k x)) =
      ((Φ k).length i)⁻¹ • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 3)) := by
    rw [frame, map_smul, mfderiv_mpullback isLocalDiffeomorph_proj]
    rfl
  let L : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have h3 := ((FlatTorus.contMDiff_proj ∞ (L x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    L.hasMFDerivAt
  have h4 := (hP.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    ((isLocalDiffeomorph_point (Φ := Φ) k x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h5 := DFunLike.congr_fun (hasMFDerivAt_unique h4 h3) (Pi.single i 1)
  refine h5.trans (Eq.trans ?_ (map_smul _ _ _).symm)
  refine Eq.trans ?_ (congrArg ((Φ k).length i • ·) h2).symm
  rw [FlatTorus.mfderiv_proj]
  refine Eq.trans ?_ (smul_inv_smul₀ ((Φ k).length_pos i).ne' _).symm
  rfl

/-- The fields commute. -/
theorem structureFunction_frame (i j k : Fin 3) (y : TorusSlices Φ) :
    structureFunction (isLocalFrameOn_frame (Φ := Φ)) i j k y = 0 := by
  let X : Fin 3 → (y : TorusSlices Φ) → TangentSpace (𝓡 3) y := fun i =>
    VectorField.mpullback (𝓡 3) (𝓡 3) proj (FlatTorus.torusFrame i)
  have hX : ∀ i, MDifferentiableAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (fun y => (⟨y, X i y⟩ : TangentBundle (𝓡 3) (TorusSlices Φ))) y := fun i =>
    (contMDiffOn_univ.1 ((isLocalFrameOn_mpullback (isLocalDiffeomorph_proj (Φ := Φ))
      (FlatTorus.isLocalFrameOn_torusFrame (d := 3))).contMDiffOn i) y).mdifferentiableAt (by simp)
  have h1 : VectorField.mlieBracket (𝓡 3) (X i) (X j) y = 0 := by
    have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      decide
    have h3 := VectorField.mpullback_mlieBracket (I := 𝓡 3) (I' := 𝓡 3) (n := ∞)
      (f := (proj : TorusSlices Φ → FlatTorus 3)) (V := FlatTorus.torusFrame i)
      (W := FlatTorus.torusFrame j) (x₀ := y)
      ((FlatTorus.contMDiff_torusFrame i _).mdifferentiableAt (by simp))
      ((FlatTorus.contMDiff_torusFrame j _).mdifferentiableAt (by simp))
      (isLocalDiffeomorph_proj.contMDiff y) h2
    refine h3.symm.trans ?_
    rw [VectorField.mpullback_apply, FlatTorus.mlieBracket_torusFrame, map_zero]
  have h2 : ∀ i, frame Φ i =ᶠ[𝓝 y] ((Φ y.index).length i)⁻¹ • X i := fun i => by
    filter_upwards [eventually_index_eq y] with z hz
    rw [frame, hz]
    rfl
  rw [structureFunction, (h2 i).mlieBracket_vectorField_eq (h2 j),
    VectorField.mlieBracket_const_smul_left (hX i), VectorField.mlieBracket_const_smul_right (hX j),
    h1, smul_zero, smul_zero, map_zero]

/-- The element `g` translates the torus of each end. -/
def translate (g : G) (y : TorusSlices Φ) : TorusSlices Φ :=
  Sheets.mk y.index (y.proj + FlatTorus.proj (WithLp.toLp 2 ((Φ y.index).shift g)))

/-- The translation in the coordinates. -/
theorem translate_point (g : G) (k : κ) (x : Fin 3 → ℝ) :
    translate g (point Φ k x) = point Φ k fun i => x i + (Φ k).shift g i :=
  congrArg (Sheets.mk k) (FlatTorus.proj_add _ _).symm

instance : MulAction G (TorusSlices Φ) where
  smul := translate
  one_smul y := by
    obtain ⟨k, x, rfl⟩ := exists_point_eq y
    refine (translate_point 1 k x).trans (point_eq_iff.2 ⟨rfl, ?_⟩)
    have h := (Φ k).smul_toFun 1 1 x one_pos
    rw [one_smul] at h
    exact (((Φ k).toFun_eq_iff 1 1 _ _ one_pos one_pos).1 h.symm).2
  mul_smul g h y := by
    obtain ⟨k, x, rfl⟩ := exists_point_eq y
    refine (translate_point (g * h) k x).trans (Eq.trans ?_
      ((congrArg (translate g) (translate_point h k x)).trans (translate_point g k _)).symm)
    refine point_eq_iff.2 ⟨rfl, ?_⟩
    have h1 := (Φ k).smul_toFun (g * h) 1 x one_pos
    rw [mul_smul, (Φ k).smul_toFun h 1 x one_pos, (Φ k).smul_toFun g 1 _ one_pos] at h1
    exact (((Φ k).toFun_eq_iff 1 1 _ _ one_pos one_pos).1 h1.symm).2

/-- The group translates the tori. -/
theorem smul_point (g : G) (k : κ) (x : Fin 3 → ℝ) :
    g • point Φ k x = point Φ k fun i => x i + (Φ k).shift g i := translate_point g k x

/-- The group in the coordinates. -/
theorem smul_comp_point (g : G) (k : κ) : (fun y : TorusSlices Φ => g • y) ∘ point Φ k =
    point Φ k ∘ fun x => x + (Φ k).shift g := funext fun x => smul_point g k x

/-- The group acts smoothly. -/
theorem contMDiff_smul (g : G) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : TorusSlices Φ => g • y := fun y => by
  obtain ⟨k, x, rfl⟩ := exists_point_eq y
  refine (isLocalDiffeomorph_point k x).contMDiffAt_comp_iff.1 ?_
  rw [smul_comp_point]
  exact ((isLocalDiffeomorph_point k).contMDiff.comp (contDiff_id.add contDiff_const).contMDiff) x

section Functions

variable {W : Type} {F : κ → (Fin 3 → ℝ) → W}

/-- The function on the tori which is `F k` in the coordinates of the end `k`. -/
def descend (F : κ → (Fin 3 → ℝ) → W) (y : TorusSlices Φ) : W :=
  F y.index (WithLp.ofLp (FlatTorus.lift y.proj))

variable (hF : ∀ k x (n : Fin 3 → ℤ), F k (fun i => x i + n i) = F k x)

include hF in
/-- The function in the coordinates. -/
theorem descend_point (k : κ) (x : Fin 3 → ℝ) : descend F (point Φ k x) = F k x := by
  have h : point Φ k (WithLp.ofLp (FlatTorus.lift (point Φ k x).proj)) = point Φ k x :=
    congrArg (Sheets.mk k) (FlatTorus.proj_lift (FlatTorus.proj (WithLp.toLp 2 x)))
  obtain ⟨n, hn⟩ := (point_eq_iff.1 h).2
  exact (congrArg (F k) (funext hn)).trans (hF k x n)

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

include hF in
/-- It is smooth. -/
theorem contMDiff_descend (h : ∀ k, ContDiff ℝ ∞ (F k)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ (descend F : TorusSlices Φ → W) := fun y => by
  obtain ⟨k, x, rfl⟩ := exists_point_eq y
  exact (isLocalDiffeomorph_point k x).contMDiffAt_comp_iff.1
    (((h k).contMDiff x).congr_of_eventuallyEq (.of_forall (descend_point hF k)))

/-- Derivatives along the frame in the coordinates. -/
theorem frameDeriv_point {u : TorusSlices Φ → W} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ u) (i : Fin 3)
    (k : κ) (x : Fin 3 → ℝ) : (Φ k).length i • frameDeriv (frame Φ) i u (point Φ k x) =
      fderiv ℝ (u ∘ point Φ k) x (Pi.single i 1) := by
  have h2 := ((hu (point Φ k x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    ((isLocalDiffeomorph_point (Φ := Φ) k x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] W => L (Pi.single i 1))
    (mfderiv_eq_fderiv.symm.trans h2.mfderiv)
  refine Eq.trans ?_ h3.symm
  exact ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, W) u (point Φ k x)) (mfderiv_point k x i)).trans
    (map_smul _ _ _)).symm

end Functions

variable {q : G → ℍ[ℝ]}

/-- The group preserves the frame. -/
theorem isTwist (ht : IsTwist e q) : IsTwist (frame Φ) q where
  contMDiff_smul := contMDiff_smul
  eq_one_of_smul_eq g y hy := by
    obtain ⟨k, x, rfl⟩ := exists_point_eq y
    refine ht.eq_one_of_smul_eq g ((Φ k).toFun (1, x)) ?_
    rw [(Φ k).smul_toFun g 1 x one_pos]
    exact ((Φ k).toFun_eq_iff 1 1 _ _ one_pos one_pos).2 ⟨rfl, (point_eq_iff.1
      ((smul_point g k x).symm.trans hy)).2⟩
  mfderiv_smul g i y := by
    obtain ⟨k, x, rfl⟩ := exists_point_eq y
    have hp := fun x => ((isLocalDiffeomorph_point (Φ := Φ) k x).mdifferentiableAt
      (by simp)).hasMFDerivAt
    have h1 := (((contMDiff_smul g (point Φ k x)).mdifferentiableAt (by simp)).hasMFDerivAt).comp x
      (hp x)
    have h2 : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun x => x + (Φ k).shift g) x
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) := ((hasFDerivAt_id x).add_const _).hasMFDerivAt
    rw [smul_comp_point] at h1
    have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 ((hp _).comp x h2)) (Pi.single i 1)
    have h4 : (mfderiv (𝓡 3) (𝓡 3) (fun y : TorusSlices Φ => g • y) (point Φ k x))
        ((Φ k).length i • frame Φ i (point Φ k x)) =
          ((Φ k).length i • frame Φ i (point Φ k (x + (Φ k).shift g)) :
            EuclideanSpace ℝ (Fin 3)) := by
      rw [← mfderiv_point, ← mfderiv_point]
      exact h3
    exact (smul_right_injective (EuclideanSpace ℝ (Fin 3)) ((Φ k).length_pos i).ne'
      ((map_smul _ _ _).symm.trans h4)).trans (congrArg (fun z =>
        (frame Φ i z : EuclideanSpace ℝ (Fin 3))) (smul_point g k x).symm)
  norm_eq_one := ht.norm_eq_one
  mul := ht.mul

end TorusSlices

end FurtherProofs.PropertyP
