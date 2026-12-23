/-
Cylinders over copies of a three-manifold.
-/
import Canon.Lemmas.Manifold.DiscreteSheets
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.OppositeFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CylinderMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PullbackFrame

/-!
# Copies of a three-manifold as slices

Disjoint cylinders over the same three-manifold are one cylinder, whose slices are copies of the
three-manifold.

## Main definitions

* `FurtherProofs.PropertyP.sheetsFrame ε f`: the frame `f` on all copies, with the signs `ε`.

## Main results

* `FurtherProofs.PropertyP.IsCylinderMap.sheets`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Function
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {ι N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {f : Fin 3 → (y : N) → TangentSpace J y}

/-- The frame `f` on copies of a three-manifold, with the sign `ε a` on the copy `a`. -/
def sheetsFrame (ε : ι → ℤˣ) (f : Fin 3 → (y : N) → TangentSpace J y) (i : Fin 3)
    (y : Sheets ι N) : TangentSpace J y :=
  ((ε (Sheets.index y) : ℤ) : ℝ) • VectorField.mpullback J J Sheets.proj (f i) y

variable {ε : ι → ℤˣ}

theorem mfderiv_proj_sheetsFrame (i : Fin 3) (y : Sheets ι N) :
    mfderiv J J Sheets.proj y (sheetsFrame ε f i y) =
      ((ε (Sheets.index y) : ℤ) : ℝ) • f i (Sheets.proj y) := by
  rw [sheetsFrame, map_smul, mfderiv_mpullback Sheets.isLocalDiffeomorph_proj]

/-- The frame of the copies is a frame. -/
theorem isLocalFrameOn_sheetsFrame [CompleteSpace E'] (hf : IsLocalFrameOn J E' ∞ f univ) :
    IsLocalFrameOn J E' ∞ (sheetsFrame ε f) univ := by
  have h : ∀ s : ℤˣ, IsLocalFrameOn J E' ∞ (fun i (y : Sheets ι N) =>
      ((s : ℤ) : ℝ) • VectorField.mpullback J J Sheets.proj (f i) y) univ := fun s => by
    have h1 := isLocalFrameOn_mpullback (Sheets.isLocalDiffeomorph_proj (ι := ι)) hf
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using h1
    · simpa using isLocalFrameOn_neg_fun h1
  refine ⟨fun {y} hy => (h _).linearIndependent hy, fun {y} hy => (h _).generating hy,
    fun i => contMDiffOn_univ.2 fun y => ?_⟩
  refine (contMDiffOn_univ.1 ((h (ε (Sheets.index y))).contMDiffOn i) y).congr_of_eventuallyEq ?_
  filter_upwards [(Sheets.isOpen_index (N := N) (Sheets.index y)).mem_nhds rfl] with z hz
  rw [sheetsFrame, show Sheets.index z = Sheets.index y from hz]

/-- The symmetry of the copies. -/
theorem isTwist_sheetsFrame {G : Type} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
    (ht : IsTwist f q) : IsTwist (sheetsFrame ε f) q where
  contMDiff_smul g := Sheets.contMDiff_map id (ht.contMDiff_smul g)
  eq_one_of_smul_eq g y h := ht.eq_one_of_smul_eq g (Sheets.proj y) (congrArg Sheets.proj h)
  mfderiv_smul g i y := by
    have hp := Sheets.isLocalDiffeomorph_proj (ι := ι) (N := N) (I := J) (n := ∞)
    have h1 := (hp (g • y)).mdifferentiableAt (by simp)
    have h2 := (Sheets.contMDiff_map (ι := ι) id (ht.contMDiff_smul g) y).mdifferentiableAt
      (n := ∞) (by simp)
    refine ((hp (g • y)).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    refine (mfderiv_comp_apply y h1 h2 _).symm.trans ((mfderiv_comp_apply y
      ((ht.contMDiff_smul g _).mdifferentiableAt (by simp))
        ((hp y).mdifferentiableAt (by simp)) _).trans ?_)
    refine Eq.trans ?_ (mfderiv_proj_sheetsFrame i (g • y)).symm
    rw [mfderiv_proj_sheetsFrame, map_smul, ht.mfderiv_smul]
    rfl
  norm_eq_one := ht.norm_eq_one
  mul := ht.mul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type} [Group G] [MulAction G N] [MulAction G M] {S : Set ℝ} {Φ : ι → ℝ × N → M}

/-- The differential of the coordinates on the copies. -/
theorem IsCylinderMap.hasMFDerivAt_sheets (h : ∀ a, IsCylinderMap I J G S (Φ a)) (hS : IsOpen S)
    {p : ℝ × Sheets ι N} (hp : p.1 ∈ S) :
    HasMFDerivAt (𝓘(ℝ, ℝ).prod J) I
      (fun p : ℝ × Sheets ι N => Φ (Sheets.index p.2) (p.1, Sheets.proj p.2)) p
      ((mfderiv (𝓘(ℝ, ℝ).prod J) I (Φ (Sheets.index p.2)) (p.1, Sheets.proj p.2)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (mfderiv J J Sheets.proj p.2))) := by
  have h1 := ((h (Sheets.index p.2)).contMDiffAt hS (p := (p.1, Sheets.proj p.2))
    hp).mdifferentiableAt (by simp)
  have h2 := (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) p.1).prodMap
    ((Sheets.isLocalDiffeomorph_proj (I := J) p.2).mdifferentiableAt (n := ∞)
      (by simp)).hasMFDerivAt
  rw [mfderiv_id] at h2
  refine (h1.hasMFDerivAt.comp p h2).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.eventually
    ((Sheets.isOpen_index (N := N) (Sheets.index p.2)).mem_nhds rfl)] with q hq
  rw [show Sheets.index q.2 = Sheets.index p.2 from hq]
  rfl

/-- The coordinates on the copies carry the frame of the copies to that of the cylinders. -/
theorem IsCylinderMap.mfderiv_sheets (h : ∀ a, IsCylinderMap I J G S (Φ a)) (hS : IsOpen S)
    {p : ℝ × Sheets ι N} (hp : p.1 ∈ S) (i : Fin 4) :
    mfderiv (𝓘(ℝ, ℝ).prod J) I
        (fun p : ℝ × Sheets ι N => Φ (Sheets.index p.2) (p.1, Sheets.proj p.2)) p
        (cylinderFrame (sheetsFrame ε f) i p) =
      mfderiv (𝓘(ℝ, ℝ).prod J) I (Φ (Sheets.index p.2)) (p.1, Sheets.proj p.2)
        (cylinderFrame (fun i y => ((ε (Sheets.index p.2) : ℤ) : ℝ) • f i y) i
          (p.1, Sheets.proj p.2)) := by
  rw [(hasMFDerivAt_sheets h hS hp).mfderiv]
  refine congrArg (mfderiv (𝓘(ℝ, ℝ).prod J) I (Φ (Sheets.index p.2)) (p.1, Sheets.proj p.2)) ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Prod.ext rfl (map_zero (mfderiv J J Sheets.proj p.2))
  · exact Prod.ext rfl (mfderiv_proj_sheetsFrame i p.2)

/-- **Disjoint cylinders** over the same three-manifold are a cylinder over its copies. -/
theorem IsCylinderMap.sheets (h : ∀ a, IsCylinderMap I J G S (Φ a)) (hS : IsOpen S)
    (hd : ∀ (a b : ι) (p q : ℝ × N), p.1 ∈ S → q.1 ∈ S → Φ a p = Φ b q → a = b) :
    IsCylinderMap I J G S
      fun p : ℝ × Sheets ι N => Φ (Sheets.index p.2) (p.1, Sheets.proj p.2) where
  contMDiffOn p hp := by
    have h1 := ((h (Sheets.index p.2)).contMDiffAt hS (p := (p.1, Sheets.proj p.2)) hp).comp p
      (f := Prod.map id Sheets.proj)
      (contMDiff_id.prodMap Sheets.isLocalDiffeomorph_proj.contMDiff p)
    refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [continuous_snd.continuousAt.eventually
      ((Sheets.isOpen_index (N := N) (Sheets.index p.2)).mem_nhds rfl)] with q hq
    rw [show Sheets.index q.2 = Sheets.index p.2 from hq]
    rfl
  bijective_mfderiv p hp := by
    rw [(hasMFDerivAt_sheets h hS hp).mfderiv]
    exact ((h _).bijective_mfderiv (p.1, Sheets.proj p.2) hp).comp (bijective_id.prodMap
      ((Sheets.isLocalDiffeomorph_proj p.2).mfderivToContinuousLinearEquiv (n := ∞)
        (by simp)).bijective)
  injOn p hp p' hp' hpp' := by
    have h1 : Sheets.index p.2 = Sheets.index p'.2 :=
      hd _ _ (p.1, Sheets.proj p.2) (p'.1, Sheets.proj p'.2) hp hp' hpp'
    have h2 : Φ (Sheets.index p'.2) (p.1, Sheets.proj p.2) =
        Φ (Sheets.index p'.2) (p'.1, Sheets.proj p'.2) :=
      (congrArg (fun a => Φ a (p.1, Sheets.proj p.2)) h1.symm).trans hpp'
    have h3 := (h _).injOn (x₁ := (p.1, Sheets.proj p.2)) hp
      (show (p'.1, Sheets.proj p'.2) ∈ _ from hp') h2
    exact Prod.ext (Prod.ext_iff.1 h3).1 (Sigma.ext h1 (heq_of_eq (Prod.ext_iff.1 h3).2))
  smul g t y ht := (h _).smul g t _ ht

end FurtherProofs.PropertyP
