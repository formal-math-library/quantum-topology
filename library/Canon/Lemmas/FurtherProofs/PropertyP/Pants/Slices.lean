/-
The ends of the product of the plane without two points and a surface.
-/
import Canon.Lemmas.Manifold.DiscreteCopies
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.SliceFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.EuclideanCharts
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PullbackFrame

/-!
# The ends of a product

The product of the plane without two points and a closed surface `R` has three ends.  Together they
are a half cylinder over three copies of the product of the circle and `R`.

## Main definitions

* `FurtherProofs.PropertyP.CircleProduct R`: the product of the circle and the surface.
* `FurtherProofs.PropertyP.EndSlices R`: the three copies.
* `FurtherProofs.PropertyP.endSlicesFrame`: their frame.
* `FurtherProofs.PropertyP.PantsProduct R`: the product of the plane without two points and `R`.
* `FurtherProofs.PropertyP.pantsProductFrame`: its frame.
* `FurtherProofs.PropertyP.pantsTube`: the coordinates of the ends.
* `FurtherProofs.PropertyP.endRotation`: the rotation of the frame on the ends.

## Main results

* `FurtherProofs.PropertyP.mfderiv_pantsTube`
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Manifold
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### The product of the circle and a surface -/

/-- The product of the circle and a surface, with charts in Euclidean space. -/
def CircleProduct (R : Type*) : Type _ := Circle × R

namespace CircleProduct

variable {R : Type*} [TopologicalSpace R]

instance : TopologicalSpace (CircleProduct R) := inferInstanceAs (TopologicalSpace (Circle × R))

instance [T2Space R] : T2Space (CircleProduct R) := inferInstanceAs (T2Space (Circle × R))

instance [CompactSpace R] : CompactSpace (CircleProduct R) :=
  inferInstanceAs (CompactSpace (Circle × R))

instance [Nonempty R] : Nonempty (CircleProduct R) := inferInstanceAs (Nonempty (Circle × R))

variable [ChartedSpace ℂ R]

/-- The vector space of the product. -/
def modelEquiv : (EuclideanSpace ℝ (Fin 1) × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The model of the product, with values in Euclidean space. -/
def model :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (ModelProd (EuclideanSpace ℝ (Fin 1)) ℂ) :=
  ((𝓡 1).prod 𝓘(ℝ, ℂ)).transContinuousLinearEquiv modelEquiv

instance : model.Boundaryless := ⟨by
  rw [model, ModelWithCorners.transContinuousLinearEquiv_range, ModelWithCorners.range_eq_univ,
    image_univ, modelEquiv.surjective.range_eq]⟩

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (CircleProduct R) :=
  vectorCharts model (Circle × R)

variable [IsManifold 𝓘(ℝ, ℂ) ∞ R]

instance : IsManifold model ∞ (Circle × R) :=
  inferInstanceAs (IsManifold (((𝓡 1).prod 𝓘(ℝ, ℂ)).transContinuousLinearEquiv _) ∞ (Circle × R))

instance : IsManifold (𝓡 3) ∞ (CircleProduct R) := isManifold_vectorCharts model (Circle × R)

variable (R) in
/-- The change of the charts. -/
def toProd : CircleProduct R ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × R) :=
  ((modelEquiv.toTransContinuousLinearEquiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × R)).trans
    (show (Circle × R) ≃ₘ^∞⟮model, 𝓡 3⟯ CircleProduct R from
      vectorChartsDiffeomorph model (Circle × R))).symm

theorem toProd_apply (y : CircleProduct R) : toProd R y = y := rfl

end CircleProduct

/-! ### Three copies -/

/-- Three copies of the product of the circle and a surface. -/
def EndSlices (R : Type*) : Type _ := Fin 3 × CircleProduct R

namespace EndSlices

variable {R : Type*}

/-- The number of the copy. -/
def index (y : EndSlices R) : Fin 3 := y.1

/-- The projection to the product. -/
def proj (y : EndSlices R) : Circle × R := y.2

variable [TopologicalSpace R]

instance : TopologicalSpace (EndSlices R) :=
  inferInstanceAs (TopologicalSpace (Fin 3 × CircleProduct R))

instance [T2Space R] : T2Space (EndSlices R) := inferInstanceAs (T2Space (Fin 3 × CircleProduct R))

instance [CompactSpace R] : CompactSpace (EndSlices R) :=
  inferInstanceAs (CompactSpace (Fin 3 × CircleProduct R))

instance [Nonempty R] : Nonempty (EndSlices R) :=
  inferInstanceAs (Nonempty (Fin 3 × CircleProduct R))

theorem continuous_index : Continuous (index : EndSlices R → Fin 3) := continuous_fst

theorem continuous_proj : Continuous (proj : EndSlices R → Circle × R) := continuous_snd

variable [ChartedSpace ℂ R]

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (EndSlices R) :=
  copiesChartedSpace (Fin 3) _ (CircleProduct R)

variable [IsManifold 𝓘(ℝ, ℂ) ∞ R]

instance : IsManifold (𝓡 3) ∞ (EndSlices R) :=
  isManifold_copies (ι := Fin 3) (M := CircleProduct R)

theorem isLocalDiffeomorph_proj :
    IsLocalDiffeomorph (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (proj : EndSlices R → Circle × R) := fun y =>
  let _ := copiesChartedSpace (Fin 3) (EuclideanSpace ℝ (Fin 3)) (CircleProduct R)
  (isLocalDiffeomorphAt_snd_copies (ι := Fin 3) (M := CircleProduct R) y).comp _ _
    ((CircleProduct.toProd R).isLocalDiffeomorph y.2)

end EndSlices

/-! ### The product of the plane without two points and a surface -/

/-- The product of the plane without two points and a surface, with charts in Euclidean space. -/
def PantsProduct (R : Type*) : Type _ := pants × R

namespace PantsProduct

variable {R : Type*}

/-- The two components. -/
def proj (w : PantsProduct R) : pants × R := w

variable [TopologicalSpace R]

instance : TopologicalSpace (PantsProduct R) := inferInstanceAs (TopologicalSpace (pants × R))

instance [T2Space R] : T2Space (PantsProduct R) := inferInstanceAs (T2Space (pants × R))

instance [CompactSpace R] : SigmaCompactSpace (PantsProduct R) :=
  have : LocallyCompactSpace pants := pants.isOpen.isLocallyClosed.locallyCompactSpace
  inferInstanceAs (SigmaCompactSpace (pants × R))

theorem continuous_proj : Continuous (proj : PantsProduct R → pants × R) := continuous_id

variable [ChartedSpace ℂ R]

/-- The vector space of the product. -/
def modelEquiv : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The model of the product, with values in Euclidean space. -/
def model : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) (ModelProd ℂ ℂ) :=
  (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)).transContinuousLinearEquiv modelEquiv

instance : model.Boundaryless := ⟨by
  rw [model, ModelWithCorners.transContinuousLinearEquiv_range, ModelWithCorners.range_eq_univ,
    image_univ, modelEquiv.surjective.range_eq]⟩

instance : ChartedSpace (EuclideanSpace ℝ (Fin 4)) (PantsProduct R) :=
  vectorCharts model (pants × R)

variable [IsManifold 𝓘(ℝ, ℂ) ∞ R]

instance : IsManifold model ∞ (pants × R) :=
  inferInstanceAs (IsManifold ((𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)).transContinuousLinearEquiv _) ∞ (pants × R))

instance : IsManifold (𝓡 4) ∞ (PantsProduct R) := isManifold_vectorCharts model (pants × R)

variable (R) in
/-- The change of the charts. -/
def toProd : PantsProduct R ≃ₘ^∞⟮𝓡 4, 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯ (pants × R) :=
  ((modelEquiv.toTransContinuousLinearEquiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (pants × R)).trans
    (show (pants × R) ≃ₘ^∞⟮model, 𝓡 4⟯ PantsProduct R from
      vectorChartsDiffeomorph model (pants × R))).symm

theorem contMDiff_proj :
    ContMDiff (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (proj : PantsProduct R → pants × R) :=
  (toProd R).contMDiff

theorem isLocalDiffeomorph_proj :
    IsLocalDiffeomorph (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (proj : PantsProduct R → pants × R) :=
  (toProd R).isLocalDiffeomorph

end PantsProduct

/-! ### The coordinates of all ends -/

section Tube

variable {R : Type*}

/-- The coordinates of the ends of the product. -/
def pantsTube (p : ℝ × EndSlices R) : PantsProduct R := productEnd p.2.index (p.1, p.2.proj)

theorem injOn_pantsTube : InjOn (pantsTube : ℝ × EndSlices R → PantsProduct R) {p | 0 < p.1} := by
  intro p hp q hq h
  obtain ⟨h1, h2⟩ := (pantsEnd_eq_iff (p := (p.1, p.2.proj.1)) (q := (q.1, q.2.proj.1)) hp hq).1
    (congrArg Prod.fst h)
  have h3 : p.2.proj = q.2.proj := Prod.ext (Prod.ext_iff.1 h2).2 (Prod.ext_iff.1 h).2
  exact Prod.ext (Prod.ext_iff.1 h2).1 (Prod.ext h1 h3)

theorem pantsTime_pantsTube {p : ℝ × EndSlices R} (hp : 0 < p.1) :
    pantsTime (pantsTube p).proj.1 = p.1 :=
  pantsTime_pantsEnd p.2.index (p := (p.1, p.2.proj.1)) hp

/-- The ends are the part of the product with positive time. -/
theorem exists_pantsTube_eq {w : PantsProduct R} (hw : 0 < pantsTime w.proj.1) :
    w ∈ (pantsTube : ℝ × EndSlices R → PantsProduct R) '' {p | 0 < p.1} := by
  obtain ⟨k, x, h⟩ := exists_pantsEnd_eq hw
  exact ⟨(pantsTime w.proj.1, (k, x, w.proj.2)), hw, Prod.ext h rfl⟩

variable [TopologicalSpace R]

theorem EndSlices.eventually_index_eq (y : EndSlices R) : ∀ᶠ y' in 𝓝 y, y'.index = y.index :=
  EndSlices.continuous_index.continuousAt.eventually (isOpen_discrete {y.index} |>.mem_nhds rfl)

theorem pantsTube_eventuallyEq (p : ℝ × EndSlices R) : PantsProduct.proj ∘ pantsTube =ᶠ[𝓝 p]
    productEnd p.2.index ∘ Prod.map id EndSlices.proj := by
  filter_upwards [continuous_snd.continuousAt.eventually p.2.eventually_index_eq] with q hq
  show productEnd q.2.index _ = _
  rw [hq]
  rfl

end Tube

section Frame

variable {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R] {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}

theorem norm_endDirection (k : Fin 3) (x : Circle) :
    (endDirection k x).re ^ 2 + (endDirection k x).im ^ 2 = 1 := by
  have h : ‖endDirection k x‖ = 1 := by
    fin_cases k
    exacts [(norm_neg _).trans ((RCLike.norm_conj _).trans x.norm_coe),
      (RCLike.norm_conj _).trans x.norm_coe, x.norm_coe]
  rw [← one_pow 2, ← h, Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- The rotation of the frame on the ends. -/
def endRotation (n : Fin 3 → R → ℝ) (y : EndSlices R) : Matrix (Fin 4) (Fin 4) ℝ :=
  normalRotation (endDirection y.index y.proj.1) fun i => n i y.proj.2

variable [IsManifold 𝓘(ℝ, ℂ) ∞ R]

theorem endRotation_mem (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (y : EndSlices R) :
    endRotation n y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  normalRotation_mem (norm_endDirection _ _) (hn.sum_mul_self y.proj.2)

theorem contMDiff_endDirection (k : Fin 3) : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (endDirection k) := by
  have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun x : Circle => conj (x : ℂ) :=
    Complex.conjCLE.contDiff.comp_contMDiff contMDiff_circle_coe
  fin_cases k
  exacts [contDiff_neg.comp_contMDiff h1, h1, contMDiff_circle_coe]

theorem EndSlices.contMDiff_proj :
    ContMDiff (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (EndSlices.proj : EndSlices R → Circle × R) :=
  EndSlices.isLocalDiffeomorph_proj.contMDiff

theorem contMDiffAt_pantsTube {p : ℝ × EndSlices R} (hp : 0 < p.1) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ pantsTube p :=
  (PantsProduct.toProd R).symm.contMDiff.contMDiffAt.comp p
    (((contMDiffAt_productEnd p.2.index (p := Prod.map id EndSlices.proj p) hp).comp p
      (contMDiff_id.prodMap EndSlices.contMDiff_proj p)).congr_of_eventuallyEq
        (pantsTube_eventuallyEq p))

theorem contMDiff_endRotation (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (i j : Fin 4) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y : EndSlices R => endRotation n y i j := by
  have h1 : ∀ k, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ fun y : Circle × R =>
      normalRotation (endDirection k y.1) (fun i => n i y.2) i j := fun k => by
    have h2 := (contMDiff_endDirection k).comp (contMDiff_fst (I := 𝓡 1) (J := 𝓘(ℝ, ℂ)) (N := R))
    have h3 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ fun y : Circle × R => (endDirection k y.1).re :=
      Complex.reCLM.contDiff.comp_contMDiff h2
    have h4 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ fun y : Circle × R => (endDirection k y.1).im :=
      Complex.imCLM.contDiff.comp_contMDiff h2
    have h5 : ∀ i, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ fun y : Circle × R => n i y.2 := fun i =>
      (hn.contMDiff_normal i).comp contMDiff_snd
    refine Fin.cases (Fin.cases h3 (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
    · simp only [normalRotation_zero_succ]
      exact h4.smul (h5 j)
    · simp only [normalRotation_succ_zero]
      exact (h4.smul (h5 i)).neg
    · simp only [normalRotation_succ_succ]
      exact contMDiff_const.add (((h3.sub contMDiff_const).smul (h5 i)).smul (h5 j))
  intro y
  refine ((h1 y.index).comp EndSlices.contMDiff_proj y).congr_of_eventuallyEq ?_
  filter_upwards [y.eventually_index_eq] with y' hy'
  show normalRotation (endDirection y'.index _) _ i j = _
  rw [hy']
  rfl

/-- The frame of the slices of the ends. -/
def endSlicesFrame (n : Fin 3 → R → ℝ) (u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r) (i : Fin 3)
    (y : EndSlices R) : TangentSpace (𝓡 3) y :=
  VectorField.mpullback (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) EndSlices.proj (circleSliceFrame n u i) y

theorem isLocalFrameOn_endSlicesFrame (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (endSlicesFrame n u) univ :=
  isLocalFrameOn_mpullback EndSlices.isLocalDiffeomorph_proj (isLocalFrameOn_circleSliceFrame hn)

/-- The frame of the product. -/
def pantsProductFrame (n : Fin 3 → R → ℝ) (u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r)
    (i : Fin 4) (w : PantsProduct R) : TangentSpace (𝓡 4) w :=
  VectorField.mpullback (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) PantsProduct.proj
    (stableFrame pantsFrame n u i) w

theorem isLocalFrameOn_pantsProductFrame (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) :
    IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ (pantsProductFrame n u) univ :=
  isLocalFrameOn_mpullback PantsProduct.isLocalDiffeomorph_proj
    (isLocalFrameOn_stableFrame isLocalFrameOn_pantsFrame hn)

theorem mfderiv_proj_pantsProductFrame (i : Fin 4) (w : PantsProduct R) :
    mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) PantsProduct.proj w (pantsProductFrame n u i w) =
      stableFrame pantsFrame n u i w.proj :=
  mfderiv_mpullback PantsProduct.isLocalDiffeomorph_proj _ _

/-- The frame in the coordinates of the ends, in the product. -/
theorem mfderiv_proj_pantsTube (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) {p : ℝ × EndSlices R}
    (hp : 0 < p.1) (i : Fin 4) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (PantsProduct.proj ∘ pantsTube) p
        (cylinderFrame (endSlicesFrame n u) i p) =
      ∑ j, endRotation n p.2 i j • stableFrame pantsFrame n u j (pantsTube p).proj := by
  have h1 := ((contMDiffAt_productEnd (J := 𝓘(ℝ, ℂ)) p.2.index (p := Prod.map id EndSlices.proj p)
    hp).mdifferentiableAt (by simp)).hasMFDerivAt.comp p ((hasMFDerivAt_id p.1).prodMap
      (EndSlices.contMDiff_proj p.2 |>.mdifferentiableAt (by simp)).hasMFDerivAt)
  rw [(pantsTube_eventuallyEq p).mfderiv_eq, h1.mfderiv]
  refine Eq.trans ?_ (mfderiv_productEnd hn p.2.index (p := Prod.map id EndSlices.proj p) hp i)
  refine congrArg (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
    (productEnd p.2.index) (Prod.map id EndSlices.proj p)) ?_
  have h2 : ∀ s : ℝ, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id p.1 : ℝ →L[ℝ] ℝ) s = s := fun s => by
    rw [mfderiv_id]
    rfl
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Prod.ext (h2 1) (map_zero (mfderiv (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) EndSlices.proj p.2))
  · exact Prod.ext (h2 0) (mfderiv_mpullback EndSlices.isLocalDiffeomorph_proj _ _)

/-- **The frame in the coordinates of the ends.** -/
theorem mfderiv_pantsTube (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) {p : ℝ × EndSlices R} (hp : 0 < p.1)
    (i : Fin 4) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) pantsTube p (cylinderFrame (endSlicesFrame n u) i p) =
      ∑ j, endRotation n p.2 i j • pantsProductFrame n u j (pantsTube p) := by
  refine ((PantsProduct.isLocalDiffeomorph_proj _).mfderivToContinuousLinearEquiv
    (by simp)).injective ?_
  refine (mfderiv_comp_apply p (PantsProduct.contMDiff_proj.mdifferentiableAt (by simp))
    ((contMDiffAt_pantsTube hp).mdifferentiableAt (by simp)) _).symm.trans
      ((mfderiv_proj_pantsTube hn hp i).trans ?_)
  refine Eq.trans ?_ (map_sum (mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) PantsProduct.proj
    (pantsTube p)) _ _).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, mfderiv_proj_pantsProductFrame]

end Frame

end FurtherProofs.PropertyP
