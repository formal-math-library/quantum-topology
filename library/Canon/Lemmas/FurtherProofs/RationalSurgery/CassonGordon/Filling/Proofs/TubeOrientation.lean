/-
The zero surface of a tubed section is oriented by the orientation of the manifold.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Bridge.Proofs.Spin.FillingCopy
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Signature.SectionBasic
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.OrientationToManifold
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.FibreOrientation
import Canon.Lemmas.Surface.TorusOrientation
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# The orientation of the zero surface

The tube of a section, in the coordinates angle, logarithmic radius and point of the surface, is
an open embedding of `(Circle × ℝ) × F`.  When `F` is a smooth surface the orientation of the
manifold read there is the product of the counterclockwise circle, the line and one orientation of
`F`, and the group keeps the latter.

## Main definitions and results

* `AlgebraicTopology.TubedSection.tubeCoords`: the coordinates.
* `AlgebraicTopology.TubedSection.exists_orientation_surface`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology.TubedSection

open _root_.AlgebraicTopology
open FurtherProofs.RationalSurgery

/-- The line as the radii between `0` and `1`, increasing. -/
def radiusHomeomorph : ℝ ≃ₜ Ioo (0 : ℝ) 1 :=
  (StrictMono.orderIsoOfSurjective (fun t => (⟨Real.sigmoid t,
      Real.range_sigmoid.le ⟨t, rfl⟩⟩ : Ioo (0 : ℝ) 1))
    (fun _ _ h => Real.sigmoid_strictMono h) fun r => by
      obtain ⟨t, ht⟩ := Real.range_sigmoid.ge r.2
      exact ⟨t, Subtype.ext ht⟩).toHomeomorph

/-- The radius grows with the coordinate. -/
theorem radiusHomeomorph_le_iff (s t : ℝ) :
    radiusHomeomorph s ≤ radiusHomeomorph t ↔ s ≤ t :=
  Real.sigmoid_le_iff

variable {G : Type} [CommGroup G] {χ : G →* Circle} {M : Type} [TopologicalSpace M]
  [MulAction G M] {F : Type} [TopologicalSpace F] [MulAction G F] (S : TubedSection χ M F)

/-- The polar coordinates are an open embedding. -/
theorem isOpenEmbedding_polar : IsOpenEmbedding S.polar := by
  let P : {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1} ≃ₜ Ioo (0 : ℝ) 1 × Circle :=
    { toFun := fun z => (⟨‖z.1‖, norm_pos_iff.2 z.2.1, z.2.2⟩,
        ⟨z.1 / (‖z.1‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
          rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 z.2.1)])⟩)
      invFun := fun q => ⟨((q.1 : ℝ) : ℂ) * (q.2 : ℂ), polar_ne_zero q.1 q.2,
        mem_ball_zero_iff.1 (polar_mem_ball q.1 q.2)⟩
      left_inv := fun z => Subtype.ext (mul_div_cancel₀ _
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2.1)))
      right_inv := fun q => by
        have h : ‖((q.1 : ℝ) : ℂ) * (q.2 : ℂ)‖ = q.1 := by
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_of_nonneg q.1.2.1.le]
        refine Prod.ext (Subtype.ext h) (Subtype.ext ?_)
        show ((q.1 : ℝ) : ℂ) * (q.2 : ℂ) / ((‖((q.1 : ℝ) : ℂ) * (q.2 : ℂ)‖ : ℝ) : ℂ) = _
        rw [h, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 q.1.2.1.ne')]
      continuous_toFun := (continuous_subtype_val.norm.subtype_mk _).prodMk
        ((continuous_subtype_val.div₀ (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
          fun z => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2.1)).subtype_mk _)
      continuous_invFun := ((Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  have h : (S.polar : F × Ioo (0 : ℝ) 1 × Circle → S.Punctured) =
      S.puncturedTube ∘ ((Homeomorph.refl F).prodCongr P.symm) := rfl
  rw [h]
  exact S.isOpenEmbedding_puncturedTube.comp
    ((Homeomorph.refl F).prodCongr P.symm).isOpenEmbedding

/-- The reordering of angle, radius and point. -/
def tubeOrder : (Circle × ℝ) × F ≃ₜ F × Ioo (0 : ℝ) 1 × Circle :=
  (Homeomorph.prodComm _ _).trans ((Homeomorph.refl F).prodCongr
    ((Homeomorph.prodComm _ _).trans (radiusHomeomorph.prodCongr (Homeomorph.refl Circle))))

/-- The tube off its core in the coordinates angle, logarithmic radius and point. -/
def tubeCoords : C((Circle × ℝ) × F, S.Punctured) :=
  S.polar.comp ⟨tubeOrder (F := F), (tubeOrder (F := F)).continuous⟩

/-- These coordinates are an open embedding. -/
theorem isOpenEmbedding_tubeCoords : IsOpenEmbedding S.tubeCoords :=
  S.isOpenEmbedding_polar.comp (tubeOrder (F := F)).isOpenEmbedding

/-- The action in these coordinates. -/
theorem smul_tubeCoords (g : G) (θ : Circle) (t : ℝ) (x : F) :
    g • (S.tubeCoords ((θ, t), x) : M) = S.tubeCoords ((χ g * θ, t), g • x) := by
  refine S.tube_smul g x _ _ ?_
  show ((radiusHomeomorph t : ℝ) : ℂ) * ((χ g * θ : Circle) : ℂ) =
    (χ g : ℂ) * (((radiusHomeomorph t : ℝ) : ℂ) * (θ : ℂ))
  rw [Circle.coe_mul]
  ring

variable [T2Space M] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- **The orientation of the zero surface.** -/
theorem exists_orientation_surface [ContinuousConstSMul G M]
    {O : singularChain M 4 → M → Prop} (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : M ≃ₜ M) : C(M, M)) O O)
    (hsm : ∀ g : G, ContMDiff (𝓡 2) (𝓡 2) ∞ (g • · : F → F)) :
    ∃ oF : Manifold.Orientation (𝓡 2) F, (∀ g : G, oF.Preserves oF (g • · : F → F)) ∧
      ∀ z y, pullbackOrientation (S.incl.comp S.tubeCoords) O z y ↔
        Manifold.IsLocalCycleAt
          ((Surface.circleOrientation.prod Manifold.lineOrientation).prod oF) z y := by
  let p : C((Circle × ℝ) × F, M) := S.incl.comp S.tubeCoords
  have hp : IsOpenEmbedding p :=
    ((isOpen_ne_fun S.fn.continuous continuous_const).isOpenEmbedding_subtypeVal).comp
      S.isOpenEmbedding_tubeCoords
  have hO' := hO.pullback hp.isLocalHomeomorph
  have hn : Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × ℝ) × EuclideanSpace ℝ (Fin 2)) = 4 := by
    simp
  have : LocallyConnectedSpace (ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) ℝ)
      (EuclideanSpace ℝ (Fin 2))) := inferInstanceAs
    (LocallyConnectedSpace ((EuclideanSpace ℝ (Fin 1) × ℝ) × EuclideanSpace ℝ (Fin 2)))
  have : LocallyConnectedSpace ((Circle × ℝ) × F) :=
    ChartedSpace.locallyConnectedSpace (ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) ℝ)
      (EuclideanSpace ℝ (Fin 2))) _
  obtain ⟨o, ho⟩ := Manifold.exists_orientation_isLocalCycleAt_iff
    (I := ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod (𝓡 2)) hn (by norm_num) hO'
  set oS := Surface.circleOrientation.prod Manifold.lineOrientation with hoS
  obtain ⟨oF, hoF⟩ := Manifold.exists_orientation_slice (⊤ : TopologicalSpace.Opens _)
    (o.restrictOpens ⊤) (((1 : Circle), (0 : ℝ)) : Circle × ℝ) (fun _ => trivial)
    (oS.toFun ((1 : Circle), (0 : ℝ)))
  -- the orientation is this product everywhere
  have heq : o = oS.prod oF := by
    refine Manifold.Orientation.ext fun q => ?_
    obtain ⟨s, x⟩ := q
    let A : Set (Circle × ℝ) := {s | o.toFun (s, x) = (oS.prod oF).toFun (s, x)}
    have hA : IsClopen A := by
      have hc : Continuous fun s : Circle × ℝ => (s, x) := continuous_id.prodMk continuous_const
      refine ⟨isOpen_compl_iff.1 ?_, (Manifold.Orientation.isOpen_setOf_eq o (oS.prod oF)).preimage
        hc⟩
      convert (Manifold.Orientation.isOpen_setOf_eq_neg o (oS.prod oF)).preimage hc using 1
      ext s
      refine ⟨fun h => (Manifold.Orientation.toFun_eq_or_eq_neg o _ _).resolve_left h,
        fun h h' => Module.Ray.ne_neg_self _ (h'.symm.trans h)⟩
    have h1 : ((1 : Circle), (0 : ℝ)) ∈ A := hoF x
    exact ((isClopen_iff.1 hA).resolve_left (nonempty_iff_ne_empty.1 ⟨_, h1⟩)).ge (mem_univ s)
  refine ⟨oF, fun g => ?_, fun z y => heq ▸ ho z y⟩
  refine Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun x => ?_
  let gF : F → F := (g • ·)
  let T : C((Circle × ℝ) × F, (Circle × ℝ) × F) :=
    ⟨Prod.map (Prod.map (χ g * ·) id) gF,
      ((continuous_const_mul _).prodMap continuous_id).prodMap (hsm g).continuous⟩
  let Φ : F ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F :=
    { toEquiv := MulAction.toPerm g
      contMDiff_toFun := hsm g
      contMDiff_invFun := hsm g⁻¹ }
  have hT : MapsOrientation (n := 4) T (fun z y => Manifold.IsLocalCycleAt (oS.prod oF) z y)
      fun z y => Manifold.IsLocalCycleAt (oS.prod oF) z y := by
    intro z y hz
    rw [← heq] at hz ⊢
    refine (ho _ _).1 (pullbackOrientation_of_push hp.injective ?_)
    have h1 := hg g _ _ (mapsOrientation_pullbackOrientation_self hO hp.injective _ _
      ((ho z y).2 hz))
    have hcomm : p.comp T = ((Homeomorph.smul g : M ≃ₜ M) : C(M, M)).comp p :=
      ContinuousMap.ext fun q => (S.smul_tubeCoords g q.1.1 q.1.2 q.2).symm
    rw [← singularChainPush_comp, ← hcomm, singularChainPush_comp] at h1
    have h2 : ((Homeomorph.smul g : M ≃ₜ M) : C(M, M)) (p y) = p (T y) :=
      (DFunLike.congr_fun hcomm y).symm
    rwa [h2] at h1
  let rot : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    { toEquiv := Equiv.mulLeft (χ g)
      contMDiff_toFun := contMDiff_mul_left
      contMDiff_invFun := contMDiff_mul_left }
  have hTdiffeo : IsLocalDiffeomorph (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod (𝓡 2))
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod (𝓡 2)) ∞ T :=
    ((rot.isLocalDiffeomorph.prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph).prodMap Φ.isLocalDiffeomorph)
  let y : (Circle × ℝ) × F := ((1, 0), x)
  have hpres := Manifold.Orientation.preservesAt_of_mapsOrientation hn (by norm_num) T
    (((Equiv.mulLeft (χ g)).injective.prodMap injective_id).prodMap (MulAction.injective g))
    ((hTdiffeo y).mdifferentiableAt (by simp)) ((hTdiffeo y).bijective_mfderiv (by simp)) hT
  have hrot : oS.PreservesAt oS (Prod.map (χ g * ·) id) y.1 :=
    Manifold.Orientation.PreservesAt.prodMap
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1
        (Surface.preserves_circleOrientation_mul_left (χ g)) _)
      (Manifold.Orientation.preservesAt_id _ _)
      ((contMDiff_mul_left (n := ∞)).mdifferentiableAt (by simp)) mdifferentiableAt_id
  rcases Manifold.Orientation.preservesAt_or_neg oF oF
    ((Φ.isLocalDiffeomorph x).bijective_mfderiv (by simp)) with h | h
  · exact h
  · have h' : (oS.prod oF).PreservesAt (oS.prod (-oF)) T y :=
      Manifold.Orientation.PreservesAt.prodMap hrot h
        ((((contMDiff_mul_left (n := ∞)).prodMap contMDiff_id)).mdifferentiableAt (by simp))
        ((hsm g).mdifferentiableAt (by simp))
    rw [Manifold.Orientation.prod_neg] at h'
    exact absurd h' hpres.not_neg

end FurtherProofs.RationalSurgery.AlgebraicTopology.TubedSection
