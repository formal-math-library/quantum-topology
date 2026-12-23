/-
The self-dual two-form of all changes near the walls.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.IdentifiedForm
import Canon.Lemmas.FurtherProofs.SingularCube.DataForm
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialSlices
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialSystem

/-!
# The two-form of all changes near the walls

The almost complex structures of the data of a cube of resolutions are products with a self-dual
two-form on the orbifold of all changes.  Near the link of a resolution this two-form does not
depend on the time: it is that of the vector field of the resolution.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.exists_unitForm`: the one-form of
  the vector field has complex structures.
* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.exists_wallForm`: **the two-form
  near the walls**.
-/

open Set Manifold Metric SingularInstanton
open scoped Manifold ContDiff Matrix MatrixOrder Topology Quaternion

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace
open InstantonKnot (cylinderTurn fieldForm productMatrix)

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private local instance : IsManifold (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  inferInstance

/-- The first column of the product with a two-form. -/
private theorem productMatrix_succ_zero (w : PiLp 2 fun _ : Fin 3 => ℝ) (i : Fin 3) :
    productMatrix (fieldForm w) i.succ 0 = w i := by
  simp [productMatrix, InstantonKnot.symbolMatrix, fieldForm, Matrix.one_apply]

/-- The first column of the almost complex structure of a vector field, as a two-form. -/
private theorem transpose_succ_zero {G R : Matrix (Fin 3) (Fin 3) ℝ} {J : Matrix (Fin 4) (Fin 4) ℝ}
    {w : Fin 3 → ℝ} (hJ : ∀ k : Fin 3, J 0 k.succ = -∑ d, G k d * w d) (i : Fin 3) :
    (cylinderTurn R * (productGram G * J) * (cylinderTurn R)ᵀ)ᵀ i.succ 0 =
      -∑ a, R i a * ∑ d, G a d * w d := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ (n := 3), productGram, hJ, mul_comm]

variable {P : Diagram.PD} {o : P.Orientation}

namespace SaddleCube.Realization.HasMetrics

variable {Z : SaddleCube P.numCrossings} {R : Z.Realization 5} {X : ResolutionCubeData P o}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The points near the link of a vertex which are not regular. -/
private theorem apply_of_notMem_regular {s : Fin P.numCrossings → Fin 6}
    {y : (R.slice (pictures s)).Space} {t : ℝ} (ht : (t, R.homeo _ y) ∈ stillRegion Z.ball s)
    (hy : (lift y : Cover (𝓡 3) (R.slice (pictures s)).Space) ∉ regular) {α : Type*}
    {f : ℝ × S3 → α} {a : α} (h₀ : ∀ x : ConeManifold (R.equations.surface Z.isSaddleCube 5),
      (lift x : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) _) ∉ regular → f x = a) :
    f (t, R.homeo _ y) = a :=
  h₀ _ fun h1 => hy ((R.isStill s).toIsIdentification.isPositive.lift_mem_regular_iff (x := (t, y))
    ⟨trivial, ht⟩ |>.1 h1).2

variable (h : R.HasMetrics X Ψ χ)
include h

/-- The slice of a vertex is the three-sphere with cone points along its link. -/
private theorem exists_coneSphere (v : P.Crossing → Fin 2) {s : P.Crossing → Fin 3}
    (hs : s = raise _ v) : ∃ (ζ : SimpleFunction) (j : (R.slice s).Space ≃ₜ ConeSphere ζ),
      IsDefiningFunction (X.ball v).arcLink ζ.toFun ∧
      (∀ x, (j x).1 = toQuaternion (χ v (R.homeo s x))) ∧
      ∀ x, ∃ e, OrbifoldSpace.IsLift (I := 𝓡 3) (I' := 𝓡 3) j.toOpenPartialHomeomorph x e := by
  subst hs
  obtain ⟨-, -, hG, -, -, hA, -⟩ := (X.aux v).isAdmissible
  obtain ⟨ζ, hζ, g, hg⟩ := hG.exists_coneMetric
  obtain ⟨T, F, hF⟩ := DoubleCover.exists_isSphere (hζ := hζ) g (hg ▸ hG) hA
  rw [hg] at hF
  refine ⟨hζ.simpleFunction, ((R.homeo (raise _ v)).trans (χ v).toHomeomorph).trans
    (toConeSphere _), hζ, fun _ => rfl, fun x => ?_⟩
  obtain ⟨e, he, -⟩ := h.isIsometry_slice v (ζ := hζ.simpleFunction) hζ hg hF x trivial
  exact ⟨e, he⟩

/-- Near the link of a vertex the two-form does not depend on the time. -/
private theorem productMatrix_form {Ω : ℝ × S3 → PiLp 2 fun _ : Fin 3 => ℝ}
    (hΩ : R.IsDataForm X Ψ Ω) (v : P.Crossing → Fin 2)
    {y : Cover (𝓡 3) (R.vertex (raise _ v)).Space} (hy : y ∈ regular) {t : ℝ}
    (ht : (t, R.homeo _ (proj y)) ∈ stillRegion Z.ball (embed (raise _ v))) :
    let A := cylinderTurn ((R.vertex (raise _ v)).frame.cover.derivMatrix sphereFrame
      (χ v ∘ R.homeo _ ∘ proj) y)
    let q := toQuaternion (χ v (R.homeo _ (proj y)))
    (∀ i θ, q ≠ toQuaternion ((X.ball v).arcLink.link i θ)) ∧
    productMatrix (fieldForm (Ω (t, R.homeo _ (proj y)))) =
      (A * (productGram ((X.aux v).metric q) * (X.complex v v le_rfl).toFun 0 q) * Aᵀ)ᵀ := by
  intro A q
  have hq : ‖q‖ = 1 := norm_toQuaternion_coe _
  have h3 : ¬ ∃ i θ, q = toQuaternion ((X.ball v).arcLink.link i θ) := fun h4 => by
    obtain ⟨ζ, j, hζ, hjv, hj⟩ := h.exists_coneSphere v (pictures_embed (raise _ v))
    obtain ⟨e, he⟩ := hj (proj y)
    have h5 := DoubleCover.mem_regular_iff.1
      ((he.mem_regular_iff he.lift_mem_source).2 (lift_mem_regular_iff.2 hy))
    have h6 : (e (lift (proj y))).point = q :=
      (congrArg Subtype.val ((he.proj_apply he.lift_mem_source).trans
        (congrArg j (proj_lift _)))).trans (hjv (proj y))
    refine h5 ((pow_eq_zero_iff two_ne_zero).1 ((e (lift (proj y))).root_sq.trans ?_))
    rw [h6]
    exact (hζ.2.1 _ hq).2 h4
  have h4 (i : P.Crossing) (hi : q ∈ pieceBall X i) : (v i = 1 → t ≤ eventTime i (0 : Fin 5)) ∧
      (v i = 0 → eventTime i (0 : Fin 5) + 1 ≤ t) := by
    have h5 := ht i ((h.toIsDataMap.apply_mem_iff v _ i).1 (image_mono ball_subset_closedBall
      (h.isCubeOfData.mem_ball hi))) 0
    exact ⟨fun h6 => (h5.2 (Fin.le_def.2 (Fin.le_def.1 h6.ge))).le,
      fun h6 => (h5.1 (Fin.le_def.2 (Fin.le_def.1 h6.le))).le⟩
  obtain ⟨ε, hε, hX⟩ := exists_isProduct_data X
  have h5 := (hX (fun i => eventTime i (0 : Fin 5)) v t q fun i hi =>
    ⟨fun hv => by linarith [(h4 i hi).1 hv], fun hv => by linarith [(h4 i hi).2 hv]⟩).2 hq h3
  have h6 := dataComplex_eq h4 hq fun i θ e => h3 ⟨i, θ, e⟩
  have h7 := hΩ.of_isIdentification
    (fun y _ => (Ψ.contMDiff.comp ConeManifold.contMDiff_proj).mdifferentiable (by simp) y)
    (R.isStill (embed (raise _ v))).toIsIdentification
    (r' := Prod.map id (χ v ∘ R.homeo (pictures (embed (raise _ v)))))
    fun z hz => h.apply_of_mem_stillRegion v hz.2
  have h8 := h7 (t, y) ⟨trivial, hy⟩ ⟨⟨trivial, ht⟩, fun i hi j hj =>
    (ht i hi j).1 (Fin.le_def.2 ((Nat.lt_succ_iff.1 (v i).2).trans hj)), fun h9 =>
      h3 ((mem_dataSurface_iff h4).1 ((congrArg (fun p : ℝ × S3 => (p.1, toQuaternion p.2) ∈
        dataSurface X fun i => eventTime i (0 : Fin 5)) (h.apply_of_mem_stillRegion v ht)).mp h9))⟩
  have h9 : MDifferentiableAt (𝓡 3) (𝓡 3) (χ v ∘ R.homeo (pictures (embed (raise _ v))) ∘ proj)
      y := by
    set s := pictures (embed (raise P.numCrossings v))
    obtain ⟨g, hyg, -, hg, -, h10⟩ := (R.isLocalDiffeomorphAt s (proj y)).exists_lift
      (w := (lift (R.homeo s (proj y) : ConeManifold (R.equations.cone s)) :
        Cover (𝓡 3) (ConeManifold (R.equations.cone s)))) (proj_lift _)
    refine MDifferentiableAt.comp (f := R.homeo s ∘ proj) y
      ((χ v).contMDiff.mdifferentiable (by simp) _) ?_
    refine (((ConeManifold.contMDiff_proj _).comp y
      (hg.contMDiffAt (g.open_source.mem_nhds hyg))).congr_of_eventuallyEq ?_).mdifferentiableAt
        (by simp)
    filter_upwards [g.open_source.mem_nhds hyg] with z hz using (h10 z hz).1.symm
  have h10 := InstantonKnot.MetricFrame.derivMatrix_prodMap
    (R.vertex (raise _ v)).frame.cover sphereFrame (p := (t, y)) h9
  exact ⟨fun i θ e => h3 ⟨i, θ, e⟩,
    h8.trans (congrArg₂ (fun D B => (D * B * Dᵀ)ᵀ) h10 (congrArg₂ (· * ·) h5 h6))⟩

variable {w : Set S3} {f₀ : R.ground.Space → ℍ[ℝ]} {v : P.Crossing → Fin 2}
  {S : VertexSlice X (R.vertex (raise _ v)) v} {g₀ : (R.vertex (raise _ v)).Space → ℍ[ℝ]}
  (hS : S.IsLiftedBy w f₀ (R.homeo _) (χ v) g₀)

include hS

/-- **The one-form of the official vector field** has complex structures of the forms over the
cylinder. -/
theorem exists_unitForm {a : (R.vertex (raise _ v)).Space → PiLp 2 fun _ : Fin 3 => ℝ}
    (h1 : ∀ x, ‖a x‖ = 1) (ha : ∀ x, S.point x ∈ (X.ball v).arcLink.complement →
      a x = -readField (X.aux v).metric S.matrix S.point
        (unitField (X.aux v).metric (X.field v).toFun) x) :
    ∃ u : (R.vertex (raise _ v)).datum.UnitForm, u.toFun = a := by
  obtain ⟨ζ, j, hζ, hjv, hj⟩ := h.exists_coneSphere v (pictures_embed (raise _ v))
  have h2 : S.point = fun x => (j x).1 := funext fun x => (hS.point_eq x).trans (hjv x).symm
  have h3 := S.isCarriedFrom.isSphere
  rw [h2] at h3 ha
  have := S.compactSpace
  obtain ⟨-, C, hC⟩ := exists_isRoughForm_readField hζ hj h3 (X.field v)
  exact SliceDatum.exists_unitForm h3.isThin (hC.neg.congr h3.isClosed fun x hx =>
    ha x (not_not.1 hx)) h1

variable {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {s : Fin P.numCrossings → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {hs : Z.AreSteps s} {G : R.frame.Stretch}
  {r : ℝ} {K : ∀ v : lastLinks P.numCrossings 5,
    Wall ((R.bundle.stretch G).remodel c₀) (R.slice (pictures v.1)).datum r} (hr : 0 < r)
  (hKm : ∀ v (p : ℝ × (R.slice (pictures v.1)).Space), (K v).map p =
    ((R.withSteps hs).graph v.1 (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))
include hr hKm

/-- **Near the walls the two-form of all changes is that of the official vector fields.** -/
theorem exists_wallForm {Ω : ℝ × S3 → PiLp 2 fun _ : Fin 3 => ℝ} (hΩ : R.IsDataForm X Ψ Ω)
    (h1 : ∀ x, ‖Ω x‖ = 1) {w₀ : PiLp 2 fun _ : Fin 3 => ℝ}
    (h₀ : ∀ x : ConeManifold (R.equations.surface Z.isSaddleCube 5),
      (lift x : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) _) ∉ regular → Ω x = w₀) :
    ∃ a : (R.vertex (raise _ v)).Space → PiLp 2 fun _ : Fin 3 => ℝ, (∀ x, ‖a x‖ = 1) ∧
      (∀ z ∈ (K (lastLink v)).map.source, Ω ((K (lastLink v)).map z) = a z.2) ∧
        ∀ x, S.point x ∈ (X.ball v).arcLink.complement →
          a x = -readField (X.aux v).metric S.matrix S.point
            (unitField (X.aux v).metric (X.field v).toFun) x := by
  have h2 {z : ℝ × (R.vertex (raise _ v)).Space} (hz : z ∈ (K (lastLink v)).map.source) :
      ∃ t, (t, R.homeo _ z.2) ∈ stillRegion Z.ball (embed (raise _ v)) ∧
        ((K (lastLink v)).map z : ℝ × S3) = (t, R.homeo _ z.2) := by
    have h3 := ((K (lastLink v)).source_eq.le hz).1
    have h4 : |1 / (4 * (r + 4)) * z.1| ≤ 3 := by
      rw [abs_mul, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ (by positivity)]
      linarith [abs_lt.2 h3]
    exact ⟨_, (R.withSteps hs).mem_stillRegion _ _
      ((congrArg abs (add_sub_cancel_left _ _)).trans_le h4), hKm (lastLink v) z⟩
  have h3 (y : (R.vertex (raise _ v)).Space) : (0, y) ∈ (K (lastLink v)).map.source :=
    (K (lastLink v)).source_eq.ge ⟨⟨by linarith, by linarith⟩, trivial⟩
  have key {t₀ : ℝ} {y : (R.vertex (raise _ v)).Space}
      (hz : (t₀, y) ∈ (K (lastLink v)).map.source) :
      Ω ((K (lastLink v)).map (t₀, y)) = Ω ((K (lastLink v)).map (0, y)) := by
    obtain ⟨t, ht, e1⟩ := h2 hz
    obtain ⟨t', ht', e2⟩ := h2 (h3 y)
    refine (congrArg Ω e1).trans (Eq.trans ?_ (congrArg Ω e2).symm)
    by_cases hr : (lift y : Cover (𝓡 3) (R.vertex (raise _ v)).Space) ∈ regular
    · obtain ⟨y, rfl⟩ : ∃ x : Cover (𝓡 3) (R.vertex (raise _ v)).Space, proj x = y :=
        ⟨_, proj_lift y⟩
      have hy := lift_mem_regular_iff.1 hr
      ext i
      rw [← productMatrix_succ_zero, ← productMatrix_succ_zero,
        (h.productMatrix_form hΩ v hy ht).2, (h.productMatrix_form hΩ v hy ht').2]
    · exact (apply_of_notMem_regular ht hr h₀).trans (apply_of_notMem_regular ht' hr h₀).symm
  refine ⟨fun y => Ω ((K (lastLink v)).map (0, y)), fun y => h1 _, fun z hz => key hz,
    fun y hy => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ x : Cover (𝓡 3) (R.vertex (raise _ v)).Space, proj x = y :=
    ⟨_, proj_lift y⟩
  obtain ⟨t, ht, e1⟩ := h2 (h3 (proj y))
  refine (congrArg Ω e1).trans ?_
  have hr := S.mem_regular y hy
  obtain ⟨h4, h5⟩ := h.productMatrix_form hΩ v hr ht
  have h6 {s} (e : s = raise P.numCrossings v) : (R.slice s).frame.IsGivenOver sphereFrame
      (fun y => CFC.sqrt ((X.aux v).metric (toQuaternion y))⁻¹) (χ v ∘ R.homeo s)
        {x | toQuaternion (χ v (R.homeo s x)) ∈ (X.ball v).arcLink.complement} :=
    e ▸ h.isGivenOver_slice v
  have h7 := h6 (pictures_embed (raise _ v)) y hr
    ((congrArg (· ∈ (X.ball v).arcLink.complement) (hS.point_eq _)).mp hy)
  have h8 (k : Fin 3) : (X.complex v v le_rfl).toFun 0 (toQuaternion (χ v (R.homeo _ (proj y)))) 0
      k.succ = -∑ d, (X.aux v).metric (toQuaternion (χ v (R.homeo _ (proj y)))) k d *
        unitField (X.aux v).metric (X.field v).toFun d
          (toQuaternion (χ v (R.homeo _ (proj y)))) := by
    have h9 := congrArg QuaternionAlgebra.re (((X.complex_isOrthogonal v v le_rfl).ends.1 0 le_rfl _
      (norm_toQuaternion_coe _) h4 (fun _ => 1, 0)).2 k)
    simp [applyMatrix, complexStructure, starTwo] at h9
    linarith
  ext i
  refine (productMatrix_succ_zero _ i).symm.trans ((congrFun (congrFun h5 i.succ) 0).trans
    ((congrArg (fun D => (cylinderTurn D * _ * (cylinderTurn D)ᵀ)ᵀ i.succ 0) h7).trans
      ((transpose_succ_zero h8 i).trans ?_)))
  simp [readField, hS.matrix_eq, hS.point_eq]

end SaddleCube.Realization.HasMetrics

end FurtherProofs.SingularCube
