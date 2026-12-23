import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Sections
import Canon.Lemmas.HigherFusion.Ribbon.Framings.FaceDiagrams
import Canon.Lemmas.HigherFusion.Ribbon.Framings.InjectiveFrames
import Canon.Lemmas.HigherFusion.Ribbon.Framings.StraightFrames
import Canon.Lemmas.HigherFusion.Ribbon.Framings.TangentMatrices
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Unfolded

/-!
# The diagram of the unzips of a solidly framed constructible bundle

Frames of the manifolds in the unzips of a constructible bundle embed their tangent spaces into
`ℝ³`.  In terms of such frames a solid framing and the derivatives of the link maps are matrices,
and the unzips are a diagram of spaces with faces.  Frames that unfold the solid framing give
matrices whose determinants are not negative.

## Main definitions

* `HigherFusion.WalledBundle.SolidFraming.IsUnfolding F ψ`: the frames `ψ` unfold `F`.
* `HigherFusion.WalledBundle.SolidFraming.IsUnfolding.diagram`: the diagram of the unzips.

## Main results

* `HigherFusion.WalledBundle.SolidFraming.IsUnfolded.exists_isFaceDiagram`: a solid framing without
  folds has such a diagram.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

variable {P : ParameterSpace} {n : ℕ}

namespace WalledBundle

variable (B : WalledBundle P n)

/-- The link maps on the points with their parameters. -/
def linkPoint (i j : Fin (n + 1)) (w : (P.prod (cube j)).Points (B.unzip j).dim) :
    (P.prod (cube i)).Points (B.unzip i).dim :=
  if h : i ≤ j then (B.link i j h w, w.2.1, lower h w.2.2) else (0, w.2.1, 0)

/-- The derivatives of the link maps on the manifolds. -/
def linkDeriv (i j : Fin (n + 1)) (w : (P.prod (cube j)).Points (B.unzip j).dim) :
    (Fin (B.unzip j).dim → ℝ) →L[ℝ] (Fin (B.unzip i).dim → ℝ) :=
  fderivWithin ℝ (fun y => (B.linkPoint i j (y, w.2)).1) {y | (y, w.2) ∈ (B.unzip j).space} w.1

variable {B} {i j k : Fin (n + 1)}

/-- The link maps. -/
theorem linkPoint_of_le (h : i ≤ j) (w : (P.prod (cube j)).Points (B.unzip j).dim) :
    B.linkPoint i j w = (B.link i j h w, w.2.1, lower h w.2.2) :=
  dif_pos h

/-- The link maps lead to the unzips of the lower strata. -/
theorem linkPoint_mem (h : i ≤ j) {w : (P.prod (cube j)).Points (B.unzip j).dim}
    (hw : w ∈ (B.unzip j).space) (hi : w.2.2 ∈ face i j) :
    B.linkPoint i j w ∈ (B.unzip i).space := by
  rw [linkPoint_of_le h]
  exact (B.isLinkMap i j h).mapsTo w hw hi

/-- The link maps are continuous. -/
theorem continuousOn_linkPoint (h : i ≤ j) :
    ContinuousOn (B.linkPoint i j) {w ∈ (B.unzip j).space | w.2.2 ∈ face i j} := by
  have h1 : Continuous fun w : (P.prod (cube j)).Points (B.unzip j).dim =>
      ((w.2.1, lower h w.2.2) : (P.prod (cube i)).Point) := by
    unfold Region.lower
    fun_prop
  exact ((B.isLinkMap i j h).toIsSmoothMap.continuousOn_map.prodMk h1.continuousOn).congr
    fun w _ => linkPoint_of_le h w

/-- The link maps have derivatives on the manifolds. -/
theorem hasFDerivWithinAt_linkDeriv (h : i ≤ j) {w : (P.prod (cube j)).Points (B.unzip j).dim}
    (hw : w ∈ (B.unzip j).space) (hi : w.2.2 ∈ face i j) :
    HasFDerivWithinAt (fun y => B.link i j h (y, w.2)) (B.linkDeriv i j w)
      {y | (y, w.2) ∈ (B.unzip j).space} w.1 := by
  obtain ⟨L, hL, -⟩ := (B.isLinkMap i j h).submersion w hw hi
  have e : (fun y => (B.linkPoint i j (y, w.2)).1) = fun y => B.link i j h (y, w.2) :=
    funext fun y => congrArg Prod.fst (linkPoint_of_le h (y, w.2))
  rw [linkDeriv, e]
  exact hL.differentiableWithinAt.hasFDerivWithinAt

/-- The derivatives of the link maps take tangent spaces to tangent spaces. -/
theorem linkDeriv_mem (h : i ≤ j) {w : (P.prod (cube j)).Points (B.unzip j).dim}
    (hw : w ∈ (B.unzip j).space) (hi : w.2.2 ∈ face i j) {v : Fin (B.unzip j).dim → ℝ}
    (hv : v ∈ tangentConeAt ℝ {y | (y, w.2) ∈ (B.unzip j).space} w.1) :
    B.linkDeriv i j w v ∈ tangentConeAt ℝ {y | (y, (B.linkPoint i j w).2) ∈ (B.unzip i).space}
      (B.linkPoint i j w).1 := by
  have hm : MapsTo (fun y => B.link i j h (y, w.2)) {y | (y, w.2) ∈ (B.unzip j).space}
      {y | (y, w.2.1, lower h w.2.2) ∈ (B.unzip i).space} := fun y hy =>
    (B.isLinkMap i j h).mapsTo (y, w.2) hy hi
  rw [linkPoint_of_le h]
  exact tangentConeAt_mono hm.image_subset
    ((hasFDerivWithinAt_linkDeriv h hw hi).mapsTo_tangent_cone hv)

/-- The link maps compose. -/
theorem linkPoint_linkPoint (h : i ≤ j) (h' : j ≤ k)
    {w : (P.prod (cube k)).Points (B.unzip k).dim} (hw : w ∈ (B.unzip k).space)
    (hi : w.2.2 ∈ face i k) (hj : w.2.2 ∈ face j k) :
    B.linkPoint i j (B.linkPoint j k w) = B.linkPoint i k w := by
  rw [linkPoint_of_le h', linkPoint_of_le h, linkPoint_of_le (h.trans h'),
    B.trans i j k h h' w hw hi hj]
  rfl

/-- The derivatives of the link maps compose to derivatives of link maps. -/
theorem hasFDerivWithinAt_comp_linkDeriv (h : i ≤ j) (h' : j ≤ k)
    {w : (P.prod (cube k)).Points (B.unzip k).dim} (hw : w ∈ (B.unzip k).space)
    (hi : w.2.2 ∈ face i k) (hj : w.2.2 ∈ face j k) :
    HasFDerivWithinAt (fun y => B.link i k (h.trans h') (y, w.2))
      ((B.linkDeriv i j (B.linkPoint j k w)).comp (B.linkDeriv j k w))
        {y | (y, w.2) ∈ (B.unzip k).space} w.1 := by
  have hz := linkPoint_mem h' hw hj
  have hm : MapsTo (fun y => B.link j k h' (y, w.2)) {y | (y, w.2) ∈ (B.unzip k).space}
      {y | (y, w.2.1, lower h' w.2.2) ∈ (B.unzip j).space} := fun y hy =>
    (B.isLinkMap j k h').mapsTo (y, w.2) hy hj
  have hf := Region.lower_mem_face h' hi
  have h1 := hasFDerivWithinAt_linkDeriv h (w := B.linkPoint j k w) hz
    (by rw [linkPoint_of_le h']; exact hf)
  rw [linkPoint_of_le h'] at h1 ⊢
  have h2 := HasFDerivWithinAt.comp (f := fun y => B.link j k h' (y, w.2)) w.1 h1
    (hasFDerivWithinAt_linkDeriv h' hw hj) hm
  exact h2.congr (fun y hy => (B.trans i j k h h' (y, w.2) hy hi hj).symm)
    (B.trans i j k h h' w hw hi hj).symm

namespace SolidFraming

variable {F : B.SolidFraming} {ψ : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim →
  Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ}

variable (B ψ) in
/-- The derivatives of the link maps in terms of frames. -/
def derivMatrix (i j : Fin (n + 1)) (w : (P.prod (cube j)).Points (B.unzip j).dim) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ((B.unzip j).withFrame (ψ j)).tangentMatrix w fun v =>
    ψ i (B.linkPoint i j w) *ᵥ B.linkDeriv i j w v

/-- The derivatives of the link maps in terms of frames. -/
theorem isTangentMatrix_derivMatrix (hψ : ∀ j, (B.unzip j).IsFraming (ψ j)) (h : i ≤ j)
    {w : (P.prod (cube j)).Points (B.unzip j).dim} (hw : w ∈ (B.unzip j).space)
    (hi : w.2.2 ∈ face i j) {L : (Fin (B.unzip j).dim → ℝ) →L[ℝ] (Fin (B.unzip i).dim → ℝ)}
    (hL : HasFDerivWithinAt (fun y => B.link i j h (y, w.2)) L
      {y | (y, w.2) ∈ (B.unzip j).space} w.1) :
    ((B.unzip j).withFrame (ψ j)).IsTangentMatrix w
      (fun v => ψ i (B.linkPoint i j w) *ᵥ L v) (derivMatrix B ψ i j w) := by
  have h1 := ((B.isManifold j).withFrame (hψ j)).isTangentMatrix hw
    (ν := fun v => ψ i (B.linkPoint i j w) *ᵥ B.linkDeriv i j w v)
    (V := ψ i (B.linkPoint i j w) * LinearMap.toMatrix' (B.linkDeriv i j w).toLinearMap)
    fun v _ => by
      rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
      rfl
  exact h1.congr fun v hv => congrArg _ ((hasFDerivWithinAt_linkDeriv h hw hi).unique_on hL hv)

/-- They depend continuously on the point. -/
theorem continuousOn_derivMatrix (hψ : ∀ j, (B.unzip j).IsFraming (ψ j)) (h : i ≤ j) :
    ContinuousOn (derivMatrix B ψ i j) {w ∈ (B.unzip j).space | w.2.2 ∈ face i j} := by
  refine ((B.isManifold j).withFrame (hψ j)).continuousOn_tangentMatrix (fun w hw => hw.1)
    (ν := fun x => ψ i (B.linkPoint i j x.1) *ᵥ B.linkDeriv i j x.1 x.2) ?_ (fun w hw => ?_)
    fun w hw => isTangentMatrix_derivMatrix hψ h hw.1 hw.2 (hasFDerivWithinAt_linkDeriv h hw.1 hw.2)
  · rintro ⟨w, v⟩ ⟨⟨hw, hi⟩, hv⟩
    obtain ⟨O, hO, L, hL, hLf⟩ :=
      (B.isLinkMap i j h).toIsSmoothMap.exists_hasFDerivWithinAt hw hi
    have hO' : {x : (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) |
        x.1 ∈ O} ∈ 𝓝 (w, v) := continuous_fst.continuousAt hO
    rw [← continuousWithinAt_inter hO']
    have hm {m n : ℕ} : Continuous fun z : Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) => z.1 *ᵥ z.2 :=
      continuous_fst.matrix_mulVec continuous_snd
    refine ContinuousOn.congr (f := fun x => ψ i (B.linkPoint i j x.1) *ᵥ L x.1 x.2)
      (hm.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)) (fun x hx => ?_) (w, v)
        ⟨⟨⟨hw, hi⟩, hv⟩, mem_of_mem_nhds hO'⟩
    · exact (hψ i).continuousOn.comp ((continuousOn_linkPoint h).comp continuousOn_fst
        fun x hx => hx.1.1) fun x hx => linkPoint_mem h hx.1.1.1 hx.1.1.2
    · exact (hL.comp continuousOn_fst fun x hx => ⟨hx.1.1, hx.2⟩).clm_apply continuousOn_snd
    · exact congrArg _ ((hasFDerivWithinAt_linkDeriv h hx.1.1.1 hx.1.1.2).unique_on
        (hLf x.1 ⟨hx.1.1, hx.2⟩) hx.1.2)
  · refine ⟨ψ i (B.linkPoint i j w) * LinearMap.toMatrix' (B.linkDeriv i j w).toLinearMap,
      fun v _ => ?_⟩
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    rfl

/-- The rank of a solid framing is at least two. -/
theorem two_le_rank {w : (P.prod (cube j)).Points (B.unzip j).dim} (hw : w ∈ (B.unzip j).space)
    {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ((B.unzip j).withFrame (ψ j)).IsTangentMatrix w (fun v => F.map j (w, v)) M) :
    2 ≤ M.rank := by
  obtain ⟨v, hv, v', hv', h⟩ := F.exists_cross_ne_zero j hw
  have hl := crossProduct_ne_zero_iff_linearIndependent.1 h
  let f : Fin 2 → LinearMap.range M.mulVecLin :=
    ![⟨F.map j (w, v), _, hM.mulVec_frame v hv⟩, ⟨F.map j (w, v'), _, hM.mulVec_frame v' hv'⟩]
  have hf : (LinearMap.range M.mulVecLin).subtype ∘ f = ![F.map j (w, v), F.map j (w, v')] := by
    ext i
    fin_cases i <;> rfl
  exact (LinearIndependent.of_comp (LinearMap.range M.mulVecLin).subtype
    (hf ▸ hl)).fintype_card_le_finrank

variable (F) in
/-- The frames `ψ` unfold the solid framing `F`: they are injective on the tangent spaces of the
manifolds, and the solid framing factors through them with determinants that are not negative. -/
structure IsUnfolding (ψ : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim →
    Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ) : Prop where
  isFraming : ∀ j, (B.unzip j).IsFraming (ψ j)
  exists_matrix : ∀ j, ∀ w ∈ (B.unzip j).space, ∃ a : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ a.det ∧
    ∀ v, (w, v) ∈ (B.unzip j).tangents → F.map j (w, v) = a *ᵥ (ψ j w *ᵥ v)

namespace IsUnfolding

variable (hF : F.IsUnfolding ψ) {w : (P.prod (cube j)).Points (B.unzip j).dim}
include hF

/-- The frames make the unzips families of framed manifolds. -/
theorem isManifold (j) : ((B.unzip j).withFrame (ψ j)).IsManifold (overCube P j) :=
  (B.isManifold j).withFrame (hF.isFraming j)

/-- The matrix of the frames. -/
theorem isTangentMatrix_frame (hw : w ∈ (B.unzip j).space) :
    ((B.unzip j).withFrame (ψ j)).IsTangentMatrix w (ψ j w *ᵥ ·)
      (((B.unzip j).withFrame (ψ j)).tangentMatrix w (ψ j w *ᵥ ·)) :=
  (hF.isManifold j).isTangentMatrix hw fun _ _ => rfl

/-- The matrices of the derivatives of the link maps. -/
theorem isTangentMatrix_deriv (h : i ≤ j) (hw : w ∈ (B.unzip j).space) (hi : w.2.2 ∈ face i j) :
    ((B.unzip j).withFrame (ψ j)).IsTangentMatrix w
      (fun v => ψ i (B.linkPoint i j w) *ᵥ B.linkDeriv i j w v) (derivMatrix B ψ i j w) :=
  isTangentMatrix_derivMatrix hF.isFraming h hw hi (hasFDerivWithinAt_linkDeriv h hw hi)

/-- The matrix of the solid framing. -/
theorem isTangentMatrix_map (hw : w ∈ (B.unzip j).space) :
    ((B.unzip j).withFrame (ψ j)).IsTangentMatrix w (fun v => F.map j (w, v))
      (((B.unzip j).withFrame (ψ j)).tangentMatrix w fun v => F.map j (w, v)) :=
  have ⟨_, hA⟩ := (F.isTangentMap j).exists_matrix w
  (hF.isManifold j).isTangentMatrix hw fun v hv => hA v ⟨hw, hv⟩

/-- The projections to the images of the tangent spaces. -/
theorem mul_frame (hw : w ∈ (B.unzip j).space) {ν : (Fin (B.unzip j).dim → ℝ) → Fin 3 → ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : ((B.unzip j).withFrame (ψ j)).IsTangentMatrix w ν M) :
    M * ((B.unzip j).withFrame (ψ j)).tangentMatrix w (ψ j w *ᵥ ·) = M :=
  (hF.isManifold j).isTangentMatrix_unique hw
    (((hF.isTangentMatrix_frame hw).mul_left M).congr hM.mulVec_frame) hM

/-- The determinant of the solid framing is not negative. -/
theorem det_nonneg (hw : w ∈ (B.unzip j).space) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ((B.unzip j).withFrame (ψ j)).IsTangentMatrix w (fun v => F.map j (w, v)) M) :
    0 ≤ M.det := by
  obtain ⟨a, ha, h⟩ := hF.exists_matrix j w hw
  have hp := hF.isTangentMatrix_frame hw
  have hp' := congrArg Matrix.det (hF.mul_frame hw hp)
  rw [Matrix.det_mul] at hp'
  rw [(hF.isManifold j).isTangentMatrix_unique hw hM
    ((hp.mul_left a).congr fun v hv => (h v ⟨hw, hv⟩).symm), Matrix.det_mul]
  refine mul_nonneg ha (hp' ▸ mul_self_nonneg _)

/-- The derivatives of the link maps take values in the tangent spaces. -/
theorem frame_mul_deriv (h : i ≤ j) (hw : w ∈ (B.unzip j).space) (hi : w.2.2 ∈ face i j) :
    ((B.unzip i).withFrame (ψ i)).tangentMatrix (B.linkPoint i j w) (ψ i (B.linkPoint i j w) *ᵥ ·) *
      derivMatrix B ψ i j w = derivMatrix B ψ i j w := by
  have hd := hF.isTangentMatrix_deriv h hw hi
  exact (hF.isManifold j).isTangentMatrix_unique hw ((hd.mul_left _).congr fun v hv =>
    (hF.isTangentMatrix_frame (linkPoint_mem h hw hi)).mulVec_frame _ (linkDeriv_mem h hw hi hv)) hd

/-- The solid framing is compatible with the derivatives of the link maps. -/
theorem map_mul_deriv (h : i ≤ j) (hw : w ∈ (B.unzip j).space) (hi : w.2.2 ∈ face i j) :
    ((B.unzip i).withFrame (ψ i)).tangentMatrix (B.linkPoint i j w)
        (fun v => F.map i (B.linkPoint i j w, v)) * derivMatrix B ψ i j w =
      ((B.unzip j).withFrame (ψ j)).tangentMatrix w fun v => F.map j (w, v) := by
  have hd := hF.isTangentMatrix_deriv h hw hi
  refine (hF.isManifold j).isTangentMatrix_unique hw ((hd.mul_left _).congr fun v hv => ?_)
    (hF.isTangentMatrix_map hw)
  refine ((hF.isTangentMatrix_map (linkPoint_mem h hw hi)).mulVec_frame _
    (linkDeriv_mem h hw hi hv)).trans ?_
  rw [F.link i j h (w, v) ⟨hw, hv⟩ hi _ (hasFDerivWithinAt_linkDeriv h hw hi), linkPoint_of_le h]

/-- The derivatives of the link maps compose. -/
theorem deriv_mul_deriv (h : i ≤ j) (h' : j ≤ k) {w : (P.prod (cube k)).Points (B.unzip k).dim}
    (hw : w ∈ (B.unzip k).space) (hi : w.2.2 ∈ face i k) (hj : w.2.2 ∈ face j k) :
    derivMatrix B ψ i j (B.linkPoint j k w) * derivMatrix B ψ j k w = derivMatrix B ψ i k w := by
  have hd := hF.isTangentMatrix_deriv h' hw hj
  have hz := linkPoint_mem h' hw hj
  have hzi : (B.linkPoint j k w).2.2 ∈ face i j := by
    rw [linkPoint_of_le h']
    exact Region.lower_mem_face h' hi
  have hd' := hF.isTangentMatrix_deriv h hz hzi
  refine (hF.isManifold k).isTangentMatrix_unique hw ((hd.mul_left _).congr fun v hv =>
    (hd'.mulVec_frame _ (linkDeriv_mem h' hw hj hv))) ?_
  rw [linkPoint_linkPoint h h' hw hi hj]
  exact isTangentMatrix_derivMatrix hF.isFraming (h.trans h') hw hi
    (hasFDerivWithinAt_comp_linkDeriv h h' hw hi hj)

/-- Over the open stratum and off the walls the solid framing is invertible. -/
theorem det_ne_zero (hw : w ∈ (B.unzip j).space) (hw' : w ∉ (B.unzip j).wall)
    (hP : w.2 ∈ overStratum P j) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ((B.unzip j).withFrame (ψ j)).IsTangentMatrix w (fun v => F.map j (w, v)) M) :
    M.det ≠ 0 := by
  intro h0
  obtain ⟨u, hu, hu'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨v, hv, rfl⟩ := ((hF.isManifold j).image_tangent hw hw').ge (mem_univ u)
  have ht := (hF.isManifold j).tangent_shape hw hw'
  have hv0 : (0 : Fin (B.unzip j).dim → ℝ) ∈ ((B.unzip j).withFrame (ψ j)).tangent w :=
    zero_mem_tangentConeAt (subset_closure hw)
  have h0 : F.map j (w, 0) = 0 := (hM.mulVec_frame 0 hv0).symm.trans (by simp)
  have h1 := F.injOn j w hw hP (ht.ge hv) (ht.ge hv0)
    (((hM.mulVec_frame v hv).symm.trans hu').trans h0.symm)
  exact hu (h1 ▸ Matrix.mulVec_zero _)

/-- Where the derivative of a link map is invertible, there are points nearby in the same manifold
which do not go to the walls. -/
theorem frequently_notMem_wall (h : i ≤ j) (hw : w ∈ (B.unzip j).space) (hi : w.2.2 ∈ face i j)
    (hd : (derivMatrix B ψ i j w).det ≠ 0) :
    ∃ᶠ y in 𝓝[{y | (y, w.2) ∈ (B.unzip j).space}] w.1,
      B.linkPoint i j (y, w.2) ∉ (B.unzip i).wall := by
  intro hn
  have hn : ∀ᶠ y in 𝓝[{y | (y, w.2) ∈ (B.unzip j).space}] w.1,
      B.linkPoint i j (y, w.2) ∈ (B.unzip i).wall := hn.mono fun y hy => not_not.1 hy
  have hL := hasFDerivWithinAt_linkDeriv h hw hi
  obtain ⟨p, hp, hp'⟩ := (hF.isManifold i).exists_wallPlane_eq
    (w := B.linkPoint i j w) (hn.self_of_nhdsWithin hw)
  have hr : LinearMap.range (derivMatrix B ψ i j w).mulVecLin ≤ p := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨v, hv, hu⟩ := ((hF.isManifold j).transpose_eq_self hw (hF.isTangentMatrix_frame hw)).2 u
    have hD := hF.isTangentMatrix_deriv h hw hi
    have hv' : v ∈ tangentConeAt ℝ ({y | (y, w.2) ∈ (B.unzip j).space} ∩
        {y | B.linkPoint i j (y, w.2) ∈ (B.unzip i).wall}) w.1 := by
      rwa [tangentConeAt_congr (nhdsWithin_inter_of_mem' hn)]
    have hv'' : B.linkDeriv i j w v ∈ tangentConeAt ℝ
        {y | (y, (B.linkPoint i j w).2) ∈ (B.unzip i).wall} (B.linkPoint i j w).1 := by
      rw [linkPoint_of_le h]
      refine tangentConeAt_mono ?_ ((hL.mono inter_subset_left).mapsTo_tangent_cone hv')
      rintro _ ⟨y, hy, rfl⟩
      exact (congrArg (· ∈ (B.unzip i).wall) (linkPoint_of_le h (y, w.2))).mp hy.2
    refine hp'.le ⟨_, hv'', ?_⟩
    rw [Matrix.mulVecLin_apply, ← hF.mul_frame hw hD, ← Matrix.mulVec_mulVec, hu]
    exact (hD.mulVec_frame v hv).symm
  have hs : LinearMap.range (derivMatrix B ψ i j w).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.2 (Matrix.mulVec_surjective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 hd.isUnit))
  have := Submodule.finrank_mono (hs.ge.trans hr)
  rw [finrank_top, Module.finrank_fin_fun, hp] at this
  omega

/-- The determinants of the derivatives of the link maps are not negative. -/
theorem det_deriv_nonneg (h : i ≤ j) (hw : w ∈ (B.unzip j).space) (hi : w.2.2 ∈ face i j) :
    0 ≤ (derivMatrix B ψ i j w).det := by
  by_contra! hn
  have hc : ContinuousOn (fun w => (derivMatrix B ψ i j w).det)
      {w ∈ (B.unzip j).space | w.2.2 ∈ face i j} :=
    Continuous.comp_continuousOn (g := Matrix.det) (continuous_id.matrix_det)
      (continuousOn_derivMatrix hF.isFraming h)
  obtain ⟨y, hy, hy'⟩ := (B.isManifold j).exists_tendsto_pos hw i
  have hyf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), y ε ∈ {w ∈ (B.unzip j).space | w.2.2 ∈ face i j} := by
    filter_upwards [hy'] with ε hε
    exact ⟨hε.1, (hF.isManifold j).mem_base hε.1, fun hij => ((hε.2 _).2 le_rfl).trans (hi.2 hij)⟩
  obtain ⟨ε, hε, hεf, hεd⟩ := (hy'.and (hyf.and (((hc w ⟨hw, hi⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hy, hyf⟩)).eventually_lt_const hn))).exists
  set w' := y ε
  have hs : Tendsto (fun y => (y, w'.2)) (𝓝[{y | (y, w'.2) ∈ (B.unzip j).space}] w'.1)
      (𝓝[{w ∈ (B.unzip j).space | w.2.2 ∈ face i j}] w') :=
    tendsto_nhdsWithin_iff.2 ⟨(Continuous.prodMk_left w'.2).continuousWithinAt,
      eventually_mem_nhdsWithin.mono fun y hy => ⟨hy, hεf.2⟩⟩
  obtain ⟨x, hx, hxd, hxs⟩ := ((hF.frequently_notMem_wall h hε.1 hεf.2 hεd.ne).and_eventually
    ((((hc w' hεf).tendsto.comp hs).eventually_lt_const hεd).and eventually_mem_nhdsWithin)).exists
  have hz := linkPoint_mem h hxs hεf.2
  have hM := hF.isTangentMatrix_map hz
  have hP : (B.linkPoint i j (x, w'.2)).2 ∈ overStratum P i := fun k => by
    rw [linkPoint_of_le h]
    exact ⟨(hε.2 _).1 k.2, (hεf.2.1 _).2⟩
  have h1 := (hF.det_nonneg hz hM).lt_of_ne' (hF.det_ne_zero hz hx hP hM)
  have h2 := congrArg Matrix.det (hF.map_mul_deriv h hxs hεf.2)
  rw [Matrix.det_mul] at h2
  exact (mul_neg_of_pos_of_neg h1 hxd).not_ge
    ((hF.det_nonneg hxs (hF.isTangentMatrix_map hxs)).trans_eq h2.symm)

/-- **The diagram of the unzips** of a constructible bundle, with the matrices of the solid framing
and of the derivatives of the link maps. -/
def diagram : FaceDiagram fun j : Fin (n + 1) => (P.prod (cube j)).Points (B.unzip j).dim where
  space j := (B.unzip j).space
  face i j := {w | w.2.2 ∈ face i j}
  link := B.linkPoint
  proj j w := ((B.unzip j).withFrame (ψ j)).tangentMatrix w (ψ j w *ᵥ ·)
  map j w := ((B.unzip j).withFrame (ψ j)).tangentMatrix w fun v => F.map j (w, v)
  deriv := derivMatrix B ψ
  isClosed_face i j _ := (Region.isClosed_face i j).preimage (continuous_snd.comp' continuous_snd)
  continuousOn_link i j h := continuousOn_linkPoint h.le
  link_space i j h w hw hi := linkPoint_mem h.le hw hi
  link_face i j k h h' w hw hi hj := by
    rw [linkPoint_of_le h'.le]
    exact Region.lower_mem_face h'.le hi
  link_link i j k h h' w hw hi hj := linkPoint_linkPoint h.le h'.le hw hi hj
  continuousOn_proj j := (hF.isManifold j).continuousOn_tangentMatrix subset_rfl
    (ν := fun x => ψ j x.1 *ᵥ x.2) ((continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
      (((hF.isFraming j).continuousOn.comp continuousOn_fst fun _ hx => hx.1).prodMk
        continuousOn_snd)) (fun w _ => ⟨ψ j w, fun _ _ => rfl⟩)
          fun w hw => hF.isTangentMatrix_frame hw
  transpose_proj j w hw := ((hF.isManifold j).transpose_eq_self hw (hF.isTangentMatrix_frame hw)).1
  proj_mul_proj j w hw := hF.mul_frame hw (hF.isTangentMatrix_frame hw)
  rank_proj j w hw := by
    have hM := hF.isTangentMatrix_map hw
    have h := two_le_rank hw hM
    rw [← hF.mul_frame hw hM] at h
    exact h.trans (Matrix.rank_mul_le_right _ _)
  continuousOn_map j := (hF.isManifold j).continuousOn_tangentMatrix subset_rfl (ν := F.map j)
    (F.isTangentMap j).continuousOn (fun w hw => ((F.isTangentMap j).exists_matrix w).imp
      fun _ hA v hv => hA v ⟨hw, hv⟩) fun w hw => hF.isTangentMatrix_map hw
  map_mul j w hw := hF.mul_frame hw (hF.isTangentMatrix_map hw)
  rank_map j w hw := two_le_rank hw (hF.isTangentMatrix_map hw)
  det_map j w hw := hF.det_nonneg hw (hF.isTangentMatrix_map hw)
  continuousOn_deriv i j h := continuousOn_derivMatrix hF.isFraming h.le
  deriv_mul i j h w hw hi := hF.mul_frame hw (hF.isTangentMatrix_deriv h.le hw hi)
  mul_deriv i j h w hw hi := hF.frame_mul_deriv h.le hw hi
  rank_deriv i j h w hw hi := by
    have h1 := two_le_rank hw (hF.isTangentMatrix_map hw)
    rw [← hF.map_mul_deriv h.le hw hi] at h1
    exact h1.trans (Matrix.rank_mul_le_right _ _)
  det_deriv i j h w hw hi := hF.det_deriv_nonneg h.le hw hi
  map_deriv i j h w hw hi := hF.map_mul_deriv h.le hw hi
  deriv_deriv i j k h h' w hw hi hj := hF.deriv_mul_deriv h.le h'.le hw hi hj

/-- It describes the bundle with the solid framing. -/
theorem isFaceDiagram : IsFaceDiagram F ψ hF.diagram where
  isFraming := hF.isFraming
  space _ := rfl
  mem_face _ _ _ _ _ := Iff.rfl
  link _ _ h w _ _ := linkPoint_of_le h.le w
  exists_proj j w hw u := by
    obtain ⟨v, hv, hu⟩ := ((hF.isManifold j).transpose_eq_self hw (hF.isTangentMatrix_frame hw)).2 u
    exact ⟨v, ⟨hw, hv⟩, hu⟩
  proj j x hx := (hF.isTangentMatrix_frame hx.1).mulVec_frame _ hx.2
  map j x hx := (hF.isTangentMatrix_map hx.1).mulVec_frame _ hx.2
  deriv i j h x hx hi L hL :=
    (isTangentMatrix_derivMatrix hF.isFraming h.le hx.1 hi hL).mulVec_frame _ hx.2

end IsUnfolding

/-- **A solid framing without folds has a diagram** of the unzips with their faces. -/
theorem IsUnfolded.exists_isFaceDiagram (hF : F.IsUnfolded) : ∃ ψ Δ, IsFaceDiagram F ψ Δ := by
  choose ψ hψ using hF.exists_isFraming
  exact ⟨ψ, _, IsUnfolding.isFaceDiagram ⟨fun j => (hψ j).1, fun j => (hψ j).2⟩⟩

end SolidFraming

end WalledBundle

end HigherFusion

end
