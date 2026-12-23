import Canon.Lemmas.HigherFusion.Ribbon.Framings.FramedPoints

/-!
# Exit paths of constructible bundles, with and without frames

The tangent functor of a constructible bundle, `HigherFusion.WalledBundle.tangentFunctor`, is
defined on exit paths that carry frames. The points of its total space are the frames of rank `0`.
Over the point, where a constructible bundle is a family of manifolds with walls, the frames are
transported along the exit paths; so the exit paths with frames form the same infinity-category as
the exit paths of the total space.

## Main results

* `HigherFusion.WalledBundle.pointHomeomorph`: the frames of rank `0` are the points of the total
  space.
* `HigherFusion.WalledBundle.isDwyerKanEquivalence_forget`: over the point, forgetting the frames is
  a Dwyer–Kan equivalence of the exit path categories.
-/

open Set Topology TopologicalSpace
open scoped NNReal

noncomputable section

namespace HigherFusion

/-- A point of a family as a frame of rank `0`. -/
def WalledFamily.TangentFrame.ofPoint {Q : ParameterSpace} {W : WalledFamily Q} (w : W.space) :
    W.TangentFrame 0 :=
  ⟨(w, 0), w.2, Function.injective_of_subsingleton _,
    fun _ => zero_mem_tangentConeAt (subset_closure ⟨w.2, Iff.rfl⟩)⟩

/-- Every frame of rank `0` is of this kind. -/
theorem WalledFamily.TangentFrame.ofPoint_eq {Q : ParameterSpace} {W : WalledFamily Q}
    (x : W.TangentFrame 0) : ofPoint ⟨x.1.1, x.2.1⟩ = x :=
  Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))

namespace WalledBundle

section

variable {P : ParameterSpace} {n : ℕ} {B : WalledBundle P n} {j : Fin (n + 1)}

/-- A point of the total space as a frame of rank `0`. -/
def TangentFrame.ofPoint (z : B.TotalSpace) : B.TangentFrame 0 :=
  ⟨z.1, .ofPoint ⟨z.2.1, z.2.2.1⟩, z.2.2.2⟩

/-- The point of the total space at which a frame lies. -/
def TangentFrame.point {m : ℕ} (y : B.TangentFrame m) : B.TotalSpace :=
  ⟨y.stratum, y.frame.1.1, y.frame.2.1, y.mem_overStratum⟩

/-- The image of a point is its point in the total space. -/
theorem isImage_ofPoint (x : (B.unzip j).space) :
    B.IsImage (.ofPoint x) (.ofPoint (toTotal x)) := by
  obtain ⟨i, h, hg⟩ := exists_toUnzip x
  rw [toTotal_eq h hg]
  obtain ⟨L, hL, -⟩ := (B.isLinkMap i j h.1).submersion x x.2 h.2
  exact ⟨h.1, h.2, rfl, L, hL, Subsingleton.elim _ _⟩

variable (B) in
/-- The frames of rank `0` are the points of the total space. -/
def pointHomeomorph : B.TangentFrame 0 ≃ₜ B.TotalSpace where
  toFun := TangentFrame.point
  invFun := .ofPoint
  left_inv y := TangentFrame.ext rfl (heq_of_eq y.frame.ofPoint_eq)
  right_inv _ := rfl
  continuous_toFun := by
    refine isQuotientMap_image.continuous_iff.2 (continuous_sigma fun j => ?_)
    have h : Continuous fun x : {x : (B.unzip j).TangentFrame 0 // ∃ y, B.IsImage x y} =>
        (⟨x.1.1.1, x.1.2.1⟩ : (B.unzip j).space) :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    refine (continuous_toTotal.comp h).congr fun x => ?_
    have e : image (B := B) ⟨j, x⟩ = .ofPoint (toTotal ⟨x.1.1.1, x.1.2.1⟩) :=
      (isImage_image (B := B) ⟨j, x⟩).unique (x.1.ofPoint_eq ▸ isImage_ofPoint ⟨x.1.1.1, x.1.2.1⟩)
    exact (congrArg TangentFrame.point e).symm
  continuous_invFun := by
    refine continuous_totalSpace_iff.2 fun j => ?_
    have h : Continuous fun x : (B.unzip j).space => WalledFamily.TangentFrame.ofPoint x :=
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _
    exact (isQuotientMap_image.continuous.comp (continuous_sigmaMk.comp
      (h.subtype_mk fun x => ⟨_, isImage_ofPoint x⟩))).congr fun x =>
        (isImage_image (B := B) ⟨j, _, _, isImage_ofPoint x⟩).unique (isImage_ofPoint x)

end

variable {P : ParameterSpace} {B : WalledBundle P 0} {l m : ℕ}

/-- A frame of the single unzip is one of the bundle. -/
def ofUnzip (x : (B.unzip 0).TangentFrame m) : B.TangentFrame m := ⟨0, x, fun k => k.elim0⟩

theorem image_zero (x : {x : (B.unzip 0).TangentFrame m // ∃ y, B.IsImage x y}) :
    image ⟨0, x⟩ = ofUnzip x.1 :=
  (isImage_image (B := B) ⟨0, x⟩).unique (isImage_self (ofUnzip x.1))

variable (B) in
/-- Over the point the frames are those of the single unzip. -/
def frameHomeomorph (m : ℕ) : B.TangentFrame m ≃ₜ (B.unzip 0).TangentFrame m where
  toFun y := match y with
    | ⟨0, x, _⟩ => x
  invFun := ofUnzip
  left_inv := by
    rintro ⟨j, x, h⟩
    obtain rfl := Fin.fin_one_eq_zero j
    rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine isQuotientMap_image.continuous_iff.2 (continuous_sigma fun j => ?_)
    obtain rfl := Fin.fin_one_eq_zero j
    refine continuous_subtype_val.congr fun x => ?_
    dsimp only [Function.comp_apply]
    rw [image_zero]
    rfl
  continuous_invFun := by
    have h (x : (B.unzip 0).TangentFrame m) : ∃ y, B.IsImage x y := ⟨_, isImage_self (ofUnzip x)⟩
    exact (isQuotientMap_image.continuous.comp (continuous_sigmaMk.comp
      (continuous_id.subtype_mk h))).congr fun x => image_zero ⟨x, h x⟩

theorem frameHomeomorph_restrict (f : VectInj.Framed.Inj l m) (y : B.TangentFrame m) :
    (B.frameHomeomorph l (y.restrict f)).1 =
      ((B.frameHomeomorph m y).1.1, (B.frameHomeomorph m y).1.2.comp f.1) := by
  obtain ⟨j, x, h⟩ := y
  obtain rfl := Fin.fin_one_eq_zero j
  rfl

/-- The point under a frame of rank `0`. -/
def toPoint : C(B.TangentFrame 0, (B.unzip 0).space) :=
  ⟨fun y => ⟨(B.frameHomeomorph 0 y).1.1, (B.frameHomeomorph 0 y).2.1⟩, Continuous.subtype_mk
    (continuous_fst.comp (continuous_subtype_val.comp (B.frameHomeomorph 0).continuous)) _⟩

theorem toPoint_base (y : B.TangentFrame m) :
    (toPoint (B.frames.base (m := m) y)).1 = (B.frameHomeomorph m y).1.1 :=
  congrArg Prod.fst (frameHomeomorph_restrict _ y)

theorem stratum_eq (y : B.TangentFrame 0) :
    (B.frames.stratum (m := 0) y).2 = ((toPoint y).1 ∉ (B.unzip 0).wall) := by
  obtain ⟨j, x, h⟩ := y
  obtain rfl := Fin.fin_one_eq_zero j
  rfl

variable (B) in
/-- The frames are transported along the exit paths. -/
theorem nonempty_transport : Nonempty B.frames.Transport := by
  obtain ⟨τ, hτ⟩ := (B.isManifold 0).exists_transport (isClosed_overCube P 0)
  -- the path of points, the frame at its start and its transport
  let γ {m : ℕ} (p : B.frames.Start m) : MoorePath (B.unzip 0).space := p.1.2.map toPoint
  have hp {m : ℕ} (p : B.frames.Start m) : ((γ p).1.2 0).1 = (B.frameHomeomorph m p.1.1).1.1 :=
    (congrArg (fun y => (toPoint y).1) p.2.1).trans (toPoint_base p.1.1)
  have h0 {m : ℕ} (p : B.frames.Start m) (v : EuclideanSpace ℝ (Fin m)) :
      (B.frameHomeomorph m p.1.1).1.2 v ∈ (B.unzip 0).tangent ((γ p).1.2 0) :=
    (congrArg (_ ∈ (B.unzip 0).tangent ·) (hp p)).mpr ((B.frameHomeomorph m p.1.1).2.2.2 v)
  have h1 {m : ℕ} (p : B.frames.Start m) := (hτ (γ p)).2 fun s t hst hs =>
    (stratum_eq _).mp ((p.2.2 hst).2 ((stratum_eq _).mpr hs))
  let F {m : ℕ} (q : B.frames.Start m × ℝ≥0) : (B.unzip 0).TangentFrame m :=
    ⟨(((γ q.1).1.2 q.2).1, (τ (γ q.1, q.2)).comp (B.frameHomeomorph m q.1.1.1).1.2),
      ((γ q.1).1.2 q.2).2, fun v v' h => (B.frameHomeomorph m q.1.1.1).2.2.1
        ((h1 q.1 q.2).2 (h0 q.1 v) (h0 q.1 v') h), fun v => (h1 q.1 q.2).1 _ (h0 q.1 v)⟩
  have hγ {m : ℕ} : Continuous (γ (m := m)) := VectInj.Framed.continuous_map
    (F := fun _ => toPoint) (continuous_snd.comp continuous_subtype_val)
      (toPoint.continuous.comp continuous_snd)
  have hF {m : ℕ} : Continuous (F (m := m)) := by
    have h2 : Continuous fun q : B.frames.Start m × ℝ≥0 => (γ q.1).1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp (hγ.comp continuous_fst))
    have h3 : Continuous fun q : B.frames.Start m × ℝ≥0 => q.1.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have h4 : Continuous fun q : B.frames.Start m × ℝ≥0 => (B.frameHomeomorph m q.1.1.1).1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp ((B.frameHomeomorph m).continuous.comp h3))
    have h5 := τ.continuous.comp ((hγ (m := m).comp continuous_fst).prodMk continuous_snd)
    exact ((continuous_subtype_val.comp (h2.eval continuous_snd)).prodMk
      (h5.clm_comp h4)).subtype_mk _
  refine ⟨⟨fun m => ⟨fun q => (B.frameHomeomorph m).symm (F q),
    (B.frameHomeomorph m).symm.continuous.comp hF⟩, @fun m p => ?_, @fun m p t => ?_⟩⟩
  · exact (B.frameHomeomorph m).symm_apply_eq.2 (Subtype.ext (Prod.ext (hp p)
      (ContinuousLinearMap.ext fun v => (hτ (γ p)).1 _ (h0 p v))))
  · refine (B.frameHomeomorph 0).injective (Subtype.ext (Prod.ext ?_ ?_))
    · refine (toPoint_base ((B.frameHomeomorph m).symm (F (p, t)))).trans ?_
      rw [Homeomorph.apply_symm_apply]
      rfl
    · exact Subsingleton.elim _ _

/-- The frames over a point are the restrictions of one that spans the tangent space. -/
theorem TangentFrame.IsFull.isFull {y : B.TangentFrame m} (hy : y.IsFull) :
    VectInj.FrameSpace.IsFull (E := B.frames) (m := m) y := by
  obtain ⟨j, x, hx⟩ := y
  obtain rfl := Fin.fin_one_eq_zero j
  obtain ⟨L, hL⟩ := x.1.2.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 x.2.2.1)
  have hL' (v : EuclideanSpace ℝ (Fin m)) : L (x.1.2 v) = v := LinearMap.congr_fun hL v
  refine fun l => isHomeomorph_iff_exists_inverse.2 ⟨?_, ?_⟩
  · exact (continuous_restrict.comp (Continuous.prodMk_left _)).subtype_mk _
  · have hz (z : {z : B.frames.Frame l // B.frames.base z = B.frames.base (m := m) ⟨0, x, hx⟩}) :
        (B.frameHomeomorph l z.1).1.1 = x.1.1 :=
      (toPoint_base z.1).symm.trans ((congrArg (fun y => (toPoint y).1) z.2).trans
        (toPoint_base (B := B) ⟨0, x, hx⟩))
    have h (z : {z : B.frames.Frame l // B.frames.base z = B.frames.base (m := m) ⟨0, x, hx⟩})
        (v : EuclideanSpace ℝ (Fin l)) : x.1.2 (L ((B.frameHomeomorph l z.1).1.2 v)) =
          (B.frameHomeomorph l z.1).1.2 v := by
      obtain ⟨u, hu⟩ := hy _ ((congrArg ((B.frameHomeomorph l z.1).1.2 v ∈ (B.unzip 0).tangent ·)
        (hz z)).mp ((B.frameHomeomorph l z.1).2.2.2 v))
      exact (congrArg (fun v => x.1.2 (L v)) hu).symm.trans ((congrArg x.1.2 (hL' u)).trans hu)
    refine ⟨fun z => ⟨(LinearMap.toContinuousLinearMap L).comp (B.frameHomeomorph l z.1).1.2,
      fun v v' e => (B.frameHomeomorph l z.1).2.2.1 ((h z v).symm.trans
        ((congrArg x.1.2 e).trans (h z v')))⟩, fun f => ?_, fun z => ?_, Continuous.subtype_mk ?_ _⟩
    · exact Subtype.ext (ContinuousLinearMap.ext fun v => hL' (f.1 v))
    · exact Subtype.ext ((B.frameHomeomorph l).injective (Subtype.ext
        (Prod.ext (hz z).symm (ContinuousLinearMap.ext (h z)))))
    · exact continuous_const.clm_comp (continuous_snd.comp (continuous_subtype_val.comp
        ((B.frameHomeomorph l).continuous.comp continuous_subtype_val)))

variable (B) in
/-- **The frames do not change the exit paths.** -/
theorem isDwyerKanEquivalence_forget : (CategoryTheory.EnrichedFunctor.transport TopCat.toSSet.{0}
    (VectInj.FrameSpace.forget (E := B.frames) (X := B.FramedPoint)
      Subtype.val)).IsDwyerKanEquivalence :=
  B.nonempty_transport.some.isDwyerKanEquivalence (fun x => x.2.isFull) B.exists_framedPoint

end WalledBundle

end HigherFusion
