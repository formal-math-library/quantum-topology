/-
A split circle with a meridian beside a link, up to ambient isotopy.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.BallMoves
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Compact
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DiscBlowDown
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Extended

/-!
# A split circle with a meridian

Beside a link in space a circle on the edge of a disc off the link is unique up to ambient isotopy:
the discs lie in balls off the link, and balls in the connected complement are carried to one
another.  The meridians of one component being isotopic, a split circle with a meridian of it is
unique as well.

## Main results

* `Canon.Link.exists_ambientIsotopy_discs`: the circles.
* `Canon.Link.exists_ambientIsotopy_pair`: the circles with meridians.
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An isotopy to the identity inside an open set is an ambient isotopy which fixes the rest of
space. -/
theorem _root_.HandleCalculus.exists_ambientIsotopy_of_isIsotopicToIdIn {U : Set E3} {g : E3 → E3}
    (h : IsIsotopicToIdIn (𝓡 3) U g) :
    ∃ ψ : AmbientIsotopy, ψ.toFun 1 = g ∧ ∀ u, ∀ x ∉ U, ψ.toFun u x = x := by
  obtain ⟨Φ, hΦ, hΦ', h0, h1, K, -, hKU, hK⟩ := h
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hΦ hΦ'
  exact ⟨⟨fun u => Φ u, fun u => (Φ u).symm, hΦ.contDiff, hΦ'.contDiff,
    fun u x => (Φ u).symm_apply_apply x, fun u x => (Φ u).apply_symm_apply x, h0⟩, h1,
    fun u x hx => hK u x fun hm => hx (hKU hm)⟩

/-- The points of the horizontal unit circle have norm one. -/
private theorem norm_eq_one_of_mem {p : E3} (hp : p ∈ horizontalUnitCircle) : ‖p‖ = 1 := by
  obtain ⟨h1, h2⟩ := hp
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, h1, h2]

namespace Link

/-- The complement of a link in space is connected. -/
theorem isPreconnected_compl_image (M : Link) : IsPreconnected M.imageᶜ :=
  isPreconnected_compl_of_subset_curves (I := 𝓡 3) (γ := M.curve) (s := fun _ => Icc 0 1)
    (by simp) (fun i _ _ => ((M.smooth i).of_le (by simp)).contMDiff.contMDiffAt)
    M.isCompact_image.isClosed fun x hx => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, by
        simpa [Int.self_sub_fract, ← Int.self_sub_floor] using
          (M.periodic i).sub_int_mul_eq ⌊t⌋ (x := t)⟩

/-- A disc off a link sits in a ball off the link as the flat one in the ball of radius two. -/
private theorem exists_ball_of_disc (M : Link) {d : ℂ → E3} (hd : ContDiff ℝ ∞ d)
    (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) (hinj : InjOn d (closedBall 0 1))
    (hmiss : ∀ z, ‖z‖ ≤ 1 → d z ∉ M.image) :
    ∃ e : E3 → E3, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e ∧ Injective e ∧ range e ⊆ M.imageᶜ ∧
      PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) e 0 ∧
      e '' (OpenPartialHomeomorph.univBall (0 : E3) 2 ⁻¹' horizontalUnitCircle) =
        d '' sphere 0 1 := by
  obtain ⟨Θ, hcircle, hout⟩ := exists_ambientIsotopy_flatDisc M.isCompact_image.isClosed hd himm
    hinj hmiss
  set b := OpenPartialHomeomorph.univBall (0 : E3) 2
  have hbd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ b := fun v =>
    isLocalDiffeomorphAt_univBall two_pos v
  have hΘ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Θ.invFun 1) :=
    ({ toFun := Θ.invFun 1
       invFun := Θ.toFun 1
       left_inv := Θ.right_inv 1
       right_inv := Θ.left_inv 1
       contMDiff_toFun := (Θ.smooth_inv_at 1).contMDiff
       contMDiff_invFun := (Θ.smooth_at 1).contMDiff } :
      E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3).isLocalDiffeomorph
  have hball : ∀ v, ‖b v‖ < 2 := fun v => mem_ball_zero_iff.1
    (OpenPartialHomeomorph.univBall_target (0 : E3) two_pos ▸ b.map_source
      (OpenPartialHomeomorph.univBall_source (0 : E3) 2 ▸ mem_univ v))
  refine ⟨fun v => Θ.invFun 1 (b v), fun v => (hbd v).comp _ _ (hΘ _), fun v w e => ?_, ?_, ?_,
    ?_⟩
  · have e' := congrArg (Θ.toFun 1) e
    simp only [Θ.right_inv] at e'
    exact b.injOn (by simp [b]) (by simp [b]) e'
  · rintro _ ⟨v, rfl⟩ hm
    have := hout _ hm
    rw [Θ.right_inv] at this
    exact (hball v).not_gt this
  · exact PreservesOrientationAt.comp (g := Θ.invFun 1) (f := b)
      (Θ.symm.preservesOrientationAt_toFun 1 _) (isOrientationPreserving_univBall two_pos 0)
      ((hΘ _).mdifferentiableAt (by simp)) ((hbd 0).mdifferentiableAt (by simp))
  · rw [show (fun v => Θ.invFun 1 (b v)) = Θ.invFun 1 ∘ b from rfl, image_comp,
      image_preimage_eq_inter_range, inter_eq_left.2, ← hcircle, ← image_comp,
      show Θ.invFun 1 ∘ Θ.toFun 1 = id from funext (Θ.left_inv 1), image_id]
    intro x hx
    refine ⟨b.symm x, b.right_inv ?_⟩
    rw [OpenPartialHomeomorph.univBall_target _ two_pos, mem_ball_zero_iff]
    exact (norm_eq_one_of_mem hx).trans_lt one_lt_two

/-- **Split circles are unique.** The edges of two discs off a link are carried to one another by
an ambient isotopy which fixes the link. -/
theorem exists_ambientIsotopy_discs (M : Link) {d d' : ℂ → E3} (hd : ContDiff ℝ ∞ d)
    (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) (hinj : InjOn d (closedBall 0 1))
    (hmiss : ∀ z, ‖z‖ ≤ 1 → d z ∉ M.image) (hd' : ContDiff ℝ ∞ d')
    (himm' : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d' z)) (hinj' : InjOn d' (closedBall 0 1))
    (hmiss' : ∀ z, ‖z‖ ≤ 1 → d' z ∉ M.image) :
    ∃ ψ : AmbientIsotopy, (∀ x ∈ M.image, ψ.toFun 1 x = x) ∧
      ψ.toFun 1 '' (d '' sphere 0 1) = d' '' sphere 0 1 := by
  obtain ⟨e, he, hei, heU, heo, hec⟩ := exists_ball_of_disc M hd himm hinj hmiss
  obtain ⟨e', he', hei', heU', heo', hec'⟩ := exists_ball_of_disc M hd' himm' hinj' hmiss'
  set S := OpenPartialHomeomorph.univBall (0 : E3) 2 ⁻¹' horizontalUnitCircle
  obtain ⟨R, hR⟩ : ∃ R, S ⊆ closedBall 0 R := ⟨1, fun v hv => by
    have h := norm_eq_one_of_mem hv
    rw [OpenPartialHomeomorph.univBall, dif_pos two_pos] at h
    simp [OpenPartialHomeomorph.univUnitBall_apply, OpenPartialHomeomorph.unitBallBall,
      norm_smul] at h
    rw [mem_closedBall_zero_iff]
    have hs : (0 : ℝ) < √(1 + ‖v‖ ^ 2) := by positivity
    rw [abs_of_pos hs, inv_mul_eq_div, ← mul_div_assoc, div_eq_one_iff_eq hs.ne'] at h
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + ‖v‖ ^ 2 by positivity), norm_nonneg v]⟩
  obtain ⟨g, hg, hge⟩ := HandleCalculus.Calculus.exists_isIsotopicToIdIn_balls
    (ι := Unit) M.isCompact_image.isClosed.isOpen_compl M.isPreconnected_compl_image
    (e := fun _ => e) (e' := fun _ => e') (fun _ => he) (fun _ => hei) (fun _ => heU)
    (fun a b hab => absurd (Subsingleton.elim a b) hab) (fun _ => he') (fun _ => hei')
    (fun _ => heU') (fun a b hab => absurd (Subsingleton.elim a b) hab)
    (p := euclideanOrientation 3) (fun _ => ⟨standardOrientation 3, heo, heo'⟩) R
  obtain ⟨ψ, hψ, hfix⟩ := HandleCalculus.exists_ambientIsotopy_of_isIsotopicToIdIn hg
  refine ⟨ψ, fun x hx => hfix 1 x fun h => h hx, ?_⟩
  rw [hψ, ← hec, ← hec', ← image_comp]
  exact image_congr fun v hv => hge () v (hR hv)

/-- The meridians of one component are carried to one another by ambient isotopies which fix the
link. -/
theorem exists_ambientIsotopy_meridians {M : Link} {i : Fin M.numComponents} {c c' : ℝ → E3}
    (h : M.IsMeridian i c) (h' : M.IsMeridian i c') :
    ∃ ψ : AmbientIsotopy, (∀ x ∈ M.image, ψ.toFun 1 x = x) ∧
      ψ.toFun 1 '' range c = range c' := by
  obtain ⟨η, hη, hc⟩ := h
  obtain ⟨η', hη', hc'⟩ := h'
  obtain ⟨G, ρ, hG, hρ, hax, hemb, hav⟩ := M.exists_frameMap i
  obtain ⟨φ, hφ, hφc⟩ := hη.exists_ambientIsotopy hG hax hemb hav hρ
  obtain ⟨φ', hφ', hφc'⟩ := hη'.exists_ambientIsotopy hG hax hemb hav hρ
  refine ⟨φ.trans φ'.symm, fun x hx => ?_, ?_⟩
  · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
    show φ'.invFun 1 (φ.toFun 1 (M.curve k t)) = _
    rw [hφ]
    conv_lhs => rw [← hφ' k t, φ'.left_inv]
  · show (φ'.invFun 1 ∘ φ.toFun 1) '' _ = _
    rw [hc, hc', image_comp, hφc, ← hφc', ← image_comp,
      show φ'.invFun 1 ∘ φ'.toFun 1 = id from funext (φ'.left_inv 1), image_id]

/-- **A split circle with a meridian is unique.** An isotopy of two links is changed so that it
also carries a split circle beside the first with a meridian to such a pair beside the second. -/
theorem exists_ambientIsotopy_pair {A A' : Link} (e : Fin A.numComponents ≃ Fin A'.numComponents)
    (ψ₀ : AmbientIsotopy) (h₀ : ∀ k, ψ₀.toFun 1 '' range (A.curve k) = range (A'.curve (e k)))
    {x x' : ℝ → E3} (hx : A.IsExtraCurve x) (hx' : A'.IsExtraCurve x') {d d' : ℂ → E3}
    (hd : ContDiff ℝ ∞ d) (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z))
    (hinj : InjOn d (closedBall 0 1)) (hmiss : ∀ z, ‖z‖ ≤ 1 → d z ∉ A.image)
    (hrim : range x = d '' sphere 0 1) (hd' : ContDiff ℝ ∞ d')
    (himm' : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d' z)) (hinj' : InjOn d' (closedBall 0 1))
    (hmiss' : ∀ z, ‖z‖ ≤ 1 → d' z ∉ A'.image) (hrim' : range x' = d' '' sphere 0 1)
    {c c' : ℝ → E3} (hc : (A.snoc hx).IsMeridian (Fin.last _) c)
    (hc' : (A'.snoc hx').IsMeridian (Fin.last _) c') :
    ∃ ψ : AmbientIsotopy, (∀ k, ψ.toFun 1 '' range (A.curve k) = range (A'.curve (e k))) ∧
      ψ.toFun 1 '' range x = range x' ∧ ψ.toFun 1 '' range c = range c' := by
  -- the circles
  have hdψ : ∀ z, fderiv ℝ (fun z => ψ₀.toFun 1 (d z)) z =
      (fderiv ℝ (ψ₀.toFun 1) (d z)).comp (fderiv ℝ d z) := fun z =>
    fderiv_comp z ((ψ₀.smooth_at 1).differentiable (by simp) _)
      (hd.differentiable (by simp) _)
  have hψi : ∀ y, Injective (fderiv ℝ (ψ₀.toFun 1) y) := fun y => by
    refine LeftInverse.injective (g := fderiv ℝ (ψ₀.invFun 1) (ψ₀.toFun 1 y)) fun v => ?_
    have h1 := ((ψ₀.smooth_inv_at 1).differentiable (by simp) _).hasFDerivAt.comp y
      ((ψ₀.smooth_at 1).differentiable (by simp) y).hasFDerivAt
    rw [show ψ₀.invFun 1 ∘ ψ₀.toFun 1 = id from funext (ψ₀.left_inv 1)] at h1
    exact DFunLike.congr_fun (h1.unique (hasFDerivAt_id _)) v
  obtain ⟨φ, hφ, hφd⟩ := exists_ambientIsotopy_discs A' (d := fun z => ψ₀.toFun 1 (d z))
    ((ψ₀.smooth_at 1).comp hd)
    (fun z hz => by rw [hdψ]; exact (hψi _).comp (himm z hz))
    ((ψ₀.injective_at 1).comp_injOn hinj) (fun z hz hm => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      obtain ⟨k, rfl⟩ := e.surjective k
      rw [← h₀] at hk
      obtain ⟨y, hy, hye⟩ := hk
      exact hmiss z hz (mem_iUnion.2 ⟨k, ψ₀.injective_at 1 hye ▸ hy⟩))
    hd' himm' hinj' hmiss'
  have hA : ∀ k, (ψ₀.trans φ).toFun 1 '' range (A.curve k) = range (A'.curve (e k)) := fun k => by
    show (φ.toFun 1 ∘ ψ₀.toFun 1) '' _ = _
    rw [image_comp, h₀]
    exact (image_congr fun y hy => hφ y (mem_iUnion.2 ⟨_, hy⟩)).trans (image_id _)
  have hX : (ψ₀.trans φ).toFun 1 '' range x = range x' := by
    show (φ.toFun 1 ∘ ψ₀.toFun 1) '' _ = _
    rw [hrim, hrim', image_comp, ← hφd]
    exact congrArg (φ.toFun 1 '' ·) (image_image _ _ _)
  -- the meridians
  let e' : Fin (A.numComponents + 1) ≃ Fin (A'.numComponents + 1) :=
    finSuccEquivLast.trans ((Equiv.optionCongr e).trans finSuccEquivLast.symm)
  have he' : e' (Fin.last _) = Fin.last _ := by simp [e']
  have hec : ∀ k : Fin A.numComponents, e' k.castSucc = (e k).castSucc := fun k => by simp [e']
  have hM : ∀ k, (ψ₀.trans φ).toFun 1 '' range ((A.snoc hx).curve k) =
      range ((A'.snoc hx').curve (e' k)) := fun k => by
    induction k using Fin.lastCases with
    | last => simp only [Link.snoc, he', Fin.snoc_last, hX]
    | cast k => simp only [Link.snoc, hec, Fin.snoc_castSucc, hA]
  have hmap := hc.map (M' := A'.snoc hx') (ψ₀.trans φ) e' hM
  erw [he'] at hmap
  obtain ⟨χ, hχ, hχc⟩ := exists_ambientIsotopy_meridians hmap hc'
  have hfix : ∀ k y, y ∈ range ((A'.snoc hx').curve k) → χ.toFun 1 y = y := fun k y hy =>
    hχ y (mem_iUnion.2 ⟨k, hy⟩)
  refine ⟨(ψ₀.trans φ).trans χ, fun k => ?_, ?_, ?_⟩
  · show (χ.toFun 1 ∘ (ψ₀.trans φ).toFun 1) '' _ = _
    rw [image_comp, hA]
    refine (image_congr fun y hy => hfix (e k).castSucc y ?_).trans (image_id _)
    simpa [Link.snoc] using hy
  · show (χ.toFun 1 ∘ (ψ₀.trans φ).toFun 1) '' _ = _
    rw [image_comp, hX]
    refine (image_congr fun y hy => hfix (Fin.last _) y ?_).trans (image_id _)
    simpa [Link.snoc] using hy
  · show (χ.toFun 1 ∘ (ψ₀.trans φ).toFun 1) '' _ = _
    rw [← hχc, image_comp, ← range_comp]
    rfl

end Link

end Canon

end
