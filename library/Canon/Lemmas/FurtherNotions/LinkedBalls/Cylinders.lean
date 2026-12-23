/-
Cylinders over linked balls.
-/
import Canon.FoamCategories.Ball.Standard
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.CarriedTo
import Canon.Lemmas.FloerLinks.Ball.ChartExists
import Canon.Lemmas.FloerLinks.Ball.CompositeExists
import Canon.Lemmas.FloerLinks.Ball.StandardForm
import Canon.Lemmas.FloerLinks.BallCoordinates.CobordismCoordinates
import Canon.Lemmas.FloerLinks.BallCoordinates.EndCharts
import Canon.Lemmas.FloerLinks.BallCoordinates.PointOffSurface
import Canon.Lemmas.FloerLinks.BallCoordinates.SphereCharts
import Canon.Lemmas.Knot.Cobordism.TrackOrientation
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherNotions.LinkedBalls.Carried
import Canon.Lemmas.FurtherNotions.LinkedBalls.Quiver

/-!
# Cylinders over linked balls

A cobordism from a linked ball to itself is a cylinder exactly if it reads as the product over a
link of `ℝ³` in coordinates that identify both ends in the same way.  Every linked ball has a
cylinder, whose class is the identity, so every morphism of the category of linked balls is the
class of a cobordism.

## Main results

* `FurtherNotions.LinkedBalls.isCylinder_iff`: cylinders in coordinates.
* `FurtherNotions.LinkedBalls.exists_isCylinder`: every linked ball has a cylinder.
* `FurtherNotions.LinkedBalls.IsCylinder.homMk_eq_id`: its class is the identity.
* `FurtherNotions.LinkedBalls.homMk_eq_of_isCarriedTo`: cobordisms carried to each other have one class.
* `FurtherNotions.LinkedBalls.exists_homMk_eq`: every morphism is the class of a cobordism.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory Set Function Metric Manifold FoamCat AdditionalLemmas.LinkedBalls

noncomputable section

namespace FurtherNotions.LinkedBalls

/-- The space `ℝ³`. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {X Y : BallLink} {c : BallCobordism X X}

/-- A link cobordism with the points of the product over a link has its orientation: the positive
parametrised pieces of the product are positive on it. -/
theorem isPositiveChart_of_carrier_eq {n : ℕ} {K : Knot.Link (𝓡 3) E3 n}
    {S : Knot.LinkCobordism K K} (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ K.carrier)
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E3 × ℝ}
    (hφ : Knot.IsPositiveChart (Knot.LinkCobordism.cylinder K).carrier
      (Knot.LinkCobordism.cylinder K).coframe V φ) :
    Knot.IsPositiveChart S.carrier S.coframe V φ := by
  have hcar : (Knot.LinkCobordism.cylinder K).carrier = S.carrier :=
    Set.ext fun p => (hS p.2 p.1).symm
  refine ⟨hφ.1, hφ.2.1, hφ.2.2.1, hcar ▸ hφ.2.2.2.1, fun v hv => ?_⟩
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 (hφ.mapsTo hv)
  have hK : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => K i p.2 := fun i =>
    (K.contMDiff i).contDiff.comp contDiff_snd
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => (K i q.1, q.2) :=
    ((K.contMDiff i).contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hgv : (K i s, (φ v).2) = φ v := Prod.ext hs rfl
  obtain ⟨m, hm⟩ := hφ.exists_wedge_eq_mul (Φ := fun q : ℝ × ℝ => (K i q.1, q.2))
    (q := (s, (φ v).2)) (hg.differentiable (by simp) _)
    (Filter.Eventually.of_forall fun q => mem_iUnion.2 ⟨i, q.1, rfl⟩) hv hgv
  have h1 := Knot.LinkCobordism.wedge_coframe_traceMap_pos (Knot.LinkCobordism.cylinder K)
    (Φ := fun _ => K) hK (fun _ _ => Iff.rfl) (fun _ _ => rfl) i (s, (φ v).2)
  have h2 := Knot.LinkCobordism.wedge_coframe_traceMap_pos S (Φ := fun _ => K) hK hS
    (fun _ _ => rfl) i (s, (φ v).2)
  rw [hm, hgv] at h1 h2
  exact (mul_pos_iff_of_pos_left ((mul_pos_iff_of_pos_right (hφ.2.2.2.2 v hv)).1 h1)).1 h2

/-- A product over a link of `ℝ³`, read in product coordinates, consists of the segments over the
link. -/
theorem mem_surface_iff_of_isCobordismInCoordinates {Θ : sphere (0 : E4) 1 × ℝ → X.space}
    {τ : E3 → sphere (0 : E4) 1} {K : Knot.Link (𝓡 3) E3 X.numComponents}
    (h : c.IsCobordismInCoordinates Θ τ (Knot.LinkCobordism.cylinder K)) (p : sphere (0 : E4) 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Θ (p, t) ∈ c.surface.carrier ↔ Θ (p, 1) ∈ X.link.carrier := by
  obtain ⟨⟨-, -, -, -, -, -, ε, hε, h7⟩, ⟨q, hq, hqc⟩, -, -, h8, -⟩ := h
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [← (h7 p 1 hone).2 (by linarith)]
  by_cases hp : p = q
  · rw [hp]
    exact iff_of_false (hqc t ht) (hqc 1 hone)
  · obtain ⟨x, rfl⟩ := hq.2.2.1.ge hp
    exact (h8 x t ht).symm.trans (h8 x 1 hone)

/-- The coordinates of a cylinder are product coordinates. -/
theorem IsCylinder.exists_isAnnulusChart {framed : Bool} {c : BallCobordism X X framed}
    (h : IsCylinder c) : ∃ Θ : sphere (0 : E4) 1 × ℝ → X.space, c.unframe.IsAnnulusChart Θ ∧
      (∀ p, Θ (p, 0) = c.embedding (Θ (p, 1))) ∧
      (∀ p, ∀ t ∈ Icc (0 : ℝ) 1, Θ (p, t) ∈ c.surface.carrier ↔ Θ (p, 1) ∈ X.link.carrier) ∧
      ∀ v, tangentMap (𝓡 3) (𝓡∂ 4) (fun p => Θ (p, 1)) v ∈ c.outer → ∀ t ∈ Icc (0 : ℝ) 1,
        tangentMap (𝓡 3) (𝓡∂ 4) (fun p => Θ (p, t)) v ∈ c.framing := by
  obtain ⟨Θ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨Θ, ⟨h1, h2, h3, h4, h5, ?_, 1, one_pos,
    fun p t ht => ⟨fun _ => (h7 p t ht).trans ?_, fun _ => h7 p t ht⟩⟩, h6, h7, h8⟩
  · rw [← show range (fun p => Θ (p, 1)) = (𝓡∂ 4).boundary X.space from h5.2.2.1, ← range_comp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
      obtain rfl : t = 0 := ht
      exact ⟨p, (h6 p).symm⟩
    · rintro _ ⟨p, rfl⟩
      exact ⟨(p, 0), ⟨mem_univ _, rfl⟩, h6 p⟩
  · rw [h6]
    exact (c.injective_embedding'.mem_set_image).symm

/-- **Cylinders in coordinates.**  A cobordism is a cylinder exactly if it is the product over a
link of `ℝ³` in product coordinates that identify both ends in the same way. -/
theorem isCylinder_iff : IsCylinder c ↔
    ∃ (Θ : sphere (0 : E4) 1 × ℝ → X.space) (τ : E3 → sphere (0 : E4) 1)
      (K : Knot.Link (𝓡 3) E3 X.numComponents),
      c.IsCobordismInCoordinates Θ τ (Knot.LinkCobordism.cylinder K) ∧
        ∀ p, Θ (p, 0) = c.embedding (Θ (p, 1)) := by
  constructor
  · intro h
    obtain ⟨Θ, hΘ, h6, h7, -⟩ := h.exists_isAnnulusChart
    replace hΘ : c.IsAnnulusChart Θ := hΘ
    obtain ⟨q, hq⟩ := FloerLinks.Ball.exists_point_off_surface hΘ
    obtain ⟨τ, hτ⟩ := FloerLinks.Ball.exists_isSphereChart q
    obtain ⟨-, b, -, -, -, hb⟩ := FloerLinks.Ball.exists_endCharts hΘ hτ hq
    obtain ⟨S, -, -, hK, hK', hS, hF⟩ := FloerLinks.Ball.exists_isCobordismInCoordinates hΘ hτ hq
      (c := b) (fun x => by rw [hb, h6]) hb
    have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    obtain ⟨ε, hε, htop⟩ := S.top'
    obtain ⟨ε', hε', hbot⟩ := S.bottom'
    have hc : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, x ∈ b.link.carrier ↔ Θ (τ x, t) ∈ c.surface.carrier :=
      fun x t ht => ((htop 1 (by linarith)).1 x).symm.trans
        ((hS x 1 hone).trans ((h7 _ 1 hone).trans (h7 _ t ht).symm))
    refine ⟨Θ, τ, b.link, ⟨hΘ, ⟨q, hτ, hq⟩, hK, hK', hc, fun V φ hφ => hF V φ
      (isPositiveChart_of_carrier_eq (fun t x => ?_) hφ)⟩, h6⟩
    rcases lt_or_ge t 0 with ht | ht
    · exact (hbot t (by linarith)).1 x
    rcases lt_or_ge 1 t with ht' | ht'
    · exact (htop t (by linarith)).1 x
    · exact (hS x t ⟨ht, ht'⟩).trans (hc x t ⟨ht, ht'⟩).symm
  · rintro ⟨Θ, τ, K, h, h6⟩
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := h.1
    exact ⟨Θ, h1, h2, h3, h4, h5, h6, fun p t => mem_surface_iff_of_isCobordismInCoordinates h p,
      by simp⟩

/-- A link cobordism of space that is a product, placed in the shell under one identification of
the ball with the unit ball, is a cylinder. -/
theorem isCylinder_of_isStandard {φ : E4 → X.space} {K : Knot.Link (𝓡 3) E3 X.numComponents}
    (h : c.IsStandard φ φ (Knot.LinkCobordism.cylinder K)) : IsCylinder c :=
  isCylinder_iff.2 ⟨_, _, K, h.2.2.2, fun p => by
    simpa using (h.2.2.1 p (sphere_subset_closedBall p.2)).symm⟩

/-- A parametrisation by the unit ball may be turned. -/
theorem isBallParametrization_comp {φ : E4 → X.space}
    (h : IsBallParametrization X.orientation φ) {R : E4 ≃ₗᵢ[ℝ] E4}
    (hR : 0 < LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4)) :
    IsBallParametrization X.orientation (φ ∘ R) := by
  have hB : ∀ x, R x ∈ closedBall (0 : E4) 1 ↔ x ∈ closedBall (0 : E4) 1 := fun x => by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, R.norm_map]
  have hRd : ∀ x, HasMFDerivWithinAt (𝓡 4) (𝓡 4) R (closedBall 0 1) x
      (R.toContinuousLinearEquiv : E4 →L[ℝ] E4) := fun x =>
    (R.toContinuousLinearEquiv : E4 →L[ℝ] E4).hasMFDerivAt.hasMFDerivWithinAt
  refine ⟨h.1.comp R.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn fun x => (hB x).2,
    fun x hx y hy e => R.injective (h.2.1 ((hB x).2 hx) ((hB y).2 hy) e), ?_, fun x hx => ?_⟩
  · rw [image_comp, show R '' closedBall (0 : E4) 1 = closedBall 0 1 from Set.ext fun y =>
      ⟨fun ⟨x, hx, e⟩ => e ▸ (hB x).2 hx, fun hy => ⟨R.symm y, (hB _).1 (by simpa using hy),
        R.apply_symm_apply y⟩⟩]
    exact h.2.2.1
  · have hd := ((FloerLinks.Ball.mdifferentiableWithinAt_ball h
      ((hB x).2 hx)).hasMFDerivWithinAt.comp x (hRd x) fun y => (hB y).2).mfderivWithin
      (FloerLinks.Ball.uniqueMDiff_ball hx)
    refine (congrArg (IsPositiveFrame X.orientation (φ (R x))) (funext fun i =>
      DFunLike.congr_fun hd (EuclideanSpace.single i (1 : ℝ)))).mpr
      ((FloerLinks.Ball.isPositiveFrame_iff_det_pos h ((hB x).2 hx)
        fun i => R (EuclideanSpace.single i (1 : ℝ))).2 ?_)
    have e := FloerLinks.Ball.stdBasis.det_comp (R.toLinearEquiv : E4 →ₗ[ℝ] E4)
      FloerLinks.Ball.stdBasis
    rw [Module.Basis.det_self, mul_one] at e
    refine hR.trans_eq (e.symm.trans (congrArg _ (funext fun i => ?_)))
    exact congrArg R (by simp)

/-- Every linked ball has a product over a link of space that is placed in the shell. -/
theorem exists_isStandard_cylinder (X : BallLink) :
    ∃ (φ : E4 → X.space) (K : Knot.Link (𝓡 3) E3 X.numComponents) (c : BallCobordism X X),
      c.IsStandard φ φ (Knot.LinkCobordism.cylinder K) := by
  obtain ⟨c₀⟩ := FloerLinks.Ball.nonempty_linkChart X
  obtain ⟨φ, h⟩ := X.exists_parametrization'
  obtain ⟨v, hv⟩ := FloerLinks.Ball.exists_sphere_eq h c₀.isChart'.1
  have hR := FloerLinks.Ball.det_poleRot v
  obtain ⟨c, hp, hf⟩ := FloerLinks.Ball.exists_linkChart X _ _
    (FloerLinks.Ball.isChart_rotatedChart h hR (by
      rw [FloerLinks.Ball.poleRot_pole, hv]
      exact c₀.isChart'.2.1))
  have hs : c.IsStandard (φ ∘ FloerLinks.Ball.poleRot v) :=
    ⟨isBallParametrization_comp h hR, hp, congrFun hf⟩
  exact ⟨_, _, FloerLinks.Ball.exists_isStandard hs hs (Knot.LinkCobordism.cylinder c.link)⟩

/-- **Every linked ball has a cylinder.** -/
theorem exists_isCylinder (X : BallLink) : ∃ c : BallCobordism X X, IsCylinder c := by
  obtain ⟨φ, K, c, hc⟩ := exists_isStandard_cylinder X
  exact ⟨c, isCylinder_of_isStandard hc⟩

/-- A cylinder stays one when the ball that is glued in is first moved by a diffeomorphism that
fixes its boundary. -/
theorem IsCylinder.exists_precomp {framed : Bool} {c : BallCobordism X X framed} (h : IsCylinder c)
    {T : X.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X.space} (hT : X.orientation.Preserves X.orientation T)
    (hb : ∀ x ∈ (𝓡∂ 4).boundary X.space, T x = x) :
    ∃ c' : BallCobordism X X framed, IsCylinder c' ∧ c'.embedding = c.embedding ∘ T ∧
      c'.surface = c.surface ∧ c'.framing = c.framing ∧ c'.inner = c.inner ∧
      c'.outer = c.outer := by
  have hl : ∀ i t, T (X.link i t) = X.link i t := fun i t =>
    hb _ (X.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩))
  have hi : (c.embedding ∘ T) '' (𝓡∂ 4).interior X.space =
      c.embedding '' (𝓡∂ 4).interior X.space := by
    rw [image_comp, T.image_interior (by simp)]
  have hbd : (c.embedding ∘ T) '' (𝓡∂ 4).boundary X.space =
      c.embedding '' (𝓡∂ 4).boundary X.space := by
    rw [image_comp, T.image_boundary (by simp)]
  have he : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (c.embedding ∘ T) := c.contMDiff_embedding'.comp T.contMDiff
  have hn := c.isFraming_image he (Diffeomorph.refl _ _ _) (fun _ _ => rfl) fun x hx =>
    congrArg c.embedding (hb x hx).symm
  let c' : BallCobordism X X framed :=
    { embedding := c.embedding ∘ T
      contMDiff_embedding' := he
      injective_embedding' := c.injective_embedding'.comp T.injective
      preserves_embedding' := fun x => (c.preserves_embedding' _).comp (hT x)
        ((c.contMDiff_embedding' _).mdifferentiableAt (by simp))
        ((T.contMDiff x).mdifferentiableAt (by simp))
      range_subset_interior' := (range_comp_subset_range _ _).trans c.range_subset_interior'
      surface := c.surface
      surface_subset' := hi ▸ c.surface_subset'
      boundary_eq' := c.boundary_eq'.trans (congrArg (_ ∪ ·) (image_congr fun x hx =>
        congrArg c.embedding (hb x (X.link_subset_boundary' hx)).symm))
      collar_outer' := hi ▸ c.collar_outer'
      collar_inner' := by
        rw [hi, hbd, show (fun i t => (c.embedding ∘ T) (X.link i t)) =
          fun i t => c.embedding (X.link i t) from funext fun i => funext fun t =>
            congrArg c.embedding (hl i t)]
        exact c.collar_inner'
      inner := c.inner
      outer := c.outer
      framing := c.framing
      isFraming' := by cases framed <;> simpa using hn }
  obtain ⟨Θ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨c', ⟨Θ, h1, h2, h3, h4.trans (congrArg compl hi.symm), h5, fun p => (h6 p).trans
    (congrArg c.embedding (hb _ (h5.2.2.1 ▸ mem_range_self (f := fun p => Θ (p, 1)) p)).symm), h7,
    h8⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- **Cobordisms carried to each other have a common composite with cylinders**: to glue a cylinder
to the first is to glue another one, the same surface with the ball moved that is glued in, to the
second. -/
theorem exists_isCylinder_isComposite {framed : Bool} {f g : BallCobordism X Y framed}
    (h : IsCarriedTo f g) {e : BallCobordism Y Y framed} (he : IsCylinder e)
    {k : BallCobordism X Y framed} (hk : k.IsComposite f e) :
    ∃ e' : BallCobordism Y Y framed, IsCylinder e' ∧ e'.inner = e.inner ∧ e'.outer = e.outer ∧
      k.IsComposite g e' := by
  obtain ⟨U, ψ, -, hbU, hψ, hfg, hc, hfr, hn⟩ := h
  have hψo : Y.orientation.Preserves Y.orientation (ψ 1) :=
    Y.orientation.preserves_of_diffeomorph_family ψ hψ.1 (Diffeomorph.ext hψ.2.1) 1
  obtain ⟨e', he', hee, hes, hen, hi, ho⟩ := he.exists_precomp (T := (ψ 1).symm)
    hψo.diffeomorph_symm fun y hy => by
      rw [← hψ.2.2 1 y (hbU hy), Diffeomorph.symm_apply_apply, hψ.2.2 1 y (hbU hy)]
  have hev : ∀ y, e'.embedding (ψ 1 y) = e.embedding y := fun y => by
    rw [hee, comp_apply, Diffeomorph.symm_apply_apply]
  obtain ⟨W, V, φ, χ, hW, hfW, hφ, hV, hbV, hχ, hke, hkc, hkf, hkn⟩ := hk
  -- the straightening of the middle ball, moved along
  let φ' : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space := fun t => ((ψ 1).symm.trans (φ t)).trans (ψ 1)
  have hφ' : (fun y => e'.embedding (φ' 1 y)) ∘ ψ 1 = fun y => e.embedding (φ 1 y) :=
    funext fun y => by
      show e'.embedding (ψ 1 (φ 1 ((ψ 1).symm (ψ 1 y)))) = _
      rw [Diffeomorph.symm_apply_apply, hev]
  have hs : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ fun y => e'.embedding (φ' 1 y) :=
    e'.contMDiff_embedding'.comp (φ' 1).contMDiff
  refine ⟨e', he', hi, ho, ψ 1 '' W, V, φ', χ, ?_, ?_, ?_, hV, hbV, ?_, fun x => ?_, ?_, ?_, ?_⟩
  · exact (ψ 1).toHomeomorph.isOpenMap _ hW
  · rintro _ ⟨x, rfl⟩
    exact ⟨f.embedding x, hfW (mem_range_self x), hfg x⟩
  · refine ⟨(ψ 1).contMDiff.comp (hφ.1.comp (contMDiff_fst.prodMk
      ((ψ 1).symm.contMDiff.comp contMDiff_snd))), fun y => ?_, fun t y hy => ?_⟩
    · exact (congrArg (ψ 1) (hφ.2.1 _)).trans ((ψ 1).apply_symm_apply y)
    · refine (congrArg (ψ 1) (hφ.2.2 t _ ?_)).trans ((ψ 1).apply_symm_apply y)
      rcases hy with ⟨w, hw, rfl⟩ | hy
      · exact Or.inl (mem_of_eq_of_mem ((ψ 1).symm_apply_apply w) hw)
      · have hyb := hψ.2.2 1 y (hbU hy)
        exact Or.inr (((ψ 1).symm_apply_apply y).symm.trans (congrArg (ψ 1).symm hyb) ▸ hy)
  · refine ⟨hχ.1, hχ.2.1, fun t y hy => hχ.2.2 t y (hy.imp_right ?_)⟩
    rintro ⟨b, hb, rfl⟩
    exact ⟨b, hb, (hev b).symm.trans (congrArg e'.embedding (hψ.2.2 1 b (hbU hb)))⟩
  · rw [hke, ← hfg, hev]
  · rw [hkc, hes, ← hc, ← image_comp, hφ']
  · rw [hkf, hes, ← hfr, image_frames_comp hs (ψ 1).contMDiff, hφ']
  · rw [hkn, hen, ← hn, image_framing_comp hs (ψ 1).contMDiff, hφ']

/-- Cobordisms without framings that are carried to each other have a common composite with
cylinders. -/
theorem exists_isComposite_of_isCarriedTo {f g : BallCobordism X Y} (h : IsCarriedTo f g) :
    ∃ (e e' : BallCobordism Y Y) (k : BallCobordism X Y), IsCylinder e ∧ IsCylinder e' ∧
      k.IsComposite f e ∧ k.IsComposite g e' := by
  obtain ⟨e, he⟩ := exists_isCylinder Y
  obtain ⟨k, hk⟩ := FloerLinks.LinkedBall.exists_isComposite f e
  obtain ⟨e', he', -, -, hk'⟩ := exists_isCylinder_isComposite h he hk
  exact ⟨e, e', k, he, he', hk, hk'⟩

section Classes

variable {V : Type 1} [Quiver V] {ball : V → BallLink} {framed : Bool}
  {N : ∀ A : V, Set (TangentBundle (𝓡∂ 4) (ball A).space)}
  {cob : ∀ {A B : V}, (A ⟶ B) → BallCobordism (ball A) (ball B) framed} {A B C : V}

/-- The class of a composite is the composite of the classes. -/
theorem map_toPath_comp_eq_of_isComposite {a : A ⟶ B} {b : B ⟶ C} {c : A ⟶ C}
    (h : (cob c).IsComposite (cob a) (cob b)) :
    (Quotient.functor (BallRel cob)).map a.toPath ≫ (Quotient.functor (BallRel cob)).map b.toPath =
      (Quotient.functor (BallRel cob)).map c.toPath :=
  ((Quotient.functor (BallRel cob)).map_comp _ _).symm.trans
    (CategoryTheory.Quotient.sound _ (BallRel.composite h))

/-- **The class of a cylinder is the identity.** -/
theorem map_toPath_eq_id {c : A ⟶ A} (h : IsCylinder (cob c)) :
    (Quotient.functor (BallRel cob)).map c.toPath = 𝟙 _ :=
  (CategoryTheory.Quotient.sound _ (BallRel.cylinder h)).trans
    ((Quotient.functor (BallRel cob)).map_id A)

/-- **Cobordisms carried to each other have one class.**  An isotopy of the outer ball that is fixed
near its boundary sphere may move the inner ball: with suitable cylinders outside, both cobordisms
have the same composite. -/
theorem IsQuiverOfCobordisms.map_toPath_eq_of_isCarriedTo (hV : IsQuiverOfCobordisms N cob)
    {a b : A ⟶ B} (h : IsCarriedTo (cob a) (cob b)) :
    (Quotient.functor (BallRel cob)).map a.toPath =
      (Quotient.functor (BallRel cob)).map b.toPath := by
  obtain ⟨e, he⟩ := hV.exists_isCylinder B
  obtain ⟨k, hk⟩ := hV.exists_isComposite a e
  obtain ⟨c, hc, hi, ho, hk'⟩ := exists_isCylinder_isComposite h he hk
  obtain ⟨e', rfl⟩ := hV.exists_eq c (hi.trans (hV.inner_eq e)) (ho.trans (hV.outer_eq e))
  have h1 := map_toPath_comp_eq_of_isComposite hk
  have h2 := map_toPath_comp_eq_of_isComposite hk'
  rw [map_toPath_eq_id he, Category.comp_id] at h1
  rw [map_toPath_eq_id hc, Category.comp_id] at h2
  exact h1.trans h2.symm

/-- **Every morphism of the category of linked balls is the class of a cobordism.** -/
theorem IsQuiverOfCobordisms.exists_map_toPath_eq (hV : IsQuiverOfCobordisms N cob)
    (m : (Quotient.functor (BallRel cob)).obj A ⟶ (Quotient.functor (BallRel cob)).obj B) :
    ∃ a : A ⟶ B, (Quotient.functor (BallRel cob)).map a.toPath = m := by
  let Q := Quotient.functor (BallRel cob)
  obtain ⟨c, hc⟩ := hV.exists_isCylinder A
  obtain ⟨p, rfl⟩ := Q.map_surjective m
  have key : ∀ {B : V} (p : Quiver.Path A B), ∃ a : A ⟶ B,
      Q.map a.toPath = Q.map (X := A) (Y := B) p := fun p => by
    induction p with
    | nil => exact ⟨c, (map_toPath_eq_id hc).trans (Q.map_id A).symm⟩
    | @cons B D p b ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨k, hk⟩ := hV.exists_isComposite a b
      refine ⟨k, ?_⟩
      rw [← map_toPath_comp_eq_of_isComposite hk, ha]
      exact (Q.map_comp (X := A) (Y := B) (Z := D) p b.toPath).symm
  exact key p

end Classes

/-- The linked balls and their cobordisms without framings. -/
theorem isQuiverOfCobordisms_ballLink :
    IsQuiverOfCobordisms (V := BallLink) (ball := id) (fun _ => ∅) fun f => f where
  inner_eq a := a.isFraming'.1
  outer_eq a := a.isFraming'.2.1
  exists_eq f _ _ := ⟨f, rfl⟩
  exists_isComposite f g := FloerLinks.LinkedBall.exists_isComposite f g
  exists_isCylinder := exists_isCylinder

/-- The class of a cylinder without framings is the identity. -/
theorem IsCylinder.homMk_eq_id (h : IsCylinder c) : BallCat.homMk c = 𝟙 (⟨X⟩ : BallCat) :=
  map_toPath_eq_id (V := BallLink) (ball := id) (cob := fun f => f) h

/-- Cobordisms without framings that are carried to each other have one class. -/
theorem homMk_eq_of_isCarriedTo {f g : BallCobordism X Y} (h : IsCarriedTo f g) :
    BallCat.homMk f = BallCat.homMk g :=
  isQuiverOfCobordisms_ballLink.map_toPath_eq_of_isCarriedTo h

/-- Every morphism between linked balls without framings is the class of a cobordism. -/
theorem exists_homMk_eq (m : (⟨X⟩ : BallCat) ⟶ ⟨Y⟩) :
    ∃ f : BallCobordism X Y, BallCat.homMk f = m :=
  isQuiverOfCobordisms_ballLink.exists_map_toPath_eq m

end FurtherNotions.LinkedBalls

end
