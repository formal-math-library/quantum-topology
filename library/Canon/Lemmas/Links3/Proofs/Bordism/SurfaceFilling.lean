/-
Fillings of a surface with a map to the circle are null-bordisms over the circle.
-/
import Canon.Lemmas.Bordism.InteriorEnd
import Canon.Lemmas.Bordism.OpenSurgery.LevelEnd
import Canon.Lemmas.Bordism.Unoriented.Collar
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Interior
import Canon.Lemmas.CassonGordon.Filling.Basic
import Canon.Lemmas.CassonGordon.Filling.Direction
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Published3.Bordism.SingularNullBordism

/-!
# Fillings of surfaces over the circle

A filling of a closed oriented surface `F` with a map `f` to the circle
(`Knot.CassonGordon.CircleFilling`) is an open 3-manifold with an end `ℝ × F` and a smooth map to
the circle which is `f` along the end.  A null-bordism of `f` over the circle
(`Published3.SingularNullBordism`) is a compact 3-manifold with boundary `F` and a continuous map to
the circle which is `f` on the boundary.  The null-bordisms are the fillings without their open
ends `(0, ∞) × F`, up to homotopies of the maps relative to the boundary.

## Main definitions and results

* `Published3.Links.SurfaceFilling.IsCore`: a bordism is a filling without its open end.
* `Published3.Links.SurfaceFilling.exists_singularNullBordism`: the null-bordism of a filling.
* `Published3.Links.SurfaceFilling.exists_circleFilling`: the filling of a null-bordism.
-/

open BordismB Function Knot.CassonGordon Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.SurfaceFilling

variable {F : ClosedOrientedManifold 2} {f : C(F.carrier, Circle)}
  {W : BordismB (ClosedOrientedManifold.empty 2) F}

/-- The bordism `W` is, by the map `j`, the part of the filling `C` off the open end. -/
structure IsCore (C : CircleFilling F.orientation f)
    (W : BordismB (ClosedOrientedManifold.empty 2) F) (j : W.carrier → C.space) : Prop where
  injective : Injective j
  contMDiff : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ j
  range_eq : range j = (C.collar '' (Ioi 0 ×ˢ univ))ᶜ
  isLocalDiffeomorphAt : ∀ w ∈ (𝓡∂ 3).interior W.carrier, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ j w
  preservesAt : ∀ w ∈ (𝓡∂ 3).interior W.carrier, W.orientation.PreservesAt C.orientation j w
  apply_outEnd : ∀ y, j (W.outEnd y) = C.collar (0, y)

/-- **A filling without its open end is a null-bordism.** -/
theorem exists_singularNullBordism (C : CircleFilling F.orientation f) :
    ∃ (S : SingularNullBordism f) (j : S.bordism.carrier → C.space),
      IsCore C S.bordism j ∧ ∀ w, S.map w = C.map (j w) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 + 1))) C.space := C.chartedSpace
  have : IsManifold (𝓡 (2 + 1)) ∞ C.space := C.isManifold
  have : IsManifold (𝓡 (2 + 1)) 1 C.space := IsManifold.of_le (n := ∞) (by simp)
  let ι : C.space ≃ₘ^∞⟮𝓡 (2 + 1), 𝓡∂ (2 + 1)⟯ Manifold.OverHalfSpace (2 + 1) C.space :=
    Manifold.OverHalfSpace.diffeomorph (2 + 1) C.space ∞
  have : T2Space (Manifold.OverHalfSpace (2 + 1) C.space) :=
    ι.symm.toHomeomorph.isEmbedding.t2Space
  obtain ⟨oX, hoX, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞)
    (by simp) C.orientation ι
  have hinj := C.isOpenEmbedding_collar.injective
  let β : ℝ × F.carrier → Manifold.OverHalfSpace (2 + 1) C.space := fun p =>
    ι (C.collar (-p.1, p.2))
  have hd : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (ι ∘ C.collar) p :=
    fun p => (C.isLocalDiffeomorph_collar p).comp _ _ (ι.isLocalDiffeomorph _)
  have ho : ∀ p, (Manifold.lineOrientation.prod F.orientation).PreservesAt oX (ι ∘ C.collar) p :=
    fun p => (hoX _).comp (C.preserves_collar p) (ι.mdifferentiable (by simp) _)
      ((C.isLocalDiffeomorph_collar p).mdifferentiableAt (by simp))
  have hβ : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ β p := fun p =>
    (((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph p.1).prodMap
      ((Diffeomorph.refl (𝓡 2) F.carrier ∞).isLocalDiffeomorph p.2)).comp _ _ (hd _)
  have hβi : Injective β := fun p q h => by
    have h' := Prod.ext_iff.1 (hinj (ι.injective h))
    exact Prod.ext (neg_injective h'.1) h'.2
  have hP : ∀ p : ℝ × F.carrier,
      β p ∈ ι '' (C.collar '' (Ioi 0 ×ˢ univ))ᶜ ↔ 0 ≤ p.1 := fun p => by
    refine (Injective.mem_set_image (f := ι) ι.injective).trans ?_
    rw [mem_compl_iff, hinj.mem_set_image]
    exact ⟨fun h => not_lt.1 fun h0 => h ⟨neg_pos.2 h0, trivial⟩,
      fun h h0 => (neg_pos.1 (show 0 < -p.1 from h0.1)).not_ge h⟩
  have hfr : frontier (ι '' (C.collar '' (Ioi 0 ×ˢ univ))ᶜ) ⊆ β '' {p | p.1 = 0} := by
    have hU : IsOpen (ι '' (C.collar '' (Ioi 0 ×ˢ univ))) :=
      ι.toHomeomorph.isOpenMap _
        (C.isOpenEmbedding_collar.isOpenMap _ (isOpen_Ioi.prod isOpen_univ))
    have hC : IsClosed (ι '' (C.collar '' (Ici 0 ×ˢ univ))) :=
      ι.toHomeomorph.isClosedMap _ (C.isClosed_collar 0)
    rw [image_compl_eq (f := ι) ι.bijective, frontier_compl, hU.frontier_eq]
    rintro x ⟨hx, hx'⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := closure_minimal
      (image_mono (image_mono (prod_mono Ioi_subset_Ici_self subset_rfl))) hC hx
    have hp0 : p.1 = 0 := le_antisymm (not_lt.1 fun h => hx' ⟨_, ⟨p, ⟨h, trivial⟩, rfl⟩, rfl⟩) hp.1
    refine ⟨p, hp0, ?_⟩
    show ι (C.collar (-p.1, p.2)) = ι (C.collar p)
    rw [hp0, neg_zero, ← hp0]
  obtain ⟨W, j, hj, hji, hjr, hjd, -, ε, hε, -, hjout⟩ :=
    exists_of_bicollars oX (ClosedOrientedManifold.empty 2) F (fun p => isEmptyElim p.2) β
      (ι '' (C.collar '' (Ioi 0 ×ˢ univ))ᶜ) one_pos ((C.isCompact_core 0).image ι.continuous)
      (fun x _ => BoundarylessManifold.isInteriorPoint) (fun p => isEmptyElim p.2) (fun p _ => hβ p)
      (fun p => isEmptyElim p.2) hβi.injOn (disjoint_left.2 fun x ⟨p, _⟩ => isEmptyElim p.2)
      (fun p => isEmptyElim p.2)
      (fun p _ => Manifold.Orientation.PreservesAt.halfCollar_neg (ho _)
        ((hd _).mdifferentiableAt (by simp)))
      (fun p => isEmptyElim p.2) (fun p _ => hP p) (hfr.trans subset_union_right)
  have hout : ∀ y, ι.symm (j (W.outEnd y)) = C.collar (0, y) := fun y => by
    refine (congrArg ι.symm (hjout (Manifold.halfLineMk 0, y)
      (by simpa [Manifold.halfLineMk] using hε))).trans ((ι.symm_apply_apply _).trans ?_)
    simp [Manifold.halfLineMk]
  refine ⟨⟨W, ⟨C.map ∘ ι.symm ∘ j, C.contMDiff_map.continuous.comp
    (ι.symm.continuous.comp hj.continuous)⟩, ?_⟩, ι.symm ∘ j, ⟨ι.symm.injective.comp hji,
    ι.symm.contMDiff.comp hj, ?_, fun w hw => (hjd w hw).1.comp _ _ (ι.symm.isLocalDiffeomorph _),
    fun w hw => ?_, hout⟩, fun w => rfl⟩
  · ext y
    exact congrArg Subtype.val ((congrArg C.map (hout y)).trans (C.map_collar _))
  · rw [range_comp, hjr, ← image_comp]
    convert image_id _
    ext x
    exact ι.symm_apply_apply x
  · refine Manifold.Orientation.PreservesAt.of_comp_left (g := ι) (hoX _) ?_
      (ι.mdifferentiable (by simp) _)
      (((ι.symm.contMDiff.comp hj).mdifferentiable (by simp)) w)
    rw [show ι ∘ ι.symm ∘ j = j from funext fun w => ι.apply_symm_apply _]
    exact (hjd w hw).2

/-- A map to the circle which is smooth near a closed set is homotopic to a smooth map, relative to
the closed set. -/
theorem exists_contMDiff_homotopicRel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] (v : C(M, Circle)) {K U : Set M} (hK : IsClosed K) (hU : U ∈ 𝓝ˢ K)
    (hv : ContMDiffOn I (𝓡 1) ∞ v U) :
    ∃ g : C(M, Circle), ContMDiff I (𝓡 1) ∞ g ∧ v.HomotopicRel g K := by
  have hvc : Continuous fun x => (v x : ℂ) := continuous_subtype_val.comp v.continuous
  obtain ⟨g, hg, hgK, -⟩ := hvc.exists_contMDiff_approx_and_eqOn I ⊤ (ε := fun _ => (1 : ℝ))
    continuous_const (fun _ => one_pos) hK hU
    (Manifold.contMDiff_circle_coe.comp_contMDiffOn hv)
  have hne : ∀ (t : ℝ) (x : M), 0 ≤ t → t ≤ 1 → (1 - (t : ℂ)) * (v x : ℂ) + t * g x ≠ 0 := by
    intro t x h0 h1 h
    have h2 : (v x : ℂ) = (t : ℂ) * ((v x : ℂ) - g x) := by linear_combination h
    have h3 := congrArg (‖·‖) h2
    simp only [Circle.norm_coe, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0] at h3
    have h4 : dist (g x) ((v x : Circle) : ℂ) < 1 := hg x
    rw [dist_comm, dist_eq_norm] at h4
    nlinarith [norm_nonneg ((v x : ℂ) - g x)]
  have hgne : ∀ x, g x ≠ 0 := fun x h => hne 1 x zero_le_one le_rfl (by simp [h])
  have hgs : ContMDiff I (𝓡 1) ∞ fun x => Complex.circleArg (g x) := fun x =>
    (Complex.contMDiffAt_circleArg (hgne x)).comp x (g.contMDiff x)
  have hgc : Continuous g := g.contMDiff.continuous
  refine ⟨⟨fun x => Complex.circleArg (g x), hgs.continuous⟩, hgs,
    ⟨{ toFun := fun p =>
        Complex.circleArg ((1 - ((p.1 : ℝ) : ℂ)) * (v p.2 : ℂ) + ((p.1 : ℝ) : ℂ) * g p.2)
       continuous_toFun := continuous_iff_continuousAt.2 fun p =>
        ContinuousAt.comp (g := Complex.circleArg)
          (Complex.continuousAt_circleArg (hne _ _ p.1.2.1 p.1.2.2))
          (by fun_prop : Continuous fun p : unitInterval × M =>
            (1 - ((p.1 : ℝ) : ℂ)) * (v p.2 : ℂ) + ((p.1 : ℝ) : ℂ) * g p.2).continuousAt
       map_zero_left := fun x => by simp [Complex.circleArg_coe]
       map_one_left := fun x => by simp
       prop' := fun t x hx => ?_ }⟩⟩
  show Complex.circleArg ((1 - ((t : ℝ) : ℂ)) * (v x : ℂ) + ((t : ℝ) : ℂ) * g x) = v x
  rw [hgK hx, ← add_mul, sub_add_cancel, one_mul, Complex.circleArg_coe]

/-- The twist of the collar by a continuous function. -/
def twist (W : BordismB (ClosedOrientedManifold.empty 2) F) {φ : ℝ → ℝ} (hφ : Continuous φ) {R : ℝ}
    (hR : ∀ t, R ≤ t → φ t = t) : C(W.carrier, W.carrier) :=
  ⟨Manifold.collarTwist W.outCollar φ,
    (Manifold.continuous_collarTwist_family (T := ℝ) W.isOpenEmbedding_outCollar
      (φ := fun _ => φ) (by fun_prop) (R := R) fun _ => hR).comp (Continuous.prodMk_right (0 : ℝ))⟩

/-- A twist of the collar does not change a map up to homotopy relative to the boundary, if the map
is constant along the part of the collar which the boundary crosses. -/
theorem homotopicRel_twist (G : C(W.carrier, Circle)) {φ : ℝ → ℝ} (hφ : Continuous φ) {R : ℝ}
    (hR : ∀ t, R ≤ t → φ t = t) (h0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y,
      G (W.outCollar (Manifold.halfLineMk (τ * φ 0), y)) = G (W.outEnd y)) :
    G.HomotopicRel (G.comp (twist W hφ hR)) (range W.outEnd) := by
  have hc := Manifold.continuous_collarTwist_family (T := unitInterval) W.isOpenEmbedding_outCollar
    (φ := fun τ t => (1 - (τ : ℝ)) * t + τ * φ t) (by fun_prop) (R := R) fun τ t ht => by
      rw [hR t ht]
      ring
  refine ⟨{ toFun := fun p => G (Manifold.collarTwist W.outCollar
              (fun t => (1 - (p.1 : ℝ)) * t + p.1 * φ t) p.2)
            continuous_toFun := G.continuous.comp hc
            map_zero_left := fun w => ?_
            map_one_left := fun w => ?_
            prop' := fun τ w hw => ?_ }⟩
  · refine congrArg G (Eq.trans ?_ (congrFun (Manifold.collarTwist_id W.injective_outCollar) w))
    congr 1
    ext t
    simp
  · refine congrArg G ?_
    show Manifold.collarTwist _ _ w = Manifold.collarTwist _ _ w
    congr 1
    ext t
    simp
  · obtain ⟨y, rfl⟩ := hw
    refine (congrArg G ((Manifold.collarTwist_apply W.injective_outCollar _ _).trans ?_)).trans
      (h0 τ τ.2 y)
    show W.outCollar (Manifold.halfLineMap _ (Manifold.halfLineMk 0), y) = _
    rw [Manifold.halfLineMap_mk _ le_rfl, mul_zero, zero_add]

/-- The map of a null-bordism is homotopic, relative to the boundary, to a smooth map which is
constant along the near part of the collar. -/
theorem exists_contMDiff_collar (S : SingularNullBordism f) (hf : ContMDiff (𝓡 2) (𝓡 1) ∞ f) :
    ∃ g : C(S.bordism.carrier, Circle), ContMDiff (𝓡∂ 3) (𝓡 1) ∞ g ∧
      (∀ q, Manifold.halfLineCoord q.1 ≤ 1 → g (S.bordism.outCollar q) = f q.2) ∧
      S.map.HomotopicRel g (range S.bordism.outEnd) := by
  let W := S.bordism
  let κ : ℝ → ℝ := fun t => max 0 (min t (2 * (t - 2)))
  have hκ : Continuous κ := by fun_prop
  have hκR : ∀ t, 4 ≤ t → κ t = t := fun t ht => by
    show max 0 (min t (2 * (t - 2))) = t
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have hκ0 : ∀ t, t ≤ 2 → κ t = 0 := fun t ht =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hend : ∀ y, S.map (W.outEnd y) = f y := fun y => DFunLike.congr_fun S.map_comp_outEnd y
  have hv : ∀ q, Manifold.halfLineCoord q.1 ≤ 2 →
      S.map.comp (twist W hκ hκR) (W.outCollar q) = f q.2 := fun q hq => by
    refine (congrArg S.map ((Manifold.collarTwist_apply W.injective_outCollar κ q).trans ?_)).trans
      (hend q.2)
    show W.outCollar (Manifold.halfLineMk (κ _), q.2) = _
    rw [hκ0 _ hq]
    rfl
  have hopen : IsOpen (W.outCollar '' {q | Manifold.halfLineCoord q.1 < 2}) :=
    W.isOpenEmbedding_outCollar.isOpenMap _
      (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)
  obtain ⟨g, hg, hvg⟩ := exists_contMDiff_homotopicRel (I := 𝓡∂ 3) (S.map.comp (twist W hκ hκR))
    (Manifold.isClosed_image_halfLineCoord_le W.isLocalDiffeomorph_outCollar.contMDiff.continuous 1)
    (hopen.mem_nhdsSet.2 (image_mono fun q hq => show _ < (2 : ℝ) from
      lt_of_le_of_lt hq one_lt_two)) (by
      rintro _ ⟨q, hq, rfl⟩
      refine ((W.isLocalDiffeomorph_outCollar q).contMDiffAt_comp_iff.1 ?_).contMDiffWithinAt
      refine ((hf.comp contMDiff_snd).contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
        continuous_const).mem_nhds hq] with q' hq' using hv q' (le_of_lt hq'))
  refine ⟨g, hg, fun q hq => ?_, (homotopicRel_twist S.map hκ hκR fun τ _ y => ?_).trans ?_⟩
  · rw [← hvg.fst_eq_snd ⟨q, hq, rfl⟩]
    exact hv q (hq.trans one_le_two)
  · rw [hκ0 0 zero_le_two, mul_zero]
    rfl
  · exact hvg.map fun H => { H with prop' := fun t w hw => H.prop' t w (by
      obtain ⟨y, rfl⟩ := hw
      exact ⟨(Manifold.halfLineMk 0, y), by simp, rfl⟩) }

/-- The height in the collar of the null-bordism of the points of the end at a given time. -/
def height (s : ℝ) : ℝ := Real.exp (-Real.exp s)

/-- The heights are positive. -/
theorem height_pos (s : ℝ) : 0 < height s := Real.exp_pos _

/-- The heights are less than one. -/
theorem height_lt_one (s : ℝ) : height s < 1 :=
  Real.exp_lt_one_iff.2 (neg_neg_iff_pos.2 (Real.exp_pos s))

/-- The height decreases with the time. -/
theorem strictAnti_height : StrictAnti height := fun _ _ h =>
  Real.exp_lt_exp.2 (neg_lt_neg (Real.exp_lt_exp.2 h))

/-- Every height between zero and one is taken. -/
theorem height_log {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : height (Real.log (-Real.log t)) = t := by
  rw [height, Real.exp_log (neg_pos.2 (Real.log_neg h0 h1)), neg_neg, Real.exp_log h0]

/-- The passage from the line to the half line is a local diffeomorphism on products. -/
theorem isLocalDiffeomorph_height :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
      fun p : ℝ × F.carrier => (Manifold.halfLineMk (height p.1), p.2) := fun p =>
  Manifold.isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 2) (N := F.carrier)
    Manifold.isRealCoord_halfLine (U := univ) (V := Ioo 0 1) isOpen_univ isOpen_Ioo
    (φ := height) (ψ := fun t => Real.log (-Real.log t))
    (Real.contDiff_exp.comp Real.contDiff_exp.neg).contDiffOn
    ((Real.contDiffOn_log.mono fun t ht => ht.1.ne').neg.log fun t ht =>
      (neg_pos.2 (Real.log_neg ht.1 ht.2)).ne')
    (fun t _ _ => ⟨⟨height_pos t, height_lt_one t⟩, (height_pos t).le⟩)
    (fun s _ _ => ⟨trivial, trivial⟩) (fun t _ _ => by simp [height])
    (fun s hs _ => height_log hs.1 hs.2)
    (p := p) trivial

/-- The passage from the line to the half line reverses orientation. -/
theorem reverses_height :
    Manifold.lineOrientation.Reverses halfLine fun s : ℝ => Manifold.halfLineMk (height s) :=
  fun s => by
  have hd : HasDerivAt height (height s * -Real.exp s) s := (Real.hasDerivAt_exp s).neg.exp
  exact Manifold.Orientation.PreservesAt.comp (g := Manifold.halfLineMk) (f := height)
    (Manifold.Orientation.preservesAt_neg_neg_iff.2
      (FusionFieldTheory.preservesAt_halfLineMk (height_pos s)))
    (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hd
      (mul_neg_of_pos_of_neg (height_pos s) (neg_lt_zero.2 (Real.exp_pos _))) _)
    (Manifold.hasMFDerivAt_halfLineMk (height_pos s)).mdifferentiableAt
    hd.differentiableAt.mdifferentiableAt

/-- The points of the outgoing collar at height zero are the boundary points. -/
theorem outCollar_mem_boundary_iff (q : EuclideanHalfSpace 1 × F.carrier) :
    W.outCollar q ∈ (𝓡∂ 3).boundary W.carrier ↔ Manifold.halfLineCoord q.1 = 0 :=
  W.doubleCollar_mem_boundary_iff (q.1, Sum.inr q.2)

/-- The end of the interior of a null-bordism. -/
def interiorCollar (W : BordismB (ClosedOrientedManifold.empty 2) F) (p : ℝ × F.carrier) :
    W.interiorOpens :=
  ⟨W.outCollar (Manifold.halfLineMk (height p.1), p.2), fun h => (height_pos p.1).ne' (by
    rwa [outCollar_mem_boundary_iff, Manifold.halfLineCoord_mk_of_nonneg (height_pos _).le] at h)⟩

/-- The end of the interior is a local diffeomorphism. -/
theorem isLocalDiffeomorph_interiorCollar :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ (interiorCollar W) := fun p =>
  Manifold.isLocalDiffeomorphAt_of_comp_left (j := Subtype.val) Subtype.val_injective
    (Manifold.isLocalDiffeomorph_subtype_val W.interiorOpens _)
    ((isLocalDiffeomorph_height p).comp _ _ (W.isLocalDiffeomorph_outCollar _))

/-- The end of the interior is injective. -/
theorem injective_interiorCollar : Injective (interiorCollar W) := fun p q h => by
  have h' := Prod.ext_iff.1 (W.injective_outCollar (congrArg Subtype.val h))
  refine Prod.ext (strictAnti_height.injective ?_) h'.2
  simpa [(height_pos _).le] using congrArg Manifold.halfLineCoord h'.1

/-- The end of the interior preserves orientation. -/
theorem preserves_interiorCollar : (Manifold.lineOrientation.prod F.orientation).Preserves
    (W.orientation.restrictOpens W.interiorOpens) (interiorCollar W) := fun p => by
  have hs : (Manifold.lineOrientation.prod F.orientation).PreservesAt
      (-(halfLine.prod F.orientation))
      (fun p : ℝ × F.carrier => (Manifold.halfLineMk (height p.1), p.2)) p := by
    rw [← Manifold.Orientation.neg_prod]
    exact Manifold.Orientation.PreservesAt.prodMap (reverses_height p.1)
      (Manifold.Orientation.preservesAt_id F.orientation p.2)
      (MDifferentiableAt.comp (g := Manifold.halfLineMk) (f := height) p.1
        (Manifold.hasMFDerivAt_halfLineMk (height_pos _)).mdifferentiableAt
        ((Real.hasDerivAt_exp p.1).neg.exp).differentiableAt.mdifferentiableAt) mdifferentiableAt_id
  have hW := ((Manifold.Orientation.preserves_neg_neg_iff.2 W.reverses_outCollar) _).comp hs
    (W.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp) _)
    (isLocalDiffeomorph_height.contMDiff.mdifferentiable (by simp) _)
  rw [Manifold.Orientation.neg_neg] at hW
  exact Manifold.Orientation.PreservesAt.of_comp_left
    (W.orientation.restrictOpens_preserves W.interiorOpens _) hW
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
    ((isLocalDiffeomorph_interiorCollar p).mdifferentiableAt (by simp))

/-- The part of the end of the interior from a time on consists of the points of small height. -/
theorem mem_image_interiorCollar_iff {A : Set ℝ} {w : W.interiorOpens} :
    w ∈ interiorCollar W '' (A ×ˢ univ) ↔
      (w : W.carrier) ∈ W.outCollar '' {q | Manifold.halfLineCoord q.1 ∈ height '' A} := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨p.1, hp.1, (Manifold.halfLineCoord_mk_of_nonneg (height_pos _).le).symm⟩, rfl⟩
  · rintro ⟨q, ⟨s, hs, hq⟩, hw⟩
    refine ⟨(s, q.2), ⟨hs, trivial⟩, Subtype.ext ?_⟩
    show W.outCollar (Manifold.halfLineMk (height s), q.2) = w
    rw [hq, Manifold.halfLineMk_coord, hw]

/-- The heights of the times after `t`. -/
theorem image_height_Ioi (t : ℝ) : height '' Ioi t = Ioo 0 (height t) := by
  ext a
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨height_pos s, strictAnti_height hs⟩
  · rintro ⟨h0, h1⟩
    have h := height_log h0 (h1.trans (height_lt_one t))
    exact ⟨_, strictAnti_height.lt_iff_gt.1 (h.trans_lt h1), h⟩

/-- The heights of the times from `t` on. -/
theorem image_height_Ici (t : ℝ) : height '' Ici t = Ioc 0 (height t) := by
  ext a
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨height_pos s, strictAnti_height.antitone hs⟩
  · rintro ⟨h0, h1⟩
    have h := height_log h0 (h1.trans_lt (height_lt_one t))
    exact ⟨_, strictAnti_height.le_iff_ge.1 (h.trans_le h1), h⟩

/-- The complement of a part of the end, as a subset of the null-bordism. -/
theorem image_compl_interiorCollar (t : ℝ) :
    Subtype.val '' (interiorCollar W '' (Ioi t ×ˢ univ))ᶜ =
      (W.outCollar '' {q | Manifold.halfLineCoord q.1 < height t})ᶜ := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩ ⟨q, hq, hqx⟩
    refine hx (mem_image_interiorCollar_iff.2 ⟨q, ?_, hqx⟩)
    rw [mem_ofPred_eq, image_height_Ioi]
    refine ⟨(Manifold.halfLineCoord_nonneg q.1).lt_of_ne' fun h0 => x.2 ?_, hq⟩
    exact hqx ▸ (outCollar_mem_boundary_iff q).2 h0
  · intro hw
    have hb : w ∉ (𝓡∂ 3).boundary W.carrier := fun hb => by
      rw [W.boundary_eq] at hb
      rcases hb with ⟨q, -, -⟩ | ⟨q, hq, rfl⟩
      · exact isEmptyElim q.2
      · exact hw ⟨q, (show Manifold.halfLineCoord q.1 = 0 from hq).trans_lt (height_pos t), rfl⟩
    refine ⟨⟨w, hb⟩, fun h => hw ?_, rfl⟩
    obtain ⟨q, hq, hqw⟩ := mem_image_interiorCollar_iff.1 h
    rw [mem_ofPred_eq, image_height_Ioi] at hq
    exact ⟨q, hq.2, hqw⟩

/-- The part of the end of the interior from a time on is closed. -/
theorem isClosed_image_interiorCollar (t : ℝ) :
    IsClosed (interiorCollar W '' (Ici t ×ˢ univ)) := by
  convert (Manifold.isClosed_image_halfLineCoord_le
    W.isLocalDiffeomorph_outCollar.contMDiff.continuous (height t)).preimage
      (continuous_subtype_val (p := (· ∈ W.interiorOpens))) using 1
  ext x
  rw [mem_image_interiorCollar_iff, image_height_Ici]
  constructor
  · rintro ⟨q, hq, hqx⟩
    exact ⟨q, hq.2, hqx⟩
  · rintro ⟨q, hq, hqx⟩
    refine ⟨q, ⟨(Manifold.halfLineCoord_nonneg q.1).lt_of_ne' fun h0 => x.2 ?_, hq⟩, hqx⟩
    exact hqx ▸ (outCollar_mem_boundary_iff q).2 h0

/-- **Every null-bordism is, up to a homotopy of its map, a filling without its open end.** -/
theorem exists_circleFilling (S : SingularNullBordism f) (hf : ContMDiff (𝓡 2) (𝓡 1) ∞ f) :
    ∃ (C : CircleFilling F.orientation f) (j : C(S.bordism.carrier, C.space)),
      IsCore C S.bordism j ∧ S.map.HomotopicRel
        (ContinuousMap.comp ⟨C.map, C.contMDiff_map.continuous⟩ j) (range S.bordism.outEnd) := by
  obtain ⟨g, hg, hgc, hSg⟩ := exists_contMDiff_collar S hf
  obtain ⟨W, G, hG⟩ := S
  dsimp only at g hg hgc hSg ⊢
  have : BoundarylessManifold (𝓡∂ 3) W.interiorOpens := ⟨fun x =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right x.2)⟩
  obtain ⟨Q, _, _, _, oQ, Φ, hΦ⟩ := Manifold.exists_euclidean_oriented (𝓡∂ 3)
    finrank_euclideanSpace_fin W.interiorOpens (W.orientation.restrictOpens W.interiorOpens)
  have : T2Space Q := Φ.symm.toHomeomorph.isEmbedding.t2Space
  have : SecondCountableTopology Q := by
    have : SecondCountableTopology (EuclideanHalfSpace 3) :=
      TopologicalSpace.Subtype.secondCountableTopology _
    have : SecondCountableTopology W.carrier :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) W.carrier
    exact Φ.symm.toHomeomorph.isEmbedding.secondCountableTopology
  let C : CircleFilling F.orientation f :=
    { space := Q
      orientation := oQ
      collar := Φ ∘ interiorCollar W
      map := fun x => g (Φ.symm x : W.carrier)
      isOpenEmbedding_collar := Φ.toHomeomorph.isOpenEmbedding.comp
        (isLocalDiffeomorph_interiorCollar.isLocalHomeomorph.isOpenEmbedding_of_injective
          injective_interiorCollar)
      isLocalDiffeomorph_collar := fun p =>
        (isLocalDiffeomorph_interiorCollar p).comp _ _ (Φ.isLocalDiffeomorph _)
      preserves_collar := fun p => (hΦ _).comp (preserves_interiorCollar p)
        (Φ.mdifferentiable (by simp) _)
        ((isLocalDiffeomorph_interiorCollar p).mdifferentiableAt (by simp))
      isCompact_core := fun t => by
        rw [image_comp, ← image_compl_eq (f := Φ) Φ.bijective]
        refine IsCompact.image ?_ Φ.continuous
        rw [IsEmbedding.subtypeVal.isCompact_iff, image_compl_interiorCollar]
        exact (W.isOpenEmbedding_outCollar.isOpenMap _ (isOpen_lt
          (Manifold.continuous_halfLineCoord.comp continuous_fst)
          continuous_const)).isClosed_compl.isCompact
      isClosed_collar := fun t => by
        rw [image_comp]
        exact Φ.toHomeomorph.isClosedMap _ (isClosed_image_interiorCollar t)
      contMDiff_map := (hg.comp contMDiff_subtype_val).comp Φ.symm.contMDiff
      map_collar := fun p => by
        show g (Φ.symm (Φ _) : W.carrier) = f p.2
        rw [Φ.symm_apply_apply]
        refine hgc _ ?_
        rw [Manifold.halfLineCoord_mk_of_nonneg (height_pos _).le]
        exact (height_lt_one _).le }
  -- the null-bordism, squeezed along its collar into its interior
  obtain ⟨ψ, hmono, hψ1, hψR⟩ := Manifold.exists_diffeomorph_shift_eq_id (height_pos 0)
  have hψ0 : ψ 0 = height 0 := by rw [hψ1 0 zero_le_one, zero_add]
  have hψ : 0 ≤ ψ 0 := hψ0 ▸ (height_pos 0).le
  let q : C(W.carrier, W.carrier) := twist W ψ.continuous hψR
  have hq : range q = (W.outCollar '' {p | Manifold.halfLineCoord p.1 < height 0})ᶜ :=
    hψ0 ▸ Manifold.range_collarTwist_of_strictMono W.injective_outCollar ψ hmono hψ
  have hint : ∀ w, q w ∈ W.interiorOpens := fun w => by
    obtain ⟨x, -, hx⟩ := (hq.trans (image_compl_interiorCollar 0).symm).subset (mem_range_self w)
    exact hx ▸ x.2
  let i : W.carrier → W.interiorOpens := fun w => ⟨q w, hint w⟩
  have hqs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ q := Manifold.contMDiff_collarTwist
    W.isLocalDiffeomorph_outCollar W.injective_outCollar ψ.contMDiff.contDiff
    (fun t ht => hψ.trans (hmono.monotone ht)) hψR
  have hic : Continuous i := q.continuous.subtype_mk _
  have his : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ i :=
    ((Manifold.isLocalDiffeomorph_subtype_val W.interiorOpens).contMDiff_comp_iff_left hic).1 hqs
  have hb : ∀ w ∈ (𝓡∂ 3).interior W.carrier,
      w ∉ W.outCollar '' {p | Manifold.halfLineCoord p.1 = 0} := by
    rintro _ hw ⟨p, hp, rfl⟩
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hw
      ((outCollar_mem_boundary_iff p).2 hp)
  have hid : ∀ w ∈ (𝓡∂ 3).interior W.carrier, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ i w :=
    fun w hw => Manifold.isLocalDiffeomorphAt_of_comp_left (j := Subtype.val) Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val W.interiorOpens _)
      (Manifold.isLocalDiffeomorphAt_collarTwist_of_notMem_zero W.isLocalDiffeomorph_outCollar
        W.injective_outCollar ψ hmono hψ hψR (hb w hw))
  refine ⟨C, ⟨Φ ∘ i, Φ.continuous.comp hic⟩, ⟨Φ.injective.comp fun w w' h => ?_,
    Φ.contMDiff.comp his, ?_, fun w hw => (hid w hw).comp _ _ (Φ.isLocalDiffeomorph _),
    fun w hw => ?_, fun y => ?_⟩, hSg.trans ?_⟩
  · exact Manifold.injective_collarTwist W.injective_outCollar
      (fun t ht => hψ.trans (hmono.monotone ht)) hmono.injective.injOn (congrArg Subtype.val h)
  · show range (Φ ∘ i) = (Φ ∘ interiorCollar W '' (Ioi 0 ×ˢ univ))ᶜ
    rw [range_comp, image_comp, ← image_compl_eq (f := Φ) Φ.bijective]
    refine congrArg _ (Subtype.val_injective.image_injective ?_)
    rw [image_compl_interiorCollar, ← hq, ← range_comp]
    rfl
  · refine (hΦ _).comp (Manifold.Orientation.PreservesAt.of_comp_left
      (W.orientation.restrictOpens_preserves W.interiorOpens _) ?_
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      ((hid w hw).mdifferentiableAt (by simp))) (Φ.mdifferentiable (by simp) _)
      ((hid w hw).mdifferentiableAt (by simp))
    exact Manifold.Orientation.preservesAt_collarTwist_of_notMem_zero W.orientation
      W.isLocalDiffeomorph_outCollar W.injective_outCollar ψ hmono hψ hψR (hb w hw)
  · refine congrArg Φ (Subtype.ext ?_)
    refine (Manifold.collarTwist_apply W.injective_outCollar ψ _).trans ?_
    show W.outCollar (Manifold.halfLineMap ψ (Manifold.halfLineMk 0), y) = _
    rw [Manifold.halfLineMap_mk _ le_rfl, hψ0]
    rfl
  · refine (homotopicRel_twist g ψ.continuous hψR fun τ hτ y => ?_).trans ?_
    · refine (hgc _ ?_).trans (hgc (Manifold.halfLineMk 0, y) (by simp)).symm
      show Manifold.halfLineCoord (Manifold.halfLineMk _) ≤ 1
      rw [hψ0, Manifold.halfLineCoord_mk_of_nonneg (mul_nonneg hτ.1 (height_pos 0).le)]
      exact mul_le_one₀ hτ.2 (height_pos 0).le (height_lt_one 0).le
    · convert ContinuousMap.HomotopicRel.refl _ using 1
      ext w
      exact congrArg (fun x : W.interiorOpens => (g x : ℂ)) (Φ.symm_apply_apply (i w))

end Published3.Links.SurfaceFilling
