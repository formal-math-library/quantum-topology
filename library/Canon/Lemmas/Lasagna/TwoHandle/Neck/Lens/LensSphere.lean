/-
Dotted spheres centred on cocores, and what is left beside them.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Moved
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Patch
import Canon.Lemmas.Lasagna.TwoHandle.Neck.CocoreMove
import Canon.Lemmas.Lasagna.TwoHandle.Neck.DottedSphere

/-!
# Spheres centred on a cocore

A round dotted sphere is centred on the cocore of a handle when, in its chart, this cocore is the
plane through the centre on which the first two coordinates are constant and no other cocore
comes near.  The rest of such a filling, its body, is a filling itself.  Isotopies carry such
spheres and bodies to the same, when they keep the cocores, or when they fix the chart.

## Main definitions and results

* `Lasagna.HandleChart.IsLensSphere`, `Lasagna.HandleChart.IsBody`.
* `Lasagna.HandleChart.IsLensSphere.congr`, `Lasagna.HandleChart.IsLensSphere.mono`: the chart.
* `Lasagna.HandleChart.IsLensSphere.exists_pushed`: moves which keep the cocores.
* `Lasagna.HandleChart.IsLensSphere.exists_bodyMoved`: moves which fix the chart.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {ι : Type} [Finite ι] {Ls : ι → SphereLink}

namespace FoldModel

omit [T2Space W] [IsManifold (𝓡∂ 4) ∞ W] in
/-- Charts that agree on an open set carry its tangent vectors to the same. -/
theorem tangentMap_eq_of_eqOn {q q' : Space → W} {s : Set Space} (hs : IsOpen s)
    (he : EqOn q' q s) {x : Space} (hx : x ∈ s) (v : Space) :
    tangentMap (𝓡 4) (𝓡∂ 4) q' ⟨x, v⟩ = tangentMap (𝓡 4) (𝓡∂ 4) q ⟨x, v⟩ := by
  have h : q' =ᶠ[𝓝 x] q := eventually_of_mem (hs.mem_nhds hx) he
  simp only [tangentMap]
  exact Bundle.TotalSpace.ext (he hx) (heq_of_eq (by rw [h.mfderiv_eq]; rfl))

variable {q : Space → W} {c : Space} {ρ R : ℝ}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun i : Option ι => i.elim roundUnknot Ls}

theorem IsDottedSphere.roundSphere_subset (h : IsDottedSphere q c ρ R F) :
    roundSphere c ρ ⊆ ball c R := fun x hx =>
  mem_ball_iff_norm.2 (hx.1.trans_lt (by linarith [h.pos, h.two_mul_lt]))

theorem IsDottedSphere.isLocalDiffeomorphAt (h : IsDottedSphere q c ρ R F) {x : Space}
    (hx : x ∈ ball c R) : IsLocalDiffeomorphAt (𝓡 4) (𝓡∂ 4) ∞ q x := by
  obtain ⟨A, hA, -⟩ := h.preservesAt x hx
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_
    (by rw [show ⇑(mfderiv (𝓡 4) (𝓡∂ 4) q x) = A from funext fun v => (hA v).symm]
        exact A.bijective)
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact h.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hy)

theorem IsDottedSphere.isOpen_image (h : IsDottedSphere q c ρ R F) : IsOpen (q '' ball c R) :=
  Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball fun _ hx => h.isLocalDiffeomorphAt hx

/-- A dotted sphere after an ambient isotopy. -/
theorem IsDottedSphere.exists_moved (h : IsDottedSphere q c ρ R F)
    {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun p : ℝ × W => ψ p.1 p.2)
    (h0 : ∀ x, ψ 0 x = x) (hb : ∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, ψ u x = x) :
    ∃ F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun i : Option ι => i.elim roundUnknot Ls,
      F.IsIsotopyTo ψ F' ∧ (∀ j p, (F'.ball j).toFun p = ψ 1 ((F.ball j).toFun p)) ∧
      IsDottedSphere (ψ 1 ∘ q) c ρ R F' := by
  obtain ⟨F', hF', hball, -⟩ := F.exists_isIsotopyTo hψ h0 hb
  obtain ⟨-, -, -, -, hcar, hfr, hnor⟩ := id hF'
  have himg : ∀ j (s : Set Space), (F'.ball j).toFun '' s = ψ 1 '' ((F.ball j).toFun '' s) :=
    fun j s => by rw [image_image]; exact image_congr fun p _ => hball j p
  have hinj : Injective (ψ 1) := (ψ 1).injective
  have htan : ∀ x ∈ ball c R, ∀ v : Space, tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)
      (tangentMap (𝓡 4) (𝓡∂ 4) q ⟨x, v⟩) = tangentMap (𝓡 4) (𝓡∂ 4) (ψ 1 ∘ q) ⟨x, v⟩ :=
    fun x hx v => (tangentMap_comp_at (⟨x, v⟩ : TangentBundle (𝓡 4) Space)
      ((ψ 1).mdifferentiable (by simp) _)
      ((h.isLocalDiffeomorphAt hx).contMDiffAt.mdifferentiableAt (by simp))).symm
  refine ⟨F', hF', hball, h.pos, h.two_mul_lt,
    (ψ 1).contMDiff.comp_contMDiffOn h.contMDiffOn, hinj.comp_injOn h.injOn,
    fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx j hj => ?_, ?_, ?_,
    fun x hx hxc u v hu hv hu3 hv3 hpos => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp
      (o.preserves_of_diffeomorph_family ψ hψ (Diffeomorph.ext fun y => h0 y) 1 (q x))
      (h.preservesAt x hx) ((ψ 1).mdifferentiable (by simp) _)
      ((h.isLocalDiffeomorphAt hx).contMDiffAt.mdifferentiableAt (by simp))
  · refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hi => ?_
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (h.isInteriorPoint x hx) ?_
    show q x ∈ (𝓡∂ 4).boundary W
    exact hinj (hb 1 _ hi) ▸ hi
  · rw [Ball.image, himg, image_comp]
    exact image_mono h.image_subset
  · rw [Ball.image, himg, himg, image_comp, ← Set.image_inter hinj]
    exact congrArg (ψ 1 '' ·) h.image_inter
  · change ψ 1 (q x) ∈ (F'.ball (some j)).toFun '' closedBall 0 1 at hj
    rw [himg] at hj
    obtain ⟨y, hy, e⟩ := hj
    exact h.notMem_image x hx j (hinj e ▸ hy)
  · rw [image_comp, image_comp, himg, ← hcar, ← Set.image_inter hinj, h.carrier_inter,
      image_sdiff hinj]
  · obtain ⟨l, hl, hn⟩ := h.exists_normal
    refine ⟨l, hl, fun x hx => ⟨(hn x hx).1, fun hxc => ?_⟩⟩
    rw [← hcar] at hxc
    obtain ⟨y, hy, e⟩ := hxc
    exact hnor.subset ⟨_, (hn x hx).2 (hinj e ▸ hy), htan x (h.roundSphere_subset hx) _⟩
  · rw [← hcar] at hxc
    obtain ⟨y, hy, e⟩ := hxc
    exact hfr.subset ⟨_, h.mem_frames x hx (hinj e ▸ hy) u v hu hv hu3 hv3 hpos,
      Prod.ext (htan x (h.roundSphere_subset hx) u) (htan x (h.roundSphere_subset hx) v)⟩

/-- The chart may be replaced by one which agrees with it on the ball. -/
theorem IsDottedSphere.congr (h : IsDottedSphere q c ρ R F) {q' : Space → W}
    (he : EqOn q' q (ball c R)) : IsDottedSphere q' c ρ R F := by
  have hS := h.roundSphere_subset
  have htan : ∀ x ∈ ball c R, ∀ v : Space,
      tangentMap (𝓡 4) (𝓡∂ 4) q' ⟨x, v⟩ = tangentMap (𝓡 4) (𝓡∂ 4) q ⟨x, v⟩ :=
    fun x hx v => tangentMap_eq_of_eqOn isOpen_ball he hx v
  refine ⟨h.pos, h.two_mul_lt, h.contMDiffOn.congr he, h.injOn.congr he.symm,
    fun x hx => (h.preservesAt x hx).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds hx) he.symm),
    fun x hx => he hx ▸ h.isInteriorPoint x hx, he.image_eq.symm ▸ h.image_subset,
    (he.mono hS).image_eq.symm ▸ h.image_inter, fun x hx j => he hx ▸ h.notMem_image x hx j,
    ?_, ?_, fun x hx hxc u v hu hv hu3 hv3 hpos => ?_⟩
  · rw [he.image_eq, (he.mono hS).image_eq]
    exact h.carrier_inter
  · obtain ⟨l, hl, hn⟩ := h.exists_normal
    refine ⟨l, hl, fun x hx => ⟨(hn x hx).1, fun hxc => ?_⟩⟩
    exact (htan x (hS hx) _).symm ▸ (hn x hx).2 (he (hS hx) ▸ hxc)
  · rw [htan x (hS hx), htan x (hS hx)]
    exact h.mem_frames x hx (he (hS hx) ▸ hxc) u v hu hv hu3 hv3 hpos

/-- The chart may be cut down around the sphere and its ball. -/
theorem IsDottedSphere.mono (h : IsDottedSphere q c ρ R F) {R' : ℝ} (hR : R' ≤ R)
    (h2 : 2 * ρ < R') (hi : (F.ball none).image ⊆ q '' ball c R') :
    IsDottedSphere q c ρ R' F := by
  have hb : ball c R' ⊆ ball c R := ball_subset_ball hR
  have hS : roundSphere c ρ ⊆ ball c R' := fun x hx =>
    mem_ball_iff_norm.2 (hx.1.trans_lt (by linarith [h.pos]))
  obtain ⟨l, hl, hn⟩ := h.exists_normal
  refine ⟨h.pos, h2, h.contMDiffOn.mono hb, h.injOn.mono hb, fun x hx => h.preservesAt x (hb hx),
    fun x hx => h.isInteriorPoint x (hb hx), hi, h.image_inter,
    fun x hx => h.notMem_image x (hb hx), ?_, ⟨l, hl.mono hb, hn⟩, h.mem_frames⟩
  refine Subset.antisymm (fun y hy => h.carrier_inter.subset ⟨hy.1, image_mono hb hy.2⟩)
    fun y hy => ⟨(h.carrier_inter.superset hy).1, image_mono hS hy.1⟩

end FoldModel

open FoldModel

namespace HandleChart

variable (H : HandleChart o g η T)

/-- A dotted sphere centred on the cocore of the handle `i`, which is in its chart the plane on
which the first two coordinates are those of the centre, away from all other cocores. -/
structure IsLensSphere (i : Fin m) (q : Space → W) (c : Space) (ρ R : ℝ)
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
      fun j : Option ι => j.elim roundUnknot Ls) : Prop
    extends IsDottedSphere q c ρ R F where
  /-- The traces of the cocores in the chart. -/
  cocore_iff : ∀ y ∈ ball c R, ∀ l,
    (∃ z : ℂ, ‖z‖ < 1 ∧ q y = H l (0, z)) ↔ l = i ∧ y 0 = c 0 ∧ y 1 = c 1

omit H in
/-- The filling `F₀` is the part of `F` outside the chart `q` on `ball c R`. -/
structure IsBody (q : Space → W) (c : Space) (R : ℝ)
    (F₀ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls)
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
      fun j : Option ι => j.elim roundUnknot Ls) : Prop where
  /-- Its balls are the other balls. -/
  eqOn_ball : ∀ j, EqOn (F₀.ball j).toFun (F.ball (some j)).toFun (closedBall 0 1)
  /-- Its points. -/
  carrier_eq : F₀.surface.carrier = F.surface.carrier \ q '' ball c R
  /-- Its frames. -/
  frames_eq : F₀.surface.frames = {p | p ∈ F.surface.frames ∧ p.1.proj ∉ q '' ball c R}
  /-- Its framing. -/
  normal_eq : F₀.surface.normal = {u | u ∈ F.surface.normal ∧ u.proj ∉ q '' ball c R}

variable {H} {i : Fin m} {q : Space → W} {c : Space} {ρ R : ℝ}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun j : Option ι => j.elim roundUnknot Ls}
  {F₀ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}

omit H in
theorem IsBody.image_eq (hb : IsBody q c R F₀ F) (j : ι) :
    (F₀.ball j).image = (F.ball (some j)).image :=
  (hb.eqOn_ball j).image_eq

omit H in
/-- The body misses the chart. -/
theorem IsBody.notMem (hb : IsBody q c R F₀ F) (h : IsDottedSphere q c ρ R F) {x : Space}
    (hx : x ∈ ball c R) : q x ∉ F₀.surface.carrier ∧ ∀ j, q x ∉ (F₀.ball j).image :=
  ⟨fun hm => (hb.carrier_eq.subset hm).2 (mem_image_of_mem q hx),
    fun j => hb.image_eq j ▸ h.notMem_image x hx j⟩

omit H in
/-- The body misses a smaller chart in the same way. -/
theorem IsBody.mono (hb : IsBody q c R F₀ F) (h : IsDottedSphere q c ρ R F) {R' : ℝ}
    (hR : R' ≤ R) (h2 : 2 * ρ < R') : IsBody q c R' F₀ F := by
  have hsub : q '' ball c R' ⊆ q '' ball c R := image_mono (ball_subset_ball hR)
  have hin : ∀ x ∈ F.surface.carrier, x ∈ q '' ball c R → x ∈ q '' ball c R' := fun x hx hxR => by
    obtain ⟨y, hy, rfl⟩ := (h.carrier_inter.subset ⟨hx, hxR⟩).1
    exact mem_image_of_mem q (mem_ball_iff_norm.2 (hy.1.trans_lt (by linarith [h.pos])))
  refine ⟨hb.eqOn_ball, hb.carrier_eq.trans (Set.ext fun x => ?_), hb.frames_eq.trans
    (Set.ext fun p => ?_), hb.normal_eq.trans (Set.ext fun u => ?_)⟩
  · exact ⟨fun hx => ⟨hx.1, fun hm => hx.2 (hsub hm)⟩,
      fun hx => ⟨hx.1, fun hm => hx.2 (hin x hx.1 hm)⟩⟩
  · exact ⟨fun hp => ⟨hp.1, fun hm => hp.2 (hsub hm)⟩, fun hp => ⟨hp.1, fun hm => hp.2
      (hin _ (F.surface.proj_mem_carrier_of_mem_frames hp.1).1 hm)⟩⟩
  · exact ⟨fun hu => ⟨hu.1, fun hm => hu.2 (hsub hm)⟩, fun hu => ⟨hu.1, fun hm => hu.2
      (hin _ (F.surface.proj_mem_carrier_of_mem_normal hu.1) hm)⟩⟩

/-- The body of a transverse filling is transverse. -/
theorem IsBody.isTransverse (hb : IsBody q c R F₀ F)
    (hF : H.IsTransverse (fun j => (F.ball j).image) F.surface.frames) :
    H.IsTransverse (fun j => (F₀.ball j).image) F₀.surface.frames :=
  ⟨fun j => show Disjoint (F₀.ball j).image _ by rw [hb.image_eq]; exact hF.1 (some j),
    fun p hp => hF.2 p (hb.frames_eq.subset hp).1⟩

theorem IsLensSphere.congr (h : H.IsLensSphere i q c ρ R F) {q' : Space → W}
    (he : EqOn q' q (ball c R)) : H.IsLensSphere i q' c ρ R F :=
  ⟨h.toIsDottedSphere.congr he, fun y hy l => he hy ▸ h.cocore_iff y hy l⟩

theorem IsLensSphere.mono (h : H.IsLensSphere i q c ρ R F) {R' : ℝ} (hR : R' ≤ R)
    (h2 : 2 * ρ < R') (hi : (F.ball none).image ⊆ q '' ball c R') :
    H.IsLensSphere i q c ρ R' F :=
  ⟨h.toIsDottedSphere.mono hR h2 hi, fun y hy => h.cocore_iff y (ball_subset_ball hR hy)⟩

omit [Finite ι] in
/-- A move which keeps all cocores moves transverse fillings through transverse ones. -/
theorem transverseIsotopic_of_keepsCocores {κ : Type} [Finite κ] {Ks : κ → SphereLink}
    {G G' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ks}
    {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W} (hG : G.IsIsotopyTo ψ G')
    (hk : ∀ u, H.KeepsCocores (ψ u))
    (ht : H.IsTransverse (fun j => (G.ball j).image) G.surface.frames) :
    H.TransverseIsotopic G G' :=
  ⟨ψ, hG, fun u _ => ht.map (fun _ hp => G.surface.proj_eq_of_mem_frames hp) (ψ u) (hk u)⟩

omit H in
/-- A body after an isotopy. -/
theorem IsBody.map (hb : IsBody q c R F₀ F) {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    {F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun j : Option ι => j.elim roundUnknot Ls}
    {F₀' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
    (hF : F.IsIsotopyTo ψ F') (hF₀ : F₀.IsIsotopyTo ψ F₀') :
    IsBody (ψ 1 ∘ q) c R F₀' F' := by
  obtain ⟨-, -, -, hball, hcar, hfr, hnor⟩ := hF
  obtain ⟨-, -, -, hball₀, hcar₀, hfr₀, hnor₀⟩ := hF₀
  have hinj : Injective (ψ 1) := (ψ 1).injective
  refine ⟨fun j p hp => ?_, ?_, ?_, ?_⟩
  · rw [← hball₀ j p hp, ← hball (some j) p hp, hb.eqOn_ball j hp]
  · rw [← hcar₀, hb.carrier_eq, image_sdiff hinj, hcar, image_comp]
  · rw [← hfr₀, hb.frames_eq, ← hfr, image_comp]
    ext Q
    constructor
    · rintro ⟨P, ⟨hP, hP'⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hP, fun hm => hP' (hinj.mem_set_image.1 hm)⟩
    · rintro ⟨⟨P, hP, rfl⟩, hP'⟩
      exact ⟨P, ⟨hP, fun hm => hP' (mem_image_of_mem _ hm)⟩, rfl⟩
  · rw [← hnor₀, hb.normal_eq, ← hnor, image_comp]
    ext Q
    constructor
    · rintro ⟨P, ⟨hP, hP'⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hP, fun hm => hP' (hinj.mem_set_image.1 hm)⟩
    · rintro ⟨⟨P, hP, rfl⟩, hP'⟩
      exact ⟨P, ⟨hP, fun hm => hP' (mem_image_of_mem _ hm)⟩, rfl⟩

/-- **A sphere pushed by an isotopy which keeps the cocores**: the moved body is the body. -/
theorem IsLensSphere.exists_pushed (h : H.IsLensSphere i q c ρ R F)
    (hF : H.IsTransverse (fun j => (F.ball j).image) F.surface.frames)
    (hb : IsBody q c R F₀ F) {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun p : ℝ × W => ψ p.1 p.2)
    (h0 : ∀ x, ψ 0 x = x) (hbd : ∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, ψ u x = x)
    (hk : ∀ u, H.KeepsCocores (ψ u))
    {F₀' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} (hF₀ : F₀.IsIsotopyTo ψ F₀') :
    ∃ F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun j : Option ι => j.elim roundUnknot Ls,
      H.IsLensSphere i (ψ 1 ∘ q) c ρ R F' ∧ IsBody (ψ 1 ∘ q) c R F₀' F' ∧
      H.TransverseIsotopic F F' ∧ ∀ j p, (F'.ball j).toFun p = ψ 1 ((F.ball j).toFun p) := by
  obtain ⟨F', hF', hball, hd⟩ := h.toIsDottedSphere.exists_moved hψ h0 hbd
  refine ⟨F', ⟨hd, fun y hy l => ?_⟩, hb.map hF' hF₀,
    transverseIsotopic_of_keepsCocores hF' hk hF, hball⟩
  rw [← h.cocore_iff y hy l]
  exact hk 1 l (q y)

/-- **The body moved beside a sphere**: an isotopy which fixes the chart and moves the body
through transverse fillings. -/
theorem IsLensSphere.exists_bodyMoved (h : H.IsLensSphere i q c ρ R F)
    (hF : H.IsTransverse (fun j => (F.ball j).image) F.surface.frames)
    (hb : IsBody q c R F₀ F) {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hfix : ∀ u, ∀ x ∈ q '' ball c R, ψ u x = x)
    {G₀ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} (hG : F₀.IsIsotopyTo ψ G₀)
    (htr : ∀ u ∈ Icc (0 : ℝ) 1, H.IsTransverse (fun j => ψ u '' (F₀.ball j).image)
      (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) ''
        F₀.surface.frames)) :
    ∃ F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun j : Option ι => j.elim roundUnknot Ls,
      H.IsLensSphere i q c ρ R F' ∧ IsBody q c R G₀ F' ∧ H.TransverseIsotopic F F' ∧
      EqOn (F'.ball none).toFun (F.ball none).toFun (closedBall 0 1) := by
  obtain ⟨hψ, h0, hbd, -⟩ := id hG
  obtain ⟨F', hF', hball, hd⟩ := h.toIsDottedSphere.exists_moved hψ h0 hbd
  have he : EqOn (ψ 1 ∘ q) q (ball c R) := fun x hx => hfix 1 _ (mem_image_of_mem q hx)
  have hnear : ∀ u, ∀ x ∈ q '' ball c R, ψ u =ᶠ[𝓝 x] _root_.id := fun u x hx =>
    eventually_of_mem (h.isOpen_image.mem_nhds hx) (hfix u)
  have hb' := hb.map hF' hG
  refine ⟨F', ⟨hd.congr he.symm, h.cocore_iff⟩,
    ⟨hb'.eqOn_ball, by simpa only [he.image_eq] using hb'.carrier_eq,
      by simpa only [he.image_eq] using hb'.frames_eq,
      by simpa only [he.image_eq] using hb'.normal_eq⟩,
    ⟨ψ, hF', fun u hu => ⟨fun j => ?_, ?_⟩⟩, fun p hp => ?_⟩
  · obtain ⟨hdj, -⟩ := htr u hu
    match j with
    | some j =>
      have hd' : Disjoint (ψ u '' (F₀.ball j).image) H.cocores := hdj j
      rwa [hb.image_eq j] at hd'
    | none =>
      show Disjoint (ψ u '' (F.ball none).image) _
      rw [(EqOn.image_eq fun x hx => hfix u x (h.image_subset hx) :
        ψ u '' (F.ball none).image = id '' (F.ball none).image), image_id]
      exact hF.1 none
  · rintro _ ⟨P, hP, rfl⟩ l z hz e
    by_cases hin : P.1.proj ∈ q '' ball c R
    · have h1 : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) P
          = P := Prod.ext (tangentMap_eq_self_of_eventuallyEq (hnear u _ hin))
        (tangentMap_eq_self_of_eventuallyEq
          (hnear u _ ((F.surface.proj_eq_of_mem_frames hP).symm ▸ hin)))
      rw [h1] at e ⊢
      exact hF.2 P hP l z hz e
    · exact (htr u hu).2 _ (mem_image_of_mem _ (hb.frames_eq.superset ⟨hP, hin⟩)) l z hz e
  · rw [hball, hfix 1 _ (h.image_subset (mem_image_of_mem _ hp))]

end HandleChart

end Lasagna

end
