/-
Lasagna diagrams and radial rows carried by isotopies of the three-sphere.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Basic
import Canon.Lemmas.Lasagna.CableBraid.Model.Transfer
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Lasagna.UnitBall.Image

/-!
# Rows carried by isotopies of the sphere

A diffeomorphism of `ℝ⁴` that keeps the norm carries a lasagna diagram to another one, whose output
link is the image of its output link on the sphere.  The balls are moved, and each is
reparametrised by a diffeomorphism that keeps the norm, which moves its link.  The end of an
isotopy of the sphere extends to such a map, radially on the shell which holds a radial row; if it
is a translation near the caps, then it carries the row to a row.

## Main results

* `FurtherTheory.TreeChart.exists_carriedDiagram`: the image of a diagram, and its value.
* `FurtherTheory.TreeChart.exists_carriedRow`: the image of a radial row, and its value.
-/

open Set Function Filter Metric Lasagna Knot
open scoped ContDiff Topology Manifold DirectSum

noncomputable section

namespace FurtherTheory.TreeChart

variable {Φ φ : R4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ R4}
  {g : sphere (0 : R4) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : R4) 1}

/-- A map that keeps the norm keeps the radial component of vectors. -/
theorem inner_fderiv_of_norm (hn : ∀ x, ‖φ x‖ = ‖x‖) (x v : R4) :
    inner ℝ (fderiv ℝ φ x v) (φ x) = inner ℝ v x := by
  have h := inner_fderiv_symm (Φ := φ.symm) (fun y => by rw [← hn, φ.apply_symm_apply]) x v
  exact h

/-- **The image of a crossing**, with the ball reparametrised. -/
theorem crosses_push (hn : ∀ x, ‖φ x‖ = ‖x‖) (hg : ∀ p : sphere (0 : R4) 1, φ p = g p)
    {S : Lasagna.Surface (𝓡 4) R4} {b b' : Ball (Manifold.Orientation.euclidean 4)}
    (hb : ∀ x, b'.toFun (φ x) = Φ (b.toFun x)) {K K' : SphereLink} (hK : K.IsMappedTo g K')
    (h : S.Crosses b K) : (S.push Φ).Crosses b' K' := by
  have hs : ∀ p, b'.sphereMap (g p) = Φ (b.sphereMap p) := fun p => by
    show b'.toFun (g p) = Φ (b.toFun p)
    rw [← hg, hb]
  have ht : ∀ v, tangentMap (𝓡 3) (𝓡 4) b'.sphereMap (tangentMap (𝓡 3) (𝓡 3) g v) =
      tangentMap (𝓡 4) (𝓡 4) Φ (tangentMap (𝓡 3) (𝓡 4) b.sphereMap v) := fun v => by
    rw [← tangentMap_comp_at v (b'.mdifferentiableAt_sphereMap _) (g.mdifferentiable (by simp) _),
      ← tangentMap_comp_at v (Φ.mdifferentiable (by simp) _) (b.mdifferentiableAt_sphereMap _)]
    exact congrArg (fun f => tangentMap (𝓡 3) (𝓡 4) f v) (funext hs)
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · show Φ '' S.carrier ∩ _ = _
    have hr : range b'.sphereMap = Φ '' range b.sphereMap := by
      rw [← range_comp, ← g.surjective.range_comp]
      exact congrArg range (funext hs)
    rw [hr, ← image_inter (f := ⇑Φ) Φ.injective, h.1, OrientedFramedLink.carrier_eq_image hK,
      image_image, image_image]
    exact image_congr fun p _ => (hs p).symm
  · rw [← hK.1] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    obtain ⟨a, ha, hf⟩ := h.2.1 w hw
    refine ⟨fderiv ℝ φ (w.proj : R4) a, ?_, ⟨_, hf, Prod.ext ?_ (ht w).symm⟩⟩
    · show 0 < inner ℝ _ ((g w.proj : sphere (0 : R4) 1) : R4)
      rw [← hg, inner_fderiv_of_norm hn]
      exact ha
    · have hp : ((g w.proj : sphere (0 : R4) 1) : R4) = φ (w.proj : R4) := (hg _).symm
      have hd : DifferentiableAt ℝ b'.toFun (φ (w.proj : R4)) :=
        mdifferentiableAt_iff_differentiableAt.1
          (b'.mdifferentiableAt_toFun (hp ▸ sphere_subset_closedBall (g w.proj).2))
      have hd' : DifferentiableAt ℝ b.toFun (w.proj : R4) :=
        mdifferentiableAt_iff_differentiableAt.1
          (b.mdifferentiableAt_toFun (sphere_subset_closedBall w.proj.2))
      have hD : ∀ Ψ : R4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ R4, Differentiable ℝ Ψ := fun Ψ =>
        (contMDiff_iff_contDiff.1 Ψ.contMDiff).differentiable (by simp)
      have e : fderiv ℝ b'.toFun (φ (w.proj : R4)) (fderiv ℝ φ (w.proj : R4) a) =
          fderiv ℝ Φ (b.toFun (w.proj : R4)) (fderiv ℝ b.toFun (w.proj : R4) a) := by
        rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp _ hd (hD φ _),
          ← ContinuousLinearMap.comp_apply, ← fderiv_comp _ (hD Φ _) hd']
        exact congrArg (fun f => fderiv ℝ f (w.proj : R4) a) (funext hb)
      refine Bundle.TotalSpace.ext ((hb _).symm.trans (congrArg b'.toFun hp.symm)) (heq_of_eq ?_)
      show mfderiv (𝓡 4) (𝓡 4) Φ (b.toFun (w.proj : R4))
        (mfderiv (𝓡 4) (𝓡 4) b.toFun (w.proj : R4) a) = mfderiv (𝓡 4) (𝓡 4) b'.toFun
          ((g w.proj : sphere (0 : R4) 1) : R4) (fderiv ℝ φ (w.proj : R4) a)
      rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, mfderiv_eq_fderiv, hp]
      exact e.symm
  · rw [← hK.2]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨_, h.2.2 (mem_image_of_mem _ hw), (ht w).symm⟩

/-- A diffeomorphism that keeps the norm keeps the closed unit ball. -/
theorem image_closedBall_of_norm (hn : ∀ x, ‖φ x‖ = ‖x‖) :
    φ '' closedBall 0 1 = closedBall 0 1 := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx =>
    ⟨φ.symm x, ?_, φ.apply_symm_apply x⟩
  · simpa [mem_closedBall_zero_iff, hn] using hx
  · rw [mem_closedBall_zero_iff, ← hn, φ.apply_symm_apply]
    exact mem_closedBall_zero_iff.1 hx

/-- The image of a ball, reparametrised. -/
theorem exists_carriedBall
    (hΦ : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ)
    (hφ : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) φ)
    (hn : ∀ x, ‖φ x‖ = ‖x‖) (b : Ball (Manifold.Orientation.euclidean 4)) :
    ∃ b' : Ball (Manifold.Orientation.euclidean 4), ∀ x, b'.toFun (φ x) = Φ (b.toFun x) := by
  obtain ⟨U, hU, hcU, hs, hi, hp, -⟩ := (b.push Φ hΦ).exists_open'
  have hc : (Ball.standard.push φ.symm hφ.diffeomorph_symm).image ⊆ closedBall 0 1 := by
    rintro _ ⟨y, hy, rfl⟩
    show φ.symm y ∈ _
    rw [mem_closedBall_zero_iff, ← hn, φ.apply_symm_apply]
    exact mem_closedBall_zero_iff.1 hy
  obtain ⟨b', hb'⟩ := (Ball.standard.push φ.symm hφ.diffeomorph_symm).exists_image
    (o' := Manifold.Orientation.euclidean 4) hU (hc.trans hcU) hs hi (fun x hx _ => hp x hx)
    fun x _ _ => BoundarylessManifold.isInteriorPoint
  refine ⟨b', fun x => ?_⟩
  rw [hb']
  show Φ (b.toFun (φ.symm (φ x))) = _
  rw [φ.symm_apply_apply]

/-- The points of the image of a ball. -/
theorem image_carriedBall (hn : ∀ x, ‖φ x‖ = ‖x‖) {b b' : Ball (Manifold.Orientation.euclidean 4)}
    (hb : ∀ x, b'.toFun (φ x) = Φ (b.toFun x)) : b'.image = Φ '' b.image := by
  rw [Ball.image, Ball.image, ← image_closedBall_of_norm hn, image_image, image_image,
    image_closedBall_of_norm hn]
  exact image_congr fun x _ => hb x

variable {N : ℕ} {k : Type} [CommRing k]

/-- **The image of a diagram** under a diffeomorphism that keeps the norm, with its balls
reparametrised, and its value: the links are moved on the sphere. -/
theorem exists_carriedDiagram (A : Theory.{0} k N)
    (hΦ : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ)
    (hn : ∀ x, ‖Φ x‖ = ‖x‖) (hΦg : ∀ p : sphere (0 : R4) 1, Φ p = g p)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    {ι : Type} [Fintype ι] [LinearOrder ι] {φ : ι → R4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ R4}
    {γ : ι → sphere (0 : R4) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : R4) 1}
    (hφ : ∀ i, (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4)
      (φ i)) (hφn : ∀ i x, ‖φ i x‖ = ‖x‖) (hφγ : ∀ i (p : sphere (0 : R4) 1), φ i p = γ i p)
    (hγ : ∀ i, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (γ i))
    {L L' : ι → SphereLink} {T T' : SphereLink} (hL : ∀ i, (L i).IsMappedTo (γ i) (L' i))
    (hT : T.IsMappedTo g T') (D : Lasagna.Diagram L T) :
    ∃ D' : Lasagna.Diagram L' T', D'.surface = D.surface.push Φ ∧
      (∀ i x, (D'.ball i).toFun (φ i x) = Φ ((D.ball i).toFun x)) ∧
      ∀ (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
        DirectSum.of (fun p => A.space T' p) (D'.surface.degree N d)
            (A.evaluate D' d fun i =>
              A.transport (γ i) (hγ i) (L i) (L' i) (hL i) (d i) (v i)) =
          DirectSum.of (fun p => A.space T' p) (D.surface.degree N d)
            (A.transport g hg T T' hT _ (A.evaluate D d v)) := by
  choose b hb using fun i => exists_carriedBall hΦ (hφ i) (hφn i) (D.ball i)
  have himg : ∀ i, (b i).image = Φ '' (D.ball i).image := fun i =>
    image_carriedBall (hφn i) (hb i)
  have hsph : ∀ i p, (b i).sphereMap (γ i p) = Φ ((D.ball i).sphereMap p) := fun i p => by
    show (b i).toFun (γ i p) = _
    rw [← hφγ, hb]
    rfl
  have hcar : ∀ i, (b i).sphereMap '' (L' i).carrier =
      Φ '' ((D.ball i).sphereMap '' (L i).carrier) := fun i => by
    rw [OrientedFramedLink.carrier_eq_image (hL i), image_image, image_image]
    exact image_congr fun p _ => hsph i p
  have hst : Ball.standard.sphereMap '' T'.carrier =
      Φ '' (Ball.standard.sphereMap '' T.carrier) := by
    rw [OrientedFramedLink.carrier_eq_image hT, image_image, image_image]
    exact image_congr fun p _ => (hΦg p).symm
  let D' : Lasagna.Diagram L' T' :=
  { ball := b
    surface := D.surface.push Φ
    disjoint' := fun i j h => by
      show Disjoint (b i).image (b j).image
      rw [himg, himg]
      exact disjoint_image_of_injective Φ.injective (D.disjoint' h)
    inter_image' := fun i => by
      show Φ '' D.surface.carrier ∩ _ = _
      rw [himg, ← image_inter (f := ⇑Φ) Φ.injective, D.inter_image' i, hcar]
    crosses' := fun i => crosses_push (hφn i) (hφγ i) (hb i) (hL i) (D.crosses' i)
    image_subset' := fun i => by
      rw [himg]
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_ball_zero_iff, hn]
      exact mem_ball_zero_iff.1 (D.image_subset' i hx)
    carrier_subset' := by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff, hn]
      exact mem_closedBall_zero_iff.1 (D.carrier_subset' hx)
    crosses_standard' := crosses_push hn hΦg (b := .standard) (fun _ => rfl) hT D.crosses_standard'
    boundary_eq' := by
      show Φ '' D.surface.boundary = _
      rw [D.boundary_eq', image_union, hst, image_iUnion]
      exact congrArg _ (iUnion_congr fun i => (hcar i).symm) }
  refine ⟨D', rfl, hb, fun d v => ?_⟩
  exact (A.evaluate_natural' D D' Φ (Equiv.refl ι) γ g
    ⟨rfl, rfl, rfl, fun i => (himg i).symm, fun i p => (hsph i p).symm, hγ, hL⟩ hΦ
    (image_closedBall_of_norm hn) hΦg hg hT d d v _ fun i => rfl).trans
    (by rw [koszulSign_refl, Units.val_one, one_smul])

/-- A vector of the sphere moved to the sphere of radius `t`. -/
theorem radialField_eq (t : ℝ) (v : TangentBundle (𝓡 3) (sphere (0 : R4) 1)) :
    radialField t v = ⟨t • (v.proj : R4), t • sphereVec v⟩ := by
  have h : fderiv ℝ (fun q : R4 => t • q) (v.proj : R4) = t • ContinuousLinearMap.id ℝ R4 :=
    ((hasFDerivAt_id _).const_smul t).fderiv
  exact Bundle.TotalSpace.ext rfl (heq_of_eq
    (DFunLike.congr_fun (mfderiv_eq_fderiv.trans h) (sphereVec v)))

/-- Where the map is radial, its differential keeps the vectors of the sphere and the radius. -/
theorem fderiv_of_radial (hr : ∀ (p : sphere (0 : R4) 1) (ρ : ℝ), 1 / 2 ≤ ρ →
    Φ (ρ • (p : R4)) = ρ • (g p : R4)) {t : ℝ} (ht : 1 / 2 < t)
    (v : TangentBundle (𝓡 3) (sphere (0 : R4) 1)) :
    fderiv ℝ Φ (t • (v.proj : R4)) (v.proj : R4) = g v.proj ∧
      fderiv ℝ Φ (t • (v.proj : R4)) (sphereVec v) = sphereVec (tangentMap (𝓡 3) (𝓡 3) g v) := by
  have hd : DifferentiableAt ℝ Φ (t • (v.proj : R4)) :=
    (contMDiff_iff_contDiff.1 Φ.contMDiff).differentiable (by simp) _
  constructor
  · have h1 : HasDerivAt (fun ρ : ℝ => Φ (ρ • (v.proj : R4)))
        (fderiv ℝ Φ (t • (v.proj : R4)) ((1 : ℝ) • (v.proj : R4))) t :=
      hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const _)
    have h2 : HasDerivAt (fun ρ : ℝ => ρ • (g v.proj : R4)) ((1 : ℝ) • (g v.proj : R4)) t :=
      (hasDerivAt_id t).smul_const _
    rw [one_smul] at h1 h2
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds ht] with ρ hρ using hr _ ρ hρ.le
  · have e := tangentMap_radialField hr ht.le v
    rw [radialField_eq, radialField_eq] at e
    have e' : mfderiv (𝓡 4) (𝓡 4) Φ (t • (v.proj : R4)) (t • sphereVec v) =
        t • sphereVec (tangentMap (𝓡 3) (𝓡 3) g v) :=
      congrArg (fun x : TangentBundle (𝓡 4) R4 => (x.2 : R4)) e
    rw [mfderiv_eq_fderiv] at e'
    exact smul_right_injective R4 (show t ≠ 0 by linarith) ((map_smul _ _ _).symm.trans e')

/-- **The image of a radial row** under the end of an isotopy of the sphere that is a translation
near the caps, and its value. -/
theorem exists_carriedRow (A : Theory.{0} k N) {ι : Type} [Fintype ι] [LinearOrder ι]
    {L L' : ι → SphereLink} {T T' : SphereLink} {D : Lasagna.Diagram L T} {K : ι → Set Space}
    {s : ι → ℝ} (h : IsRadialRow D K s)
    {G : ℝ → sphere (0 : R4) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : R4) 1}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × sphere (0 : R4) 1 => G q.1 q.2)
    (h0 : ∀ x, G 0 x = x)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (G 1)) {u : Space}
    (hu : ∀ i, ∀ᶠ x in 𝓝ˢ (K i), G 1 (stereoInv x) = stereoInv (x + u))
    (hL : ∀ i, (L i).IsMappedTo (G 1) (L' i)) (hT : T.IsMappedTo (G 1) T') :
    ∃ D' : Lasagna.Diagram L' T', IsRadialRow D' (fun i => (· + u) '' K i) s ∧
      ∀ (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
        DirectSum.of (fun p => A.space T' p) (D'.surface.degree N d)
            (A.evaluate D' d fun i => A.transport (G 1) hg (L i) (L' i) (hL i) (d i) (v i)) =
          DirectSum.of (fun p => A.space T' p) (D.surface.degree N d)
            (A.transport (G 1) hg T T' hT _ (A.evaluate D d v)) := by
  obtain ⟨Φ, hΦ, hn, hr⟩ := exists_shellExtension (.of_family hG h0 fun _ => rfl)
  have hp : ∀ p : sphere (0 : R4) 1, Φ p = G 1 p := fun p => by
    simpa using hr p 1 (by norm_num)
  obtain ⟨D', hS, hb, hv⟩ := exists_carriedDiagram A hΦ hn hp hg (fun _ => hΦ) (fun _ => hn)
    (fun _ => hp) (fun _ => hg) hL hT D
  have hsph : ∀ i p, (D'.ball i).sphereMap (G 1 p) = Φ ((D.ball i).sphereMap p) := fun i p => by
    show (D'.ball i).toFun (G 1 p) = _
    rw [← hp, hb]
    rfl
  refine ⟨D', ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i p hp => ?_, h.half_lt, h.lt_one,
    fun i => ?_, ?_, fun i v hv t ht => ?_, fun i v hv t ht => ?_⟩, hv⟩
  · exact (h.isCompact i).image (continuous_id.add_const u)
  · simp only [add_comm _ u]
    exact (h.convex i).translate u
  · exact (h.nonempty i).image _
  · rw [OrientedFramedLink.carrier_eq_image (hL i)] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨x, hx, rfl⟩ := h.mem i q hq
    exact ⟨x + u, mem_image_of_mem _ hx, ((hu i).self_of_nhdsSet x hx).symm⟩
  · rw [eventually_nhdsSet_iff_forall]
    rintro _ ⟨x, hx, rfl⟩
    have e : 𝓝 (x + u) = map (· + u) (𝓝 x) := ((Homeomorph.addRight u).map_nhds_eq x).symm
    rw [e, eventually_map]
    filter_upwards [eventually_nhdsSet_iff_forall.1 (hu i) x hx,
      eventually_nhdsSet_iff_forall.1 (h.cap i) x hx] with y hy hy'
    rw [← hy, hsph, hy', hr _ _ (h.half_lt i).le]
  · rw [hS]
    show Φ '' D.surface.carrier = _
    rw [h.carrier]
    ext y
    constructor
    · rintro ⟨_, ⟨i, p, hp, t, ht, rfl⟩, rfl⟩
      exact ⟨i, G 1 p, OrientedFramedLink.carrier_eq_image (hL i) ▸ mem_image_of_mem _ hp, t, ht,
        hr p t ((h.half_lt i).le.trans ht.1)⟩
    · rintro ⟨i, p, hp, t, ht, rfl⟩
      rw [OrientedFramedLink.carrier_eq_image (hL i)] at hp
      obtain ⟨p, hp, rfl⟩ := hp
      exact ⟨_, ⟨i, p, hp, t, ht, rfl⟩, hr p t ((h.half_lt i).le.trans ht.1)⟩
  · rw [← (hL i).1] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    have ht' := (h.half_lt i).trans_le ht.1
    obtain ⟨h1, h2⟩ := fderiv_of_radial hr ht' w
    rw [hS]
    refine ⟨_, h.frames i w hw t ht, Prod.ext ?_ ?_⟩
    · refine Bundle.TotalSpace.ext (hr _ _ ht'.le) (heq_of_eq ?_)
      exact (DFunLike.congr_fun mfderiv_eq_fderiv _).trans h1
    · refine Bundle.TotalSpace.ext (hr _ _ ht'.le) (heq_of_eq ?_)
      exact (DFunLike.congr_fun mfderiv_eq_fderiv _).trans h2
  · rw [← (hL i).2] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    have e := tangentMap_radialField hr ((h.half_lt i).le.trans ht.1) w
    rw [radialField_eq, radialField_eq] at e
    rw [hS]
    exact ⟨_, h.normal i w hw t ht, e⟩

end FurtherTheory.TreeChart

end
