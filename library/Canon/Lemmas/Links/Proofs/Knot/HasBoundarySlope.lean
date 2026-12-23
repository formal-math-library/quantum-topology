import Canon.Bridge.Proofs.Slope.BoundarySlope
import Canon.Bridge.Proofs.Slope.OrientableSlope
import Canon.Lemmas.Topology.SuperlevelComponent

/-!
# The two notions of a surface with a boundary slope

Let `K` be a knot in an oriented 3-manifold.  The exterior of `K` is cut out by a smooth tube
`T : Knot.Tube K`, whose boundary torus has the coordinates of `T`, or by a topological solid torus
`τ`, whose boundary torus has those of `τ`.  `Knot.Tube.HasBoundarySlope` and
`Canon.HasBoundarySlope` say when a properly embedded surface of the exterior meets this torus in
circles of slope `p/q`; the second asks moreover that the surface be essential.

## Main results

* `isSlopeCurve_image_iff`: the simple closed curves of slope `p/q` on the boundary of a tube are
  the images of the curves in the class of `p μ + q λ` on the standard torus.
* `hasBoundarySlope_iff`: for the solid torus `τ` of a tube `T`, a surface has boundary slope `p/q`
  in the sense of `Canon.HasBoundarySlope` exactly when it is essential and has boundary slope `p/q`
  in the sense of `Knot.Tube.HasBoundarySlope`.
* `exists_tube_hasBoundarySlope_iff`: in the 3-sphere the same holds for any solid torus `τ` about
  the knot that is Seifert framed and preserves orientation, with a homeomorphism of the exteriors.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published.Links.BoundarySlope

/-- A subset is a proper surface exactly when it is closed and, near each of its points, the plane
`x₂ = 0` in a chart to the half-space. -/
theorem isProperSubmanifold_iff {N : Type*} [TopologicalSpace N] {S : Set N} :
    TopManifold.IsProperSubmanifold 3 2 S ↔ IsClosed S ∧
      ∀ p ∈ S, ∃ e : OpenPartialHomeomorph N (EuclideanHalfSpace 3),
        p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ (e x).1 2 = 0 :=
  ⟨fun h => ⟨h.2.1, fun _ hp =>
      Canon.exists_halfSpaceChart_of_charts (h.exists_middleLevelChart hp)⟩,
    fun ⟨hS, h⟩ => Manifold3.isProperSubmanifold_of_sideCharts hS fun p hp =>
      let ⟨e, hpe, he⟩ := h p hp; ⟨e, he, hpe⟩⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {K : Knot.Link (𝓡 3) M 1} {p q s : ℤ}

/-- **Curves of slope `p/q`.**  A set of the standard torus is carried to a simple closed curve of
slope `p/q` on the boundary torus of a tube, by the coordinates of the tube or their inverses,
exactly when it is a simple closed curve in the class of `p μ + q λ`. -/
theorem isSlopeCurve_image_iff (T : Knot.Tube L) (i : Fin n) (hs : s = 1 ∨ s = -1)
    (hpq : IsCoprime p q) {C : Set Canon.Torus} :
    T.IsSlopeCurve i (T.boundaryParam i s '' C) p q ↔
      (Canon.Slope.ofCoprime p q hpq).IsRepresentedBy C := by
  refine ⟨fun hC => ?_, T.isSlopeCurve_image_of_isRepresentedBy i hs⟩
  obtain ⟨γ, hγ, hr, h₁, h₂⟩ := hC.exists_loop
  let f : C(Circle, Circle) := ⟨fun z => z ^ s, continuous_zpow s⟩
  let γ' : C(Circle, Canon.Torus) :=
    (f.comp (ContinuousMap.fst.comp γ)).prodMk (f.comp (ContinuousMap.snd.comp γ))
  have hpow : ∀ z : Circle, (z ^ s) ^ s = z := fun z => by rcases hs with rfl | rfl <;> simp
  have hval : ∀ u, T.boundaryParam i s (γ' u) = T i (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ)) :=
    fun u => by
      change T.circleTube i (((γ u).1 ^ s) ^ s, (((γ u).2 ^ s) ^ s : Circle)) = _
      rw [hpow, hpow]
      rfl
  have hinj : Function.Injective γ' := fun u v e => hγ (Prod.ext
    ((hpow _).symm.trans ((congrArg (fun w : Canon.Torus => w.1 ^ s) e).trans (hpow _)))
    ((hpow _).symm.trans ((congrArg (fun w : Canon.Torus => w.2 ^ s) e).trans (hpow _))))
  obtain rfl : range γ' = C := (T.injective_boundaryParam i hs).image_injective (by
    rw [← hr, ← range_comp]
    exact congrArg range (funext hval))
  have hf : ∀ g : C(Circle, Circle), Circle.degree (f.comp g) = s * Circle.degree g := fun g => by
    rw [Circle.degree_comp, Circle.degree_zpow]
  have hsu : IsUnit s := by rcases hs with rfl | rfl <;> simp
  have hpq' : IsCoprime (s * p) (s * q) := (isCoprime_mul_unit_left hsu p q).2 hpq
  rw [(Canon.Slope.ofCoprime_eq_iff hpq hpq').2 (by rcases hs with rfl | rfl <;> simp)]
  exact Canon.isRepresentedBy_range_of_degree hpq' γ' hinj
    ((hf _).trans (congrArg _ h₁)) ((hf _).trans (congrArg _ h₂))

variable [IsManifold (𝓡 3) ∞ M]

/-- The coordinates of the boundary torus of a tube, or their inverses, embed the standard torus. -/
theorem isEmbedding_boundaryParam (T : Knot.Tube L) (i : Fin n) (hs : s = 1 ∨ s = -1) :
    IsEmbedding (T.boundaryParam i s) := by
  have hval : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have h : IsEmbedding fun x : Canon.Torus => (x.1 ^ s, ((x.2 ^ s : Circle) : ℂ)) := by
    rcases hs with rfl | rfl
    · simp only [zpow_one]
      exact IsEmbedding.id.prodMap IsEmbedding.subtypeVal
    · simp only [zpow_neg_one]
      exact (Homeomorph.inv Circle).isEmbedding.prodMap
        (IsEmbedding.subtypeVal.comp (Homeomorph.inv Circle).isEmbedding)
  exact (T.isOpenEmbedding_circleTube i).isEmbedding.comp h

/-- A set meets the boundary torus of a tube in curves of slope `p/q` exactly when it does so in
the coordinates of the tube or their inverses. -/
theorem hasSlopeCurves_iff (T : Knot.Tube K) (hs : s = 1 ∨ s = -1) (hpq : IsCoprime p q)
    {S : Set M} :
    T.HasSlopeCurves S p q ↔ (T.boundaryParam 0 s ⁻¹' S).Nonempty ∧
      ∀ x ∈ T.boundaryParam 0 s ⁻¹' S, (Canon.Slope.ofCoprime p q hpq).IsRepresentedBy
        (connectedComponentIn (T.boundaryParam 0 s ⁻¹' S) x) := by
  have hset : S ∩ T.boundaryTorus 0 = T.boundaryParam 0 s '' (T.boundaryParam 0 s ⁻¹' S) := by
    rw [image_preimage_eq_inter_range, T.range_boundaryParam 0 hs]
  rw [Knot.Tube.HasSlopeCurves, hset, image_nonempty, forall_mem_image]
  refine and_congr_right fun _ => forall₂_congr fun x _ => ?_
  rw [← (isEmbedding_boundaryParam T 0 hs).image_connectedComponentIn_eq,
    isSlopeCurve_image_iff T 0 hs hpq]

/-- The solid torus of a tube of a knot, in the parameters `(z, w)` with `‖w‖ ≤ 1`. -/
def solidTorus (T : Knot.Tube K) : Canon.SolidTorus → M :=
  Canon.closedUnitTube (T.circleTube 0)

/-- The solid torus of a tube is a tube of the other kind. -/
theorem isTube_solidTorus (T : Knot.Tube K) : Canon.IsTube (solidTorus T) :=
  ⟨T.circleTube 0, T.isOpenEmbedding_circleTube 0, fun _ => rfl⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A tube and its solid torus have the same exterior. -/
theorem knotExterior_solidTorus (T : Knot.Tube K) :
    Canon.knotExterior (solidTorus T) = T.exterior := by
  simp only [Canon.knotExterior, Canon.tubeExterior, iUnion_const, Knot.Tube.exterior,
    Knot.Tube.openTube]
  refine congrArg compl (Subset.antisymm ?_ fun x hx => ?_)
  · rintro _ ⟨⟨z, w⟩, hw, rfl⟩
    exact mem_iUnion.2 ⟨0, (Complex.arg (z : ℂ), (w : ℂ)),
      ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩, rfl⟩
  · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    refine ⟨(Circle.exp t, ⟨w, Metric.ball_subset_closedBall hw⟩), mem_ball_zero_iff.1 hw, ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact T.circleTube_exp 0 t w

/-- The exteriors of a tube and of its solid torus, as spaces. -/
def exteriorHomeomorph (T : Knot.Tube K) : Canon.knotExterior (solidTorus T) ≃ₜ ↥T.exterior :=
  Homeomorph.setCongr (knotExterior_solidTorus T)

/-- The two notions of a surface with a boundary slope, for a solid torus whose exterior is carried
to that of a smooth tube so that the boundary coordinates are kept or inverted. -/
theorem hasBoundarySlope_iff_of_homeomorph {o : Manifold.Orientation (𝓡 3) M} (T : Knot.Tube K)
    (h0 : T.IsZeroFramed) (ho : T.PreservesOrientation o) {X : Type*} [TopologicalSpace X]
    {τ : Canon.SolidTorus → X} (hτ : Canon.IsTube τ) (hs : s = 1 ∨ s = -1)
    (e : Canon.knotExterior τ ≃ₜ ↥T.exterior)
    (he : ∀ x, (e (hτ.isTubeFamily.boundaryTorus () x) : M) = T.boundaryParam 0 s x)
    (hpq : IsCoprime p q) {S : Set (Canon.knotExterior τ)} :
    Canon.HasBoundarySlope hτ S (Canon.Slope.ofCoprime p q hpq) ↔
      Canon.IsEssentialSurface S ∧ T.HasBoundarySlope o (e '' S) p q := by
  have hpre : hτ.isTubeFamily.boundaryTorus () ⁻¹' S =
      T.boundaryParam 0 s ⁻¹' (Subtype.val '' (e '' S)) := by
    ext x
    rw [mem_preimage, mem_preimage, ← he, Subtype.val_injective.mem_set_image,
      e.injective.mem_set_image]
  have hprop : TopManifold.IsProperSubmanifold 3 2 (e '' S) ↔
      TopManifold.IsProperSubmanifold 3 2 S :=
    ⟨fun h => by simpa [← image_comp] using h.image_homeomorph e.symm,
      fun h => h.image_homeomorph e⟩
  rw [Knot.Tube.HasBoundarySlope, hprop, hasSlopeCurves_iff T hs hpq, ← hpre,
    isProperSubmanifold_iff]
  exact ⟨fun h => ⟨h.1, h0, ho, ⟨h.1.1.isClosed, h.4⟩, h.2, h.3⟩,
    fun h => ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.2.1.2⟩⟩

/-- **The two notions of a surface with a boundary slope agree.**  Let the tube `T` of a knot in an
oriented 3-manifold be zero-framed and preserve orientation.  A subset of its exterior has boundary
slope `p/q` in the sense of `Canon.HasBoundarySlope` exactly when it is an essential surface and has
boundary slope `p/q` in the sense of `Knot.Tube.HasBoundarySlope`, where the surface need not be
essential. -/
theorem hasBoundarySlope_iff {o : Manifold.Orientation (𝓡 3) M} (T : Knot.Tube K)
    (h0 : T.IsZeroFramed) (ho : T.PreservesOrientation o) (hpq : IsCoprime p q)
    {S : Set (Canon.knotExterior (solidTorus T))} :
    Canon.HasBoundarySlope (isTube_solidTorus T) S (Canon.Slope.ofCoprime p q hpq) ↔
      Canon.IsEssentialSurface S ∧ T.HasBoundarySlope o (exteriorHomeomorph T '' S) p q :=
  hasBoundarySlope_iff_of_homeomorph T h0 ho (isTube_solidTorus T) (.inl rfl) _
    (fun x => by rw [Knot.Tube.boundaryParam, zpow_one, zpow_one]; rfl) hpq

/-- For knots of the 3-sphere, every solid torus that is Seifert framed and preserves orientation
has the surfaces with a boundary slope of some smooth tube: a homeomorphism of the exteriors carries
the ones to the others. -/
theorem exists_tube_hasBoundarySlope_iff
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {τ : Canon.SolidTorus → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hτ : Canon.IsTube τ)
    (ho : Canon.IsOrientationPreservingTube τ) (hF : Canon.IsSeifertFramed τ)
    (hK : Canon.tubeCore τ = K.carrier) :
    ∃ (T : Knot.Tube K) (e : Canon.knotExterior τ ≃ₜ ↥T.exterior),
      ∀ (p q : ℤ) (hpq : IsCoprime p q) (S : Set (Canon.knotExterior τ)),
        Canon.HasBoundarySlope hτ S (Canon.Slope.ofCoprime p q hpq) ↔
          Canon.IsEssentialSurface S ∧
            T.HasBoundarySlope (Manifold.sphereOrientation 3) (e '' S) p q := by
  obtain ⟨T, h0, hT, s, e, hs, he⟩ := Knot.Tube.exists_exteriorHomeomorph_preferred hτ ho hF hK
  exact ⟨T, e, fun p q hpq S => hasBoundarySlope_iff_of_homeomorph T h0 hT hτ hs e he hpq⟩

end Published.Links.BoundarySlope
