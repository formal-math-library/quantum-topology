/-
The diagrams of nearby marked surfaces are linked.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HatPerturbations.Proofs.Nearby
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.HatSigns
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.MarkedSigns
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.NearbyLinks
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.SmoothPaths

/-!
# Links along a curve of marked surfaces

Let the complex structure of the surface of a weakly admissible pointed diagram move along a smooth
curve of marked surfaces, and let nearly symmetric paths move continuously over it.  If the discs
into which a disc of the hat complex can break are regular at the time zero, then the diagrams at
nearby times are linked, by diffeomorphisms that move points near the diagonal only, and through the
paths at the times between.

## Main definitions

* `FurtherProofs.ContactClass.farTuples V`: the points whose component in the neighbourhood `V` of
  the diagonal does not meet it.
* `FurtherProofs.ContactClass.AreKept A 𝒬`: sets of paths that such diffeomorphisms keep.
* `FurtherProofs.ContactClass.MarkedLink`: links between the diagrams of two marked surfaces.

## Main results

* `FurtherProofs.ContactClass.MarkedLink.trans`: links compose.
* `FurtherProofs.ContactClass.eventually_markedLink`: nearby times.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.Degeneration FloerAnalysis.SymFamily FurtherTheory.FloerNaturality
  FurtherProofs.FloerNaturality
open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace FurtherProofs.ContactClass

section FarTuples

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {V : Set (SymmetricProductSpace S d)}

/-- The points whose component in `V` contains no tuple with a repeated point. -/
def farTuples (V : Set (SymmetricProductSpace S d)) : Set (SymmetricProductSpace S d) :=
  {x | Disjoint (connectedComponentIn V x) (repeatedTuples S d)}

/-- Points off `V` are far from the diagonal. -/
theorem compl_farTuples_subset : (farTuples V)ᶜ ⊆ V := fun x hx => by_contra fun h => hx (by
  simp [farTuples, connectedComponentIn_eq_empty h])

/-- No tuple with a repeated point is far from the diagonal. -/
theorem repeatedTuples_subset_compl_farTuples (h : repeatedTuples S d ⊆ V) :
    repeatedTuples S d ⊆ (farTuples V)ᶜ := fun _ hx h' =>
  disjoint_left.1 h' (mem_connectedComponentIn (h hx)) hx

/-- The components that meet the diagonal form an open set. -/
theorem isOpen_compl_farTuples [LocallyConnectedSpace (SymmetricProductSpace S d)]
    (hV : IsOpen V) : IsOpen (farTuples V)ᶜ :=
  isOpen_iff_forall_mem_open.2 fun x hx => ⟨connectedComponentIn V x, fun y hy h =>
    hx (by rwa [farTuples, mem_ofPred_eq, ← connectedComponentIn_eq hy] at h),
    hV.connectedComponentIn, mem_connectedComponentIn (compl_farTuples_subset hx)⟩

variable [ChartedSpace ℂ S] {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']

/-- Diffeomorphisms carry points that are far from the diagonal to such points. -/
theorem mapsTo_farTuples (σ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') :
    MapsTo (symmetricHomeomorph σ) (farTuples V)
      (farTuples (symmetricHomeomorph (d := d) σ '' V)) := by
  intro x hx
  by_cases hV : x ∈ V
  · show Disjoint _ _
    rw [← (symmetricHomeomorph σ).image_connectedComponentIn hV]
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ h
    exact map_notMem_repeatedTuples σ.injective (disjoint_left.1 hx hy) h
  · show Disjoint _ _
    rw [connectedComponentIn_eq_empty fun h => hV
      ((symmetricHomeomorph σ).injective.mem_set_image.1 h)]
    exact empty_disjoint _

end FarTuples

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator} {m : Fin D.k}
  {X X' X'' : MarkedSurface D.Surface}
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace X.Carrier D.d)}
  {J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace X'.Carrier D.d)}
  {J'' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace X''.Carrier D.d)}
  {𝒬 : ∀ X : MarkedSurface D.Surface,
    ℝ → Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace X.Carrier D.d))}
  {t t' t'' : ℝ}

/-- The sets `𝒬 X r` of paths on the marked surfaces `X` are *kept* by the diffeomorphisms that are
isotopic to the identity relative to the points far from the diagonal. -/
def AreKept (A : AnalyticData D) (𝒬 : ∀ X : MarkedSurface D.Surface,
    ℝ → Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace X.Carrier D.d))) : Prop :=
  ∀ (X X' : MarkedSurface D.Surface) (Φ : SymmetricProductSpace X.Carrier D.d
      ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace X'.Carrier D.d),
    IsIsotopicRel (farTuples (markedData X A).nearDiagonal)
        ((symmetricHomeomorph (X.map.symm.trans X'.map)).symm ∘ Φ) →
      ∀ r, ∀ K ∈ 𝒬 X' r, carriedPath Φ.symm K ∈ 𝒬 X r

/-- The diagrams of the marked surfaces `X` and `X'` with the paths `J` and `J'` are linked by a
diffeomorphism that is isotopic to the identity relative to the points far from the diagonal, for
the generators in `S` and the discs that miss the `m`th basepoint, and through the paths in the sets
`𝒬 X r`. -/
def MarkedLink (A : AnalyticData D) (S : Set D.Generator) (m : Fin D.k)
    (𝒬 : ∀ X : MarkedSurface D.Surface,
      ℝ → Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace X.Carrier D.d)))
    (X X' : MarkedSurface D.Surface)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace X.Carrier D.d))
    (J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace X'.Carrier D.d)) (t t' : ℝ) :
    Prop :=
  SignedLink {J | IsTamedPath (torus (range ∘ (markedDiagram D X).lower))
      (torus (range ∘ (markedDiagram D X).upper)) J}
    {J | IsTamedPath (torus (range ∘ (markedDiagram D X').lower))
      (torus (range ∘ (markedDiagram D X').upper)) J}
    (IsHatClass (range ∘ (markedDiagram D X).lower) (range ∘ (markedDiagram D X).upper)
      ((markedDiagram D X).w m))
    (IsHatClass (range ∘ (markedDiagram D X').lower) (range ∘ (markedDiagram D X').upper)
      ((markedDiagram D X').w m)) (markedGenerator D X '' S) (markedGenerator D X' '' S) J J'
    (farTuples (markedData X A).nearDiagonal) (symmetricHomeomorph (X.map.symm.trans X'.map)) (𝒬 X)
    t t'

/-- The identity between two marked surfaces keeps the points far from the diagonal. -/
theorem mapsTo_farTuples_marked (X X' : MarkedSurface D.Surface) :
    MapsTo (symmetricHomeomorph (d := D.d) (X.map.symm.trans X'.map))
      (farTuples (markedData X A).nearDiagonal) (farTuples (markedData X' A).nearDiagonal) := by
  rw [nearDiagonal_markedData, nearDiagonal_markedData, ← image_image_marking _ X X']
  exact mapsTo_farTuples _

/-- Links between the diagrams of marked surfaces compose. -/
theorem MarkedLink.trans (h : MarkedLink A S m 𝒬 X X' J J' t t')
    (h' : MarkedLink A S m 𝒬 X' X'' J' J'' t' t'') (hP : AreKept A 𝒬) :
    MarkedLink A S m 𝒬 X X'' J J'' t t'' := by
  have h1 := SignedLink.trans h h' (mapsTo_farTuples_marked X X') (hP X X')
  rwa [show (symmetricHomeomorph (X.map.symm.trans X'.map)).trans
      (symmetricHomeomorph (X'.map.symm.trans X''.map)) =
        symmetricHomeomorph (d := D.d) (X.map.symm.trans X''.map) from Homeomorph.ext fun x => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    refine (congrArg (symmetricHomeomorph _) (symmetricMap_mk _ p)).trans
      ((symmetricMap_mk _ _).trans (Eq.trans ?_ (symmetricMap_mk _ p).symm))
    exact congrArg SymmetricProductSpace.mk (funext fun k => congrArg X''.map
      (X'.map.symm_apply_apply _))] at h1

/-- Links between the diagrams of marked surfaces can be inverted. -/
theorem MarkedLink.symm (h : MarkedLink A S m 𝒬 X X' J J' t t') (hP : AreKept A 𝒬) :
    MarkedLink A S m 𝒬 X' X J' J t' t := by
  have : CompactSpace X.Carrier := X.map.toHomeomorph.compactSpace
  have : CompactSpace (SymmetricProductSpace X.Carrier D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  exact SignedLink.symm h (mapsTo_farTuples_marked X' X) (hP X' X)

/-- **Nearby marked surfaces are linked**, if the discs into which a disc of the hat complex can
break are regular. -/
theorem eventually_markedLink {c : ℝ → MarkedSurface D.Surface}
    {J : ∀ t, EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (c t).Carrier D.d)}
    (hc : IsSurfaceFamily univ fun t => (c t).map)
    (hs : DependsSmoothly (E := Fin D.d → ℂ) (E' := fun _ => Fin D.d → ℂ)
      (Y := fun p : ℝ × ℝ => SymmetricProductSpace (c p.1).Carrier D.d)
      (fun p => SymmetricProductSpace.map (c p.1).map) (fun p => J p.1 p.2)
      (univ ×ˢ Icc (0 : ℝ) 1) (repeatedTuples D.Surface D.d)ᶜ)
    (hJ : ∀ t, (markedData (c t) A).IsPath (J t)) (hQ : AreKept A 𝒬) {r : ℝ → ℝ}
    (hr : ContDiff ℝ ∞ r) (hJP : ∀ t, J t ∈ 𝒬 (c t) (r t)) (hk : D.k = 1) (m : Fin D.k)
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
    (hanti : FlavourLevels.HasDomainAntichain D S) [Fact ((1 : ℝ≥0∞) ≤ 4)]
    (hreg : HasRegularHatSolutions (range ∘ (markedDiagram D (c 0)).lower)
      (range ∘ (markedDiagram D (c 0)).upper) ((markedDiagram D (c 0)).w m)
      (Subtype.val '' (markedGenerator D (c 0) '' S)) 4 (J 0)) :
    ∀ᶠ t in 𝓝 0, MarkedLink A S m 𝒬 (c 0) (c t) (J 0) (J t) (r 0) (r t) := by
  set A₀ := markedData (c 0) A with hA₀
  have : LocallyConnectedSpace (SymmetricProductSpace (c 0).Carrier D.d) :=
    ChartedSpace.locallyConnectedSpace (Fin D.d → ℂ) _
  have : CompactSpace (c 0).Carrier := (c 0).map.toHomeomorph.compactSpace
  have hV := A.toNearlySymmetricData.isOpen_nearDiagonal
  have hdV := A.toNearlySymmetricData.diagonal_subset
  have hJV : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ symmetricHomeomorph (c t).map '' A.nearDiagonal,
      ∀ v : Fin D.d → ℂ,
        J t s x v = complexStructurePath (SymmetricProductSpace (c t).Carrier D.d) s x v :=
    fun t s hs x hx v => (hJ t).2.1 s hs x (nearDiagonal_markedData (c t) A ▸ hx) v
  obtain ⟨τ, W, Φ, hτs, hτ, hWT, hF, himg, H⟩ := exists_isNearbyPaths
    (isContinuousCurve_of_dependsSmoothly hV hdV hc hJV hs) hJ
    (isOpen_compl_farTuples A₀.toNearlySymmetricData.isOpen_nearDiagonal)
    (repeatedTuples_subset_compl_farTuples A₀.toNearlySymmetricData.diagonal_subset)
    compl_farTuples_subset
  have hWV := hWT.trans compl_farTuples_subset
  obtain ⟨-, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := A₀.exists_isNearlySymmetric
  have htame := FarFloer.Signs.eventually_isTamedPath_pullbackPath hF hWV hdiag
    (pullbackPath_complexStructurePath (congrArg c hτ.self_of_nhds) (hF.apply_base)) hg (hJ 0)
    (markedDiagram D (c 0)).isCurveFamily_lower (markedDiagram D (c 0)).isCurveFamily_upper
    (markedDiagram D (c 0)).contMDiff_lower (markedDiagram D (c 0)).contMDiff_upper hVT
  have hJt := htame.mono fun a ha => ha (J (τ a)) (by rw [himg a]; exact hJ (τ a))
  have hball : ∀ {Q : ℝ → Prop}, (∀ᶠ a in 𝓝 0, Q a) →
      ∀ᶠ a in 𝓝 0, ∀ σ, Q (Real.smoothTransition σ * a) := fun {Q} hQ => by
    obtain ⟨ε, hε, h⟩ := eventually_nhds_iff_ball.1 hQ
    filter_upwards [ball_mem_nhds 0 hε] with a ha σ
    refine h _ (mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ (mem_ball_zero_iff.1 ha)))
    rw [norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg σ)]
    exact mul_le_of_le_one_left (norm_nonneg a) (Real.smoothTransition.le_one σ)
  filter_upwards [eventually_signedCount_eq H hF hWV (hJ 0) hk m (isClassClosed_marked (c 0) hS)
    hreg (hasDomainAntichain_marked (c 0) hanti) hJt, htame, hτ, hball hτ, hball hJt]
    with a hsum hta hτa hτσ htσ
  let L : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (c 0).Carrier D.d) :=
    fun σ => pullbackPath (Φ (Real.smoothTransition σ * a)) (J (τ (Real.smoothTransition σ * a)))
  have hL0 : L 0 = J 0 := by
    refine (congrArg (fun b => pullbackPath (Φ b) (J (τ b))) (?_ : _ = (0 : ℝ))).trans
      (pullbackPath_of_eq_zero hτ.self_of_nhds (Φ 0) hF.apply_base)
    rw [Real.smoothTransition.zero, zero_mul]
  have hL1 : L 1 = pullbackPath (Φ a) (J (τ a)) :=
    congrArg (fun b => pullbackPath (Φ b) (J (τ b))) (by rw [Real.smoothTransition.one, one_mul])
  have hLP : PassesThrough (𝒬 (c 0)) (r 0) (r (τ a)) L :=
    ⟨fun σ => r (Real.smoothTransition σ * a),
      hr.comp (Real.smoothTransition.contDiff.mul contDiff_const),
      fun σ hσ => congrArg r (by rw [Real.smoothTransition.zero_of_nonpos hσ, zero_mul]),
      fun σ hσ => congrArg r (by rw [Real.smoothTransition.one_of_one_le hσ, one_mul, hτa]),
      fun σ => (congrArg (fun b => 𝒬 (c 0) (r b)) (hτσ σ)).le (hQ (c 0) _ _
        (isIsotopicRel_of_isTrivialisedFamily hF (disjoint_compl_right.mono_right hWT) _) _ _
        (hJP _))⟩
  rw [← hτa]
  have hh : IsOrientationPreservingOn ((c 0).map.symm.trans (c (τ a)).map) univ :=
    hF.isOrientationPreservingOn (mem_univ a) A₀.toNearlySymmetricData.metric_mul_I
  obtain ⟨A', hA'⟩ := exists_data_of_eq (pushforward_markedDiagram (c 0) (c (τ a)) hh)
    (markedData (c (τ a)) A)
  have hpath := fun K => hA' K K HEq.rfl
  have hK := (hpath (J (τ a))).2 (hJ (τ a))
  have h1 := signedLink_of_isTrivialisedFamily (D := markedDiagram D (c 0))
    (R := fun a => (c (τ a)).Carrier) (K := J (τ a)) (L := L) hF hWV
    (disjoint_compl_right.mono_right hWT) hh A'
    (fun K hK => hta K (by rw [himg a]; exact (hpath K).1 hK)) hK (fun σ _ => htσ σ)
    ((continuousOn_pullbackPath_of_dependsSmoothly hV hdV hJV hs hτs
      (nearDiagonal_markedData (c 0) A ▸ hWV) hF).comp (Real.smoothTransition.continuous.mul
        continuous_const).continuousOn (mapsTo_univ _ _)) hLP hL1 m (hL0 ▸ hsum)
  rw [hL0] at h1
  set P := (markedDiagram D (c 0)).pushforward _ hh with hP
  obtain ⟨F, hFt⟩ := FloerAnalysis.Orientation.exists_framedTori P.isCurveFamily_lower
    P.isCurveFamily_upper P.crosses P.contMDiff_lower P.contMDiff_upper
  have hc : ∀ k : Circle → D.Surface, range ((c (τ a)).map ∘ k) =
      range ((c 0).map.symm.trans (c (τ a)).map ∘ ((c 0).map ∘ k)) := fun k => congrArg range
    (funext fun t => congrArg (c (τ a)).map ((c 0).map.symm_apply_apply (k t)).symm)
  have ha : range ∘ (markedDiagram D (c (τ a))).lower = range ∘ P.lower := funext fun k => hc _
  have hb : range ∘ (markedDiagram D (c (τ a))).upper = range ∘ P.upper := funext fun k => hc _
  have h2 := signedLink_of_perm (a := range ∘ P.lower) (b := range ∘ P.upper)
    (a' := range ∘ (markedDiagram D (c (τ a))).lower)
    (b' := range ∘ (markedDiagram D (c (τ a))).upper) (π := 1) (ρ := 1)
    (G := (markedDiagram D (c 0)).pushGenerator _ hh '' (markedGenerator D (c 0) '' S))
    (G' := markedGenerator D (c (τ a)) '' S) (J := J (τ a)) extendsToTamed_self extendsToTamed_self
    (congrFun ha) (congrFun hb) (FarFloer.Signs.hasTransports_of_tamed hFt fun _ h => h)
    (FarFloer.Signs.isTamedPath_of_isPath hK)
    (ha ▸ hb ▸ FarFloer.Signs.isTamedPath_of_isPath hK) (fun x x' hx => ?_) (z := P.w m)
    (z' := (markedDiagram D (c (τ a))).w m)
    (congrArg (c (τ a)).map ((c 0).map.symm_apply_apply (D.w m))) univ (hJP (τ a))
  · exact h1.trans h2 (mapsTo_univ _ _) (hQ (c 0) (c (τ a)))
  · have hy : ∀ y, ((markedDiagram D (c 0)).pushGenerator _ hh (markedGenerator D (c 0) y)).1 =
        (markedGenerator D (c (τ a)) y).1 := pushGenerator_markedGenerator (c 0) (c (τ a)) hh
    constructor
    · rintro ⟨_, ⟨y, hyS, rfl⟩, rfl⟩
      exact ⟨y, hyS, Subtype.ext ((hy y).symm.trans hx)⟩
    · rintro ⟨y, hyS, rfl⟩
      exact ⟨_, ⟨y, hyS, rfl⟩, Subtype.ext ((hy y).trans hx.symm)⟩

end FurtherProofs.ContactClass

end
