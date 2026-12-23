/-
Short necks over nearby surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.Persistence
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NeckStrips
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PositiveNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.SewnDiffeomorph

/-!
# Short necks over nearby surfaces

Let the complex structure of the surface of a diagram move along a curve of marked surfaces that is
constant on a disc, and let paths of structures move continuously over it.  If the discs of the
first path have positive index, then so have those of all short necks over nearby paths, with one
bound for their length.  Otherwise there are discs of index at most zero on shorter and shorter
necks over surfaces that tend to the first one, and their points outside tend to a chain of discs.

## Main result

* `FurtherProofs.FloerNaturality.eventually_isPositivePath_of_isShortNeck`: the nearby surfaces.
-/

open MeasureTheory Set Metric Filter Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open SymmetricProductSpace FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open FloerAnalysis.SymFamily HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {S : Set D.Generator}

/-- The bound of the low domains is kept. -/
theorem hasLowDomainBound_marked (X : MarkedSurface D.Surface) {B : ℕ}
    (hB : HasLowDomainBound D S B) :
    HasLowDomainBound (markedDiagram D X) (markedGenerator D X '' S) B := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ φ f μ e hμ hf hle h0 q hq
  obtain ⟨φ, rfl⟩ := (D.pushClass X.map X.isOrientationPreservingOn x.1 y.1).surjective φ
  rw [offCurves_marked] at hq h0
  obtain ⟨q, hq, rfl⟩ := hq
  exact hB x hx y hy φ (f ∘ X.map) μ e
    ((D.isMaslovIndex_pushClass_iff X.map X.isOrientationPreservingOn x y φ μ).1 hμ)
    (isDomain_marked X hf) hle (fun p hp => h0 _ (mem_image_of_mem _ hp)) q hq

/-- A disc over one marked surface, read over another one. -/
theorem exists_disc_marked (X Y : MarkedSurface D.Surface) {x y : D.Generator}
    {g : C(closedBall (0 : ℂ) 1, SymmetricProductSpace Y.Carrier D.d)}
    (hg : IsWhitneyDisk (torus (range ∘ (markedDiagram D Y).lower))
      (torus (range ∘ (markedDiagram D Y).upper)) (markedGenerator D Y x).1
      (markedGenerator D Y y).1 g) {f : Y.Carrier → ℤ}
    (hf : IsDomain (range ∘ (markedDiagram D Y).lower) (range ∘ (markedDiagram D Y).upper)
      (Quot.mk _ ⟨g, hg⟩) f) {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ (markedDiagram D Y).lower) (range ∘ (markedDiagram D Y).upper)
      (Quot.mk _ ⟨g, hg⟩) μ) :
    ∃ (g' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X.Carrier D.d))
      (hg' : IsWhitneyDisk (torus (range ∘ (markedDiagram D X).lower))
        (torus (range ∘ (markedDiagram D X).upper)) (markedGenerator D X x).1
        (markedGenerator D X y).1 g'),
      IsDomain (range ∘ (markedDiagram D X).lower) (range ∘ (markedDiagram D X).upper)
        (Quot.mk _ ⟨g', hg'⟩) (fun p => f (Y.map (X.map.symm p))) ∧
      IsMaslovIndex (range ∘ (markedDiagram D X).lower) (range ∘ (markedDiagram D X).upper)
        (Quot.mk _ ⟨g', hg'⟩) μ ∧
      ∀ z, g' z = symmetricHomeomorph X.map ((symmetricHomeomorph Y.map).symm (g z)) := by
  have hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1
      (((symmetricHomeomorph (d := D.d) Y.map).symm :
        C(_, SymmetricProductSpace D.Surface D.d)).comp g) :=
    MaslovTransport.isWhitneyDisk_comp _ (D.mapsTo_push_symm Y.map D.lower)
      (D.mapsTo_push_symm Y.map D.upper) ((symmetricHomeomorph Y.map).symm_apply_apply _)
      ((symmetricHomeomorph Y.map).symm_apply_apply _) hg
  have hcls : D.pushClass Y.map Y.isOrientationPreservingOn x.1 y.1 (Quot.mk _ ⟨_, hu⟩) =
      Quot.mk _ ⟨g, hg⟩ := congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z =>
        (symmetricHomeomorph Y.map).apply_symm_apply _))
  have hf' := isDomain_marked Y (φ := Quot.mk _ ⟨_, hu⟩) (by rw [hcls]; exact hf)
  have hμ' := (D.isMaslovIndex_pushClass_iff Y.map Y.isOrientationPreservingOn x y
    (Quot.mk _ ⟨_, hu⟩) μ).1 (by rw [hcls]; exact hμ)
  have hv := MaslovTransport.isWhitneyDisk_comp
    (symmetricHomeomorph (d := D.d) X.map : C(_, SymmetricProductSpace X.Carrier D.d))
    (D.mapsTo_push X.map D.lower) (D.mapsTo_push X.map D.upper) rfl rfl hu
  refine ⟨_, hv, fun p hp n => ?_, (D.isMaslovIndex_pushClass_iff X.map X.isOrientationPreservingOn
    x y (Quot.mk _ ⟨_, hu⟩) μ).2 hμ', fun z => rfl⟩
  rw [offCurves_marked] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have hq' : f (Y.map (X.map.symm (X.map q))) = f (Y.map q) :=
    congrArg (fun a => f (Y.map a)) (X.map.symm_apply_apply q)
  show _ ↔ n = f (Y.map (X.map.symm (X.map q)))
  rw [hq']
  exact (D.isClassMultiplicity_pushClass_iff X.map X.isOrientationPreservingOn x.1 y.1
    (Quot.mk _ ⟨_, hu⟩) q n).trans (hf' q hq n)

/-- A map that carries one coordinate to another one is holomorphic on the disc. -/
theorem IsMatched.mdifferentiableAt {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    {c : BoundaryCoordinates X 1} {c' : BoundaryCoordinates Y 1}
    {Z : X ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y} (h : IsMatched c c' Z) {x : X}
    (hx : x ∈ (c.coord 0).source) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Z x := by
  have hv : c.coord 0 x ∈ (c'.coord 0).target := by
    rw [h.target', ← h.target]
    exact (c.coord 0).map_source hx
  refine (((contMDiffOn_symm_of_mem_maximalAtlas (c'.coord_mem 0)).contMDiffAt
    ((c'.coord 0).open_target.mem_nhds hv)).comp x ((contMDiffOn_of_mem_maximalAtlas
      (c.coord_mem 0)).contMDiffAt ((c.coord 0).open_source.mem_nhds hx))).mdifferentiableAt
        (by simp) |>.congr_of_eventuallyEq ?_
  filter_upwards [(c.coord 0).open_source.mem_nhds hx] with z hz
  exact ((c'.coord 0).left_inv (h.mem_source z hz)).symm.trans (congrArg _ (h.coord_eq z hz))

/-- Maps that carry coordinates are composed. -/
theorem IsMatched.trans {X Y Y' : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Y'] [ChartedSpace ℂ Y']
    {c : BoundaryCoordinates X 1} {c' : BoundaryCoordinates Y 1} {c'' : BoundaryCoordinates Y' 1}
    {Z : X ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y} {Z' : Y ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y'} (h : IsMatched c c' Z)
    (h' : IsMatched c' c'' Z') : IsMatched c c'' (Z.trans Z') :=
  ⟨h.target, h'.target', fun x hx => h'.mem_source _ (h.mem_source x hx),
    fun x hx => (h'.coord_eq _ (h.mem_source x hx)).trans (h.coord_eq x hx)⟩

section Sequence

variable {A : AnalyticData D} {U : Set AngleTorus} {K : ℝ≥0} {κ : Type*} [TopologicalSpace κ]
  [CompactSpace κ] [SeqCompactSpace κ] {P : κ → EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}
  (hP : Continuous P) (hstr : ∀ i, IsTorusStructure (P i)) {X₀ : MarkedSurface D.Surface}
  {c : ℝ → MarkedSurface D.Surface}
  {Φ : ∀ a, SymmetricProductSpace X₀.Carrier D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (c a).Carrier D.d} {W : Set (SymmetricProductSpace X₀.Carrier D.d)}
  (hF : IsTrivialisedFamily (T := fun a => (c a).Carrier) (fun a => X₀.map.symm.trans (c a).map) Φ
    (markedData X₀ A).metric (fun a => (markedData (c a) A).metric) univ 0 W)
  (hW : W ⊆ (markedData X₀ A).nearDiagonal) {J₀ : (markedDiagram D X₀).target.Path D.d}
  (hJ₀ : (markedData X₀ A).IsPath J₀)
  (hpos : IsPositivePath (D := markedDiagram D X₀) (markedGenerator D X₀ '' S) J₀) (hk : D.k = 1)
  {B : ℕ} (hB : HasLowDomainBound D S B) (hU : U ∈ 𝓝 (AngleTorus.mk 1 1))
  {N₀ : NeckPlace (markedDiagram D X₀)}
  (hN₀ : ∀ q ∈ (N₀.coord.coord 0).source, ‖N₀.coord.coord 0 q‖ < 1 → ∀ p : Fin D.d → X₀.Carrier,
    (∃ i, p i = q) → SymmetricProductSpace.mk p ∈ (markedData X₀ A).nearDiagonal)
  {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) {J : ∀ n, (markedDiagram D (c (t n))).target.Path D.d}
  (hJ : ∀ n, (markedData (c (t n)) A).IsPath (J n))
  (hJt : Tendsto (fun n => pullbackPath (Φ (t n)) (J n)) atTop (𝓝 J₀))
  {N : ∀ n, NeckPlace (markedDiagram D (c (t n)))}
  (hN : ∀ n, IsMatched N₀.coord (N n).coord (X₀.map.symm.trans (c (t n)).map))

include hP hstr hF hW hJ₀ hpos hk hB hU hN₀ ht hJ hJt hN

/-- Some discs of index at most zero of a sequence of short necks over converging paths are
constant. -/
theorem exists_disc_eq_of_tendsto {x y : D.Generator} (hx : x ∈ S) (hy : y ∈ S) {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) {r : ℕ → κ}
    {M : ∀ n, ShortNeck (N n) (markedData (c (t n)) A) (J n) U K (b n) (P (r n))}
    (X : ∀ n, (M n).LowDisc (markedGenerator D (c (t n)) x) (markedGenerator D (c (t n)) y))
    {q₀ : X₀.Carrier} (hq₀ : q₀ ∈ (N₀.coord.coord 0).source)
    (hq₁ : 1 / 2 < ‖N₀.coord.coord 0 q₀‖) (hq₂ : ‖N₀.coord.coord 0 q₀‖ < 1) {k : ℕ}
    (hk' : ∀ n (h : (M n).marking.Carrier → ℤ),
      IsDomain (range ∘ (M n).diagram.lower) (range ∘ (M n).diagram.upper) (X n).whitneyClass h →
        h ((M n).outer (X₀.map.symm.trans (c (t n)).map q₀)) = k) :
    ∃ n, ∀ z, (X n).disc z = ((M n).generator (markedGenerator D (c (t n)) x)).1 := by
  choose g hg f μ m h hf hμ hidx hh hmod hbd hconst using fun n =>
    (X n).exists_domain hk (hasLowDomainBound_marked (c (t n)) hB) (mem_image_of_mem _ hx)
      (mem_image_of_mem _ hy)
  -- the disc of the necks
  have hfk : ∀ n, f n (X₀.map.symm.trans (c (t n)).map q₀) + m n = k := fun n => by
    rw [← hk' n (h n) (hh n)]
    refine ((hmod n).old _ ((M n).shrunk.mem_oldMap_source fun h => ?_)
      (mem_offCurves_of_mem_coord (hc := (N n).target) (hdis := (N n).disjoint)
        ((hN n).mem_source q₀ hq₀))).symm
    have h3 := h.2
    rw [(hN n).coord_eq q₀ hq₀] at h3
    linarith [(M n).size_le, (M n).shrunk.pos, (M n).lt]
  have hv := fun n => (X n).isNeckStrip (hf n) (hh n) (hmod n) (fun q hq => (hbd n q hq).2)
    ((hN n).mem_source q₀ hq₀) (hfk n)
  obtain ⟨ψ, l, Z', ε, hψ, hε, H⟩ := exists_crossing_squares hP hstr hv hU (fun _ => rfl) hb
  obtain ⟨c₀, hc₀, htame⟩ := exists_forall_le_im hP hstr
  have : Subsingleton (Fin (markedDiagram D X₀).k) := hk ▸ inferInstance
  obtain ⟨V₁, V₂, hV₁, hV₂, hV⟩ := exists_dual_circleMaps_eq_one (D := markedDiagram D X₀)
    ⟨0, hk ▸ one_pos⟩ (N₀.coord.coord 0) N₀.target (N₀.disjoint.mono_right subset_union_left)
  -- the maps between the surfaces
  set σ : ∀ n, X₀.Carrier ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (c (t n)).Carrier :=
    fun n => X₀.map.symm.trans (c (t n)).map with hσ
  have hcirc : ∀ n (γ : Fin D.d → Circle → D.Surface),
      (fun i => σ n ∘ (X₀.map ∘ γ i)) = fun i => (c (t n)).map ∘ γ i := fun n γ =>
    funext fun i => funext fun s => congrArg (c (t n)).map (X₀.map.symm_apply_apply _)
  have hgen : ∀ n (z : D.Generator), symmetricHomeomorph (σ n) (markedGenerator D X₀ z).1 =
      (markedGenerator D (c (t n)) z).1 := fun n =>
    pushGenerator_markedGenerator X₀ (c (t n)) (hF.isOrientationPreservingOn (mem_univ _)
      (markedData X₀ A).toNearlySymmetricData.metric_mul_I)
  have hgen' : ∀ n (z : D.Generator), (symmetricHomeomorph (σ n)).symm
      (markedGenerator D (c (t n)) z).1 = (markedGenerator D X₀ z).1 := fun n z =>
    (symmetricHomeomorph (σ n)).toEquiv.symm_apply_eq.2 (hgen n z).symm
  let V₀ : Fin D.d ⊕ Fin D.d → C(X₀.Carrier, Circle) := Sum.elim V₁ V₂
  let V : ∀ n, Fin D.d ⊕ Fin D.d → C((c (t n)).Carrier, Circle) := fun n i =>
    (V₀ i).comp ⟨(σ n).symm, (σ n).symm.continuous⟩
  have hVp : ∀ n i y, ClassExistence.productMap (V n i) y =
      ClassExistence.productMap (V₀ i) ((symmetricHomeomorph (d := D.d) (σ n)).symm y) :=
    fun n i y => by
    show ((points y).map (V n i)).prod =
      ((points (SymmetricProductSpace.map (σ n).symm y)).map (V₀ i)).prod
    rw [points_map, Multiset.map_map]
    rfl
  have hVone : ∀ n i, ∀ a ∈ ((N n).coord.coord 0).source, ‖(N n).coord.coord 0 a‖ ≤ 2 →
      V n i a = 1 := fun n i a ha ha' => by
    have h1 := (hN n).symm.mem_source a ha
    have h2 := (hN n).symm.coord_eq a ha
    rw [← h2] at ha'
    exact i.rec (fun i => (hV i _ h1 ha').1) fun i => (hV i _ h1 ha').2
  choose G hG hGe hGg using fun n i => (X (ψ n)).turnsAs (hg (ψ n)) (hf (ψ n)) (hh (ψ n))
    (hmod (ψ n)) (V (ψ n) i) (hVone (ψ n) i)
  -- the squares
  set δ : ℕ → ℝ := fun n => |ε n| + 1 / (n + 1)
  have hεδ : ∀ n, ε n < δ n := fun n =>
    (le_abs_self _).trans_lt (lt_add_of_pos_right _ (by positivity))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using hε.abs.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hout : ∀ n, IsOuterStrip (torus (range ∘ fun i => σ (ψ n) ∘ (markedDiagram D X₀).upper i))
      (torus (range ∘ fun i => σ (ψ n) ∘ (markedDiagram D X₀).lower i)) (J (ψ n))
      (markedData (c (t (ψ n))) A).metric (Z' n) (δ n) (K * B)
      (symmetricHomeomorph (σ (ψ n)) (markedGenerator D X₀ x).1)
      (symmetricHomeomorph (σ (ψ n)) (markedGenerator D X₀ y).1)
      fun z => (M (ψ n)).outerPoints (stripForm (X (ψ n)).disc z) := fun n => by
    have h1 := (hv (ψ n)).isOuterStrip hc₀ (htame (r (ψ n))) (hεδ n) (H n)
    rw [hgen, hgen, hcirc, hcirc]
    exact h1
  have hcount : ∀ q ∈ (N₀.coord.coord 0).source ∩
      N₀.coord.coord 0 ⁻¹' {ζ : ℂ | 1 / 2 < ‖ζ‖ ∧ ‖ζ‖ < 1}, ∀ᶠ n in atTop,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | z ∉ ⋃ i, closedBall (Z' n i) (δ n) ∧
          σ (ψ n) q ∈ points ((M (ψ n)).outerPoints (stripForm (X (ψ n)).disc z))}.Finite ∧
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | z ∉ ⋃ i, closedBall (Z' n i) (δ n) ∧
          σ (ψ n) q ∈ points ((M (ψ n)).outerPoints (stripForm (X (ψ n)).disc z))}.ncard ≤ k := by
    rintro q ⟨hq, hq1, hq2⟩
    filter_upwards [(hb.comp hψ.tendsto_atTop).eventually_lt_const one_half_pos] with n hn
    have h0 := (hN (ψ n)).coord_eq q hq
    have h1 := (hv (ψ n)).ncard_outerPoints_le ((hN (ψ n)).mem_source q hq)
      (by rw [h0]; exact hn.trans hq1) (by rw [h0]; exact hq2)
      (T := {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | z ∉ ⋃ i, closedBall (Z' n i) (δ n)})
      (sep_subset _ _) fun z hz => (H n z ⟨Ioo_subset_Icc_self hz.1.1, mem_univ _⟩ fun i =>
        (hεδ n).trans (not_le.1 fun h => hz.2 (mem_iUnion.2 ⟨i, h⟩))).1
    simpa only [mem_ofPred_eq, and_assoc] using h1
  -- the chain
  have hI : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ symmetricHomeomorph (σ (ψ n)) ''
      (markedData X₀ A).nearDiagonal, ∀ v : Fin D.d → ℂ, J (ψ n) s x v = Complex.I • v := by
    intro n s hs x hx
    refine (hJ (ψ n)).2.1 s hs x ?_
    rwa [nearDiagonal_markedData, ← image_image_marking A.nearDiagonal X₀ (c (t (ψ n))),
      ← nearDiagonal_markedData X₀ A]
  obtain ⟨ψ', l', p, u, hu, -, hp0, hp1, hchain, hcross, hturn⟩ := exists_outer_chain
    (D := markedDiagram D X₀) (A := markedData X₀ A) hF hW hJ₀ (ht.comp hψ.tendsto_atTop)
    (fun _ => mem_univ _) (fun n => (hJ (ψ n)).1) hI (hJt.comp hψ.tendsto_atTop) hδ hout
    (fun i => ClassExistence.productMap (d := D.d) (V₀ i)) (G := G)
    (fun n i z hz hd => (hG n i z hz (H n z hz fun j => (hεδ n).trans (hd j)).1).trans (hVp _ _ _))
    (fun n i => ⟨(hGe n i).1.trans ((hVp _ _ _).trans (congrArg _ (hgen' _ _))),
      (hGe n i).2.trans ((hVp _ _ _).trans (congrArg _ (hgen' _ _)))⟩) (p₀ := q₀)
    ((N₀.coord.coord 0).isOpen_inter_preimage (s := {ζ : ℂ | 1 / 2 < ‖ζ‖ ∧ ‖ζ‖ < 1})
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)))
    ⟨q₀, hq₀, hq₁, hq₂⟩ (fun q hq => N₀.source_subset hq₀ hq.1)
    (fun q hq => hN₀ q hq.1 hq.2.2)
    (fun n a ha => (hN (ψ n)).symm.mdifferentiableAt ((hN (ψ n)).mem_source a ha.1)) hcount
  -- the disc over the limit surface
  obtain ⟨n, hn⟩ := hturn.exists
  obtain ⟨g', hg', hf', hμ', hgg⟩ := exists_disc_marked X₀ (c (t (ψ (ψ' n)))) (hg (ψ (ψ' n)))
    (hf (ψ (ψ' n))) (hμ (ψ (ψ' n)))
  have hgσ : ∀ z, g' z = (symmetricHomeomorph (σ (ψ (ψ' n)))).symm (g (ψ (ψ' n)) z) := fun z =>
    (hgg z).trans (SymmetricProductSpace.map_map _ _ _)
  obtain ⟨-, -, h0⟩ := hpos.domain_eq_zero_of_chain hk (V := V₀) hV₁ hV₂ (mem_image_of_mem _ hx)
    hg' hf' hμ' (hidx (ψ (ψ' n)) ▸ (X (ψ (ψ' n))).index_le) hp0 hp1 hu (fun j => (hchain j).1)
    (fun j => (hchain j).2) (fun i Θ Θ' hΘ hΘ' => by
      obtain ⟨Θ₀, hΘ₀⟩ := Bubble.exists_angle_closedBall (G (ψ' n) i)
      rw [← hGg (ψ' n) i Θ₀ Θ hΘ₀ fun z => (hΘ z).trans
        ((congrArg _ (hgσ z)).trans (hVp _ _ _).symm)]
      exact hn i Θ₀ Θ' hΘ₀ hΘ') (p₀ := q₀)
    (mem_offCurves_of_mem_coord (hc := N₀.target) (hdis := N₀.disjoint) hq₀) fun N hN =>
      (hcross N hN).trans_eq (hfk _).symm
  refine ⟨ψ (ψ' n), hconst _ fun q hq => ?_⟩
  rw [offCurves_marked] at hq h0
  obtain ⟨q, hq, rfl⟩ := hq
  have h1 := h0 _ (mem_image_of_mem _ hq)
  rwa [X₀.map.symm_apply_apply] at h1

end Sequence

section Curve

variable {A : AnalyticData D} {U : Set AngleTorus} {K : ℝ≥0} {κ : Type*} [TopologicalSpace κ]
  [CompactSpace κ] [SeqCompactSpace κ] {P : κ → EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}
  (hP : Continuous P) (hstr : ∀ i, IsTorusStructure (P i)) {c : ℝ → MarkedSurface D.Surface}
  {J : ∀ t, (markedDiagram D (c t)).target.Path D.d} (hc : IsContinuousCurve A.nearDiagonal c J)
  (hJ : ∀ t, (markedData (c t) A).IsPath (J t))
  (hpos : IsPositivePath (D := markedDiagram D (c 0)) (markedGenerator D (c 0) '' S) (J 0))
  {N : NeckPlace D} (hA : ∀ x : SymmetricProductSpace D.Surface D.d,
    (∃ a ∈ points x, a ∈ (N.coord.coord 0).source) → x ∈ A.nearDiagonal)
  {N₀ : NeckPlace (markedDiagram D (c 0))} (hN₀ : IsMatched N.coord N₀.coord (c 0).map)
  (hk : D.k = 1) {B : ℕ} (hB : HasLowDomainBound D S B) (hU : U ∈ 𝓝 (AngleTorus.mk 1 1))

include hP hstr hc hJ hpos hA hN₀ hk hB hU

/-- Discs of index at most zero on short necks over nearby surfaces are constant. -/
theorem eventually_disc_eq_of_isContinuousCurve {x y : D.Generator} (hx : x ∈ S) (hy : y ∈ S)
    {q₀ : D.Surface} (hq₀ : q₀ ∈ (N.coord.coord 0).source) (hq₁ : 1 / 2 < ‖N.coord.coord 0 q₀‖)
    (hq₂ : ‖N.coord.coord 0 q₀‖ < 1) (k : ℕ) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (0 : ℝ), ∀ N' : NeckPlace (markedDiagram D (c p.2)),
      IsMatched N.coord N'.coord (c p.2).map → ∀ (i : κ)
      (M : ShortNeck N' (markedData (c p.2) A) (J p.2) U K p.1 (P i))
      (X : M.LowDisc (markedGenerator D (c p.2) x) (markedGenerator D (c p.2) y)),
      (∀ h : M.marking.Carrier → ℤ, IsDomain (range ∘ M.diagram.lower) (range ∘ M.diagram.upper)
        X.whitneyClass h → h (M.outer ((c p.2).map q₀)) = k) →
          ∀ z, X.disc z = (M.generator (markedGenerator D (c p.2) x)).1 := by
  obtain ⟨ε, τ, W, Φ, hε, hτ, hτid, -, hWV, hF⟩ :=
    hc.isSurfaceFamily.exists_isTrivialisedFamily isOpen_univ (mem_univ (0 : ℝ))
      (g := fun t => (markedData (c t) A).metric)
      (fun t _ => (markedData (c t) A).toNearlySymmetricData.metric_mul_I)
      (fun t _ => metric_markedData (c t) A)
      (markedData (c 0) A).toNearlySymmetricData.isOpen_nearDiagonal
      (markedData (c 0) A).toNearlySymmetricData.diagonal_subset
  have hτev : ∀ᶠ a in 𝓝 (0 : ℝ), τ a = a :=
    eventually_of_mem (ball_mem_nhds 0 hε) hτid
  have hlim := hc.tendsto τ W Φ _ _ hτ hτev (nearDiagonal_markedData (c 0) A ▸ hWV) hF
  set Q : ℝ → ℝ → Prop := fun b t => ∀ N' : NeckPlace (markedDiagram D (c t)),
    IsMatched N.coord N'.coord (c t).map → ∀ (i : κ)
    (M : ShortNeck N' (markedData (c t) A) (J t) U K b (P i))
    (X : M.LowDisc (markedGenerator D (c t) x) (markedGenerator D (c t) y)),
    (∀ h : M.marking.Carrier → ℤ, IsDomain (range ∘ M.diagram.lower) (range ∘ M.diagram.upper)
      X.whitneyClass h → h (M.outer ((c t).map q₀)) = k) →
        ∀ z, X.disc z = (M.generator (markedGenerator D (c t) x)).1 with hQ
  show ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (0 : ℝ), Q p.1 p.2
  suffices key : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (0 : ℝ), Q p.1 (τ p.2) by
    filter_upwards [key, tendsto_snd.eventually hτev] with p hp hτp using hτp ▸ hp
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨s, hs, hs'⟩ := exists_seq_forall_of_frequently hcon
  simp only [hQ] at hs'
  push Not at hs'
  choose N' hN r M X hk' z hz using hs'
  have hb : Tendsto (fun n => (s n).1) atTop (𝓝 0) :=
    (tendsto_fst.comp hs).mono_right nhdsWithin_le_nhds
  have ht : Tendsto (fun n => (s n).2) atTop (𝓝 0) := tendsto_snd.comp hs
  have hA₀ : ∀ q ∈ (N₀.coord.coord 0).source, ‖N₀.coord.coord 0 q‖ < 1 →
      ∀ p : Fin D.d → (c 0).Carrier, (∃ i, p i = q) →
        SymmetricProductSpace.mk p ∈ (markedData (c 0) A).nearDiagonal := by
    rintro _ hq - p ⟨i, rfl⟩
    rw [nearDiagonal_markedData]
    refine ⟨SymmetricProductSpace.mk fun i => (c 0).map.symm (p i), hA _ ⟨_,
      mem_points_mk.2 ⟨i, rfl⟩, hN₀.symm.mem_source _ hq⟩, (symmetricMap_mk _ _).trans
        (congrArg _ (funext fun i => (c 0).map.apply_symm_apply (p i)))⟩
  obtain ⟨n, hn⟩ := exists_disc_eq_of_tendsto hP hstr (c := fun a => c (τ a)) hF hWV (hJ 0) hpos hk
    hB hU hA₀ ht (fun n => hJ _) (hlim.comp ht) (N := N') (fun n => hN₀.symm.trans (hN n)) hx hy hb
    X (q₀ := (c 0).map q₀) (hN₀.mem_source q₀ hq₀) (by rw [hN₀.coord_eq q₀ hq₀]; exact hq₁)
    (by rw [hN₀.coord_eq q₀ hq₀]; exact hq₂)
    fun n h hh => (congrArg (fun a => h ((M n).outer ((c (τ (s n).2)).map a)))
      ((c 0).map.symm_apply_apply q₀)).trans (hk' n h hh)
  exact hz n (hn _)

variable (K) in
/-- **Short necks over nearby surfaces are positive.**  Along a continuous curve of paths over
marked surfaces that do not move on the disc of the necks let the non-constant discs of the first
path have positive index.  Then there is one length below which all short necks over the paths at
nearby times have this property. -/
theorem eventually_isPositivePath_of_isShortNeck :
    ∃ δ > 0, ∀ᶠ t in 𝓝 0, ∀ N' : NeckPlace (markedDiagram D (c t)),
      IsMatched N.coord N'.coord (c t).map → ∀ b ∈ Ioo 0 δ, ∀ l ≤ b,
      ∀ (k : BoundaryCoordinates (c t).Carrier 1) (hk : IsShrunkCoordinate k N'.coord l) (i : κ)
      (X : MarkedSurface (ModelSurface k)) (A' : AnalyticData (N'.model hk))
      (Q : (markedDiagram (N'.model hk) X).target.Path (D.d + 1)),
      IsShortNeck N' hk (markedData (c t) A) (J t) U K b (P i) X A' Q →
        IsPositivePath (D := markedDiagram (N'.model hk) X) (markedGenerator (N'.model hk) X ''
          N'.generators hk (markedGenerator D (c t) '' S)) Q := by
  have : Finite D.Generator := D.finite_generator
  -- a point of the disc of the neck
  have hw : (3 / 4 : ℂ) ∈ (N.coord.coord 0).target := by
    rw [N.target]
    norm_num
  set q₀ := (N.coord.coord 0).symm (3 / 4)
  have hq₀ : q₀ ∈ (N.coord.coord 0).source := (N.coord.coord 0).map_target hw
  have hq : ‖N.coord.coord 0 q₀‖ = 3 / 4 := by
    rw [(N.coord.coord 0).right_inv hw]
    norm_num
  have key := eventually_all.2 fun x : S => eventually_all.2 fun y : S =>
    eventually_all.2 fun k : Fin (B + 1) => eventually_disc_eq_of_isContinuousCurve (K := K) hP hstr
      hc hJ hpos hA hN₀ hk hB hU x.2 y.2 hq₀ (by rw [hq]; norm_num) (by rw [hq]; norm_num) k
  obtain ⟨pa, hpa, pb, hpb, h⟩ := eventually_prod_iff.1 key
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hpa.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 256)))
  refine ⟨δ, hδ, hpb.mono fun t ht N' hN b hb l hl k hk' i X A' Q hneck => ?_⟩
  obtain ⟨hb', hb0, hb1⟩ := hsub hb
  let M : ShortNeck N' (markedData (c t) A) (J t) U K b (P i) :=
    ⟨l, k, hk', hl, by linarith, hstr i, X, A', Q, hneck⟩
  have hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Degeneration.Cls D.lower D.upper x y) → y ∈ S :=
    fun x hx y ⟨φ⟩ => by
      obtain ⟨y', hy', he⟩ := hpos.mem _ (mem_image_of_mem _ hx) (markedGenerator D (c 0) y)
        ⟨D.pushClass (c 0).map (c 0).isOrientationPreservingOn x.1 y.1 φ⟩
      exact (markedGenerator D (c 0)).injective he ▸ hy'
  refine M.isPositivePath (isClassClosed_marked (c t) hS) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ X'
  have hqt := hN.coord_eq q₀ hq₀
  obtain ⟨m, hm⟩ := X'.exists_multiplicity hk (hasLowDomainBound_marked (c t) hB)
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (hN.mem_source q₀ hq₀)
    (by rw [hqt, hq]; linarith) (by rw [hqt, hq]; norm_num)
  exact h hb' ht ⟨x, hx⟩ ⟨y, hy⟩ m N' hN i M X' hm

end Curve

end FurtherProofs.FloerNaturality
