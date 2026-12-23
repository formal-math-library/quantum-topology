/-
Twists of the torus off a thin pair of circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.PositiveCurves.Proofs.FixedCircles
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.JoinedNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.JoinedThrough
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlainNecksOver
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ReadNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ThinNecks.Proofs.NeckReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.ThinNecks.Proofs.PositiveThinNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ThinNecks.Proofs.ThinCurve

/-!
# Twists off a thin pair

On a short neck with a thin pair of circles a diffeomorphism of the torus that fixes a neighbourhood
of the two circles changes the marking of the surface and not the plain path.  The path over the one
marked surface is joined to the path over the other, so on regular paths near it the identification
of the complexes is the identity of the chains.

## Main results

* `FurtherProofs.FloerNaturality.MultiPlace.exists_isJoined_torusMarking`: the curve.
* `FurtherProofs.FloerNaturality.MultiPlace.exists_transport_torusMarking`: the identification.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab SymmetricProductSpace
open FurtherProofs.NeckTriangles FurtherTheory.FloerNaturality FloerAnalysis.Scaling
open FloerTheory.BorderedUniqueness
open scoped Manifold ContDiff NNReal ENNReal Topology

noncomputable section

namespace FurtherProofs.FloerNaturality


section Final

variable {D : MultiDiagram 3} (N : MultiPlace D) {h R : ℝ} {q : Fin 3 → ℂ} (h0 : 0 < h)
  (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R)
  {φ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
  (hφ : ∀ y ∈ (torusCoordinates.coord 0).source, φ y = y)

/-- Where a structure of the torus is the complex structure, so are the scaled ones. -/
theorem scaledStructure_eq_I {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} {y : AngleTorus}
    (hP : ∀ u : ℂ, P y u = (Complex.I * u : ℂ)) (t : ℝ) (u : ℂ) :
    scaledStructure P t y u = (Complex.I * u : ℂ) := by
  have h1 : modelMap (P y) = mulI ℂ := ContinuousLinearMap.ext hP
  show scaleToI (Real.smoothTransition t) (modelMap (P y)) u = _
  rw [h1, scaleToI_mulI]
  rfl

/-- **A twist of the torus off the thin circles is joined to the identity**: over short necks, a
path over the model is also a path over the surface that is marked by the twist, and the two are
joined. -/
theorem MultiPlace.exists_isJoined_torusMarking (hk : D.k = 1) {Δ : MultiAnalyticData D}
    (hΔ : ∀ x : SymmetricProductSpace D.Surface D.d,
      (∃ a ∈ points x, a ∈ (N.coord.coord 0).source) → x ∈ Δ.nearDiagonal)
    {J : D.PathOn} (hJ : (Δ.pairData 0 1 (by decide)).IsPath J) {S : Set (D.Generator 0 1)}
    (hpos : IsPositivePath (D := D.pair 0 1 (by decide)) S J) {B : ℕ}
    (hB : HasLowDomainBound (D.pair 0 1 (by decide)) S B)
    (hI : ∀ e, (thinCircles h0 h1 hq).IsDisc 0 1 e → ∀ z, e z ∈ markDiscs q (2 * R) →
      ∀ x, ∀ v : Fin D.d → ℂ, J (stripCoordinate z) x v = Complex.I • v)
    (hflat : ∀ z : ℂ, |z.im| < 1 / 4 → φ (AngleTorus.proj z) = AngleTorus.proj z) :
    ∃ δ > 0, ∀ l ∈ Ioo 0 δ, ∀ (c : BoundaryCoordinates D.Surface 1)
      (hc : IsShrunkCoordinate c N.coord l), ∃ (A' : AnalyticData (N.thinModel hc
        (thinCircles h0 h1 hq))) (Q : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
          (SymmetricProductSpace (ModelSurface c) (D.d + 1))) (h₀ : _) (h₁ : _) (h₂ : _) (h₃ : _),
        PositiveDatum.IsJoined (D := N.thinModel hc (thinCircles h0 h1 hq))
          (S := N.thinGenerators hc (thinCircles h0 h1 hq) S)
          ⟨MarkedSurface.refl (ModelSurface c), A', Q, h₀, h₁⟩
          ⟨torusMarking (D := D.pair 0 1 (by decide)) hc.target hφ, A', Q, h₂, h₃⟩ := by
  obtain ⟨χ, hχ, hχ0, hχ1, hχφ⟩ := exists_thinCutoff hq
  obtain ⟨K, hK⟩ := exists_isNeckMetric (N.pair (by decide)) (Δ.pairData 0 1 (by decide))
  have hP := isTorusStructure_pulledStructure hφ
  have hflat' : ∀ t (z : ℂ), |z.im| < 1 / 4 → ∀ u : ℂ,
      scaledStructure (pulledStructure φ) t (AngleTorus.proj z) u = (Complex.I * u : ℂ) := by
    intro t z hz u
    refine scaledStructure_eq_I (fun u => pulledStructure_eq_of_eventuallyEq ?_ u) t u
    have ho : IsOpen (AngleTorus.proj '' {z : ℂ | |z.im| < 1 / 4}) := isOpenMap_proj _
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    filter_upwards [ho.mem_nhds (mem_image_of_mem _ hz)] with e ⟨w, hw, hwe⟩
    exact hwe ▸ hflat w hw
  obtain ⟨δ, hδ, H⟩ := exists_isPositivePath_of_isThinNeck N h0 h1 hq hk hJ hpos hB hI
    (P := fun t : Icc (0 : ℝ) 1 => scaledStructure (pulledStructure φ) t)
    ((continuous_scaledStructure hP).comp continuous_subtype_val)
    (fun t => isTorusStructure_scaledStructure hP t) (fun t => hflat' t) hχ1 K
  refine ⟨min δ (1 / 64), by positivity, fun l hl c hc => ?_⟩
  have hl' := lt_min_iff.1 hl.2
  obtain ⟨g, hg, hgB⟩ := hK l c hc (by linarith [hl'.2])
  obtain ⟨B, -, hBn, hBg⟩ := exists_modelData_metric (D := D.pair 0 1 (by decide))
    (A := Δ.pairData 0 1 (by decide)) hc.target
    (disjoint_source_of_shrunk hc (N.pair (by decide)).disjoint)
    (fun x ⟨a, ha, hac⟩ => hΔ x ⟨a, ha, ((hc.mem_source a).1 hac).1⟩) hg
  have haT : R / 2 ≤ 2 * (thinCircles h0 h1 hq).radius := by
    show R / 2 ≤ 2 * R
    linarith [hq.pos]
  obtain ⟨A', hA'n, hA'g⟩ := N.exists_thinData hc (thinCircles h0 h1 hq) hΔ (half_pos hq.pos) haT hg
  have hbase : IsPlainBase (N.pair (by decide)) hc (Δ.pairData 0 1 (by decide)) B χ J :=
    NeckPlace.IsQuiet.isPlainBase (N := N.pair (by decide)) (A := Δ.pairData 0 1 (by decide)) hΔ hBn
      hχ hJ
  have hY := isNeckMarking_torusMarking (D := D.pair 0 1 (by decide)) hc.target hφ
  have hpl := NeckPlace.plainPath_torusMarking (N.pair (i := 0) (j := 1) (by decide)) hc hφ
    (fun e he => by
      obtain ⟨z, hz, rfl⟩ := hχφ e he
      exact hflat z hz) J
  set Y : MarkedSurface (ModelSurface c) := torusMarking (D := D.pair 0 1 (by decide)) hc.target hφ
  have hm := hA'g.trans hBg.symm
  have hn : A'.nearDiagonal = B.nearDiagonal ∪ markedTuples c q (R / 2) (D.d + 1) := by
    rw [hA'n, hBn]
    rfl
  have hthin := fun {P' Y} (hY : IsNeckMarking (D := D.pair 0 1 (by decide)) c P' Y) =>
    hbase.isThinNeck_plainPath (T := thinCircles h0 h1 hq) hY (hgB B hBg) le_rfl
      (by linarith [hl'.2]) hχ haT hχ0 hm hn
  have hposY : ∀ t, IsPositivePath (D := markedDiagram (N.thinModel hc (thinCircles h0 h1 hq))
      (Y.cone t)) (markedGenerator (N.thinModel hc (thinCircles h0 h1 hq)) (Y.cone t) ''
        N.thinGenerators hc (thinCircles h0 h1 hq) S)
      ((N.pair (i := 0) (j := 1) (by decide)).plainPath χ J (Y.cone t)) := fun t =>
    H l ⟨hl.1, hl'.1⟩ l le_rfl c hc (projIcc 0 1 zero_le_one t) _ B A' _ (by
      rw [scaledStructure_projIcc]
      exact hthin (hY.cone hP t))
  have hp0 := (hthin (hY.cone hP 0)).isPath_thin
  have hp0' := hposY 0
  have hp1' := hposY 1
  rw [MarkedSurface.cone_zero] at hp0 hp0'
  rw [MarkedSurface.cone_one] at hp1'
  have hstep := hbase.isStep_thinCone (hgB B hBg) (by linarith [hl'.2]) hχ haT hχ0 hm hn hY hP hposY
    hp0 hp0' (hthin hY).isPath_thin hp1'
  have key : ∀ (Q Q' : (markedDiagram (N.thinModel hc (thinCircles h0 h1 hq)) Y).target.Path
      (D.d + 1)), Q = Q' → ∀ h₂ h₃, ∃ h₂' h₃', (⟨Y, A', Q, h₂, h₃⟩ : PositiveDatum
        (N.thinGenerators hc (thinCircles h0 h1 hq) S)) = ⟨Y, A', Q', h₂', h₃'⟩ := by
    rintro Q _ rfl h₂ h₃
    exact ⟨h₂, h₃, rfl⟩
  obtain ⟨h₂, h₃, hQ⟩ := key _ _ hpl (hthin hY).isPath_thin hp1'
  exact ⟨A', _, hp0, hp0', h₂, h₃, hQ ▸ .single hstep⟩

end Final

section Twist

variable {D : MultiDiagram 3} (N : MultiPlace D) {h R : ℝ} {q : Fin 3 → ℂ} (h0 : 0 < h)
  (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R)
  {φ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
  (hφ : ∀ y ∈ (torusCoordinates.coord 0).source, φ y = y)

include h0 h1 in
/-- Such a twist fixes the first two circles of the thin triple. -/
theorem eq_thinTriple_of_flat
    (hflat : ∀ z : ℂ, |z.im| < 1 / 4 → φ (AngleTorus.proj z) = AngleTorus.proj z) {i : Fin 3}
    (hi : i ≠ 2) (t : Circle) : φ (thinTriple h i t) = thinTriple h i t := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
  fin_cases i
  · have h2 : torusLower (Circle.exp θ) = AngleTorus.proj (θ : ℂ) :=
      Prod.ext rfl (Circle.exp_zero.symm.trans (congrArg Circle.exp (Complex.ofReal_im θ).symm))
    show φ (torusLower (Circle.exp θ)) = torusLower (Circle.exp θ)
    rw [h2]
    exact hflat _ (by simp)
  · show φ (thinLower h (Circle.exp θ)) = thinLower h (Circle.exp θ)
    rw [thinLower_exp]
    refine hflat _ ?_
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_I_im, Complex.ofReal_re,
      abs_mul, abs_of_pos h0]
    nlinarith [abs_thinHeight_le_one θ, abs_nonneg (thinHeight θ)]
  · exact absurd rfl hi

/-- It fixes the circles of the model. -/
theorem MultiPlace.extendTorusDiffeomorph_curve {c : BoundaryCoordinates D.Surface 1} {l : ℝ}
    (hc : IsShrunkCoordinate c N.coord l)
    (hflat : ∀ z : ℂ, |z.im| < 1 / 4 → φ (AngleTorus.proj z) = AngleTorus.proj z) {i : Fin 3}
    (hi : i ≠ 2) (k : Fin (D.d + 1)) (t : Circle) :
    extendTorusDiffeomorph hφ hc.target
        ((N.model hc (thinCircles h0 h1 hq).isTorusSystem).curve i k t) =
      (N.model hc (thinCircles h0 h1 hq).isTorusSystem).curve i k t := by
  have hdis := disjoint_source_of_shrunk hc N.disjoint
  show extendTorusDiffeomorph hφ hc.target (Fin.snoc (α := fun _ => Circle → ModelSurface c)
    (fun m => oldMap c ∘ D.curve i m) (newMap c ∘ thinTriple h i) k t) =
      Fin.snoc (α := fun _ => Circle → ModelSurface c)
        (fun m => oldMap c ∘ D.curve i m) (newMap c ∘ thinTriple h i) k t
  refine Fin.lastCases ?_ (fun m => ?_) k
  · rw [Fin.snoc_last]
    refine (extendTorusDiffeomorph_newMap hφ hc.target ?_).trans
      (congrArg (newMap c) (eq_thinTriple_of_flat h0 h1 hflat hi t))
    rw [newMap_source c hc.target]
    exact notMem_small_disc torusCoordinates ((thinCircles h0 h1 hq).isTorusSystem.notMem i t)
  · rw [Fin.snoc_castSucc]
    refine extendTorusDiffeomorph_oldMap hφ hc.target ?_
    rw [oldMap_source]
    exact notMem_small_disc c ((curve_notMem_coord_source hdis).1 i m t)

/-- The curve, read on one surface: a path over a marked surface is also a path over the surface
marked by the twist first, and the two are joined. -/
theorem MultiPlace.exists_isJoined_model (hk : D.k = 1) {Δ : MultiAnalyticData D}
    (hΔ : ∀ x : SymmetricProductSpace D.Surface D.d,
      (∃ a ∈ points x, a ∈ (N.coord.coord 0).source) → x ∈ Δ.nearDiagonal)
    {J : D.PathOn} (hJ : (Δ.pairData 0 1 (by decide)).IsPath J) {S : Set (D.Generator 0 1)}
    (hpos : IsPositivePath (D := D.pair 0 1 (by decide)) S J) {B : ℕ}
    (hB : HasLowDomainBound (D.pair 0 1 (by decide)) S B)
    (hI : ∀ e, (thinCircles h0 h1 hq).IsDisc 0 1 e → ∀ z, e z ∈ markDiscs q (2 * R) →
      ∀ x, ∀ v : Fin D.d → ℂ, J (stripCoordinate z) x v = Complex.I • v)
    (hflat : ∀ z : ℂ, |z.im| < 1 / 4 → φ (AngleTorus.proj z) = AngleTorus.proj z)
    {c₀ : BoundaryCoordinates D.Surface 1} (hc₀ : IsShrunkCoordinate c₀ N.coord (1 / 2))
    (hS : FlavourLevels.IsClassClosed (N.thinModel hc₀ (thinCircles h0 h1 hq))
      (N.thinGenerators hc₀ (thinCircles h0 h1 hq) S)) :
    ∃ (Y : MarkedSurface (ModelSurface c₀)) (A : AnalyticData (N.thinModel hc₀
        (thinCircles h0 h1 hq))) (Q : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
          (SymmetricProductSpace Y.Carrier (D.d + 1))) (h₀ : _) (h₁ : _) (h₂ : _) (h₃ : _),
        PositiveDatum.IsJoined (D := N.thinModel hc₀ (thinCircles h0 h1 hq))
          (S := N.thinGenerators hc₀ (thinCircles h0 h1 hq) S) ⟨Y, A, Q, h₀, h₁⟩
          ⟨markedThrough (torusMarking (D := D.pair 0 1 (by decide)) hc₀.target hφ) Y, A, Q, h₂,
            h₃⟩ := by
  obtain ⟨δ, hδ, H⟩ := N.exists_isJoined_torusMarking h0 h1 hq hφ hk hΔ hJ hpos hB hI hflat
  obtain ⟨l, hl0, hlδ, hl2⟩ : ∃ l > 0, l < δ ∧ l ≤ 1 / 2 :=
    ⟨min (δ / 2) (1 / 2), by positivity, (min_le_left _ _).trans_lt (half_lt_self hδ),
      min_le_right _ _⟩
  obtain ⟨c, hc, -⟩ := exists_isShrunkCoordinate N.coord N.target hl0 (by linarith)
  obtain ⟨A', Q, k₀, k₁, k₂, k₃, hjoin⟩ := H l ⟨hl0, hlδ⟩ c hc
  obtain ⟨ψ, hm, hψ, hl, hu, hw, hgen⟩ :=
    N.exists_isMatched_thin (thinCircles h0 h1 hq) hc₀ hc hl2 S
  have hΦ := isOrientationPreservingOn_sewnDiffeomorph hm hψ
  have hl' := congrArg range (funext fun k => congrArg range (hl k))
  have hu' := congrArg range (funext fun k => congrArg range (hu k))
  have hw' : ∀ k, sewnDiffeomorph hm ((N.thinModel hc₀ (thinCircles h0 h1 hq)).w k) ∈
      range (N.thinModel hc (thinCircles h0 h1 hq)).w := fun k => ⟨k, (hw k).symm⟩
  obtain ⟨A₁, hA₁, -⟩ := exists_data_through (P := N.thinModel hc₀ (thinCircles h0 h1 hq))
    (Q := N.thinModel hc (thinCircles h0 h1 hq)) hΦ rfl hl' hu' hw' A'
  have hj := PositiveDatum.IsJoined.through (P := N.thinModel hc₀ (thinCircles h0 h1 hq))
    (Q := N.thinModel hc (thinCircles h0 h1 hq)) hΦ rfl hl' hu'
    (fun x hx y h => (hS x y h).1 hx) hgen hw' hjoin (hA₁ _ _ k₀) (hA₁ _ _ k₂)
  have he : (markedThrough ⟨_, sewnDiffeomorph hm, hΦ⟩
      (torusMarking (D := D.pair 0 1 (by decide)) hc.target hφ) : MarkedSurface (ModelSurface c₀)) =
      markedThrough (torusMarking (D := D.pair 0 1 (by decide)) hc₀.target hφ)
        (markedThrough ⟨_, sewnDiffeomorph hm, hΦ⟩ (.refl (ModelSurface c))) :=
    markedSurface_ext _ _ fun x =>
      extendTorusDiffeomorph_sewnDiffeomorph (Z := ⟨D.Surface, ψ, hψ⟩) hm hφ x
  have key : ∀ (p : PositiveDatum (D := N.thinModel hc₀ (thinCircles h0 h1 hq))
        (N.thinGenerators hc₀ (thinCircles h0 h1 hq) S)) (X X' : MarkedSurface (ModelSurface c₀))
      (_ : X = X')
      (Q : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ) (SymmetricProductSpace X.Carrier (D.d + 1)))
      (Q' : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ) (SymmetricProductSpace X'.Carrier (D.d + 1)))
      (_ : HEq Q Q') (h₀ : _) (h₁ : _), p.IsJoined ⟨X, A₁, Q, h₀, h₁⟩ →
        ∃ (h₀' : _) (h₁' : _), p.IsJoined ⟨X', A₁, Q', h₀', h₁'⟩ := by
    rintro p X _ rfl Q _ hQ h₀ h₁ hp
    obtain rfl := eq_of_heq hQ
    exact ⟨h₀, h₁, hp⟩
  obtain ⟨h₀', h₁', hX⟩ := key _ _ _ he Q Q (.trans (β := EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))) (b := Q) .rfl .rfl) _ _ hj
  exact ⟨markedThrough ⟨_, sewnDiffeomorph hm, hΦ⟩ (.refl (ModelSurface c)), A₁, Q, _, _, h₀', h₁',
    hX⟩

/-- **A twist of the torus off the thin circles acts trivially**: there is a regular path with the
identity of the chains as identification, for one marked surface and the same surface marked by the
twist first. -/
theorem MultiPlace.exists_transport_torusMarking [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : D.k = 1)
    {Δ : MultiAnalyticData D}
    (hΔ : ∀ x : SymmetricProductSpace D.Surface D.d,
      (∃ a ∈ points x, a ∈ (N.coord.coord 0).source) → x ∈ Δ.nearDiagonal)
    {J : D.PathOn} (hJ : (Δ.pairData 0 1 (by decide)).IsPath J) {S : Set (D.Generator 0 1)}
    (hpos : IsPositivePath (D := D.pair 0 1 (by decide)) S J) {B : ℕ}
    (hB : HasLowDomainBound (D.pair 0 1 (by decide)) S B)
    (hI : ∀ e, (thinCircles h0 h1 hq).IsDisc 0 1 e → ∀ z, e z ∈ markDiscs q (2 * R) →
      ∀ x, ∀ v : Fin D.d → ℂ, J (stripCoordinate z) x v = Complex.I • v)
    (hflat : ∀ z : ℂ, |z.im| < 1 / 4 → φ (AngleTorus.proj z) = AngleTorus.proj z)
    {c₀ : BoundaryCoordinates D.Surface 1} (hc₀ : IsShrunkCoordinate c₀ N.coord (1 / 2))
    (m : Fin D.k) (f : Flavour)
    (hS : FlavourLevels.IsClassClosed (N.thinModel hc₀ (thinCircles h0 h1 hq))
      (N.thinGenerators hc₀ (thinCircles h0 h1 hq) S))
    (hord : HasDomainOrder (N.thinModel hc₀ (thinCircles h0 h1 hq))
      (N.thinGenerators hc₀ (thinCircles h0 h1 hq) S)) :
    ∃ (Y : MarkedSurface (ModelSurface c₀))
      (r : PathDatum (D := N.thinModel hc₀ (thinCircles h0 h1 hq))
        (N.thinGenerators hc₀ (thinCircles h0 h1 hq) S) Y)
      (q : PathDatum (D := N.thinModel hc₀ (thinCircles h0 h1 hq))
        (N.thinGenerators hc₀ (thinCircles h0 h1 hq) S)
        (markedThrough (torusMarking (D := D.pair 0 1 (by decide)) hc₀.target hφ) Y)),
      q.2.1 = r.2.1 ∧ IsIdentityTransport (D := N.thinModel hc₀ (thinCircles h0 h1 hq))
        m f hk hS hord q r := by
  obtain ⟨Y, A, Q, k₀, k₁, k₂, k₃, hX⟩ :=
    N.exists_isJoined_model h0 h1 hq hφ hk hΔ hJ hpos hB hI hflat hc₀ hS
  obtain ⟨r, q, hqr, ht⟩ := PositiveDatum.IsJoined.exists_transport_eq
    (D := N.thinModel hc₀ (thinCircles h0 h1 hq)) m f hk hS hord
    (torusMarking (D := D.pair 0 1 (by decide)) hc₀.target hφ).isOrientationPreservingOn
    (N.extendTorusDiffeomorph_curve h0 h1 hq hφ hc₀ hflat (i := 0) (by decide))
    (N.extendTorusDiffeomorph_curve h0 h1 hq hφ hc₀ hflat (i := 1) (by decide)) (fun m => by
      refine extendTorusDiffeomorph_oldMap hφ hc₀.target ?_
      rw [oldMap_source]
      exact notMem_small_disc c₀ fun h =>
        disjoint_left.1 (disjoint_source_of_shrunk hc₀ N.disjoint) h (.inr ⟨m, rfl⟩)) hX
  exact ⟨_, r, q, hqr, ht⟩

end Twist

end FurtherProofs.FloerNaturality

end
