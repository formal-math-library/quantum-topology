/-
Winding frames of null-homologous knots in closed oriented 3-manifolds.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingFrameExists

/-!
# Winding frames of null-homologous knots

A frame for winding diagrams needs of a knot in a closed connected oriented 3-manifold only a map
to the circle on its complement that reads the meridian of the tube and not the parallel: the knot
is null-homologous and the parallel is its Seifert framing.  Then the cores of the frame present
the manifold and the winding families present, with either base point, the surgeries with
coefficients above the turns.

## Main definitions

* `FloerTheory.InfinityLarge.IsSeifertMap`: such a map.

## Main results

* `FloerTheory.InfinityLarge.exists_tubeFrame_of_radialBands`: the frame on given bands.
* `FloerTheory.InfinityLarge.exists_frame`: the frame with its diagrams and far data.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Diag

namespace FloerTheory.InfinityLarge

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Knot.Link (𝓡 3) Y 1}

/-- A map to the circle on the complement of a knot has on the loops of the boundary torus of the
tube the degree with which they run about the meridian, however often they run along the knot. -/
def IsSeifertMap (T : Knot.Tube K) (u : C(↥K.complement, Circle)) : Prop :=
  ∀ (c : C(Circle, ↥K.complement)) (A B : ℝ → ℝ) (p q : ℤ), Continuous A → Continuous B →
    (∀ s, A (s + 2 * π) = A s + q * (2 * π)) → (∀ s, B (s + 2 * π) = B s + p * (2 * π)) →
    (∀ s, (c (Circle.exp s) : Y) = T 0 (A s, (Circle.exp (B s) : ℂ))) →
    Circle.degree (u.comp c) = p

variable [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {T : Knot.Tube K} {t : ℕ} {φ : Fin t → E3 → Y}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}

/-- **A frame from radial bands and a Seifert map**, the height being scaled by `w`. -/
theorem exists_tubeFrame_of_radialBands (h : SurfaceCollar oY T φ oX C)
    {u : C(↥K.complement, Circle)} (hu : IsSeifertMap T u) (hφ : IsTunnelCharts T.closedTube φ)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (hS : _root_.Surface.IsOfType S (t + 1) 0 0) {a₀ δ θ₀ : ℝ}
    {α : Fin (t + 1) → Circle → S} {B : Fin (t + 1) → ℝ × ℝ → S} {c₀ : Circle → S}
    {σ : ℝ × ℝ → ℝ} (R : IsRadialBands T φ (level C ∘ Φ) a₀ θ₀ α B c₀ δ σ)
    (hαc : IsPreconnected (⋃ i, range (α i))ᶜ)
    (hαD : ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ) ((level C ∘ Φ) '' range (α i)))
    {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    ∃ F : WindingFrame S (t + 1),
      IsTubeFrame T φ (level C ∘ Φ) F a₀ (δ * w) (fun p => σ (p.1, w * p.2)) ∧
      F.lower = α ∧ F.s₀ = θ₀ ∧ F.band = fun j p => B j (p.1, w * p.2) := by
  let g : C(X, ↥K.complement) := ⟨fun x => ⟨level C x, h.mem_complement _⟩,
    ((contMDiff_level h.isLocalDiffeomorph).continuous).subtype_mk _⟩
  have hαs := fun i => isSmoothEmbedding_symm_comp Φ
    ((R.isRadial_lower (Fin.last t)).isSmoothEmbedding i)
  let al : Fin (t + 1) → C(Circle, X) := fun i =>
    ⟨Φ ∘ α i, (hαs i).isEmbedding.continuous⟩
  -- circles that bound discs in the complement have degree zero
  have hzero : ∀ (c : C(Circle, X)) (D : C(closedBall (0 : ℂ) 1, Y)),
      range D ⊆ (K.complement : Set Y) →
      (∀ (z : closedBall (0 : ℂ) 1) (v : Circle), (z : ℂ) = v → D z = level C (c v)) →
      Circle.degree ((u.comp g).comp c) = 0 := fun c D hD hDc =>
    degree_comp_eq_zero_of_disc u (c := g.comp c)
      (D := ⟨fun z => ⟨D z, hD (mem_range_self z)⟩, D.continuous.subtype_mk _⟩)
      fun z v hzv => Subtype.ext (hDc z v hzv)
  obtain ⟨f, hf1, hdeg⟩ := exists_circleMap_eq_one (u.comp g) al
    (fun i => (hαs i).isEmbedding.injective)
    (fun i j hij => by
      simpa only [al, ContinuousMap.coe_mk, range_comp] using
        (disjoint_image_iff (f := ⇑Φ) Φ.injective).2 (R.lower_disjoint hij))
    fun i => by
      obtain ⟨D, hD, hDT, hDe⟩ := hαD i _
        (((Continuous.isClosedEmbedding (contMDiff_level h.isLocalDiffeomorph).continuous
          fun _ _ e => congrArg Prod.fst (h.injective e)).isEmbedding).comp (hαs i).isEmbedding)
        (by simp only [← range_comp, comp_assoc])
      exact hzero (al i) ⟨D, hD⟩
        ((range_subset_iff.2 hDT).trans tunnelExterior_subset_complement) hDe
  -- a side circle bounds the disc of its tunnel
  have hside : ∀ (i : Fin t) (c : C(Circle, X)),
      ⇑c = Φ ∘ graphCircle (B i.castSucc) 0 → Circle.degree (f.comp c) = 0 := fun i c hc => by
    obtain ⟨E, hE, -, hEm, -, hEe⟩ := exists_tunnelDisc (f := fun _ => 0) continuous_const
      fun _ => by simp
    obtain ⟨D, hD, hDe⟩ := MOV.exists_disc_of_range_eq
      (isSmoothEmbedding_sideCircle hφ i (z := 0) (by simp)).isEmbedding
      ((contMDiff_level h.isLocalDiffeomorph).continuous.comp c.continuous)
      (A := (K.complement : Set Y))
      (fun y hy => by
        have hy' : y ∈ (level C ∘ Φ) '' range (graphCircle (B i.castSucc) 0) := by
          obtain ⟨v, rfl⟩ := hy
          exact ⟨_, ⟨v, rfl⟩, by simp [hc]⟩
        rw [R.level_core] at hy'
        simpa [upperCircle] using hy')
      ⟨⟨fun z => φ i (E z), (continuous_chart hφ i).comp hE⟩,
        by
          rintro _ ⟨z, rfl⟩
          exact apply_mem_complement_of_abs_le T (continuous_chart hφ i) (hφ.2.2 i) (hEm z).1.le,
        fun z v hz => congrArg (φ i) (hEe z v hz)⟩
    exact (hdeg c).trans (hzero c D hD hDe)
  have hmer : ∀ c : C(Circle, X), ⇑c = Φ ∘ graphCircle (B (Fin.last t)) 0 →
      Circle.degree (f.comp c) = 1 := fun c hc => by
    refine (hdeg c).trans (hu (g.comp c) (fun _ => a₀) id 1 0 continuous_const continuous_id
      (fun _ => by simp) (fun _ => by simp) fun s => ?_)
    show level C (c (Circle.exp s)) = _
    rw [hc, comp_apply, graphCircle_zero_exp (R.isBand _)]
    simpa [R.angle_zero] using R.level_band (s, 0) (by simp)
  obtain ⟨F, hF, hlow, hs₀, hband, -⟩ := h.exists_tubeFrame_of_radialBands_of_map hφ Φ hS R hαc
    hαD f hf1 hside hmer
    (fun c A hA hA2 hcA => (hdeg c).trans (hu (g.comp c) A (fun _ => θ₀) 0 (-1) hA
      continuous_const (fun s => by rw [hA2]; simp) (fun _ => by simp) fun s => hcA s)) hw hw1
  exact ⟨F, hF, hlow, hs₀, hband⟩

/-- **The frame on the surface of a tube with a Seifert map**, with far data. -/
theorem exists_tubeFrame (h : SurfaceCollar oY T φ oX C) (ho : T.PreservesOrientation oY)
    {u : C(↥K.complement, Circle)} (hu : IsSeifertMap T u) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ)) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (hΦ : oS.Preserves oX Φ)
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0) {a₀ δ θ₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hfeet : ∀ a θ : ℝ, |a - a₀| ≤ 2 * δ →
      T 0 (a, (Circle.exp θ : ℂ)) ∉ ⋃ i, φ i '' closedFeet)
    (hlong : ∀ a : ℝ, T 0 (a, (Circle.exp θ₀ : ℂ)) ∉ ⋃ i, φ i '' closedFeet) :
    ∃ (F : WindingFrame S (t + 1)) (δ₀ : ℝ) (σ : ℝ × ℝ → ℝ),
      IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ ∧
      ∃ (Q K' : Set S) (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
        (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
        HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
        F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
        ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K' := by
  obtain ⟨α, B', c₀, δ', σ, w, R, hαc, hαD, hw, hw1, Q, K', circ, lo, hi, ch, q, hfar, hQ₁, hQ₂,
    hK'⟩ := h.exists_radialBands_farData ho hφ hH hoS Φ hΦ hδ hδ1 hfeet hlong
  obtain ⟨F, hF, hlow, hs₀, hband⟩ :=
    exists_tubeFrame_of_radialBands h hu hφ Φ hS R hαc hαD hw (by linarith)
  refine ⟨F, _, _, hF, Q, K', circ, lo, hi, ch, q, ?_, ?_, ?_, fun j p hp => ?_⟩
  · rw [hlow, show F.core = fun j => graphCircle (B' j) 0 from funext fun j => by
      rw [WindingFrame.core, hband]
      exact graphCircle_zero_congr fun s => by simp]
    exact hfar
  · rw [hband, hs₀, hF.index_eq]; exact hQ₁
  · rw [hband, hs₀, hF.index_eq]; exact hQ₂
  · rw [hband]; exact hK' j p hp

/-- **Frames of null-homologous knots.**  The cores present the manifold and the winding families
the surgeries with coefficient one more than the turns, with either base point. -/
theorem exists_frame [CompactSpace Y] [ConnectedSpace Y]
    (ho : T.PreservesOrientation oY) {u : C(↥K.complement, Circle)} (hu : IsSeifertMap T u) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (d : ℕ) (F : WindingFrame S d),
      (∀ a b, ((F.tripleW a b).pair 0 2 (by decide)).IsDiagramOf oY) ∧
      (∀ (a b : ℕ) (N : Type) [TopologicalSpace N] [T2Space N]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
        (o : Manifold.Orientation (𝓡 3) N),
        IsOrientedDehnSurgery oY T (fun _ => ((a + b + 1 : ℕ) : ℤ)) (fun _ => 1) o →
        ((F.tripleW a b).pair 0 1 (by decide)).IsDiagramOf o ∧
          ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf o) ∧
      ∃ (Q K' : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
        (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
        HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
        F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
        ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K' := by
  obtain ⟨t, φ, a₀, δ, θ₀, hδ, -, hφ, hH, hfeet, hlong⟩ := exists_tunnelFrame oY T
  obtain ⟨X, _, _, _, _, _, _, oX, C, h⟩ := exists_surfaceCollar oY hφ hH
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, hS, hΦ, -⟩ :=
    Diag.exists_generic_complexStructure (h.isOfType ho hφ hH) oX (finite_empty (α := X))
  obtain ⟨F, δ₀, σ, W, hfar⟩ :=
    exists_tubeFrame h ho hu hφ hH hoS Φ hΦ hS
      (lt_min hδ one_pos) (min_le_right δ 1)
      (fun a θ ha => hfeet a θ (ha.trans (by linarith [min_le_left δ 1]))) hlong
  refine ⟨S, ‹_›, ‹_›, ‹_›, ‹_›, t + 1, F,
    fun a b => W.isDiagramOf_tripleW_core h ho hφ hH hoS hΦ a b,
    fun a b N _ _ _ _ o hN => ?_, hfar⟩
  have hZ := W.isDiagramOf_tripleZ h hφ hH hoS hΦ a b hN
  exact ⟨F.isDiagramOf_tripleW a b hZ, hZ⟩

end FloerTheory.InfinityLarge

end
