/-
Top generators of three handlebodies whose product is a top generator.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.EquivalentReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ReadFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.NeckTops
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.ThinProducts
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepSettings
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ThinSystems

/-!
# Products of top generators with one more handle

Let two handlebodies have complete systems with a top generator.  With one more handle, over which
a circle or a dual one bounds, there are three handlebodies in each of two orders: first the old
exchange and then that of the dual circle for the first one, or the other way round.  On every
surface they have complete systems for which the product of the two top generators is a top
generator.  This holds for every property of three families that thin circles in one more handle
give.

## Main definitions

* `FurtherProofs.FloerNaturality.HasTriple`: systems of three handlebodies with a property.
* `FurtherProofs.FloerNaturality.IsMadeByHandles`: properties that thin circles give.
* `FurtherProofs.FloerNaturality.HasTopTriple`: the product of two top generators is one.

## Main results

* `FurtherProofs.FloerNaturality.IsMadeByHandles.hasTriple`: the two orders.
* `FurtherProofs.FloerNaturality.isMadeByHandles_isTopTriple`: top generators.
-/

open Set Function Metric Canon HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality Manifold3
open FloerTheory.AbsoluteGrading (isAttachingFamily_of_isDiagramFamily)
open FloerTheory.TriangleEdges (windingSpan_eq_of_areEquivalentFamilies)
open FloerAnalysis.Isotopy (isDiagramFamily_lower isDiagramFamily_upper)
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FurtherProofs

open NeckTriangles

namespace FloerNaturality

open BasedSurface

variable {F : BasedSurface}

section Reading

variable {D : MultiDiagram 3} {m : Fin D.k} (hk : D.k = 1) {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)) {η : ℝ} (h0 : η ≠ 0)
  (h1 : |η| ≤ 1) {K : Cut F} (e : K.Dual) {d₀ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ K.base}
  (hd₀ : K.base.IsReadOn (D.w m) d₀) {b b' : Option K.Dual}
  (hb : b = none ∧ b' = some e ∨ b = some e ∧ b' = none)
include hk hd₀ hb

/-- **The surface sewn with thin circles**, read over a given base. -/
theorem exists_isReadBy_thinTriple {X₀ X₁ X₂ : Body K.base} (hX₀ : X₀.IsReadBy d₀ (D.curve 0))
    (hX₁ : X₁.IsReadBy d₀ (D.curve 1)) (hX₂ : X₂.IsReadBy d₀ (D.curve 2)) :
    let M := modelMultiDiagram D c hc hdis (isTorusSystem_thinTriple h0 h1)
    ∃ d' : M.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F, F.IsReadOn (M.w m) d' ∧
      Body.IsReadBy (Cut.add b X₀) d' (M.curve 0) ∧ Body.IsReadBy (Cut.add b X₁) d' (M.curve 1) ∧
        Body.IsReadBy (Cut.add b' X₂) d' (M.curve 2) := by
  intro M
  have : CompactSpace (ModelSurface c) := inferInstanceAs (CompactSpace M.Surface)
  have : ConnectedSpace (ModelSurface c) := inferInstanceAs (ConnectedSpace M.Surface)
  obtain ⟨hold, hw⟩ := curve_notMem_coord_source hdis
  obtain ⟨F', d₁, hd₁⟩ := BasedSurface.exists_isReadOn (S := ModelSurface c) (oldMap c (D.w m))
  obtain ⟨d', hd', h⟩ : ∃ d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F,
      F.IsReadOn (oldMap c (D.w m)) d' ∧ ∀ {X : Body K.base} i, X.IsReadBy d₀ (D.curve i) →
        Body.IsReadBy (Cut.add b X) d' (modelCircles (D.pair 0 1 (by decide)) c (D.curve i)
          torusLower) ∧
        Body.IsReadBy (Cut.add b' X) d' (modelCircles (D.pair 0 1 (by decide)) c (D.curve i)
          torusUpper) := by
    have hemb : ∀ i k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (oldMap c ∘ D.curve i k) :=
      fun i k => Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface c)
        (newMap c ∘ thinTriple η i) (fun k => oldMap c ∘ D.curve i k) k ▸
          M.curve_isSmoothEmbedding i k.castSucc
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hb
    · obtain ⟨d', hd', -, -, h⟩ := exists_isReadBy_snoc hc (hw m) e hd₀ hd₁ (.inl ⟨rfl, rfl⟩)
      refine ⟨d', hd', fun {X} i hX => ?_⟩
      have h' := h hX (hold i) (hemb i)
      rw [K.addCut_eq_add] at h'
      exact h'
    · obtain ⟨d', hd', -, -, h⟩ := exists_isReadBy_snoc hc (hw m) e hd₀ hd₁ (.inr ⟨rfl, rfl⟩)
      refine ⟨d', hd', fun {X} i hX => ?_⟩
      have h' := h hX (hold i) (hemb i)
      rw [K.addCut_eq_add] at h'
      exact h'.symm
  refine ⟨d', hd', (h 0 hX₀).1, ?_, (h 2 hX₂).2⟩
  have hw' : Disjoint (range D.w) (c.coord 0).source :=
    disjoint_left.2 (forall_mem_range.2 hw)
  have hs := MOV.isSystem_upper (D := D.pair 0 1 (by decide)) hk fun i =>
    disjoint_left.2 (forall_mem_range.2 (hold 1 i))
  have e₁ : oldMap c '' range D.w = {oldMap c (D.w m)} := by
    rw [range_w_eq_singleton hk D.w m, image_singleton]
  have hs' := RibbonDiagrams.isSystem_modelCircles hk hc (isTorusCircle_thinLower h1) hw' hs
  have hj := systemsJoined_thinLower hk hc hw' hs h1
  exact (h 1 hX₁).1.of_systemsJoined hd'.map_point (e₁ ▸ hs') (e₁ ▸ hj)

end Reading

section Triples

variable {R : ∀ D : MultiDiagram 3, Fin D.k → Fin 3 → Fin 3 → Fin 3 → Prop}

variable (R) in
/-- On the surface of the diagram `E`, read by `d`, the three handlebodies have complete systems
that in their order have the property `R` over some marked surface. -/
def HasTriple (E : PointedDiagram) (m : Fin E.k) (d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F)
    (X Y Z : Body F) : Prop :=
  ∃ (c : Fin 3 → CircleFamily E) (h : AreFamilies E c) (i j l : Fin 3), i ≠ j ∧ j ≠ l ∧ i ≠ l ∧
    h.multi.IsAdmissible ∧ X.IsReadBy d (c i) ∧ Y.IsReadBy d (c j) ∧ Z.IsReadBy d (c l) ∧
      ∃ S : MarkedSurface E.Surface, R (markedMulti h.multi S) m i j l

/-- A multi-diagram on another surface with the property. -/
theorem HasTriple.of_multi {M : MultiDiagram 3} (hM : M.k = 1) {m' : Fin M.k}
    {d' : M.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd' : F.IsReadOn (M.w m') d') (hadm : M.IsAdmissible)
    {i j l : Fin 3} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (h : R M m' i j l) {X Y Z : Body F}
    (hX : X.IsReadBy d' (M.curve i)) (hY : Y.IsReadBy d' (M.curve j))
    (hZ : Z.IsReadBy d' (M.curve l)) {E : PointedDiagram} (hE : E.k = 1) {m : Fin E.k}
    {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd : F.IsReadOn (E.w m) d) :
    HasTriple R E m d X Y Z := by
  obtain ⟨c, hc, S, he, hr⟩ := exists_areFamilies_of_isReadOn hM hd' hE hd
  have key : ∀ {M' : MultiDiagram 3}, M' = M → ∃ m' : Fin M'.k, R M' m' i j l := by
    rintro _ rfl
    exact ⟨m', h⟩
  obtain ⟨m'', h'⟩ := key he
  have : Subsingleton (Fin E.k) := by rw [hE]; infer_instance
  obtain rfl : m'' = m := Subsingleton.elim (α := Fin E.k) _ _
  exact ⟨c, hc, i, j, l, hij, hjl, hil, isAdmissible_of_marked S (he ▸ hadm), hr i hX, hr j hY,
    hr l hZ, S, h'⟩

/-- The property `Q` of diagrams gives the property `R` of three families, in one more handle with
two thin circles and a dual one: the families are `a`, `b` and a family related to `b` with the dual
circle, or a family related to `a` with the dual circle, `a` and `b`. -/
structure IsMadeByHandles (Q : ∀ E : PointedDiagram, Fin E.k → Prop)
    (R : ∀ D : MultiDiagram 3, Fin D.k → Fin 3 → Fin 3 → Fin 3 → Prop) : Prop where
  /-- The dual circle comes last. -/
  last {D : MultiDiagram 3} {m : Fin D.k} (hk : D.k = 1) (hD : D.IsAdmissible)
    (her : AreEquivalentFamilies (D.w m) (D.curve 1) (D.curve 2)) (hpure : IsPureIn
      (windingSpan (range (range ∘ D.curve 0)) ⊔ windingSpan (range (range ∘ D.curve 1))))
    (h : Q (D.pair 0 1 (by decide)) m) :
    ∃ (η ρ : ℝ) (z : Fin 3 → ℂ) (h0 : 0 < η) (h1 : η ≤ 1 / 8) (hz : IsThinMarking η z ρ)
      (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)),
      R (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem) m 0 1 2
  /-- The dual circle comes first. -/
  first {D : MultiDiagram 3} {m : Fin D.k} (hk : D.k = 1) (hD : D.IsAdmissible)
    (her : AreEquivalentFamilies (D.w m) (D.curve 0) (D.curve 2)) (hpure : IsPureIn
      (windingSpan (range (range ∘ D.curve 0)) ⊔ windingSpan (range (range ∘ D.curve 1))))
    (h : Q (D.pair 0 1 (by decide)) m) :
    ∃ (η ρ : ℝ) (z : Fin 3 → ℂ) (h0 : 0 < η) (h1 : η ≤ 1 / 8) (hz : IsThinMarking η z ρ)
      (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)),
      R (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem) m 2 0 1

variable {P : PointedDiagram} {p : Fin P.k} (hk : P.k = 1) (hP : P.IsAdmissible)
include hk hP

/-- An admissible diagram with a further family, related to the lower or to the upper circles. -/
theorem exists_addFamily_twoFamilies (p : Fin P.k) (i : Fin 2) :
    ∃ (r : Fin P.d → Circle → P.Surface) (hr : (twoFamilies P).IsFurtherFamily r),
      ((twoFamilies P).addFamily hr).IsAdmissible ∧
        AreEquivalentFamilies (P.w p) ((twoFamilies P).curve i) r := by
  have h : ∀ i : Fin 2, IsAttachingFamily ((twoFamilies P).curve i) (P.w p) :=
    Fin.forall_fin_two.2 ⟨isAttachingFamily_of_isDiagramFamily hk (isDiagramFamily_lower P) p,
      isAttachingFamily_of_isDiagramFamily hk (isDiagramFamily_upper P) p⟩
  obtain ⟨r, hr, her⟩ := exists_isReference hk p h (h i)
  exact ⟨r, hr.isFurtherFamily (M := twoFamilies P) hk fun i => ⟨i, rfl⟩,
    hr.isAdmissible hk (fun i => ⟨i, rfl⟩) (isAdmissible_twoFamilies hP), her⟩

/-- **Two exchanges with one more handle**: the old one comes before that of the dual circle for the
first one, or after it. -/
theorem IsMadeByHandles.hasTriple {Q : ∀ E : PointedDiagram, Fin E.k → Prop}
    (hR : IsMadeByHandles Q R) (ht : Q P p) (hpure : IsPureIn
      (windingSpan (range (range ∘ P.lower)) ⊔ windingSpan (range (range ∘ P.upper))))
    {K : Cut F} (e : K.Dual) {d₀ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ K.base}
    (hd₀ : K.base.IsReadOn (P.w p) d₀) {X Y : Body K.base} (hX : X.IsReadBy d₀ P.lower)
    (hY : Y.IsReadBy d₀ P.upper) {E : PointedDiagram} (hE : E.k = 1) {m : Fin E.k}
    {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd : F.IsReadOn (E.w m) d) :
    HasTriple R E m d (K.addDual e X) (K.addDual e Y) (K.addCut Y) ∧
      HasTriple R E m d (K.addDual e X) (K.addCut X) (K.addCut Y) := by
  have hs : ∀ (D : MultiDiagram 3) (m : Fin D.k), D.k = 1 →
      ∀ i, MOV.IsSystem {D.w m} (D.curve i) := fun D m hk i =>
    range_w_eq_singleton hk D.w m ▸ (isDiagramFamily_iff_isSystem hk).1
      (isDiagramFamily_curve D (show (0 : Fin 3) ≠ 1 by decide) i)
  constructor
  · obtain ⟨r, hr, hD, her⟩ := exists_addFamily_twoFamilies hk hP p 1
    let D := (twoFamilies P).addFamily hr
    have her : AreEquivalentFamilies (D.w p) (D.curve 1) (D.curve 2) := her
    obtain ⟨η, ρ, z, h0, h1, hz, c, hc, hdis, h⟩ := hR.last (D := D) hk hD her hpure ht
    obtain ⟨d', hd', h₀, h₁, h₂⟩ := exists_isReadBy_thinTriple (D := D) (m := p) hk hc hdis h0.ne'
      (abs_le.2 ⟨by linarith, by linarith⟩) e hd₀ (.inr ⟨rfl, rfl⟩) (X₀ := X) (X₁ := Y) (X₂ := Y)
      hX hY (hY.of_areEquivalentFamilies hd₀.map_point (hs D p hk 2) (hs D p hk 1) her)
    rw [← K.addCut_eq_add] at h₂
    exact HasTriple.of_multi (M := modelMultiDiagram D c hc hdis
      (thinCircles h0 h1 hz).isTorusSystem) hk hd' (isAdmissible_modelMultiDiagram hc hdis _ hD
        (isAdmissible_thinDiagram h0 h1 hz)) (by decide) (by decide) (by decide) h h₀ h₁ h₂ hE hd
  · obtain ⟨r, hr, hD, her⟩ := exists_addFamily_twoFamilies hk hP p 0
    let D := (twoFamilies P).addFamily hr
    have her : AreEquivalentFamilies (D.w p) (D.curve 0) (D.curve 2) := her
    obtain ⟨η, ρ, z, h0, h1, hz, c, hc, hdis, h⟩ := hR.first (D := D) hk hD her hpure ht
    obtain ⟨d', hd', h₀, h₁, h₂⟩ := exists_isReadBy_thinTriple (D := D) (m := p) hk hc hdis h0.ne'
      (abs_le.2 ⟨by linarith, by linarith⟩) e hd₀ (.inl ⟨rfl, rfl⟩) (X₀ := X) (X₁ := Y) (X₂ := X)
      hX hY (hX.of_areEquivalentFamilies hd₀.map_point (hs D p hk 2) (hs D p hk 0) her)
    rw [← K.addCut_eq_add] at h₀ h₁
    exact HasTriple.of_multi (M := modelMultiDiagram D c hc hdis
      (thinCircles h0 h1 hz).isTorusSystem) hk hd' (isAdmissible_modelMultiDiagram hc hdis _ hD
        (isAdmissible_thinDiagram h0 h1 hz)) (by decide) (by decide) (by decide) h h₂ h₀ h₁ hE hd

end Triples

section Top

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The product of the top generators of the first two families and of the last two is a top
generator, for some analytic data. -/
def IsTopTriple (D : MultiDiagram 3) (m : Fin D.k) (i j l : Fin 3) : Prop :=
  ∃ (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (Δ : MultiAnalyticData D),
    HasTopProduct Δ m hij hjl hil

/-- On the surface of the diagram `E`, read by `d`, the three handlebodies have complete systems for
which the product of the two top generators is a top generator. -/
abbrev HasTopTriple (E : PointedDiagram) (m : Fin E.k) (d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F)
    (X Y Z : Body F) : Prop :=
  HasTriple IsTopTriple E m d X Y Z

/-- A top generator of a pair of an admissible multi-diagram, over a regular path. -/
theorem HasTopClass.exists_isTopGenerator {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} (hk : D.k = 1)
    (hD : D.IsAdmissible) {i j : Fin N} {hij : i ≠ j} (ht : HasTopClass (D.pair i j hij) m) :
    ∃ (Δ : MultiAnalyticData D) (R : D.PathOn), Δ.IsRegularPath 3 i j hij R ∧
      ∃ θ, IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) R θ := by
  obtain ⟨Z, r, hr⟩ := ht
  obtain ⟨Δ₀⟩ := nonempty_multiAnalyticData D
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData (MarkedSurface.refl D.Surface) Δ₀) hij
  have hord := hasDomainOrder_of_hasDomainGuard m hij
    (hasDomainGuard_of_isAdmissible hk m hij hD le_rfl ∅ subset_rfl)
  obtain ⟨θ, hθ⟩ := HasTop.of_marked (D := D.pair i j hij) hk hord r
    ⟨Δ₀.pairData i j hij, lowPathOf _ hR⟩ hr
  exact ⟨_, R, hR, θ, hθ⟩

/-- **Top generators** give products of top generators with one more handle. -/
theorem isMadeByHandles_isTopTriple : IsMadeByHandles HasTopClass IsTopTriple where
  last {D m} hk hD her hpure h := by
    obtain ⟨Δ, R, hR, hθ⟩ := h.exists_isTopGenerator hk hD
    have H : IsSideSetting D m .minus {0} {1, 2} (torsionGenerators D m) := by
      refine isSideSetting_torsionGenerators hk hD (by simp) ?_ ?_
      · rintro _ rfl _ rfl
        exact .refl
      · rintro _ (rfl | rfl) _ (rfl | rfl)
        exacts [.refl, her, areEquivalentFamilies_curve_symm her, .refl]
    obtain ⟨η, ρ, z, h0, h1, hz, c, hc, hdis, Δ', hprod⟩ := exists_hasTopProduct H hD
      (hasOneTorsionClass_of_isPureIn hk m (by decide) (show IsPureIn (_ ⊔ windingSpan (range
        (range ∘ D.curve 2))) from windingSpan_eq_of_areEquivalentFamilies her ▸ hpure)) hR hθ
    exact ⟨η, ρ, z, h0, h1, hz, c, hc, hdis, _, _, _, Δ', hprod⟩
  first {D m} hk hD her hpure h := by
    obtain ⟨Δ, R, hR, hθ⟩ := h.exists_isTopGenerator hk hD
    have H : IsSideSetting D m .minus {0, 2} {1} (torsionGenerators D m) := by
      refine isSideSetting_torsionGenerators hk hD (by simp) ?_ ?_
      · rintro _ (rfl | rfl) _ (rfl | rfl)
        exacts [.refl, her, areEquivalentFamilies_curve_symm her, .refl]
      · rintro _ rfl _ rfl
        exact .refl
    obtain ⟨η, ρ, z, h0, h1, hz, c, hc, hdis, Δ', hprod⟩ := exists_hasTopProduct_turned H hD
      (hasOneTorsionClass_of_isPureIn hk m (by decide) (show IsPureIn (windingSpan (range (range ∘
        D.curve 2)) ⊔ _) from windingSpan_eq_of_areEquivalentFamilies her ▸ hpure)) hR hθ
    exact ⟨η, ρ, z, h0, h1, hz, c, hc, hdis, _, _, _, Δ', hprod⟩

end Top

end FloerNaturality

end FurtherProofs
