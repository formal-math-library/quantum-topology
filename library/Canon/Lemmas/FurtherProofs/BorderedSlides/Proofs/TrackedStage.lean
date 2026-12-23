/-
Stages whose tracked regions stay in a moved set.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.FullStages
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.PokeIso
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.RisenRegions
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Tracked

/-!
# Tracked stages

A finger of a free edge moves the free circles by the end of an isotopy on the side of the diagram.
Let the regions at some darts of a stage lie in the image of a closed set under the isotopies made
so far, for instance of the pair of pants of a slide.  After a finger the same holds for the darts
to which these labels pass: the old ones, and those of the finger if the face behind the pushed edge
is labelled.  So the faces between two circles that fingers keep stay in the moved pants.

## Main definitions

* `FurtherProofs.BorderedSlides.IsTrackedStage`: labels that stay in a moved set.
* `FurtherProofs.BorderedSlides.IsStageClass`: classes of stages that fingers keep.

## Main results

* `FurtherProofs.BorderedSlides.exists_movedFinger_of_chart`,
  `FurtherProofs.BorderedSlides.exists_movedFinger`: a finger with its isotopy and its map.
* `FurtherProofs.BorderedSlides.IsTrackedStage.poke`,
  `FurtherProofs.BorderedSlides.IsTrackedStage.poke_tracking`: fingers keep the labels in the set.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.Examples (E2)
open FloerTheory.BorderedUniqueness.Nice (exists_base_mem_iff)
open Sutured.Nice (LineMap poked edgeStep_old_alphaEnd edgeStep_old_betaEnd)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] CurveFrame.toSquareMap

section General

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H H' : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S} {c : H.FingerChart o} {G : H.CurveFrame o} {i j : Fin m}
  {u₁ u₂ : ℝ} {v v' : Bool} (FF : c.FingerFrame G H' i j u₁ u₂ v v')

/-- **Labelled regions after a finger** come from the closed set that holds the labelled regions
before. -/
theorem regionSet_dartMap_subset (hf : c.IsFingered H') {φ : S ≃ₜ S} (hφ : IsRise c φ)
    (hdense : closure H.complement = univ) {t a : H.Dart} (ht : G.OnEdge false i u₁ v t)
    (ha : G.OnEdge true j u₂ v' a) (hst : dartRegion G.isTransverse t = c.stripRegion)
    (hsa : dartRegion G.isTransverse a = c.stripRegion)
    (h₀ : c.chart.symm !₂[0, 0] = G.core false i u₁)
    (h₁ : c.chart.symm !₂[0, 1] = G.core true j u₂)
    (h : G.toSquareMap.CanPush t fun _ : Fin 1 => a) {X : Set S} (hX : IsClosed X)
    {p : H.Dart → Prop}
    (hp : ∀ d d', p d → dartRegion G.isTransverse d' = dartRegion G.isTransverse d → p d')
    (hpX : ∀ d, p d → H.regionSet (dartRegion G.isTransverse d) ⊆ X)
    (hbeyond : p (H.flipDart true a) → p t) {x : (poked h).Dart} (hx : pokeInside h p x) :
    H'.regionSet (dartRegion FF.frame.isTransverse (FF.dartMap (G.toSquareMap.parity t) x)) ⊆
      φ '' X := by
  have hold : ∀ d, p d →
      H'.regionSet (dartRegion FF.frame.isTransverse (FF.old d)) ⊆ φ '' X := fun d hd =>
    regionSet_old_subset_image FF hf hφ hdense hX (hpX d hd) fun hup =>
      hst ▸ hpX t (hbeyond (hp d _ hd (eq_of_mem_regionSet
        (symm_mem_beyond ha hsa h₁ (x := !₂[0, 2]) (by norm_num))
        (hup !₂[0, 2] (by norm_num)))))
  have hE : ∀ f d, dartRegion G.isTransverse (H.flipDart f (G.edgeStep f d)) =
      dartRegion G.isTransverse (H.flipDart f d) := fun f d => by
    rw [← CurveFrame.edgeStep_flipDart, G.dartRegion_edgeStep]
  rcases x with d | ⟨q, e, f, _ | _⟩
  · exact hold d hx
  · show H'.regionSet (dartRegion FF.frame.isTransverse
      (FF.new (G.toSquareMap.parity t == !e, f, false))) ⊆ _
    rw [← edgeStep_old_alphaEnd FF h ha e f, FF.frame.dartRegion_edgeStep]
    refine hold _ ?_
    cases f
    · have : p a := hp t a hx (hsa.trans hst.symm)
      cases e
      exacts [this, hp _ _ this (G.dartRegion_edgeStep true a)]
    · cases e
      exacts [hx, hp _ _ hx (hE true _)]
  · cases f
    · show H'.regionSet (dartRegion FF.frame.isTransverse
        (FF.new (G.toSquareMap.parity t == !e, false, true))) ⊆ _
      rw [← edgeStep_old_betaEnd FF ht e true, FF.frame.dartRegion_edgeStep]
      refine hold _ ?_
      cases e
      exacts [hp _ _ hx (hE false _), hx]
    · exact regionSet_tip_subset_image FF hf hφ
        (fun w hw => hpX _ hx (symm_mem_behind ht hst h₀ hw)) _

end General

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {ρ : ℝ} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b₀ b : Fin H.genus → Circle → Capped C H}

/-- **The push along a chart** for a finger of a free edge moves the free circles by the end of an
isotopy in the chart.  The frame of the moved circles keeps the old darts, and labelled regions come
from the closed set that holds the labelled regions before. -/
theorem exists_movedFinger_of_chart (hb : IsFreeSystem γ b₀ b)
    (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)
    (hw : ∀ l, w l ∈ (stageSystem γ b w).complement)
    {t a : (stageSystem γ b w).Dart} (hcan : (lineMap G).toMap.CanPush t fun _ : Fin 1 => a)
    (free : ¬ (lineMap G).fixedB t)
    {c : (stageSystem γ b w).FingerChart (cappedFrame C H).orientation}
    (hco : c.chart.source ⊆ outer C H) {i j : Fin (curveCount C H)} {u₁ u₂ : ℝ} {v v' : Bool}
    (ht : G.OnEdge false i u₁ v t) (ha : G.OnEdge true j u₂ v' a)
    (hst : dartRegion G.isTransverse t = c.stripRegion)
    (hsa : dartRegion G.isTransverse a = c.stripRegion)
    (h0 : c.chart.symm !₂[0, 0] = G.core false i u₁) (h1 : c.chart.symm !₂[0, 1] = G.core true j u₂)
    (hv₁ : ∀ᶠ z in 𝓝[>] 0, G.band false i (u₁, sgn v * z) ∈ c.chart.source ∧
      0 < c.chart (G.band false i (u₁, sgn v * z)) 1)
    (hv₂ : ∀ᶠ z in 𝓝[>] 0, G.band true j (u₂, sgn v' * z) ∈ c.chart.source ∧
      c.chart (G.band true j (u₂, sgn v' * z)) 1 < 1) :
    ∃ (φ : Capped C H ≃ₜ Capped C H)
      (FF : c.FingerFrame G (stageSystem γ (fun l => φ ∘ b l) w) i j u₁ u₂ v v')
      (P : ((lineMap G).poke hcan).Iso (lineMap FF.frame)),
      Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ ∧
      (∀ z ∉ c.chart.source, ∀ᶠ y in 𝓝 z, φ y = y) ∧
      IsFreeSystem γ b₀ (fun l => φ ∘ b l) ∧ c.IsFingered (stageSystem γ (fun l => φ ∘ b l) w) ∧
      (∀ d, P.toEquiv (.inl d) = FF.old d) ∧
      (∀ l x, Tracking.pokeSide hcan (fun d => (d.1 : Capped C H) ∈ range (b l)) x →
        ((P.toEquiv x).1 : Capped C H) ∈ range (φ ∘ b l)) ∧
      ∀ {X : Set (Capped C H)} {p : (stageSystem γ b w).Dart → Prop}, IsClosed X →
        (∀ d d', p d → dartRegion G.isTransverse d' = dartRegion G.isTransverse d → p d') →
        (∀ d, p d → (stageSystem γ b w).regionSet (dartRegion G.isTransverse d) ⊆ X) →
        (p ((lineMap G).toMap.fA a) → p t) → ∀ x, pokeInside hcan p x →
          (stageSystem γ (fun l => φ ∘ b l) w).regionSet
            (dartRegion FF.frame.isTransverse (P.toEquiv x)) ⊆ φ '' X := by
  have hit : (t.1 : Capped C H) ∈ (stageSystem γ b w).beta i := by
    obtain ⟨-, x, σ, -, -, hd⟩ := ht
    rw [hd.1]
    exact G.core_mem_circle false i x
  obtain ⟨j₀, hi⟩ : ∃ j₀, upperIndex C H i = .inr j₀ := by
    change _ ∈ range (upperFamily γ b i) at hit
    rcases hx : upperIndex C H i with x | j
    · rw [upperFamily, hx] at hit
      exact absurd (mem_iUnion.2 ⟨x, hit⟩) free
    · exact ⟨j, rfl⟩
  obtain ⟨Φ, K, hK, hKc, hΦ, hΦ0, hout, hrise⟩ := exists_rise c
  obtain ⟨hfree, hf⟩ := hb.of_push Φ G hco hK hKc hΦ hΦ0 hout fun z hz =>
    hrise.mem_image_iff (Φ 1).bijective hz
  obtain ⟨F₀⟩ := hfree.exists_frame w
  obtain ⟨FF⟩ := hf.nonempty_fingerFrame G F₀ h0 h1 hv₁ hv₂
  have hbase : ∀ l, (stageSystem γ b w).base l ∉ (stageSystem γ b w).regionSet c.stripRegion :=
    fun l hl => hcan.not_marked ⟨l, hst ▸ hl⟩
  obtain ⟨P, hP⟩ := exists_pokeIso FF hcan hf hw hbase ht ha (fun _ => True)
    (fun z : Capped C H => z ∈ ⋃ l, range (γ l)) (fun _ _ _ _ => Iff.rfl) fun z hz => by
      change z ∈ range (upperFamily γ _ i) at hz
      rw [upperFamily, hi] at hz
      obtain ⟨s, rfl⟩ := hz
      exact fun hx => Set.disjoint_left.1 hfree.isCapSystem.disjoint_outer hx (hfree.mem_outer j₀ s)
  refine ⟨(Φ 1).toHomeomorph, FF, P, ⟨Φ, hΦ, Canon.contMDiff_symm_family Φ hΦ, hΦ0,
    rfl, K, hK, hKc.trans hco, hout⟩, fun z hz => mem_of_superset
      (hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKc h)) fun y => hout 1 y, hfree, hf,
    fun d => hP (.inl d), fun l x hx => ?_, fun {X p} hX hp hpX hbeyond x hx => ?_⟩
  · have hnew : ∀ q, (t.1 : Capped C H) ∈ range (b l) →
        ((FF.new q).1 : Capped C H) ∈ range (Φ 1 ∘ b l) := fun q htl => by
      change (t.1 : Capped C H) ∈ range (upperFamily γ b i) at hit
      rw [upperFamily, hi] at hit
      obtain rfl : l = j₀ := by_contra fun hne =>
        Set.disjoint_left.1 (hb.disjoint hne) htl hit
      have hz : ((FF.new q).1 : Capped C H) ∈ range (upperFamily γ (fun l => Φ 1 ∘ b l) i) := by
        rw [(FF.dartAt_beta q.1 q.2.1 q.2.2).1]
        exact FF.frame.core_mem_circle false i _
      rwa [upperFamily, hi] at hz
    refine (congrArg (fun y => (y.1 : Capped C H) ∈ range (Φ 1 ∘ b l)) (hP x)).mpr ?_
    rcases x with d | ⟨q, e, f, _ | _⟩
    · exact (congrArg (· ∈ range (Φ 1 ∘ b l)) (FF.coe_old d)).mpr
        (IsFreeSystem.mem_range_of_fingered hf
          ((alphaUnion_stageSystem (γ := γ) (b := b) w).subset d.1.2.1) hx)
    · exact hnew _ hx
    · exact hnew _ hx
  refine (congrArg (fun d => (stageSystem γ (fun l => Φ 1 ∘ b l) w).regionSet
    (dartRegion FF.frame.isTransverse d)) (hP x)).subset.trans ?_
  exact regionSet_dartMap_subset FF hf (φ := (Φ 1).toHomeomorph) hrise
    (closure_complement (fun i => ⟨_, (lowerFamily_isSmoothEmbedding i).isEmbedding, rfl⟩)
      fun i => ⟨_, (hb.upperFamily_isSmoothEmbedding i).isEmbedding, rfl⟩) ht ha hst hsa h0 h1 hcan
    hX hp hpX hbeyond hx

/-- **A finger with its isotopy.**  The finger of a free edge across a face moves the free circles
by the end of an isotopy on the side of the diagram, and labelled regions come from the closed set
that holds the labelled regions before. -/
theorem exists_movedFinger (hb : IsFreeSystem γ b₀ b)
    (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)
    (hw : ∀ l, w l ∈ (stageSystem γ b w).complement) {U : Set (Capped C H)} (hU : IsOpen U)
    (hUo : U ⊆ outer C H) (hcurve : outer C H \ U ⊆ (stageSystem γ b w).complement)
    {t a : (stageSystem γ b w).Dart} (hcan : (lineMap G).toMap.CanPush t fun _ : Fin 1 => a)
    (hsf : (lineMap G).toMap.SameFace t a) (free : ¬ (lineMap G).fixedB t)
    (hR : (stageSystem γ b w).regionSet (dartRegion G.isTransverse t) ⊆ U) :
    ∃ (φ : Capped C H ≃ₜ Capped C H)
      (c : (stageSystem γ b w).FingerChart (cappedFrame C H).orientation)
      (G' : (stageSystem γ (fun l => φ ∘ b l) w).CurveFrame (cappedFrame C H).orientation)
      (P : ((lineMap G).poke hcan).Iso (lineMap G')),
      Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ ∧ IsFreeSystem γ b₀ (fun l => φ ∘ b l) ∧
      c.IsFingered (stageSystem γ (fun l => φ ∘ b l) w) ∧ c.chart.source ⊆ U ∧
      c.stripRegion = dartRegion G.isTransverse t ∧
      outer C H \ U ⊆ (stageSystem γ (fun l => φ ∘ b l) w).complement ∧
      (∀ l x, Tracking.pokeSide hcan (fun d => (d.1 : Capped C H) ∈ range (b l)) x →
        ((P.toEquiv x).1 : Capped C H) ∈ range (φ ∘ b l)) ∧
      ∀ {X : Set (Capped C H)} {p : (stageSystem γ b w).Dart → Prop}, IsClosed X →
        (∀ d d', p d → dartRegion G.isTransverse d' = dartRegion G.isTransverse d → p d') →
        (∀ d, p d → (stageSystem γ b w).regionSet (dartRegion G.isTransverse d) ⊆ X) →
        (p ((lineMap G).toMap.fA a) → p t) → ∀ x, pokeInside hcan p x →
          (stageSystem γ (fun l => φ ∘ b l) w).regionSet
            (dartRegion G'.isTransverse (P.toEquiv x)) ⊆ φ '' X := by
  obtain ⟨i, u, v, ht⟩ := exists_onEdge_dart G false t
  obtain ⟨j, u', v', ha⟩ := exists_onEdge_dart G true a
  have hit : (t.1 : Capped C H) ∈ (stageSystem γ b w).beta i := by
    obtain ⟨-, x, σ, -, -, hd⟩ := ht
    rw [hd.1]
    exact G.core_mem_circle false i x
  obtain ⟨j₀, hi⟩ : ∃ j₀, upperIndex C H i = .inr j₀ := by
    change _ ∈ range (upperFamily γ b i) at hit
    rcases hx : upperIndex C H i with x | j
    · rw [upperFamily, hx] at hit
      exact absurd (mem_iUnion.2 ⟨x, hit⟩) free
    · exact ⟨j, rfl⟩
  have hreg : dartRegion G.isTransverse a = dartRegion G.isTransverse t :=
    Sutured.Nice.dartRegion_eq_of_sameFace G hsf
  obtain ⟨c, u₁, u₂, hcU, hstrip, hu₁, hu₂, h0, h1, hv₁, hv₂⟩ :=
    hb.exists_fingerChart G hw hU hUo hcurve hi ht.1 ha.1 ht.dartRegion (hreg ▸ ha.dartRegion) hR
  obtain ⟨φ, FF, P, hφ, -, hfree, hf, -, hside, hlab⟩ :=
    exists_movedFinger_of_chart hb G hw hcan free (hcU.trans hUo) (ht.congr hu₁) (ha.congr hu₂)
      hstrip.symm (hreg.trans hstrip.symm) h0 h1 hv₁ hv₂
  exact ⟨φ, c, FF.frame, P, hφ, hfree, hf, hcU, hstrip, fun z hz =>
    (hf.mem_complement_iff_of_notMem fun h => hz.2 (hcU h)).2 (hcurve hz), hside, hlab⟩

/-- **Labels that stay in a moved set**: the map of a stage, up to renaming, with labels at its
darts.  The free circles of the stage have the property `Q` and come from the first ones by the end
of an isotopy on the side of the diagram, which moves `K` onto a set that holds the regions labelled
by `p`.  The darts labelled by `pI` and `pJ` are on the free circles `i` and `j`. -/
def IsTrackedStage (γ : Fin C.genus → Circle → Capped C H) (w : Fin n → Capped C H)
    (b₀ : Fin H.genus → Circle → Capped C H) (Q : (Fin H.genus → Circle → Capped C H) → Prop)
    (K : Set (Capped C H)) (i j : Fin H.genus) (L : LineMap) (p pI pJ : L.toMap.Dart → Prop) :
    Prop :=
  ∃ φ : Capped C H → Capped C H, Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ ∧
    Q (fun j => φ ∘ b₀ j) ∧
    ∃ (G : (stageSystem γ (fun j => φ ∘ b₀ j) w).CurveFrame (cappedFrame C H).orientation)
      (g : (lineMap G).Iso L),
      (∀ d, p (g.toEquiv d) →
        (stageSystem γ (fun j => φ ∘ b₀ j) w).regionSet (dartRegion G.isTransverse d) ⊆ φ '' K) ∧
      (∀ d, pI (g.toEquiv d) → (d.1 : Capped C H) ∈ range (φ ∘ b₀ i)) ∧
      ∀ d, pJ (g.toEquiv d) → (d.1 : Capped C H) ∈ range (φ ∘ b₀ j)

/-- Labels after a finger do not see the names of the darts. -/
theorem pokeInside_iso {L L' : LineMap} (g : L.Iso L') {t a : L.toMap.Dart}
    (h : L.toMap.CanPush t fun _ : Fin 1 => a) (p : L'.toMap.Dart → Prop) (x : (poked h).Dart) :
    pokeInside (g.canPush h) p ((g.poke h).toEquiv x) ↔
      pokeInside h (fun y => p (g.toEquiv y)) x := by
  rcases x with x | ⟨i, e, _ | _, _ | _⟩
  · exact Iff.rfl
  · exact Iff.rfl
  · exact iff_of_eq (congrArg p (g.fB t))
  · exact iff_of_eq (congrArg p (g.fA a))
  · exact iff_of_eq (congrArg p (g.fB t))

/-- Sides after a finger do not see the names of the darts. -/
theorem pokeSide_iso {L L' : LineMap} (g : L.Iso L') {t a : L.toMap.Dart}
    (h : L.toMap.CanPush t fun _ : Fin 1 => a) (p : L'.toMap.Dart → Prop) (x : (poked h).Dart) :
    Tracking.pokeSide (g.canPush h) p ((g.poke h).toEquiv x) ↔
      Tracking.pokeSide h (fun y => p (g.toEquiv y)) x := by
  rcases x with x | ⟨i, e, f, _ | _⟩
  exacts [Iff.rfl, Iff.rfl, iff_of_eq (congrArg p (g.fB t))]

/-- A class of stages that fingers in the open set `U` keep, such that the regions without base
points are discs in `U`. -/
structure IsStageClass (γ : Fin C.genus → Circle → Capped C H) (w : Fin n → Capped C H)
    (b₀ : Fin H.genus → Circle → Capped C H) (U : Set (Capped C H))
    (Q : (Fin H.genus → Circle → Capped C H) → Prop) : Prop where
  /-- The fingers are in an open set. -/
  isOpen : IsOpen U
  /-- They are on the side of the diagram. -/
  subset : U ⊆ outer C H
  /-- The free circles make a stage. -/
  isFreeSystem : ∀ {b}, Q b → IsFreeSystem γ b₀ b
  /-- The base points are off the curves. -/
  base_mem : ∀ {b}, Q b → ∀ l, w l ∈ (stageSystem γ b w).complement
  /-- The curves on the side of the diagram are in the open set. -/
  diff_subset : ∀ {b}, Q b → outer C H \ U ⊆ (stageSystem γ b w).complement
  /-- The regions without base points are in the open set. -/
  region_subset : ∀ {b}, Q b → ∀ R : (stageSystem γ b w).Region,
    (∀ l, w l ∉ (stageSystem γ b w).regionSet R) → (stageSystem γ b w).regionSet R ⊆ U
  /-- The regions without base points are discs. -/
  disc : ∀ {b}, Q b → ∀ R : (stageSystem γ b w).Region,
    (∀ l, w l ∉ (stageSystem γ b w).regionSet R) →
      Nonempty ((stageSystem γ b w).regionSet R ≃ₜ Metric.ball (0 : E2) 1)
  /-- Fingers in the open set across regions without base points stay in the class. -/
  of_fingered : ∀ {b b'} (_ : Q b) (_ : IsFreeSystem γ b₀ b')
    (_ : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)
    (_ : (stageSystem γ b' w).CurveFrame (cappedFrame C H).orientation)
    {c : (stageSystem γ b w).FingerChart (cappedFrame C H).orientation},
    c.IsFingered (stageSystem γ b' w) → c.chart.source ⊆ U →
      (∀ l, w l ∉ (stageSystem γ b w).regionSet c.stripRegion) →
        outer C H \ U ⊆ (stageSystem γ b' w).complement → Q b'

/-- The polygonal based stages are such a class. -/
theorem isStageClass_based (hρ : ρ < 1) : IsStageClass γ (stageBase C H ρ w) b₀ (workSet C H ρ)
    fun b => IsBased γ w b₀ b ρ ∧ IsPolygonal γ w b ρ where
  isOpen := isOpen_workSet C H hρ
  subset := sdiff_subset
  isFreeSystem h := h.1.isFreeSystem
  base_mem h := h.1.stageBase_mem
  diff_subset h := h.1.diff_subset_complement _
  region_subset h _ := h.1.regionSet_subset_workSet
  disc h := h.2
  of_fingered {b b'} h hb' G G' c hf hsrc hbase hcurve := by
    have h' := h.1.of_fingered hb' hf hcurve
    refine ⟨h', fun R hR => ?_⟩
    exact Sutured.Nice.nonempty_homeomorph_ball_of_fingered (hsrc.trans h.1.workSet_subset)
      (not_not.1 (mt (exists_base_mem_iff h.1.stageBase_mem _).2 (not_exists.2 hbase))) hf G G'
      (h.1.nonempty_homeomorph_of_closure_subset h.2)
      (not_not.1 (mt (exists_base_mem_iff h'.stageBase_mem R).2 (not_exists.2 hR)))

/-- The full stages are such a class. -/
theorem isStageClass_full : IsStageClass γ w b₀ (outer C H) fun b => IsFull γ w b₀ b where
  isOpen := isOpen_outer C H
  subset := Subset.rfl
  isFreeSystem h := h.isFreeSystem
  base_mem h := capBase_mem h.isFreeSystem h.isCapBase
  diff_subset _ := by simp
  region_subset h _ := regionSet_subset_outer_of_base h.isFreeSystem h.isCapBase
  disc h := h.disc
  of_fingered h hb' G G' _ hf hsrc _ _ := h.of_fingered G hb' hf hsrc G'

/-- **Fingers keep labels in the moved set.**  The labels belong to unmarked faces, and one leaves
them across the crossed edge at most into the face of the finger. -/
theorem IsTrackedStage.poke {U K : Set (Capped C H)}
    {Q : (Fin H.genus → Circle → Capped C H) → Prop} (hQ : IsStageClass γ w b₀ U Q)
    (hK : IsClosed K) {i j : Fin H.genus} {L : LineMap} {p pI pJ : L.toMap.Dart → Prop}
    (hL : IsTrackedStage γ w b₀ Q K i j L p pI pJ) {t a : L.toMap.Dart}
    (h : L.toMap.CanPush t fun _ : Fin 1 => a) (hs : L.toMap.SameFace t a) (free : ¬ L.fixedB t)
    (hface : ∀ {x y}, L.toMap.SameFace x y → p x → p y) (hmark : ∀ x, p x → ¬ L.toMap.marked x)
    (hbeyond : p (L.toMap.fA a) → p t) :
    IsTrackedStage γ w b₀ Q K i j (L.poke h) (pokeInside h p) (Tracking.pokeSide h pI)
      (Tracking.pokeSide h pJ) := by
  obtain ⟨φ, hφ, hb, G, g, hp, hI, hJ⟩ := hL
  have hcan := g.symm.canPush h
  have hbase : ∀ l, w l ∉ (stageSystem γ (fun j => φ ∘ b₀ j) w).regionSet
      (dartRegion G.isTransverse (g.symm.toEquiv t)) := fun l hl => hcan.not_marked ⟨l, hl⟩
  obtain ⟨ψ, c, G', P, hψ, hfree, hf, hcU, hstrip, hcurve, hside, hlab⟩ :=
    exists_movedFinger (hQ.isFreeSystem hb) G (hQ.base_mem hb) hQ.isOpen hQ.subset
      (hQ.diff_subset hb) hcan (g.symm.sameFace hs) (mt (g.symm.fixedB t).1 free)
      (hQ.region_subset hb _ hbase)
  have hgg : ∀ y, g.toEquiv (g.symm.toEquiv y) = y := g.toEquiv.apply_symm_apply
  obtain ⟨Ψ, rfl⟩ := hφ.exists_diffeomorph
  have hcircle : ∀ {l : Fin H.genus} {q : L.toMap.Dart → Prop},
      (∀ d, q (g.toEquiv d) → (d.1 : Capped C H) ∈ range (Ψ ∘ b₀ l)) →
      ∀ d, Tracking.pokeSide h q ((P.symm.trans (g.symm.poke h).symm).toEquiv d) →
        (d.1 : Capped C H) ∈ range (ψ ∘ Ψ ∘ b₀ l) := fun {l q} hq d hd => by
    set x := (g.symm.poke h).toEquiv.symm (P.toEquiv.symm d)
    have hx : Tracking.pokeSide hcan (fun y => q (g.toEquiv y)) ((g.symm.poke h).toEquiv x) := by
      refine (pokeSide_iso g.symm h (fun y => q (g.toEquiv y)) x).2 ?_
      simp only [hgg]
      exact hd
    rw [show (g.symm.poke h).toEquiv x = P.toEquiv.symm d from Equiv.apply_symm_apply _ _] at hx
    rw [← P.toEquiv.apply_symm_apply d]
    refine hside l _ ?_
    generalize P.toEquiv.symm d = y at hx
    rcases y with y | ⟨q, e, f, _ | _⟩
    exacts [hq _ hx, hq _ hx, hq _ hx]
  refine ⟨ψ ∘ Ψ, hψ.comp hφ, hQ.of_fingered hb hfree G G' hf hcU (hstrip ▸ hbase) hcurve, G',
    P.symm.trans (g.symm.poke h).symm, fun d hd => ?_, hcircle hI, hcircle hJ⟩
  have := hlab (Ψ.toHomeomorph.isClosedMap K hK) (p := fun y => p (g.toEquiv y))
    (fun d d' hd hdd => ?_) hp (fun hx => ?_) (P.toEquiv.symm d) ?_
  · rw [P.toEquiv.apply_symm_apply] at this
    rwa [image_comp]
  · refine hface (g.sameFace (x := d) (y := d') ?_) hd
    exact ((G.sameFace_of_isDisc (hQ.disc hb _ fun l hl => hmark _ hd ((g.marked d).2 ⟨l, hl⟩))
      hdd).mem_iff (T := {y | (lineMap G).toMap.SameFace d y}) fun f y hy => hy.tail
        (f.casesOn (.inr rfl) (.inl rfl))).1 Relation.ReflTransGen.refl
  · have hx' : p (L.toMap.fA (g.toEquiv (g.symm.toEquiv a))) := (g.fA _).symm ▸ hx
    exact (hgg t).symm ▸ hbeyond (hgg a ▸ hx')
  · set x := (g.symm.poke h).toEquiv.symm (P.toEquiv.symm d)
    have he : (g.symm.poke h).toEquiv x = P.toEquiv.symm d := Equiv.apply_symm_apply _ _
    refine he ▸ (pokeInside_iso g.symm h (fun y => p (g.toEquiv y)) x).2 ?_
    simp only [hgg]
    exact hd

/-- **Fingers keep tracked faces in the moved set.** -/
theorem IsTrackedStage.poke_tracking {U K : Set (Capped C H)}
    {Q : (Fin H.genus → Circle → Capped C H) → Prop} (hQ : IsStageClass γ w b₀ U Q)
    (hK : IsClosed K) {i j : Fin H.genus} {L : LineMap} {T : Tracking L.toMap}
    (hL : IsTrackedStage γ w b₀ Q K i j L T.inside T.onI T.onJ) {t a : L.toMap.Dart}
    (h : L.toMap.CanPush t fun _ : Fin 1 => a) (hs : L.toMap.SameFace t a)
    (free : ¬ L.fixedB t) : IsTrackedStage γ w b₀ Q K i j (L.poke h) (T.poke h hs).inside
      (T.poke h hs).onI (T.poke h hs).onJ :=
  hL.poke hQ hK h hs free (fun hxy => (T.inside_iff hxy).1) T.not_marked
    (T.inside_of_inside_fA h hs)

end FurtherProofs.BorderedSlides
