/-
Circles and generators of a pair of handlebodies with one more handle on both sides.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.EquivalentReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.StabilisedLabels
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairCircles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairingsOver
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TorusMotions
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Proofs.ModelSystems

/-!
# The circles and the generators of a pair with one more handle

A torus is sewn to a surface in the place of a disc.  Circles of a handlebody that miss the disc are
circles of the handlebody with one more handle, with a circle on the torus that an isotopy carries
to the rim of the handle.  For two handlebodies with a Chern class the generators with the crossing
of the two circles on the torus are those of the pair with one more handle on both sides.

## Main results

* `FurtherProofs.FloerNaturality.NeckPlace.areEquivalentFamilies_addCut`,
  `FurtherProofs.FloerNaturality.NeckPlace.areEquivalentFamilies_addDual`: the circles.
* `FurtherProofs.FloerNaturality.NeckPlace.gluePoint_mem_pairTuples_iff`: the generators.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Canon
open FloerTheory.AbsoluteGrading FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface RibbonDiagrams

/-- Isotopies do not change the class of a family of circles. -/
theorem SurfaceMotion.IsTrivial.areEquivalentFamilies {E : PointedDiagram} {X : SurfaceMotion E}
    (h : X.IsTrivial) (m : Fin E.k) {a : CircleFamily E} (ha : IsDiagramFamily E a) :
    AreEquivalentFamilies (E.w m) a (X.family a) := by
  obtain ⟨Φ, hΦ, h1⟩ := h
  have := FurtherTheory.isSmoothCircleIsotopy_of_diffeotopy (A := {E.w m}) ha.isSmoothEmbedding
    ha.disjoint (fun i => disjoint_singleton_right.2 fun hi => ha.w_notMem m (mem_iUnion.2 ⟨i, hi⟩))
    Φ hΦ.contMDiff hΦ.apply_zero (fun t x hx => hx ▸ hΦ.eq_of_mem t _ (mem_range_self m))
  rw [h1] at this
  exact .single (.inl this)

variable {F F' : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k} (N : NeckPlace E) {c : BoundaryCoordinates E.Surface 1}
  (hc : IsShrunkCoordinate c N.coord (1 / 2)) {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'}
  {K : Cut F'} {e : K.Dual} {β : Diffeo F K.base}
  (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) (hd' : F'.IsReadOn (oldMap c (E.w m)) d')
  (hK : K.curve.range = d' '' (newMap c '' range torusLower))
  (he : e.curve.range = d' '' (newMap c '' range torusUpper))
  (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x)))

section Circles

include hk hd hd' hK hβ

/-- **Circles of a handlebody with one more handle**: the old circles and the rim of the handle,
moved on the torus. -/
theorem NeckPlace.areEquivalentFamilies_addCircle {V : Body F}
    (hV : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), V.IsCompleteSystem a)
    (b : Option K.Dual) {δ : Circle → AngleTorus} (hδ : IsTorusCircle δ)
    (hr : (K.rim b).range = d' '' (newMap c '' range δ)) {a : CircleFamily E}
    {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} (ha : N.Misses a) (ha' : IsDiagramFamily E a)
    (hσ : IsTorusMotion σ) (h : AreEquivalentFamilies (E.w m) (bodyCircles d m V) a) :
    AreEquivalentFamilies ((N.model hc).w m)
      (bodyCircles (E := N.model hc) d' m (Cut.add b (V.map β.loops)))
      (N.addCircle hc a (σ ∘ δ)) := by
  have hoff : ∀ i t, a i t ∉ (c.coord 0).source := fun i t ht => ha i t ((hc.mem_source _).1 ht).1
  have hs' := (isDiagramFamily_iff_isSystem hk).1 ha'
  have hs : IsDiagramFamily (N.model hc) (N.addCircle hc a δ) :=
    (isDiagramFamily_iff_isSystem (D := N.model hc) hk).2 <| range_comp (oldMap c) E.w ▸
      isSystem_modelCircles hk hc.target hδ (disjoint_source_of_shrunk hc
        (N.disjoint.mono_right subset_union_right)).symm (isSystem_union hs' (disjoint_right.2
          fun x hx => let ⟨i, t, ht⟩ := mem_iUnion.1 hx; ht ▸ hoff i t))
  rw [range_w_eq_singleton hk E.w m] at hs'
  have h1 := bodyCircles_spec hk hd hV
  have h2 := (h1.2.of_areEquivalentFamilies hd.map_point hs' h1.1 h).add hc.target hβ
    disjoint_torusCoord_source.1 hK b (disjoint_right.2 (forall_mem_range.2 hδ.notMem)) hr hoff
    fun i => Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface c) (newMap c ∘ δ)
      (fun i => oldMap c ∘ a i) i ▸ hs.isSmoothEmbedding i.castSucc
  have h3 := h2.areEquivalentFamilies_bodyCircles (E := N.model hc) hk hd' hs.isSmoothEmbedding
  exact N.family_addCircle hc hσ ha hδ.notMem ▸ h3.trans
    ((N.isTrivial_torusMotion hc hσ).areEquivalentFamilies m hs)

/-- **Circles of a handlebody with one more handle**, over which the lower circle of the torus
bounds. -/
theorem NeckPlace.areEquivalentFamilies_addCut {V : Body F}
    (hV : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), V.IsCompleteSystem a)
    {a : CircleFamily E} {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} (ha : N.Misses a)
    (ha' : IsDiagramFamily E a) (hσ : IsTorusMotion σ)
    (h : AreEquivalentFamilies (E.w m) (bodyCircles d m V) a) :
    AreEquivalentFamilies ((N.model hc).w m)
      (bodyCircles (E := N.model hc) d' m (K.addCut (V.map β.loops)))
      (N.addCircle hc a (σ ∘ torusLower)) :=
  K.addCut_eq_add _ ▸ N.areEquivalentFamilies_addCircle hc hk hd hd' hK hβ hV none
    isTorusCircle_torusLower hK ha ha' hσ h

include he

/-- **Circles of a handlebody with one more handle**, over which the upper circle of the torus
bounds. -/
theorem NeckPlace.areEquivalentFamilies_addDual {V : Body F}
    (hV : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), V.IsCompleteSystem a)
    {a : CircleFamily E} {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} (ha : N.Misses a)
    (ha' : IsDiagramFamily E a) (hσ : IsTorusMotion σ)
    (h : AreEquivalentFamilies (E.w m) (bodyCircles d m V) a) :
    AreEquivalentFamilies ((N.model hc).w m)
      (bodyCircles (E := N.model hc) d' m (K.addDual e (V.map β.loops)))
      (N.addCircle hc a (σ ∘ torusUpper)) :=
  N.areEquivalentFamilies_addCircle hc hk hd hd' hK hβ hV (some e) isTorusCircle_torusUpper he ha
    ha' hσ h

end Circles

section Tuples

variable {P : BodyPair F} {a b : CircleFamily E} (ha : N.Misses a) (hb : N.Misses b)
  (ha' : IsDiagramFamily E a) (hb' : IsDiagramFamily E b) (hx : CurveFamily.Crosses a b)
  (hl : AreEquivalentFamilies (E.w m) (bodyCircles d m P.lower) a)
  (hu : AreEquivalentFamilies (E.w m) (bodyCircles d m P.upper) b)
  {x : SymmetricProductSpace E.Surface E.d} (hxt : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
include hk hd hd' hK he hβ ha hb ha' hb' hx hl hu hxt

/-- The tuples of the pair with one more handle, with the crossing of the coordinate circles. -/
theorem NeckPlace.gluePoint_crossing_mem_iff :
    gluePoint (oldMap c) (x, newMap c (AngleTorus.mk 1 1)) ∈
      pairTuples (E := N.model hc) d' m (.bend K e (.move β P)) (N.addCircle hc a torusLower)
        (N.addCircle hc b torusUpper) ↔ x ∈ pairTuples d m P a b := by
  obtain ⟨κ, hκ⟩ := P.exists_label
  obtain ⟨κ, rfl⟩ := β.pullback_surjective κ
  obtain ⟨κ', u, u', hκ', e₁, e₂, hu₁, hu₂⟩ := exists_modelClass hc hK hβ κ
  have hP : (BodyPair.bend K e (.move β P)).label = chernLabel _ _ κ' :=
    (congrArg (K.label _) ((congrArg β.label hκ).trans (β.label_chernLabel ..))).trans
      (Cut.label_chernLabel_dual hκ')
  obtain ⟨h1, h2, h3⟩ := N.isDiagramFamily_addCircle hc ha' hb' hx ha hb
  have key := hasLabel_model_iff (D := withCircles ha' hb' hx) hc.target
    (disjoint_source_of_shrunk hc (N.ofCircles ha' hb' hx ha hb).disjoint) (v := u) (v' := u')
    (fun k t => hu₁ _ fun h => ha k t ((hc.mem_source _).1 h).1) (fun γ _ hr => ?_) hk m
    (x := ⟨x, hxt⟩)
  · have h4 := pairTuples_eq (E := N.model hc) hk hd' hP h1 h2 h3
      (N.areEquivalentFamilies_addCut hc hk hd hd' hK hβ P.exists_lower ha ha' isTorusMotion_refl
        hl) (N.areEquivalentFamilies_addDual hc hk hd hd' hK he hβ P.exists_upper hb hb'
          isTorusMotion_refl hu)
    refine (Set.ext_iff.1 (h4.trans (congrArg (chernTuples (E := N.model hc) m · _ _) e₂)) _).trans
      (key.trans ?_)
    rw [pairTuples_eq hk hd hκ ha' hb' hx hl hu, e₁]
    rfl
  · rw [show u'.comp γ = 1 from ContinuousMap.ext fun t => by
      obtain ⟨y, hy, e⟩ := hr.le (mem_range_self t)
      exact (congrArg u' e.symm).trans (hu₂ y fun h =>
        disjoint_left.1 disjoint_torusCoord_source.1 h hy)]
    exact Circle.degree_const 1

/-- **The tuples of the pair with one more handle**, for two circles on the torus to which an
isotopy carries the coordinate circles. -/
theorem NeckPlace.gluePoint_mem_pairTuples_iff
    {σ σ' ρ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} (hσ : IsTorusMotion σ)
    (hσ' : IsTorusMotion σ') (hρ : IsTorusMotion ρ)
    (hρl : ρ '' range torusLower = range (σ ∘ torusLower))
    (hρu : ρ '' range torusUpper = range (σ' ∘ torusUpper)) {p : AngleTorus}
    (hp : p ∈ range (σ ∘ torusLower) ∩ range (σ' ∘ torusUpper)) :
    gluePoint (oldMap c) (x, newMap c p) ∈
      pairTuples (E := N.model hc) d' m (.bend K e (.move β P)) (N.addCircle hc a (σ ∘ torusLower))
        (N.addCircle hc b (σ' ∘ torusUpper)) ↔ x ∈ pairTuples d m P a b := by
  obtain ⟨h1, h2, h3⟩ := N.isDiagramFamily_addCircle hc ha' hb' hx ha hb
  have hlo : ∀ t, torusLower t ∉ (torusCoordinates.coord 0).source :=
    isTorusCircle_torusLower.notMem
  have hup : ∀ t, torusUpper t ∉ (torusCoordinates.coord 0).source :=
    isTorusCircle_torusUpper.notMem
  -- the crossing is carried along
  obtain rfl : p = ρ (AngleTorus.mk 1 1) := by
    rw [← hρl, ← hρu] at hp
    obtain ⟨⟨y, hy, rfl⟩, z, hz, h⟩ := hp
    exact congrArg ρ (range_torusLower_inter_range_torusUpper.le ⟨hy, ρ.injective h ▸ hz⟩)
  have h4 : ∀ x ∈ torus (range ∘ a), SymFamily.symmetricMap (N.torusMotion hc hρ).map
      (gluePoint (oldMap c) (x, newMap c (AngleTorus.mk 1 1))) =
        gluePoint (oldMap c) (x, newMap c (ρ (AngleTorus.mk 1 1))) := by
    rintro _ ⟨q, hq, rfl⟩
    refine (congrArg _ (gluePoint_mk _ _)).trans ((SymFamily.symmetricMap_mk _ _).trans (Eq.trans
      (congrArg _ (funext (Fin.cases ?_ fun i => ?_))) (gluePoint_mk _ _).symm))
    · exact extendTorusDiffeomorph_newMap hρ.eq_self hc.target (mem_newMap_source hc.target (hlo 1))
    · obtain ⟨t, ht⟩ := hq i
      have hqi : q i ∈ (oldMap c).source := ht ▸ hc.mem_oldMap_source fun h => ha i t h.1
      exact extendTorusDiffeomorph_oldMap hρ.eq_self hc.target hqi
  have h5 := (carries_pair_of_isTrivial (E := N.model hc) (P := .bend K e (.move β P)) hk hd'
    (N.isTrivial_torusMotion hc hρ)).mem_iff h1 h2 h3
      (N.areEquivalentFamilies_addCut hc hk hd hd' hK hβ P.exists_lower ha ha' isTorusMotion_refl
        hl) (N.areEquivalentFamilies_addDual hc hk hd hd' hK he hβ P.exists_upper hb hb'
          isTorusMotion_refl hu) _ (modelGenerator (D := withCircles ha' hb' hx) hc.target
            (disjoint_source_of_shrunk hc (N.ofCircles ha' hb' hx ha hb).disjoint) ⟨x, hxt⟩).2
  refine Iff.trans ?_ (h5.trans (N.gluePoint_crossing_mem_iff hc hk hd hd' hK he hβ ha hb ha'
    hb' hx hl hu hxt))
  -- the circles are those of the images
  have h1' := N.family_addCircle hc hσ ha hlo ▸ (N.torusMotion hc hσ).isDiagramFamily h1
  have h2' := N.family_addCircle hc hσ' hb hup ▸ (N.torusMotion hc hσ').isDiagramFamily h2
  have h6 := (N.torusMotion hc hρ).isDiagramFamily h1
  have h7 := (N.torusMotion hc hρ).isDiagramFamily h2
  have h8 := (N.torusMotion hc hρ).crosses h1 h2 h3
  rw [N.family_addCircle hc hρ ha hlo] at h6 h8 ⊢
  rw [N.family_addCircle hc hρ hb hup] at h7 h8 ⊢
  have hr : ∀ (a : CircleFamily E) {δ δ' : Circle → AngleTorus}, range δ = range δ' →
      range (range ∘ N.addCircle hc a δ) = range (range ∘ N.addCircle hc a δ') := fun a δ δ' h => by
    have h := (Stab.range_comp_modelCircles E c a δ).trans
      (h ▸ (Stab.range_comp_modelCircles E c a δ').symm)
    exact congrArg range h
  have hl' := hr a ((range_comp ρ torusLower).trans hρl)
  have hu' := hr b ((range_comp ρ torusUpper).trans hρu)
  have hS : DependsOnCircles (pairTuples (E := N.model hc) d' m (.bend K e (.move β P))) :=
    dependsOnCircles_pairTuples (E := N.model hc) hk _
  have h9 : CurveFamily.Crosses (N.addCircle hc a (σ ∘ torusLower))
      (N.addCircle hc b (σ' ∘ torusUpper)) :=
    Duality.crosses_symm (FurtherTheory.crosses_of_range_eq h2'.1 h2'.2 h6.1 h6.2 h1'.1 h1'.2
      (Duality.crosses_symm (FurtherTheory.crosses_of_range_eq h6.1 h6.2 h7.1 h7.2 h2'.1 h2'.2 h8
        hu'.symm)) hl'.symm)
  rw [Subset.antisymm (hS h1' h2' h6 h7 h9 hl'.symm hu'.symm) (hS h6 h7 h1' h2' h8 hl' hu')]
  exact Eq.to_iff (congrArg (· ∈ _) (h4 x hxt.1).symm)

end Tuples

end FurtherProofs.FloerNaturality
