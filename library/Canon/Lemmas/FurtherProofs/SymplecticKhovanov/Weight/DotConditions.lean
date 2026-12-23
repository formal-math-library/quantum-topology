/-
The conditions on discs over translates of the bigon with one pole and a dot.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Dots
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.RegularLevels
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Velocity
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ResidueLevels
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SectionBreaking

/-!
# Discs over the bigon with a dot

The conditions on the pole of a disc over a translate of the bigon do not change under translation.
Together with those on the centre of the disc they are a mean near the disc.

## Main definitions

* `SeidelSmith.movedSections O f τ P`: the discs over translates of the bigon with one pole.
* `SeidelSmith.cornerDiscs O f`: the discs over a corner without pole.
* `SeidelSmith.PointCondition.conditions`, `SeidelSmith.PointCondition.discs`: the conditions on the
  centre of a disc, and the discs that satisfy them.
* `SeidelSmith.PointCondition.limitDiscs`: the discs that may be limits of those.

## Main results

* `SeidelSmith.IsSuspension.exists_isGermOff_append`: the conditions on the pole and on the centre
  are a mean.
* `SeidelSmith.hasLimits_dots`: limits of discs over the bigon with a dot.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

section Translate

variable {X : Type*} [TopologicalSpace X] {O : Set X} {f g : X → ℂ} {τ : ℝ} {P : Set (ℝ × ℝ)}

/-- The residues along a map of the strip do not change under translation. -/
theorem residueAlong_translate (O : Set X) (f p : X → ℂ) (t : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) :
    residueAlong O f p (stripForm (translate t u)) = residueAlong O f p (stripForm u) := by
  by_cases h : ∃ q : ℂ × ℂ, HasResidue O f (stripForm u) q.1 q.2
  · obtain ⟨q, hq⟩ := h
    exact hq.residueAlong_translate t p
  · have h' : ¬∃ q : ℂ × ℂ, HasResidue O f (stripForm (translate t u)) q.1 q.2 := fun ⟨q, hq⟩ =>
      h ⟨(_, q.2), translate_neg_translate t u ▸ hq.translate (-t)⟩
    rw [residueAlong, residueAlong, dif_neg h, dif_neg h']

theorem poleConditions_translate (t : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) :
    poleConditions O f g τ (translate t u) = poleConditions O f g τ u := by
  simp only [poleConditions, residueAlong_translate]

/-- The discs over translates of the bigon with one pole, at the time `τ`, for the places and
residues in `P`. -/
abbrev movedSections (O : Set X) (f : X → ℂ) (τ : ℝ) (P : Set (ℝ × ℝ)) :
    Set C(closedBall (0 : ℂ) 1, X × PlanePair) :=
  poleDiscs (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace τ P ∩ {u | ∃ θ, IsOverBigon θ u}

theorem translate_mem_movedSections_iff (t : ℝ) (u : C(closedBall (0 : ℂ) 1, X × PlanePair)) :
    translate t u ∈ movedSections O f τ P ↔ u ∈ movedSections O f τ P := by
  have key : ∀ {t} {u : C(closedBall (0 : ℂ) 1, X × PlanePair)}, u ∈ movedSections O f τ P →
      translate t u ∈ movedSections O f τ P := fun {t u} ⟨h, θ, hθ⟩ =>
    ⟨translate_mem_poleDiscs h t, θ + t, hθ.translate t⟩
  exact ⟨fun h => translate_neg_translate t u ▸ key h, key⟩

theorem bigonTime_translate {u : C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hu : u ∈ movedSections O f τ P) (t : ℝ) : bigonTime (translate t u) = bigonTime u + t := by
  obtain ⟨-, θ, hθ⟩ := hu
  rw [hθ.bigonTime_eq, (hθ.translate t).bigonTime_eq]

/-- The discs over the bigon itself are those with the time zero. -/
theorem setOf_bigonTime_eq_zero :
    {u ∈ movedSections O f τ P | bigonTime u = 0} = bigonSections O f τ P := by
  ext u
  constructor
  · rintro ⟨⟨h, θ, hθ⟩, h0⟩
    obtain rfl := hθ.bigonTime_eq.symm.trans h0
    exact ⟨⟨h, h0⟩, hθ⟩
  · rintro ⟨⟨h, h0⟩, hθ⟩
    exact ⟨⟨h, 0, hθ⟩, h0⟩

/-- A translate of such a disc lies over the bigon itself. -/
theorem exists_translate_mem_bigonSections {u : C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hu : u ∈ movedSections O f τ P) : ∃ t, translate t u ∈ bigonSections O f τ P := by
  obtain ⟨h, θ, hθ⟩ := hu
  have h1 := hθ.translate (-θ)
  rw [add_neg_cancel] at h1
  exact ⟨-θ, ⟨translate_mem_poleDiscs h _, h1.bigonTime_eq⟩, h1⟩

/-- A disc with one pole meets the zeros of `f`. -/
theorem exists_eq_zero_of_mem_movedSections {u : C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hu : u ∈ movedSections O f τ P) : ∃ z, (u z).1 ∈ O ∧ f (u z).1 = 0 := by
  obtain ⟨⟨a, s, r, -, h, -⟩, -⟩ := hu
  have ha := Ioo_subset_Icc_self h.re_mem
  refine ⟨StripPath.stripPoint (a.im, ⟨a.re, ha⟩), ?_⟩
  rw [show u _ = _ from StripPath.stripArc_eq_stripForm u a.im ⟨a.re, ha⟩]
  exact (h.eq_zero_iff a ha).2 rfl

theorem movedSections_mono {P' : Set (ℝ × ℝ)} (h : P ⊆ P') :
    movedSections O f τ P ⊆ movedSections O f τ P' := by
  rintro u ⟨⟨a, s, r, hsr, hu⟩, h1⟩
  exact ⟨⟨a, s, r, h hsr, hu⟩, h1⟩

/-- The discs whose residue is in a given set. -/
theorem setOf_movedSections (I R Q : Set ℝ) :
    {u ∈ movedSections O f τ (I ×ˢ R) | sectionResidue O f u ∈ Q} =
      movedSections O f τ (I ×ˢ (R ∩ Q)) := by
  have key {u : C(closedBall (0 : ℂ) 1, X × PlanePair)} {a : ℂ} {r : ℝ}
      (h : HasResidue (Prod.fst ⁻¹' O) (f ∘ Prod.fst) (stripForm u) a r) :
      sectionResidue O f u = r := by
    simp [sectionResidue, h.residueAlong_eq]
  ext u
  constructor
  · rintro ⟨⟨⟨a, s, r, hsr, h, hg⟩, hu⟩, hQ⟩
    exact ⟨⟨a, s, r, ⟨hsr.1, hsr.2, (key h).symm ▸ hQ⟩, h, hg⟩, hu⟩
  · rintro ⟨⟨a, s, r, hsr, h, hg⟩, hu⟩
    exact ⟨⟨⟨a, s, r, ⟨hsr.1, hsr.2.1⟩, h, hg⟩, hu⟩, key h ▸ hsr.2.2⟩

end Translate

/-- The conditions of a list in another order. -/
def swapForm (k l : ℕ) : (Fin (k + l) → ℝ) →L[ℝ] (Fin (l + k) → ℝ) :=
  ContinuousLinearMap.pi
    (Fin.append (fun i => .proj (Fin.natAdd k i)) fun i => .proj (Fin.castAdd l i))

theorem swapForm_append {k l : ℕ} (x : Fin k → ℝ) (y : Fin l → ℝ) :
    swapForm k l (Fin.append x y) = Fin.append y x := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [swapForm]

namespace MeanCondition

variable {d k l : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Linear functions of conditions that are a mean near a disc off a closed set. -/
theorem IsGermOff.map {h : MeanCondition d X k} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {D : Set X}
    {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {w : C(closedBall (0 : ℂ) 1, X)}
    (hh : h.IsGermOff J D G w) (L : (Fin k → ℝ) →L[ℝ] (Fin l → ℝ)) :
    (h.map L).IsGermOff J D (fun u => L (G u)) w := by
  refine ⟨hh.1, fun F hF => ?_⟩
  filter_upwards [hh.2 F hF, hh.1.eventually_isDefinedAt hF] with u h1 h2 hu
  rw [h1 hu, h.value_map L h2]

theorem IsGermOff.congr {h : MeanCondition d X k} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {D : Set X} {G G' : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {w : C(closedBall (0 : ℂ) 1, X)}
    (hh : h.IsGermOff J D G w) (hG : ∀ u, G u = G' u) : h.IsGermOff J D G' w :=
  (funext hG : G = G') ▸ hh

variable {E : Type*} [MetricSpace E] {e : X → E} {h : MeanCondition d X k}
  {M S S' : Set C(closedBall (0 : ℂ) 1, X)} {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ}
  {u v : C(closedBall (0 : ℂ) 1, X)}

theorem IsGermBefore.congr (hh : h.IsGermBefore e M G S u v) (hS : ∀ w ∈ M, w ∈ S ↔ w ∈ S') :
    h.IsGermBefore e M G S' u v :=
  hh.imp fun _ h1 => ⟨h1.1, fun b w hw hs => ⟨(h1.2 b w hw hs).1, (hS w hw).symm.trans
    (h1.2 b w hw hs).2⟩⟩

theorem IsGermAfter.congr (hh : h.IsGermAfter e M G S u v) (hS : ∀ w ∈ M, w ∈ S ↔ w ∈ S') :
    h.IsGermAfter e M G S' u v :=
  hh.imp fun _ h1 => ⟨h1.1, fun b w hw hs => ⟨(h1.2 b w hw hs).1, (hS w hw).symm.trans
    (h1.2 b w hw hs).2⟩⟩

end MeanCondition

namespace PointCondition

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (h : PointCondition d X)
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {c : ℂ} {w : C(closedBall (0 : ℂ) 1, X)}

/-- The two real conditions on the centre of a disc. -/
def conditions (u : C(closedBall (0 : ℂ) 1, X)) : Fin 2 → ℝ :=
  parts (h.toFun (stripForm u centre))

/-- The discs whose centre satisfies the condition. -/
def discs (c : ℂ) : Set C(closedBall (0 : ℂ) 1, X) :=
  {u | stripForm u centre ∈ h.fibre c}

/-- The discs whose centre is a limit of points that satisfy the condition. -/
def limitDiscs (c : ℂ) : Set C(closedBall (0 : ℂ) 1, X) :=
  {u | stripForm u centre ∈ closure (h.fibre c)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
theorem discs_subset : h.discs c ⊆ h.limitDiscs c := fun _ hu => subset_closure hu

variable {h}

/-- Near a disc with the condition the two conditions on the centre are a mean. -/
theorem isGermOff_mean (hw : w ∈ h.discs c)
    (hs : Function.Surjective (h.form (stripForm w centre))) (D : Set X) :
    h.mean.IsGermOff J D h.conditions w :=
  ⟨isDefinedAt_mean.2 ⟨hw.1, hs⟩, fun _ _ => .of_forall fun _ _ => value_mean.symm⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Near a disc with the condition the discs with the condition are a level of the two conditions on
the centre. -/
theorem eventually_mem_discs_iff (hw : w ∈ h.discs c) {D : Set X}
    {l : Filter C(closedBall (0 : ℂ) 1, X)} (hl : IsNearOff D w l) :
    ∀ᶠ u in l, u ∈ h.discs c ↔ h.conditions u = h.conditions w := by
  have h1 := hl.eventually_mem centre centre_mem_strip _ (h.isOpen_source.mem_nhds hw.1)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 h1
  filter_upwards [hA] with u hu
  have h2 : stripForm u centre ∈ h.source :=
    hAB (a := (u, centre)) ⟨hu, mem_of_mem_nhds hB⟩ centre_mem_strip
  have h3 : Function.Injective parts := fun z z' hz => by
    rw [parts_apply, parts_apply] at hz
    exact Complex.ext (congrFun hz 0) (congrFun hz 1)
  refine (and_iff_right h2).trans ?_
  rw [conditions, conditions, h3.eq_iff, show h.toFun (stripForm w centre) = c from hw.2]

/-- Near a disc with the condition and a disc that follows or precedes it the two conditions are a
mean. -/
theorem isGermBefore_mean {E : Type*} [MetricSpace E] {e : X → E} (he : Topology.IsEmbedding e)
    (hw : w ∈ h.discs c) (hs : Function.Surjective (h.form (stripForm w centre)))
    {M N : Set C(closedBall (0 : ℂ) 1, X)} (hN : ∀ w ∈ N, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J w)
    (hM : ∀ w ∈ M, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J w) (v : C(closedBall (0 : ℂ) 1, X)) :
    h.mean.IsGermAt N h.conditions w ∧ h.mean.IsGermBefore e M h.conditions (h.discs c) w v ∧
      h.mean.IsGermAfter e M h.conditions (h.discs c) v w := by
  have hg := isGermOff_mean (J := J) hw hs ∅
  have hS := fun l (hl : IsNearOff ∅ w l) => (eventually_mem_discs_iff hw hl).mono fun u hu
    (_ : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u) => hu
  have h0 := fun x : X => notMem_empty x
  exact ⟨hg.isGermAt (isNearOff_nhds isClosed_empty (h0 _) (h0 _)) hN,
    hg.isGermBefore hS he isClosed_empty (h0 _) (h0 _) (fun z => h0 _) hM,
    hg.isGermAfter hS he isClosed_empty (h0 _) (h0 _) (fun z => h0 _) hM⟩

end PointCondition

/-! ### Conditions near a disc over the bigon -/

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {O : Set X} {O' : Set (X × PlanePair)} {f : X → ℂ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {τ : ℝ} {P : Set (ℝ × ℝ)}
  {H : PointCondition (d + (1 + 1)) (X × PlanePair)} {c : ℂ}
  {w : C(closedBall (0 : ℂ) 1, X × PlanePair)}

section Germs

variable (hA : IsSuspension K O' A) (hf : ∀ r, IsPoleFunction (K r) O f)
  (hO : Disjoint (Prod.fst ⁻¹' O) O')
  (hw : IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A w) (hwP : w ∈ movedSections O f τ P)
include hA hf hO hw hwP

/-- Near a disc over a translate of the bigon the discs with one pole are a level of the two
conditions on it. -/
theorem IsSuspension.eventually_mem_poleDiscs_iff (hP : IsOpen P)
    {l : Filter C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hl : IsNearOff {p | p ∈ Prod.fst ⁻¹' O ∧ (f ∘ Prod.fst) p = 0} w l) :
    ∀ᶠ u in l, IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A u →
      (u ∈ poleDiscs (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace τ P ↔
        poleConditions (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace τ u =
          poleConditions (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace τ w) := by
  rw [poleConditions_eq_zero hwP.1]
  obtain ⟨θ, hθ⟩ := hwP.2
  exact (IsSheared.isPlaceFunction hA fun ζ => hf (bend ζ)).eventually_mem_poleDiscs_iff
    (IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO) hA.isAlmostComplexPath hP hw hwP.1
      (fun z r h => ⟨((h.eq_zero_iff z (Ioo_subset_Icc_self h.re_mem)).2 rfl).1,
        (hθ.bigonPlace_eq ⟨Ioo_subset_Icc_self h.re_mem, trivial⟩).1⟩) hl

/-- Near a disc over a translate of the bigon with one pole the two conditions on it, together with
conditions at the centre of the strip, are a mean. -/
theorem IsSuspension.exists_isGermOff_append {k : ℕ}
    {C : C(closedBall (0 : ℂ) 1, X × PlanePair) → Fin k → ℝ}
    {e : MeanCondition (d + (1 + 1)) (X × PlanePair) k} (he : e.card = 2)
    (hes : e.support ⊆ {PointCondition.centre})
    (heC : e.IsGermOff A {p | p ∈ Prod.fst ⁻¹' O ∧ (f ∘ Prod.fst) p = 0} C w) :
    ∃ h : MeanCondition (d + (1 + 1)) (X × PlanePair) (k + 2),
      h.IsGermOff A {p | p ∈ Prod.fst ⁻¹' O ∧ (f ∘ Prod.fst) p = 0} (fun u => Fin.append (C u)
        (poleConditions (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace τ u)) w := by
  obtain ⟨θ, hθ⟩ := hwP.2
  obtain ⟨h, hh⟩ := (IsSheared.isPlaceFunction hA fun ζ =>
    hf (bend ζ)).exists_isGermOff_poleConditions
      (IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO) hA.isAlmostComplexPath hw hwP.1
      (fun z r h => ⟨((h.eq_zero_iff z (Ioo_subset_Icc_self h.re_mem)).2 rfl).1,
        (hθ.bigonPlace_eq ⟨Ioo_subset_Icc_self h.re_mem, trivial⟩).1⟩) he hes heC
  refine ⟨_, (hh.map (swapForm 2 k)).congr fun u => swapForm_append _ _⟩

/-- Near a disc over a translate of the bigon with one pole the two conditions on it are a mean. -/
theorem IsSuspension.exists_isGermOff_poleConditions :
    ∃ h : MeanCondition (d + (1 + 1)) (X × PlanePair) 2,
      h.IsGermOff A {p | p ∈ Prod.fst ⁻¹' O ∧ (f ∘ Prod.fst) p = 0}
        (poleConditions (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace τ) w := by
  obtain ⟨θ, hθ⟩ := hwP.2
  obtain ⟨e, he, hes, heC⟩ := exists_isGermOff_bigonTime (A := A)
    (hθ.bigonPlace_eq PointCondition.centre_mem_strip).1
      {p | p ∈ Prod.fst ⁻¹' O ∧ (f ∘ Prod.fst) p = 0}
  obtain ⟨h, hh⟩ := hA.exists_isGermOff_append hf hO hw hwP he hes heC
  exact ⟨_, (hh.map (lastForm 1 2)).congr fun u => lastForm_append _ _⟩

/-- Near a disc over a translate of the bigon with one pole and a dot the discs of this kind are a
level of the conditions. -/
theorem IsSuspension.eventually_mem_discs_inter_iff (hP : IsOpen P) (hwc : w ∈ H.discs c)
    {l : Filter C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hl : IsNearOff {p | p ∈ Prod.fst ⁻¹' O ∧ (f ∘ Prod.fst) p = 0} w l) :
    ∀ᶠ u in l, IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A u →
      (u ∈ H.discs c ∩ poleDiscs (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace τ P ↔
        Fin.append (H.conditions u)
          (poleConditions (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace τ u) =
        Fin.append (H.conditions w)
          (poleConditions (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace τ w)) := by
  filter_upwards [hA.eventually_mem_poleDiscs_iff hf hO hw hwP hP hl,
    PointCondition.eventually_mem_discs_iff hwc hl] with u h1 h2 hu
  rw [mem_inter_iff, h1 hu, h2]
  exact Prod.mk_inj.symm.trans (Fin.appendEquiv (α := ℝ) 2 2).injective.eq_iff.symm

end Germs

/-! ### Limits -/

section Limits

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {O : Set X} {f : X → ℂ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {H : PointCondition (d + (1 + 1)) (X × PlanePair)} {c : ℂ} {W : Type*} [MetricSpace W]
  {e : X × PlanePair → W} {Tα Tβ : Set (X × PlanePair)} {τ s₀ s₁ : ℝ} {P P' : Set (ℝ × ℝ)}

/-- The discs over a corner without pole. -/
abbrev cornerDiscs (O : Set X) (f : X → ℂ) : Set C(closedBall (0 : ℂ) 1, X × PlanePair) :=
  {v | (∃ b, ∀ z, (v z).2 = corners (true, b)) ∧ ∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0)}

/-- Limits of discs over translates of the bigon with one pole are such discs, or they lie over a
corner and have no pole. -/
theorem mem_movedSections_union_of_tendstoOnParts
    (hf : IsPoleFunction A (Prod.fst ⁻¹' O) (f ∘ Prod.fst))
    (hA : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A) (he : Topology.IsInducing e)
    (hT : ∀ p ∈ Tα ∪ Tβ, ¬(p.1 ∈ O ∧ f p.1 = 0)) (hPP : P ⊆ P') (hP : IsClosed P')
    (hPs : ∀ p ∈ P', p.1 ∈ Icc s₀ s₁) (h0 : 0 < s₀) (h1 : s₁ < 1)
    {u : ℕ → C(closedBall (0 : ℂ) 1, X × PlanePair)} {v : C(closedBall (0 : ℂ) 1, X × PlanePair)}
    {x z y y' : X × PlanePair}
    (hu : ∀ n, u n ∈ movedSections O f τ P ∩ {u | IsDiscBetween Tα Tβ A x z u})
    (hv : IsDiscBetween Tα Tβ A y y' v) (h : TendstoOnParts e u v) :
    v ∈ movedSections O f τ P' ∪ cornerDiscs O f := by
  choose θ hθ using fun n => (hu n).1.2
  by_cases hb : Tendsto (fun n => |θ n|) atTop atTop
  · exact .inr ⟨IsOverBigon.eq_corners hθ h he hb, IsOverBigon.notMem_zeros hθ h he hf hA
      (fun n => (hu n).2.isHolomorphicDisk) hv hT (fun n => (hu n).1.1) hb⟩
  · obtain ⟨R, hR⟩ : ∃ R : ℝ, ∃ᶠ n in atTop, θ n ∈ closedBall (0 : ℝ) R := by
      simp only [Filter.tendsto_atTop, not_forall, not_eventually, not_le] at hb
      exact hb.imp fun R hR => hR.mono fun n hn => mem_closedBall_zero_iff.2 hn.le
    obtain ⟨θ₀, -, k, hk, hlim⟩ := tendsto_subseq_of_frequently_bounded isBounded_closedBall hR
    have hh := h.comp hk.tendsto_atTop
    exact .inl ⟨IsOverBigon.mem_poleDiscs (fun n => hθ (k n)) hh he hf hA
      (fun n => (hu (k n)).2.isHolomorphicDisk) hv hT (fun n => (movedSections_mono hPP
        (hu (k n)).1).1) hlim hP hPs h0 h1, θ₀,
          IsOverBigon.of_tendstoOnParts (fun n => hθ (k n)) hh he hlim⟩

/-- **The limits of the discs with a dot**: if one disc moves off, another one has the dot. -/
theorem hasLimits_dots (hf : IsPoleFunction A (Prod.fst ⁻¹' O) (f ∘ Prod.fst))
    (hA : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A) (he : Topology.IsInducing e)
    (hT : ∀ p ∈ Tα ∪ Tβ, ¬(p.1 ∈ O ∧ f p.1 = 0)) (hPP : P ⊆ P') (hP : IsClosed P')
    (hPs : ∀ p ∈ P', p.1 ∈ Icc s₀ s₁) (h0 : 0 < s₀) (h1 : s₁ < 1) {deg : X × PlanePair → ℤ} {m : ℤ}
    (hc : ∀ x ∈ Tα ∩ Tβ, ∀ z ∈ Tα ∩ Tβ, HasChains Tα Tβ A e x z
      (movedSections O f τ P ∩ {u | IsDiscBetween Tα Tβ A x z u}))
    (hdeg : ∀ y y' v, IsDiscBetween Tα Tβ A y y' v → v ∈ H.limitDiscs c →
      v ∈ movedSections O f τ P' ∪ cornerDiscs O f → deg y' + m ≤ deg y)
    (hlt : ∀ y y' v, IsDiscBetween Tα Tβ A y y' v →
      v ∈ movedSections O f τ P' ∪ cornerDiscs O f → (∃ z z', v z ≠ v z') → deg y' < deg y) :
    HasLimits Tα Tβ A e deg m (H.discs c ∩ movedSections O f τ P)
      (H.limitDiscs c ∩ (movedSections O f τ P' ∪ cornerDiscs O f))
      (movedSections O f τ P' ∪ cornerDiscs O f) where
  hasChains x hx z hz u hu := hc x hx z hz u fun n => ⟨(hu n).1.2, (hu n).2⟩
  mem_of_tendsto {x z y y' v u} hu hv h := by
    refine ⟨?_, mem_movedSections_union_of_tendstoOnParts hf hA he hT hPP hP hPs h0 h1
      (fun n => ⟨(hu n).1.2, (hu n).2⟩) hv h⟩
    have h1 : Tendsto (fun n : ℕ => (n, PointCondition.centre)) atTop
        (atTop ×ˢ 𝓝[HeegaardFloer.strip] PointCondition.centre) := tendsto_id.prodMk
      (tendsto_const_pure.mono_right (pure_le_nhdsWithin PointCondition.centre_mem_strip))
    exact isClosed_closure.mem_of_tendsto ((h.tendsto he PointCondition.centre_mem_strip).comp h1)
      (.of_forall fun n => subset_closure (hu n).1.1)
  add_le {y y' v} hv h := hdeg y y' v hv h.1 h.2
  mem_of_tendsto_translate {x z y y' v u t} hu _ hv h :=
    mem_movedSections_union_of_tendstoOnParts hf hA he hT hPP hP hPs h0 h1
      (fun n => ⟨(translate_mem_movedSections_iff _ _).2 (hu n).1.2, (hu n).2.translate hA _⟩) hv h
  lt {y y' v} hv h := hlt y y' v hv h

end Limits

end SeidelSmith
