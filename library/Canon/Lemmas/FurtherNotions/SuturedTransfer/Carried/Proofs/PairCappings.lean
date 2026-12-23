/-
Twisted groups of the inner pairs of a capped surface on cappings of their realisations.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.Diffeomorphism
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.PairRule

/-!
# Inner pairs and the cappings of their realisations

A balanced diagram that realises an inner pair of a capped surface has a capping that is
diffeomorphic to it by a map that carries the pair to the circles and the domains of maps to the
circle to such domains.  So a character gives a sign to each loop of the pair, systems have twists,
and the pair and this capping have the same twisted groups on the chosen generators.

## Main results

* `FurtherNotions.SuturedTransfer.isTotalOn_pairRule`, `exists_isTwist_pairRule`: the signs of a pair.
* `FurtherNotions.SuturedTransfer.exists_capping_twistedIn`: the twisted groups of a pair.
-/

open Set Function HeegaardFloer FloerAnalysis FarFloer.Sutured FarFloer.Sutured.Nodes
open FurtherTheory.SuturedGraded
open Manifold3 (circleSet IsPeriodicDomain)
open _root_.Sutured (SuturedManifold BalancedDiagram)
open FarFloer.Based (cappedDiagram)
open FarFloer.Based.Isotopy (withCircles)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D E E' : BalancedDiagram γ} {K : Set D.Surface} {C : D.Capping K}
  {hs : 0 < D.size} {O : Set γ.Spinc} {p : CirclePair (cappedDiagram C hs)}

/-- **The domains of a map** are the same for two diagrams with the same curves. -/
theorem IsMapDomain.of_sameCurves {η : C(OnePoint ((𝓡∂ 3).interior M), Circle)}
    (h : E.SameCurves E') {P : E'.Surface → ℤ} (hP : IsMapDomain E' η P) :
    IsMapDomain E η (extend E'.inclusion P 0 ∘ E.inclusion) := by
  obtain ⟨e, -, he⟩ := BalancedDiagram.exists_diffeomorph_of_range_eq E E' h.range_inclusion
  have hset : ∀ {A : Set E.Surface} {B : Set E'.Surface}, E'.inclusion '' B = E.inclusion '' A →
      e '' A = B := fun {A B} hAB => E'.isEmbedding.injective.image_injective <| by
    rw [hAB, image_image]
    exact image_congr fun x _ => he x
  have heq : extend E'.inclusion P 0 ∘ E.inclusion = P ∘ e := funext fun x => by
    rw [comp_apply, ← he x, E'.isEmbedding.injective.extend_apply, comp_apply]
  rw [heq]
  exact (isMapDomain_comp_iff e.toHomeomorph (H := fun _ => Diffeomorph.refl _ _ _)
    contMDiff_snd (fun _ => rfl) (fun z => he z) (hset h.lower) (hset h.upper)).2 hP

/-- **The signs of a pair** are those that any one of its realisations gives. -/
theorem pairRule_iff (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hE : IsRealisedBy p E) (χ : Character M) {F : C.Closed → ℤ} {ε : ℤˣ} :
    pairRule hp χ F ε ↔ ∃ g : E.Surface → ℤ, charRule E χ g ε ∧
      ∀ q ∈ offCurves (range ∘ p.1) (range ∘ p.2),
        F q = C.extend (extend E.inclusion g 0 ∘ D.inclusion) q := by
  refine ⟨?_, fun ⟨g, hg, hF⟩ => ⟨E, g, hE, hg, hF⟩⟩
  rintro ⟨E', P, hE', ⟨η, hη, rfl⟩, hF⟩
  refine ⟨_, ⟨η, hη.of_sameCurves ⟨hE'.range_inclusion.trans hE.range_inclusion.symm,
    hE'.lower.trans hE.lower.symm, hE'.upper.trans hE.upper.symm⟩, rfl⟩, fun q hq =>
    (hF q hq).trans (congrArg (C.extend · q) (funext fun y => ?_))⟩
  obtain ⟨x, hx⟩ := hE.range_inclusion.superset (mem_range_self y)
  rw [comp_apply, comp_apply, ← hx, E.isEmbedding.injective.extend_apply, comp_apply]

/-- A pointed diffeomorphism carries periodic domains. -/
theorem isPeriodicDomain_comp_symm {P Q : FarFloer.Based.BasedDiagram}
    {e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface} (h : P.IsPointedDiffeomorphism Q e)
    {F : P.Surface → ℤ}
    (hF : IsPeriodicDomain univ (circleSet P.lower) (circleSet P.upper) (range P.w) F) :
    IsPeriodicDomain univ (circleSet Q.lower) (circleSet Q.upper) (range Q.w) (F ∘ e.symm) := by
  have h' := isPointedDiffeomorphism_symm h
  refine IsPeriodicDomain.comp
    (show Topology.IsEmbedding (⇑e.symm) from e.symm.toHomeomorph.isEmbedding) ?_
  rw [image_univ, (show Function.Surjective (⇑e.symm) from e.symm.surjective).range_eq,
    ← Transport.circleSet_eq_image h'.2.1, ← Transport.circleSet_eq_image h'.2.2.1, h'.2.2.2]
  exact hF

section Capping

variable {hs' : 0 < E.size} {K₀ : Set E.Surface} {C₀ : E.Capping K₀}
  {e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
  {f : C.Closed ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C₀.Closed}

/-- A function on a realisation is read alike on the two cappings if it vanishes off the smaller
one. -/
theorem extend_realised (he : ∀ x, D.inclusion (e x) = E.inclusion x)
    (hpt : ∀ x ∈ C₀.map.source, e x ∈ C.map.source ∧ C₀.map x = f (C.map (e x)))
    {g : E.Surface → ℤ} (hg : ∀ x ∉ C₀.map.source, g x = 0) (q : C.Closed) :
    C.extend (extend E.inclusion g 0 ∘ D.inclusion) q = C₀.extend g (f q) := by
  have hcomp : extend E.inclusion g 0 ∘ D.inclusion = g ∘ e.symm := funext fun y => by
    rw [comp_apply, ← e.apply_symm_apply y, he, E.isEmbedding.injective.extend_apply,
      e.apply_symm_apply, comp_apply]
  have hge : (g ∘ e.symm) ∘ e = g := funext fun x => congrArg g (e.symm_apply_apply x)
  rw [hcomp, ← extend_comp_of_transported (e := e.toEquiv) hpt (g := g ∘ e.symm) fun x hx =>
    (congrFun hge x).trans (hg x hx)]
  exact congrArg (C₀.extend · (f q)) hge

/-- **The signs of a pair on a periodic domain** are those on the capping of a realisation. -/
theorem pairRule_iff_of_isPeriodicDomain (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hE : IsRealisedBy p E) (he : ∀ x, D.inclusion (e x) = E.inclusion x)
    (hpt : ∀ x ∈ C₀.map.source, e x ∈ C.map.source ∧ C₀.map x = f (C.map (e x)))
    (hf : (withCircles hp.lower hp.upper hp.crosses).IsPointedDiffeomorphism
      (cappedDiagram C₀ hs') f) (χ : Character M) {F : C₀.Closed → ℤ} {ε : ℤˣ}
    (hF : IsPeriodicDomain univ (circleSet C₀.lower) (circleSet C₀.upper)
      (range (cappedDiagram C₀ hs').w) F) :
    pairRule hp χ (F ∘ f) ε ↔ cappedCharRule C₀ hs' χ F ε := by
  have hw : range (cappedDiagram C₀ hs').w = {C₀.base} := by simp
  obtain ⟨hg₀, hFg₀⟩ := isPeriodicDomain_indicator C₀ (hw ▸ hF)
  have hoff := apply_mem_offCurves_iff hf
  rw [pairRule_iff hp hE]
  refine exists_congr fun g => and_congr_right fun ⟨η, hη, _⟩ => ?_
  constructor
  · intro h q hq
    by_cases hqt : q ∈ C₀.map.target
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ C₀.map.source, C₀.map x = q :=
        ⟨_, C₀.map.map_target hqt, C₀.map.right_inv hqt⟩
      rw [(hpt x hx).2] at hq
      have := h (C.map (e x)) ((hoff _).1 hq)
      rwa [C.extend_map _ (hpt x hx).1, comp_apply, comp_apply, he,
        E.isEmbedding.injective.extend_apply, ← (hpt x hx).2, ← C₀.extend_map g hx] at this
    · rw [hFg₀ q hq, C₀.extend_of_notMem _ hqt, C₀.extend_of_notMem _ hqt]
  · intro h q hq
    refine (h (f q) ((hoff q).2 hq)).trans (extend_realised he hpt (fun x hx => ?_) q).symm
    rw [eq_of_extend_eq C₀ hη.isPeriodicDomain hg₀ (fun q hq => (h q hq).symm.trans (hFg₀ q hq))
      fun hm => hx (hm.elim (fun h => iUnion_subset C₀.lower_mem_source h)
        fun h => iUnion_subset C₀.upper_mem_source h), indicator_of_notMem hx]

end Capping

/-- **A character gives a sign to every periodic domain** of a realised pair. -/
theorem exists_pairRule (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hE : IsRealisedBy p E) (χ : Character M) {F : C.Closed → ℤ}
    (hF : IsPeriodicDomain univ (circleSet p.1) (circleSet p.2) (range (cappedDiagram C hs).w) F) :
    ∃ ε, pairRule hp χ F ε := by
  have hs' := hE.size_pos
  have : Nonempty E.Surface := ⟨E.lower ⟨0, hs'⟩ 1⟩
  obtain ⟨e, C₀, f, he, hpt, hf, -⟩ := exists_capping_of_isRealisedBy hp hE hs' isCompact_empty
    fun x hx => absurd hx (notMem_empty x)
  have hF₀ := isPeriodicDomain_comp_symm hf hF
  have hw : range (cappedDiagram C₀ hs').w = {C₀.base} := by simp
  obtain ⟨ε, hε⟩ := exists_cappedCharRule C₀ hs' χ (hw ▸ hF₀)
  have h := (pairRule_iff_of_isPeriodicDomain hp hE he hpt hf χ hF₀).2 hε
  exact ⟨ε, (funext fun q => congrArg F (f.symm_apply_apply q) : (F ∘ f.symm) ∘ f = F) ▸ h⟩

/-- **The sign of a periodic domain is unique.** -/
theorem pairRule_unique (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p) (χ : Character M)
    {F F' : C.Closed → ℤ} {ε ε' : ℤˣ}
    (hF : IsPeriodicDomain univ (circleSet p.1) (circleSet p.2) (range (cappedDiagram C hs).w) F)
    (hFF : ∀ q ∉ circleSet p.1 ∪ circleSet p.2, F' q = F q) (h : pairRule hp χ F ε)
    (h' : pairRule hp χ F' ε') : ε' = ε := by
  obtain ⟨E, -, hE, -⟩ := id h
  have hs' := hE.size_pos
  have : Nonempty E.Surface := ⟨E.lower ⟨0, hs'⟩ 1⟩
  obtain ⟨e, C₀, f, he, hpt, hf, -⟩ := exists_capping_of_isRealisedBy hp hE hs' isCompact_empty
    fun x hx => absurd hx (notMem_empty x)
  have hF₀ := isPeriodicDomain_comp_symm hf hF
  have hiff := fun ε => pairRule_iff_of_isPeriodicDomain (ε := ε) hp hE he hpt hf χ hF₀
  rw [(funext fun q => congrArg F (f.symm_apply_apply q) : (F ∘ f.symm) ∘ f = F)] at hiff
  obtain ⟨g, ⟨η, hη, rfl⟩, hg⟩ := (hiff ε).1 h
  obtain ⟨g', ⟨η', hη', rfl⟩, hg'⟩ := (hiff ε').1 <| by
    obtain ⟨E', P, hE', hP, hF'⟩ := h'
    exact ⟨E', P, hE', hP, fun q hq => (hFF q hq).symm.trans (hF' q hq)⟩
  exact hη'.apply_eq hη (fun _ => eq_of_extend_eq C₀ hη'.isPeriodicDomain hη.isPeriodicDomain
    fun q hq => (hg' q hq).symm.trans (hg q hq)) χ

/-- **The signs of a pair are multiplicative.** -/
theorem pairRule_mul (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p) (χ : Character M)
    {F F' : C.Closed → ℤ} {ε ε' : ℤˣ} (h : pairRule hp χ F ε) (h' : pairRule hp χ F' ε') :
    pairRule hp χ (F + F') (ε * ε') := by
  obtain ⟨E, g, hE, ⟨η, hη, rfl⟩, hg⟩ := h
  obtain ⟨g', ⟨η', hη', rfl⟩, hg'⟩ := (pairRule_iff hp hE χ).1 h'
  refine ⟨E, g + g', hE, ⟨η * η', hη.mul hη', (map_mul χ η η').symm⟩, fun q hq => ?_⟩
  rw [Pi.add_apply, hg q hq, hg' q hq, ← extend_add]
  refine congrArg (C.extend · q) (funext fun y => ?_)
  obtain ⟨x, hx⟩ := hE.range_inclusion.superset (mem_range_self y)
  simp only [Pi.add_apply, comp_apply, ← hx, E.isEmbedding.injective.extend_apply]

/-- The domain of a loop of an inner pair that misses the basepoint is periodic. -/
theorem isPeriodicDomain_of_loop_pair (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    {x : (withCircles hp.lower hp.upper hp.crosses).Generator} {φ : DiskClass _ x x}
    {F : C.Closed → ℤ} (hF : HasDomain _ φ F)
    (h0 : ∀ i, F ((withCircles hp.lower hp.upper hp.crosses).w i) = 0) :
    IsPeriodicDomain univ (circleSet p.1) (circleSet p.2) (range (cappedDiagram C hs).w) F :=
  FloerAnalysis.IsDomain.isPeriodicDomain (φ := φ) (f := F)
    (fun k => ((withCircles hp.lower hp.upper hp.crosses).isClosed_circles k).1)
    (fun k => ((withCircles hp.lower hp.upper hp.crosses).isClosed_circles k).2) hF
    (forall_mem_range.2 h0)

/-- **Every loop of a realised pair has a sign.** -/
theorem isTotalOn_pairRule (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hE : IsRealisedBy p E) (χ : Character M)
    (S : Set (withCircles hp.lower hp.upper hp.crosses).Generator) :
    IsTotalOn (pairRule hp χ) S := fun _ _ _ _ hF h0 =>
  exists_pairRule hp hE χ (isPeriodicDomain_of_loop_pair hp hF h0)

/-- **Every system of a realised pair has a twist.** -/
theorem exists_isTwist_pairRule (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hE : IsRealisedBy p E) (χ : Character M)
    (S : Set (withCircles hp.lower hp.upper hp.crosses).Generator)
    (o₀ : TamedSystems (withCircles hp.lower hp.upper hp.crosses)) :
    ∃ o₁, IsTwist (pairRule hp χ) S o₀ o₁ :=
  exists_isTwist rfl (fun _ hF => exists_pairRule hp hE χ hF)
    (fun _ _ _ _ hF hFF => pairRule_unique hp χ hF hFF) (fun _ _ _ _ => pairRule_mul hp χ) S o₀

/-- **Every system of the interchanged pair has a twist.** -/
theorem exists_isTwist_pairRule_swap (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hE : IsRealisedBy p E) (χ : Character M)
    (S : Set (withCircles hp.swap.lower hp.swap.upper hp.swap.crosses).Generator)
    (o₀ : TamedSystems (withCircles hp.swap.lower hp.swap.upper hp.swap.crosses)) :
    ∃ o₁, IsTwist (D := withCircles hp.swap.lower hp.swap.upper hp.swap.crosses) (pairRule hp χ) S
      o₀ o₁ :=
  exists_isTwist (D := withCircles hp.swap.lower hp.swap.upper hp.swap.crosses) rfl
    (fun _ hF => exists_pairRule hp hE χ (isPeriodicDomain_swap hF))
    (fun _ _ _ _ hF hFF => pairRule_unique hp χ (isPeriodicDomain_swap hF) fun q hq =>
      hFF q fun h => hq (Or.symm h))
    (fun _ _ _ _ => pairRule_mul hp χ) S o₀

/-- **The bridge to a capping of a realisation.**  An inner pair and a suitable capping of a diagram
that realises it have the same twisted groups on the chosen generators. -/
theorem exists_capping_twistedIn [Nonempty E.Surface]
    (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
      A.HasClassAt P s → B.HasClassAt P s)
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p) (hE : IsRealisedBy p E)
    (hs' : 0 < E.size) {K₀ : Set E.Surface} (hK₀ : IsCompact K₀)
    (hsrc : ∀ x ∈ K₀, E.inclusion x ∈ D.inclusion '' C.map.source) :
    ∃ C₀ : E.Capping K₀,
      KeepsTwistedGroups (pairRule hp) (pairIn O hp) (cappedCharRule C₀ hs') (cappedIn O C₀ hs') ∧
        KeepsTwistedGroups (cappedCharRule C₀ hs') (cappedIn O C₀ hs') (pairRule hp)
          (pairIn O hp) := by
  obtain ⟨e, C₀, f, he, hpt, hf, hadm⟩ := exists_capping_of_isRealisedBy hp hE hs' hK₀ hsrc
  have hcl := isClassClosed_pairIn hfield (O := O) hp
  have hcl' := isClassClosed_cappedIn (O := O) C₀ hs'
  have hgen : ∀ (z : (withCircles hp.lower hp.upper hp.crosses).Generator)
      (w : (cappedDiagram C₀ hs').Generator), SymmetricProductSpace.points w.1 =
        (SymmetricProductSpace.points z.1).map f → (z ∈ pairIn O hp ↔ w ∈ cappedIn O C₀ hs') := by
    intro z w hzw
    obtain ⟨x, rfl⟩ := C₀.generatorEquiv.surjective w
    rw [mem_pairIn_iff hfield hp hE he hpt z x hzw]
    exact C₀.generatorEquiv.injective.mem_set_image.symm
  -- the signs of the capping, read on the pair
  let R : Character M → SignRule (withCircles hp.lower hp.upper hp.crosses) :=
    fun χ F ε => cappedCharRule C₀ hs' χ (F ∘ f.symm) ε
  have hR : ∀ {x : (withCircles hp.lower hp.upper hp.crosses).Generator} (φ : DiskClass _ x x)
      (F : C.Closed → ℤ), HasDomain _ φ F →
        (∀ i, F ((withCircles hp.lower hp.upper hp.crosses).w i) = 0) → ∀ χ ε,
          pairRule hp χ F ε ↔ R χ F ε := fun φ F hF h0 χ ε => by
    have h := pairRule_iff_of_isPeriodicDomain (ε := ε) hp hE he hpt hf χ
      (isPeriodicDomain_comp_symm hf (isPeriodicDomain_of_loop_pair hp hF h0))
    rwa [(funext fun q => congrArg F (f.symm_apply_apply q) : (F ∘ f.symm) ∘ f = F)] at h
  refine ⟨C₀, fun G ⟨q, hq⟩ => ?_, fun G hG => ?_⟩
  · refine HasTwistedGroups.of_isPointedDiffeomorphism f hp.admissible hadm hf hcl hcl' hgen
      (R := R) (fun χ F ε => iff_of_eq (congrArg (cappedCharRule C₀ hs' χ · ε)
        (funext fun q => congrArg F (f.apply_symm_apply q))))
      (fun χ => isTotalOn_cappedCharRule C₀ hs' χ _) (fun χ o₀ => ?_)
      ⟨q, fun χ q₁ h₁ => hq χ q₁ fun x hx φ F ε hF h0 hε =>
        h₁ x hx φ F ε hF h0 ((hR φ F hF h0 χ ε).1 hε)⟩
    obtain ⟨o₁, h₁⟩ := exists_isTwist_pairRule hp hE χ (pairIn O hp) o₀
    exact ⟨o₁, fun x hx φ F ε hF h0 hε => h₁ x hx φ F ε hF h0 ((hR φ F hF h0 χ ε).2 hε)⟩
  · obtain ⟨q, hq⟩ := HasTwistedGroups.of_isPointedDiffeomorphism (P := cappedDiagram C₀ hs')
      (Q := withCircles hp.lower hp.upper hp.crosses) f.symm hadm hp.admissible
      (isPointedDiffeomorphism_symm hf) hcl' hcl (R' := R) (fun w z hwz => (hgen z w (by
        rw [hwz, Multiset.map_map]
        exact ((Multiset.map_congr rfl fun p _ => f.apply_symm_apply p).trans
          (Multiset.map_id' _)).symm)).symm) (fun _ _ _ => Iff.rfl)
      (fun χ x hx φ F hF h0 => (isTotalOn_pairRule hp hE χ _ x hx φ F hF h0).imp fun ε =>
        (hR φ F hF h0 χ ε).1) (fun χ q => exists_isTwist_cappedCharRule C₀ hs' χ _ q) hG
    exact ⟨q, fun χ q₁ h₁ => hq χ q₁ fun x hx φ F ε hF h0 hε =>
      h₁ x hx φ F ε hF h0 ((hR φ F hF h0 χ ε).2 hε)⟩

end FurtherNotions.SuturedTransfer

end
