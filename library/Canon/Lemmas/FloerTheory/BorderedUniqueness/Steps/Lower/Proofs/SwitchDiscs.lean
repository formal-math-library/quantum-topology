/-
Lemmas only: discs of one family and the upper circles at split paths with small switches.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Proofs.LowerBlock
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Map
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.SwitchDiscs

/-!
# The discs of a half slide at split paths with small switches

Let two places hold the two cores, and let a disc of a family and the glued upper circles at a
split path vanish at marks that reach every region leaving the places.  It stays in the places and
so is a pair of a holomorphic disc of the left circles and a disc of the capped piece, scaled at
it.  If the marks also reach the left regions outside the left core, a small switch leaves the
right disc constant or of positive index.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_switch_lowerDiscs`: the splitting.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness.Cap
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

variable {U V : Set (GluedSurface L H)}

/-- The pairs of a place are unions. -/
private theorem gluePair_ofSet (hU : IsOpen U) {a b : ℕ}
    (q : SymmetricProductSpace (GluedSurface L H) a × SymmetricProductSpace (GluedSurface L H) b) :
    gluePair (OpenPartialHomeomorph.ofSet U hU) q = Stab.appendTuple q := by
  refine SymmetricProductSpace.ext ?_
  rw [points_gluePair, Stab.points_appendTuple]
  simp

/-- Glued pairs of a place are unions, left first. -/
private theorem castTuple_gluePair_ofSet (hV : IsOpen V)
    (hn : H.genus + L.genus = (gluedBased L H).d)
    (p : SymmetricProductSpace (GluedSurface L H) H.genus)
    (q : SymmetricProductSpace (GluedSurface L H) L.genus) :
    castTuple hn (gluePair (OpenPartialHomeomorph.ofSet V hV) (p, q)) = Stab.appendTuple (q, p) :=
  SymmetricProductSpace.ext ((points_castTuple hn _).trans ((congrArg points
    (gluePair_ofSet hV (p, q))).trans ((Stab.points_appendTuple (p, q)).trans
      ((add_comm _ _).trans (Stab.points_appendTuple (q, p)).symm))))

/-- Renumbered curve families are curve families. -/
private theorem isCurveFamily_comp {n : ℕ} {c : Fin n → Circle → GluedSurface L H}
    (h : IsCurveFamily c) (π : Equiv.Perm (Fin n)) : IsCurveFamily (c ∘ π) :=
  ⟨fun _ => h.injective _, h.disjoint.comp_of_injective π.injective, fun _ => h.contMDiff _,
    fun _ s => h.velocity_ne_zero _ s⟩

/-- A family lists the circles left to a capped piece and those selected on it. -/
private theorem select_append {T : Type*} (c : Fin (L.genus + H.genus) → T) (i : Fin 2)
    (k : Fin (L.genus + H.genus)) :
    c ((finSumFinEquiv (m := L.genus) (n := H.genus)).symm.trans (pieceLower L H i) k) =
      Fin.append (leftSelect c i) (cappedSelect c i) k := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) k <;> simp

/-- The glued upper circles list the left ones and those of a capped piece. -/
private theorem upper_append (i : Fin 2) (k : Fin (L.genus + H.genus)) :
    (gluedBased L H).upper
        ((finSumFinEquiv (m := L.genus) (n := H.genus)).symm.trans (pieceUpper L H) k) =
      Fin.append (leftUpper L H) (cappedBased L H i).upper k := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) k <;>
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Fin.append_left, Fin.append_right] <;>
    exact upper_pieceUpper L H _

/-- The glued upper circles are in the cores. -/
private theorem upper_subset :
    circleSet (gluedBased L H).upper ⊆ leftCore L H ∪ rightCore L H := by
  refine iUnion_subset fun o => ?_
  obtain ⟨x, rfl⟩ := (pieceUpper L H).surjective o
  rw [upper_pieceUpper]
  rcases x with l | k
  exacts [((upper_subset_cores L H 0).2 l).trans subset_union_left,
    ((upper_subset_cores L H 0).1 k).trans subset_union_right]

/-- The upper circles of the left piece are inside the left core. -/
private theorem leftUpper_subset_interior :
    circleSet (leftUpper L H) ⊆ interior (leftCore L H) := by
  obtain ⟨C, -, hC, hin, hup⟩ := exists_compact_leftOutside L H
  exact hup.trans (hin.trans (interior_subset.trans hC))

variable {χ : SymmetricProductSpace (GluedSurface L H) L.genus → ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
    (SymmetricProductSpace (GluedSurface L H) H.genus)}

/-- **The parts of a disc at a split path that vanishes at marks reaching out of the places.** -/
private theorem exists_parts (i : Fin 2) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hLU : leftCore L H ⊆ U) (hRV : rightCore L H ⊆ V)
    {c : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
    (hA : IsCurveFamily c) (hB : IsCurveFamily (S := GluedSurface L H) (gluedBased L H).upper)
    (hχC : ∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → χ x = 0)
    (hJK : ∀ r ∈ Icc (0 : ℝ) 1, ∀ z, (∃ a ∈ points z, a ∉ rightCore L H) →
      ∀ v : Fin H.genus → ℂ, J r z v = Complex.I • v)
    {m : ℕ} {w : Fin m → GluedSurface L H}
    (hmeet : ∀ p ∉ V ∪ U, ∀ᶠ q in 𝓝 p, q ∉ circleSet c ∪ circleSet (gluedBased L H).upper →
      ∃ o, q ∈ connectedComponentIn (circleSet c ∪ circleSet (gluedBased L H).upper)ᶜ (w o))
    {gR : SymmetricProductSpace (GluedSurface L H) H.genus}
    {gL : SymmetricProductSpace (GluedSurface L H) L.genus}
    (hgR : gR ∈ torus (range ∘ cappedSelect c i) ∩ torus (range ∘ (cappedBased L H i).upper))
    (hgRV : ∀ r ∈ points gR, r ∈ V) (hgLU : ∀ r ∈ points gL, r ∈ U)
    {y : SymmetricProductSpace (GluedSurface L H) (L.genus + H.genus)}
    (hy : y ∈ torus (range ∘ (gluedBased L H).upper))
    {φ : WhitneyClass (torus (range ∘ c)) (torus (range ∘ (gluedBased L H).upper))
      (Stab.appendTuple (gL, gR)) y}
    (h0 : IsWFree (range ∘ c) (range ∘ (gluedBased L H).upper) w φ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) (L.genus + H.genus))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (L.genus + H.genus) → ℂ)
      (blockPath (isOpen_leftPart L H) (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H) χ J)
      (torus (range ∘ c)) (torus (range ∘ (gluedBased L H).upper)) (Stab.appendTuple (gL, gR))
      y φ) :
    ∃ (g'L : SymmetricProductSpace (GluedSurface L H) L.genus)
      (g'R : SymmetricProductSpace (GluedSurface L H) H.genus)
      (uL : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) L.genus))
      (uR : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) H.genus)),
      (g'L ∈ torus (range ∘ leftSelect c i) ∩ torus (range ∘ leftUpper L H) ∧
        g'R ∈ torus (range ∘ cappedSelect c i) ∩ torus (range ∘ (cappedBased L H i).upper)) ∧
      (y = Stab.appendTuple (g'L, g'R) ∧ ∀ z, u z = Stab.appendTuple (uL z, uR z)) ∧
      IsWhitneyDisk (torus (range ∘ leftSelect c i)) (torus (range ∘ leftUpper L H)) gL g'L uL ∧
      IsWhitneyDisk (torus (range ∘ cappedSelect c i)) (torus (range ∘ (cappedBased L H i).upper))
        gR g'R uR ∧
      (∀ r ∈ points g'L, r ∈ U) ∧ (∀ r ∈ points g'R, r ∈ V) ∧
      (∀ z, (∀ r ∈ points (uL z), r ∈ U) ∧ ∀ r ∈ points (uR z), r ∈ V) ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin L.genus → ℂ)
        (complexStructurePath (SymmetricProductSpace (GluedSurface L H) L.genus)) uL ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin H.genus → ℂ) ∞ (diskExtension uR) (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, planeDeriv (diskExtension uR) z Complex.I =
        Scaling.scaledPath (fun _ _ => χ (diskExtension uL z)) J (stripCoordinate z)
          (diskExtension uR z) (planeDeriv (diskExtension uR) z 1) := by
  have hCc := (isCompact_cores L H).1.union (isCompact_cores L H).2
  have hclA : ∀ k, IsClosed (range (c k)) := fun k => (isCompact_range (hA.continuous k)).isClosed
  have hclB : ∀ k, IsClosed (range ((gluedBased L H).upper k)) := fun k =>
    (isCompact_range (hB.continuous k)).isClosed
  -- the disc stays in the places
  have hin : ∀ z, ∀ r ∈ points (u z), r ∈ U ∪ V := by
    intro z r hr
    by_contra hrUV
    have hrC : r ∉ leftCore L H ∪ rightCore L H := fun h => hrUV (h.imp (@hLU r) (@hRV r))
    set O : Set (GluedSurface L H) := {p | ∀ᶠ q in 𝓝 p,
      q ∉ circleSet c ∪ circleSet (gluedBased L H).upper →
      ∃ o, q ∈ connectedComponentIn (circleSet c ∪ circleSet (gluedBased L H).upper)ᶜ (w o)} ∩
      (leftCore L H ∪ rightCore L H)ᶜ
    refine notMem_points_of_standard (V := O) ?_ hu
      (isOpen_setOfPred_eventually_nhds.inter hCc.isClosed.isOpen_compl) ?_ ?_
      (show r ∈ O from ⟨hmeet r fun h => hrUV h.symm, hrC⟩) (fun hry => ?_) z hr
    · simp only [Function.comp_apply, iUnion_union_distrib, compl_union]
      have hA' : Dense (⋃ k, range (c k))ᶜ := dense_compl_iUnion_range hA
      exact hA'.inter_of_isOpen_right (dense_compl_iUnion_range (S := GluedSurface L H) hB)
        (isClosed_iUnion_of_finite hclB).isOpen_compl
    · rintro s hs t ⟨a, ha, haO⟩ v
      refine blockPath_apply_of_notMem (C := leftCore L H) (K := rightCore L H) _ _ _ hJK hχC hs
        ?_ v
      rintro ⟨q, hq, rfl⟩
      rw [Stab.points_appendTuple] at ha
      exact haO.2 ((Multiset.mem_add.1 ha).imp (hq.1 a) (hq.2 a))
    · intro q hqO hqa hqb
      have hq : q ∉ circleSet c ∪ circleSet (gluedBased L H).upper := fun h =>
        h.elim (fun h => (mem_iUnion.1 h).elim hqa) fun h => (mem_iUnion.1 h).elim hqb
      obtain ⟨o, ho⟩ := hqO.1.self_of_nhds hq
      have hX : (⋃ k, (range ∘ c) k ∪ (range ∘ (gluedBased L H).upper) k) ⊆
          circleSet c ∪ circleSet (gluedBased L H).upper :=
        (iUnion_union_distrib _ _).subset
      exact CLS.hasClassMultiplicity_of_mem_connectedComponentIn hclA hclB
        (fun h => connectedComponentIn_nonempty_iff.1 ⟨q, ho⟩ (hX h))
        (connectedComponentIn_mono _ (compl_subset_compl.2 hX) ho) ((h0 o 0).2 rfl)
    · obtain ⟨p, hp, rfl⟩ := hy
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hry
      exact hrC (upper_subset (mem_iUnion.2 ⟨k, hp k⟩))
  obtain ⟨-, hW, -, hhol⟩ := hu
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  set zb : closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩
  set zt : closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩
  obtain ⟨uL, uR, huv⟩ := exists_pairSplit (e := OpenPartialHomeomorph.ofSet U hU)
    (q := (gL, gR)) hV hUV u hin (z₀ := zb) ⟨hgLU, hgRV⟩
    ((hW.1 zb rfl).trans (gluePair_ofSet hU _).symm)
  have hpt : ∀ z, (∀ r ∈ points (uL z), r ∈ U) ∧ ∀ r ∈ points (uR z), r ∈ V := fun z => (huv z).1
  have heq : ∀ z, u z = Stab.appendTuple (uL z, uR z) := fun z =>
    (huv z).2.symm.trans (gluePair_ofSet hU _)
  obtain ⟨hL0, hR0⟩ : uL zb = gL ∧ uR zb = gR := Prod.ext_iff.1 (Stab.injOn_appendTuple hUV
    (x₁ := (uL zb, uR zb)) (hpt zb) (x₂ := (gL, gR)) ⟨hgLU, hgRV⟩
    ((heq zb).symm.trans (hW.1 zb rfl)))
  -- the boundary
  have hbd : ∀ {P : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
      {e : Fin L.genus → Circle → GluedSurface L H} {γ : Fin H.genus → Circle → GluedSurface L H}
      (π : Equiv.Perm (Fin (L.genus + H.genus))), IsCurveFamily P →
      (∀ k, P (π k) = Fin.append e γ k) → gR ∈ torus (range ∘ γ) →
      ∀ σ : ℂ, (σ = 1 ∨ σ = -1) →
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (σ * (z : ℂ)).re →
        u z ∈ torus (range ∘ P)) →
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (σ * (z : ℂ)).re →
        uL z ∈ torus (range ∘ e) ∧ uR z ∈ torus (range ∘ γ) := by
    intro P e γ π hP hπ hγ σ hσ hbdy z h₁ h₂
    have he : Fin.append e γ = P ∘ π := funext fun k => (hπ k).symm
    have hF : IsCurveFamily (Fin.append e γ) := he ▸ isCurveFamily_comp hP π
    have hT : torus (range ∘ P) = torus (range ∘ Fin.append e γ) :=
      (torus_comp_perm _ π).symm.trans (congrArg torus (funext fun k => congrArg range (hπ k)))
    obtain ⟨Z, hZ⟩ := exists_isTorusBlock_append hF hU V
    exact hZ.mem_of_isPreconnected
      (isClosed_torus_of_isCompact fun k => isCompact_range (by
        simpa using hF.continuous (Fin.natAdd L.genus k)))
      (L := {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (σ * (z : ℂ)).re})
      (isPreconnected_halfCircle hσ) uR.continuous (f := uL) (fun z => (huv z).1)
      (fun z hz => (huv z).2.symm ▸ hT ▸ hbdy z hz.1 hz.2) (z₀ := zb)
      ⟨by simp [zb], by rcases hσ with rfl | rfl <;> simp [zb]⟩ (hR0.symm ▸ hγ) ⟨h₁, h₂⟩
  have hlo : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re →
      uL z ∈ torus (range ∘ leftSelect c i) ∧ uR z ∈ torus (range ∘ cappedSelect c i) :=
    fun z h₁ h₂ => hbd _ hA (select_append c i) hgR.1 1 (.inl rfl)
      (fun z h₁ h₂ => hW.2.2.1 z h₁ (by simpa using h₂)) z h₁ (by simpa using h₂)
  have hup : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
      uL z ∈ torus (range ∘ leftUpper L H) ∧ uR z ∈ torus (range ∘ (cappedBased L H i).upper) :=
    fun z h₁ h₂ => hbd _ hB (upper_append i) hgR.2 (-1) (.inr rfl)
      (fun z h₁ h₂ => hW.2.2.2 z h₁ (by simpa using h₂)) z h₁ (by simpa using h₂)
  -- the equations
  have hhol' : IsHolomorphicDisk 𝓘(ℝ, Fin (L.genus + H.genus) → ℂ)
      (blockPath hU hV hUV χ J) u := by
    refine ⟨hhol.1, fun z hz => ?_⟩
    rw [hhol.2 z hz]
    show blockMap _ _ _ χ _ _ _ = blockMap _ _ _ χ _ _ _
    rw [blockMap_congr_sets hU hV hUV (isOpen_leftPart L H) (isOpen_rightPart L H)
      (disjoint_leftPart_rightPart L H) hLU (cores_subset_parts L H).1 hRV
      (cores_subset_parts L H).2 hχC
      (hJK _ (MultiplicityPositive.stripCoordinate_mem_Icc hz))]
  obtain ⟨hholL, hsmR, heqR⟩ := isHolomorphicDisk_parts_of_blockPath hU hV hUV hhol' heq
    (fun z => (hpt z).1) fun z => (hpt z).2
  have hzt : ‖(zt : ℂ)‖ = 1 := by simp [zt]
  refine ⟨uL zt, uR zt, uL, uR,
    ⟨⟨(hlo zt hzt (by simp [zt])).1, (hup zt hzt (by simp [zt])).1⟩,
      (hlo zt hzt (by simp [zt])).2, (hup zt hzt (by simp [zt])).2⟩,
    ⟨(hW.2.1 zt rfl).symm.trans (heq zt), heq⟩,
    ⟨fun z hz => ?_, fun z hz => ?_, fun z h₁ h₂ => (hlo z h₁ h₂).1,
      fun z h₁ h₂ => (hup z h₁ h₂).1⟩,
    ⟨fun z hz => ?_, fun z hz => ?_, fun z h₁ h₂ => (hlo z h₁ h₂).2,
      fun z h₁ h₂ => (hup z h₁ h₂).2⟩, (hpt zt).1, (hpt zt).2, hpt, hholL, hsmR, heqR⟩
  · rwa [show z = zb from Subtype.ext hz]
  · rw [show z = zt from Subtype.ext hz]
  · rwa [show z = zb from Subtype.ext hz]
  · rw [show z = zt from Subtype.ext hz]

/-- [SWITCH-DISCS] **Discs of a family and the upper circles at split paths with small switches.**
Those that vanish at marks outside the places split, with index at least one. -/
theorem exists_switch_lowerDiscs (i : Fin 2) {U V : Set (GluedSurface L H)} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V) (hLU : leftCore L H ⊆ U) (hRV : rightCore L H ⊆ V)
    {c : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
    (hc : IsDiagramFamily (gluedBased L H) c)
    (hcu : CurveFamily.Crosses c (gluedBased L H).upper)
    (hcap : IsDiagramFamily (cappedBased L H i) (cappedSelect c i))
    (hcapu : CurveFamily.Crosses (cappedSelect c i) (cappedBased L H i).upper)
    (hlc : IsDiagramFamily (leftBased L H i) (leftSelect c i))
    (hlu : CurveFamily.Crosses (leftSelect c i) (leftBased L H i).upper)
    (_hadm : (withCircles hc (isDiagramFamily_upper (gluedBased L H)) hcu).IsAdmissible)
    (hadmR : (withCircles hcap (isDiagramFamily_upper (cappedBased L H i)) hcapu).IsAdmissible)
    (hadmL : (withCircles hlc (isDiagramFamily_upper (leftBased L H i)) hlu).IsAdmissible)
    {m : ℕ} {w : Fin m → GluedSurface L H} (hbase : gluedBasepoint L H ∈ range w)
    (hwout : ∀ o, w o ∉ U ∪ V ∧ w o ∉ circleSet c ∪ circleSet (gluedBased L H).upper)
    (hmeet : ∀ p ∉ V ∪ U, ∀ᶠ q in 𝓝 p, q ∉ circleSet c ∪ circleSet (gluedBased L H).upper →
      ∃ o, q ∈ connectedComponentIn (circleSet c ∪ circleSet (gluedBased L H).upper)ᶜ (w o))
    (hmeetL : ∀ p ∉ interior (leftCore L H) ∪ V, ∀ᶠ q in 𝓝 p,
      q ∉ circleSet (leftSelect c i) ∪ circleSet (leftUpper L H) →
      ∃ o, q ∈ connectedComponentIn
        (circleSet (leftSelect c i) ∪ circleSet (leftUpper L H))ᶜ (w o))
    (hn : H.genus + L.genus = (gluedBased L H).d)
    (hleft : ∀ (g g' : SymmetricProductSpace (gluedBased L H).Surface L.genus)
      (φ : WhitneyClass (torus (range ∘ leftSelect c i)) (torus (range ∘ leftUpper L H)) g g'),
      g ∈ torus (range ∘ leftSelect c i) ∩ torus (range ∘ leftUpper L H) →
      g' ∈ torus (range ∘ leftSelect c i) ∩ torus (range ∘ leftUpper L H) →
      IsWFree (range ∘ leftSelect c i) (range ∘ leftUpper L H) w φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
        (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
        (torus (range ∘ leftSelect c i)) (torus (range ∘ leftUpper L H)) g g' φ,
        (∃ z z', u z ≠ u z') →
        ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ leftSelect c i) (range ∘ leftUpper L H) φ ν)
    {M : Set (GluedSurface L H)} (hM : M.Finite)
    (hMoff : Disjoint M (circleSet c ∪ circleSet (gluedBased L H).upper))
    (D : AnalyticData (withCircles hcap (isDiagramFamily_upper (cappedBased L H i)) hcapu))
    (_hDM : D.marked = M) :
    ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
    ∀ J : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus),
      J ∈ N → (∀ r ∈ Icc (0 : ℝ) 1, ∀ z, (∃ a ∈ points z, a ∉ rightCore L H) →
        ∀ v : Fin H.genus → ℂ, J r z v = Complex.I • v) → D.IsPath J →
      IsFreeRegular (withCircles hcap (isDiagramFamily_upper (cappedBased L H i)) hcapu) J →
    ∃ Vs, IsOpen Vs ∧ switchSet L H M ⊆ Vs ∧
    ∀ χ : SymmetricProductSpace (gluedBased L H).Surface L.genus → ℝ,
      ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      (∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → χ x = 0) → (∀ x ∉ Vs, χ x = 1) →
    let e : OpenPartialHomeomorph (GluedSurface L H) (GluedSurface L H) :=
      OpenPartialHomeomorph.ofSet V hV
    let P : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d) :=
      blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) χ J
    ∀ (gR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (gL : SymmetricProductSpace (gluedBased L H).Surface L.genus)
      (g g' : (withCircles hc (isDiagramFamily_upper (gluedBased L H)) hcu).Generator)
      (φ : WhitneyClass (torus (range ∘ c)) (torus (range ∘ (gluedBased L H).upper)) g.1 g'.1),
      gR ∈ torus (range ∘ cappedSelect c i) ∩ torus (range ∘ (cappedBased L H i).upper) →
      gL ∈ torus (range ∘ leftSelect c i) ∩ torus (range ∘ leftUpper L H) →
      (∀ r ∈ points gR, r ∈ V) → (∀ r ∈ points gL, r ∈ U) →
      g.1 = castTuple hn (gluePair e (gR, gL)) →
      IsWFree (range ∘ c) (range ∘ (gluedBased L H).upper) w φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) P
        (torus (range ∘ c)) (torus (range ∘ (gluedBased L H).upper))
        g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
      ∃ (g'R : SymmetricProductSpace (gluedBased L H).Surface H.genus)
        (g'L : SymmetricProductSpace (gluedBased L H).Surface L.genus)
        (φL : WhitneyClass (torus (range ∘ leftSelect c i)) (torus (range ∘ leftUpper L H))
          gL g'L) (ν μ : ℤ),
        g'R ∈ torus (range ∘ cappedSelect c i) ∩ torus (range ∘ (cappedBased L H i).upper) ∧
        g'L ∈ torus (range ∘ leftSelect c i) ∩ torus (range ∘ leftUpper L H) ∧
        (∀ r ∈ points g'R, r ∈ V) ∧ (∀ r ∈ points g'L, r ∈ U) ∧
        g'.1 = castTuple hn (gluePair e (g'R, g'L)) ∧
        (∃ uL, uL ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
          (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
          (torus (range ∘ leftSelect c i)) (torus (range ∘ leftUpper L H)) gL g'L φL) ∧
        IsMaslovIndex (range ∘ c) (range ∘ (gluedBased L H).upper) φ μ ∧
        IsMaslovIndex (range ∘ leftSelect c i) (range ∘ leftUpper L H) φL ν ∧
        ν ≤ μ ∧ 1 ≤ μ ∧
        ∀ q : GluedSurface L H, q ∉ V ∨ q ∈ range w →
          q ∉ circleSet c ∪ circleSet (gluedBased L H).upper → ∀ k,
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ c)
            (range ∘ (gluedBased L H).upper) q φ k →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ leftSelect c i)
            (range ∘ leftUpper L H) q φL k := by
  set DL := withCircles hlc (isDiagramFamily_upper (leftBased L H i)) hlu
  refine ⟨univ, Filter.univ_mem, fun J _ hJK hJp hreg => ?_⟩
  have hlowsub : circleSet (leftSelect c i) ⊆ circleSet c :=
    iUnion_subset fun k => subset_iUnion (fun q => range (c q)) _
  have hupsub : circleSet (leftUpper L H) ⊆ circleSet (gluedBased L H).upper :=
    iUnion_subset fun a p hp =>
      mem_iUnion.2 ⟨_, (congrArg range (upper_pieceUpper L H (Sum.inl a)).symm).subset hp⟩
  -- the closed set of the left discs
  set O : Set (GluedSurface L H) := V ∪ ({p | ∀ᶠ q in 𝓝 p,
    q ∉ circleSet (leftSelect c i) ∪ circleSet (leftUpper L H) →
    ∃ o, q ∈ connectedComponentIn
      (circleSet (leftSelect c i) ∪ circleSet (leftUpper L H))ᶜ (w o)} ∩
    (circleSet (leftUpper L H))ᶜ) with hO
  have hOopen : IsOpen O := hV.union (isOpen_setOfPred_eventually_nhds.inter
    (isClosed_iUnion_of_finite fun k => (DL.isClosed_circles k).2).isOpen_compl)
  have hOmem : ∀ p ∉ interior (leftCore L H), p ∈ O := fun p hp => by
    by_cases hpV : p ∈ V
    · exact .inl hpV
    · exact .inr ⟨hmeetL p fun h => h.elim hp hpV, fun h => hp (leftUpper_subset_interior h)⟩
  have hQT : ∀ g : DL.Generator, g.1 ∉ switchSet L H M := by
    intro g hg
    obtain ⟨f, hf, hfg⟩ := g.2.2
    have hfu : ∀ k, f k ∈ range (leftUpper L H k) := hf
    rcases hg with ⟨a, ha, hcase⟩ | hnd
    · obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hfg.symm ▸ ha)
      rcases hcase with haM | haC
      exacts [disjoint_left.1 hMoff haM (.inr (hupsub (mem_iUnion.2 ⟨k, hfu k⟩))),
        haC (leftUpper_subset_interior (mem_iUnion.2 ⟨k, hfu k⟩))]
    · refine hnd ((congrArg points hfg) ▸ nodup_points_mk_iff.2 fun a b hab => ?_)
      exact by_contra fun hne => disjoint_left.1 (DL.upper_disjoint hne) (hfu a) (hab ▸ hfu b)
  have hMl : M ⊆ offCurves (range ∘ DL.lower) (range ∘ DL.upper) := fun p hp h =>
    disjoint_left.1 hMoff hp (h.imp (fun h => hlowsub h) fun h => hupsub h)
  obtain ⟨Vs, hVs, hQVs, hswitch⟩ := exists_isOpen_forall_eq_of_switched
    (nonempty_analyticData DL).some hadmL
    ((isOpen_and_isClosed_setOf_points_subset (d := L.genus) Oᶜ).2 hOopen.isClosed_compl)
    (isClosed_switchSet hM) hQT hM hMl
    (fun q ⟨hqC, hqQ⟩ => hqQ.symm.imp id fun ⟨p, hp, hcase⟩ =>
      hcase.elim (fun h => ⟨p, h, hp⟩) fun h => absurd (hOmem p h) (hqC p hp))
    D hadmR hJp fun _ _ _ hψ _ hu hne =>
      exists_one_le_index_of_isFreeRegular D hJp hreg hψ hu hne
  refine ⟨Vs, hVs, hQVs, ?_⟩
  intro χ hχ hχI hχC hχ1 e P gR gL g g' φ hgR hgL hgRV hgLU hg h0 u hu hne
  obtain ⟨g, hgT⟩ := g
  obtain ⟨g', hg'T⟩ := g'
  obtain rfl : g = Stab.appendTuple (gL, gR) := hg.trans (castTuple_gluePair_ofSet hV hn gR gL)
  have hfA : IsCurveFamily c := (withCircles hc (isDiagramFamily_upper (gluedBased L H)) hcu).isCurveFamily_lower
  have hfB : IsCurveFamily (gluedBased L H).upper := (withCircles hc (isDiagramFamily_upper (gluedBased L H)) hcu).isCurveFamily_upper
  obtain ⟨g'L, g'R, uL, uR, ⟨hg'L, hg'R⟩, ⟨hye, heq⟩, hWL, hWR, hg'LU, hg'RV, hpt, hholL, hsmR,
    heqR⟩ := exists_parts (χ := χ) (J := J) i hU hV hUV hLU hRV hfA hfB hχC hJK hmeet hgR hgRV
      hgLU hg'T.2 h0 hu
  subst hye
  obtain ⟨-, hW, rfl, -⟩ := hu
  obtain ⟨o₀, ho₀⟩ := hbase
  have hRA := (withCircles hcap (isDiagramFamily_upper (cappedBased L H i)) hcapu).isCurveFamily_lower
  have hRB := (withCircles hcap (isDiagramFamily_upper (cappedBased L H i)) hcapu).isCurveFamily_upper
  have hwq : ∀ o, w o ∉ circleSet (leftSelect c i) ∪ circleSet (leftUpper L H) := fun o h =>
    (hwout o).2 (h.imp (fun h => hlowsub h) fun h => hupsub h)
  have hfreeLw := isWFree_of_notMem (D := DL) (w := w) hwq hWL fun o z h =>
    (hwout o).1 (.inl ((hpt z).1 _ h))
  have hfreeL := isWFree_of_notMem (D := DL) (w := DL.w) DL.w_notMem hWL fun _ z h =>
    (hwout o₀).1 (ho₀.symm ▸ .inl ((hpt z).1 _ h))
  have hfreeR := isWFree_of_notMem
    (D := withCircles hcap (isDiagramFamily_upper (cappedBased L H i)) hcapu)
    (BasedDiagram.w_notMem _) hWR fun _ z h =>
    (hwout o₀).1 (ho₀.symm ▸ .inr ((hpt z).2 _ h))
  have huL : uL ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
      (complexStructurePath (SymmetricProductSpace (GluedSurface L H) L.genus))
      (torus (range ∘ leftSelect c i)) (torus (range ∘ leftUpper L H)) gL g'L
      (Quot.mk _ ⟨uL, hWL⟩) :=
    ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, hWL, rfl, hholL⟩
  -- the left disc avoids the open set
  have hLO : ∀ z, ∀ p ∈ points (uL z), p ∉ O := by
    rintro z p hp (hpV | hpO)
    · exact disjoint_left.1 hUV ((hpt z).1 p hp) hpV
    refine notMem_points_of_standard ?_ huL
      (isOpen_setOfPred_eventually_nhds.inter
        (isClosed_iUnion_of_finite fun k => (DL.isClosed_circles k).2).isOpen_compl)
      (fun _ _ _ _ _ => rfl) ?_ hpO (fun hpy => ?_) z hp
    · simp only [Function.comp_apply, iUnion_union_distrib, compl_union]
      exact (dense_compl_iUnion_range DL.isCurveFamily_lower).inter_of_isOpen_right
        (dense_compl_iUnion_range DL.isCurveFamily_upper)
        (isClosed_iUnion_of_finite fun k => (DL.isClosed_circles k).2).isOpen_compl
    · intro q hqO hqa hqb
      have hq : q ∉ circleSet (leftSelect c i) ∪ circleSet (leftUpper L H) := fun h =>
        h.elim (fun h => (mem_iUnion.1 h).elim hqa) fun h => (mem_iUnion.1 h).elim hqb
      obtain ⟨o, ho⟩ := hqO.1.self_of_nhds hq
      refine CLS.hasClassMultiplicity_of_mem_connectedComponentIn
        (fun k => (DL.isClosed_circles k).1) (fun k => (DL.isClosed_circles k).2) ?_ ?_
        ((hfreeLw o 0).2 rfl)
      · simpa only [circleSet, Function.comp_apply, iUnion_union_distrib] using hwq o
      · simpa only [circleSet, Function.comp_apply, iUnion_union_distrib] using ho
    · obtain ⟨r, hr, he⟩ := hg'L.2
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (he.symm ▸ hpy)
      exact hpO.2 (mem_iUnion.2 ⟨k, hr k⟩)
  -- the indices
  obtain ⟨νL, hνL, hνLu⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex DL.isCurveFamily_lower
    DL.isCurveFamily_upper hlu (Quot.mk _ ⟨uL, hWL⟩ :
      WhitneyClass (torus (range ∘ leftSelect c i)) (torus (range ∘ leftUpper L H)) gL g'L)
  obtain ⟨νR, hνR, hνRu⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hRA
    hRB hcapu (Quot.mk _ ⟨uR, hWR⟩ :
      WhitneyClass (torus (range ∘ cappedSelect c i)) (torus (range ∘ (cappedBased L H i).upper))
        gR g'R)
  have hμ := isMaslovIndex_appendTuple hU hV hUV DL.isCurveFamily_lower DL.isCurveFamily_upper hlu
    hRA hRB hcapu
    ((finSumFinEquiv (m := L.genus) (n := H.genus)).symm.trans (pieceLower L H i))
    ((finSumFinEquiv (m := L.genus) (n := H.genus)).symm.trans (pieceUpper L H))
    (fun k => congrArg range (select_append c i k)) (fun k => congrArg range (upper_append i k))
    heq (fun z => (hpt z).1) (fun z => (hpt z).2) hWL hWR hW hνL hνR
  have hR : (∀ z, uR z = gR) ∧ νR = 0 ∨ 1 ≤ νR := by
    refine (le_or_gt 1 νR).symm.imp (fun hlt => ?_) id
    have hall : ∀ z, uR z = gR := hswitch χ hχ hχI hχ1 ⟨gL, hgL⟩ ⟨g'L, hg'L⟩ _ uL hfreeL huL hLO
      ⟨gR, hgR⟩ ⟨g'R, hg'R⟩ _ uR ⟨hWR, rfl⟩ hfreeR ⟨fun z _ => hχI _, hsmR, heqR⟩ fun k hk => by
        have := hνRu k hk
        omega
    refine ⟨hall, by_contra fun h0' => ?_⟩
    obtain ⟨z, z', hzz⟩ := GLUA.exists_ne_of_isMaslovIndex hRA
      hRB hcapu hgR hνR h0' hWR rfl
    exact hzz ((hall z).trans (hall z').symm)
  have hL : (∀ z z', uL z = uL z') ∧ νL = 0 ∨ 1 ≤ νL := by
    by_cases hac : ∃ z z', uL z ≠ uL z'
    · obtain ⟨ν, hν1, hν⟩ := hleft gL g'L _ hgL hg'L hfreeLw uL huL hac
      exact .inr (hνLu ν hν ▸ hν1)
    · push Not at hac
      refine .inl ⟨hac, by_contra fun h0' => ?_⟩
      obtain ⟨z, z', hzz⟩ := GLUA.exists_ne_of_isMaslovIndex DL.isCurveFamily_lower
        DL.isCurveFamily_upper hlu hgL hνL h0' hWL rfl
      exact hzz (hac z z')
  refine ⟨g'R, g'L, Quot.mk _ ⟨uL, hWL⟩, νL, νL + νR, hg'R, hg'L, hg'RV, hg'LU,
    (castTuple_gluePair_ofSet hV hn g'R g'L).symm, ⟨uL, huL⟩, hμ, hνL, ?_, ?_, ?_⟩
  · rcases hR with ⟨-, h⟩ | h <;> omega
  · rcases hR with ⟨hRc, hR0⟩ | hR1
    · rcases hL with ⟨hLc, -⟩ | hL1
      · obtain ⟨z, z', hz⟩ := hne
        exact absurd ((heq z).trans ((congrArg₂ (fun p q => Stab.appendTuple (p, q)) (hLc z z')
          ((hRc z).trans (hRc z').symm)).trans (heq z').symm)) hz
      · omega
    · rcases hL with ⟨-, h⟩ | h <;> omega
  -- the multiplicities
  intro q hq hqc k hk
  have hqR : ∀ z, q ∉ points (uR z) := fun z h => hq.elim (fun hq => hq ((hpt z).2 q h)) fun hw =>
    hw.elim fun o ho => (hwout o).1 (ho.symm ▸ .inr ((hpt z).2 q h))
  have hqa : ∀ l, q ∉ range (leftSelect c i l) := fun l h =>
    hqc (.inl (hlowsub (mem_iUnion.2 ⟨l, h⟩)))
  have hqb : ∀ l, q ∉ range (leftUpper L H l) := fun l h =>
    hqc (.inr (hupsub (mem_iUnion.2 ⟨l, h⟩)))
  have hqbd : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → q ∉ points (uL z) := fun z hz h => by
    rcases le_total 0 (z : ℂ).re with hre | hre
    · obtain ⟨f, hf, hfz⟩ := hWL.2.2.1 z hz hre
      obtain ⟨l, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hfz.symm ▸ h)
      exact hqa l (hf l)
    · obtain ⟨f, hf, hfz⟩ := hWL.2.2.2 z hz hre
      obtain ⟨l, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hfz.symm ▸ h)
      exact hqb l (hf l)
  obtain ⟨k', hk'⟩ := CLS.exists_hasClassMultiplicity hqa hqb (Quot.mk _ ⟨uL, hWL⟩ :
    WhitneyClass (torus (range ∘ leftSelect c i)) (torus (range ∘ leftUpper L H)) gL g'L)
  have hwind := hasWindingAt_appendTuple_of_avoided (S := (gluedBased L H).Surface) heq hqbd hqR
    ((CLS.hasClassMultiplicity_iff_hasWindingAt hqa hqb hWL).1 hk')
  have e' : k = k' := ((CLS.hasClassMultiplicity_iff_hasWindingAt (S := (gluedBased L H).Surface)
    (fun j h => hqc (.inl (mem_iUnion.2 ⟨j, h⟩))) (fun j h => hqc (.inr (mem_iUnion.2 ⟨j, h⟩)))
    hW).1 hk).unique hwind
  exact e' ▸ hk'

end FloerTheory.BorderedUniqueness.Lower

end
