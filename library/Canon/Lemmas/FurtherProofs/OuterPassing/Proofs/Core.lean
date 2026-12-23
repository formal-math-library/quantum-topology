/-
Maps of pieces in a disc pass trace maps that redraw alike outside it.
-/
import Canon.Lemmas.FloerLinks.Sweep.Components
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingResolution
import Canon.Lemmas.FurtherProofs.OuterPassing.Exchange
import Canon.Lemmas.FurtherProofs.OuterPassing.Proofs.Colours

/-!
# Pieces pass trace maps

Two pairs of diagrams agree outside a disc, and the diagrams of either side are one tangle in it.
Trace maps go from the one pair to the other along homeomorphisms that keep the free arcs in the
disc and are alike outside it, shift the crossings inside and renumber those outside alike.  Then
chain maps made of the same pieces in the disc commute with them: the traces carry each choice
outside to one choice with the same sign, and a piece passes the two traces.

## Main definitions

* `FloerLinks.OuterPassing.IsRedrawn`: diagrams redrawn alike outside a disc.

## Main results

* `FloerLinks.OuterPassing.IsRedrawn.toFun_compose`: **the maps commute**.
-/

noncomputable section

open Set GlFoam GlFoam.FoamBetween FoamCat FloerLinks.TraceMatching FloerLinks.Locality

namespace FloerLinks.OuterPassing

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Two pairs of diagrams that agree outside a disc and are one tangle in it on either side, with
isotopies that follow homeomorphisms keeping the free arcs in the disc and alike outside it, and
renumberings of the crossings that shift those inside and renumber those outside alike. -/
structure IsRedrawn (U : Set (ℝ × ℝ)) (m m₁ : ℕ) (g g' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    {D D' D₁ D₁' : DrawnDiagram}
    (ω ω' : PlaneIsotopy) (σ : Fin D.numCrossings ≃ Fin D₁.numCrossings)
    (σ' : Fin D'.numCrossings ≃ Fin D₁'.numCrossings) : Prop where
  /-- The crossings of the four diagrams are apart. -/
  apart : ∀ E ∈ [D, D', D₁, D₁'], CrossingsApart E
  /-- The first pair agrees outside. -/
  agree : AgreeOutside D D' U m
  /-- The second pair agrees outside. -/
  agree₁ : AgreeOutside D₁ D₁' U m₁
  /-- The lower diagrams are one tangle inside. -/
  inside : SameInside D D₁ U m m₁
  /-- The upper diagrams are one tangle inside. -/
  inside' : SameInside D' D₁' U m m₁
  /-- The first isotopy follows the homeomorphism. -/
  passes : Passes U g ω D D₁
  /-- The second isotopy follows the second one. -/
  passes' : Passes U g' ω' D' D₁'
  /-- A free point off the disc afterwards comes from one off it that both move alike. -/
  cover : ∀ y ∈ freeSupport D₁, y ∉ U → ∃ z ∈ freeSupport D, z ∉ U ∧ g' z = g z ∧
    JoinedIn (freeSupport D₁) (g z) y ∧ JoinedIn (freeSupport D₁') (g z) y
  /-- The first renumbering shifts the crossings inside. -/
  shift : ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) → (σ c : ℕ) + m = c + m₁
  /-- The second renumbering shifts the crossings inside. -/
  shift' : ∀ c : Fin D'.numCrossings, m ≤ (c : ℕ) → (σ' c : ℕ) + m = c + m₁
  /-- The crossings outside are renumbered alike. -/
  alike : ∀ (c : Fin D.numCrossings) (c' : Fin D'.numCrossings), (c : ℕ) = c' → (c : ℕ) < m →
    (σ c : ℕ) = σ' c'

section States

variable {D D₁ : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m₁ : ℕ}
  {σ : Fin D.numCrossings ≃ Fin D₁.numCrossings} {r : D.State} {r₁ : D₁.State}

/-- A state read through a renumbering. -/
theorem exists_state (hu : D.IsUncoloured) (hu₁ : D₁.IsUncoloured)
    (σ : Fin D.numCrossings ≃ Fin D₁.numCrossings) (r : D.State) :
    ∃ r₁ : D₁.State, ∀ c, (r c : ℕ) = r₁ (σ c) := by
  refine ⟨fun d => ⟨r (σ.symm d), ?_⟩, fun c =>
    congrArg (fun e => (r e : ℕ)) (σ.symm_apply_apply c).symm⟩
  have := (r (σ.symm d)).2
  simp only [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hu _, hu₁ _] at this ⊢
  exact this

/-- A renumbering that shifts the crossings inside keeps those outside outside. -/
theorem renumbering_lt_of_shift (hs : SameInside D D₁ U m m₁)
    (hσ : ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) → (σ c : ℕ) + m = c + m₁)
    {c : Fin D.numCrossings} (hc : (c : ℕ) < m) : (σ c : ℕ) < m₁ := by
  by_contra! h
  obtain ⟨d, hd⟩ : ∃ d : Fin D.numCrossings, (d : ℕ) + m₁ = σ c + m := by
    have := hs.2.1
    have := (σ c).2
    exact ⟨⟨σ c + m - m₁, by omega⟩, by simp only; omega⟩
  have := hσ d (by omega)
  obtain rfl : d = c := σ.injective (Fin.ext (by omega))
  omega

/-- The choices inside are shifted with the crossings. -/
theorem innerState_eq (hs : SameInside D D₁ U m m₁)
    (hσ : ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) → (σ c : ℕ) + m = c + m₁)
    (hr : ∀ c, (r c : ℕ) = r₁ (σ c)) : innerState D m r = innerState D₁ m₁ r₁ := by
  funext i
  have := hs.2.1
  unfold innerState
  by_cases h : m + i < D.numCrossings
  · have h₁ : m₁ + i < D₁.numCrossings := by omega
    have e := hσ ⟨m + i, h⟩ (Nat.le_add_right m i)
    rw [dif_pos h, dif_pos h₁, hr, show σ ⟨m + i, h⟩ = ⟨m₁ + i, h₁⟩ from
      Fin.ext (by simp only at e ⊢; omega)]
  · rw [dif_neg h, dif_neg (by omega)]

/-- An inversion of a renumbering that shifts the crossings inside is outside. -/
theorem lt_of_inversion (hs : SameInside D D₁ U m m₁)
    (hσ : ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) → (σ c : ℕ) + m = c + m₁)
    {a b : Fin D.numCrossings} (hab : a < b) (h : σ b < σ a) : (b : ℕ) < m := by
  by_contra! hb
  have hb' := hσ b hb
  have : (a : ℕ) < b := hab
  have : (σ b : ℕ) < σ a := h
  by_cases ha : m ≤ (a : ℕ)
  · have := hσ a ha
    omega
  · have := renumbering_lt_of_shift hs hσ (not_le.1 ha)
    omega

end States

/-- Pieces that pass two maps one by one pass their combinations. -/
theorem comp_sum_of_pieces {R A B C E : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup E] [Module R A] [Module R B] [Module R C] [Module R E]
    {ι : Type*} [Fintype ι] (s : ℤ) (a : ι → R) (u : A →ₗ[R] C) (u' : B →ₗ[R] E)
    (w : ι → A →ₗ[R] B) (v : ι → C →ₗ[R] E) (h : ∀ k, u'.comp (w k) = (v k).comp u) :
    (s • u').comp (∑ k, a k • w k) = (∑ k, a k • v k).comp (s • u) := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
    map_sum, map_smul, map_zsmul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← LinearMap.comp_apply (f := u'), h k, LinearMap.comp_apply]
  exact smul_comm _ _ _

namespace IsRedrawn

variable {N : ℕ} {D D' D₁ D₁' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m₁ : ℕ}
  {g g' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {ω ω' : PlaneIsotopy}
  {σ : Fin D.numCrossings ≃ Fin D₁.numCrossings} {σ' : Fin D'.numCrossings ≃ Fin D₁'.numCrossings}
  {F : GradedChainMap N D D₁ 0} {F' : GradedChainMap N D' D₁' 0}
  {r : D.State} {r' : D'.State} {r₁ : D₁.State} {r₁' : D₁'.State}

/-- **Agreeing choices outside** are those that agree after the renumberings. -/
theorem sameOuter_iff (h : IsRedrawn U m m₁ g g' ω ω' σ σ') (hr : ∀ c, (r c : ℕ) = r₁ (σ c))
    (hr' : ∀ c, (r' c : ℕ) = r₁' (σ' c)) :
    SameOuter D D' m r r' ↔ SameOuter D₁ D₁' m₁ r₁ r₁' := by
  obtain ⟨-, -, -, -, -, hfit, hfit', -, -⟩ := h.agree
  obtain ⟨-, -, -, -, -, hfit₁, hfit₁', -, -⟩ := h.agree₁
  constructor
  · intro hs d d' e hd
    obtain ⟨c, rfl⟩ := σ.surjective d
    have hc : (c : ℕ) < m := by
      by_contra! hc
      have := h.shift c hc
      omega
    obtain ⟨c', hc'⟩ : ∃ c' : Fin D'.numCrossings, (c : ℕ) = c' :=
      ⟨⟨c, hc.trans_le hfit'.1⟩, rfl⟩
    rw [← hr, show d' = σ' c' from Fin.ext (e.symm.trans (h.alike c c' hc' hc)), ← hr']
    exact hs c c' hc' hc
  · intro hs c c' e hc
    rw [hr, hr']
    exact hs _ _ (h.alike c c' e hc) (renumbering_lt_of_shift h.inside h.shift hc)

/-- **The signs of the renumberings agree** on choices that agree outside. -/
theorem renumberSign_eq (h : IsRedrawn U m m₁ g g' ω ω' σ σ') (hs : SameOuter D D' m r r') :
    renumberSign σ r = renumberSign σ' r' := by
  classical
  obtain ⟨-, -, -, -, -, hfit, hfit', -, -⟩ := h.agree
  unfold renumberSign
  congr 2
  refine Finset.sum_bij
    (fun x hx => (⟨x.1, ?_⟩, ⟨x.2, ?_⟩)) (fun x hx => ?_) (fun x hx y hy e => ?_)
    (fun y hy => ?_) fun x hx => ?_
  · obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.1 hx
    exact (Fin.lt_def.1 h₁).trans ((lt_of_inversion h.inside h.shift h₁ h₂).trans_le hfit'.1)
  · obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.1 hx
    exact (lt_of_inversion h.inside h.shift h₁ h₂).trans_le hfit'.1
  · obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.1 hx
    have hb := lt_of_inversion h.inside h.shift h₁ h₂
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁, Fin.lt_def.2 ?_⟩
    rw [← h.alike x.1 ⟨x.1, _⟩ rfl ((Fin.lt_def.1 h₁).trans hb), ← h.alike x.2 ⟨x.2, _⟩ rfl hb]
    exact h₂
  · simp only [Prod.mk.injEq, Fin.mk.injEq] at e
    exact Prod.ext (Fin.ext e.1) (Fin.ext e.2)
  · obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.1 hy
    have hb := lt_of_inversion h.inside' h.shift' h₁ h₂
    have ha := (Fin.lt_def.1 h₁).trans hb
    let a : Fin D.numCrossings := ⟨y.1, ha.trans_le hfit.1⟩
    let b : Fin D.numCrossings := ⟨y.2, hb.trans_le hfit.1⟩
    refine ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁, Fin.lt_def.2 ?_⟩, rfl⟩
    rw [h.alike a y.1 rfl ha, h.alike b y.2 rfl hb]
    exact h₂
  · obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.1 hx
    have hb := lt_of_inversion h.inside h.shift h₁ h₂
    rw [hs x.1 ⟨x.1, _⟩ rfl ((Fin.lt_def.1 h₁).trans hb), hs x.2 ⟨x.2, _⟩ rfl hb]

variable {T : FoamBetween (D.resolution r) (D₁.resolution r₁)}
  {T' : FoamBetween (D'.resolution r') (D₁'.resolution r₁')}

/-- A vertex in the disc is fixed. -/
theorem apply_vertex_of_mem {D D₁ : DrawnDiagram} {ω : PlaneIsotopy}
    {σ : Fin D.numCrossings ≃ Fin D₁.numCrossings} {F : GradedChainMap N D D₁ 0} {r : D.State}
    {r₁ : D₁.State} {T : FoamBetween (D.resolution r) (D₁.resolution r₁)}
    (hF : IsTraceMap ω σ F) (hD : CrossingsApart D) (hU : Convex ℝ U)
    (hint : (interior U).Nonempty) (hfit : FitsDisc D U m) (hs : SameInside D D₁ U m m₁)
    (hσ : ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) → (σ c : ℕ) + m = c + m₁)
    (hr : ∀ c, (r c : ℕ) = r₁ (σ c)) (hT : IsTraceFoam ω T) {p : ℝ × ℝ}
    (hp : (D.resolution r).IsVertex p) (hpU : p ∈ U) : ω.toFun 1 p = p := by
  obtain ⟨c, hc, hpc⟩ := exists_node_of_isVertex hF.uncoloured hp
  obtain ⟨k, hk, hk₄, rfl⟩ : ∃ k : Fin 8, (k = 4 ∨ k = 7) ∧ 4 ≤ k ∧ p = D.node c k :=
    hpc.elim (fun e => ⟨4, .inl rfl, le_rfl, e⟩) fun e => ⟨7, .inr rfl, by decide, e⟩
  have hcm : m ≤ (c : ℕ) := by
    by_contra hlt
    exact notMem_of_mem_interior hU hint (hfit.2.2.1 c (not_le.1 hlt)) (node_mem_interior c hk₄)
      hpU
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hs.2.2 c (σ c) hcm (hσ c hcm).symm
  rw [apply_node hF hT hD hc ((hr c).symm.trans hc) hk, (node_congr e₁ e₂ e₃ e₄).1]

/-- **The piece passes the two traces** on states that correspond. -/
theorem isPassage (h : IsRedrawn U m m₁ g g' ω ω' σ σ') (hF : IsTraceMap ω σ F)
    (hF' : IsTraceMap ω' σ' F') (hr : ∀ c, (r c : ℕ) = r₁ (σ c))
    (hr' : ∀ c, (r' c : ℕ) = r₁' (σ' c)) (hs : SameOuter D D' m r r') (hT : IsTraceFoam ω T)
    (hT' : IsTraceFoam ω' T') : IsPassage N U ω ω' T T' := by
  obtain ⟨hU, hUc, hint, hu, hu', hfit, hfit', -, hcross⟩ := id h.agree
  obtain ⟨-, -, -, hu₁, hu₁', hfit₁, hfit₁', -, hcross₁⟩ := id h.agree₁
  have hD := h.apart D (by simp)
  have hD' := h.apart D' (by simp)
  have hD₁ := h.apart D₁ (by simp)
  have hD₁' := h.apart D₁' (by simp)
  have hs₁ := (h.sameOuter_iff hr hr').1 hs
  have hin := congrFun (innerState_eq h.inside h.shift hr)
  have hin' := congrFun (innerState_eq h.inside' h.shift' hr')
  -- the ends of thick middles outside
  have out : ∀ p, (D.resolution r).IsVertex p → p ∉ U →
      ω.toFun 1 p ∉ U ∧ ω'.toFun 1 p = ω.toFun 1 p := by
    intro p hp hpU
    obtain ⟨c, hc, hpc⟩ := exists_node_of_isVertex hu hp
    obtain ⟨k, hk, hk₄, rfl⟩ : ∃ k : Fin 8, (k = 4 ∨ k = 7) ∧ 4 ≤ k ∧ p = D.node c k :=
      hpc.elim (fun e => ⟨4, .inl rfl, le_rfl, e⟩) fun e => ⟨7, .inr rfl, by decide, e⟩
    have hcm : (c : ℕ) < m := by
      by_contra hle
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hfit.2.2.2 c (not_lt.1 hle)
      exact hpU (convexHull_min (by rintro y (rfl | rfl | rfl | rfl) <;> assumption) hU.convex
        (D.node_mem_hull c k))
    obtain ⟨c', hc'⟩ : ∃ c' : Fin D'.numCrossings, (c : ℕ) = c' :=
      ⟨⟨c, hcm.trans_le hfit'.1⟩, rfl⟩
    have hlt := renumbering_lt_of_shift h.inside h.shift hcm
    obtain ⟨d₁, d₂, d₃, d₄⟩ := hcross c c' hc' hcm
    obtain ⟨e₁, e₂, e₃, e₄⟩ := hcross₁ (σ c) (σ' c') (h.alike c c' hc' hcm) hlt
    have hc₁ : (r' c' : ℕ) = 1 := (hs c c' hc' hcm).symm.trans hc
    rw [apply_node hF hT hD hc ((hr c).symm.trans hc) hk, (node_congr d₁ d₂ d₃ d₄).1,
      apply_node hF' hT' hD' hc₁ ((hr' c').symm.trans hc₁) hk, ← (node_congr e₁ e₂ e₃ e₄).1]
    exact ⟨notMem_of_mem_interior hU.convex hint (hfit₁.2.2.1 _ hlt) (node_mem_interior _ hk₄),
      rfl⟩
  exact
    { strict := hU
      closed := hUc.isClosed
      arcs := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        exact ⟨TangleMaps.isArcEnd_resolution hU hint hfit r,
          TangleMaps.isArcEnd_resolution hU hint hfit' r',
          TangleMaps.isArcEnd_resolution hU hint hfit₁ r₁,
          TangleMaps.isArcEnd_resolution hU hint hfit₁' r₁'⟩
      inner := innerSegments_resolution_congr hU.convex hint hu hu₁ h.inside hfit hfit₁ r r₁ hin
      innerTop := innerSegments_resolution_congr hU.convex hint hu' hu₁' h.inside' hfit' hfit₁'
        r' r₁' hin'
      outer := outerSegments_resolution_congr h.agree r r' hs
      outer' := outerSegments_resolution_congr h.agree₁ r₁ r₁' hs₁
      fillable := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        exact ⟨fun _ => (D.hasIntegralSplitting_resolution N r).isFillable,
          fun _ => (D'.hasIntegralSplitting_resolution N r').isFillable,
          fun _ => (D₁.hasIntegralSplitting_resolution N r₁).isFillable,
          fun _ => (D₁'.hasIntegralSplitting_resolution N r₁').isFillable⟩
      firstTrace := hT
      secondTrace := hT'
      colours := h.passes.sameInnerColours hF hD hD₁ hU.convex hint hfit hfit₁ h.inside hin hT
      colours' := h.passes'.sameInnerColours hF' hD' hD₁' hU.convex hint hfit' hfit₁' h.inside'
        hin' hT'
      coloursOuter := sameOuterColours_top h.passes h.passes' h.cover hF hF' hD hD' hD₁ hD₁' h.agree
        h.agree₁ hs hs₁ hT hT'
      fixed := fun _ => apply_vertex_of_mem hF hD hU.convex hint hfit h.inside h.shift hr hT
      fixed' := fun _ => apply_vertex_of_mem hF' hD' hU.convex hint hfit' h.inside' h.shift' hr'
        hT'
      off := fun p hp hpU => (out p hp hpU).1
      alike := fun p hp _ hpU => (out p hp hpU).2 }

/-- On corresponding choices that agree outside, realised pieces and a map made of them commute
with the traces. -/
theorem component_passage_of_pieces (h : IsRedrawn U m m₁ g g' ω ω' σ σ') (hF : IsTraceMap ω σ F)
    (hF' : IsTraceMap ω' σ' F') {d : ℤ} {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    {f₁ : GradedChainMap N D₁ D₁' d} (hf₁ : IsLocalMapWith U m₁ tf f₁)
    (hr : ∀ c, (r c : ℕ) = r₁ (σ c)) (hr' : ∀ c, (r' c : ℕ) = r₁' (σ' c))
    (hs : SameOuter D D' m r r')
    {W : Fin (tf (innerState D m r) (innerState D' m r')).length →
      FoamBetween (D.resolution r) (D'.resolution r')}
    (hW : ∀ k, LocalTerm.IsRealizedBy
      ((tf (innerState D m r) (innerState D' m r')).get k) U (W k)) :
    (F'.component r' r₁').comp
        (∑ k, ((tf (innerState D m r) (innerState D' m r')).get k).coeff •
          StateSpace.foamMap N ℤ (W k)) =
      (f₁.component r₁ r₁').comp (F.component r r₁) := by
  classical
  obtain ⟨T, hT, eF⟩ := hF.component_eq r r₁ hr
  obtain ⟨T', hT', eF'⟩ := hF'.component_eq r' r₁' hr'
  have h₁ := (hf₁ r₁ r₁').2 ((h.sameOuter_iff hr hr').1 hs)
  rw [← innerState_eq h.inside h.shift hr, ← innerState_eq h.inside' h.shift' hr'] at h₁
  obtain ⟨V, hV, ef₁⟩ := h₁
  have hk := fun k => foamMap_comp_passage (h.isPassage hF hF' hr hr' hs hT hT') (hW k) (hV k)
  rw [eF, eF', ef₁, h.renumberSign_eq hs]
  exact comp_sum_of_pieces (renumberSign σ' r') _ (StateSpace.foamMap N ℤ T)
      (StateSpace.foamMap N ℤ T') (fun k => StateSpace.foamMap N ℤ (W k))
      (fun k => StateSpace.foamMap N ℤ (V k)) hk

/-- On corresponding choices the components commute. -/
theorem component_passage (h : IsRedrawn U m m₁ g g' ω ω' σ σ') (hF : IsTraceMap ω σ F)
    (hF' : IsTraceMap ω' σ' F') {d : ℤ} {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    {f : GradedChainMap N D D' d} {f₁ : GradedChainMap N D₁ D₁' d}
    (hf : IsLocalMapWith U m tf f) (hf₁ : IsLocalMapWith U m₁ tf f₁)
    (hr : ∀ c, (r c : ℕ) = r₁ (σ c)) (hr' : ∀ c, (r' c : ℕ) = r₁' (σ' c)) :
    (F'.component r' r₁').comp (f.component r r') =
      (f₁.component r₁ r₁').comp (F.component r r₁) := by
  by_cases hs : SameOuter D D' m r r'
  swap
  · rw [(hf r r').1 hs, (hf₁ r₁ r₁').1 fun hs₁ => hs ((h.sameOuter_iff hr hr').2 hs₁),
      LinearMap.comp_zero, LinearMap.zero_comp]
  obtain ⟨W, hW, ef⟩ := (hf r r').2 hs
  rw [ef]
  exact h.component_passage_of_pieces hF hF' hf₁ hr hr' hs hW

/-- **The maps commute.**  Chain maps made of the same pieces in the disc pass the trace maps. -/
theorem toFun_compose (h : IsRedrawn U m m₁ g g' ω ω' σ σ') (hF : IsTraceMap ω σ F)
    (hF' : IsTraceMap ω' σ' F') {d : ℤ} {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    {f : GradedChainMap N D D' d} {f₁ : GradedChainMap N D₁ D₁' d}
    (hf : IsLocalMapWith U m tf f) (hf₁ : IsLocalMapWith U m₁ tf f₁) (i : ℤ) :
    (FoamKom.compose f F').toFun i = (FoamKom.compose F f₁).toFun i := by
  classical
  refine Sweep.component_ext (fun r r₁' => ?_) i
  rw [Sweep.component_of_comp f F' (FoamKom.compose f F') (fun _ => rfl),
    Sweep.component_of_comp F f₁ (FoamKom.compose F f₁) (fun _ => rfl)]
  obtain ⟨r₁, hr⟩ := exists_state hF.uncoloured hF.uncoloured' σ r
  obtain ⟨r', hr'⟩ := exists_state hF'.uncoloured' hF'.uncoloured σ'.symm r₁'
  replace hr' : ∀ c, (r' c : ℕ) = r₁' (σ' c) := fun c => by
    rw [hr' (σ' c), Equiv.symm_apply_apply]
  unfold Sweep.matrixComp
  rw [Finset.sum_eq_single r' (fun b _ hb => ?_) (by simp),
    Finset.sum_eq_single r₁ (fun b _ hb => ?_) (by simp)]
  · exact h.component_passage hF hF' hf hf₁ hr hr'
  · rw [hF.component_eq_zero r b ?_, LinearMap.comp_zero]
    by_contra! hc
    exact hb (funext fun d => by
      obtain ⟨c, rfl⟩ := σ.surjective d
      exact Fin.ext ((hc c).symm.trans (hr c)))
  · rw [hF'.component_eq_zero b r₁' ?_, LinearMap.zero_comp]
    by_contra! hc
    exact hb (funext fun c => Fin.ext ((hc c).trans (hr' c).symm))

/-- **The classes commute.** -/
theorem homMk_comp (h : IsRedrawn U m m₁ g g' ω ω' σ σ') (hF : IsTraceMap ω σ F)
    (hF' : IsTraceMap ω' σ' F') {d : ℤ} {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    {f : GradedChainMap N D D' d} {f₁ : GradedChainMap N D₁ D₁' d}
    (hf : IsLocalMapWith U m tf f) (hf₁ : IsLocalMapWith U m₁ tf f₁) :
    CategoryTheory.CategoryStruct.comp (FoamKom.homMk (X := (⟨D⟩ : FoamKom N)) (Y := ⟨D'⟩) f)
        (FoamKom.homMk (X := (⟨D'⟩ : FoamKom N)) (Y := ⟨D₁'⟩) F') =
      CategoryTheory.CategoryStruct.comp (FoamKom.homMk (X := (⟨D⟩ : FoamKom N)) (Y := ⟨D₁⟩) F)
        (FoamKom.homMk (X := (⟨D₁⟩ : FoamKom N)) (Y := ⟨D₁'⟩) f₁) :=
  FoamKom.homMk_eq_iff.2 (FoamKom.isHomotopic_of_eq (by rw [add_zero, zero_add])
    (h.toFun_compose hF hF' hf hf₁))

end IsRedrawn

end FloerLinks.OuterPassing

end
