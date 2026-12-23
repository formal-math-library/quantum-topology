/-
A birth, a carried pair and a death give homotopic composites.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Shell.Proofs.PairData
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.Proofs.Carried
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.TwinSweep
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.Proofs.PassageShape
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.SwitchedSide
import Canon.Lemmas.FurtherProofs.LasagnaBraid.CornerColours
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.CarriesDots

/-!
# A birth, a carried pair and a death

At a survivor in which the higher component has one colour and the lower another, the waiting
crossing passes the lower colour to the side of the higher component wherever the smoothed part
has an entry, while both composites carry the dot of the higher component.  So both have no entry
there, and twin moves and twin shape make them homotopic.

## Main results

* `KhovanovStudies.LasagnaBraid.exists_isSurvivor_component`: colours of the components.
* `KhovanovStudies.LasagnaBraid.componentEntries_sweep_eq_zero`: **the test at the survivor.**
* `KhovanovStudies.LasagnaBraid.isHomotopic_of_twinMoves`: **the composites are homotopic.**
* `KhovanovStudies.LasagnaBraid.isHomotopic_of_birthDeath`: the same for the data of the windows.
-/

noncomputable section

open GlFoam GlFoam.DrawnDiagram FoamCat FoamCat.DrawingCode Knot Set
open FloerLinks FloerLinks.Sweep FurtherProofs.LasagnaBraid
open scoped Manifold

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- At a survivor passages keep the pigment. -/
theorem pigments_eq_of_isSurvivor {D : DrawnDiagram} (hD : D.IsUncoloured) {α : Type*}
    {m : α → Fin D.numCrossings} {x : Coloured N D} (hx : IsSurvivor x) {p q : D.Piece}
    (h : Relation.EqvGen (IsPassage m) p q) : pigments x p = pigments x q := by
  induction h with
  | rel p q h =>
    cases h with
    | meet hp hq hpe hqe =>
      exact (isPieceColouring_pigments x).eq_of_meet (D.isThinning_pieceThickness x.1)
        (by rw [hp x.1]; omega) (by rw [hq x.1]; omega) hpe hqe
    | left hc => exact ends_of_weight hD x _ true (hx _)
    | right hc => exact ends_of_weight hD x _ false (hx _)
  | refl p => rfl
  | symm p q _ ih => exact ih.symm
  | trans p q r _ _ ih ih' => exact ih.trans ih'

/-- At a survivor the pieces of one component have one pigment. -/
theorem pigments_eq_of_places {a : SameLink.Drawing L} {x : Coloured N a.diagram}
    (hx : IsSurvivor x) {q q₀ : a.diagram.Piece} {i : Fin n} {s t : ℝ}
    (h : IsPiecePlace a (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) q (planeProj (L i s)))
    (h₀ : IsPiecePlace a (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) q₀
      (planeProj (L i t))) : pigments x q = pigments x q₀ :=
  pigments_eq_of_isSurvivor a.uncoloured hx (eqvGen_of_places
    (h.slide (not_isDouble_of_place h) (not_isDouble_of_place h₀) fun _ _ y => y.elim0) h₀)

/-- Every component has a plain segment on it. -/
theorem exists_plain_place (a : SameLink.Drawing L) {comp : Fin a.diagram.numEdges → Fin n}
    {u : Fin a.diagram.numEdges → ℝ → ℝ} (H : IsTracing a.diagram L a.chart comp u) (i : Fin n) :
    ∃ e t, a.diagram.IsPlain e ∧ comp e = i ∧
      IsPiecePlace a (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) (.inl e)
        (planeProj (L i t)) := by
  obtain ⟨f, s, -, hs⟩ := H.cover i 0
  obtain ⟨hf, -⟩ := L.injective hs
  obtain ⟨e, he, hei⟩ : ∃ e, a.diagram.IsPlain e ∧ comp e = i := by
    by_cases h : a.diagram.IsPlain f
    · exact ⟨f, h, hf.symm⟩
    · obtain ⟨g, hg, -⟩ := a.diagram.existsUnique_next f
      exact ⟨g, (a.apart f g hg).resolve_left h,
        (L.injective (H.next f g hg)).1.trans hf.symm⟩
  have hI : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨e, u e (1 / 2), he, hei, e, he, .refl _,
    AffineMap.lineMap (a.diagram.tail e) (a.diagram.head e) (1 / 2 : ℝ),
    lineMap_mem_segment ℝ _ _ hI, ?_⟩
  rw [← hei, ← H.proj e _ hI]
  exact .refl ((planeProj_mem_image_freeSupport a).2 (H.not_isDouble_of_isPlain he hI))

/-- **Colours of the components** give a survivor. -/
theorem exists_isSurvivor_component (a : SameLink.Drawing L) (col : Fin n → Fin N) :
    ∃ x : Coloured N a.diagram, IsSurvivor x ∧ ∀ i θ q,
      IsPiecePlace a (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) q (planeProj (L i θ)) →
        pigments x q = {col i} := by
  obtain ⟨comp, u, H⟩ := exists_isTracing a.draws
  obtain ⟨x, hx, hplain, -⟩ := exists_isSurvivor a.uncoloured (fun e => col (comp e))
    fun e e' h => congrArg col (L.injective (H.next e e' h)).1
  refine ⟨x, hx, fun i θ q hq => ?_⟩
  obtain ⟨e, t, he, hei, he'⟩ := exists_plain_place a H i
  rw [pigments_eq_of_places hx hq he', hplain e he, hei]

/-- A segment of a crossing is over if it is on the left exactly when the crossing is positive. -/
theorem strand_eq_overEdge_iff {D : DrawnDiagram} (c : Fin D.numCrossings) (l : Bool) :
    D.strand (c, l) = D.overEdge c ↔ (D.IsPositive c ↔ l = true) := by
  have hne : D.underEdge c ≠ D.overEdge c := fun e => Sum.inr_ne_inl
    (D.crossing_injective (a₁ := .inr c) (a₂ := .inl c) e)
  rcases D.strands c with ⟨hp, hl, hr⟩ | ⟨hp, hl, hr⟩ <;> cases l <;>
    simp [DrawnDiagram.strand, hl, hr, hp, hne]

/-- Crossings of one sign are positive together. -/
theorem isPositive_iff_of_crossingSign_eq {D D' : DrawnDiagram} {c : Fin D.numCrossings}
    {c' : Fin D'.numCrossings} (h : D'.crossingSign c' = D.crossingSign c) :
    D'.IsPositive c' ↔ D.IsPositive c := by
  unfold DrawnDiagram.crossingSign at h
  by_cases h₁ : D'.IsPositive c' <;> by_cases h₂ : D.IsPositive c <;> simp [h₁, h₂] at h ⊢

/-- A carried pair keeps the sign of the waiting crossing. -/
theorem crossingSign_of_isPairCarried {D D' : DrawnDiagram} {x y : Fin D.numCrossings}
    {x' y' : Fin D'.numCrossings} {F : GradedChainMap N D D' 0}
    {G : GradedChainMap N (switchAt D {x, y}) (switchAt D' {x', y'}) 0}
    (h : IsPairCarried N D D' x y x' y' F G) : D'.crossingSign y' = D.crossingSign y := by
  induction h with
  | isotopy hF _ => exact crossingSign_eq_of_isTracingMap hF _
  | passage hP _ _ _ _ _ _ hy hy' =>
    exact crossingSign_eq_of_agreeOutside hP.1 hy' hy
  | comp _ _ _ _ ih ih' => exact ih'.trans ih

variable {L₀ L₁ L₂ L₃ R₀ R₁ R₂ R₃ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **The test at the survivor.**  Where the birth, a map that keeps the ends of the waiting
crossing and the death lead through the smoothed crossing to a survivor, maps that carry the dot of
the higher component have no entry. -/
theorem componentEntries_sweep_eq_zero {a : SameLink.Drawing L₀} {b : SameLink.Drawing L₁}
    {a' : SameLink.Drawing L₂} {b' : SameLink.Drawing L₃} {y : Fin b.diagram.numCrossings}
    {y' : Fin a'.diagram.numCrossings} {B : GradedChainMap N a.diagram b.diagram 0}
    {C : GradedChainMap N a'.diagram b'.diagram 0} {hi lo : Fin n} {forth : Bool}
    (hfed : IsFedEnd N a b.diagram y (fun u w => componentEntries B u w ≠ 0) hi lo forth)
    (hfed' : IsFedEnd N b' a'.diagram y' (fun v w => componentEntries C w v ≠ 0) hi lo (!forth))
    (hsign : a'.diagram.crossingSign y' = b.diagram.crossingSign y) {α β : Fin N} (hαβ : α ≠ β)
    {u : Coloured N a.diagram} (hu : IsSurvivor u)
    (hcol : ∀ i θ q,
      IsPiecePlace a (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) q (planeProj (L₀ i θ)) →
        (i = hi → pigments u q = {α}) ∧ (i = lo → pigments u q = {β}))
    {f : GradedChainMap N b.diagram a'.diagram 0} (hf : KeepsEnds y y' f)
    {v : Coloured N b.diagram} {v' : Coloured N a'.diagram} {w : Coloured N b'.diagram}
    (hw : IsSurvivor w) (h₁ : componentEntries B u v ≠ 0) (hv : (v.1 y : ℕ) = 0)
    (h₂ : componentEntries f v v' ≠ 0) (h₃ : componentEntries C v' w ≠ 0)
    {K : GradedChainMap N a.diagram b'.diagram 0}
    (hK : ∃ θ θ' q q',
      IsPiecePlace a (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) q (planeProj (L₀ hi θ)) ∧
      IsPiecePlace b' (Fin.elim0 : Fin 0 → Fin b'.diagram.numCrossings) q'
        (planeProj (L₃ hi θ')) ∧
      IsCarried K (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) Fin.elim0
        (fun _ : Unit => q) fun _ => q') :
    componentEntries K u w = 0 := by
  classical
  obtain ⟨θ, θ', q, q', hq, hq', hcar⟩ := hK
  -- the under segment at the waiting crossing of the birth
  obtain ⟨l, hl⟩ : ∃ l, l = !decide (b.diagram.IsPositive y) := ⟨_, rfl⟩
  have hover : ¬ b.diagram.strand (y, l) = b.diagram.overEdge y := by
    rw [strand_eq_overEdge_iff]
    by_cases h : b.diagram.IsPositive y <;> simp [hl, h]
  have hover' : a'.diagram.strand (y', !l) = a'.diagram.overEdge y' := by
    rw [strand_eq_overEdge_iff, isPositive_iff_of_crossingSign_eq hsign]
    by_cases h : b.diagram.IsPositive y <;> simp [hl, h]
  obtain ⟨θ₁, o, ho, hop⟩ := hfed l
  obtain ⟨θ₂, o', ho', hop'⟩ := hfed' (!l)
  rw [if_neg hover] at ho
  rw [if_pos hover'] at ho'
  have hends : ∀ s, pigments v' (a'.diagram.entryPiece (y', s)) =
        pigments v (b.diagram.entryPiece (y, s)) ∧
      pigments v' (a'.diagram.exitPiece (y', s)) = pigments v (b.diagram.exitPiece (y, s)) := by
    intro s
    cases s
    · exact ⟨(hf v v' h₂ 1 (.inr (.inl rfl))).symm,
        (hf v v' h₂ 7 (.inr (.inr (.inr rfl)))).symm⟩
    · exact ⟨(hf v v' h₂ 0 (.inl rfl)).symm, (hf v v' h₂ 6 (.inr (.inr (.inl rfl)))).symm⟩
  have hβ : pigments w q' = {β} := by
    rw [pigments_eq_of_places hw hq' ho', hop' w v' h₃, ← ((hcol lo θ₁ o ho).2 rfl), hop u v h₁]
    cases forth
    · refine ((hends (!l)).1).trans ?_
      simpa using ends_of_smooth b.uncoloured v y (!l) hv
    · exact ((hends (!l)).2).trans (ends_of_smooth b.uncoloured v y l hv).symm
  refine componentEntries_eq_zero_of_isCarried a.uncoloured b'.uncoloured hcar hu hw (p := ()) ?_
  rw [dotValue, dotValue, (hcol hi θ q hq).1 rfl, hβ, Finset.sum_singleton, Finset.sum_singleton]
  exact fun e => hαβ (MvPolynomial.X_injective
    (IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFunInt N) e))

/-- **The composites of a birth, twin maps of a carried pair and a death are homotopic.** -/
theorem isHomotopic_of_twinMoves (hN : 2 ≤ N)
    {a : SameLink.Drawing L₀} (ha : Draws a.diagram R₀ a.chart) {b : SameLink.Drawing L₁}
    {x y : Fin b.diagram.numCrossings} (hb : Draws (switchAt b.diagram {x, y}) R₁ b.chart)
    {B : GradedChainMap N a.diagram b.diagram 0} {B' : GradedChainMap N b.diagram a.diagram 0}
    {B₂ : GradedChainMap N a.diagram (switchAt b.diagram {x, y}) 0}
    {B₂' : GradedChainMap N (switchAt b.diagram {x, y}) a.diagram 0}
    {a' : SameLink.Drawing L₂} {x' y' : Fin a'.diagram.numCrossings}
    (ha' : Draws (switchAt a'.diagram {x', y'}) R₂ a'.chart) {b' : SameLink.Drawing L₃}
    (hb' : Draws b'.diagram R₃ b'.chart) {C : GradedChainMap N a'.diagram b'.diagram 0}
    {C' : GradedChainMap N b'.diagram a'.diagram 0}
    {C₂ : GradedChainMap N (switchAt a'.diagram {x', y'}) b'.diagram 0}
    {C₂' : GradedChainMap N b'.diagram (switchAt a'.diagram {x', y'}) 0}
    {hi lo : Fin n} {forth : Bool} {H : GradedChainMap N b.diagram a'.diagram 0}
    {H' : GradedChainMap N (switchAt b.diagram {x, y}) (switchAt a'.diagram {x', y'}) 0}
    (hBT : IsTwinMove x y B B' B₂ B₂') (hCT : IsTwinMove x' y' C' C C₂' C₂)
    (hne : hi ≠ lo) (hH : IsPairCarried N b.diagram a'.diagram x y x' y' H H')
    (hfed : IsFedEnd N a b.diagram y (fun u w => componentEntries B u w ≠ 0) hi lo forth)
    (hfed' : IsFedEnd N b' a'.diagram y' (fun v w => componentEntries C w v ≠ 0) hi lo (!forth))
    (hshadow : ∀ i θ, planeProj (R₀ i θ) = planeProj (L₀ i θ))
    (hshadow' : ∀ i θ, planeProj (R₃ i θ) = planeProj (L₃ i θ))
    (hdB : CarriesDots N a b B) (hd : CarriesDots N b a' H) (hdC : CarriesDots N a' b' C)
    (hdB₂ : CarriesDots N (⟨a.diagram, a.chart, a.uncoloured, a.apart, ha⟩ : SameLink.Drawing R₀)
      (switchedDrawing b {x, y} hb) B₂)
    (hd' : CarriesDots N (switchedDrawing b {x, y} hb) (switchedDrawing a' {x', y'} ha') H')
    (hdC₂ : CarriesDots N (switchedDrawing a' {x', y'} ha')
      (⟨b'.diagram, b'.chart, b'.uncoloured, b'.apart, hb'⟩ : SameLink.Drawing R₃) C₂) :
    FoamKom.IsHomotopic (FoamKom.compose (FoamKom.compose B H) C)
      (FoamKom.compose (FoamKom.compose B₂ H') C₂) := by
  have hshape := hasTwinShape_of_isPairCarried (hasTwinShape_passage hN) hH hBT.signed
  let α : Fin N := ⟨0, by omega⟩
  let β : Fin N := ⟨1, by omega⟩
  have hαβ : α ≠ β := by simp [α, β]
  obtain ⟨u, hu, hcol⟩ := exists_isSurvivor_component a fun i => if i = hi then α else β
  obtain ⟨comp, w₀, Htr⟩ := exists_isTracing a.draws
  obtain ⟨e, t, -, -, he⟩ := exists_plain_place a Htr hi
  obtain ⟨t₁, q₁, hq₁, hc₁⟩ := ((hdB.compose hd).compose hdC) hi t _ he
  obtain ⟨t₂, q₂, hq₂, hc₂⟩ :=
    ((hdB₂.compose hd').compose hdC₂) hi t (.inl e)
      (by rw [hshadow]; exact he)
  rw [hshadow'] at hq₂
  refine isHomotopic_of_twinShape a.uncoloured b'.uncoloured hBT hCT hshape hu
    fun f hf v v' w hw h₁ hv h₂ _ h₃ => ?_
  have key := fun K hK => componentEntries_sweep_eq_zero hfed hfed'
    (crossingSign_of_isPairCarried hH) hαβ hu
    (fun i θ q hq => ⟨fun e => by rw [hcol i θ q hq, e, if_pos rfl],
      fun e => by rw [hcol i θ q hq, e, if_neg hne.symm]⟩) hf hw h₁ hv.2 h₂ h₃ (K := K) hK
  exact ⟨key _ ⟨t, t₁, .inl e, q₁, he, hq₁, hc₁⟩, key _ ⟨t, t₂, .inl e, q₂, he, hq₂, hc₂⟩⟩

/-- **The homotopy of the data of a birth and of a death.** -/
theorem isHomotopic_of_birthDeath (hN : 2 ≤ N)
    (a : SameLink.Drawing L₀) (ha : Draws a.diagram R₀ a.chart) (b : SameLink.Drawing L₁)
    (x y : Fin b.diagram.numCrossings) (hb : Draws (switchAt b.diagram {x, y}) R₁ b.chart)
    (U : Set (ℝ × ℝ)) (F : GradedChainMap N a.diagram b.diagram 0)
    (G : GradedChainMap N a.diagram (switchAt b.diagram {x, y}) 0)
    (a' : SameLink.Drawing L₂) (x' y' : Fin a'.diagram.numCrossings)
    (ha' : Draws (switchAt a'.diagram {x', y'}) R₂ a'.chart) (b' : SameLink.Drawing L₃)
    (hb' : Draws b'.diagram R₃ b'.chart) (U' : Set (ℝ × ℝ))
    (F' : GradedChainMap N a'.diagram b'.diagram 0)
    (G' : GradedChainMap N (switchAt a'.diagram {x', y'}) b'.diagram 0)
    (hi lo : Fin n) (forth : Bool) (H : GradedChainMap N b.diagram a'.diagram 0)
    (H' : GradedChainMap N (switchAt b.diagram {x, y}) (switchAt a'.diagram {x', y'}) 0)
    (hB : IsBirthData N a ha b x y hb U F G hi lo forth)
    (hC : IsDeathData N a' x' y' ha' b' hb' U' F' G' hi lo (!forth)) (hne : hi ≠ lo)
    (hH : IsPairCarried N b.diagram a'.diagram x y x' y' H H')
    (_ : LocalMaps.IsPowerNormal 0 H) (_ : LocalMaps.IsPowerNormal 0 H')
    (hd : CarriesDots N b a' H)
    (hd' : CarriesDots N (switchedDrawing b {x, y} hb) (switchedDrawing a' {x', y'} ha') H') :
    FoamKom.IsHomotopic (FoamKom.compose (FoamKom.compose F H) F')
      (FoamKom.compose (FoamKom.compose G H') G') := by
  obtain ⟨B', B₂', hBT⟩ := hB.twins
  obtain ⟨C', C₂', hCT⟩ := hC.twins
  exact isHomotopic_of_twinMoves hN ha hb ha' hb' hBT hCT hne hH hB.fed hC.fed hB.shadow
    hC.shadow hB.carriesDots hd hC.carriesDots hB.carriesDots' hd' hC.carriesDots'

end KhovanovStudies.LasagnaBraid

end
