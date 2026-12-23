/-
Colour matrices of chains of steps in the local model of two braid-like triangles.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelData
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelStack

/-!
# Colour matrices in the local model

A colouring of a chain of the model over a coloured web is one of the listed histories, with the
surfaces and the arcs that the model computes.  So chains on which the model agrees have the same
colour matrix.

* `GlFoam.DrawnDiagram.IsBraidWord.HasReadings`: the colourings are the histories.
* `GlFoam.DrawnDiagram.IsBraidWord.hasReadings_modelStack`: this holds for the chains.
* `GlFoam.DrawnDiagram.IsBraidWord.colourMatrix_modelStack_eq`: **agreeing chains**.
-/

namespace GlFoam

open Triangulation BraidModel

namespace SlabFoam

/-- A contracted step below a contracted chain. -/
theorem IsContraction.cons {ι : Type*} {A A₂ : ℕ → ℝ × ℝ → Prop}
    {B B₂ : ℕ → ℝ × ℝ → ℝ × ℝ → Prop} {node : ι → ℝ × ℝ} {retr : ℝ × ℝ → Option ι}
    {A' A₂' A'' : ℕ → ι → Prop} {B' B₂' B'' : ℕ → ι → ι → Prop} {L : ℕ}
    (h₁ : IsContraction A B 1 node retr A' B') (h₂ : IsContraction A₂ B₂ L node retr A₂' B₂')
    (e : A 1 = A₂ 0) (eA₀ : A'' 0 = A' 0) (eA : ∀ l, A'' (l + 1) = A₂' l) (eB₀ : B'' 0 = B' 0)
    (eB : ∀ l, B'' (l + 1) = B₂' l) :
    IsContraction (fun l => l.casesOn (A 0) A₂) (fun l => l.casesOn (B 0) B₂) (L + 1) node retr
      A'' B'' where
  retr_node := h₁.retr_node
  constant p l hp hl := by
    cases l with
    | zero => exact Iff.rfl
    | succ l =>
      refine (h₂.constant p l hp (Nat.le_of_succ_le_succ hl)).trans ?_
      rw [← e]
      exact h₁.constant p 1 hp le_rfl
  interior p v l hp hne hl := by
    cases l with
    | zero => exact h₁.interior p v 0 hp hne (Nat.zero_le _)
    | succ l => exact h₂.interior p v l hp hne (Nat.le_of_succ_le_succ hl)
  node_iff v l hl := by
    cases l with
    | zero => exact eA₀ ▸ h₁.node_iff v 0 (Nat.zero_le _)
    | succ l => exact eA l ▸ h₂.node_iff v l (Nat.le_of_succ_le_succ hl)
  reach l p q hl := by
    cases l with
    | zero => exact eB₀ ▸ h₁.reach 0 p q one_pos
    | succ l => exact eB l ▸ h₂.reach l p q (Nat.lt_of_succ_lt_succ hl)
  join l v w hl := by
    cases l with
    | zero => exact eB₀ ▸ h₁.join 0 v w one_pos
    | succ l => exact eB l ▸ h₂.join l v w (Nat.lt_of_succ_lt_succ hl)

end SlabFoam

namespace BraidModel

variable {s : Step} {P : List Step} {μ : List ℕ}

/-- A history of a chain starts with a move of a mask. -/
theorem mem_histories_cons {hs : List (ℕ × List ℕ)} :
    hs ∈ histories (s :: P) μ ↔ ∃ u, u < 8 ∧ (size u = s.m ∧ canMove s.walk u μ = true) ∧
      ∃ t ∈ histories P ((List.range 27).map (movedMask s.walk u μ)),
        (u, (List.range 27).map (movedMask s.walk u μ)) :: t = hs := by
  simp only [histories, List.mem_flatMap, List.mem_range]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  split_ifs with hc <;> simp only [Bool.and_eq_true, beq_iff_eq] at hc <;> simp [hc]

/-- A history has one entry for each step. -/
theorem length_of_mem_histories : ∀ {P : List Step} {μ : List ℕ} {hs : List (ℕ × List ℕ)},
    hs ∈ histories P μ → hs.length = P.length
  | [], _, _, h => by simp_all [histories]
  | _ :: _, _, _, h => by
    obtain ⟨u, -, -, t, ht, rfl⟩ := mem_histories_cons.1 h
    simp [length_of_mem_histories ht]

/-- The walks of a chain that fits are on the edges inside. -/
theorem lt_of_chainFits : ∀ {P : List Step} {g : List ℕ}, chainFits P g = true →
    ∀ t ∈ P, ∀ x ∈ t.walk, x.1 < 21
  | s :: _, _, hP, t, ht, x, hx => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ((DrawnDiagram.IsBraidWord.fits_spec (fits_of_chainFits hP)).2.2.2.1 x hx).1
    · exact lt_of_chainFits (chainFits_tail hP) t ht x hx

end BraidModel

namespace DrawnDiagram

variable {D : DrawnDiagram} {c : Fin 4 → Fin D.numCrossings} {N : ℕ}

namespace IsBraidWord

variable (h : D.IsBraidWord c) (hD : D.IsUncoloured) (r : D.State)

/-- The coloured foam of a chain has the surfaces and arcs of a history of the model, leads to
the colouring that it leads to and changes nothing off the edges. -/
structure IsReading {gl gt : List ℕ} {hgl : isWeb gl = true} {hgt : isWeb gt = true}
    (idx : Fin N → ℕ) (μ : List ℕ) (P : List Step)
    (S : SlabFoam (h.modelWeb hD r hgl) (h.modelWeb hD r hgt)) (y : Colouring N S.toFoam)
    (hs : List (ℕ × List ℕ)) : Prop where
  /-- It is a history. -/
  mem : hs ∈ histories P μ
  /-- Above the masks are its last ones. -/
  top : D.ReadsEdges c idx (D.webColour (D.modelThickness c r gt) (S.topPigments y))
    (BraidModel.top μ hs)
  /-- Off the edges nothing changes. -/
  off : ∀ x, (∀ k < 27, x ∉ D.edgePath c k) →
    D.webColour (D.modelThickness c r gt) (S.topPigments y) x =
      D.webColour (D.modelThickness c r gl) (S.bottomPigments y) x
  /-- No decoration. -/
  numerator : S.numerator y = 1
  /-- The monochrome surfaces. -/
  mono : ∀ i, eulerChar S.vertex (y.monochrome i) = euler (hasBit · (idx i)) P μ hs
  /-- The bichrome surfaces. -/
  bi : ∀ i j, eulerChar S.vertex (y.bichrome i j) = euler (separates (idx i) (idx j)) P μ hs
  /-- The arcs, contracted to the nodes. -/
  arcs : ∀ i j, ∃ A B, SlabFoam.HasArcs y i j (Relation.Map (SlabFoam.LevelArc A B P.length)
      (SlabFoam.levelPoint (P.length - 1)) (SlabFoam.levelPoint (P.length - 1))) ∧
    A 0 = (fun p => Parted ((h.modelWeb hD r hgl).coloursAt (S.bottomPigments y) p) i j) ∧
    A P.length = (fun p => Parted ((h.modelWeb hD r hgt).coloursAt (S.topPigments y) p) i j) ∧
    SlabFoam.IsContraction A B P.length (D.modelNode c) (D.modelRetract c)
      (partedNode μ hs (idx i) (idx j)) (partedEdge P μ hs (idx i) (idx j))

variable (N) in
/-- **The colourings of the foam are the histories**, over each coloured web. -/
def HasReadings {gl gt : List ℕ} {hgl : isWeb gl = true} {hgt : isWeb gt = true} (P : List Step)
    (S : SlabFoam (h.modelWeb hD r hgl) (h.modelWeb hD r hgt)) : Prop :=
  ∀ (idx : Fin N → ℕ) (γ : Fin (h.modelWeb hD r hgl).numEdges → Finset (Fin N)) (μ : List ℕ),
    IsNaming idx → (h.modelWeb hD r hgl).IsColouring γ →
    D.ReadsEdges c idx (D.webColour (D.modelThickness c r gl) γ) μ →
    ∃ f : Colouring N S.toFoam → List (ℕ × List ℕ),
      (∀ y, S.bottomPigments y = γ → h.IsReading hD r idx μ P S y (f y)) ∧
      (∀ y y', S.bottomPigments y = γ → S.bottomPigments y' = γ → f y = f y' → y = y') ∧
      ∀ hs ∈ histories P μ, ∃ y, S.bottomPigments y = γ ∧ f y = hs

include h

omit h hD in
/-- Colourings read by the same masks are equal if they are off the edges. -/
theorem eq_of_readsEdges {g : D.Piece → ℕ} {γ γ' : Fin (D.pieceSupport g).card → Finset (Fin N)}
    {idx : Fin N → ℕ} {μ : List ℕ} (hμ : D.ReadsEdges c idx (D.webColour g γ) μ)
    (hμ' : D.ReadsEdges c idx (D.webColour g γ') μ)
    (hoff : ∀ x, (∀ k < 27, x ∉ D.edgePath c k) → D.webColour g γ x = D.webColour g γ' x) :
    γ = γ' := by
  funext e
  rw [← webColour_supportAt (g := g) γ e, ← webColour_supportAt (g := g) γ' e]
  by_cases hx : ∃ k < 27, D.supportAt g e ∈ D.edgePath c k
  · obtain ⟨k, hk, hx⟩ := hx
    exact (hμ.reads k hk _ hx).ext (hμ'.reads k hk _ hx)
  · simp only [not_exists, not_and] at hx
    exact hoff _ hx

omit hD in
/-- A colouring has one list of masks. -/
theorem readsEdges_unique {κ : D.Piece → Finset (Fin N)} {idx : Fin N → ℕ} {μ μ' : List ℕ}
    (hμ : D.ReadsEdges c idx κ μ) (hμ' : D.ReadsEdges c idx κ μ') : μ = μ' := by
  refine List.ext_getElem (hμ.length.trans hμ'.length.symm) fun k hk hk' => ?_
  rw [← List.getD_eq_getElem _ 0 hk, ← List.getD_eq_getElem _ 0 hk']
  have hk27 : k < 27 := hμ.length ▸ hk
  exact (hμ.reads k hk27 _ (h.firstPiece_mem hk27)).eq
    (hμ'.reads k hk27 _ (h.firstPiece_mem hk27))

section Step

variable {st : Step} {gl : List ℕ} [NeZero (D.edgeWalk c st.walk).length]
  (hgl : isWeb gl = true) (hst : st.fits gl = true) (hgl' : isWeb (st.web gl) = true)
  {idx : Fin N → ℕ} (hn : IsNaming idx) {μ : List ℕ}

include hn

/-- **One step**: the reading of a colouring. -/
theorem exists_isReading_step (y : Colouring N (h.isCycleStep hD r hgl hst hgl').foam)
    (hμ : D.ReadsEdges c idx (D.webColour (D.modelThickness c r gl)
      (((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y)) μ) :
    ∃ u, Reads idx (y.1 (h.isCycleStep hD r hgl hst hgl').membraneFacet) u ∧
      h.IsReading hD r idx μ [st] ((h.isCycleStep hD r hgl hst hgl').slab 1) y
        [(u, (List.range 27).map (movedMask st.walk u μ))] := by
  obtain ⟨u, hu, hsize, hcan, hμ'⟩ := h.exists_step hgl hst hn hμ
    (h.isThinning_model hD r hgl').choose_spec
    ((isPieceColouring_webColour_iff (h.isThinning_model hD r hgl').choose_spec).2
      (((h.isCycleStep hD r hgl hst hgl').slab 1).isColouring_topPigments y))
    ((h.isCycleStep hD r hgl hst hgl').card_membrane y) (h.step_flow hD hgl hst hgl' y)
  refine ⟨u, hu, ⟨mem_histories_cons.2 ⟨u, hu.lt_eight, ⟨hsize, hcan⟩, [], by simp [histories],
    rfl⟩, hμ', fun x hx => Finset.ext fun i => ?_, ?_, fun i => ?_, fun i j => ?_, fun i j => ?_⟩⟩
  · have e := h.step_flow hD hgl hst hgl' y x i
    rw [h.walkFlow_outer hgl hst r hx, ite_self, add_zero] at e
    exact iff_of_indicator e
  · rw [(h.isCycleStep hD r hgl hst hgl').numerator_slab]
    simp
  · exact (h.eulerChar_monochrome_step hD hgl hst hgl' y hμ hu i).trans (add_zero _).symm
  · exact (h.eulerChar_bichrome_step hD hgl hst hgl' y hμ hu i j).trans (add_zero _).symm
  refine ⟨fun l p => Parted (if l = 0
      then (h.modelWeb hD r hgl).coloursAt
        (((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y) p
      else (h.modelWeb hD r hgl').coloursAt
        (((h.isCycleStep hD r hgl hst hgl').slab 1).topPigments y) p) i j,
    fun _ p q => Parted (rimColours (fun j => D.stepStart ((D.edgeWalk c st.walk).get j))
      (((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y)
      (((h.isCycleStep hD r hgl hst hgl').slab 1).topPigments y)
      (y.1 (h.isCycleStep hD r hgl hst hgl').membraneFacet) p q) i j,
    ?_, rfl, rfl, ?_⟩
  · rw [show [st].length - 1 = 0 from rfl, show [st].length = 1 from rfl,
      ← SlabFoam.stepArc_levelArc]
    exact SlabFoam.hasArcs_cycleStep (W := (h.isCycleStep hD r hgl hst hgl').slab 1)
      (Equiv.refl _) (fun _ => rfl)
      (h.isCycleStep hD r hgl hst hgl').flowStep.isFanTriangulation y
      (fun t => congrFun ((h.isCycleStep hD r hgl hst hgl').pigments_eq 1 y) t) i j
  have hγ := ((h.isCycleStep hD r hgl hst hgl').slab 1).isColouring_bottomPigments y
  have hγ' := ((h.isCycleStep hD r hgl hst hgl').slab 1).isColouring_topPigments y
  refine ⟨h.modelRetract_node, fun p l hp hl => ?_, fun p v l hp hne hl => ?_,
    fun v l hl => ?_, fun l p q hl hB => ?_, fun l v w hl hB => ?_⟩
  · cases l with
    | zero => exact Iff.rfl
    | succ l =>
      refine parted_coloursAt_congr_of_step ((h.isCycleStep hD r hgl hst hgl').isPigmentStep 1 y)
        (fun hm => ?_) i j
      obtain ⟨k, rfl⟩ := hm
      obtain ⟨v, hv⟩ := h.modelRetract_walk hst k
      exact absurd (hp ▸ hv) (by simp)
  · rcases IsBraidWord.modelRetract_cases hp with e | ⟨k, hk, -, x, hx, rfl⟩
    · exact absurd e.symm hne
    · cases l with
      | zero => exact h.not_parted_coloursAt_inner hγ hk hx i j
      | succ l => exact h.not_parted_coloursAt_inner hγ' hk hx i j
  · cases l with
    | zero => exact h.parted_coloursAt_node hμ v i j
    | succ l =>
      obtain rfl : l = 0 := by simp at hl; omega
      exact h.parted_coloursAt_node hμ' v i j
  · obtain rfl : l = 0 := by simp at hl; omega
    obtain ⟨e, he, x, hx, hpq⟩ := h.exists_edge_of_parted_rim hD hgl hst hgl' y hB
    have hk : e.1 < 21 := ((IsBraidWord.fits_spec hst).2.2.2.1 e he).1
    have hp := (h.parted_rim_iff hD hgl hst hgl' y hμ hu hμ' he hx hpq i j).1 hB
    obtain ⟨a, b, ha, hb, -⟩ := h.exists_edgeRun hk
    obtain ⟨hall, hab⟩ := h.eqvGen_parted_rim hD hgl hst hgl' y hμ hu hμ' he ha hb hp
    obtain ⟨hpend, hqend⟩ : (p = D.pieceTail x ∨ p = D.pieceHead x) ∧
        (q = D.pieceTail x ∨ q = D.pieceHead x) := by
      rcases Sym2.eq_iff.1 hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hto : Relation.EqvGen _ p (D.modelNode c a) :=
      hpend.elim (fun e => e ▸ (hall x hx).1) fun e => e ▸ (hall x hx).2
    have hB' : partedEdge [st] μ [(u, (List.range 27).map (movedMask st.walk u μ))]
        (idx i) (idx j) 0 a b := ⟨e, he, hp, ha.symm, hb.symm⟩
    rcases h.modelRetract_ends hk hx ha hb p hpend with e₁ | e₁ <;>
      rcases h.modelRetract_ends hk hx ha hb q hqend with e₂ | e₂
    · exact ⟨a, a, e₁, e₂, hto, .refl _, b, .inl hB'⟩
    · exact ⟨a, b, e₁, e₂, hto, .rel _ _ hB', b, .inl hB'⟩
    · exact ⟨b, a, e₁, e₂, hto.trans _ _ _ hab, (Relation.EqvGen.rel _ _ hB').symm _ _, a,
        .inr hB'⟩
    · exact ⟨b, b, e₁, e₂, hto.trans _ _ _ hab, .refl _, a, .inr hB'⟩
  · obtain rfl : l = 0 := by simp at hl; omega
    obtain ⟨e, he, hp, hv, hw⟩ := hB
    exact (h.eqvGen_parted_rim hD hgl hst hgl' y hμ hu hμ' he hv.symm hw.symm hp).2

omit hn in
/-- A colouring of a step is told by its bottom and its reading. -/
theorem eq_of_isReading_step {y y' : Colouring N (h.isCycleStep hD r hgl hst hgl').foam}
    {hs : List (ℕ × List ℕ)}
    (hy : h.IsReading hD r idx μ [st] ((h.isCycleStep hD r hgl hst hgl').slab 1) y hs)
    (hy' : h.IsReading hD r idx μ [st] ((h.isCycleStep hD r hgl hst hgl').slab 1) y' hs)
    (hb : ((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y =
      ((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y') : y = y' :=
  (h.isCycleStep hD r hgl hst hgl').colouring_ext (D := 1) hb
    (eq_of_readsEdges hy.top hy'.top fun x hx => by rw [hy.off x hx, hy'.off x hx, hb])

/-- **One step**: every move of a mask is read. -/
theorem exists_colouring_step {γ : Fin (h.modelWeb hD r hgl).numEdges → Finset (Fin N)}
    (hγ : (h.modelWeb hD r hgl).IsColouring γ)
    (hμ : D.ReadsEdges c idx (D.webColour (D.modelThickness c r gl) γ) μ)
    (hback : ∃ x ∈ st.walk, x.2 = false) {u : ℕ} (hu : size u = st.m)
    (hcan : canMove st.walk u μ = true) :
    ∃ y : Colouring N (h.isCycleStep hD r hgl hst hgl').foam,
      ((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y = γ ∧
      Reads idx (y.1 (h.isCycleStep hD r hgl hst hgl').membraneFacet) u := by
  obtain ⟨S, κ', hS, hcard, hκ', hind, -⟩ := h.exists_moved hgl hst hn
    ((isPieceColouring_webColour_iff (h.isThinning_model hD r hgl).choose_spec).2 hγ) hμ hu hcan
    hback (h.isThinning_model hD r hgl).choose_spec (h.isThinning_model hD r hgl').choose_spec
  obtain ⟨γ', hγ', e⟩ := hκ'.exists_colouring (h.isThinning_model hD r hgl').choose_spec
  obtain ⟨y, hb, -, hm⟩ := (h.isCycleStep hD r hgl hst hgl').exists_colouring 1 hγ hγ' hcard
    ((isPigmentStep_iff_walkFlow (h.isCycleStep hD r hgl hst hgl')
      (h.modelThickness_web r hgl hst) γ γ' S).2 fun x i => by rw [e]; exact hind x i)
  exact ⟨y, hb, hm ▸ hS⟩

/-- **One step.** -/
theorem exists_readings_step (hback : ∃ x ∈ st.walk, x.2 = false)
    {γ : Fin (h.modelWeb hD r hgl).numEdges → Finset (Fin N)}
    (hγ : (h.modelWeb hD r hgl).IsColouring γ)
    (hμ : D.ReadsEdges c idx (D.webColour (D.modelThickness c r gl) γ) μ) :
    ∃ f : Colouring N ((h.isCycleStep hD r hgl hst hgl').slab 1).toFoam → List (ℕ × List ℕ),
      (∀ y, ((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y = γ →
        h.IsReading hD r idx μ [st] ((h.isCycleStep hD r hgl hst hgl').slab 1) y (f y)) ∧
      (∀ y y', ((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y = γ →
        ((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y' = γ → f y = f y' → y = y') ∧
      ∀ hs ∈ histories [st] μ,
        ∃ y, ((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y = γ ∧ f y = hs := by
  classical
  have hex : ∀ y, ∃ u, ((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y = γ →
      Reads idx (y.1 (h.isCycleStep hD r hgl hst hgl').membraneFacet) u ∧
      h.IsReading hD r idx μ [st] ((h.isCycleStep hD r hgl hst hgl').slab 1) y
        [(u, (List.range 27).map (movedMask st.walk u μ))] := fun y => by
    by_cases hb : ((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y = γ
    · obtain ⟨u, hu⟩ := h.exists_isReading_step hD r hgl hst hgl' hn y (hb.symm ▸ hμ)
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun e => absurd e hb⟩
  choose u hu using hex
  refine ⟨fun y => [(u y, (List.range 27).map (movedMask st.walk (u y) μ))],
    fun y hb => (hu y hb).2, fun y y' hb hb' e => ?_, fun hs hhs => ?_⟩
  · have hy' := (hu y' hb').2
    simp only at e
    rw [← e] at hy'
    exact h.eq_of_isReading_step hD r hgl hst hgl' (hu y hb).2 hy' (hb.trans hb'.symm)
  · obtain ⟨v, -, ⟨hv, hcan⟩, t, ht, rfl⟩ := mem_histories_cons.1 hhs
    obtain rfl : t = [] := by simpa [histories] using ht
    obtain ⟨y, hb, hy⟩ := h.exists_colouring_step hD r hgl hst hgl' hn hγ hμ hback hv hcan
    exact ⟨y, hb, by simp only [(hu y hb).1.eq hy]⟩

end Step

/-- A step below a chain. -/
theorem IsReading.stack {gl g₁ gt : List ℕ} {hgl : isWeb gl = true} {hg₁ : isWeb g₁ = true}
    {hgt : isWeb gt = true} {W : SlabFoam (h.modelWeb hD r hgl) (h.modelWeb hD r hg₁)}
    {W' : SlabFoam (h.modelWeb hD r hg₁) (h.modelWeb hD r hgt)} {s t : Step} {P : List Step}
    {idx : Fin N → ℕ} {μ μ₁ : List ℕ} {u : ℕ} {y : Colouring N (W.stack W').toFoam}
    {hs : List (ℕ × List ℕ)}
    (hl : h.IsReading hD r idx μ [s] W (W.lowerColouring W' y) [(u, μ₁)])
    (hu : h.IsReading hD r idx μ₁ (t :: P) W' (W.upperColouring W' y) hs) :
    h.IsReading hD r idx μ (s :: t :: P) (W.stack W') y ((u, μ₁) :: hs) := by
  have hmid := W.topPigments_lowerColouring W' y
  have hne : hs ≠ [] := fun e => by simpa [e] using length_of_mem_histories hu.mem
  have htop : BraidModel.top μ ((u, μ₁) :: hs) = BraidModel.top μ₁ hs := by
    obtain ⟨z, hz⟩ : ∃ z, hs.getLast? = some z := ⟨_, List.getLast?_eq_some_getLast hne⟩
    simp [BraidModel.top, List.getLast?_cons, hz]
  refine ⟨?_, ?_, fun x hx => ?_, ?_, fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · obtain ⟨v, hv, hcan, t', ht', e⟩ := mem_histories_cons.1 hl.mem
    simp only [List.cons.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, -⟩ := e
    exact mem_histories_cons.2 ⟨v, hv, hcan, hs, hu.mem, rfl⟩
  · rw [SlabFoam.topPigments_stack, htop]
    exact hu.top
  · rw [SlabFoam.topPigments_stack, SlabFoam.bottomPigments_stack, hu.off x hx, ← hmid]
    exact hl.off x hx
  · rw [SlabFoam.numerator_stack, hl.numerator, hu.numerator, one_mul]
  · rw [SlabFoam.eulerChar_monochrome_stack, hl.mono, hu.mono,
      PlaneWeb.IsColouring.eulerOf_monochrome (W.isColouring_topPigments _), sub_zero]
    exact congrArg (· + euler (hasBit · (idx i)) (t :: P) μ₁ hs) (add_zero (stepEuler _ s μ u))
  · rw [SlabFoam.eulerChar_bichrome_stack, hl.bi, hu.bi,
      PlaneWeb.eulerOf_bichrome (W.isColouring_topPigments _), sub_zero]
    exact congrArg (· + euler (separates (idx i) (idx j)) (t :: P) μ₁ hs)
      (add_zero (stepEuler _ s μ u))
  obtain ⟨A, B, harcs, hA₀, hA₁, hc⟩ := hl.arcs i j
  obtain ⟨A₂, B₂, harcs₂, hA₂, hA₃, hc₂⟩ := hu.arcs i j
  have e : A 1 = A₂ 0 := by
    rw [show A 1 = A [s].length from rfl, hA₁, hA₂, hmid]
  refine ⟨fun l => l.casesOn (A 0) A₂, fun l => l.casesOn (B 0) B₂, ?_, ?_, ?_,
    hc.cons hc₂ e ?_ (fun l => ?_) ?_ (fun l => ?_)⟩
  · have hst := SlabFoam.HasArcs.stack W W' y harcs harcs₂
    rw [show [s].length - 1 = 0 from rfl, show [s].length = 1 from rfl,
      ← SlabFoam.stepArc_levelArc, e] at hst
    show SlabFoam.HasArcs y i j (Relation.Map (SlabFoam.LevelArc _ _ (P.length + 2))
      (SlabFoam.levelPoint (P.length + 1)) (SlabFoam.levelPoint (P.length + 1)))
    rw [← SlabFoam.stackArc_levelArc]
    exact hst
  · rw [SlabFoam.bottomPigments_stack]
    exact hA₀
  · rw [SlabFoam.topPigments_stack]
    exact hA₃
  all_goals first | rfl | (cases l <;> rfl)

/-- **The colourings of a chain of the model are its histories.** -/
theorem hasReadings_modelStack : ∀ (P : List Step) (s : Step) {gl : List ℕ}
    (hP : chainFits (s :: P) gl = true), (∀ t ∈ s :: P, ∃ x ∈ t.walk, x.2 = false) →
    h.HasReadings N hD r (s :: P) (h.modelStack hD r s P hP)
  | [], s, gl, hP, hb, idx, γ, μ, hn, hγ, hμ => by
    have := h.neZero_edgeWalk (fits_of_chainFits hP)
    exact h.exists_readings_step hD r (isWeb_of_chainFits hP) (fits_of_chainFits hP)
      (isWeb_lastWeb hP) hn (hb s List.mem_cons_self) hγ hμ
  | t :: P, s, gl, hP, hb, idx, γ, μ, hn, hγ, hμ => by
    classical
    have := h.neZero_edgeWalk (fits_of_chainFits hP)
    set W := h.modelStep hD r (isWeb_of_chainFits hP) (fits_of_chainFits hP)
      (isWeb_of_chainFits (chainFits_tail hP))
    set W' := h.modelStack hD r t P (chainFits_tail hP)
    obtain ⟨f, hf, finj, fsurj⟩ := h.exists_readings_step hD r (isWeb_of_chainFits hP)
      (fits_of_chainFits hP) (isWeb_of_chainFits (chainFits_tail hP)) hn
      (hb s List.mem_cons_self) hγ hμ
    have hrec : ∀ (γ₁ : Fin (h.modelWeb hD r
        (isWeb_of_chainFits (chainFits_tail hP))).numEdges → Finset (Fin N)) (μ₁ : List ℕ),
        ∃ g : Colouring N W'.toFoam → List (ℕ × List ℕ), (h.modelWeb hD r
          (isWeb_of_chainFits (chainFits_tail hP))).IsColouring γ₁ →
          D.ReadsEdges c idx (D.webColour (D.modelThickness c r (s.web gl)) γ₁) μ₁ →
        (∀ y, W'.bottomPigments y = γ₁ → h.IsReading hD r idx μ₁ (t :: P) W' y (g y)) ∧
        (∀ y y', W'.bottomPigments y = γ₁ → W'.bottomPigments y' = γ₁ → g y = g y' → y = y') ∧
        ∀ hs ∈ histories (t :: P) μ₁, ∃ y, W'.bottomPigments y = γ₁ ∧ g y = hs := fun γ₁ μ₁ => by
      by_cases hh : (h.modelWeb hD r (isWeb_of_chainFits (chainFits_tail hP))).IsColouring γ₁ ∧
          D.ReadsEdges c idx (D.webColour (D.modelThickness c r (s.web gl)) γ₁) μ₁
      · obtain ⟨g, hg⟩ := hasReadings_modelStack P t (chainFits_tail hP)
          (fun x hx => hb x (List.mem_cons_of_mem _ hx)) idx γ₁ μ₁ hn hh.1 hh.2
        exact ⟨g, fun _ _ => hg⟩
      · exact ⟨fun _ => [], fun a b => absurd ⟨a, b⟩ hh⟩
    choose g hg using hrec
    let low : Colouring N (W.stack W').toFoam → Colouring N W.toFoam :=
      fun y => W.lowerColouring W' y
    let F : Colouring N (W.stack W').toFoam → List (ℕ × List ℕ) := fun y =>
      f (low y) ++ g (W.topPigments (low y)) (BraidModel.top μ (f (low y)))
        (W.upperColouring W' y)
    have hmain : ∀ y : Colouring N (W.stack W').toFoam, (W.stack W').bottomPigments y = γ →
        W.bottomPigments (low y) = γ ∧ ∃ u μ₁, f (low y) = [(u, μ₁)] ∧
          BraidModel.top μ (f (low y)) = μ₁ ∧
          (h.modelWeb hD r (isWeb_of_chainFits (chainFits_tail hP))).IsColouring
            (W.topPigments (low y)) ∧
          D.ReadsEdges c idx (D.webColour (D.modelThickness c r (s.web gl))
            (W.topPigments (low y))) μ₁ := fun y hy => by
      rw [SlabFoam.bottomPigments_stack] at hy
      have hr := hf (low y) hy
      obtain ⟨⟨u, μ₁⟩, e⟩ := List.length_eq_one_iff.1 (length_of_mem_histories hr.mem)
      refine ⟨hy, u, μ₁, e, by rw [e]; rfl, W.isColouring_topPigments _, ?_⟩
      have := hr.top
      rw [e] at this
      exact this
    refine ⟨F, fun y hy => ?_, fun y y' hy hy' e => ?_, fun hs hhs => ?_⟩
    · obtain ⟨hb₀, u, μ₁, e, etop, hc, hr⟩ := hmain y hy
      have hl := hf (low y) hb₀
      have hu := (hg _ μ₁ hc hr).1 _ (W.topPigments_lowerColouring W' y).symm
      rw [e] at hl
      simp only [F, e, List.singleton_append]
      exact IsReading.stack h hD r hl hu
    · obtain ⟨hb₀, u, μ₁, e₁, etop, hc, hr⟩ := hmain y hy
      obtain ⟨hb₀', u', μ₁', e₁', etop', hc', hr'⟩ := hmain y' hy'
      simp only [F, e₁, e₁', List.singleton_append, List.cons.injEq] at e
      obtain ⟨eh, et⟩ := e
      have hlow : low y = low y' := finj _ _ hb₀ hb₀' (by rw [e₁, e₁', eh])
      obtain rfl : μ₁ = μ₁' := congrArg Prod.snd eh
      have hup : W.upperColouring W' y = W.upperColouring W' y' := by
        refine (hg _ μ₁ hc hr).2.1 _ _ (W.topPigments_lowerColouring W' y).symm
          ((W.topPigments_lowerColouring W' y').symm.trans (congrArg _ hlow.symm)) ?_
        rwa [← hlow, show BraidModel.top μ [(u, μ₁)] = μ₁ from rfl,
          show BraidModel.top μ [(u', μ₁)] = μ₁ from rfl] at et
      exact (W.stackColouringEquiv W').injective (Subtype.ext (Prod.ext hlow hup))
    · obtain ⟨v, hv, hcan, hs', hhs', rfl⟩ := mem_histories_cons.1 hhs
      obtain ⟨y₀, hy₀, e₀⟩ := fsurj [(v, (List.range 27).map (movedMask s.walk v μ))]
        (mem_histories_cons.2 ⟨v, hv, hcan, [], by simp [histories], rfl⟩)
      have hr₀ := (hf y₀ hy₀).top
      rw [e₀] at hr₀
      obtain ⟨y₁, hy₁, e₁⟩ := (hg (W.topPigments y₀) _ (W.isColouring_topPigments _) hr₀).2.2
        hs' hhs'
      refine ⟨(W.stackColouringEquiv W').symm ⟨(y₀, y₁), hy₁.symm⟩, ?_, ?_⟩
      all_goals
        have e := (W.stackColouringEquiv W').apply_symm_apply ⟨(y₀, y₁), hy₁.symm⟩
        have el : low ((W.stackColouringEquiv W').symm ⟨(y₀, y₁), hy₁.symm⟩) = y₀ :=
          congrArg (fun p => p.1.1) e
        have eu : W.upperColouring W' ((W.stackColouringEquiv W').symm ⟨(y₀, y₁), hy₁.symm⟩) =
            y₁ := congrArg (fun p => p.1.2) e
      · exact ((W.bottomPigments_stack W' _).trans (congrArg _ el)).trans hy₀
      · simp only [F, el, eu, e₀]
        exact congrArg ([_] ++ ·) e₁

/-- Equal thicknesses give equal webs. -/
theorem modelWeb_congr {g g' : List ℕ} (e : g = g') (hg : isWeb g = true) (hg' : isWeb g' = true) :
    h.modelWeb hD r hg = h.modelWeb hD r hg' := by
  subst e
  rfl

/-- The colourings over a web are still histories with the top web written differently. -/
theorem HasReadings.cast {gl gt gt' : List ℕ} {hgl : isWeb gl = true} {hgt : isWeb gt = true}
    {hgt' : isWeb gt' = true} {P : List Step}
    {S : SlabFoam (h.modelWeb hD r hgl) (h.modelWeb hD r hgt')} (he : gt' = gt)
    (e : h.modelWeb hD r hgt' = h.modelWeb hD r hgt) (hS : h.HasReadings N hD r P S) :
    h.HasReadings N hD r P (e ▸ S) := by
  subst he
  exact hS

/-- The colouring of a web is read by one that is listed. -/
theorem exists_reading_bottom {g : List ℕ} (hg : isWeb g = true)
    {γ : Fin (h.modelWeb hD r hg).numEdges → Finset (Fin N)}
    (hγ : (h.modelWeb hD r hg).IsColouring γ) :
    ∃ idx μ, IsNaming idx ∧ (∀ i, idx i < 4) ∧
      D.ReadsEdges c idx (D.webColour (D.modelThickness c r g) γ) μ ∧ μ ∈ colourings g :=
  h.exists_readsEdges
    ((isPieceColouring_webColour_iff (h.isThinning_model hD r hg).choose_spec).2 hγ)
    (h.isThinning_model hD r hg).choose_spec
    (fun _ hk => h.modelThickness_edge r g hk (h.firstPiece_mem hk))
    (IsBraidWord.isWeb_spec hg).2.2.1

section Compare

variable {gl gt : List ℕ} {hgl : isWeb gl = true} {hgt : isWeb gt = true} {P P' : List Step}
  {S S' : SlabFoam (h.modelWeb hD r hgl) (h.modelWeb hD r hgt)}
  (hS : h.HasReadings N hD r P S) (hS' : h.HasReadings N hD r P' S')

include hS hS'

omit hS in
/-- Where one history of the second leads to a colouring, one colouring does. -/
theorem existsUnique_colouring
    (hone : ∀ μ ∈ colourings gl, ∀ hs ∈ histories P μ, ((histories P' μ).filter
      fun hs' => BraidModel.top μ hs' == BraidModel.top μ hs).length = 1)
    (hS : h.HasReadings N hD r P S) (y : Colouring N S.toFoam) :
    ∃! y', S'.bottomPigments y' = S.bottomPigments y ∧
      S'.topPigments y' = S.topPigments y := by
  have hγ := S.isColouring_bottomPigments y
  obtain ⟨idx, μ, hn, -, hμ, hmem⟩ := h.exists_reading_bottom hD r hgl hγ
  obtain ⟨f, hf, -, -⟩ := hS idx _ μ hn hγ hμ
  obtain ⟨f', hf', finj', fsurj'⟩ := hS' idx _ μ hn hγ hμ
  have hr := hf y rfl
  obtain ⟨hs', e⟩ := List.length_eq_one_iff.1 (hone μ hmem _ hr.mem)
  have hs'mem : hs' ∈ [hs'] := List.mem_cons_self
  rw [← e, List.mem_filter, beq_iff_eq] at hs'mem
  obtain ⟨y', hb, ey'⟩ := fsurj' hs' hs'mem.1
  have hr' := hf' y' hb
  rw [ey'] at hr'
  have htop := hr'.top
  rw [hs'mem.2] at htop
  refine ⟨y', ⟨hb, eq_of_readsEdges htop hr.top fun x hx => by
    rw [hr'.off x hx, hr.off x hx, hb]⟩, fun z hz => ?_⟩
  refine finj' z y' hz.1 hb ?_
  have hrz := hf' z hz.1
  have hzt : BraidModel.top μ (f' z) = BraidModel.top μ (f y) := by
    refine h.readsEdges_unique ?_ hr.top
    rw [← hz.2]
    exact hrz.top
  have : f' z ∈ [hs'] := by rw [← e, List.mem_filter, beq_iff_eq]; exact ⟨hrz.mem, hzt⟩
  rw [ey', List.mem_singleton.1 this]

/-- **Chains on which the model agrees have the same colour matrix.** -/
theorem colourMatrix_eq_of_agree (hP : P ≠ []) (hP' : P' ≠ [])
    (hw : ∀ t ∈ P, ∀ x ∈ t.walk, x.1 < 21) (hw' : ∀ t ∈ P', ∀ x ∈ t.walk, x.1 < 21)
    (hag : agree gl P P' = true) :
    SlabFoam.colourMatrix N S = SlabFoam.colourMatrix N S' := by
  classical
  simp only [agree, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hag
  choose F hF hFu using fun y => h.existsUnique_colouring hD r hS'
    (fun μ hμ => ((hag μ hμ).1.1)) hS y
  choose G hG hGu using fun y => h.existsUnique_colouring hD r hS
    (fun μ hμ => (hag μ hμ).1.2) hS' y
  let σ : Colouring N S.toFoam ≃ Colouring N S'.toFoam :=
    ⟨F, G, fun y => (hGu _ _ ⟨(hF y).1.symm, (hF y).2.symm⟩).symm,
      fun y => (hFu _ _ ⟨(hG y).1.symm, (hG y).2.symm⟩).symm⟩
  have data : ∀ y, ∃ idx μ hs hs', (∀ i, idx i < 4) ∧ sameData P P' μ hs hs' = true ∧
      h.IsReading hD r idx μ P S y hs ∧ h.IsReading hD r idx μ P' S' (σ y) hs' := by
    intro y
    have hγ := S.isColouring_bottomPigments y
    obtain ⟨idx, μ, hn, hidx, hμ, hmem⟩ := h.exists_reading_bottom hD r hgl hγ
    obtain ⟨f, hf, -, -⟩ := hS idx _ μ hn hγ hμ
    obtain ⟨f', hf', -, -⟩ := hS' idx _ μ hn hγ hμ
    have hr := hf y rfl
    have hr' := hf' (σ y) (hF y).1
    refine ⟨idx, μ, _, _, hidx, (hag μ hmem).2 _ hr.mem _ (List.mem_filter.2 ⟨hr'.mem, ?_⟩),
      hr, hr'⟩
    rw [beq_iff_eq]
    refine h.readsEdges_unique ?_ hr.top
    rw [← (hF y).2]
    exact hr'.top
  choose idx μ hs hs' hidx hsame hr hr' using data
  have arcs : ∀ y i j, ∃ R R', SlabFoam.HasArcs y i j R ∧ SlabFoam.HasArcs (σ y) i j R' ∧
      SlabFoam.IsArcPairing R R' := fun y i j => by
    obtain ⟨A, B, hR, hA, -, hc⟩ := (hr y).arcs i j
    obtain ⟨A', B', hR', hA', -, hc'⟩ := (hr' y).arcs i j
    obtain ⟨L, hL⟩ := Nat.exists_eq_succ_of_ne_zero (mt List.length_eq_zero_iff.1 hP)
    obtain ⟨L', hL'⟩ := Nat.exists_eq_succ_of_ne_zero (mt List.length_eq_zero_iff.1 hP')
    obtain ⟨hexit, hexit', hjoin⟩ := pairing_of_sameData hw
      (length_of_mem_histories (hr y).mem) hL hw' (length_of_mem_histories (hr' y).mem) hL'
      (hsame y) (hidx y i) (hidx y j)
    rw [hL] at hR hc
    rw [hL'] at hR' hc'
    exact ⟨_, _, hR, hR', SlabFoam.isArcPairing_of_contraction hc hc'
      (by rw [hA, hA']; simp only [σ, Equiv.coe_fn_mk, (hF y).1]) hexit hexit' hjoin⟩
  choose R R' hR hR' hp using arcs
  refine SlabFoam.colourMatrix_eq_of_pairing σ (fun y => (hF y).1) (fun y => (hF y).2)
    (fun y => by rw [(hr y).numerator, (hr' y).numerator]) (fun y i => ?_) (fun y i j => ?_)
    R R' hR hR' hp
  · rw [(hr y).mono i, (hr' y).mono i]
    exact (sameData_mono (hsame y) (hidx y i)).symm
  · rw [(hr y).bi i j, (hr' y).bi i j]
    exact (sameData_pair (hsame y) (hidx y i) (hidx y j)).1.symm

end Compare

/-- **Agreeing chains of the model have the same colour matrix.** -/
theorem colourMatrix_modelStack_eq {s s' : Step} {P P' : List Step} {g : List ℕ}
    (hP : chainFits (s :: P) g = true) (hP' : chainFits (s' :: P') g = true)
    (hb : ∀ t ∈ s :: P, ∃ x ∈ t.walk, x.2 = false)
    (hb' : ∀ t ∈ s' :: P', ∃ x ∈ t.walk, x.2 = false)
    (hag : agree g (s :: P) (s' :: P') = true) (he : lastWeb (s' :: P') g = lastWeb (s :: P) g)
    (e : h.modelWeb hD r (isWeb_lastWeb hP') = h.modelWeb hD r (isWeb_lastWeb hP)) :
    SlabFoam.colourMatrix N (h.modelStack hD r s P hP) =
      SlabFoam.colourMatrix N (e ▸ h.modelStack hD r s' P' hP') :=
  h.colourMatrix_eq_of_agree hD r (h.hasReadings_modelStack hD r P s hP hb)
    (HasReadings.cast h hD r he e (h.hasReadings_modelStack hD r P' s' hP' hb'))
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (lt_of_chainFits hP) (lt_of_chainFits hP') hag

end IsBraidWord

end DrawnDiagram

end GlFoam
