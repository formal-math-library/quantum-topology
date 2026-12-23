/-
The signs of a step of a diagram against those of its stage.
-/
import Canon.Lemmas.FoamCategories.Comparison.DiagramDegrees
import Canon.Lemmas.FoamCategories.Comparison.MirrorStates
import Canon.Lemmas.FoamCategories.Comparison.StageSteps

/-!
# The signs at the steps

The middle piece of the stage layer of a layer of a diagram carries its degree, the other pieces
none.  So the degrees of the pieces before it and, on the mirror diagram, those of the layers
before the layer differ by a constant, and with units at the steps of the layers the steps of the
diagram are those of the family of the stage with units at the pieces, in the order of the pieces.

* `FoamCat.stageIndex`: the stage layer of a layer.
* `FoamCat.degreeBefore_mirrorStateEquiv`: the degrees before a layer of the mirror diagram.
* `FoamCat.sum_degree_before_middlePiece`: the degrees before a middle piece.
* `FoamCat.exists_stepSigns`: **units and signs at the steps**.
-/

noncomputable section

namespace FoamCat

open ColouredKR Diagram.Layered

variable {n : ℕ}

/-- A sum before a member of an increasing sequence sees the earlier members only, if the others
contribute nothing. -/
theorem sum_filter_lt_strictMono {α β M : Type*} [Fintype α] [Fintype β] [LinearOrder α]
    [LinearOrder β] [AddCommMonoid M] {g : α → β} (hg : StrictMono g) (f : β → M)
    (hf : ∀ b, b ∉ Set.range g → f b = 0) (c : α) :
    ∑ b ∈ Finset.univ.filter (· < g c), f b = ∑ a ∈ Finset.univ.filter (· < c), f (g a) := by
  classical
  rw [← Finset.sum_image (f := f) fun a _ b _ e => hg.injective e]
  refine (Finset.sum_subset (fun b hb => ?_) fun b hb hb' => hf b ?_).symm
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    simpa [hg.lt_iff_lt] using ha
  · rintro ⟨a, rfl⟩
    exact hb' (Finset.mem_image.2 ⟨a, by simpa [hg.lt_iff_lt] using hb, rfl⟩)

/-- The states of a concatenation at a layer of the first part are those of the first part. -/
theorem stageStatesAppend_fst_apply {β : Sort*}
    (F : ∀ l : TokenLayer n, TokenLayer.State l → TokenLayer.State l → β) :
    ∀ (ls ls' : List (TokenLayer n)) (τ τ' : StageStates (ls ++ ls')) (i : Fin ls.length)
      (hi : (i : ℕ) < (ls ++ ls').length),
      F _ ((stageStatesAppend ls ls' τ).1 i) ((stageStatesAppend ls ls' τ').1 i) =
        F _ (τ ⟨i, hi⟩) (τ' ⟨i, hi⟩)
  | [], _, _, _, i, _ => i.elim0
  | _ :: _, _, _, _, ⟨0, _⟩, _ => rfl
  | _ :: ls, ls', τ, τ', ⟨j + 1, hj⟩, hi =>
    stageStatesAppend_fst_apply F ls ls' (fun i => τ i.succ) (fun i => τ' i.succ)
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ hi)

/-- The states of a concatenation at a layer of the second part are those of the second part. -/
theorem stageStatesAppend_snd_apply {β : Sort*}
    (F : ∀ l : TokenLayer n, TokenLayer.State l → TokenLayer.State l → β) :
    ∀ (ls ls' : List (TokenLayer n)) (τ τ' : StageStates (ls ++ ls')) (i : Fin ls'.length)
      (hi : (i : ℕ) + ls.length < (ls ++ ls').length),
      F _ ((stageStatesAppend ls ls' τ).2 i) ((stageStatesAppend ls ls' τ').2 i) =
        F _ (τ ⟨i + ls.length, hi⟩) (τ' ⟨i + ls.length, hi⟩)
  | [], _, _, _, _, _ => rfl
  | _ :: ls, ls', τ, τ', i, hi =>
    stageStatesAppend_snd_apply F ls ls' (fun i => τ i.succ) (fun i => τ' i.succ) i
      (Nat.lt_of_succ_lt_succ hi)

/-- A layer has tokens. -/
theorem length_layerTokens_pos (s : ℕ) : ∀ l : LinkLayer n, 0 < (layerTokens s l).length
  | (_, .inl f, _) => f.elim
  | (_, .inr (.inl _), _) => by simp [layerTokens]
  | (_, .inr (.inr (.inl _)), _) => by simp [layerTokens]
  | (_, .inr (.inr (.inr _)), _) => by simp [layerTokens]

/-- The stage layer of a layer: the first of its tokens' layers. -/
def stageIndex (s : ℕ) : ∀ ls : List (LinkLayer n), Fin ls.length → Fin (stageLayers s ls).length
  | l :: ls, ⟨0, _⟩ =>
    ⟨0, by have := length_layerTokens_pos s l; simp [stageLayers]; omega⟩
  | l :: ls, ⟨c + 1, hc⟩ =>
    ⟨stageIndex s ls ⟨c, Nat.lt_of_succ_lt_succ hc⟩ + (layerTokens s l).length, by
      have := (stageIndex s ls ⟨c, Nat.lt_of_succ_lt_succ hc⟩).isLt
      simp [stageLayers] at this ⊢
      omega⟩

/-- The stage layers keep the order of the layers. -/
theorem strictMono_stageIndex (s : ℕ) : ∀ ls : List (LinkLayer n), StrictMono (stageIndex s ls)
  | [] => fun a => a.elim0
  | l :: ls => fun
    | ⟨0, _⟩, ⟨0, _⟩, h => absurd h (lt_irrefl _)
    | ⟨_ + 1, _⟩, ⟨0, _⟩, h => absurd h (Nat.not_lt_zero _)
    | ⟨0, _⟩, ⟨d + 1, _⟩, _ => by
      show 0 < _ + _
      have := length_layerTokens_pos s l
      omega
    | ⟨c + 1, hc⟩, ⟨d + 1, hd⟩, h => Nat.add_lt_add_right
        (strictMono_stageIndex s ls (a := ⟨c, Nat.lt_of_succ_lt_succ hc⟩)
          (b := ⟨d, Nat.lt_of_succ_lt_succ hd⟩) (Nat.lt_of_succ_lt_succ h)) _

/-- The tokens of a layer other than the first have one state and no degree, and the first
carries the state. -/
theorem layerStateEquiv_apply (s : ℕ) (l : LinkLayer n) (hl : IsForwardLayer l)
    (t t' : LayerState l) :
    let i₀ : Fin (layerTokens s l).length := ⟨0, length_layerTokens_pos s l⟩
    (∀ i ≠ i₀, layerStateEquiv s l t i = layerStateEquiv s l t' i ∧
        TokenLayer.crossingDegree _ (layerStateEquiv s l t i) = 0) ∧
      (layerStateEquiv s l t i₀ = layerStateEquiv s l t' i₀ → t = t') ∧
      TokenLayer.crossingDegree _ (layerStateEquiv s l t i₀) =
        -layerDegree l t + (layerConstants 0 l).1 := by
  intro i₀
  have hoff : ∀ i ≠ i₀, layerStateEquiv s l t i = layerStateEquiv s l t' i ∧
      TokenLayer.crossingDegree _ (layerStateEquiv s l t i) = 0 := by
    have h0 := sum_layerStateEquiv (fun l t => (TokenLayer.crossingDegree l t).natAbs)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) s l t
    obtain ⟨p, g | z | z | ⟨x, y, over⟩, q⟩ := l
    · exact g.elim
    · exact fun i _ => ⟨rfl, Int.natAbs_eq_zero.1 (Finset.sum_eq_zero_iff.1 h0 i
        (Finset.mem_univ i))⟩
    · exact fun i _ => ⟨rfl, Int.natAbs_eq_zero.1 (Finset.sum_eq_zero_iff.1 h0 i
        (Finset.mem_univ i))⟩
    · intro i hi
      exact absurd (Fin.ext (by have := i.isLt; simp [layerTokens] at this; simpa [i₀] using this))
        hi
  refine ⟨hoff, fun h => (layerStateEquiv s l).injective (funext fun i => ?_), ?_⟩
  · by_cases hi : i = i₀
    · subst hi
      exact h
    · exact (hoff i hi).1
  · refine (Eq.symm ?_).trans (sum_layerShifts 0 l hl s t).1
    exact Finset.sum_eq_single i₀ (fun i _ hi => (hoff i hi).2) (by simp)

/-- The states of the tokens of a diagram: at the stage layer of a layer its state and degree, up
to a constant, elsewhere nothing. -/
theorem diagramStateEquiv_apply (s : ℕ) : ∀ (ls : List (LinkLayer n)),
    (∀ l ∈ ls, IsForwardLayer l) → ∀ σ σ' : PathState ls,
    (∀ i, i ∉ Set.range (stageIndex s ls) →
        diagramStateEquiv s ls σ i = diagramStateEquiv s ls σ' i ∧
          TokenLayer.crossingDegree _ (diagramStateEquiv s ls σ i) = 0) ∧
      (∀ c, diagramStateEquiv s ls σ (stageIndex s ls c) =
          diagramStateEquiv s ls σ' (stageIndex s ls c) ↔ σ c = σ' c) ∧
      ∀ c : Fin ls.length,
        TokenLayer.crossingDegree _ (diagramStateEquiv s ls σ (stageIndex s ls c)) =
          -layerDegree _ (σ c) + (layerConstants 0 ls[(c : ℕ)]).1
  | [], _, _, _ => ⟨fun i => i.elim0, fun c => c.elim0, fun c => c.elim0⟩
  | l :: ls, hf, σ, σ' => by
    have e : ∀ σ : PathState (l :: ls), stageStatesAppend (layerTokens s l) (stageLayers s ls)
        (diagramStateEquiv s (l :: ls) σ) =
        (layerStateEquiv s l (σ ⟨0, Nat.succ_pos _⟩),
          diagramStateEquiv s ls fun i => σ i.succ) :=
      fun σ => Equiv.apply_symm_apply _ _
    obtain ⟨h₁, h₂, h₃⟩ := layerStateEquiv_apply s l (hf l List.mem_cons_self)
      (σ ⟨0, Nat.succ_pos _⟩) (σ' ⟨0, Nat.succ_pos _⟩)
    obtain ⟨k₁, k₂, k₃⟩ := diagramStateEquiv_apply s ls
      (fun l' h' => hf l' (List.mem_cons_of_mem l h')) (fun i => σ i.succ) fun i => σ' i.succ
    have hlen : (stageLayers s (l :: ls)).length =
        (layerTokens s l).length + (stageLayers s ls).length := by simp [stageLayers]
    refine ⟨fun i hi => ?_, fun c => ?_, fun c => ?_⟩
    · obtain ⟨i, hil⟩ := i
      by_cases hlt : i < (layerTokens s l).length
      · have hne : (⟨i, hlt⟩ : Fin (layerTokens s l).length) ≠ ⟨0, length_layerTokens_pos s l⟩ :=
          fun h => hi ⟨⟨0, Nat.succ_pos _⟩, Fin.ext (Fin.ext_iff.1 h).symm⟩
        have E := stageStatesAppend_fst_apply (fun l t t' => t = t' ∧
          TokenLayer.crossingDegree l t = 0) (layerTokens s l) (stageLayers s ls)
          (diagramStateEquiv s (l :: ls) σ) (diagramStateEquiv s (l :: ls) σ') ⟨i, hlt⟩ hil
        rw [e, e] at E
        exact E.mp (h₁ _ hne)
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + (layerTokens s l).length :=
          ⟨i - (layerTokens s l).length, by omega⟩
        have hj : j < (stageLayers s ls).length := by omega
        have E := stageStatesAppend_snd_apply (fun l t t' => t = t' ∧
          TokenLayer.crossingDegree l t = 0) (layerTokens s l) (stageLayers s ls)
          (diagramStateEquiv s (l :: ls) σ) (diagramStateEquiv s (l :: ls) σ') ⟨j, hj⟩ hil
        rw [e, e] at E
        exact E.mp (k₁ ⟨j, hj⟩ fun ⟨c, hc⟩ => hi ⟨c.succ, Fin.ext
          (congrArg (fun z : Fin (stageLayers s ls).length =>
            (z : ℕ) + (layerTokens s l).length) hc)⟩)
    · obtain ⟨_ | c, hc⟩ := c
      · have E := stageStatesAppend_fst_apply (fun l t t' => t = t') (layerTokens s l)
          (stageLayers s ls)
          (diagramStateEquiv s (l :: ls) σ) (diagramStateEquiv s (l :: ls) σ')
          ⟨0, length_layerTokens_pos s l⟩ (stageIndex s (l :: ls) ⟨0, hc⟩).isLt
        rw [e, e] at E
        exact (Iff.of_eq E).symm.trans ⟨h₂, fun h => by rw [show σ ⟨0, Nat.succ_pos _⟩ =
          σ' ⟨0, Nat.succ_pos _⟩ from h]⟩
      · have E := stageStatesAppend_snd_apply (fun l t t' => t = t') (layerTokens s l)
          (stageLayers s ls)
          (diagramStateEquiv s (l :: ls) σ) (diagramStateEquiv s (l :: ls) σ')
          (stageIndex s ls ⟨c, Nat.lt_of_succ_lt_succ hc⟩)
          (stageIndex s (l :: ls) ⟨c + 1, hc⟩).isLt
        rw [e, e] at E
        exact (Iff.of_eq E).symm.trans (k₂ ⟨c, _⟩)
    · obtain ⟨_ | c, hc⟩ := c
      · have E := stageStatesAppend_fst_apply (fun l t _ => TokenLayer.crossingDegree l t)
          (layerTokens s l) (stageLayers s ls)
          (diagramStateEquiv s (l :: ls) σ) (diagramStateEquiv s (l :: ls) σ)
          ⟨0, length_layerTokens_pos s l⟩ (stageIndex s (l :: ls) ⟨0, hc⟩).isLt
        rw [e] at E
        exact E.symm.trans h₃
      · have E := stageStatesAppend_snd_apply (fun l t _ => TokenLayer.crossingDegree l t)
          (layerTokens s l) (stageLayers s ls)
          (diagramStateEquiv s (l :: ls) σ) (diagramStateEquiv s (l :: ls) σ)
          (stageIndex s ls ⟨c, Nat.lt_of_succ_lt_succ hc⟩)
          (stageIndex s (l :: ls) ⟨c + 1, hc⟩).isLt
        rw [e] at E
        exact E.symm.trans (k₃ ⟨c, _⟩)

/-- The mirror of a layer at a tuple has the opposite degree. -/
theorem layerDegree_mirrorStateEquiv : ∀ (ls : List (LinkLayer n)) (σ : PathState ls)
    (c : Fin ls.length) (hc : (c : ℕ) < (ls.map mirrorLayer).length),
    layerDegree _ (mirrorStateEquiv ls σ ⟨c, hc⟩) = -layerDegree _ (σ c)
  | [], _, c, _ => c.elim0
  | l :: _, σ, ⟨0, _⟩, _ => layerDegree_layerMirrorEquiv l (σ ⟨0, Nat.succ_pos _⟩)
  | _ :: ls, σ, ⟨c + 1, hc⟩, hc' => layerDegree_mirrorStateEquiv ls (fun i => σ i.succ)
      ⟨c, Nat.lt_of_succ_lt_succ hc⟩ (Nat.lt_of_succ_lt_succ hc')

/-- Mirrored tuples agree at a layer exactly when the tuples do. -/
theorem mirrorStateEquiv_apply_eq_iff : ∀ (ls : List (LinkLayer n)) (σ σ' : PathState ls)
    (c : Fin ls.length) (hc : (c : ℕ) < (ls.map mirrorLayer).length),
    mirrorStateEquiv ls σ ⟨c, hc⟩ = mirrorStateEquiv ls σ' ⟨c, hc⟩ ↔ σ c = σ' c
  | [], _, _, c, _ => c.elim0
  | l :: _, _, _, ⟨0, _⟩, _ => (layerMirrorEquiv l).injective.eq_iff
  | _ :: ls, σ, σ', ⟨c + 1, hc⟩, hc' => mirrorStateEquiv_apply_eq_iff ls (fun i => σ i.succ)
      (fun i => σ' i.succ) ⟨c, Nat.lt_of_succ_lt_succ hc⟩ (Nat.lt_of_succ_lt_succ hc')

/-- **The degrees before a layer of the mirror diagram** are the opposite ones. -/
theorem degreeBefore_mirrorStateEquiv (ls : List (LinkLayer n)) (σ : PathState ls)
    (c : Fin ls.length) (hc : (c : ℕ) < (ls.map mirrorLayer).length) :
    degreeBefore (mirrorStateEquiv ls σ) ⟨c, hc⟩ = -degreeBefore σ c := by
  rw [degreeBefore, degreeBefore, ← Finset.sum_neg_distrib]
  refine (Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun d => ?_).symm
  simp only [finCongr_apply, Fin.lt_def, Fin.val_cast]
  split_ifs
  · exact (layerDegree_mirrorStateEquiv ls σ d _).symm
  · exact neg_zero

/-- A stage of a forward diagram has a tuple of states that fits. -/
theorem exists_fitting_stageLayers (s : ℕ) (ls : List (LinkLayer n))
    (hfw : ∀ l ∈ ls, IsForwardLayer l) : ∀ i : Fin (stageLayers s ls).length,
    ∃ t : TokenLayer.State (stageLayers s ls)[(i : ℕ)], TokenLayer.Fitting _ t := by
  have hb : ∀ l : LinkLayer n, ∃ t : LayerState l, StateBounded l t := by
    intro l
    obtain ⟨p, g | z | z | ⟨x, y, over⟩, q⟩ := l
    · exact g.elim
    · exact ⟨(), trivial⟩
    · exact ⟨(), trivial⟩
    · refine ⟨⟨⟨x.colour - y.colour, by omega⟩, ?_⟩, ?_⟩
      · show x.colour ≤ y.colour + (x.colour - y.colour)
        omega
      · show y.colour + (x.colour - y.colour) ≤ n
        have := x.colour_lt
        have := y.colour_lt
        omega
  choose t ht using hb
  exact fun i => ⟨_, (fitting_diagramStateEquiv s ls hfw fun c => t _).2 (fun c => ht _) i⟩

/-- Middle pieces keep the order of their layers. -/
theorem strictMono_middlePiece {ls : List (TokenLayer n)} :
    StrictMono (middlePiece : Fin ls.length → Fin (pieceCount ls)) := fun c _ hc => by
  show finSigmaFinEquiv (n := fun i : Fin ls.length =>
      ls[(i : ℕ)].1.length + (ls[(i : ℕ)].2.2.length + 1))
    ⟨c, _⟩ < finSigmaFinEquiv _
  exact (finSigmaFinEquiv_lt_iff _ _).2 (Or.inl hc)

variable {u v : List (Option (Strand n))} {s : ℕ} {ls : List (LinkLayer n)}
  (h : IsTokenPath u (stageLayers s ls) v) (hL : 0 < (stageLayers s ls).length)
  (hf : ∀ i : Fin (stageLayers s ls).length,
    ∃ t : TokenLayer.State (stageLayers s ls)[(i : ℕ)], TokenLayer.Fitting _ t)
  (hfw : ∀ l ∈ ls, IsForwardLayer l) (k : Type) [CommRing k] (N : ℕ)

/-- A tuple of states of the diagram as one of the pieces of its stage. -/
abbrev stageTuple (σ : PathState ls) : ∀ l, (stagePlaces h hL hf k N l).State :=
  stageStateEquiv h hL hf k N (diagramStateEquiv s ls σ)

/-- The middle piece of the stage layer of a layer. -/
abbrev stageMiddle (c : Fin ls.length) : Fin (pieceCount (stageLayers s ls)) :=
  middlePiece (stageIndex s ls c)

include hfw

/-- A piece that is not the middle of the stage layer of a layer has one state and no degree; at
such a middle the degree is that of the layer, up to a constant, and the state determines that of
the layer. -/
theorem stageTuple_apply (σ σ' : PathState ls) :
    (∀ l, l ∉ Set.range (stageMiddle (s := s) (ls := ls)) →
        stageTuple h hL hf k N σ l = stageTuple h hL hf k N σ' l ∧
          (stagePlaces h hL hf k N l).degree (stageTuple h hL hf k N σ l) = 0) ∧
      ∀ c, (stagePlaces h hL hf k N (stageMiddle c)).degree
          (stageTuple h hL hf k N σ (stageMiddle c)) =
        -layerDegree _ (σ c) + (layerConstants 0 ls[(c : ℕ)]).1 ∧
        (stageTuple h hL hf k N σ (stageMiddle c) = stageTuple h hL hf k N σ' (stageMiddle c) ↔
          σ c = σ' c) := by
  let L := stageLayers s ls
  let D := diagramStateEquiv s ls
  obtain ⟨d₁, d₂, d₃⟩ := diagramStateEquiv_apply s ls hfw σ σ'
  let st : StageStates L → ∀ x, (stagePieceAt h hL hf k N x).State := fun τ x =>
    TokenLayer.pieceState N _ _ x.2 (pieceMark h hL x) (colour_pieceMark h hL hf x) (τ x.1)
  refine ⟨fun l hl => ?_, fun c => ?_⟩
  · have key : ∀ x : StagePieceIndex L, stagePieceEquiv L l = x →
        st (D σ) x = st (D σ') x ∧ (stagePieceAt h hL hf k N x).degree (st (D σ) x) = 0 := by
      rintro ⟨i, j⟩ hx
      rcases j with a | b | ⟨⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · have hi : i ∉ Set.range (stageIndex s ls) := by
          rintro ⟨c, rfl⟩
          exact hl ⟨c, ((Equiv.symm_apply_eq _).2 hx.symm)⟩
        exact ⟨by dsimp only [st, D]; exact congrArg _ (d₁ i hi).1,
          (TokenLayer.degree_pieceState N _ _ _ _ _).trans (d₁ i hi).2⟩
    exact key _ rfl
  · have key : ∀ x : StagePieceIndex L, x = ⟨stageIndex s ls c, .inr (.inr ())⟩ →
        (stagePieceAt h hL hf k N x).degree (st (D σ) x) =
            -layerDegree _ (σ c) + (layerConstants 0 ls[(c : ℕ)]).1 ∧
          (st (D σ) x = st (D σ') x ↔ σ c = σ' c) := by
      rintro x rfl
      refine ⟨(TokenLayer.degree_pieceState N _ _ _ _ _).trans (d₃ c), ?_⟩
      refine ⟨fun e => (d₂ c).1 ?_, fun e => by
        dsimp only [st, D]
        exact congrArg _ ((d₂ c).2 e)⟩
      refine (TokenLayer.pieceStatesEquiv (k := k) N
        (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u L)).toRingHom
        _ (fun j => pieceMark h hL ⟨stageIndex s ls c, j⟩)
        (fun j => colour_pieceMark h hL hf ⟨stageIndex s ls c, j⟩)).injective (funext fun j => ?_)
      rcases j with a | b | ⟨⟩
      · rfl
      · rfl
      · exact e
    exact key _ (Equiv.apply_symm_apply _ _)

/-- **The degrees before a middle piece** are those of the layers before, up to a constant. -/
theorem sum_degree_before_middlePiece (σ : PathState ls) (c : Fin ls.length) :
    ∑ l ∈ Finset.univ.filter (· < stageMiddle (s := s) c),
        (stagePlaces h hL hf k N l).degree (stageTuple h hL hf k N σ l) =
      -degreeBefore σ c +
        ∑ d ∈ Finset.univ.filter (· < c), (layerConstants 0 ls[(d : ℕ)]).1 := by
  rw [sum_filter_lt_strictMono (g := stageMiddle (s := s) (ls := ls))
    (strictMono_middlePiece.comp (strictMono_stageIndex s ls)) _
    fun l hl => ((stageTuple_apply h hL hf hfw k N σ σ).1 l hl).2]
  simp only [((stageTuple_apply h hL hf hfw k N σ σ).2 _).1, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, degreeBefore, Finset.sum_filter]

/-- **The signs at the steps.**  From units at the steps of the layers of a diagram there are
units at the steps of the pieces of its stage, taken in their order, that give the units times the
sign of the degrees before the layer of the mirror diagram and that of the degrees before the
piece. -/
theorem exists_stepSigns (w : ∀ c : Fin ls.length,
      LayerState ls[(c : ℕ)] → LayerState ls[(c : ℕ)] → kˣ) :
    ∃ (u : ∀ l, (stagePlaces h hL hf k N l).State → (stagePlaces h hL hf k N l).State → kˣ)
      (r : (∀ l, (stagePlaces h hL hf k N l).State) →
        (∀ l, (stagePlaces h hL hf k N l).State) → k),
      (∀ t t' : ∀ l, (stagePlaces h hL hf k N l).State, ∀ i, (∀ l ≠ i, t' l = t l) →
        (stagePlaces h hL hf k N i).degree (t' i) = (stagePlaces h hL hf k N i).degree (t i) + 1 →
          r t t' = (u i (t i) (t' i) : k) * ((Int.negOnePow
            ((∑ l ∈ Finset.univ.filter (fun l : Fin (pieceCount (stageLayers s ls)) =>
                (l : ℕ) < (i : ℕ)), (stagePlaces h hL hf k N l).degree (t l)) +
              ∑ l ∈ Finset.univ.filter (· < i), (stagePlaces h hL hf k N l).degree (t l)) : ℤ) :
            k)) ∧
      ∀ (σ σ' : PathState ls) (c : Fin ls.length), (∀ d ≠ c, σ' d = σ d) →
        layerDegree _ (σ c) = layerDegree _ (σ' c) + 1 →
          r (stageTuple h hL hf k N σ) (stageTuple h hL hf k N σ') =
            (w c (σ c) (σ' c) : k) * ((Int.negOnePow (-degreeBefore σ c +
              ∑ l ∈ Finset.univ.filter (· < stageMiddle (s := s) c),
                (stagePlaces h hL hf k N l).degree (stageTuple h hL hf k N σ l)) : ℤ) : k) := by
  classical
  let q := stagePlaces h hL hf k N
  let S : PathState ls ≃ ∀ l, (q l).State :=
    (diagramStateEquiv s ls).trans (stageStateEquiv h hL hf k N)
  let z : ∀ l, (q l).State := S fun c => by
    obtain ⟨p, g | x | x | ⟨x, y, over⟩, o⟩ := ls[(c : ℕ)]
    · exact g.elim
    · exact ()
    · exact ()
    · exact ⟨⟨x.colour, Nat.lt_succ_self _⟩, Nat.le_add_left _ _⟩
  let dec : ∀ c : Fin ls.length, (q (stageMiddle c)).State → LayerState ls[(c : ℕ)] :=
    fun c t => S.symm (Function.update z (stageMiddle c) t) c
  have hdec : ∀ σ c, dec c (S σ (stageMiddle c)) = σ c := fun σ c => by
    have e := ((stageTuple_apply h hL hf hfw k N
      (S.symm (Function.update z (stageMiddle c) (S σ (stageMiddle c)))) σ).2 c).2
    exact e.1 ((congrFun (S.apply_symm_apply _) _).trans (Function.update_self _ _ _))
  let C : Fin ls.length → ℤ := fun c =>
    ∑ d ∈ Finset.univ.filter (· < c), (layerConstants 0 ls[(d : ℕ)]).1
  let ε : Fin ls.length → kˣ := fun c =>
    Units.map (Int.castRingHom k).toMonoidHom (C c).negOnePow
  have hg : Function.Injective (stageMiddle (s := s) (ls := ls)) :=
    (strictMono_middlePiece.comp (strictMono_stageIndex s ls)).injective
  let u : ∀ l, (q l).State → (q l).State → kˣ := fun l t t' =>
    if hl : ∃ c, stageMiddle c = l then
      w hl.choose (dec _ (cast (congrArg (fun l => (q l).State) hl.choose_spec.symm) t))
        (dec _ (cast (congrArg (fun l => (q l).State) hl.choose_spec.symm) t')) * ε hl.choose
    else 1
  have hu : ∀ σ σ' c, u (stageMiddle c) (S σ (stageMiddle c)) (S σ' (stageMiddle c)) =
      w c (σ c) (σ' c) * ε c := fun σ σ' c => by
    have key : ∀ c₀ (e : stageMiddle (s := s) c₀ = stageMiddle c),
        w c₀ (dec c₀ (cast (congrArg (fun l => (q l).State) e.symm) (S σ (stageMiddle c))))
          (dec c₀ (cast (congrArg (fun l => (q l).State) e.symm) (S σ' (stageMiddle c)))) * ε c₀ =
            w c (σ c) (σ' c) * ε c := by
      intro c₀ e
      obtain rfl := hg e
      rw [cast_eq, cast_eq, hdec, hdec]
    simp only [u, dif_pos (⟨c, rfl⟩ : ∃ c', stageMiddle (s := s) c' = stageMiddle c)]
    exact key _ (⟨c, rfl⟩ : ∃ c', stageMiddle (s := s) c' = stageMiddle c).choose_spec
  let r : (∀ l, (q l).State) → (∀ l, (q l).State) → k := fun t t' =>
    if hs : ∃ i, (∀ l ≠ i, t' l = t l) ∧ (q i).degree (t' i) = (q i).degree (t i) + 1 then
      u hs.choose (t hs.choose) (t' hs.choose) else 0
  have hr : ∀ t t' : ∀ l, (q l).State, ∀ i, (∀ l ≠ i, t' l = t l) →
      (q i).degree (t' i) = (q i).degree (t i) + 1 → r t t' = u i (t i) (t' i) := by
    intro t t' i hl hi
    have hs : ∃ i, (∀ l ≠ i, t' l = t l) ∧ (q i).degree (t' i) = (q i).degree (t i) + 1 :=
      ⟨i, hl, hi⟩
    obtain ⟨h₁, h₂⟩ := hs.choose_spec
    obtain rfl : hs.choose = i := by
      by_contra hne
      rw [h₁ i (Ne.symm hne)] at hi
      omega
    simp only [r, dif_pos hs]
  refine ⟨u, r, fun t t' i hl hi => ?_, fun σ σ' c hd hstep => ?_⟩
  · rw [hr t t' i hl hi, Finset.filter_congr (q := (· < i)) fun _ _ => Fin.lt_def.symm,
      ← two_mul, Int.negOnePow_two_mul, Units.val_one, Int.cast_one, mul_one]
  · obtain ⟨hoff, hmid⟩ := stageTuple_apply h hL hf hfw k N σ' σ
    have hdeg := ((stageTuple_apply h hL hf hfw k N σ σ).2 c).1
    have hne : ∀ l ≠ stageMiddle (s := s) c, S σ' l = S σ l := fun l hl => by
      by_cases hm : l ∈ Set.range (stageMiddle (s := s) (ls := ls))
      · obtain ⟨d, rfl⟩ := hm
        exact (hmid d).2.2 (hd d fun e => hl (by rw [e]))
      · exact (hoff l hm).1
    refine (hr (S σ) (S σ') (stageMiddle c) hne ?_).trans ?_
    · refine (hmid c).1.trans (Eq.trans ?_ (congrArg (· + 1) hdeg.symm))
      omega
    rw [hu, sum_degree_before_middlePiece h hL hf hfw k N σ c, Units.val_mul]
    refine congrArg (_ * ·) (congrArg (fun z : ℤˣ => ((z : ℤ) : k)) ?_)
    refine (Int.negOnePow_eq_iff _ _).2 ⟨degreeBefore σ c, ?_⟩
    ring

end FoamCat

end
