/-
Chains with given junctions.
-/
import Canon.Lemmas.LatticeConjectures.Modular.HexagonGaps
import Canon.Lemmas.LatticeConjectures.Modular.SheetValue

/-!
# Chains with given junctions

A chain on a word without repetitions is determined by its junctions, and junctions whose labels
follow one another along the word make a chain. The junctions of a concatenated chain, and of the
chain round a sheet, are those of the parts; those of a mirrored part are flipped.

## Main definitions and results

* `LatticeConjectures.Modular.HasJunctions`: the junctions of a chain.
* `LatticeConjectures.Modular.exists_hasJunctions`: chains from junctions along a path.
* `LatticeConjectures.Modular.hasJunctions_sheetChain`: the junctions round a sheet.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u w

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- Junctions with equal parts come from the steps of those parts. -/
theorem exists_step_eq {q : M × Bool} {g h : M} : ∀ J : Junction T, J.1 = q → J.2.1 = g →
    J.2.2.1 = h → ∃ φ : Step T q g h, (⟨q, g, h, φ⟩ : Junction T) = J
  | ⟨_, _, _, φ⟩, rfl, rfl, rfl => ⟨φ, rfl⟩

variable {α : Type w} {pt : α → M × Bool}

section Path

variable {G : Type*} {lf rt : α → G}

/-- A path may be read with other functions that agree along the word. -/
theorem IsGapPath.congr_fun {lf' rt' : α → G} : ∀ {l : List α} {g h : G},
    IsGapPath lf rt l g h → (∀ x ∈ l, lf x = lf' x) → (∀ x ∈ l, rt x = rt' x) →
      IsGapPath lf' rt' l g h
  | [], _, _, hp, _, _ => hp
  | a :: _, _, _, hp, hl, hr =>
    ⟨(hl a List.mem_cons_self).symm.trans hp.1,
      hr a List.mem_cons_self ▸ hp.2.congr_fun (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        fun x hx => hr x (List.mem_cons_of_mem _ hx)⟩

/-- A path along the images of points. -/
theorem IsGapPath.map_points {β : Type*} {lf' rt' : β → G} (f : α → β) : ∀ {l : List α} {g h : G},
    IsGapPath (lf' ∘ f) (rt' ∘ f) l g h → IsGapPath lf' rt' (l.map f) g h
  | [], _, _, hp => hp
  | _ :: _, _, _, hp => ⟨hp.1, hp.2.map_points f⟩

/-- A path along numbered points numbers its gaps. -/
theorem IsGapPath.exists_gaps : ∀ {n : ℕ} {f : Fin n → α} {g h : G},
    IsGapPath lf rt ((List.finRange n).map f) g h →
      ∃ G' : Fin (n + 1) → G, G' 0 = g ∧ G' (Fin.last n) = h ∧
        (∀ i, lf (f i) = G' i.castSucc) ∧ ∀ i, rt (f i) = G' i.succ
  | 0, _, g, _, hp => ⟨fun _ => g, rfl, hp, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, f, g, h, hp => by
    rw [List.finRange_succ, List.map_cons, List.map_map] at hp
    obtain ⟨G', h0, hlast, hl, hr⟩ := hp.2.exists_gaps (n := n)
    refine ⟨Fin.cons g G', Fin.cons_zero _ _, ?_, Fin.cases ?_ fun i => ?_,
      Fin.cases ?_ fun i => ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, hlast]
    · simpa using hp.1
    · rw [← Fin.succ_castSucc, Fin.cons_succ]
      exact hl i
    · simpa using h0.symm
    · rw [Fin.cons_succ]
      exact hr i

end Path

variable [DecidableEq α]

/-- The junctions of a chain at the points of its word. -/
def HasJunctions {l : List α} {g h : M} (c : Chain T pt l g h) (J : α → Junction T) : Prop :=
  ∀ x ∈ l, junctionAt c x = some (J x)

/-- A junction of a chain is at its point. -/
theorem fst_of_junctionAt : ∀ {l : List α} {g h : M} {c : Chain T pt l g h} {x : α}
    {J : Junction T}, junctionAt c x = some J → J.1 = pt x
  | [], _, _, _, _, _, hJ => by simp [junctionAt] at hJ
  | a :: _, _, _, ⟨_, _, c⟩, x, J, hJ => by
    simp only [junctionAt] at hJ
    split_ifs at hJ with hx
    · rw [hx, ← Option.some.inj hJ]
    · exact fst_of_junctionAt hJ

/-- **Junctions along a path make a chain.** -/
theorem exists_hasJunctions {l : List α} {g h : M} (J : α → Junction T)
    (hJ : ∀ x ∈ l, (J x).1 = pt x)
    (hp : IsGapPath (fun x => (J x).2.1) (fun x => (J x).2.2.1) l g h) :
    ∃ c : Chain T pt l g h, HasJunctions c J := by
  choose φ hφ using fun x hx => exists_step_eq (q := pt x) (J x) (hJ x hx) rfl rfl
  exact ⟨pathChain _ _ φ hp, fun x hx => by rw [junctionAt_pathChain _ _ φ hp hx, hφ x hx]⟩

/-- The labels of the junctions of a chain follow one another. -/
theorem HasJunctions.isGapPath {l : List α} (hl : l.Nodup) {g h : M} {c : Chain T pt l g h}
    {J : α → Junction T} (hc : HasJunctions c J) :
    IsGapPath (fun x => (J x).2.1) (fun x => (J x).2.2.1) l g h :=
  (isGapPath_chain hl c).congr_fun (fun x hx => by simp [leftLabel, hc x hx])
    fun x hx => by simp [rightLabel, hc x hx]

/-- The junctions determine the chain. -/
theorem HasJunctions.unique {l : List α} (hl : l.Nodup) {g h : M} {c c' : Chain T pt l g h}
    {J : α → Junction T} (hc : HasJunctions c J) (hc' : HasJunctions c' J) : c = c' :=
  chain_ext c c' hl fun x hx => (hc x hx).trans (hc' x hx).symm

/-- The junctions of a concatenated chain. -/
theorem hasJunctions_chainAppend {l₁ l₂ : List α} (hl : (l₁ ++ l₂).Nodup) {g k h : M}
    (c : Chain T pt l₁ g k) (d : Chain T pt l₂ k h) (J : α → Junction T) :
    HasJunctions (chainAppend T pt l₁ l₂ g h ⟨k, c, d⟩) J ↔
      HasJunctions c J ∧ HasJunctions d J := by
  simp only [HasJunctions, List.mem_append, junctionAt_chainAppend]
  refine ⟨fun hJ => ⟨fun x hx => ?_, fun x hx => ?_⟩, fun hJ x hx => ?_⟩
  · simpa [hx] using hJ x (Or.inl hx)
  · have hx' : x ∉ l₁ := fun h' => (List.nodup_append.1 hl).2.2 _ h' _ hx rfl
    simpa [hx'] using hJ x (Or.inr hx)
  · by_cases h₁ : x ∈ l₁
    · rw [if_pos h₁]; exact hJ.1 x h₁
    · rw [if_neg h₁]; exact hJ.2 x (hx.resolve_left h₁)

section Mirror

variable {ρ : α → α} (hρ : ∀ a, pt (ρ a) = opposite (pt a))

/-- Beside the mirrored points a mirrored chain is the chain it continues. -/
theorem junctionAt_chainMirrorOnto_of_notMem : ∀ {w : List α} {g h : M} (c : Chain T pt w g h)
    {acc : List α} {k : M} (x : Chain T pt acc g k) {z : α}, z ∉ w.map ρ →
      junctionAt (chainMirrorOnto hρ c x) z = junctionAt x z
  | [], _, _, ⟨⟨⟩, hk⟩, _, _, _, _, _ => by
    subst hk
    rfl
  | a :: w, g, h, ⟨k', φ, c⟩, acc, k, x, z, hz => by
    simp only [List.map_cons, List.mem_cons, not_or] at hz
    refine (junctionAt_chainMirrorOnto_of_notMem c (acc := ρ a :: acc) _ hz.2).trans ?_
    exact if_neg hz.1

/-- At the mirrored points the junctions are flipped. -/
theorem junctionAt_chainMirrorOnto (hinj : Function.Injective ρ) :
    ∀ {w : List α} {g h : M} (c : Chain T pt w g h), w.Nodup → ∀ {acc : List α} {k : M}
      (x : Chain T pt acc g k) {z : α}, z ∈ w →
      junctionAt (chainMirrorOnto hρ c x) (ρ z) = (junctionAt c z).map Junction.flip
  | [], _, _, _, _, _, _, _, _, hz => (List.not_mem_nil hz).elim
  | a :: w, g, h, ⟨k', φ, c⟩, hw, acc, k, x, z, hz => by
    obtain ⟨ha, hw'⟩ := List.nodup_cons.1 hw
    by_cases hza : z = a
    · subst hza
      refine (junctionAt_chainMirrorOnto_of_notMem hρ c (acc := ρ z :: acc) _ fun e => ha (by
        obtain ⟨y, hy, hyx⟩ := List.mem_map.1 e
        rwa [← hinj hyx])).trans ?_
      simp only [junctionAt, if_true, Option.map_some]
      rw [junction_stepFlipAt]
    · refine (junctionAt_chainMirrorOnto hinj c hw' (acc := ρ a :: acc) _
        ((List.mem_cons.1 hz).resolve_left hza)).trans ?_
      simp [junctionAt, hza]

/-- **The junctions round a sheet.** Those of the five parts, and at the mirrored points of the
root those of its chain, flipped. -/
theorem hasJunctions_sheetChain (hinj : Function.Injective ρ)
    {wS w₀ wA w₁ wB w₂ : List α}
    (hl : ((wS.map ρ).reverse ++ (w₀ ++ (wA ++ (w₁ ++ (wB ++ w₂))))).Nodup)
    {gu hu k₀ h₁ k₁ h₂ : M} (cu : Chain T pt wS gu hu) (t₀ : Chain T pt w₀ gu k₀)
    (a : Chain T pt wA k₀ h₁) (t₁ : Chain T pt w₁ h₁ k₁) (b : Chain T pt wB k₁ h₂)
    (t₂ : Chain T pt w₂ h₂ hu) (J : α → Junction T) :
    HasJunctions (sheetChain hρ cu t₀ a t₁ b t₂) J ↔
      (∀ x ∈ wS, (junctionAt cu x).map Junction.flip = some (J (ρ x))) ∧ HasJunctions t₀ J ∧
        HasJunctions a J ∧ HasJunctions t₁ J ∧ HasJunctions b J ∧ HasJunctions t₂ J := by
  have h0 := (List.nodup_append.1 hl).2.1
  have hA := (List.nodup_append.1 h0).2.1
  have h1 := (List.nodup_append.1 hA).2.1
  have hB := (List.nodup_append.1 h1).2.1
  have hS : wS.Nodup := (List.nodup_reverse.1 (List.nodup_append.1 hl).1).of_map
  refine (hasJunctions_chainAppend hl _ _ J).trans ?_
  rw [cornerChain, hasJunctions_chainAppend h0, hasJunctions_chainAppend hA,
    hasJunctions_chainAppend h1, hasJunctions_chainAppend hB]
  refine and_congr_left fun _ => ?_
  constructor
  · intro hJ x hx
    exact (junctionAt_chainMirrorOnto hρ hinj cu hS (acc := []) _ hx).symm.trans
      (hJ _ (List.mem_reverse.2 (List.mem_map_of_mem hx)))
  · intro hJ y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy)
    exact (junctionAt_chainMirrorOnto hρ hinj cu hS (acc := []) _ hx).trans (hJ x hx)

end Mirror

end LatticeConjectures.Modular
