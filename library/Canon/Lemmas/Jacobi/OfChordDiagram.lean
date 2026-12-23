import Canon.Jacobi.Primitive
import Canon.Lemmas.Jacobi.Fuse
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Jacobi.Product
import Canon.Lemmas.ChordDiagram.Code
import Canon.Lemmas.ChordDiagram.Order
import Mathlib.Data.List.NodupEquivFin

/-!
# Chord diagrams as closed Jacobi diagrams: Gauss codes and the four-term relation

The class of the closed diagram of a chord diagram does not depend on the Gauss code used to
build it (`Jacobi.ofChordDiagram_eq_of_chordTangle`), and the four-term relations among chord
diagrams hold among the classes of their closed diagrams, because they follow from the STU
relations
(`Jacobi.fourTerm_le_ker_lift_ofChordDiagram`).

The proofs work with the closed diagram `Jacobi.pairingTangle` of a fixed-point-free involution
`τ` on a finite set of legs listed in any order: the closed diagram of a word is the case of the
places of the word, and the four diagrams of a four-term relation are four lists of the same
legs with the same involution.
-/

noncomputable section

namespace Jacobi

open ChordDiagram TangleDiagram

section pairingTangle

variable {L : Type}

/-- The pairing of half-edges of a graph without trivalent vertices in which the leg `l` is joined
to the leg `τ l`. -/
def pairingFun (τ : L → L) : HalfEdge (Fin 0) L → HalfEdge (Fin 0) L
  | Sum.inl (v, _) => v.elim0
  | Sum.inr i => Sum.inr (τ i)

theorem pairingFun_involutive {τ : L → L} (hτ : Function.Involutive τ) :
    Function.Involutive (pairingFun τ) := by
  rintro (⟨v, _⟩ | i)
  · exact v.elim0
  · exact congrArg Sum.inr (hτ i)

theorem map_val_filterMap_ne [DecidableEq L] (ls : List L) (q : L) :
    (ls.filterMap fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : L // l ≠ q}) else none).map
      Subtype.val = ls.filter (· ≠ q) := by
  induction ls with
  | nil => rfl
  | cons a t ih =>
    by_cases h : a = q
    · rw [List.filterMap_cons_none (dif_neg (not_not.mpr h)), ih,
        List.filter_cons_of_neg (by simpa using h)]
    · rw [List.filterMap_cons_some (dif_pos h), List.map_cons, ih,
        List.filter_cons_of_pos (by simpa using h)]

theorem filter_ne_append_cons [DecidableEq L] (l₁ l₂ : List L) (q : L) (h1 : q ∉ l₁)
    (h2 : q ∉ l₂) : (l₁ ++ q :: l₂).filter (· ≠ q) = l₁ ++ l₂ := by
  rw [List.filter_append, List.filter_cons_of_neg (by simp), List.filter_eq_self.mpr,
    List.filter_eq_self.mpr]
  · intro a ha
    have : a ≠ q := fun e => h2 (e ▸ ha)
    simpa using this
  · intro a ha
    have : a ≠ q := fun e => h1 (e ▸ ha)
    simpa using this

variable [Fintype L] [DecidableEq L]

/-- The closed diagram without trivalent vertices on the legs `L`, in which the leg `l` is joined
by an edge to the leg `τ l` and the legs are met along the circle in the order of the list
`ls`. -/
def pairingTangle (τ : L → L) (hτ : Function.Involutive τ) (hτ' : ∀ x, τ x ≠ x) (ls : List L)
    (hnd : ls.Nodup) (hmem : ∀ x, x ∈ ls) : TangleDiagram Unit where
  V := Fin 0
  L := L
  graph :=
    { pair := (pairingFun_involutive hτ).toPerm
      pair_pair := pairingFun_involutive hτ
      pair_ne := by
        rintro (⟨v, _⟩ | i)
        · exact v.elim0
        · exact fun hx => hτ' i (Sum.inr_injective hx) }
  legs := fun _ => ls
  legs_nodup := fun _ => hnd
  legs_disjoint := fun s t hst => absurd (Subsingleton.elim s t) hst
  legs_cover := fun l => ⟨(), hmem l⟩
  linked_leg := fun v => v.elim0

variable {τ : L → L} (hτ : Function.Involutive τ) (hτ' : ∀ x, τ x ≠ x)

theorem pairingTangle_congr {ls ls' : List L} (h : ls = ls') (hnd : ls.Nodup) (hmem : ∀ x, x ∈ ls)
    (hnd' : ls'.Nodup) (hmem' : ∀ x, x ∈ ls') :
    pairingTangle τ hτ hτ' ls hnd hmem = pairingTangle τ hτ hτ' ls' hnd' hmem' := by
  subst h
  rfl

/-- The closed diagram of a word is the diagram of the pairing of its places. -/
theorem chordTangle_iso_pairingTangle {w : List ℕ} (h : ∀ a ∈ w, w.count a = 2) :
    Iso (fun _ : Unit => SiteKind.circle) (chordTangle w h)
      (pairingTangle (chordPartner w) (chordPartner_involutive h) (chordPartner_ne h)
        (List.finRange w.length) (List.nodup_finRange _) (List.mem_finRange)) := by
  refine Iso.of_pair (D := chordTangle w h) (Equiv.refl (Fin 0)) (Equiv.refl (Fin w.length)) ?_ ?_
  · rintro (⟨v, _⟩ | i)
    · exact v.elim0
    · rfl
  · intro s
    exact SiteKind.SameLegs.of_eq _ (List.map_id _).symm

/-- A diagram of a pairing is the closed diagram of the word read along its legs, for every
naming of the legs by letters that gives the two ends of each edge the same letter. -/
theorem pairingTangle_iso_chordTangle (ls : List L) (hnd : ls.Nodup) (hmem : ∀ x, x ∈ ls)
    (c : L → ℕ) (hc : ∀ x, c (τ x) = c x) (hv : ∀ a ∈ ls.map c, (ls.map c).count a = 2) :
    Iso (fun _ : Unit => SiteKind.circle) (pairingTangle τ hτ hτ' ls hnd hmem)
      (chordTangle (ls.map c) hv) := by
  have hlen : ls.length = (ls.map c).length := (List.length_map c).symm
  let g : L ≃ Fin (ls.map c).length :=
    (hnd.getEquivOfForallMemList ls hmem).symm.trans (finCongr hlen)
  have hg : ∀ x, (ls.map c).get (g x) = c x := by
    intro x
    obtain ⟨i, rfl⟩ := (hnd.getEquivOfForallMemList ls hmem).surjective x
    have : g (hnd.getEquivOfForallMemList ls hmem i) = Fin.cast hlen i := by
      change finCongr hlen ((hnd.getEquivOfForallMemList ls hmem).symm
        (hnd.getEquivOfForallMemList ls hmem i)) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [this]
    change (ls.map c)[(i : ℕ)] = c (ls[(i : ℕ)])
    rw [List.getElem_map]
  refine Iso.of_pair (D := pairingTangle τ hτ hτ' ls hnd hmem) (E := chordTangle (ls.map c) hv)
    (Equiv.refl (Fin 0)) g ?_ ?_
  · rintro (⟨v, _⟩ | (x : L))
    · exact v.elim0
    · change Sum.inr (chordPartner (ls.map c) (g x)) = Sum.inr (g (τ x))
      congr 1
      refine (chordPartner_spec hv (g x) _).mpr ⟨fun h => hτ' x (g.injective h), ?_⟩
      rw [hg, hg, hc]
  · intro s
    refine SiteKind.SameLegs.of_eq _ ?_
    change List.finRange (ls.map c).length = ls.map g
    apply List.ext_get
    · simp
    · intro i h1 h2
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_finRange, List.getElem_map]
      have h3 : i < ls.length := by simpa using h2
      have : ls[i] = hnd.getEquivOfForallMemList ls hmem ⟨i, h3⟩ := rfl
      rw [this]
      change _ = finCongr hlen ((hnd.getEquivOfForallMemList ls hmem).symm
        (hnd.getEquivOfForallMemList ls hmem ⟨i, h3⟩))
      rw [Equiv.symm_apply_apply]
      rfl

/-- Rotating the list of legs of a diagram of a pairing gives an identified diagram. -/
theorem pairingTangle_iso_of_isRotated {ls ls' : List L} (h : ls' ~r ls) (hnd : ls.Nodup)
    (hmem : ∀ x, x ∈ ls) (hnd' : ls'.Nodup) (hmem' : ∀ x, x ∈ ls') :
    Iso (fun _ : Unit => SiteKind.circle) (pairingTangle τ hτ hτ' ls hnd hmem)
      (pairingTangle τ hτ hτ' ls' hnd' hmem') := by
  refine Iso.of_pair (D := pairingTangle τ hτ hτ' ls hnd hmem)
    (E := pairingTangle τ hτ hτ' ls' hnd' hmem') (Equiv.refl (Fin 0)) (Equiv.refl L) ?_ ?_
  · rintro (⟨v, _⟩ | i)
    · exact v.elim0
    · rfl
  · intro s
    change ls' ~r ls.map (Equiv.refl L)
    rw [Equiv.coe_refl, List.map_id]
    exact h

/-- STU for two neighbouring legs of a diagram of a pairing. -/
theorem of_pairingTangle_sub (k : Type*) [CommRing k] (l₁ l₂ : List L) (p q : L) (hpq : p ≠ q)
    {ls ls' : List L} (hls : ls = l₁ ++ p :: q :: l₂) (hls' : ls' = l₁ ++ q :: p :: l₂)
    (hnd : ls.Nodup) (hmem : ∀ x, x ∈ ls) (hnd' : ls'.Nodup) (hmem' : ∀ x, x ∈ ls') :
    TangleSpace.of k (fun _ : Unit => SiteKind.circle) (pairingTangle τ hτ hτ' ls hnd hmem)
      - TangleSpace.of k _ (pairingTangle τ hτ hτ' ls' hnd' hmem')
      = TangleSpace.of k _ ((pairingTangle τ hτ hτ' ls hnd hmem).fuse p q hpq) := by
  subst hls hls'
  have h := TangleSpace.of_stu (k := k) (κ := fun _ : Unit => SiteKind.circle)
    (pairingTangle τ hτ hτ' (l₁ ++ p :: q :: l₂) hnd hmem) (s := ()) (l₁ := l₁) (l₂ := l₂)
    (p := p) (q := q) hpq (Or.inr rfl) rfl
  rw [h]
  have hl : (l₁ ++ p :: q :: l₂).map (Equiv.swap p q) = l₁ ++ q :: p :: l₂ := by
    have h1 : ∀ x ∈ l₁, Equiv.swap p q x = x := fun x hx =>
      Equiv.swap_apply_of_ne_of_ne
        (fun e => (List.nodup_append.mp hnd).2.2 x hx p (List.mem_cons_self) e)
        (fun e => (List.nodup_append.mp hnd).2.2 x hx q
          (List.mem_cons_of_mem _ List.mem_cons_self) e)
    have hnd2 := (List.nodup_append.mp hnd).2.1
    have h2 : ∀ x ∈ l₂, Equiv.swap p q x = x := fun x hx =>
      Equiv.swap_apply_of_ne_of_ne
        (fun e => (List.nodup_cons.mp hnd2).1 (List.mem_cons_of_mem _ (e ▸ hx)))
        (fun e => (List.nodup_cons.mp (List.nodup_cons.mp hnd2).2).1 (e ▸ hx))
    rw [List.map_append, List.map_cons, List.map_cons, Equiv.swap_apply_left,
      Equiv.swap_apply_right, List.map_congr_left h1, List.map_congr_left h2, List.map_id',
      List.map_id']
  have e : (pairingTangle τ hτ hτ' (l₁ ++ p :: q :: l₂) hnd hmem).permLegs (Equiv.swap p q)
      = pairingTangle τ hτ hτ' (l₁ ++ q :: p :: l₂) hnd' hmem' :=
    (rfl : _ = pairingTangle τ hτ hτ' ((l₁ ++ p :: q :: l₂).map (Equiv.swap p q))
      (hnd.map (Equiv.swap p q).injective)
      (fun x => List.mem_map.mpr ⟨Equiv.swap p q x, hmem _, Equiv.swap_apply_self p q x⟩)).trans
      (pairingTangle_congr hτ hτ' hl _ _ _ _)
  rw [e]

/-- The two diagrams with a trivalent vertex that arise from the four-term relation: the moving
leg `m` merged with the first end `x₁` of a chord, and merged with its second end `x₂`, differ by
the cyclic order at the vertex. -/
theorem pairingTangle_fuse_iso (A M B : List L) (m x₁ x₂ : L) (hx : τ x₁ = x₂)
    (h₁ : m ≠ x₁) (h₃ : m ≠ x₂)
    (hnd₁ : (A ++ m :: x₁ :: (M ++ x₂ :: B)).Nodup)
    (hmem₁ : ∀ x, x ∈ A ++ m :: x₁ :: (M ++ x₂ :: B))
    (hnd₃ : (A ++ x₁ :: (M ++ m :: x₂ :: B)).Nodup)
    (hmem₃ : ∀ x, x ∈ A ++ x₁ :: (M ++ m :: x₂ :: B)) :
    Iso (fun _ : Unit => SiteKind.circle)
      ((pairingTangle τ hτ hτ' (A ++ x₁ :: (M ++ m :: x₂ :: B)) hnd₃ hmem₃).fuse m x₂ h₃)
      (((pairingTangle τ hτ hτ' (A ++ m :: x₁ :: (M ++ x₂ :: B)) hnd₁ hmem₁).fuse m x₁
        h₁).swapSlots none 0 1) := by
  have h12 : x₁ ≠ x₂ := fun e => hτ' x₁ (hx.trans e.symm)
  have hx' : τ x₂ = x₁ := by rw [← hx, hτ]
  set σ : Equiv.Perm L := Equiv.swap x₁ m * Equiv.swap m x₂ with hσ
  have hσ1 : σ x₁ = m := by
    rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm h₁) h12,
      Equiv.swap_apply_left]
  have hσm : σ m = x₂ := by
    rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm h12) (Ne.symm h₃)]
  have hσ2 : σ x₂ = x₁ := by
    rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
  have hσo : ∀ l, l ≠ x₁ → l ≠ x₂ → l ≠ m → σ l = l := by
    intro l a b c
    rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne c b,
      Equiv.swap_apply_of_ne_of_ne a c]
  let g : {l : L // l ≠ x₂} ≃ {l : L // l ≠ x₁} :=
    σ.subtypeEquiv fun a => by rw [← hσ2, σ.injective.ne_iff]
  -- the pairings of the two diagrams, as functions on the half-edges
  obtain ⟨P, hP⟩ : ∃ P : HalfEdge (Option (Fin 0)) {l : L // l ≠ x₁} →
      HalfEdge (Option (Fin 0)) {l : L // l ≠ x₁}, ∀ z, P z =
        ((pairingTangle τ hτ hτ' (A ++ m :: x₁ :: (M ++ x₂ :: B)) hnd₁ hmem₁).fuse m x₁
          h₁).graph.pair z := ⟨_, fun _ => rfl⟩
  let sw : Equiv.Perm (HalfEdge (Option (Fin 0)) {l : L // l ≠ x₁}) :=
    Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 1))
  have hE : ∀ w, (((pairingTangle τ hτ hτ' (A ++ m :: x₁ :: (M ++ x₂ :: B)) hnd₁ hmem₁).fuse m x₁
      h₁).swapSlots none 0 1).graph.pair w = sw (P (sw w)) := fun w => congrArg sw (hP _).symm
  have hPemb : ∀ l : L, P (Diagram.fuseEquiv (V := Fin 0) m x₁ h₁ (Sum.inl (Sum.inr l)))
      = Diagram.fuseEquiv (V := Fin 0) m x₁ h₁ (Sum.inl (Sum.inr (τ l))) := fun l =>
    (hP _).trans (fuse_pair_emb
      (pairingTangle τ hτ hτ' (A ++ m :: x₁ :: (M ++ x₂ :: B)) hnd₁ hmem₁) h₁ (Sum.inr l))
  have hP0 : P (Sum.inl (none, 0)) = Sum.inr ⟨m, h₁⟩ :=
    (hP _).trans (fuse_pair_none_zero
      (pairingTangle τ hτ hτ' (A ++ m :: x₁ :: (M ++ x₂ :: B)) hnd₁ hmem₁) h₁)
  have hPleg : P (Sum.inr ⟨m, h₁⟩) = Sum.inl (none, 0) :=
    (hP _).trans (fuse_pair_leg
      (pairingTangle τ hτ hτ' (A ++ m :: x₁ :: (M ++ x₂ :: B)) hnd₁ hmem₁) h₁)
  have hsw0 : sw (Sum.inl (none, 0)) = Sum.inl (none, 1) := Equiv.swap_apply_left _ _
  have hsw1 : sw (Sum.inl (none, 1)) = Sum.inl (none, 0) := Equiv.swap_apply_right _ _
  have hsw2 : sw (Sum.inl (none, 2)) = Sum.inl (none, 2) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hswr : ∀ z, sw (Sum.inr z) = Sum.inr z := fun z =>
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hsw : ∀ z, sw (sw z) = z := fun z => Equiv.swap_apply_self _ _ z
  have hP1 : P (Sum.inl (none, 1)) = Sum.inr ⟨x₂, Ne.symm h12⟩ := by
    have h := hPemb x₁
    rwa [Diagram.fuseEquiv_inl_inr_right, hx,
      Diagram.fuseEquiv_inl_inr_of_ne _ _ _ (Ne.symm h12) (Ne.symm h₃)] at h
  -- the half-edges of the first diagram inside the second
  obtain ⟨Θ, hΘdef⟩ : ∃ Θ : L → HalfEdge (Option (Fin 0)) {l : L // l ≠ x₁}, ∀ l, Θ l =
      halfEdgeEquiv (Equiv.refl (Option (Fin 0))) g
        (Diagram.fuseEquiv (V := Fin 0) m x₂ h₃ (Sum.inl (Sum.inr l))) := ⟨_, fun _ => rfl⟩
  have hΘ : ∀ l : L, l ≠ x₁ → l ≠ x₂ →
      Θ l = sw (Diagram.fuseEquiv (V := Fin 0) m x₁ h₁ (Sum.inl (Sum.inr l))) := by
    intro l hl1 hl2
    rw [hΘdef]
    by_cases hlm : l = m
    · rw [hlm, Diagram.fuseEquiv_inl_inr_left, Diagram.fuseEquiv_inl_inr_left, hsw2]
      rfl
    · rw [Diagram.fuseEquiv_inl_inr_of_ne _ _ _ hl2 hlm,
        Diagram.fuseEquiv_inl_inr_of_ne _ _ _ hl1 hlm, hswr]
      exact congrArg Sum.inr (Subtype.ext (hσo l hl1 hl2 hlm))
  have hΘ2 : Θ x₂ = Sum.inl (none, 1) := by
    rw [hΘdef, Diagram.fuseEquiv_inl_inr_right]
    rfl
  have hΘ1 : Θ x₁ = Sum.inr ⟨m, h₁⟩ := by
    rw [hΘdef, Diagram.fuseEquiv_inl_inr_of_ne _ _ _ h12 (Ne.symm h₁)]
    exact congrArg Sum.inr (Subtype.ext hσ1)
  have key : ∀ l : L, sw (P (sw (Θ l))) = Θ (τ l) := by
    intro l
    by_cases hl2 : l = x₂
    · rw [hl2, hx', hΘ2, hΘ1, hsw1, hP0, hswr]
    · by_cases hl1 : l = x₁
      · rw [hl1, hx, hΘ2, hΘ1, hswr, hPleg, hsw0]
      · have ht1 : τ l ≠ x₁ := fun e => hl2 (by rw [← hτ l, e, hx])
        have ht2 : τ l ≠ x₂ := fun e => hl1 (by rw [← hτ l, e, hx'])
        rw [hΘ l hl1 hl2, hΘ (τ l) ht1 ht2, hsw, hPemb]
  refine Iso.of_fuse (κ := fun _ : Unit => SiteKind.circle)
    (pairingTangle τ hτ hτ' (A ++ x₁ :: (M ++ m :: x₂ :: B)) hnd₃ hmem₃) h₃
    (E := ((pairingTangle τ hτ hτ' (A ++ m :: x₁ :: (M ++ x₂ :: B)) hnd₁ hmem₁).fuse m x₁
      h₁).swapSlots none 0 1) (Equiv.refl (Option (Fin 0))) g ?_ ?_ ?_
  · rintro (⟨v, _⟩ | (l : L))
    · exact v.elim0
    · exact (hE _).trans (((congrArg (fun z => sw (P (sw z))) (hΘdef l).symm).trans (key l)).trans
        (hΘdef (τ l)))
  · refine (hE _).trans ?_
    change sw (P (sw (Sum.inl (none, 0)))) = Sum.inr (g ⟨m, h₃⟩)
    rw [hsw0, hP1, hswr]
    exact congrArg Sum.inr (Subtype.ext hσm.symm)
  · intro s
    refine SiteKind.SameLegs.of_eq _ ?_
    apply List.map_injective_iff.mpr Subtype.val_injective
    change ((A ++ m :: x₁ :: (M ++ x₂ :: B)).filterMap fun l =>
        if h : l ≠ x₁ then some (⟨l, h⟩ : {l : L // l ≠ x₁}) else none).map Subtype.val
      = (((A ++ x₁ :: (M ++ m :: x₂ :: B)).filterMap fun l =>
        if h : l ≠ x₂ then some (⟨l, h⟩ : {l : L // l ≠ x₂}) else none).map g).map Subtype.val
    have hg : (Subtype.val ∘ g : {l : L // l ≠ x₂} → L) = σ ∘ Subtype.val := rfl
    rw [List.map_map, hg, ← List.map_map, map_val_filterMap_ne, map_val_filterMap_ne]
    have hfix : (∀ a ∈ A, a ≠ m ∧ a ≠ x₁ ∧ a ≠ x₂) ∧ (∀ a ∈ M, a ≠ m ∧ a ≠ x₁ ∧ a ≠ x₂) ∧
        (∀ a ∈ B, a ≠ m ∧ a ≠ x₁ ∧ a ≠ x₂) := by
      simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at hnd₁
      grind
    obtain ⟨hA, hM, hB⟩ := hfix
    have hmap : ∀ l : List L, (∀ a ∈ l, a ≠ m ∧ a ≠ x₁ ∧ a ≠ x₂) → l.map σ = l := fun l hl =>
      (List.map_congr_left fun a ha => hσo a (hl a ha).2.1 (hl a ha).2.2 (hl a ha).1).trans
        (List.map_id' l)
    have e1 : A ++ m :: x₁ :: (M ++ x₂ :: B) = (A ++ [m]) ++ x₁ :: (M ++ x₂ :: B) := by simp
    have e3 : A ++ x₁ :: (M ++ m :: x₂ :: B) = (A ++ x₁ :: (M ++ [m])) ++ x₂ :: B := by simp
    rw [e1, e3, filter_ne_append_cons, filter_ne_append_cons]
    · simp only [List.map_append, List.map_cons, hmap A hA, hmap M hM, hmap B hB,
        hσ1, hσm, List.append_assoc, List.cons_append, List.nil_append]
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => (hA _ h).2.2 rfl, Ne.symm h12, fun h => (hM _ h).2.2 rfl, Ne.symm h₃⟩
    · exact fun h => (hB _ h).2.2 rfl
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => (hA _ h).2.1 rfl, Ne.symm h₁⟩
    · simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨fun h => (hM _ h).2.1 rfl, h12, fun h => (hB _ h).2.1 rfl⟩

end pairingTangle

theorem chordTangle_eq_of_eq {u v : List ℕ} (h : u = v) (hu : ∀ a ∈ u, u.count a = 2)
    (hv : ∀ a ∈ v, v.count a = 2) : chordTangle u hu = chordTangle v hv := by
  subst h
  rfl

/-- The closed diagrams of two words that differ by a rotation and a renaming of the letters have
the same class. -/
theorem of_chordTangle_rotate_map (k : Type*) [CommRing k] {u : List ℕ}
    (hu : ∀ a ∈ u, u.count a = 2) (r : ℕ) (f : ℕ → ℕ)
    (hv : ∀ a ∈ (u.rotate r).map f, ((u.rotate r).map f).count a = 2) :
    TangleSpace.of k (fun _ : Unit => SiteKind.circle) (chordTangle ((u.rotate r).map f) hv)
      = TangleSpace.of k _ (chordTangle u hu) := by
  have hword : ((List.finRange u.length).rotate r).map (f ∘ u.get) = (u.rotate r).map f := by
    rw [← List.map_map, List.map_rotate, List.map_get_finRange]
  have hnd : ((List.finRange u.length).rotate r).Nodup :=
    List.nodup_rotate.mpr (List.nodup_finRange _)
  have hmem : ∀ x, x ∈ (List.finRange u.length).rotate r := fun x =>
    List.mem_rotate.mpr (List.mem_finRange x)
  have hv' : ∀ a ∈ ((List.finRange u.length).rotate r).map (f ∘ u.get),
      (((List.finRange u.length).rotate r).map (f ∘ u.get)).count a = 2 := by
    rw [hword]
    exact hv
  have h1 := TangleSpace.of_iso (k := k) (chordTangle_iso_pairingTangle hu)
  have h2 := TangleSpace.of_iso (k := k)
    (pairingTangle_iso_of_isRotated (chordPartner_involutive hu) (chordPartner_ne hu)
      (ls := List.finRange u.length) (ls' := (List.finRange u.length).rotate r)
      (List.IsRotated.symm ⟨r, rfl⟩) (List.nodup_finRange _) List.mem_finRange hnd hmem)
  have h3 := TangleSpace.of_iso (k := k)
    (pairingTangle_iso_chordTangle (chordPartner_involutive hu) (chordPartner_ne hu)
      ((List.finRange u.length).rotate r) hnd hmem (f ∘ u.get)
      (fun x => congrArg f ((chordPartner_spec hu x _).mp rfl).2) hv')
  rw [chordTangle_eq_of_eq hword.symm hv hv', h3, h2, h1]

/-- The four-term relation holds among the classes of the closed diagrams of words: it follows
from two STU relations and one antisymmetry relation. -/
theorem of_chordTangle_fourTerm (k : Type*) [CommRing k] (A M B : List ℕ) (a b : ℕ)
    (h₁ : ∀ c ∈ A ++ b :: a :: (M ++ a :: B), (A ++ b :: a :: (M ++ a :: B)).count c = 2)
    (h₂ : ∀ c ∈ A ++ a :: b :: (M ++ a :: B), (A ++ a :: b :: (M ++ a :: B)).count c = 2)
    (h₃ : ∀ c ∈ A ++ a :: (M ++ b :: a :: B), (A ++ a :: (M ++ b :: a :: B)).count c = 2)
    (h₄ : ∀ c ∈ A ++ a :: (M ++ a :: b :: B), (A ++ a :: (M ++ a :: b :: B)).count c = 2) :
    TangleSpace.of k (fun _ : Unit => SiteKind.circle) (chordTangle _ h₁)
      - TangleSpace.of k _ (chordTangle _ h₂) + TangleSpace.of k _ (chordTangle _ h₃)
      - TangleSpace.of k _ (chordTangle _ h₄) = 0 := by
  obtain ⟨u, hu⟩ : ∃ u, u = A ++ b :: a :: (M ++ a :: B) := ⟨_, rfl⟩
  have hu₁ : ∀ c ∈ u, u.count c = 2 := hu ▸ h₁
  have hτ := chordPartner_involutive hu₁
  have hτ' := chordPartner_ne hu₁
  have hc : ∀ x, u.get (chordPartner u x) = u.get x := fun x =>
    ((chordPartner_spec hu₁ x _).mp rfl).2
  -- the places of the word, cut up as the word is
  have hget : (List.finRange u.length).map u.get = A ++ b :: a :: (M ++ a :: B) :=
    (List.map_get_finRange u).trans hu
  obtain ⟨A', R₁, hfr, hA', hR₁⟩ := List.map_eq_append_iff.mp hget
  obtain ⟨m, R₂, rfl, hm, hR₂⟩ := List.map_eq_cons_iff.mp hR₁
  obtain ⟨x₁, R₃, rfl, hx₁, hR₃⟩ := List.map_eq_cons_iff.mp hR₂
  obtain ⟨M', R₄, rfl, hM', hR₄⟩ := List.map_eq_append_iff.mp hR₃
  obtain ⟨x₂, B', rfl, hx₂, hB'⟩ := List.map_eq_cons_iff.mp hR₄
  have hnd₁ : (A' ++ m :: x₁ :: (M' ++ x₂ :: B')).Nodup := hfr ▸ List.nodup_finRange _
  have hmem₁ : ∀ x, x ∈ A' ++ m :: x₁ :: (M' ++ x₂ :: B') := fun x => hfr ▸ List.mem_finRange x
  have hne : m ≠ x₁ ∧ m ≠ x₂ ∧ x₁ ≠ x₂ := by
    simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at hnd₁
    grind
  obtain ⟨hm1, hm2, h12⟩ := hne
  have hx : chordPartner u x₁ = x₂ :=
    (chordPartner_spec hu₁ x₁ x₂).mpr ⟨Ne.symm h12, hx₂.trans hx₁.symm⟩
  have hp₂ : (A' ++ x₁ :: m :: (M' ++ x₂ :: B')).Perm (A' ++ m :: x₁ :: (M' ++ x₂ :: B')) :=
    List.Perm.append_left A' (List.Perm.swap _ _ _)
  have hp₃ : (A' ++ x₁ :: (M' ++ m :: x₂ :: B')).Perm (A' ++ m :: x₁ :: (M' ++ x₂ :: B')) :=
    List.Perm.append_left A' ((List.Perm.cons x₁ List.perm_middle).trans (List.Perm.swap _ _ _))
  have hp₄ : (A' ++ x₁ :: (M' ++ x₂ :: m :: B')).Perm (A' ++ m :: x₁ :: (M' ++ x₂ :: B')) :=
    List.Perm.append_left A' ((List.Perm.cons x₁
      ((List.Perm.append_left M' (List.Perm.swap _ _ _)).trans List.perm_middle)).trans
        (List.Perm.swap _ _ _))
  have hnd₂ := hp₂.nodup_iff.mpr hnd₁
  have hnd₃ := hp₃.nodup_iff.mpr hnd₁
  have hnd₄ := hp₄.nodup_iff.mpr hnd₁
  have hmem₂ := fun x => hp₂.mem_iff.mpr (hmem₁ x)
  have hmem₃ := fun x => hp₃.mem_iff.mpr (hmem₁ x)
  have hmem₄ := fun x => hp₄.mem_iff.mpr (hmem₁ x)
  -- the four diagrams as diagrams of one pairing
  have e₂ : (A' ++ x₁ :: m :: (M' ++ x₂ :: B')).map u.get = A ++ a :: b :: (M ++ a :: B) := by
    simp only [List.map_append, List.map_cons, hA', hm, hx₁, hM', hx₂, hB']
  have e₃ : (A' ++ x₁ :: (M' ++ m :: x₂ :: B')).map u.get = A ++ a :: (M ++ b :: a :: B) := by
    simp only [List.map_append, List.map_cons, hA', hm, hx₁, hM', hx₂, hB']
  have e₄ : (A' ++ x₁ :: (M' ++ x₂ :: m :: B')).map u.get = A ++ a :: (M ++ a :: b :: B) := by
    simp only [List.map_append, List.map_cons, hA', hm, hx₁, hM', hx₂, hB']
  have t₁ : TangleSpace.of k (fun _ : Unit => SiteKind.circle) (chordTangle _ h₁)
      = TangleSpace.of k _ (pairingTangle (chordPartner u) hτ hτ' _ hnd₁ hmem₁) := by
    rw [chordTangle_eq_of_eq hu.symm h₁ hu₁,
      ← pairingTangle_congr hτ hτ' hfr (List.nodup_finRange _) List.mem_finRange hnd₁ hmem₁]
    exact (TangleSpace.of_iso (chordTangle_iso_pairingTangle hu₁)).symm
  have t₂ : TangleSpace.of k (fun _ : Unit => SiteKind.circle) (chordTangle _ h₂)
      = TangleSpace.of k _ (pairingTangle (chordPartner u) hτ hτ' _ hnd₂ hmem₂) := by
    rw [chordTangle_eq_of_eq e₂.symm h₂ (e₂ ▸ h₂)]
    exact TangleSpace.of_iso (pairingTangle_iso_chordTangle hτ hτ' _ hnd₂ hmem₂ u.get hc _)
  have t₃ : TangleSpace.of k (fun _ : Unit => SiteKind.circle) (chordTangle _ h₃)
      = TangleSpace.of k _ (pairingTangle (chordPartner u) hτ hτ' _ hnd₃ hmem₃) := by
    rw [chordTangle_eq_of_eq e₃.symm h₃ (e₃ ▸ h₃)]
    exact TangleSpace.of_iso (pairingTangle_iso_chordTangle hτ hτ' _ hnd₃ hmem₃ u.get hc _)
  have t₄ : TangleSpace.of k (fun _ : Unit => SiteKind.circle) (chordTangle _ h₄)
      = TangleSpace.of k _ (pairingTangle (chordPartner u) hτ hτ' _ hnd₄ hmem₄) := by
    rw [chordTangle_eq_of_eq e₄.symm h₄ (e₄ ▸ h₄)]
    exact TangleSpace.of_iso (pairingTangle_iso_chordTangle hτ hτ' _ hnd₄ hmem₄ u.get hc _)
  -- two STU relations and one antisymmetry relation
  have s₁ := of_pairingTangle_sub hτ hτ' k A' (M' ++ x₂ :: B') m x₁ hm1 rfl rfl hnd₁ hmem₁
    hnd₂ hmem₂
  have s₃ := of_pairingTangle_sub hτ hτ' k (A' ++ x₁ :: M') B' m x₂ hm2
    (ls := A' ++ x₁ :: (M' ++ m :: x₂ :: B')) (ls' := A' ++ x₁ :: (M' ++ x₂ :: m :: B'))
    (by simp) (by simp) hnd₃ hmem₃ hnd₄ hmem₄
  have s := TangleSpace.of_iso (k := k)
    (pairingTangle_fuse_iso hτ hτ' A' M' B' m x₁ x₂ hx hm1 hm2 hnd₁ hmem₁ hnd₃ hmem₃)
  have s' := s.symm.trans (TangleSpace.of_swapSlots (k := k)
    (κ := fun _ : Unit => SiteKind.circle)
    ((pairingTangle (chordPartner u) hτ hτ' _ hnd₁ hmem₁).fuse m x₁ hm1) none (i := 0) (j := 1)
    (by decide))
  rw [t₁, t₂, t₃, t₄, add_sub_assoc, s₁, s₃, s', add_neg_cancel]

/-- The class of the closed diagram of a chord diagram is the class of the closed diagram of any
of its Gauss codes. -/
theorem ofChordDiagram_eq_of_chordTangle (k : Type*) [CommRing k] {w : Fin 1 → List ℕ}
    (hw : IsCode w) :
    TangleSpace.of k (fun _ : Unit => SiteKind.circle) (ofChordDiagram (OnCircles.mk w hw))
      = TangleSpace.of k _ (chordTangle (w 0) (count_eq_two_of_isCode hw)) := by
  obtain ⟨w', hw', hmk, h0⟩ := exists_mk_leastCode (OnCircles.mk w hw)
  obtain ⟨r, f, -, h⟩ := (OnCircles.mk_eq_mk_iff hw hw').mp hmk
  have hv : ∀ a ∈ ((w 0).rotate (r 0)).map f, (((w 0).rotate (r 0)).map f).count a = 2 := by
    rw [← h 0]
    exact count_eq_two_of_isCode hw'
  unfold ofChordDiagram
  rw [chordTangle_eq_of_eq (h0.symm.trans (h 0)) _ hv]
  exact of_chordTangle_rotate_map k (count_eq_two_of_isCode hw) (r 0) f hv

/-- A word with the letter `a` at the places `i₁ < i₂` reads `A a M a B`. -/
theorem exists_eq_append_cons_append_cons {l : List ℕ} {a i₁ i₂ : ℕ} (h₁ : l[i₁]? = some a)
    (h₂ : l[i₂]? = some a) (h : i₁ < i₂) :
    ∃ A M B : List ℕ, l = A ++ a :: (M ++ a :: B) ∧ A.length = i₁ ∧
      A.length + 1 + M.length = i₂ := by
  obtain ⟨hi₁, ha₁⟩ := List.getElem?_eq_some_iff.mp h₁
  have hR : (l.drop (i₁ + 1))[i₂ - i₁ - 1]? = some a := by
    rw [List.getElem?_drop, ← h₂]
    congr 1
    omega
  obtain ⟨hj, hb⟩ := List.getElem?_eq_some_iff.mp hR
  refine ⟨l.take i₁, (l.drop (i₁ + 1)).take (i₂ - i₁ - 1),
    (l.drop (i₁ + 1)).drop (i₂ - i₁ - 1 + 1), ?_, ?_, ?_⟩
  · have e1 : l.drop i₁ = a :: l.drop (i₁ + 1) := by
      rw [List.drop_eq_getElem_cons hi₁, ha₁]
    have e2 : (l.drop (i₁ + 1)).drop (i₂ - i₁ - 1)
        = a :: (l.drop (i₁ + 1)).drop (i₂ - i₁ - 1 + 1) := by
      rw [List.drop_eq_getElem_cons hj, hb]
    rw [← e2, List.take_append_drop, ← e1, List.take_append_drop]
  · rw [List.length_take]
    omega
  · rw [List.length_take, List.length_take]
    rw [List.length_drop] at hj
    omega

theorem insertIdx_eq_of_length {l l₁ l₂ : List ℕ} {n : ℕ} (hl : l = l₁ ++ l₂) (hn : l₁.length = n)
    (b : ℕ) : l.insertIdx n b = l₁ ++ b :: l₂ := by
  subst hl hn
  exact insertIdx_append_length l₁ l₂ b

/-- The four-term relation for the closed diagrams of the four words obtained by putting a new
letter just before and just after two places that carry the same letter. -/
theorem of_chordTangle_insertIdx_fourTerm (k : Type*) [CommRing k] (l : List ℕ) (a b i₁ i₂ : ℕ)
    (ha₁ : l[i₁]? = some a) (ha₂ : l[i₂]? = some a) (hlt : i₁ < i₂)
    (h₁ : ∀ c ∈ l.insertIdx i₁ b, (l.insertIdx i₁ b).count c = 2)
    (h₂ : ∀ c ∈ l.insertIdx (i₁ + 1) b, (l.insertIdx (i₁ + 1) b).count c = 2)
    (h₃ : ∀ c ∈ l.insertIdx i₂ b, (l.insertIdx i₂ b).count c = 2)
    (h₄ : ∀ c ∈ l.insertIdx (i₂ + 1) b, (l.insertIdx (i₂ + 1) b).count c = 2) :
    TangleSpace.of k (fun _ : Unit => SiteKind.circle) (chordTangle _ h₁)
      - TangleSpace.of k _ (chordTangle _ h₂) + TangleSpace.of k _ (chordTangle _ h₃)
      - TangleSpace.of k _ (chordTangle _ h₄) = 0 := by
  obtain ⟨A, M, B, hl, hA, hM⟩ := exists_eq_append_cons_append_cons ha₁ ha₂ hlt
  have e₁ : l.insertIdx i₁ b = A ++ b :: a :: (M ++ a :: B) := insertIdx_eq_of_length hl hA b
  have e₂ : l.insertIdx (i₁ + 1) b = A ++ a :: b :: (M ++ a :: B) := by
    rw [insertIdx_eq_of_length (l₁ := A ++ [a]) (l₂ := M ++ a :: B) (by rw [hl]; simp)
      (by rw [List.length_append, hA]; rfl) b]
    simp
  have e₃ : l.insertIdx i₂ b = A ++ a :: (M ++ b :: a :: B) := by
    rw [insertIdx_eq_of_length (l₁ := A ++ a :: M) (l₂ := a :: B) (by rw [hl]; simp)
      (by rw [List.length_append, List.length_cons]; omega) b]
    simp
  have e₄ : l.insertIdx (i₂ + 1) b = A ++ a :: (M ++ a :: b :: B) := by
    rw [insertIdx_eq_of_length (l₁ := A ++ a :: (M ++ [a])) (l₂ := B) (by rw [hl]; simp)
      (by rw [List.length_append, List.length_cons, List.length_append]; simp; omega) b]
    simp
  rw [chordTangle_eq_of_eq e₁ h₁ (e₁ ▸ h₁), chordTangle_eq_of_eq e₂ h₂ (e₂ ▸ h₂),
    chordTangle_eq_of_eq e₃ h₃ (e₃ ▸ h₃), chordTangle_eq_of_eq e₄ h₄ (e₄ ▸ h₄)]
  exact of_chordTangle_fourTerm k A M B a b _ _ _ _

/-- The linear map that sends a formal combination of chord diagrams to the combination of the
classes of their closed diagrams sends the four-term relations to zero: they follow from the STU
relations. -/
theorem fourTerm_le_ker_lift_ofChordDiagram (k : Type*) [CommRing k] :
    fourTerm k 1 ≤ LinearMap.ker
      (Finsupp.lift (ClosedSpace k) k (OnCircles 1)
        fun D => TangleSpace.of k _ (ofChordDiagram D)) := by
  unfold fourTerm
  rw [Submodule.span_le]
  rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
  obtain rfl : c₁ = 0 := Subsingleton.elim _ _
  obtain rfl : c₂ = 0 := Subsingleton.elim _ _
  have hi : i₁ ≠ i₂ := fun e => hne (by rw [e])
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, map_sub]
  have hlift : ∀ D : OnCircles 1,
      Finsupp.lift (ClosedSpace k) k (OnCircles 1) (fun D => TangleSpace.of k _ (ofChordDiagram D))
        (Finsupp.single D 1) = TangleSpace.of k _ (ofChordDiagram D) := fun D => by
    rw [Finsupp.lift_apply,
      Finsupp.sum_single_index (zero_smul k (TangleSpace.of k _ (ofChordDiagram D))), one_smul]
  rw [hlift, hlift, hlift, hlift, ofChordDiagram_eq_of_chordTangle,
    ofChordDiagram_eq_of_chordTangle, ofChordDiagram_eq_of_chordTangle,
    ofChordDiagram_eq_of_chordTangle]
  have hw : ∀ i, insertAt w 0 i b 0 = (w 0).insertIdx i b := fun i => Function.update_self _ _ _
  have key : ∀ (j₁ j₂ : ℕ) (g₁ : IsCode (insertAt w 0 j₁ b))
      (g₂ : IsCode (insertAt w 0 (j₁ + 1) b)) (g₃ : IsCode (insertAt w 0 j₂ b))
      (g₄ : IsCode (insertAt w 0 (j₂ + 1) b)), (w 0)[j₁]? = some a → (w 0)[j₂]? = some a →
      j₁ < j₂ →
      TangleSpace.of k (fun _ : Unit => SiteKind.circle)
          (chordTangle _ (count_eq_two_of_isCode g₁))
        - TangleSpace.of k _ (chordTangle _ (count_eq_two_of_isCode g₂))
        + TangleSpace.of k _ (chordTangle _ (count_eq_two_of_isCode g₃))
        - TangleSpace.of k _ (chordTangle _ (count_eq_two_of_isCode g₄)) = 0 := by
    intro j₁ j₂ g₁ g₂ g₃ g₄ hj₁ hj₂ hlt
    rw [chordTangle_eq_of_eq (hw j₁) _ (hw j₁ ▸ count_eq_two_of_isCode g₁),
      chordTangle_eq_of_eq (hw (j₁ + 1)) _ (hw (j₁ + 1) ▸ count_eq_two_of_isCode g₂),
      chordTangle_eq_of_eq (hw j₂) _ (hw j₂ ▸ count_eq_two_of_isCode g₃),
      chordTangle_eq_of_eq (hw (j₂ + 1)) _ (hw (j₂ + 1) ▸ count_eq_two_of_isCode g₄)]
    exact of_chordTangle_insertIdx_fourTerm k (w 0) a b j₁ j₂ hj₁ hj₂ hlt _ _ _ _
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · exact key i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hlt
  · have h := key i₂ i₁ h₃ h₄ h₁ h₂ ha₂ ha₁ hlt
    rw [← h]
    abel

/-! ### Small examples -/

section examples

open SmallDiagram

variable (k : Type*) [CommRing k]

/-- The closed diagram of the empty word is the empty diagram. -/
theorem of_chordTangle_nil (h : ∀ a ∈ ([] : List ℕ), ([] : List ℕ).count a = 2) :
    TangleSpace.of k (fun _ : Unit => SiteKind.circle) (chordTangle [] h)
      = TangleSpace.of k _ (empty Unit) := by
  refine (TangleSpace.of_iso (Iso.of_pair (D := chordTangle [] h) (E := empty Unit) finZeroEquiv
    finZeroEquiv ?_ fun _ => SiteKind.SameLegs.of_eq _ rfl)).symm
  rintro (⟨v, _⟩ | i)
  · exact v.elim0
  · exact i.elim0

/-- The closed diagram of the word `aa` is the circle with one chord. -/
theorem of_chordTangle_theta (h : ∀ a ∈ [0, 0], [0, 0].count a = 2) :
    TangleSpace.of k (fun _ : Unit => SiteKind.circle) (chordTangle [0, 0] h)
      = TangleSpace.of k _ strut := by
  refine (TangleSpace.of_iso (Iso.of_pair (D := chordTangle [0, 0] h) (E := strut) finZeroEquiv
    (Equiv.refl (Fin 2)) ?_ fun _ => SiteKind.SameLegs.of_eq _ rfl)).symm
  rintro (⟨v, _⟩ | (i : Fin 2))
  · exact v.elim0
  · change Sum.inr (Equiv.swap (0 : Fin 2) 1 i) = Sum.inr (chordPartner [0, 0] i)
    congr 1
    revert i
    decide

/-- The closed diagram of the word `aabb` is the circle with two chords side by side. -/
theorem of_chordTangle_parallel (h : ∀ a ∈ [0, 0, 1, 1], [0, 0, 1, 1].count a = 2) :
    TangleSpace.of k (fun _ : Unit => SiteKind.circle) (chordTangle [0, 0, 1, 1] h)
      = TangleSpace.of k _ parallelChords := by
  refine (TangleSpace.of_iso (Iso.of_pair (D := chordTangle [0, 0, 1, 1] h)
    (E := parallelChords) finZeroEquiv (Equiv.refl (Fin 4)) ?_
    fun _ => SiteKind.SameLegs.of_eq _ rfl)).symm
  rintro (⟨v, _⟩ | (i : Fin 4))
  · exact v.elim0
  · change Sum.inr ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) i)
      = Sum.inr (chordPartner [0, 0, 1, 1] i)
    congr 1
    revert i
    decide

/-- The closed diagram of the word `abab` is the circle with two crossing chords. -/
theorem of_chordTangle_cross (h : ∀ a ∈ [0, 1, 0, 1], [0, 1, 0, 1].count a = 2) :
    TangleSpace.of k (fun _ : Unit => SiteKind.circle) (chordTangle [0, 1, 0, 1] h)
      = TangleSpace.of k _ crossedChords := by
  refine (TangleSpace.of_iso (Iso.of_pair (D := chordTangle [0, 1, 0, 1] h)
    (E := crossedChords) finZeroEquiv (Equiv.refl (Fin 4)) ?_
    fun _ => SiteKind.SameLegs.of_eq _ rfl)).symm
  rintro (⟨v, _⟩ | (i : Fin 4))
  · exact v.elim0
  · change Sum.inr ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) i)
      = Sum.inr (chordPartner [0, 1, 0, 1] i)
    congr 1
    revert i
    decide

end examples

end Jacobi

end
