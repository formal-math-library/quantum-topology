/-
Cubes of circles drawn by words in Morse position, and changes of a part of a word.
-/
import Canon.Lemmas.Khovanov.CableBound.Code
import Canon.Lemmas.Khovanov.CableBound.Erase
import Mathlib.Data.Finset.Sort

/-!
# Cubes drawn by words

A cube of circles given by a permutation is drawn by a word in Morse position when its crossings
are those of a reading of the word whose names are all the arcs, and every other reading of the
word renames this one.  Such a cube stays drawn when a part of the word is replaced and the
crossings are changed accordingly.

## Main definitions and results

* `KhovanovB.PermCube.quad`, `KhovanovB.PermCube.code`: the crossings of a cube.
* `KhovanovB.PermCube.Draws`: a cube drawn by a word.
* `KhovanovB.PermCube.Draws.cut`: replacing a part of the word.
* `KhovanovB.PermCube.exists_erasing₁`, `KhovanovB.PermCube.exists_erasing₂`: erasing named
  crossings.
-/

namespace KhovanovB

open Function PlatWord

namespace PlatWord

/-- The arcs that the smoothing `b` joins at a crossing have equal names. -/
def Glued {α : Type*} (b : Bool) (q : Quad α) : Prop :=
  Sym2.lift ⟨fun e e' => if b then e.1 = e'.2 ∧ e'.1 = e.2 else e.1 = e.2 ∧ e'.1 = e'.2,
    fun e e' => propext (by cases b <;> simp [and_comm])⟩ q

@[simp]
theorem glued_mk {α : Type*} (b : Bool) (e e' : α × α) :
    Glued b s(e, e') ↔ if b then e.1 = e'.2 ∧ e'.1 = e.2 else e.1 = e.2 ∧ e'.1 = e'.2 :=
  Iff.rfl

end PlatWord

namespace PermCube

variable {n m : ℕ} (C : PermCube m)

/-- A crossing of a cube: the arcs that enter it, each with its successor in the smoothing
`0`. -/
def quad (c : Fin m) : Quad C.Pt := s((C.fst c, C.flow (C.fst c)), (C.snd c, C.flow (C.snd c)))

/-- The crossings of a cube. -/
def code : Multiset (Quad C.Pt) := Finset.univ.val.map C.quad

variable {C}

theorem quad_cases {κ : Fin m} {x y z w : C.Pt} (h : C.quad κ = s((x, y), (z, w))) :
    (C.fst κ = x ∧ C.flow x = y ∧ C.snd κ = z ∧ C.flow z = w) ∨
      (C.snd κ = x ∧ C.flow x = y ∧ C.fst κ = z ∧ C.flow z = w) := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Prod.mk.injEq] at h1 h2
  · obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact Or.inr ⟨rfl, rfl, rfl, rfl⟩

/-- The successors at a crossing in a state. -/
theorem step_of_quad {κ : Fin m} {x y z w : C.Pt} (h : C.quad κ = s((x, y), (z, w)))
    (s : Fin m → Bool) :
    C.step s x = (if s κ then w else y) ∧ C.step s z = (if s κ then y else w) := by
  rcases quad_cases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    · subst h1 h3
      simp only [fst, snd] at h2 h4 ⊢
      rw [step_mark, step_mark]
      cases s κ <;> simp [h2, h4]

/-- The arcs that enter two different crossings differ. -/
theorem ne_of_quad {κ κ' : Fin m} (hne : κ ≠ κ') {x y z w x' y' z' w' : C.Pt}
    (h : C.quad κ = s((x, y), (z, w))) (h' : C.quad κ' = s((x', y'), (z', w'))) :
    x ≠ x' ∧ x ≠ z' ∧ z ≠ x' ∧ z ≠ z' := by
  have key : ∀ b b', C.mark (κ, b) ≠ C.mark (κ', b') := fun b b' he =>
    hne (Prod.mk.inj (C.mark_injective he)).1
  rcases quad_cases h with ⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -⟩ <;>
    rcases quad_cases h' with ⟨h1', -, h3', -⟩ | ⟨h1', -, h3', -⟩ <;>
      subst h1 h3 h1' h3' <;> exact ⟨key _ _, key _ _, key _ _, key _ _⟩

/-- The two arcs that enter a crossing differ. -/
theorem ne_of_quad_self {κ : Fin m} {x y z w : C.Pt} (h : C.quad κ = s((x, y), (z, w))) :
    x ≠ z := by
  rcases quad_cases h with ⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -⟩ <;> subst h1 h3 <;>
    exact fun he => Bool.noConfusion (Prod.mk.inj (C.mark_injective he)).2

variable (C)

/-- A cube drawn by a word: its crossings are those of a reading of the word that names every
arc, an arc that enters no crossing follows itself, and every reading of the word renames this
one. -/
structure Draws (w : List Piece) : Prop where
  /-- An arc that enters no crossing follows itself. -/
  fixed : ∀ x, (∀ d, C.mark d ≠ x) → C.flow x = x
  /-- The reading. -/
  exists_reading : ∃ N, Reads false w [] N C.code [] ∧ (∀ x, x ∈ N) ∧
    ∀ (β : Type) (N' : List β) (C' : Multiset (Quad β)), Reads false w [] N' C' [] →
      ∃ f : C.Pt → β, N.map f = N'

variable {C}

/-- **Replacing a part of a word.**  The crossings of a drawn cube split into those of the
part and the others.  A cube with the same others, with a reading of a new part, such that
readings of the new part come from readings of the old one, is drawn by the changed word. -/
theorem Draws.cut {w₁ p w₂ : List Piece} (h : C.Draws (w₁ ++ p ++ w₂)) :
    ∃ (l N₀ : List C.Pt) (C₀ : Multiset (Quad C.Pt)) (k : List C.Pt)
      (R : Multiset (Quad C.Pt)), Reads false p l N₀ C₀ k ∧ C.code = C₀ + R ∧
      ∀ {n : ℕ} (D : PermCube n) (g : C.Pt → D.Pt) (p' : List Piece) (N' : List D.Pt)
        (C' : Multiset (Quad D.Pt)), Reads false p' (l.map g) N' C' (k.map g) →
        D.code = C' + R.map (Quad.map g) → (∀ y, (∀ d, D.mark d ≠ y) → D.flow y = y) →
        (∀ x ∈ N₀, g x ∈ l.map g ++ N') → (∀ y, (∃ x, g x = y) ∨ y ∈ N') →
        (∀ (β : Type) (L N : List β) (C₁ : Multiset (Quad β)) (M : List β),
          L.length = l.length → Reads false p' L N C₁ M →
          ∃ N₁ C₂, Reads false p L N₁ C₂ M ∧ ∀ f : C.Pt → β, l.map f = L → N₀.map f = N₁ →
            ∃ f' : D.Pt → β, (∀ x, f' (g x) = f x) ∧ N'.map f' = N) →
        D.Draws (w₁ ++ p' ++ w₂) := by
  obtain ⟨N, hN, hmem, huniv⟩ := h.exists_reading
  obtain ⟨N₁₀, C₁₀, k, N₂, C₂, h10, h2, rfl, hC⟩ := reads_append.1 hN
  obtain ⟨N₁, C₁, l, N₀, C₀, h1, h0, rfl, rfl⟩ := reads_append.1 h10
  refine ⟨l, N₀, C₀, k, C₁ + C₂, h0, by rw [hC, add_left_comm, add_assoc], ?_⟩
  intro n D g p' N' C' hp' hD hfix hcov hsurj hback
  refine ⟨hfix, N₁.map g ++ N' ++ N₂.map g, ?_, fun y => ?_, fun β M' C'' hM => ?_⟩
  · refine reads_append.2 ⟨_, _, _, _, _, reads_append.2 ⟨_, _, _, _, _, h1.map g, hp', rfl, rfl⟩,
      h2.map g, rfl, ?_⟩
    rw [hD, Multiset.map_add, add_left_comm, add_assoc]
  · have hl : ∀ x ∈ l, x ∈ N₁ := fun x hx => (h1.mem_or_mem x hx).resolve_left List.not_mem_nil
    rcases hsurj y with ⟨x, rfl⟩ | hy
    · rcases List.mem_append.1 (hmem x) with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hx))
        · rcases List.mem_append.1 (hcov x hx) with hx | hx
          · obtain ⟨z, hz, hzx⟩ := List.mem_map.1 hx
            exact hzx ▸ List.mem_append_left _
              (List.mem_append_left _ (List.mem_map_of_mem (hl z hz)))
          · exact List.mem_append_left _ (List.mem_append_right _ hx)
      · exact List.mem_append_right _ (List.mem_map_of_mem hx)
    · exact List.mem_append_left _ (List.mem_append_right _ hy)
  · obtain ⟨M₁₀, D₁₀, K, M₂, D₂, g10, g2, rfl, rfl⟩ := reads_append.1 hM
    obtain ⟨M₁, D₁, L, M₀, D₀, g1, g0, rfl, rfl⟩ := reads_append.1 g10
    obtain ⟨el1, el⟩ := h1.lengths g1 rfl
    obtain ⟨M₀', D₀', hr, hext⟩ := hback β L M₀ D₀ K el.symm g0
    obtain ⟨e0, -⟩ := h0.lengths hr el
    obtain ⟨f, hf⟩ := huniv β _ _ (reads_append.2 ⟨_, _, _, _, _,
      reads_append.2 ⟨_, _, _, _, _, g1, hr, rfl, rfl⟩, g2, rfl, rfl⟩)
    rw [List.map_append, List.map_append] at hf
    obtain ⟨hf', hf2⟩ := List.append_inj hf (by simp [el1, e0])
    obtain ⟨hf1, hf0⟩ := List.append_inj hf' (by simp [el1])
    have hL : l.map f = L := (Reads.unique (hf1 ▸ h1.map f) g1).2
    obtain ⟨f', hg, hN'⟩ := hext f hL hf0
    refine ⟨f', ?_⟩
    have hfun : f' ∘ g = f := funext hg
    rw [List.map_append, List.map_append, List.map_map, List.map_map, hfun, hf1, hN', hf2]

/-- **Replacing a part of a word by one with the same crossings.** -/
theorem Draws.congr {w₁ p w₂ : List Piece} (h : C.Draws (w₁ ++ p ++ w₂)) (p' : List Piece)
    (hfwd : ∀ (l N : List C.Pt) (C₀ : Multiset (Quad C.Pt)) (k : List C.Pt),
      Reads false p l N C₀ k → ∃ N', Reads false p' l N' C₀ k ∧ (∀ x ∈ N, x ∈ l ++ N') ∧
        ∀ (β : Type) (L M : List β) (C₁ : Multiset (Quad β)) (K : List β),
          L.length = l.length → Reads false p' L M C₁ K →
          ∃ N₁ C₂, Reads false p L N₁ C₂ K ∧
            ∀ f : C.Pt → β, l.map f = L → N.map f = N₁ → N'.map f = M) :
    C.Draws (w₁ ++ p' ++ w₂) := by
  obtain ⟨l, N₀, C₀, k, R, h0, hC, hcut⟩ := h.cut
  obtain ⟨N', hp', hcov, hback⟩ := hfwd l N₀ C₀ k h0
  refine hcut C id p' N' C₀ (by simpa using hp') ?_ h.fixed (by simpa using hcov)
    (fun y => Or.inl ⟨y, rfl⟩) fun β L M C₁ K hl hM => ?_
  · have hid : Quad.map (id : C.Pt → C.Pt) = id := by simp [Quad.map, Sym2.map_id]
    rw [hC, hid, Multiset.map_id]
  · obtain ⟨N₁, C₂, hr, hf⟩ := hback β L M C₁ K hl hM
    exact ⟨N₁, C₂, hr, fun f h1 h2 => ⟨f, fun _ => rfl, hf f h1 h2⟩⟩

namespace Erasing

variable (E : Erasing C n)

/-- The crossings of the erased cube. -/
theorem code_cube :
    E.cube.code = (Finset.univ.val.map fun c => C.quad (E.keep c)).map (Quad.map E.cls) := by
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun c _ => ?_
  have key : ∀ b, E.cube.flow (E.cls (C.mark (E.keep c, b))) =
      E.cls (C.flow (C.mark (E.keep c, b))) := fun b => by
    rw [E.flow_cls ⟨c, b, rfl⟩, Erasing.base, step_mark, E.ext_keep, Bool.xor_false]
  exact congrArg₂ (fun e e' => s(e, e')) (Prod.ext rfl (key false)) (Prod.ext rfl (key true))

/-- An arc that enters no crossing of the erased cube follows itself. -/
theorem fixed_cube (y : E.cube.Pt) (hy : ∀ d, E.cube.mark d ≠ y) : E.cube.flow y = y :=
  E.flow_cls_of_forall fun x ⟨c, b, hx⟩ he => hy (c, b) ((congrArg E.cls hx).trans he)

/-- A renaming that glues every erased crossing passes to the erased cube. -/
theorem exists_lift (hfix : ∀ x, (∀ d, C.mark d ≠ x) → C.flow x = x) {β : Type*}
    (f : C.Pt → β)
    (hf : ∀ d, (∀ c, E.keep c ≠ d) → Glued (E.fixed d) (Quad.map f (C.quad d))) :
    ∃ f' : E.cube.Pt → β, ∀ x, f' (E.cls x) = f x := by
  refine ⟨Quot.lift f fun x y ⟨hx, hxy⟩ => ?_, fun x => rfl⟩
  subst hxy
  by_cases hm : ∃ d, C.mark d = x
  · obtain ⟨⟨d, b⟩, rfl⟩ := hm
    have h : ∀ c, E.keep c ≠ d := fun c hc => hx ⟨c, b, by rw [hc]⟩
    rw [Erasing.base, step_mark, E.ext_of_forall_ne _ h]
    have hg := hf d h
    rw [quad, Quad.map_mk, glued_mk] at hg
    cases hb : E.fixed d <;> rw [hb] at hg <;> cases b <;> simp_all
  · have hm' : ∀ d, C.mark d ≠ x := fun d hd => hm ⟨d, hd⟩
    rw [Erasing.base, C.step_of_forall_ne _ hm', hfix x hm']

/-- The erased crossings are glued in the erased cube. -/
theorem glued_cls {d : Fin m} (h : ∀ c, E.keep c ≠ d) :
    Glued (E.fixed d) (Quad.map E.cls (C.quad d)) := by
  have key : ∀ b, E.cls (C.mark (d, b)) = E.cls (C.flow (C.mark (d, b ^^ E.fixed d))) :=
    fun b => Quot.sound ⟨fun ⟨c, b', hc⟩ => h c (Prod.mk.inj (C.mark_injective hc)).1, by
      rw [Erasing.base, step_mark, E.ext_of_forall_ne _ h]⟩
  have h0 := key false
  have h1 := key true
  rw [quad, Quad.map_mk, glued_mk]
  cases hb : E.fixed d <;> rw [hb] at h0 h1 <;> simpa using ⟨h0, h1⟩

end Erasing

/-- A crossing in the code of a cube. -/
theorem exists_crossing {q : Quad C.Pt} {R : Multiset (Quad C.Pt)} (h : C.code = q ::ₘ R) :
    ∃ κ, C.quad κ = q ∧ (Finset.univ.erase κ).val.map C.quad = R := by
  obtain ⟨κ, -, rfl⟩ := Multiset.mem_map.1 (h ▸ Multiset.mem_cons_self q R : q ∈ C.code)
  refine ⟨κ, rfl, ?_⟩
  rw [code, ← Finset.insert_erase (Finset.mem_univ κ),
    Finset.insert_val_of_notMem (Finset.notMem_erase κ _), Multiset.map_cons] at h
  exact (Multiset.cons_inj_right _).1 h

/-- **Erasing a named crossing.** -/
theorem exists_erasing₁ {C : PermCube (n + 1)} {q : Quad C.Pt} {R : Multiset (Quad C.Pt)}
    (h : C.code = q ::ₘ R) :
    ∃ κ : Fin (n + 1), C.quad κ = q ∧ ∀ b, ∀ E : Erasing C n,
      E = ⟨κ.succAbove, Fin.succAbove_right_injective, fun _ => b⟩ →
      E.cube.code = R.map (Quad.map E.cls) := by
  obtain ⟨κ, hκ, hR⟩ := exists_crossing h
  refine ⟨κ, hκ, fun b E hE => ?_⟩
  subst hE
  rw [Erasing.code_cube, ← hR]
  congr 1
  have : Finset.univ.erase κ = Finset.univ.map ⟨κ.succAbove, Fin.succAbove_right_injective⟩ := by
    ext d
    simp [Fin.exists_succAbove_eq_iff]
  rw [this, Finset.map_val, Multiset.map_map]
  rfl

/-- **Erasing two named crossings.** -/
theorem exists_erasing₂ {C : PermCube (n + 2)} {q q' : Quad C.Pt} {R : Multiset (Quad C.Pt)}
    (h : C.code = q ::ₘ q' ::ₘ R) (b b' : Bool) :
    ∃ (E : Erasing C n) (κ κ' : Fin (n + 2)), κ ≠ κ' ∧ C.quad κ = q ∧ C.quad κ' = q' ∧
      E.fixed κ = b ∧ E.fixed κ' = b' ∧ (∀ d, d = κ ∨ d = κ' ∨ ∃ c, E.keep c = d) ∧
      (∀ c, E.keep c ≠ κ ∧ E.keep c ≠ κ') ∧ E.cube.code = R.map (Quad.map E.cls) := by
  obtain ⟨κ, hκ, hR⟩ := exists_crossing h
  obtain ⟨κ', hκ', hq'⟩ := Multiset.mem_map.1 (hR ▸ Multiset.mem_cons_self q' R :
    q' ∈ (Finset.univ.erase κ).val.map C.quad)
  have hmem : κ' ∈ Finset.univ.erase κ := Finset.mem_def.2 hκ'
  have hne : κ ≠ κ' := (Finset.ne_of_mem_erase hmem).symm
  set S := (Finset.univ.erase κ).erase κ'
  have hcard : S.card = n := by
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ κ),
      Finset.card_univ, Fintype.card_fin]
    rfl
  let e := S.orderEmbOfFin hcard
  let E : Erasing C n := ⟨e, e.injective, update (fun _ => b) κ' b'⟩
  refine ⟨E, κ, κ', hne, hκ, hq', update_of_ne hne b' (fun _ => b),
    update_self (f := fun _ => b) κ' b', fun d => ?_, fun c => ?_,
    ?_⟩
  · by_cases hd : d ∈ S
    · obtain ⟨c, hc⟩ := (Finset.range_orderEmbOfFin S hcard).symm ▸ (Finset.mem_coe.2 hd)
      exact Or.inr (Or.inr ⟨c, hc⟩)
    · simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at hd
      rcases hd with hd | hd
      · exact Or.inr (Or.inl hd)
      · exact Or.inl hd
  · have hc := Finset.orderEmbOfFin_mem S hcard c
    simp only [S, Finset.mem_erase] at hc
    exact ⟨hc.2.1, hc.1⟩
  · rw [Erasing.code_cube]
    congr 1
    have hmap : Finset.univ.map e.toEmbedding = S := Finset.map_orderEmbOfFin_univ S hcard
    rw [← Finset.insert_erase hmem, Finset.insert_val_of_notMem (Finset.notMem_erase κ' _),
      Multiset.map_cons, hq'] at hR
    have hR' := (Multiset.cons_inj_right _).1 hR
    rw [← hR', show (Finset.univ.erase κ).erase κ' = S from rfl, ← hmap, Finset.map_val,
      Multiset.map_map]
    rfl

end PermCube

end KhovanovB
