/-
The maps of annuli along ways that correspond around a region.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkedRegion
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MovieSquares
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionWindows

/-!
# Annuli around a region

A turnback travels through the towers of two diagrams along ways that correspond around a region.
Given the region maps at the cuts of the ways and spanned windows for the passes of the second
diagram, the maps of an annulus born or dying agree up to a scalar with the region maps at their
ends.

## Main definitions

* `FoamCat.HasSpannedRange`: spanned maps between ranges of stages of two towers.

## Main results

* `FoamCat.exists_smul_movie`: movies between two pairs of towers.
* `FoamCat.TangleMarking.head?_turnbackTower`: the lowest stage stays.
* `FoamCat.TangleMarking.exists_smul_birth`, `FoamCat.TangleMarking.exists_smul_death`: the maps
  of annuli.
-/

open CategoryTheory BarNatan Bicategory Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {n₀ b₀ b d d' : ℕ}

variable (k) in
/-- In two towers that differ at most in `len` stages from `lo` on, the maps between these stages
are the multiples of one. -/
def HasSpannedRange (n lo len : ℕ) (S S₂ : List TowerStage) : Prop :=
  ∀ (P W W₂ R : List TowerStage) (l e : ℕ) (_ : towerAfter n P = l) (hW : towerAfter l W = e)
    (hW₂ : towerAfter l W₂ = e), S = P ++ (W ++ R) → S₂ = P ++ (W₂ ++ R) → P.length = lo →
    W.length = len → W₂.length = len →
    ∃ D : towerArrow k l W hW ⟶ towerArrow k l W₂ hW₂, ∀ u, ∃ x : k, u = x • D

/-- A composite with an isomorphism is spanned when the maps of one end to itself are. -/
theorem HasSpannedRange.of_isIso {S S₂ : List TowerStage} {lo len : ℕ}
    (h : HasSpannedRange k n₀ lo len S S ∨ HasSpannedRange k n₀ lo len S₂ S₂)
    {P W W₂ R : List TowerStage} {l e : ℕ} (hP : towerAfter n₀ P = l) (hW : towerAfter l W = e)
    (hW₂ : towerAfter l W₂ = e) (eS : S = P ++ (W ++ R)) (eS₂ : S₂ = P ++ (W₂ ++ R))
    (hlP : P.length = lo) (hlW : W.length = len) (hlW₂ : W₂.length = len)
    (g : towerArrow k l W hW ⟶ towerArrow k l W₂ hW₂) [IsIso g] :
    ∃ D : towerArrow k l W hW ⟶ towerArrow k l W₂ hW₂, ∀ u, ∃ x : k, u = x • D :=
  spanned_of_isIso g <| h.imp (fun h => h P W W R l e hP hW hW eS eS hlP hlW hlW)
    fun h => h P W₂ W₂ R l e hP hW₂ hW₂ eS₂ eS₂ hlP hlW₂ hlW₂

/-- Region maps of towers given by other names. -/
theorem IsRegionMap.congr {S S' S₁ S₁' : List TowerStage} {lo : ℕ} {hS : towerAfter n₀ S = b₀}
    {hS' : towerAfter n₀ S' = b₀} {E : towerArrow k n₀ S hS ⟶ towerArrow k n₀ S' hS'}
    (hE : IsRegionMap lo d d' E) (e : S₁ = S) (e' : S₁' = S') {hS₁ : towerAfter n₀ S₁ = b₀}
    {hS₁' : towerAfter n₀ S₁' = b₀} :
    IsRegionMap lo d d' (eqToHom (towerArrow_congr e hS₁ hS) ≫ E ≫
      eqToHom (towerArrow_congr e'.symm hS' hS₁')) := by
  subst e e'
  simpa using hE

/-- **Movies between two pairs of towers with region maps** agree with these up to a scalar, if
a movie on the second side vanishes only when one of its ends does. -/
theorem exists_smul_movie {X Y X' Y' : List TowerStage} {hX : towerAfter n₀ X = b₀}
    {hY : towerAfter n₀ Y = b₀} {hX' : towerAfter n₀ X' = b₀} {hY' : towerAfter n₀ Y' = b₀}
    {e₀ : towerArrow k n₀ X hX ≅ towerArrow k n₀ X' hX'}
    {e₁ : towerArrow k n₀ Y hY ≅ towerArrow k n₀ Y' hY'}
    (he₀ : IsRegionMap (2 * b) (2 * d - 1) (2 * d' - 1) e₀.hom)
    (he₁ : IsRegionMap (2 * b) (2 * d - 1) (2 * d' - 1) e₁.hom)
    {S S' : ℕ → List TowerStage} {hS : ∀ t, towerAfter n₀ (S t) = b₀}
    {hS' : ∀ t, towerAfter n₀ (S' t) = b₀}
    {f : ∀ t, towerArrow k n₀ (S t) (hS t) ⟶ towerArrow k n₀ (S (t + 1)) (hS (t + 1))}
    {f' : ∀ t, towerArrow k n₀ (S' t) (hS' t) ⟶ towerArrow k n₀ (S' (t + 1)) (hS' (t + 1))}
    {ps : List (List (ℕ × ℕ) × List (ℕ × ℕ))} {Q Q' : ℕ → Prop} (hd : 0 < d) (hd' : 0 < d')
    (hcorr : ∀ p ∈ ps, Corresponds b d d' p.1 p.2)
    (hmove : ∀ t s, (ps.map Prod.fst).flatten[t]? = some s → IsMovieStep (2 * s.1) (Q t) (f t))
    (hmove' : ∀ t s, (ps.map Prod.snd).flatten[t]? = some s → IsMovieStep (2 * s.1) (Q' t) (f' t))
    (hhead : ∀ t, (S (t + 1)).head? = (S t).head?)
    (hhead' : ∀ t, (S' (t + 1)).head? = (S' t).head?)
    (hlen : ∀ t, 2 * (b + d) + 1 ≤ (S t).length) (hlen' : ∀ t, 2 * (b + d') + 1 ≤ (S' t).length)
    (h₀ : S 0 = X) (h₀' : S' 0 = X') {L L' : ℕ} (hL : (ps.map Prod.fst).flatten.length = L)
    (hL' : (ps.map Prod.snd).flatten.length = L') (h₁ : S L = Y) (h₁' : S' L' = Y')
    (hmid : ∀ j, 0 < j → j < ps.length →
      ∃ E : towerArrow k n₀ (S (pieceStart (ps.map Prod.fst) j)) (hS _) ⟶
        towerArrow k n₀ (S' (pieceStart (ps.map Prod.snd) j)) (hS' _),
        IsRegionMap (2 * b) (2 * d - 1) (2 * d' - 1) E)
    (hspan : ∀ j (x y : List (ℕ × ℕ)), ps[j]? = some (x, y) →
      (∀ s ∈ y, b ≤ s.1 ∧ s.1 < b + d') → y ≠ [] →
      ∀ (P W W₂ R : List TowerStage) (l e : ℕ) (_ : towerAfter n₀ P = l)
        (hW : towerAfter l W = e) (hW₂ : towerAfter l W₂ = e)
        (g : towerArrow k l W hW ⟶ towerArrow k l W₂ hW₂),
        S' (pieceStart (ps.map Prod.snd) j) = P ++ (W ++ R) →
        S' (pieceStart (ps.map Prod.snd) j + y.length) = P ++ (W₂ ++ R) →
        P.length = 2 * b → W.length = 2 * d' + 1 → W₂.length = 2 * d' + 1 →
        ((∀ t < y.length, Q' (pieceStart (ps.map Prod.snd) j + t)) → IsIso g) →
        ∃ D : towerArrow k l W hW ⟶ towerArrow k l W₂ hW₂, ∀ u, ∃ a : k, u = a • D)
    {F : towerArrow k n₀ X hX ⟶ towerArrow k n₀ Y hY}
    {F' : towerArrow k n₀ X' hX' ⟶ towerArrow k n₀ Y' hY'}
    {p₀ : towerObj k n₀ X hX = towerObj k n₀ (S 0) (hS 0)}
    {p₁ : towerObj k n₀ (S L) (hS L) = towerObj k n₀ Y hY}
    {q₀ : towerObj k n₀ X' hX' = towerObj k n₀ (S' 0) (hS' 0)}
    {q₁ : towerObj k n₀ (S' L') (hS' L') = towerObj k n₀ Y' hY'}
    (hF : F = (eqToHom p₀ ≫ seqComp (X := fun t => towerObj k n₀ (S t) (hS t)) f L ≫
      eqToHom p₁ : towerObj k n₀ X hX ⟶ towerObj k n₀ Y hY))
    (hF' : F' = (eqToHom q₀ ≫ seqComp (X := fun t => towerObj k n₀ (S' t) (hS' t)) f' L' ≫
      eqToHom q₁ : towerObj k n₀ X' hX' ⟶ towerObj k n₀ Y' hY'))
    (hes : F' = 0 → 𝟙 (towerArrow k n₀ X' hX') = 0 ∨ 𝟙 (towerArrow k n₀ Y' hY') = 0) :
    ∃ c : k, F ≫ e₁.hom = c • (e₀.hom ≫ F') := by
  subst h₀ h₁ h₀' h₁'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, seqComp_towerObj f] at hF
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, seqComp_towerObj f'] at hF'
  subst hF hF'
  by_cases hz : seqComp (X := fun t => towerArrow k n₀ (S t) (hS t)) f L = 0
  · exact ⟨0, by rw [hz, Limits.zero_comp, zero_smul]⟩
  by_cases hz' : seqComp (X := fun t => towerArrow k n₀ (S' t) (hS' t)) f' L' = 0
  · refine absurd ?_ hz
    rcases hes hz' with h | h
    · rw [← Category.id_comp (seqComp f L), show 𝟙 _ = e₀.hom ≫ e₀.inv from e₀.hom_inv_id.symm,
        ← Category.comp_id e₀.hom, h, Limits.comp_zero, Limits.zero_comp, Limits.zero_comp]
    · rw [← Category.comp_id (seqComp f L), show 𝟙 _ = e₁.hom ≫ e₁.inv from e₁.hom_inv_id.symm,
        ← Category.comp_id e₁.hom, h, Limits.comp_zero, Limits.zero_comp, Limits.comp_zero]
  have eN : pieceStart (ps.map Prod.fst) ps.length = L := by
    rw [pieceStart, List.take_of_length_le (by simp), hL]
  have eN' : pieceStart (ps.map Prod.snd) ps.length = L' := by
    rw [pieceStart, List.take_of_length_le (by simp), hL']
  subst eN eN'
  have hE : ∀ j, ∃ E : towerArrow k n₀ (S (pieceStart (ps.map Prod.fst) j)) (hS _) ⟶
      towerArrow k n₀ (S' (pieceStart (ps.map Prod.snd) j)) (hS' _),
      j ≤ ps.length → IsRegionMap (2 * b) (2 * d - 1) (2 * d' - 1) E := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨e₀.hom, fun _ => he₀⟩
    rcases Nat.lt_trichotomy j ps.length with hj' | rfl | hj'
    · obtain ⟨E, hE⟩ := hmid j hj hj'
      exact ⟨E, fun _ => hE⟩
    · exact ⟨e₁.hom, fun _ => he₁⟩
    · exact ⟨0, fun h => absurd h (by omega)⟩
  choose E hE using hE
  obtain ⟨c, hc⟩ := eqUpToUnit_movie (Q := Q) (Q' := Q') hd hd' hcorr hmove hmove' hhead hhead'
    (fun j _ => ⟨hlen _, hlen' _⟩) (E := E) hE hspan hz hz'
  refine ⟨c, ?_⟩
  rw [← (hE _ le_rfl).unique he₁, ← (hE 0 (Nat.zero_le _)).unique (E₁ := e₀.hom) he₀]
  exact hc

variable {α : Type*}

/-- A cut between two pieces is inside the way. -/
theorem pieceStart_pos_lt {ls : List (List α)} (h : ∀ x ∈ ls, x ≠ []) {n : ℕ} (hn : 0 < n)
    (hn' : n < ls.length) : 0 < pieceStart ls n ∧ pieceStart ls n < ls.flatten.length := by
  have h₀ := pieceStart_succ (ls := ls) n
  rw [List.getElem?_eq_getElem hn', Option.elim_some] at h₀
  have h₁ := pieceStart_le (ls := ls) (n + 1)
  have h₂ := List.length_pos_of_ne_nil (h _ (List.getElem_mem hn'))
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h₃ := pieceStart_succ (ls := ls) j
  rw [List.getElem?_eq_getElem (show j < ls.length by omega), Option.elim_some] at h₃
  have h₄ := List.length_pos_of_ne_nil (h _ (List.getElem_mem (show j < ls.length by omega)))
  omega

/-- A turned way is the turned pieces in the turned order. -/
theorem pieceStart_reverse (ls : List (List α)) (n : ℕ) :
    pieceStart (ls.map List.reverse).reverse n + pieceStart ls (ls.length - n) =
      ls.flatten.length := by
  conv_rhs => rw [← List.take_append_drop (ls.length - n) ls, List.flatten_append,
    List.length_append, Nat.add_comm]
  rw [pieceStart, pieceStart, List.take_reverse, List.length_map]
  simp [List.length_flatten, List.map_reverse, ← List.map_drop, Function.comp_def]

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v} (M : TangleMarking T)
  (M' : TangleMarking T')

/-- A turnback tower has a stage at every level and one at every layer. -/
theorem length_turnbackTower (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r) (J : List (ℕ × ℕ))
    (a : ℕ) (δ : ℤ) : (M.turnbackTower t m i J a δ).length = 2 * T.layers.length + 1 := by
  rw [turnbackTower_eq, levelTower_eq_stagePairs, List.length_cons,
    length_stagePairs _ _ _ _ _ _ (by rw [Nat.zero_add])]

/-- **The lowest stage of the towers of a turnback stays**: arcs below and no mark there. -/
theorem head?_turnbackTower (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r) {J : List (ℕ × ℕ)}
    (hJ : ∀ s ∈ J, s ∈ M.path i) (hpt : ∀ c, 0 < (M.point c).1) (a : ℕ) (δ : ℤ) :
    (M.turnbackTower t m i J a δ).head? =
      some (straightStage (-((oddCrossings (cableBase m) T.layers / 2 : ℕ) : ℤ))
        (-((oddCrossings (cableBase m) T.layers / 2 : ℕ) : ℤ))) := by
  rw [turnbackTower_eq, levelTower_eq_stagePairs, List.head?_cons, junctionStage_zero]
  · cases hl : T.layers[0]? with
    | none => simp [aboveMultiplicities, belowMultiplicities, hl]
    | some l =>
      simp only [aboveMultiplicities, belowMultiplicities, hl, Option.elim_some]
      have hdom : levelWord u T.layers 0 = l.dom TangleStrand.reverse PEmpty.elim :=
        (levelWord_eq T.isPath).1 0 l hl
      have key := map_bottomSlots l 0
      rw [← hdom] at key
      have hlen := congrArg List.length key
      simp only [List.length_map] at hlen
      refine List.ext_getElem (by simpa using hlen) fun p h₁ h₂ => ?_
      have hp := List.getElem_of_eq key (i := p) (by simpa using h₁)
      simp only [List.getElem_map, Option.map_eq_some_iff] at hp ⊢
      obtain ⟨σ, hσ, e⟩ := hp
      have hnone : σ.strand.1 = none := by
        rw [e]
        simp [levelWord]
      have hs : segmentAt T.layers (0, (bottomSlots l)[p]'(by simpa using h₁)) = some σ := by
        simp [segmentAt, hl, hσ]
      rw [segmentBase, hs, Option.elim_some, e, if_neg fun hmem => ?_, Nat.add_zero]
      obtain ⟨τ, hτ, hc⟩ := (M.isCircuit i).1.2.2.1 _ (hJ _ hmem)
      obtain rfl := Option.some_injective _ (hs.symm.trans hτ)
      simp [hnone] at hc
  · exact Finset.sum_eq_zero fun c _ => if_neg (hpt c).ne'

variable {i : Fin r} {a : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
  {ps : List (List (ℕ × ℕ) × List (ℕ × ℕ))}

/-- A piece that is not a run outside is not the first, and the one before it is outside. -/
theorem exists_outside_before (hfirst : ∀ p ∈ ps.head?, ∃ s,
      (s.1 < b ∨ b + d ≤ s.1) ∧ p.1 = [s])
    (hadj : ∀ n, ∀ hn : n + 1 < ps.length,
      (∃ s, (s.1 < b ∨ b + d ≤ s.1) ∧ ps[n].1 = [s]) ∨
        ∃ s, (s.1 < b ∨ b + d ≤ s.1) ∧ ps[n + 1].1 = [s])
    (hcorr : ∀ p ∈ ps, Corresponds b d d' p.1 p.2) {j : ℕ} (hj : j < ps.length)
    (hin : ∀ s ∈ ps[j].2, b ≤ s.1 ∧ s.1 < b + d') :
    ∃ n, ∃ hn : n + 1 = j, ∃ s, (s.1 < b ∨ b + d ≤ s.1) ∧ (ps[n]'(by omega)).1 = [s] := by
  have hno : ¬ ∃ s, (s.1 < b ∨ b + d ≤ s.1) ∧ ps[j].1 = [s] := by
    rintro ⟨s, hs, e⟩
    rcases hcorr _ (List.getElem_mem hj) with ⟨z, hz, -, ey⟩ | ⟨-, -, hx, -⟩
    · have := moveLevel_outside (d' := d') hz
      have := hin (moveLevel b d d' z) (by simp [ey])
      omega
    · have := hx s (by simp [e])
      omega
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := by
    refine ⟨j - 1, ?_⟩
    by_contra h
    obtain rfl : j = 0 := by omega
    exact hno (hfirst _ (by simp [List.head?_eq_getElem?, hj]))
  exact ⟨n, rfl, (hadj n hj).resolve_right hno⟩

/-- **The maps of an annulus born agree** with the region maps up to a scalar. -/
theorem exists_smul_birth (hd : 0 < d) (hd' : 0 < d') (hb : b + d ≤ T.layers.length)
    (hb' : b + d' ≤ T'.layers.length) (hpt : ∀ c, 0 < (M.point c).1)
    (hpt' : ∀ c, 0 < (M'.point c).1) (hp : M.path i = (ps.map Prod.fst).flatten)
    (hp' : M'.path i = (ps.map Prod.snd).flatten)
    (hcorr : ∀ p ∈ ps, Corresponds b d d' p.1 p.2)
    (hfirst : ∀ p ∈ ps.head?, ∃ s, (s.1 < b ∨ b + d ≤ s.1) ∧ p.1 = [s])
    (hadj : ∀ n, ∀ hn : n + 1 < ps.length,
      (∃ s, (s.1 < b ∨ b + d ≤ s.1) ∧ ps[n].1 = [s]) ∨
        ∃ s, (s.1 < b ∨ b + d ≤ s.1) ∧ ps[n + 1].1 = [s])
    (ha : a ≤ m i) (hi : m' i = m i + 2) (hti : t' i = t i)
    (hne : ∀ c, c ≠ i → t' c = t c ∧ m' c = m c)
    {e₀ : towerArrow k u.length (M.colourTower t m) (M.towerAfter_colourTower t m) ≅
      towerArrow k u.length (M'.colourTower t m) (M'.towerAfter_colourTower t m)}
    (he₀ : IsRegionMap (2 * b) (2 * d - 1) (2 * d' - 1) e₀.hom)
    {e₁ : towerArrow k u.length (M.colourTower t' m') (M.towerAfter_colourTower t' m') ≅
      towerArrow k u.length (M'.colourTower t' m') (M'.towerAfter_colourTower t' m')}
    (he₁ : IsRegionMap (2 * b) (2 * d - 1) (2 * d' - 1) e₁.hom)
    (hmid : ∀ n, 0 < n → n < ps.length →
      ∃ E : towerArrow k u.length (M.turnbackTower t m i ((ps.take n).map Prod.fst).flatten a (-1))
          (M.towerAfter_turnbackTower t m i _ a _) ⟶
        towerArrow k u.length (M'.turnbackTower t m i ((ps.take n).map Prod.snd).flatten a (-1))
          (M'.towerAfter_turnbackTower t m i _ a _),
        IsRegionMap (2 * b) (2 * d - 1) (2 * d' - 1) E)
    (hend : ∀ n, ∀ hn : n + 1 < ps.length, (∃ s, (s.1 < b ∨ b + d ≤ s.1) ∧ ps[n].1 = [s]) →
      HasSpannedRange k u.length (2 * b) (2 * d' + 1)
        (M'.turnbackTower t m i ((ps.take (n + 1)).map Prod.snd).flatten a (-1))
        (M'.turnbackTower t m i ((ps.take (n + 1)).map Prod.snd).flatten a (-1)))
    (hlast : ∀ n, n + 2 = ps.length → (∀ p ∈ ps.getLast?, ∀ s ∈ p.2, b ≤ s.1 ∧ s.1 < b + d') →
      HasSpannedRange k u.length (2 * b) (2 * d' + 1)
        (M'.turnbackTower t m i ((ps.take (n + 1)).map Prod.snd).flatten a (-1))
        (M'.colourTower t' m'))
    {f : M.cableObj k t m ⟶ M.cableObj k t' m'} {f' : M'.cableObj k t m ⟶ M'.cableObj k t' m'}
    (hf : M.IsGenMap .cup i a t t' m m' f) (hf' : M'.IsGenMap .cup i a t t' m m' f')
    (hes : f' = 0 → 𝟙 (M'.cableObj k t m) = 0 ∨ 𝟙 (M'.cableObj k t' m') = 0) :
    ∃ c : k, f ≫ e₁.hom = c • (e₀.hom ≫ f') := by
  obtain ⟨-, -, -, h₀, hL, F, eX, eY, ⟨hseq, -⟩, rfl⟩ := hf
  obtain ⟨-, -, -, h₀', hL', F', eX', eY', ⟨hseq', -⟩, rfl⟩ := hf'
  obtain ⟨g, hg, rfl⟩ :=
    IsMoveSequence.exists_seqComp (M.towerAfter_birthTower t t' m m' i a) hseq
  obtain ⟨g', hg', rfl⟩ :=
    IsMoveSequence.exists_seqComp (M'.towerAfter_birthTower t t' m m' i a) hseq'
  have hnil : ∀ x ∈ ps.map Prod.fst, x ≠ [] := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    rcases hcorr p hp with ⟨s, -, e, -⟩ | ⟨e, -⟩ <;> simp [e]
  have hnil' : ∀ x ∈ ps.map Prod.snd, x ≠ [] := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    rcases hcorr p hp with ⟨s, -, -, e⟩ | ⟨-, e, -⟩ <;> simp [e]
  have step : ∀ {U : FramedTangle r u v} (N : TangleMarking U)
      {F : ∀ p, towerArrow k u.length (N.birthTower t t' m m' i a p)
          (N.towerAfter_birthTower t t' m m' i a p) ⟶
        towerArrow k u.length (N.birthTower t t' m m' i a (p + 1))
          (N.towerAfter_birthTower t t' m m' i a (p + 1))} {w : List (List (ℕ × ℕ))},
      N.path i = w.flatten →
      (∀ p < (N.path i).length, IsStageMove
        (junctionPosition (((N.path i)[p]?).getD (0, 0)).1) _ _ _ _ (F p)) →
      ∀ q s, w.flatten[q]? = some s →
        IsMovieStep (2 * s.1) (0 < q ∧ q + 1 < (N.path i).length) (F q) := by
    intro U N F w hw hF q s hs
    rw [← hw] at hs
    obtain ⟨hq, -⟩ := List.getElem?_eq_some_iff.1 hs
    obtain ⟨x, y, z, x', y', z', mm, c, hB, hB', g, hlift, -, hiso⟩ :=
      N.exists_birth_window i ha hi hti hne hq (hF q hq)
    obtain ⟨pre, post, _, _, _, _, _, _, e, e', hC, hpre, hfree, -⟩ :=
      N.exists_birth_step t m i k ha hi hti hne hq
    have hpos : junctionPosition (((N.path i)[q]?).getD (0, 0)).1 = 2 * s.1 := by simp [hs]
    rw [hpos] at hlift
    exact ⟨hpos ▸ (hF q hq).hasSpannedWindow e e' hpre hfree,
      x, y, z, x', y', z', mm, c, hB, hB', g, hlift, hiso⟩
  have hstate : ∀ {U : FramedTangle r u v} (N : TangleMarking U) (w : List (List (ℕ × ℕ))),
      (∀ x ∈ w, x ≠ []) → N.path i = w.flatten → ∀ j, 0 < j → j < w.length →
      N.birthTower t t' m m' i a (pieceStart w j) =
        N.turnbackTower t m i (w.take j).flatten a (-1) := by
    intro U N w hne hw j hj hj'
    obtain ⟨h₁, h₂⟩ := pieceStart_pos_lt hne hj hj'
    rw [birthTower, if_neg h₁.ne', if_neg (by rw [hw]; omega), hw, pieceStart,
      take_length_flatten]
  have hheads : ∀ {U : FramedTangle r u v} (N : TangleMarking U), (∀ c, 0 < (N.point c).1) →
      ∀ q, (N.birthTower t t' m m' i a (q + 1)).head? =
        (N.birthTower t t' m m' i a q).head? ∧
          (N.birthTower t t' m m' i a q).length = 2 * U.layers.length + 1 := by
    intro U N hN
    have key : ∀ q, ∃ J δ, (∀ s ∈ J, s ∈ N.path i) ∧
        N.birthTower t t' m m' i a q = N.turnbackTower t m i J a δ := by
      intro q
      rw [birthTower]
      split_ifs
      · exact ⟨[], 0, by simp, (N.turnbackTower_nil t m i a).symm⟩
      · exact ⟨N.path i, 0, fun s hs => hs, ((N.turnbackTower_path t m i a hi hne
          (by rw [hti, sub_self])).trans (N.turnbackTower_nil t' m' i a)).symm⟩
      · exact ⟨_, _, fun s => List.mem_of_mem_take, rfl⟩
    intro q
    obtain ⟨J, δ, hJ, e⟩ := key q
    obtain ⟨J', δ', hJ', e'⟩ := key (q + 1)
    rw [e, e', N.head?_turnbackTower t m i hJ hN, N.head?_turnbackTower t m i hJ' hN,
      N.length_turnbackTower]
    exact ⟨rfl, rfl⟩
  have hpos : 0 < (M.path i).length := (Nat.zero_le 1).trans_lt (M.one_lt_length_path i)
  have hpos' : 0 < (M'.path i).length := (Nat.zero_le 1).trans_lt (M'.one_lt_length_path i)
  refine exists_smul_movie (k := k) he₀ he₁ (S := M.birthTower t t' m m' i a)
    (S' := M'.birthTower t t' m m' i a) (f := g) (f' := g') hd hd' hcorr
    (step M hp hg) (step M' hp' hg') (fun q => (hheads M hpt q).1) (fun q => (hheads M' hpt' q).1)
    (fun q => by rw [(hheads M hpt q).2]; omega) (fun q => by rw [(hheads M' hpt' q).2]; omega)
    rfl rfl (congrArg List.length hp).symm (congrArg List.length hp').symm
    (by rw [birthTower, if_neg hpos.ne', if_pos le_rfl])
    (by rw [birthTower, if_neg hpos'.ne', if_pos le_rfl]) (fun j hj hj' => ?_) ?_
    (p₀ := eX) (p₁ := eY) (q₀ := eX') (q₁ := eY') ?hF ?hF' hes
  case hF => rfl
  case hF' => rfl
  · obtain ⟨E, hE⟩ := hmid j hj hj'
    have e := hstate M _ hnil hp j hj (by simpa using hj')
    have e' := hstate M' _ hnil' hp' j hj (by simpa using hj')
    rw [← List.map_take] at e e'
    exact ⟨_, hE.congr e e'⟩
  intro j x y hxy hin _ P W W₂ R l c hP hW hW₂ g₀ eW eW₂ hlP hlW hlW₂ hiso
  obtain ⟨hj, hpj⟩ := List.getElem?_eq_some_iff.1 hxy
  obtain ⟨n, rfl, hn⟩ := exists_outside_before hfirst hadj hcorr hj (by rwa [hpj])
  have hS := hstate M' _ hnil' hp' (n + 1) n.succ_pos (by simpa using hj)
  rw [← List.map_take] at hS
  have hsucc : pieceStart (ps.map Prod.snd) (n + 1 + 1) =
      pieceStart (ps.map Prod.snd) (n + 1) + y.length := by simp [pieceStart_succ, hxy]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hj' | hj'
  · have h₁ := pieceStart_pos_lt hnil' (n := n + 1) n.succ_pos (by simpa using hj)
    have h₂ := (pieceStart_pos_lt hnil' (n := n + 1 + 1) (Nat.succ_pos _)
      (by simpa using hj')).2
    rw [← hp'] at h₂
    have := hiso fun q hq => ⟨by omega, by omega⟩
    exact HasSpannedRange.of_isIso (.inl (hend n hj hn)) hP hW hW₂ (hS ▸ eW) eW₂ hlP hlW hlW₂ g₀
  · refine hlast n hj' (fun p hp => ?_) P W W₂ R l c hP hW hW₂ (hS ▸ eW) ?_ hlP hlW hlW₂
    · rw [List.getLast?_eq_getElem?, show ps.length - 1 = n + 1 by omega, hxy,
        Option.mem_some_iff] at hp
      subst hp
      exact hin
    · have e : pieceStart (ps.map Prod.snd) (n + 1 + 1) = (M'.path i).length := by
        rw [hp', pieceStart, List.take_of_length_le (by simp; omega)]
      rw [← eW₂, ← hsucc, e, birthTower, if_neg hpos'.ne', if_pos le_rfl]

/-- **The maps of an annulus dying agree** with the region maps up to a scalar. -/
theorem exists_smul_death (hd : 0 < d) (hd' : 0 < d') (hb : b + d ≤ T.layers.length)
    (hb' : b + d' ≤ T'.layers.length) (hpt : ∀ c, 0 < (M.point c).1)
    (hpt' : ∀ c, 0 < (M'.point c).1) (hp : M.path i = (ps.map Prod.fst).flatten)
    (hp' : M'.path i = (ps.map Prod.snd).flatten)
    (hcorr : ∀ p ∈ ps, Corresponds b d d' p.1 p.2)
    (hfirst : ∀ p ∈ ps.head?, ∃ s, (s.1 < b ∨ b + d ≤ s.1) ∧ p.1 = [s])
    (hadj : ∀ n, ∀ hn : n + 1 < ps.length,
      (∃ s, (s.1 < b ∨ b + d ≤ s.1) ∧ ps[n].1 = [s]) ∨
        ∃ s, (s.1 < b ∨ b + d ≤ s.1) ∧ ps[n + 1].1 = [s])
    (ha : a ≤ m i) (hi : m' i = m i + 2) (hti : t' i = t i)
    (hne : ∀ c, c ≠ i → t' c = t c ∧ m' c = m c)
    {e₀ : towerArrow k u.length (M.colourTower t m) (M.towerAfter_colourTower t m) ≅
      towerArrow k u.length (M'.colourTower t m) (M'.towerAfter_colourTower t m)}
    (he₀ : IsRegionMap (2 * b) (2 * d - 1) (2 * d' - 1) e₀.hom)
    {e₁ : towerArrow k u.length (M.colourTower t' m') (M.towerAfter_colourTower t' m') ≅
      towerArrow k u.length (M'.colourTower t' m') (M'.towerAfter_colourTower t' m')}
    (he₁ : IsRegionMap (2 * b) (2 * d - 1) (2 * d' - 1) e₁.hom)
    (hmid : ∀ n, 0 < n → n < ps.length →
      ∃ E : towerArrow k u.length (M.turnbackTower t m i ((ps.take n).map Prod.fst).flatten a 1)
          (M.towerAfter_turnbackTower t m i _ a _) ⟶
        towerArrow k u.length (M'.turnbackTower t m i ((ps.take n).map Prod.snd).flatten a 1)
          (M'.towerAfter_turnbackTower t m i _ a _),
        IsRegionMap (2 * b) (2 * d - 1) (2 * d' - 1) E)
    (hend : ∀ n, ∀ hn : n + 1 < ps.length, (∃ s, (s.1 < b ∨ b + d ≤ s.1) ∧ ps[n].1 = [s]) →
      HasSpannedRange k u.length (2 * b) (2 * d' + 1)
        (M'.turnbackTower t m i ((ps.take (n + 1)).map Prod.snd).flatten a 1)
        (M'.turnbackTower t m i ((ps.take (n + 1)).map Prod.snd).flatten a 1))
    (hlast : ∀ n, n + 2 = ps.length → (∀ p ∈ ps.getLast?, ∀ s ∈ p.2, b ≤ s.1 ∧ s.1 < b + d') →
      HasSpannedRange k u.length (2 * b) (2 * d' + 1) (M'.colourTower t' m')
        (M'.turnbackTower t m i ((ps.take (n + 1)).map Prod.snd).flatten a 1))
    {f : M.cableObj k t' m' ⟶ M.cableObj k t m} {f' : M'.cableObj k t' m' ⟶ M'.cableObj k t m}
    (hf : M.IsGenMap .cap i a t' t m' m f) (hf' : M'.IsGenMap .cap i a t' t m' m f')
    (hes : f' = 0 → 𝟙 (M'.cableObj k t' m') = 0 ∨ 𝟙 (M'.cableObj k t m) = 0) :
    ∃ c : k, f ≫ e₀.hom = c • (e₁.hom ≫ f') := by
  obtain ⟨-, -, -, h₀, hL, F, eX, eY, ⟨hseq, -⟩, rfl⟩ := hf
  obtain ⟨-, -, -, h₀', hL', F', eX', eY', ⟨hseq', -⟩, rfl⟩ := hf'
  obtain ⟨g, hg, rfl⟩ :=
    IsMoveSequence.exists_seqComp (M.towerAfter_deathTower t' t m' m i a) hseq
  obtain ⟨g', hg', rfl⟩ :=
    IsMoveSequence.exists_seqComp (M'.towerAfter_deathTower t' t m' m i a) hseq'
  let qs := (ps.map fun p => (p.1.reverse, p.2.reverse)).reverse
  have hqs : qs.map Prod.fst = ((ps.map Prod.fst).map List.reverse).reverse := by
    simp [qs, Function.comp_def]
  have hqs' : qs.map Prod.snd = ((ps.map Prod.snd).map List.reverse).reverse := by
    simp [qs, Function.comp_def]
  have hqlen : qs.length = ps.length := by simp [qs]
  have hqcorr : ∀ p ∈ qs, Corresponds b d d' p.1 p.2 := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ ps, (z.1.reverse, z.2.reverse) = p := by
      simpa [qs] using hp
    rcases hcorr z hz with ⟨s, hs, e, e'⟩ | ⟨e, e', hx, hy⟩
    · exact .inl ⟨s, hs, by simp [e], by simp [e']⟩
    · exact .inr ⟨by simpa using e, by simpa using e', by simpa using hx, by simpa using hy⟩
  have hnil : ∀ x ∈ ps.map Prod.fst, x ≠ [] := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    rcases hcorr p hp with ⟨s, -, e, -⟩ | ⟨e, -⟩ <;> simp [e]
  have hnil' : ∀ x ∈ ps.map Prod.snd, x ≠ [] := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    rcases hcorr p hp with ⟨s, -, -, e⟩ | ⟨-, e, -⟩ <;> simp [e]
  have step : ∀ {U : FramedTangle r u v} (N : TangleMarking U)
      {F : ∀ p, towerArrow k u.length (N.deathTower t' t m' m i a p)
          (N.towerAfter_deathTower t' t m' m i a p) ⟶
        towerArrow k u.length (N.deathTower t' t m' m i a (p + 1))
          (N.towerAfter_deathTower t' t m' m i a (p + 1))} {w : List (List (ℕ × ℕ))},
      N.path i = w.flatten →
      (∀ p < (N.path i).length, IsStageMove
        (junctionPosition (((N.path i)[(N.path i).length - 1 - p]?).getD (0, 0)).1) _ _ _ _ (F p)) →
      ∀ q s, (w.map List.reverse).reverse.flatten[q]? = some s →
        IsMovieStep (2 * s.1) (0 < q ∧ q + 1 < (N.path i).length) (F q) := by
    intro U N F w hw hF q s hs
    rw [← List.reverse_flatten, ← hw] at hs
    obtain ⟨hq, -⟩ := List.getElem?_eq_some_iff.1 hs
    rw [List.length_reverse] at hq
    rw [List.getElem?_reverse hq] at hs
    obtain ⟨x, y, z, x', y', z', mm, c, hB, hB', g, hlift, -, hiso⟩ :=
      N.exists_death_window i ha hi hti hne hq (hF q hq)
    obtain ⟨pre, post, _, _, _, _, _, _, e, e', hC, hpre, hfree, -⟩ :=
      N.exists_death_step t m i k ha hi hti hne hq
    have hpos : junctionPosition (((N.path i)[(N.path i).length - 1 - q]?).getD (0, 0)).1 =
        2 * s.1 := by simp [hs]
    rw [hpos] at hlift
    exact ⟨hpos ▸ (hF q hq).hasSpannedWindow e e' hpre hfree,
      x, y, z, x', y', z', mm, c, hB, hB', g, hlift, hiso⟩
  have hstate : ∀ {U : FramedTangle r u v} (N : TangleMarking U) (w : List (List (ℕ × ℕ))),
      (∀ x ∈ w, x ≠ []) → N.path i = w.flatten → ∀ j, 0 < j → j < w.length →
      N.deathTower t' t m' m i a (pieceStart (w.map List.reverse).reverse j) =
        N.turnbackTower t m i (w.take (w.length - j)).flatten a 1 := by
    intro U N w hne hw j hj hj'
    obtain ⟨h₁, h₂⟩ := pieceStart_pos_lt hne (n := w.length - j) (by omega) (by omega)
    have h₃ := pieceStart_reverse w j
    rw [deathTower, if_neg (by omega), if_neg (by rw [hw]; omega), hw,
      show w.flatten.length - pieceStart (w.map List.reverse).reverse j =
        pieceStart w (w.length - j) by omega, pieceStart, take_length_flatten]
  have hheads : ∀ {U : FramedTangle r u v} (N : TangleMarking U), (∀ c, 0 < (N.point c).1) →
      ∀ q, (N.deathTower t' t m' m i a (q + 1)).head? =
        (N.deathTower t' t m' m i a q).head? ∧
          (N.deathTower t' t m' m i a q).length = 2 * U.layers.length + 1 := by
    intro U N hN
    have key : ∀ q, ∃ J δ, (∀ s ∈ J, s ∈ N.path i) ∧
        N.deathTower t' t m' m i a q = N.turnbackTower t m i J a δ := by
      intro q
      rw [deathTower]
      split_ifs
      · exact ⟨N.path i, 0, fun s hs => hs, ((N.turnbackTower_path t m i a hi hne
          (by rw [hti, sub_self])).trans (N.turnbackTower_nil t' m' i a)).symm⟩
      · exact ⟨[], 0, by simp, (N.turnbackTower_nil t m i a).symm⟩
      · exact ⟨_, _, fun s => List.mem_of_mem_take, rfl⟩
    intro q
    obtain ⟨J, δ, hJ, e⟩ := key q
    obtain ⟨J', δ', hJ', e'⟩ := key (q + 1)
    rw [e, e', N.head?_turnbackTower t m i hJ hN, N.head?_turnbackTower t m i hJ' hN,
      N.length_turnbackTower]
    exact ⟨rfl, rfl⟩
  have hlenq : (qs.map Prod.fst).flatten.length = (M.path i).length := by
    rw [hqs, ← List.reverse_flatten, List.length_reverse, hp]
  have hlenq' : (qs.map Prod.snd).flatten.length = (M'.path i).length := by
    rw [hqs', ← List.reverse_flatten, List.length_reverse, hp']
  have hpos : 0 < (M.path i).length := (Nat.zero_le 1).trans_lt (M.one_lt_length_path i)
  have hpos' : 0 < (M'.path i).length := (Nat.zero_le 1).trans_lt (M'.one_lt_length_path i)
  refine exists_smul_movie (k := k) he₁ he₀ (S := M.deathTower t' t m' m i a)
    (S' := M'.deathTower t' t m' m i a) (f := g) (f' := g') hd hd' hqcorr
    (hqs ▸ step M hp hg) (hqs' ▸ step M' hp' hg') (fun q => (hheads M hpt q).1)
    (fun q => (hheads M' hpt' q).1) (fun q => by rw [(hheads M hpt q).2]; omega)
    (fun q => by rw [(hheads M' hpt' q).2]; omega) rfl rfl hlenq hlenq'
    (by rw [deathTower, if_neg hpos.ne', if_pos le_rfl])
    (by rw [deathTower, if_neg hpos'.ne', if_pos le_rfl]) (fun j hj hj' => ?_) ?_
    (p₀ := eX) (p₁ := eY) (q₀ := eX') (q₁ := eY') ?hF ?hF' hes
  case hF => rfl
  case hF' => rfl
  · rw [hqlen] at hj'
    obtain ⟨E, hE⟩ := hmid (ps.length - j) (by omega) (by omega)
    have e := hstate M _ hnil hp j hj (by simpa using hj')
    have e' := hstate M' _ hnil' hp' j hj (by simpa using hj')
    rw [List.length_map, ← List.map_take] at e e'
    rw [← hqs] at e
    rw [← hqs'] at e'
    exact ⟨_, hE.congr e e'⟩
  intro j x y hxy hin _ P W W₂ R l c hP hW hW₂ g₀ eW eW₂ hlP hlW hlW₂ hiso
  obtain ⟨hj, hpj⟩ := List.getElem?_eq_some_iff.1 hxy
  rw [hqlen] at hj
  simp only [qs, List.getElem_reverse, List.length_map, List.getElem_map, Prod.mk.injEq] at hpj
  obtain ⟨n, hn, hout⟩ := exists_outside_before hfirst hadj hcorr
    (j := ps.length - 1 - j) (by omega)
    (fun s hs => hin s (by rw [← hpj.2]; exact List.mem_reverse.2 hs))
  have hsucc : pieceStart (qs.map Prod.snd) (j + 1) =
      pieceStart (qs.map Prod.snd) j + y.length := by simp [pieceStart_succ, hxy]
  have hT := hstate M' _ hnil' hp' (j + 1) j.succ_pos (by simp; omega)
  rw [List.length_map, ← List.map_take, ← hqs', hsucc,
    show ps.length - (j + 1) = n + 1 by omega] at hT
  rcases Nat.eq_zero_or_pos j with rfl | hj₀
  · refine hlast n (by omega) (fun p hp => ?_) P W W₂ R l c hP hW hW₂ ?_ (hT ▸ eW₂) hlP hlW hlW₂
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show ps.length - 1 < ps.length by
        omega), Option.mem_some_iff] at hp
      subst hp
      simp only [show ps.length - 1 - 0 = ps.length - 1 by omega] at hpj
      exact fun s hs => hin s (by rw [← hpj.2]; exact List.mem_reverse.2 hs)
    · rw [← eW]
      simp [pieceStart, deathTower]
  · have h₁ := pieceStart_pos_lt hnil' (n := ps.length - j) (by omega) (by simp; omega)
    have h₂ := pieceStart_reverse (ps.map Prod.snd) j
    have h₃ := pieceStart_pos_lt hnil' (n := n + 1) n.succ_pos (by simp; omega)
    have h₄ := pieceStart_reverse (ps.map Prod.snd) (j + 1)
    rw [List.length_map, ← hqs', ← hp'] at h₂ h₄
    rw [← hp'] at h₁
    rw [show ps.length - (j + 1) = n + 1 by omega, hsucc] at h₄
    have := hiso fun q hq => ⟨by omega, by omega⟩
    exact HasSpannedRange.of_isIso (.inr (hend n (by omega) hout)) hP hW hW₂ eW (hT ▸ eW₂) hlP hlW
      hlW₂ g₀

end TangleMarking

end FoamCat

end
