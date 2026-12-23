/-
Rings of the component slid beside the mark, past the saddles of the band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.LevelSquares

/-!
# Rings of the component beside the mark

The component in the other bundle of a site, marked there, has a site at the same two bundles.
Its bands are those of the first component with the roles of the two exchanged, so the cables of
bands and the saddles between them are the same.  A ring of that component born at a parallel next
to a band, two parallels wider there afterwards, so passes all the saddles out of the band.

## Main results

* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_levelCup_downs`: cups pass all saddles out.
* `FoamCat.TangleMarking.IsBandSite.beside`: the site of the component beside the mark.
* `FoamCat.TangleMarking.IsBandSite.bandArrow_beside`,
  `FoamCat.TangleMarking.IsBandSite.bandSaddle_beside`: the same bands and saddles.
* `FoamCat.TangleMarking.IsBandSite.exists_slidRing`: **the rings of that component**.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_slidCap_saddle`: those closed pass a saddle.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [Field k]

/-- Lifts of the canonical classes of equal stages to equal towers agree. -/
theorem IsLift.eq_topClass_congr {N b n n' pos pos' : ℕ} (en : n = n') (ep : pos = pos')
    {x y x' y' : List PlanarPiece} (ex : x = x') (ey : y = y') {hx : IsPlanarWord n n x}
    {hy : IsPlanarWord n n y} {hx' : IsPlanarWord n' n' x'} {hy' : IsPlanarWord n' n' y'}
    {g g' : ℤ} {ht : IsTopPair (planarObj k hx g) (planarObj k hy g')}
    {ht' : IsTopPair (planarObj k hx' g) (planarObj k hy' g')} {S S' T T' : List TowerStage}
    {hS : towerAfter N S = b} {hS' : towerAfter N S' = b} {hT : towerAfter N T = b}
    {hT' : towerAfter N T' = b} (eS : S = S') (eT : T = T')
    {f : towerArrow k N S hS ⟶ towerArrow k N T hT}
    {f' : towerArrow k N S' hS' ⟶ towerArrow k N T' hT'} (hf : IsLift pos (topClass 0 ht) f)
    (hf' : IsLift pos' (topClass 0 ht') f') :
    f ≫ eqToHom (towerArrow_congr eT hT hT') = eqToHom (towerArrow_congr eS hS hS') ≫ f' := by
  subst en ep ex ey eS eT
  simpa using hf.eq hf'

namespace TangleMarking.IsBandSite

open PlanarPiece (move)

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m : Fin r → ℕ} {i : Fin r} {a₀ P₀ w : ℕ} (h : M.IsBandSite m i a₀ P₀)
  (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w) {q q' : ℕ → ℤ}

section Downs

include h hw

/-- **Cups pass all the saddles out**, each taking a parallel from the band. -/
theorem eqUpToUnit_levelCup_downs {g₀ : ℤ} {b : ℕ} : ∀ {j : ℕ}, j ≤ w →
    ∀ {t s : ℤ} {a a' n n' n₁ n₁' : ℕ}, t - s = j → a + b = n → a + j = a' →
      a' + b = n' → ∀ (e : n + j = n' + 0) (e₁ : n₁ + j = n₁' + 0)
      {f : h.bandLevel hw k q q' g₀ j t n ⟶ h.bandLevel hw k q q' g₀ j t n₁}
      {f' : h.bandLevel hw k q q' g₀ 0 s n' ⟶ h.bandLevel hw k q q' g₀ 0 s n₁'},
      h.IsLevelCup hw k q q' g₀ j (M.ringPlace i P₀ j a b) f →
      h.IsLevelCup hw k q q' g₀ 0 (M.ringPlace i P₀ 0 a' b) f' →
      EqUpToUnit k (f ≫ h.bandSaddle hw k q q' e₁ j 0 (g₀ - t) (g₀ - s))
        (h.bandSaddle hw k q q' e j 0 (g₀ - t) (g₀ - s) ≫ f') := by
  intro j
  induction j with
  | zero =>
    intro _ t s a a' n n' n₁ n₁' ht ha haj ha' e e₁ f f' hf hf'
    obtain rfl : s = t := by omega
    obtain rfl : a' = a := by omega
    obtain rfl : n' = n := by omega
    obtain rfl : n₁' = n₁ := by omega
    rw [h.bandSaddle_self hw ⟨Nat.zero_le _, Nat.zero_le _⟩,
      h.bandSaddle_self hw ⟨Nat.zero_le _, Nat.zero_le _⟩, Category.comp_id, Category.id_comp]
    exact h.eqUpToUnit_levelCup hw (Nat.zero_le _) ha hf hf'
  | succ j ih =>
    intro hj t s a a' n n' n₁ n₁' ht ha haj ha' e e₁ f f' hf hf'
    obtain ⟨f₁, hf₁⟩ := h.exists_levelCup hw (k := k) (q := q) (q' := q') (g₀ := g₀) (j := j)
      (a := a + 1) (b := b) (n := n + 1) (n' := n₁ + 1) (t := t - 1) (by omega) (by omega)
      (by obtain ⟨-, hn, -⟩ := id hf; omega)
    have eP : M.ringPlace i P₀ (j + 1) a b = M.ringPlace i P₀ j (a + 1) b := by
      simp only [ringPlace]
      split_ifs <;> omega
    have e₁' := h.eqUpToUnit_bandSaddle_levelCup hw hj (show j ≤ w by omega) (Or.inr rfl) ha
      (show a + 1 + b = n + 1 by omega) eP (show t - (t - 1) = 1 by omega)
      (show n + (j + 1) = n + 1 + j by omega) (show n₁ + (j + 1) = n₁ + 1 + j by omega) hf hf₁
    have e₂ := ih (show j ≤ w by omega) (show t - 1 - s = j by push_cast at ht; omega)
      (show a + 1 + b = n + 1 by omega) (show a + 1 + j = a' by omega) ha'
      (show n + 1 + j = n' + 0 by omega) (show n₁ + 1 + j = n₁' + 0 by omega) hf₁ hf'
    have key := (e₁'.symm.comp_right
      (h.bandSaddle hw k q q' (show n₁ + 1 + j = n₁' + 0 by omega) j 0 (g₀ - (t - 1))
        (g₀ - s))).trans (by
        simp only [Category.assoc]
        exact e₂.comp_left _)
    simp only [Category.assoc] at key
    rw [h.bandSaddle_comp hw _ _ ⟨by omega, hj⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (Or.inr ⟨by omega, by omega⟩) (by omega) (by omega),
      ← Category.assoc, h.bandSaddle_comp hw _ _ ⟨by omega, hj⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ (Or.inr ⟨by omega, by omega⟩) (by omega) (by omega)] at key
    exact key

end Downs

variable {c : Fin r} (hc : M.point c = ((M.point i).1, M.besidePlace i P₀)) (hci : c ≠ i)

include h hc hci in
/-- **The component beside the mark has a site at the same bundles.** -/
theorem beside {m' : Fin r → ℕ} {a' : ℕ} (ha : a' ≤ m' c) : M.IsBandSite m' c a' P₀ := by
  refine ⟨ha, by rw [hc]; exact h.pos, by rw [hc]; exact h.lt, by rw [hc]; exact h.inRange, ?_,
    fun P y hP hne hy => ?_⟩
  · rw [hc]
    simp only [besidePlace]
    rcases h.mark with e | e <;> simp [e]
  · rw [hc] at hne hy
    obtain ⟨z, hz, hzi, -⟩ := M.exists_markStrand i
    have e : P = (M.point i).2 := by
      simp only [besidePlace] at hne
      rcases h.mark with e | e <;> rcases hP with rfl | rfl <;> simp_all
    subst e
    obtain rfl := Option.some.inj (hy.symm.trans hz)
    simp [hzi, Ne.symm hci]

include hc

/-- The bands of the component beside the mark, seen from the other side. -/
theorem levelBand_beside (h₀ : (M.point i).2 = P₀ ∨ (M.point i).2 = P₀ + 1) (N w j : ℕ) :
    M.levelBand c P₀ w N j = M.levelBand i P₀ N w j := by
  simp only [levelBand, bandStart, hc, besidePlace]
  rcases h₀ with e | e <;> simp [e, and_comm]

/-- The place beside the component beside the mark is the mark. -/
theorem besidePlace_beside (h₀ : (M.point i).2 = P₀ ∨ (M.point i).2 = P₀ + 1) :
    M.besidePlace c P₀ = (M.point i).2 := by
  simp only [besidePlace, hc]
  rcases h₀ with e | e <;> simp [e]

/-- The towers at the bundles do not depend on which of the two components is marked. -/
theorem siteTower_beside (m' : Fin r → ℕ) (g : ℤ) (β : List PlanarPiece) :
    M.siteTower m' c P₀ q q' g β = M.siteTower m' i P₀ q q' g β ∧
      M.siteOffset m' c P₀ = M.siteOffset m' i P₀ ∧ M.siteStrands m' c = M.siteStrands m' i := by
  simp [siteTower, siteLevel, siteOffset, siteStrands, hc]

/-- **The parallels of `i` are beside the other component.** -/
theorem siteLevel_beside (h₀ : (M.point i).2 = P₀ ∨ (M.point i).2 = P₀ + 1) (m' : Fin r → ℕ) :
    (M.siteLevel m' c)[M.besidePlace c P₀]? = some (m' i) := by
  obtain ⟨z, hz, hzi, -⟩ := M.exists_markStrand i
  rw [besidePlace_beside hc h₀, siteLevel, hc, List.getElem?_map, hz]
  simp [hzi, cableBase]

variable {m₁ : Fin r → ℕ} {a₁ N w₁ : ℕ} (h₁ : M.IsBandSite m₁ c a₁ P₀)
  (hw₁ : (M.siteLevel m₁ c)[M.besidePlace c P₀]? = some N)

include h h₁ hw hw₁

/-- **The cables of bands from the other side are the same.** -/
theorem bandArrow_beside (e : Function.update m₁ c w = Function.update m i N) (j : ℕ) (g : ℤ) :
    h₁.bandArrow hw₁ k q q' w j g = h.bandArrow hw k q q' N j g :=
  towerArrow_congr (by rw [(siteTower_beside hc _ g _).1, e, levelBand_beside hc h.mark]) _ _

/-- **So are the saddles between them.** -/
theorem bandSaddle_beside (e : Function.update m₁ c w = Function.update m i N) {j j' : ℕ}
    (hj : j ≤ N ∧ j ≤ w) (hj' : j' ≤ N ∧ j' ≤ w) {g g' : ℤ}
    (hg : g - g' = -(((j : ℤ) - j').natAbs : ℤ)) :
    h₁.bandSaddle hw₁ k q q' (rfl : w = w) j j' g g' ≫
        eqToHom (h.bandArrow_beside hw hc h₁ hw₁ e j' g') =
      eqToHom (h.bandArrow_beside hw hc h₁ hw₁ e j g) ≫
        h.bandSaddle hw k q q' (rfl : N = N) j j' g g' :=
  IsLift.eq_topClass_congr (by rw [(siteTower_beside (q := q) (q' := q') hc _ g []).2.2, e])
    (by rw [hc])
    (by rw [(siteTower_beside (q := q) (q' := q') hc _ g []).2.1, e, levelBand_beside hc h.mark])
    (by rw [(siteTower_beside (q := q) (q' := q') hc _ g []).2.1, e, levelBand_beside hc h.mark])
    (by rw [(siteTower_beside hc _ g _).1, e, levelBand_beside hc h.mark])
    (by rw [(siteTower_beside hc _ g' _).1, e, levelBand_beside hc h.mark])
    (h₁.isLift_bandSaddle hw₁ (h₁.isTopPair_levelBand hw₁ ⟨hj.2, hj.1⟩ ⟨hj'.2, hj'.1⟩ hg))
    (h.isLift_bandSaddle hw (h.isTopPair_levelBand hw hj hj' hg))

omit h hw hw₁ in
/-- A band of the component beside the mark in the cable with `p` parallels of it. -/
theorem bandLevel_beside {p n : ℕ} {m₂ : Fin r → ℕ} {a₂ : ℕ} (h₂ : M.IsBandSite m₂ i a₂ P₀)
    (hw₂ : (M.siteLevel m₂ i)[M.besidePlace i P₀]? = some p)
    (hwJ : (M.siteLevel m₁ c)[M.besidePlace c P₀]? = some N)
    (e₂ : Function.update m₁ c p = Function.update m₂ i N) {g₀ : ℤ} {j : ℕ} (hp : n + j = p)
    (t : ℤ) :
    h₁.bandLevel hwJ k q q' g₀ j t n = h₂.bandArrow hw₂ k q q' N j (g₀ - t) := by
  subst hp
  exact h₂.bandArrow_beside hw₂ hc h₁ hwJ e₂ j (g₀ - t)

omit h hw hw₁ in
/-- The saddles between such bands are those of the cable. -/
theorem levelSaddle_beside {p n n' : ℕ} {m₂ : Fin r → ℕ} {a₂ : ℕ}
    (h₂ : M.IsBandSite m₂ i a₂ P₀) (hw₂ : (M.siteLevel m₂ i)[M.besidePlace i P₀]? = some p)
    (hwJ : (M.siteLevel m₁ c)[M.besidePlace c P₀]? = some N)
    (e₂ : Function.update m₁ c p = Function.update m₂ i N) {g₀ t t' : ℤ} {j j' : ℕ}
    (hp : n + j = p) (e : n + j = n' + j') (hj : j ≤ N ∧ j ≤ p) (hj' : j' ≤ N ∧ j' ≤ p)
    (hg : t' - t = -(((j : ℤ) - j').natAbs : ℤ))
    (E₁ : h₁.bandLevel hwJ k q q' g₀ j t n = h₂.bandArrow hw₂ k q q' N j (g₀ - t))
    (E₂ : h₁.bandLevel hwJ k q q' g₀ j' t' n' = h₂.bandArrow hw₂ k q q' N j' (g₀ - t')) :
    h₁.bandSaddle hwJ k q q' e j j' (g₀ - t) (g₀ - t') ≫ eqToHom E₂ =
      eqToHom E₁ ≫ h₂.bandSaddle hw₂ k q q' (rfl : N = N) j j' (g₀ - t) (g₀ - t') := by
  have key : ∀ {x y : ℕ} (ex : x = y), x = p →
      ∀ (F₁ : h₁.bandArrow hwJ k q q' x j (g₀ - t) = h₂.bandArrow hw₂ k q q' N j (g₀ - t))
        (F₂ : h₁.bandArrow hwJ k q q' y j' (g₀ - t') = h₂.bandArrow hw₂ k q q' N j' (g₀ - t')),
      h₁.bandSaddle hwJ k q q' ex j j' (g₀ - t) (g₀ - t') ≫ eqToHom F₂ =
        eqToHom F₁ ≫ h₂.bandSaddle hw₂ k q q' (rfl : N = N) j j' (g₀ - t) (g₀ - t') := by
    intro x y ex hx F₁ F₂
    subst ex hx
    exact h₂.bandSaddle_beside hw₂ hc h₁ hwJ e₂ hj hj' (by omega)
  exact key e hp E₁ E₂

omit h₁ hw₁
include hci

/-- **The rings of the component beside the mark** at a parallel next to a band pass all the
saddles out, from the cable of the band to that with two parallels more. -/
theorem exists_slidRing (hmc : m c = w) {m' : Fin r → ℕ} (hm' : m' = Function.update m c (w + 2))
    {a' : ℕ} (h' : M.IsBandSite m' i a' P₀)
    (hw' : (M.siteLevel m' i)[M.besidePlace i P₀]? = some (w + 2)) {N j : ℕ} (hjN : j ≤ N)
    (hjw : j ≤ w) {t s : ℤ} (ht : t - s = j) {g₀ : ℤ} :
    ∃ (hJ : M.IsBandSite (Function.update m i N) c 0 P₀)
      (hwJ : (M.siteLevel (Function.update m i N) c)[M.besidePlace c P₀]? = some N)
      (E : h.bandArrow hw k q q' N j (g₀ - t) = hJ.bandLevel hwJ k q q' g₀ j t (w - j))
      (E' : hJ.bandLevel hwJ k q q' g₀ j t (w - j + 2) = h'.bandArrow hw' k q q' N j (g₀ - t))
      (E₀ : h.bandArrow hw k q q' N 0 (g₀ - s) = hJ.bandLevel hwJ k q q' g₀ 0 s w)
      (E₀' : hJ.bandLevel hwJ k q q' g₀ 0 s (w + 2) = h'.bandArrow hw' k q q' N 0 (g₀ - s))
      (f : hJ.bandLevel hwJ k q q' g₀ j t (w - j) ⟶ hJ.bandLevel hwJ k q q' g₀ j t (w - j + 2))
      (f₀ : hJ.bandLevel hwJ k q q' g₀ 0 s w ⟶ hJ.bandLevel hwJ k q q' g₀ 0 s (w + 2)),
      hJ.IsLevelCup hwJ k q q' g₀ j (M.ringPlace c P₀ j 0 (w - j)) f ∧
      hJ.IsLevelCup hwJ k q q' g₀ 0 (M.ringPlace c P₀ 0 j (w - j)) f₀ ∧
      EqUpToUnit k
        ((eqToHom E ≫ f ≫ eqToHom E') ≫
          h'.bandSaddle hw' k q q' (rfl : N = N) j 0 (g₀ - t) (g₀ - s))
        (h.bandSaddle hw k q q' (rfl : N = N) j 0 (g₀ - t) (g₀ - s) ≫
          eqToHom E₀ ≫ f₀ ≫ eqToHom E₀') := by
  have hJ := h.beside hc hci (m' := Function.update m i N) (a' := 0) (Nat.zero_le _)
  have hwJ : (M.siteLevel (Function.update m i N) c)[M.besidePlace c P₀]? = some N := by
    simpa using siteLevel_beside hc h.mark (Function.update m i N)
  have eW : ∀ {p : ℕ}, p = w →
      Function.update (Function.update m i N) c p = Function.update m i N := fun {p} hp => by
    rw [hp, Function.update_comm hci.symm, ← hmc, Function.update_eq_self]
  have eW' : ∀ {p : ℕ}, p = w + 2 →
      Function.update (Function.update m i N) c p = Function.update m' i N := fun {p} hp => by
    rw [hp, hm', Function.update_comm hci.symm]
  obtain ⟨f, hf⟩ := hJ.exists_levelCup hwJ (k := k) (q := q) (q' := q') (g₀ := g₀) (j := j)
    (a := 0) (b := w - j) (n := w - j) (n' := w - j + 2) (t := t) hjN (Nat.zero_add _) rfl
  obtain ⟨f₀, hf₀⟩ := hJ.exists_levelCup hwJ (k := k) (q := q) (q' := q') (g₀ := g₀) (j := 0)
    (a := j) (b := w - j) (n := w) (n' := w + 2) (t := s) (Nat.zero_le _) (by omega) rfl
  have key := hJ.eqUpToUnit_levelCup_downs hwJ hjN ht (Nat.zero_add (w - j)) (Nat.zero_add j)
    (show j + (w - j) = w by omega) (show w - j + j = w + 0 by omega)
    (show w - j + 2 + j = w + 2 + 0 by omega) hf hf₀
  have E := (bandLevel_beside (k := k) (q := q) (q' := q') hc hJ h hw hwJ (eW rfl) (g₀ := g₀)
    (show w - j + j = w by omega) t).symm
  have E' := bandLevel_beside (k := k) (q := q) (q' := q') hc hJ h' hw' hwJ (eW' rfl) (g₀ := g₀)
    (show w - j + 2 + j = w + 2 by omega) t
  have E₀ := (bandLevel_beside (k := k) (q := q) (q' := q') hc hJ h hw hwJ (eW rfl) (g₀ := g₀)
    (j := 0) (Nat.add_zero w) s).symm
  have E₀' := bandLevel_beside (k := k) (q := q) (q' := q') hc hJ h' hw' hwJ (eW' rfl) (g₀ := g₀)
    (j := 0) (Nat.add_zero (w + 2)) s
  refine ⟨hJ, hwJ, E, E', E₀, E₀', f, f₀, hf, hf₀, ?_⟩
  have s₁ := levelSaddle_beside hc hJ h' hw' hwJ (eW' rfl)
    (show w - j + 2 + j = w + 2 by omega) (show w - j + 2 + j = w + 2 + 0 by omega)
    ⟨hjN, by omega⟩ ⟨Nat.zero_le _, Nat.zero_le _⟩ (by omega) E' E₀'
  have s₂ := levelSaddle_beside hc hJ h hw hwJ (eW rfl) (show w - j + j = w by omega)
    (show w - j + j = w + 0 by omega) ⟨hjN, hjw⟩ ⟨Nat.zero_le _, Nat.zero_le _⟩ (by omega)
    E.symm E₀.symm
  have s₂' : eqToHom E ≫ hJ.bandSaddle hwJ k q q' (show w - j + j = w + 0 by omega) j 0
      (g₀ - t) (g₀ - s) = h.bandSaddle hw k q q' (rfl : N = N) j 0 (g₀ - t) (g₀ - s) ≫
      eqToHom E₀ := by
    have := congrArg (fun x => eqToHom E ≫ x ≫ eqToHom E₀) s₂
    simpa using this
  have key' := (key.comp_right (eqToHom E₀')).comp_left (eqToHom E)
  simp only [Category.assoc] at key' ⊢
  rw [s₁, reassoc_of% s₂'] at key'
  exact key'

omit hc hci in
/-- **A ring of the component beside the mark passes a saddle**, closed, read at the cables. -/
theorem eqUpToUnit_slidCap_saddle (hc : M.point c = ((M.point i).1, M.besidePlace i P₀))
    (hci : c ≠ i) (hmc : m c = w) {m' : Fin r → ℕ} (hm' : m' = Function.update m c (w + 2))
    {a' : ℕ} (h' : M.IsBandSite m' i a' P₀)
    (hw' : (M.siteLevel m' i)[M.besidePlace i P₀]? = some (w + 2)) {N j j' a b a₂ b₂ n n₂ : ℕ}
    (hJ : M.IsBandSite (Function.update m i N) c 0 P₀)
    (hwJ : (M.siteLevel (Function.update m i N) c)[M.besidePlace c P₀]? = some N)
    (hd : j + 1 = j' ∨ j' + 1 = j) (hj : j ≤ N ∧ j ≤ w) (hj' : j' ≤ N ∧ j' ≤ w)
    (hn : a + b = n) (hn₂ : a₂ + b₂ = n₂) (hw₁ : n + j = w) (hw₂ : n₂ + j' = w)
    (eP : M.ringPlace c P₀ j a b = M.ringPlace c P₀ j' a₂ b₂) {g₀ t t' : ℤ} (ht : t - t' = 1)
    {f : hJ.bandLevel hwJ k q q' g₀ j t (n + 2) ⟶ hJ.bandLevel hwJ k q q' g₀ j t n}
    {f' : hJ.bandLevel hwJ k q q' g₀ j' t' (n₂ + 2) ⟶ hJ.bandLevel hwJ k q q' g₀ j' t' n₂}
    (hf : hJ.IsLevelCap hwJ k q q' g₀ j (M.ringPlace c P₀ j a b) f)
    (hf' : hJ.IsLevelCap hwJ k q q' g₀ j' (M.ringPlace c P₀ j' a₂ b₂) f')
    (E : h'.bandArrow hw' k q q' N j (g₀ - t) = hJ.bandLevel hwJ k q q' g₀ j t (n + 2))
    (E' : hJ.bandLevel hwJ k q q' g₀ j t n = h.bandArrow hw k q q' N j (g₀ - t))
    (F : h'.bandArrow hw' k q q' N j' (g₀ - t') = hJ.bandLevel hwJ k q q' g₀ j' t' (n₂ + 2))
    (F' : hJ.bandLevel hwJ k q q' g₀ j' t' n₂ = h.bandArrow hw k q q' N j' (g₀ - t')) :
    EqUpToUnit k
      (h'.bandSaddle hw' k q q' (rfl : N = N) j j' (g₀ - t) (g₀ - t') ≫
        eqToHom F ≫ f' ≫ eqToHom F')
      ((eqToHom E ≫ f ≫ eqToHom E') ≫
        h.bandSaddle hw k q q' (rfl : N = N) j j' (g₀ - t) (g₀ - t')) := by
  have e : Function.update (Function.update m i N) c w = Function.update m i N := by
    rw [Function.update_comm hci.symm, ← hmc, Function.update_eq_self]
  have e' : Function.update (Function.update m i N) c (w + 2) = Function.update m' i N := by
    rw [hm', Function.update_comm hci.symm]
  have s₁ := levelSaddle_beside hc hJ h' hw' hwJ e' (t := t) (t' := t') (g₀ := g₀)
    (n := n + 2) (n' := n₂ + 2) (show n + 2 + j = w + 2 by omega) (by omega)
    ⟨hj.1, by omega⟩ ⟨hj'.1, by omega⟩ (by omega) E.symm F.symm
  have s₂ := levelSaddle_beside hc hJ h hw hwJ e (t := t) (t' := t') (g₀ := g₀) (n := n)
    (n' := n₂) hw₁ (by omega) hj hj' (by omega) E' F'
  have s₁' : eqToHom E ≫ hJ.bandSaddle hwJ k q q' (show n + 2 + j = n₂ + 2 + j' by omega) j j'
      (g₀ - t) (g₀ - t') = h'.bandSaddle hw' k q q' (rfl : N = N) j j' (g₀ - t) (g₀ - t') ≫
        eqToHom F := by
    have := congrArg (fun x => eqToHom E ≫ x ≫ eqToHom F) s₁
    simpa using this
  have key := ((hJ.eqUpToUnit_bandSaddle_levelCap hwJ hj.1 hj'.1 hd hn hn₂ eP ht
    (show n + j = n₂ + j' by omega) (show n + 2 + j = n₂ + 2 + j' by omega) hf hf').comp_right
      (eqToHom F')).comp_left (eqToHom E)
  simp only [Category.assoc] at key ⊢
  rw [s₂, reassoc_of% s₁'] at key
  exact key.symm

end TangleMarking.IsBandSite

end FoamCat

end
