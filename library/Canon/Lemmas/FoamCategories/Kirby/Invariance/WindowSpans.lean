/-
Maps of one window that are multiples of one, and slides that share a point.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkTop
import Canon.Lemmas.FoamCategories.Kirby.Windows.ConfigSquares
import Canon.Lemmas.FoamCategories.Kirby.Windows.PointBirth

/-!
# Spanned windows and slides that share a point

In a window without circle at its first configuration all maps to the last one, and in the other
degree all maps back, are multiples of any local move and of any map with a retraction or a
section.  Slides at two segments that share a point commute if the word that the first puts there
is cut off; no window need be without circle for this.

## Main results

* `FoamCat.IsWindowChange.exists_smul_forward`, `FoamCat.IsWindowChange.exists_smul_backward`:
  the multiples.
* `FoamCat.IsWindowChange.exists_slideSquare`: the square of slides.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

/-- In a free class every map is a multiple of one that is not zero, or has a retraction or a
section. -/
theorem HasFreeHom.exists_smul_of_ne_zero {k : Type} [Field k] {a b : ℕ}
    {X Y : (⟨a⟩ : TangleBicat k) ⟶ ⟨b⟩} (h : HasFreeHom (k := k) X Y) {e : X ⟶ Y}
    (he : e ≠ 0 ∨ (∃ r, e ≫ r = 𝟙 X) ∨ ∃ s, s ≫ e = 𝟙 Y) (φ : X ⟶ Y) : ∃ x : k, φ = x • e := by
  by_cases h0 : e = 0
  · subst h0
    refine ⟨0, ?_⟩
    rw [zero_smul]
    rcases he with he | ⟨r, hr⟩ | ⟨s, hs⟩
    · exact absurd rfl he
    · rw [← Category.id_comp φ, ← hr, Limits.zero_comp, Limits.zero_comp]
    · rw [← Category.comp_id φ, ← hs, Limits.comp_zero, Limits.comp_zero]
  · by_cases hφ : φ = 0
    · exact ⟨0, by rw [hφ, zero_smul]⟩
    · obtain ⟨x, hx⟩ := h.eqUpToUnit hφ h0
      exact ⟨x, hx⟩

section Windows

variable {k : Type} [CommRing k] {n b pos : ℕ} {S S' : List TowerStage}
  {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
  {f' : towerArrow k n S' hS' ⟶ towerArrow k n S hS}

/-- A local move is a map of its window. -/
theorem IsStageMove.isWindowMap (h : IsStageMove pos S S' hS hS' f) : IsWindowMap pos f := by
  obtain ⟨x, y, z, x', y', z', m, c, hB, hB', g, -, hl⟩ := h.exists_isLift
  exact ⟨m, c, _, _, hB, hB', g, rfl, rfl, hl⟩

/-- Both maps of a retraction of windows are maps of the window. -/
theorem IsWindowRetract.isWindowMap (h : IsWindowRetract pos 3 3 f f') :
    IsWindowMap pos f ∧ IsWindowMap pos f' := by
  obtain ⟨m, c, B, B', hB, hB', G, G', l, l', -, hG, hG'⟩ := h
  exact ⟨⟨m, c, B, B', hB, hB', G, l, l', hG⟩, ⟨m, c, B', B, hB', hB, G', l', l, hG'⟩⟩

/-- A retraction of windows between given blocks. -/
theorem IsWindowRetract.exists_blockLift (h : IsWindowRetract pos 3 3 f f') {m c : ℕ}
    {B B' pre post : List TowerStage} (hl : pre.length = pos) (hn : towerAfter n pre = m)
    (hB : towerAfter m B = c) (hB' : towerAfter m B' = c) (hlen : B.length = 3)
    (hlen' : B'.length = 3) (eS : S = pre ++ (B ++ post)) (eS' : S' = pre ++ (B' ++ post)) :
    ∃ (G : towerArrow k m B hB ⟶ towerArrow k m B' hB')
      (G' : towerArrow k m B' hB' ⟶ towerArrow k m B hB),
      G ≫ G' = 𝟙 _ ∧ IsLift pos G f ∧ IsLift pos G' f' := by
  obtain ⟨m₀, c₀, D, D', hD, hD', G, G', l₁, l₂, e₀, hG, hG'⟩ := h
  obtain ⟨pre₀, post₀, hpre₀, -, e, e', hl₀, -⟩ := id hG
  obtain ⟨rfl, e₂⟩ := List.append_inj (eS.symm.trans e) (hl.trans hl₀.symm)
  obtain ⟨rfl, rfl⟩ := List.append_inj e₂ (hlen.trans l₁.symm)
  obtain ⟨-, e₃⟩ := List.append_inj (eS'.symm.trans e') rfl
  obtain ⟨rfl, -⟩ := List.append_inj e₃ (hlen'.trans l₂.symm)
  obtain rfl := hn.symm.trans hpre₀
  obtain rfl := hB.symm.trans hD
  exact ⟨G, G', e₀, hG, hG'⟩

end Windows

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {ls : List (TangleLayer r)}
  {base : Option (Fin r) → ℕ}

section Spans

variable {ν ν' : ℕ × ℕ → ℕ} {W W' : ℕ × ℕ → List PlanarPiece} {q q' : ℕ → ℤ} {j t d b : ℕ}
  {l : TangleLayer r} {σ : Segment r} {x : List PlanarPiece}
  (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
    (v.map fun b => (none, b)))
  (h : IsWindowChange u ls base (j, t) σ ν ν' W W' q q') (hl : ls[j]? = some l)
  (hbase : base none = 1)
  (hx : WordMove (startMultiplicity j (belowMultiplicities u ls base ν j)
    (aboveMultiplicities u ls base ν (j + 1)) σ) (W' σ.tail ++ W' σ.head) x)
  (hc : CirclesIn (startMultiplicity j (belowMultiplicities u ls base ν j)
    (aboveMultiplicities u ls base ν (j + 1)) σ) (W σ.tail ++ W σ.head) x d)
  (hfree : ∀ p ∈ layerThrough l (configPieces u ls base ν W j)
    (configPieces u ls base ν W (j + 1)), IsCapsCups p.1 p.2)
  {hS : towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W) q) = b}
  {hS' : towerAfter u.length (stateTower ls base ν' (configPieces u ls base ν' W') q') = b}

include hp h hl hbase hx hc hfree

/-- **Forwards from a window without circle** the maps are the multiples of a local move or of a
map with a retraction. -/
theorem IsWindowChange.exists_smul_forward (hq : q j + q (j + 1) = q' j + q' (j + 1) + d)
    {e φ : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hS'}
    (he : IsStageMove (2 * j) _ _ hS hS' e ∨ ∃ e', IsWindowRetract (2 * j) 3 3 e e')
    (hφ : IsWindowMap (2 * j) φ) : ∃ s : k, φ = s • e := by
  obtain ⟨pre, post, hlen, t₀, t₁, hn, hb, hb'⟩ := h.exists_window hbase hl
  have hf := h.hasFreeHom_block (k := k) hp hl hx hc hq rfl hb hb' hfree
  obtain ⟨Φ, lΦ⟩ := hφ.exists_blockLift hlen hn hb hb' rfl rfl t₀ t₁
  obtain ⟨G, hG, lG⟩ : ∃ G : towerArrow k _ _ hb ⟶ towerArrow k _ _ hb',
      (G ≠ 0 ∨ (∃ R, G ≫ R = 𝟙 _) ∨ ∃ S, S ≫ G = 𝟙 _) ∧ IsLift (2 * j) G e := by
    rcases he with he | ⟨e', he⟩
    · obtain ⟨G, hG, lG⟩ := he.exists_configLift h hbase hl rfl hb hb'
      exact ⟨G, Or.inl hG, lG⟩
    · obtain ⟨G, R, hR, lG, -⟩ := he.exists_blockLift hlen hn hb hb' rfl rfl t₀ t₁
      exact ⟨G, Or.inr (Or.inl ⟨R, hR⟩), lG⟩
  obtain ⟨s, rfl⟩ := hf.exists_smul_of_ne_zero hG Φ
  exact ⟨s, lΦ.eq (lG.smul s)⟩

/-- **Backwards to a window without circle** the maps are the multiples of a local move or of a
retraction. -/
theorem IsWindowChange.exists_smul_backward (hq : q' j + q' (j + 1) = q j + q (j + 1) + d)
    {e φ : towerArrow k u.length _ hS' ⟶ towerArrow k u.length _ hS}
    (he : IsStageMove (2 * j) _ _ hS' hS e ∨ ∃ e', IsWindowRetract (2 * j) 3 3 e' e)
    (hφ : IsWindowMap (2 * j) φ) : ∃ s : k, φ = s • e := by
  obtain ⟨pre, post, hlen, t₀, t₁, hn, hb, hb'⟩ := h.exists_window hbase hl
  have hf : HasFreeHom (k := k) (towerArrow k _ _ hb') (towerArrow k _ _ hb) :=
    (hasFreeHom_birth (k := k) hp h hl rfl hb hb' hx hc hfree).2 (by omega)
  obtain ⟨Φ, lΦ⟩ := hφ.exists_blockLift hlen hn hb' hb rfl rfl t₁ t₀
  obtain ⟨G, hG, lG⟩ : ∃ G : towerArrow k _ _ hb' ⟶ towerArrow k _ _ hb,
      (G ≠ 0 ∨ (∃ R, G ≫ R = 𝟙 _) ∨ ∃ S, S ≫ G = 𝟙 _) ∧ IsLift (2 * j) G e := by
    rcases he with he | ⟨e', he⟩
    · obtain ⟨G, hG, lG⟩ := he.exists_configLift h.symm hbase hl
        (congrArg List.sum h.outside_eq.1.symm) hb' hb
      exact ⟨G, Or.inl hG, lG⟩
    · obtain ⟨G, R, hR, -, lR⟩ := he.exists_blockLift hlen hn hb hb' rfl rfl t₀ t₁
      exact ⟨R, Or.inr (Or.inr ⟨G, hR⟩), lR⟩
  obtain ⟨s, rfl⟩ := hf.exists_smul_of_ne_zero hG Φ
  exact ⟨s, lΦ.eq (lG.smul s)⟩

end Spans

section Square

variable {ν : Bool → Bool → ℕ × ℕ → ℕ}
  {W : Bool → Bool → ℕ × ℕ → List PlanarPiece} {q : Bool → Bool → ℕ → ℤ} {b : ℕ}
  {j j' t t' : ℕ} {σ σ' : Segment r}
  {hS : ∀ a c, towerAfter u.length
    (stateTower ls base (ν a c) (configPieces u ls base (ν a c) (W a c)) (q a c)) = b}

/-- **Slides at two segments in neighbouring layers** make a commuting square of split moves, if
where they meet the first puts the word `cu`, resp. the second `cd`, first. -/
theorem IsWindowChange.exists_slideSquare
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b))) (hbase : base none = 1)
    (L : ∀ c, IsWindowChange u ls base (j, t) σ (ν false c) (ν true c) (W false c) (W true c)
      (q false c) (q true c))
    (R : ∀ a, IsWindowChange u ls base (j', t') σ' (ν a false) (ν a true) (W a false) (W a true)
      (q a false) (q a true))
    (hadj : j' = j + 1 ∨ j = j' + 1) {cu cd : List PlanarPiece}
    (hcu : σ.head = σ'.tail → Fits (ν true false (j, t)) cu ∧
      wordAfter (ν true false (j, t)) cu = ν false false (j, t) ∧ wordCrossings cu = 0 ∧
      ∀ c, WordMove (ν true false (j, t)) (W true c σ.head) (cu ++ W false c σ.head))
    (hcd : σ.tail = σ'.head → Fits (ν false true (j', t')) cd ∧
      wordAfter (ν false true (j', t')) cd = ν false false (j', t') ∧ wordCrossings cd = 0 ∧
      ∀ a, WordMove (ν false true (j', t')) (W a true σ.tail) (cd ++ W a false σ.tail))
    (hL : WordMove (startMultiplicity j (belowMultiplicities u ls base (ν false false) j)
        (aboveMultiplicities u ls base (ν false false) (j + 1)) σ)
      (W true false σ.tail ++ if σ.head = σ'.tail then cu else W true false σ.head)
      (W false false σ.tail ++ if σ.head = σ'.tail then [] else W false false σ.head))
    (hR : WordMove (startMultiplicity j' (belowMultiplicities u ls base (ν false false) j')
        (aboveMultiplicities u ls base (ν false false) (j' + 1)) σ')
      (W false true σ'.tail ++ if σ'.head = σ.tail then cd else W false true σ'.head)
      (W false false σ'.tail ++ if σ'.head = σ.tail then [] else W false false σ'.head))
    (sL : ∀ c, q false c j + q false c (j + 1) = q true c j + q true c (j + 1))
    (sR : ∀ a, q a false j' + q a false (j' + 1) = q a true j' + q a true (j' + 1)) :
    ∃ (F : towerArrow k u.length _ (hS false false) ⟶ towerArrow k u.length _ (hS true false))
      (F₂ : towerArrow k u.length _ (hS true false) ⟶ towerArrow k u.length _ (hS true true))
      (E : towerArrow k u.length _ (hS false false) ⟶ towerArrow k u.length _ (hS false true))
      (E₁ : towerArrow k u.length _ (hS false true) ⟶ towerArrow k u.length _ (hS true true)),
      IsSplitMove (2 * j) F ∧ IsSplitMove (2 * j') F₂ ∧ IsSplitMove (2 * j') E ∧
        IsSplitMove (2 * j) E₁ ∧ F ≫ F₂ = E ≫ E₁ := by
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 (L false).segment
  obtain ⟨l', hl', -⟩ := segmentAt_eq_some.1 (R false).segment
  simp only at hl hl'
  have := sL false
  have := sL true
  have := sR false
  have := sR true
  rcases hadj with rfl | rfl
  · simp only [show j + 1 + 1 = j + 2 from rfl] at *
    have hsq : IsSplitSquare u ls base ν W j t t' σ σ' cu cd :=
      { config := fun a c => by
          cases a
          exacts [(L c).config, (L c).config']
        lower := (L false).segment
        upper := (R false).segment
        words_lower := fun c => (L c).words_eq
        words_upper := fun a => (R a).words_eq
        mult_lower := fun c => (L c).mult_eq
        mult_upper := fun a => (R a).mult_eq
        cut_up := hcu
        cut_down := hcd }
    exact hsq.exists_commSquare (k := k) (hS := hS) hp hbase L R hl hl' (Nat.zero_le 1)
      (Nat.zero_le 1) ⟨_, hL, .refl⟩ ⟨_, hR, .refl⟩ (by push_cast; omega) (by push_cast; omega) (by
        have := (R false).shift_eq j (by simp) (by simp only; omega)
        have := (R true).shift_eq j (by simp) (by simp only; omega)
        omega)
  · simp only [show j' + 1 + 1 = j' + 2 from rfl] at *
    have hsq : IsSplitSquare u ls base (fun c a => ν a c) (fun c a => W a c) j' t' t σ' σ cd cu :=
      { config := fun c a => by
          cases a
          exacts [(L c).config, (L c).config']
        lower := (R false).segment
        upper := (L false).segment
        words_lower := fun a => (R a).words_eq
        words_upper := fun c => (L c).words_eq
        mult_lower := fun a => (R a).mult_eq
        mult_upper := fun c => (L c).mult_eq
        cut_up := fun e => by
          obtain ⟨h₁, h₂, h₃, h₄⟩ := hcd e.symm
          exact ⟨h₁, h₂, h₃, fun a => e ▸ h₄ a⟩
        cut_down := fun e => by
          obtain ⟨h₁, h₂, h₃, h₄⟩ := hcu e.symm
          exact ⟨h₁, h₂, h₃, fun c => e ▸ h₄ c⟩ }
    obtain ⟨E, E₁, F, F₂, hE, hE₁, hF, hF₂, he⟩ := hsq.exists_commSquare (k := k)
      (q := fun c a => q a c) (hS := fun c a => hS a c) hp hbase R L hl' hl (Nat.zero_le 1)
      (Nat.zero_le 1) ⟨_, hR, .refl⟩ ⟨_, hL, .refl⟩ (by push_cast; omega) (by push_cast; omega) (by
        have := (L false).shift_eq j' (by simp) (by simp only; omega)
        have := (L true).shift_eq j' (by simp) (by simp only; omega)
        omega)
    exact ⟨F, F₂, E, E₁, hF, hF₂, hE, hE₁, he.symm⟩

end Square

end FoamCat

end
