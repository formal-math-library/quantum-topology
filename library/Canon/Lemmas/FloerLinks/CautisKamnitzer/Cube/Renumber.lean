/-
Renumbering the pieces of a tower over runs.
-/
import Canon.Lemmas.FloerLinks.CautisKamnitzer.Cube.Invariant
import Canon.Lemmas.FloerLinks.Homology.SplitTowerMaps

/-!
# Renumbering the pieces of a tower over runs

The states of one crossing more are two copies of the states, one for each smoothing of the new
crossing; a tower indexed by either description gives one indexed by the other.

## Main definitions

* `FloerLinks.LayerCube.stateSum`: the states of one crossing more.
* `FloerLinks.LayerCube.WordTower.renumber`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram

open CautisKamnitzer

namespace FloerLinks.LayerCube

open StateLayers FlatResolution

/-- A state of one crossing more is a state with the smoothing of the last crossing. -/
def stateSum (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) ⊕ (Fin n → Bool) where
  toFun σ := bif σ (Fin.last n) then .inr (Fin.init σ) else .inl (Fin.init σ)
  invFun := Sum.elim (fun τ => Fin.snoc τ false) fun τ => Fin.snoc τ true
  left_inv σ := by
    have hs := Fin.snoc_init_self σ
    cases h : σ (Fin.last n) <;> rw [h] at hs <;> simpa [h] using hs
  right_inv := by
    rintro (τ | τ) <;> simp

theorem stateSum_symm_inl {n : ℕ} (τ : Fin n → Bool) :
    (stateSum n).symm (.inl τ) = Fin.snoc τ false :=
  rfl

theorem stateSum_symm_inr {n : ℕ} (τ : Fin n → Bool) :
    (stateSum n).symm (.inr τ) = Fin.snoc τ true :=
  rfl

/-- The height of a state with one smoothing more. -/
theorem height_snoc {n : ℕ} (τ : Fin n → Bool) (s : Bool) :
    height (Fin.snoc τ s : Fin (n + 1) → Bool) = height τ + bif s then 1 else 0 := by
  classical
  have h : ∀ {k : ℕ} (σ : Fin k → Bool), height σ = ∑ c, if σ c = true then (1 : ℤ) else 0 := by
    intro k σ
    rw [height, Finset.card_filter]
    push_cast
    rfl
  rw [h, h, Fin.sum_univ_castSucc]
  cases s <;> simp

/-- Adjacency of states with one crossing more. -/
theorem adjacent_snoc_iff {n : ℕ} (τ τ' : Fin n → Bool) (s s' : Bool) :
    Adjacent (Fin.snoc τ s : Fin (n + 1) → Bool) (Fin.snoc τ' s') ↔
      (s = s' ∧ Adjacent τ τ') ∨ (s = false ∧ s' = true ∧ τ' = τ) := by
  constructor
  · rintro ⟨c, hc, h⟩
    induction c using Fin.lastCases with
    | last =>
      rw [Fin.update_snoc_last] at h
      obtain ⟨h₁, h₂⟩ := Fin.snoc_inj.1 h
      exact Or.inr ⟨by simpa using hc, h₂, h₁⟩
    | cast c =>
      rw [← Fin.snoc_update] at h
      obtain ⟨h₁, h₂⟩ := Fin.snoc_inj.1 h
      exact Or.inl ⟨h₂.symm, c, by simpa using hc, h₁⟩
  · rintro (⟨rfl, c, hc, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨c.castSucc, by simpa using hc, Fin.snoc_update ..⟩
    · exact ⟨Fin.last n, by simp, (Fin.update_snoc_last ..).symm⟩

variable {w : Fin 2 → ℤ} {N : ℕ} (hN : 0 < N)

/-- The piece over a renamed word at a renamed height. -/
def renamePiece {m : ℕ} (hm : m < N) {W W' : List LayerStep} (e : W' = W)
    (hW : lastRow afterLayer W 0 = m) (hW' : lastRow afterLayer W' 0 = m) {a a' : ℤ} (ea : a' = a) :
    (pointRun (w := w) hN W m hW ⟨hm⟩)⟦a⟧ ≅ (pointRun hN W' m hW' ⟨hm⟩)⟦a'⟧ :=
  eqToIso (by subst e ea; rfl)

variable {hN} {δ : ResolutionMaps w N}

/-- Renamed words and heights keep the shifts of edges. -/
theorem edge_rename {m : ℕ} {hm : m < N} {W W' V V' : List LayerStep} (eV : V = W) (eV' : V' = W')
    {hW : lastRow afterLayer W 0 = m} {hW' : lastRow afterLayer W' 0 = m}
    {hV : lastRow afterLayer V 0 = m} {hV' : lastRow afterLayer V' 0 = m} {a a' c c' : ℤ}
    (ec : c = a) (ec' : c' = a') {h : a' + 1 = a} {h' : c' + 1 = c}
    {P P' : DerivedCategory (chartDiagram hm.le 2 w).Modules}
    {π : P ≅ (pointRun (w := w) hN W m hW ⟨hm⟩)⟦a⟧}
    {π' : P' ≅ (pointRun (w := w) hN W' m hW' ⟨hm⟩)⟦a'⟧} {C : P ⟶ P'⟦(1 : ℤ)⟧}
    (hC : ∃ (r : ℤˣ) (f : pointRun (w := w) hN W m hW ⟶ pointRun hN W' m hW'),
      IsRunEdge hN δ f ∧ C = (r : ℤ) • (π.hom ≫ FloerLinks.shiftEdge (f ⟨hm⟩) a a' h ≫
        π'.inv⟦(1 : ℤ)⟧' )) :
    ∃ (r : ℤˣ) (f : pointRun (w := w) hN V m hV ⟶ pointRun hN V' m hV'),
      IsRunEdge hN δ f ∧ C = (r : ℤ) • ((π ≪≫ renamePiece hN hm eV hW hV ec).hom ≫
        FloerLinks.shiftEdge (f ⟨hm⟩) c c' h' ≫
          (π' ≪≫ renamePiece hN hm eV' hW' hV' ec').inv⟦(1 : ℤ)⟧' ) := by
  subst eV eV' ec ec'
  obtain ⟨r, f, hf, hC⟩ := hC
  exact ⟨r, f, hf, by simpa [renamePiece] using hC⟩

/-- **Renumbering the pieces.** -/
def WordTower.renumber {m : ℕ} {hm : m < N} {ι κ : Type} [Fintype ι] [Fintype κ] {ht : ι → ℤ}
    {hk : κ → ℤ} {word : ι → List LayerStep} {word' : κ → List LayerStep} {adj : ι → ι → Prop}
    {adj' : κ → κ → Prop} {B : CochainComplex (chartDiagram hm.le 2 w).Modules ℤ}
    (T : WordTower hN δ hm ht word adj B) (e : κ ≃ ι) (hh : ∀ x, hk x = ht (e x))
    (hw : ∀ x, word' x = word (e x)) (ha : ∀ x y, adj' x y ↔ adj (e x) (e y)) :
    WordTower hN δ hm hk word' adj' B where
  tower := T.tower.reindex e hh (Iso.refl B)
  last x := by rw [hw]; exact T.last _
  pieceIso x := T.pieceIso (e x) ≪≫
    renamePiece hN hm (hw x) (T.last _) _ (neg_inj.2 (hh x))
  support x y hxy := (ha x y).2 (T.support _ _ fun h0 => hxy
    ((T.tower.component_reindex e hh (Iso.refl B) x y).trans h0))
  edge x y hxy h := by
    rw [FloerLinks.SplitTower.component_reindex]
    exact edge_rename (hw x) (hw y) _ _
      (T.edge _ _ ((ha x y).1 hxy) (by rw [← hh, ← hh]; exact h))

end FloerLinks.LayerCube

end
