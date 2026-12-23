/-
The states of the vertices along a string that is being laid.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.StepProduct
import Canon.Lemmas.FusionTheory.WalkerWang.VisitMatrix

/-!
# The labels along a string that is being laid

While the end of a string moves, the junction at the end fits the state of the vertex where it
stands, the edges along which the string does not run keep their labels, and the states at the two
ends of an edge show the same label.

## Main definitions

* `FurtherTheorems.WalkerWang.IsLaid`: these three properties.

## Main results

* `FurtherTheorems.WalkerWang.IsLaid.of_liftAt_ne_zero`: they are kept while the end moves at a vertex.
* `FurtherTheorems.WalkerWang.IsLaid.cross`: they are kept when it passes on to the next vertex.
-/

namespace FurtherTheorems.WalkerWang

open CombinatorialMapB FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  {T : FusionTheory M} {B : T.Braiding} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {s : M} {lab : E → M} {W : Finset V} {S : Set E}

/-- The end of the string `s` stands at the position `P`, a dart and a side, with the states `Z.1`
at the vertices in `W` and the junction `Z.2`. Before, the edges had the labels `lab`, and the
string runs along edges in `S`. -/
structure IsLaid (b : {dir : E → D // Γ.IsBranching dir}) (s : M) (lab : E → M) (W : Finset V)
    (S : Set E) (P : D × Bool) (Z : (W → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) : Prop where
  fits : ∀ w : W, Γ.vert P.1 = w → T.Fits Γ b s P (Z.1 w, Z.2)
  old : ∀ (w : W) d, Γ.vert d = w → Γ.edge d ∉ S →
    T.frameLabel Γ b P (Z.1 w, Z.2) d = lab (Γ.edge d)
  agree : ∀ (w w' : W) d, Γ.vert d = w → Γ.vert (Γ.flip d) = w' →
    T.frameLabel Γ b P (Z.1 w, Z.2) d = T.frameLabel Γ b P (Z.1 w', Z.2) (Γ.flip d)

/-- The string may run along more edges. -/
theorem IsLaid.mono {S' : Set E} (h : S ⊆ S') {P : D × Bool}
    {Z : (W → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)} (hZ : IsLaid b s lab W S P Z) :
    IsLaid b s lab W S' P Z :=
  ⟨hZ.fits, fun w d hd he => hZ.old w d hd fun h' => he (h h'), hZ.agree⟩

/-- The properties are kept by a matrix that acts at the vertex of the end and keeps them there. -/
theorem IsLaid.of_liftAt_ne_zero [DecidableEq V] {P Q : D × Bool} {w : W} (hP : Γ.vert P.1 = w)
    (hQ : Γ.vert Q.1 = w)
    {K : Matrix ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ}
    (hK : ∀ X' X, K X' X ≠ 0 → (T.Fits Γ b s P X → T.Fits Γ b s Q X') ∧
      ∀ d, Γ.vert d = w → T.frameLabel Γ b Q X' d = T.frameLabel Γ b P X d)
    {Z' Z : (W → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)} (hZ : IsLaid b s lab W S P Z)
    (h : liftAt w K Z' Z ≠ 0) : IsLaid b s lab W S Q Z' := by
  obtain ⟨hoff, h⟩ := ite_ne_right_iff.1 h
  obtain ⟨hfit, hframe⟩ := hK _ _ h
  have hall : ∀ (u : W) d, Γ.vert d = u →
      T.frameLabel Γ b Q (Z'.1 u, Z'.2) d = T.frameLabel Γ b P (Z.1 u, Z.2) d := by
    intro u d hd
    by_cases hu : u = w
    · exact hu ▸ hframe d (hd.trans (congrArg _ hu))
    · have hne : ∀ R : D × Bool, Γ.vert R.1 = w → d ≠ R.1 := fun R hR h =>
        hu (Subtype.ext (hd.symm.trans (h ▸ hR)))
      rw [frameLabel, frameLabel, if_neg (hne Q hQ), if_neg (hne P hP), hoff u hu]
  refine ⟨fun u hu => ?_, fun u d hd he => (hall u d hd).trans (hZ.old u d hd he),
    fun u u' d hd hd' => ?_⟩
  · obtain rfl : w = u := Subtype.ext (hQ.symm.trans hu)
    exact hfit (hZ.fits w hP)
  · rw [hall u d hd, hall u' _ hd', hZ.agree u u' d hd hd']

/-- Seen from the two ends of its edge, a junction shows the same string, and the inner and the
outer label change places. -/
theorem labels_flip (d : D) (side : Bool) (j : Σ a b c, T.V a b c) :
    T.stringLabel Γ b (Γ.flip d, !side) j = T.stringLabel Γ b (d, side) j ∧
      T.innerLabel Γ b (Γ.flip d, !side) j = T.outerLabel Γ b (d, side) j ∧
      T.outerLabel Γ b (Γ.flip d, !side) j = T.innerLabel Γ b (d, side) j := by
  have h : b.1 (Γ.edge (Γ.flip d)) = Γ.flip d ↔ ¬ b.1 (Γ.edge d) = d := by
    rw [Γ.edge_flip_apply]
    exact ⟨fun h h' => Γ.flip_ne d (h.symm.trans h'), b.2.dir_edge_eq_flip⟩
  by_cases ho : b.1 (Γ.edge d) = d <;> cases side <;>
    simp [stringLabel, innerLabel, outerLabel, h, ho]

/-- The properties are kept when the end passes on along an edge. -/
theorem IsLaid.cross {d : D} {side : Bool} {w w' : W} (hd : Γ.vert d = w)
    (hd' : Γ.vert (Γ.flip d) = w') (hS : Γ.edge d ∉ S)
    {Z : (W → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)}
    (hZ : IsLaid b s lab W S (d, side) Z) :
    IsLaid b s lab W (insert (Γ.edge d) S) (Γ.flip d, !side) Z := by
  obtain ⟨h₁, h₂, h₃⟩ := labels_flip (b := b) d side Z.2
  obtain ⟨f₁, f₂⟩ := hZ.fits w hd
  have hne := Γ.flip_ne d
  refine ⟨fun u hu => ⟨h₁.trans f₁, h₂.trans ?_⟩, fun u d₁ hd₁ he => ?_, fun u u' d₁ hd₁ hd₁' => ?_⟩
  · obtain rfl : w' = u := Subtype.ext (hd'.symm.trans hu)
    have h := hZ.old w d hd hS
    have h' := hZ.old w' _ hd' (by rwa [Γ.edge_flip_apply])
    rw [frameLabel, if_pos rfl] at h
    rw [frameLabel, if_neg hne, Γ.edge_flip_apply] at h'
    exact h.trans h'.symm
  · rw [Set.mem_insert_iff, not_or] at he
    have h := hZ.old u d₁ hd₁ he.2
    rw [frameLabel, if_neg fun h => he.1 (congrArg Γ.edge h)] at h
    rw [frameLabel, if_neg fun h => he.1 ((congrArg Γ.edge h).trans (Γ.edge_flip_apply d)), h]
  · by_cases h : d₁ = d
    · subst h
      obtain rfl : w = u := Subtype.ext (hd.symm.trans hd₁)
      rw [frameLabel, if_neg hne.symm, frameLabel, if_pos rfl]
      exact f₂.symm.trans h₃.symm
    by_cases h' : d₁ = Γ.flip d
    · subst h'
      rw [Γ.flip_flip] at hd₁' ⊢
      obtain rfl : w = u' := Subtype.ext (hd.symm.trans hd₁')
      rw [frameLabel, if_pos rfl, frameLabel, if_neg hne.symm]
      exact h₃.trans f₂
    have h'' := hZ.agree u u' d₁ hd₁ hd₁'
    rw [frameLabel, if_neg h, frameLabel, if_neg fun e => h' ((Γ.flip_flip d₁).symm.trans
      (congrArg Γ.flip e))] at h''
    rwa [frameLabel, if_neg h', frameLabel, if_neg fun e => h (Γ.flip.injective e)]

end FurtherTheorems.WalkerWang
