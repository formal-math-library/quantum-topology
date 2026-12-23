/-
The complexes of tangles given by words, and the value of a curl.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.EdgeElimination
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.FactorComplexes
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.TurnFoams

/-!
# The value of a curl

The complex of a composite of divided powers and crossings of uprights labelled `1` has the webs of
the smoothings as its terms, and the saddles as its differentials. A curl, the crossing of a strand
with a circle beside it, is the strand up to homotopy, shifted by the sign of the crossing.

* `FurtherTheory.LinkValues.isWebComplex_rung`, `FurtherTheory.LinkValues.isWebComplex_crossing`:
  a divided power and a crossing on top of a composite.
* `FurtherTheory.LinkValues.nonempty_curl`: the complex of a curl.
-/

open CategoryTheory Bicategory Limits PresentedBicategory HomologicalComplex
open FoamCat FoamCat.Sl2 MatrixFactorization FurtherTheory.SkewHowe

noncomputable section

namespace FurtherTheory.LinkValues

variable {m : ℕ} {ℓ μ ν : Labels m} {a c : Step m}
  {w : List (Letter m)} {S : Type} [Fintype S] {word : S → List (Rung m)} {deg : S → ℤ}
  {mat : S → S → Cell m}

/-- A crossing of uprights labelled `1` keeps the labels. -/
theorem wordAct_crossing (hμ : wordAct Letter.act w (some ℓ) = some μ) (hl : μ a.left = 1)
    (hr : μ a.right = 1) : wordAct Letter.act (.crossing a :: w) (some ℓ) = some μ :=
  (congrArg (Letter.crossing a).act hμ).trans (crossing_act_eq_self hl hr)

/-- The complex of the empty composite is the identity web. -/
theorem isWebComplex_nil (hw : wordAct Letter.act [] (some ℓ) = some ℓ) :
    IsWebComplex (wordComplex [] hw).1 (fun _ : PUnit.{1} => []) (fun _ => 0)
      fun _ _ => 0 := by
  have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  exact (isWebComplex_single (u := []) rfl).of_iso ((single _ _ 0).mapIso (eqToIso (by rfl)))

/-- A divided power on top of a composite. -/
theorem isWebComplex_rung {l : Rung m} (hμ : wordAct Letter.act w (some ℓ) = some μ)
    (hw : wordAct Letter.act (.rung l :: w) (some ℓ) = some ν)
    (h : IsWebComplex (wordComplex w hμ).1 word deg mat) :
    IsWebComplex (wordComplex (.rung l :: w) hw).1 (fun s => l :: word s) deg
      fun s t => whisk ℤ [l] [] (mat s t) := by
  classical
  have : HasZeroObject (FoamZero.obj m (some μ) ⟶ FoamZero.obj m (some ν)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  have hl : (Letter.rung l).act (some μ) = some ν := hμ ▸ hw
  obtain ⟨e⟩ := nonempty_rung_iso l hl
  rw [wordComplex_cons hμ hl hw]
  exact (h.hcomp ((isWebComplex_single _).of_iso e.symm)).reindex (Equiv.prodPUnit _).symm
    (fun _ => rfl) (fun _ => (add_zero _).symm) fun _ _ => (if_pos rfl).symm

/-- A crossing of uprights labelled `1` on top of a composite. -/
theorem isWebComplex_crossing [DecidableEq S]
    (hμ : wordAct Letter.act w (some ℓ) = some μ) (hl : μ a.left = 1) (hr : μ a.right = 1)
    (h : IsWebComplex (wordComplex w hμ).1 word deg mat) :
    IsWebComplex (wordComplex (.crossing a :: w) (wordAct_crossing hμ hl hr)).1
      (fun p : S × Bool => (Block.crossing a).web p.2 ++ word p.1)
      (fun p => deg p.1 + (Block.crossing a).degree p.2) fun p q =>
        if p.2 = q.2 then whisk ℤ ((Block.crossing a).web p.2) [] (mat p.1 q.1)
        else if p.1 = q.1 then ((deg p.1).negOnePow : ℤ) • whisk ℤ [] (word p.1)
          (if !p.2 && q.2 then saddle (some μ) [] a [] else 0)
        else 0 := by
  have ha : (Letter.crossing a).act (some μ) = some μ := crossing_act_eq_self hl hr
  obtain ⟨e⟩ := nonempty_crossing_iso a ha hl hr
  rw [wordComplex_cons hμ ha (wordAct_crossing hμ hl hr)]
  exact h.hcomp ((isWebComplex_crossingComplex a hl hr).of_iso e.symm)

/-- A splitting of a web complex into webs. -/
theorem exists_splitting {x y : Option (Labels m)}
    {K : CochainComplex (FoamZero.obj m x ⟶ FoamZero.obj m y) ℤ}
    (h : IsWebComplex K word deg mat) :
    ∃ (hw : ∀ s, wordAct Rung.act (word s) x = y)
      (hm : ∀ s t, mat s t ∈ cellsDeg x (word s) (word t) (-deg s - -deg t))
      (A : Splitting K S) (φ : ∀ s, A.obj s ≅ FoamZero.web (word s) (-deg s) (hw s)),
      A.deg = deg ∧ ∀ s t, A.mat s t = (φ s).hom ≫ webHom (hm s t) ≫ (φ t).inv := by
  obtain ⟨A, hw, hm, φ, hd, hmat⟩ := h
  refine ⟨hw, hm, A, φ, hd, fun s t => ?_⟩
  rw [← hmat]
  simp

/-- The complex of a crossing between two opposite rungs. -/
theorem isWebComplex_curl (hμ : wordAct Rung.act [.single c.reverse] (some ℓ) = some μ)
    (hl : μ a.left = 1) (hr : μ a.right = 1)
    (hw : wordAct Letter.act [.rung (.single c), .crossing a, .rung (.single c.reverse)]
      (some ℓ) = some ℓ) :
    IsWebComplex (wordComplex _ hw).1
      (fun b => .single c :: ((Block.crossing a).web b ++ [.single c.reverse]))
      (Block.crossing a).degree fun b b' =>
        if !b && b' then saddle (some ℓ) [.single c] a [.single c.reverse] else 0 := by
  have h₁ : wordAct Letter.act [.rung (.single c.reverse)] (some ℓ) = some μ := hμ
  refine (isWebComplex_rung _ hw (isWebComplex_crossing h₁ hl hr
    (isWebComplex_rung rfl h₁ (isWebComplex_nil rfl)))).reindex
      (Equiv.punitProd Bool).symm (fun _ => rfl) (fun b => (zero_add _).symm) fun b b' => ?_
  have h : whisk ℤ [Rung.single c] [] (whisk ℤ [] [Rung.single c.reverse]
      (saddle (some μ) [] a [])) =
        saddle (some ℓ) [.single c] a [.single c.reverse] := by
    rw [← hμ, whisk_saddle]
    exact whisk_saddle (x := some ℓ) _ [] _ _ _
  cases b <;> cases b' <;> simp [h]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- **A curl is the strand, shifted by the sign of the crossing**: a strand crosses the circle that
the two rungs make beside it. -/
theorem nonempty_curl (hs : ℓ c.source = 0) (ht : ℓ c.target = 2)
    (hac : (a.left = c.right ∧ ℓ a.right = 1) ∨ (a.right = c.left ∧ ℓ a.left = 1))
    (hw : wordAct Letter.act [.rung (.single c), .crossing a, .rung (.single c.reverse)]
      (some ℓ) = some ℓ) [HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ))] :
    Nonempty (HomotopyEquiv (wordComplex _ hw).1
      ((single _ (ComplexShape.up ℤ) 0).obj (FoamZero.web [] a.1 (wordAct_nil (some ℓ))))) := by
  obtain ⟨μ, hμ, hl, hr⟩ := exists_middle_one hs ht hac
  have h := isWebComplex_curl hμ hl hr hw
  let word : PUnit.{1} × Bool → List (Rung m) := fun x =>
    cond x.2 [.single c, .single a.down, .single a.down.reverse, .single c.reverse]
      [.single c, .single c.reverse]
  rcases Int.units_eq_one_or a.1 with ha | ha
  · obtain ⟨hu, hm, A, φ, hd, hmat⟩ := exists_splitting (h.reindex (Equiv.punitProd Bool)
      (word' := word) (deg' := fun x => cond x.2 1 0) (mat' := fun x y => if !x.2 && y.2 then
        foamCell (some ℓ) [.single c] (.create a.down) [.single c.reverse] else 0)
      (fun x => by rcases x with ⟨-, _ | _⟩ <;> simp [Block.web, ha, word, iWord])
      (fun x => by rcases x with ⟨-, _ | _⟩ <;> simp [Block.degree, ha])
      fun x y => by simp [saddle, ha])
    obtain ⟨ψ, hψ, -⟩ := exists_turn (a := a.down) hs ht hac (t := -0) (t₁ := -1) (t₂ := a.1)
      (by norm_num) (by simp [ha]) (hW := hu (⟨⟩, false)) (hV := hu (⟨⟩, true))
      (hm (⟨⟩, false) (⟨⟩, true)) (cellsDeg_of_eq (cut_mem hs ht hac) (by simp [ha]))
    refine nonempty_homotopyEquiv_of_edges A (fun x => φ (x, false) ≪≫ ψ)
      (Splitting.single _ 0) (fun _ => Iso.refl _) (fun _ => by rw [hd]; rfl)
      (fun _ _ => by simp [Splitting.single]) (μ := fun _ => 0) (fun _ _ _ => rfl)
      fun x => Or.inl ⟨by rw [hd]; rfl, by rw [hd]; rfl, ?_⟩
    rw [hmat]
    exact isIso_summand _ ψ _ hψ
  · obtain ⟨hu, hm, A, φ, hd, hmat⟩ := exists_splitting (h.reindex
      ((Equiv.punitProd Bool).trans Bool.involutive_not.toPerm) (word' := word)
      (deg' := fun x => cond x.2 (-1) 0) (mat' := fun x y => if x.2 && !y.2 then
        foamCell (some ℓ) [.single c] (.annihilate a.down) [.single c.reverse] else 0)
      (fun x => by rcases x with ⟨-, _ | _⟩ <;> simp [Block.web, ha, word, iWord])
      (fun x => by rcases x with ⟨-, _ | _⟩ <;> simp [Block.degree, ha])
      fun x y => by simp [saddle, ha])
    obtain ⟨ψ, -, hψ⟩ := exists_turn (a := a.down) hs ht hac (t := -0) (t₁ := a.1) (t₂ := - -1)
      (by simp [ha]) (by norm_num) (hW := hu (⟨⟩, false)) (hV := hu (⟨⟩, true))
      (cellsDeg_of_eq (join_mem hs ht hac) (by simp [ha])) (hm (⟨⟩, true) (⟨⟩, false))
    refine nonempty_homotopyEquiv_of_edges A
      (fun x => φ (x, false) ≪≫ ψ ≪≫ biprod.braiding _ _)
      (Splitting.single _ 0) (fun _ => Iso.refl _) (fun _ => by rw [hd]; rfl)
      (fun _ _ => by simp [Splitting.single]) (μ := fun _ => -1) (fun _ _ _ => rfl)
      fun x => Or.inr ⟨by rw [hd]; rfl, by rw [hd]; rfl, ?_⟩
    rw [hmat]
    exact isIso_summand' _ (ψ ≪≫ biprod.braiding _ _) _ (by simpa using hψ)

end FurtherTheory.LinkValues

end
