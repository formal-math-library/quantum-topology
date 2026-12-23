/-
The maps of a matching of cubes that lower no degree at the crossing of the standing strands.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveCubeMaps
import Canon.Lemmas.FloerLinks.Sweep.CubeFiltration

/-!
# Monotone maps of matched families of cubes

In the third move of `a b c` to `a' b' c'` the components of the map of a matching keep `c` smooth
as `a'`.  Where the turn of the second cube is invertible, less the boundaries of one homotopy
they keep `a` smooth as `c'`, and the corrected maps still make an equivalence with the map back.

* `FloerLinks.Sweep.matchEntry_eq_zero_last`: `c` smooth goes to `a'` smooth.
* `FloerLinks.Sweep.correctedEntry`: the corrected components.
* `FloerLinks.Sweep.correctedEntry_eq_zero_first`: `a` smooth goes to `c'` smooth.
* `FloerLinks.Sweep.isEquivalencePair_corrected`: they give an equivalence.
-/

open GlFoam GlFoam.BraidCorner FloerLinks.ThirdMove

noncomputable section

namespace FloerLinks.Sweep

section Entries

variable {R : Type} [CommRing R] {S S' : BraidCorner → Type}
  [∀ x, AddCommGroup (S x)] [∀ x, Module R (S x)]
  [∀ x, AddCommGroup (S' x)] [∀ x, Module R (S' x)]
  {K : BraidCube R (S .abc) (S .ab) (S .ac) (S .bc) (S .a) (S .b) (S .c) (S .none)}
  {L : BraidCube R (S' .abc) (S' .ab) (S' .ac) (S' .bc) (S' .a) (S' .b) (S' .c) (S' .none)}

/-- **The last crossing.**  No component lowers its degree: from a corner without a thick edge at
`c` there is none to one with a thick edge at `a'`. -/
theorem matchEntry_eq_zero_last (m : BraidCube.Match K L) {x y : BraidCorner}
    (hx : x.mask 2 = 0) (hy : y.mask 0 = 1) : matchEntry m x y = 0 := by
  revert hx hy
  cases x <;> cases y <;> simp [matchEntry, crossEntry, BraidCorner.mask]

/-- The component of the homotopy of the first crossing. -/
def firstEntry (m : BraidCube.Match K L) (ρ : S' .c →ₗ[R] S' .a) : ∀ x y, S x →ₗ[R] S' y
  | .b, .ac => L.G ∘ₗ ρ ∘ₗ m.b.toLinearMap
  | _, _ => 0

/-- The components across less the boundaries of that homotopy. -/
def correctedEntry (m : BraidCube.Match K L) (ρ : S' .c →ₗ[R] S' .a) : ∀ x y, S x →ₗ[R] S' y
  | .b, .a => ρ ∘ₗ m.b.toLinearMap
  | .b, .c => 0
  | .bc, .ac => 0
  | .ab, .ac => -(L.G ∘ₗ ρ ∘ₗ m.b.toLinearMap ∘ₗ K.abA)
  | x, y => matchEntry m x y

/-- **The first crossing.**  After the correction there is no component from a corner without a
thick edge at `a` to one with a thick edge at `c'`. -/
theorem correctedEntry_eq_zero_first (m : BraidCube.Match K L) (ρ : S' .c →ₗ[R] S' .a)
    {x y : BraidCorner} (hx : x.mask 0 = 0) (hy : y.mask 2 = 1) :
    correctedEntry m ρ x y = 0 := by
  revert hx hy
  cases x <;> cases y <;>
    simp [correctedEntry, matchEntry, crossEntry, BraidCorner.mask]

/-- The corrected components give the map less the boundaries of the homotopy. -/
theorem crossMap_correctedEntry (m : BraidCube.Match K L) (ρ : S' .c →ₗ[R] S' .a)
    (hρ : ∀ u, ρ (L.acA (L.G u)) = u) (hρ' : ∀ w, L.acA (L.G (ρ w)) = w) (x : ∀ l, S l) :
    toWhole (R := R) (M := fun _ : Unit => S') () (crossMap (correctedEntry m ρ) x) =
      toWhole (R := R) (M := fun _ : Unit => S') () (crossMap (matchEntry m) x) -
        (L.total (toWhole (R := R) (M := fun _ : Unit => S') ()
            (crossMap (firstEntry m ρ) x)) +
          firstHomotopy m ρ (K.total (toWhole (R := R) (M := fun _ : Unit => S) () x))) := by
  have hr : ρ (m.b (K.bcC (x .bc))) = L.abB (m.bc (x .bc)) := by
    rw [← m.bc_step.1, hρ]
  simp [toWhole, crossMap_apply, DrawnDiagram.sum_corner, correctedEntry, matchEntry, crossEntry,
    firstEntry, firstHomotopy, BraidCube.total, L.acC_G, hρ', hr]
  abel

end Entries

section Families

variable {k R : Type} [CommRing k] [CommRing R] {O : Type} {M M' : O → BraidCorner → Type}
  [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)] [∀ o l, Module k (M o l)]
  [∀ o l, AddCommGroup (M' o l)] [∀ o l, Module R (M' o l)] [∀ o l, Module k (M' o l)]
  {F : StateFamily k R M} {F' : StateFamily k R M'}
  {step : ∀ o o' l, M o l →ₗ[R] M o' l} {step' : ∀ o o' l, M' o l →ₗ[R] M' o' l}
  {K : ∀ o, BraidCube.Over R M o} {L : ∀ o, BraidCube.Over R M' o}

omit [∀ o l, Module k (M o l)] [∀ o l, Module k (M' o l)] in
/-- The differential of a cube squares to zero. -/
theorem total_total {o : O} (K : BraidCube.Over R M o)
    (y : BraidCube.Whole (M o .abc) (M o .ab) (M o .ac) (M o .bc) (M o .a) (M o .b) (M o .c)
      (M o .none)) : K.total (K.total y) = 0 := by
  obtain ⟨x, ⟨p, q, r⟩, ⟨u, v, w⟩, o'⟩ := y
  simp [BraidCube.total, K.square_top.1, K.square_top.2.1, K.square_top.2.2, K.square_bot.1,
    K.square_bot.2.1, K.square_bot.2.2]
  abel

/-- **The corrected maps give an equivalence** with the map back, by natural homotopies. -/
theorem isEquivalencePair_corrected (hK : BraidCube.IsNatural F step K)
    (hL : BraidCube.IsNatural F' step' L) {m : ∀ o, BraidCube.Match (K o) (L o)}
    (hm : BraidCube.Match.IsNatural F F' step step' m) {ρ : ∀ o, M' o .c →ₗ[R] M' o .a}
    (hρn : IsNaturalPart F' F' step' step' ρ) (hA : IsNaturalPart F F step step fun o => (K o).abA)
    (hρ : ∀ o u, ρ o ((L o).acA ((L o).G u)) = u)
    (hρ' : ∀ o w, (L o).acA ((L o).G (ρ o w)) = w) :
    IsEquivalencePair F F' (fun o => crossMap (correctedEntry (m o) (ρ o)))
      fun o => crossMap (matchEntryBack (m o)) := by
  obtain ⟨hf, hg, cf, cg, ⟨u, hu, hgf⟩, v, hv, hfg⟩ := isEquivalencePair_cross hK hL hm
  have hb := hm.singles.1
  have hh : StateFamily.IsNaturalMap F F' (-1) fun o => crossMap (firstEntry (m o) (ρ o)) := by
    refine isNaturalMap_crossMap hK.step_apply hL.step_apply fun x y => ?_
    cases x <;> cases y <;>
      first
      | exact .inl fun _ => rfl
      | exact .inr ⟨by rw [hK.deg_eq, hL.deg_eq]; rfl, hL.split.1.comp (hρn.comp hb)⟩
  have key : ∀ o a, crossMap (correctedEntry (m o) (ρ o)) a = crossMap (matchEntry (m o)) a -
      (F'.diff o (crossMap (firstEntry (m o) (ρ o)) a) +
        crossMap (firstEntry (m o) (ρ o)) (F.diff o a)) := fun o a => by
    apply (toWhole (R := R) o).injective
    rw [map_sub, map_add, hL.diff_eq]
    refine (crossMap_correctedEntry (m o) (ρ o) (hρ o) (hρ' o) a).trans ?_
    congr 1
    congr 1
    show firstHomotopy (m o) (ρ o) ((K o).total (toWhole (R := R) o a)) = _
    rw [← hK.diff_eq]
    simp [toWhole, crossMap_apply, DrawnDiagram.sum_corner, firstEntry, firstHomotopy]
  have sq : ∀ o a, F.diff o (F.diff o a) = 0 := fun o a =>
    (toWhole (R := R) o).injective (by rw [hK.diff_eq, hK.diff_eq, total_total, map_zero])
  have sq' : ∀ o a, F'.diff o (F'.diff o a) = 0 := fun o a =>
    (toWhole (R := R) o).injective (by rw [hL.diff_eq, hL.diff_eq, total_total, map_zero])
  refine ⟨?_, hg, fun o a => ?_, cg,
    ⟨fun o => u o - crossMap (matchEntryBack (m o)) ∘ₗ crossMap (firstEntry (m o) (ρ o)),
      hu.sub (hh.comp hg (by norm_num)), fun o a => ?_⟩,
    fun o => v o - crossMap (firstEntry (m o) (ρ o)) ∘ₗ crossMap (matchEntryBack (m o)),
    hv.sub (hg.comp hh (by norm_num)), fun o a => ?_⟩
  · obtain ⟨⟨-, kC, -, -⟩, -, kH⟩ := hK.steps, hK.split
    refine isNaturalMap_crossMap hK.step_apply hL.step_apply fun x y => ?_
    rcases Classical.em ((x = .b ∧ (y = .a ∨ y = .c)) ∨ (y = .ac ∧ (x = .bc ∨ x = .ab)))
      with h | h
    · rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
      · exact .inr ⟨by rw [hK.deg_eq, hL.deg_eq]; rfl, hρn.comp hb⟩
      · exact .inl fun _ => rfl
      · exact .inl fun _ => rfl
      · exact .inr ⟨by rw [hK.deg_eq, hL.deg_eq]; rfl,
          isNaturalPart_neg (hL.split.1.comp (hρn.comp (hb.comp hA)))⟩
    · obtain ⟨⟨kA, -, kB, kac⟩, kG, -⟩ := hK.steps, hK.split
      obtain ⟨⟨lA, lC, lB, lac⟩, lG, lH⟩ := hL.steps, hL.split
      obtain ⟨⟨mt, mt'⟩, ⟨mab, mbc⟩, ⟨-, mc, mn⟩, -⟩ :=
        And.intro hm.top (And.intro hm.pairs (And.intro hm.singles hm.symm_part))
      cases x <;> cases y <;>
        first
        | (refine absurd ?_ h; simp; done)
        | exact .inl fun _ => rfl
        | exact .inr ⟨by rw [hK.deg_eq, hL.deg_eq]; rfl, by
            first
            | exact mt
            | exact mbc
            | exact mbc.comp (kA.comp kH)
            | exact isNaturalPart_neg (lG.comp (lB.comp (mbc.comp (kA.comp kH))))
            | exact mab
            | exact mab.comp (kC.comp kH)
            | exact mc
            | exact mc.comp (kac.comp kG)
            | exact mn⟩
  · rw [key, key, cf, map_sub, map_add, sq, sq', map_zero, zero_add, add_zero]
  · rw [key, map_sub, map_add, hgf, cg]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    abel
  · rw [key, hfg, ← cg]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    abel

end Families

end FloerLinks.Sweep

end
