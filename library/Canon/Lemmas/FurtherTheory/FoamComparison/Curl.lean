/-
A curl on a strand of a diagram shifts the complex of the diagram.
-/
import Canon.Lemmas.FoamCategories.Comparison.KilledDiagram
import Canon.Lemmas.FoamCategories.Invariance.CurlMoves
import Canon.Lemmas.FoamCategories.Invariance.ShiftCentral

/-!
# A curl in a diagram

The complex of a curl is the identity of its strand in the degrees of the turn of the strand, and
shifted identities pass through complexes.  So a diagram with a curl has the complex of the
diagram without it, shifted in both degrees.

* `FurtherTheory.FoamComparison.curl`: the layers of a curl.
* `FurtherTheory.FoamComparison.nonempty_pathComplex_curl`: the complex of a curl.
* `FurtherTheory.FoamComparison.nonempty_directComplex_curl`: **the complex of a diagram with a
  curl**.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory Limits PresentedBicategory KacMoody QuantumGroup
  Diagram.Layered HomologicalComplex FoamCat

noncomputable section

namespace FurtherTheory.FoamComparison

variable {n : ℕ}

/-- The layers of a curl on the strand `x`: the strand crosses itself once. -/
def curl (x : Strand n) (over : Bool) : List (LinkLayer n) :=
  [([x], Piece.cup x, []), ([], Piece.cross x x over, [x.reverse]), ([x], Piece.cap x.reverse, [])]

variable {k : Type u} [Field k] {s : ℕ} {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- **The complex of a curl** is the identity of the strands in the degrees of the turn. -/
theorem nonempty_pathComplex_curl (hΦ : IsFoamation n Φ) (x : Strand n) (over : Bool)
    (p q : List (Strand n)) (he : Even (p.length + q.length + 1))
    (hs : p.length + q.length + 3 ≤ 2 * (s - 1))
    (hnil : stageWeight s (p ++ [x] ++ q) + Udot.wtDiv (glRoot (2 * s)) [] =
      stageWeight s (p ++ [x] ++ q))
    (h : IsTanglePath (p ++ [x] ++ q) ((curl x over).map (Layer.whisker p q)) (p ++ [x] ++ q)) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ _ _ h).1
      (hΦ.killedImage (killedMember k n [] _ _ hnil (turnDegree x (!over))
        (turnQuantum x (!over)))).1) := by
  have eL : (curl x over).map (Layer.whisker p q) =
      [(([x], Piece.cup x, []) : LinkLayer n), ([], Piece.cross x x over, [x.reverse])].map
        (Layer.whisker p q) ++ [(p ++ [x], Piece.cap x.reverse, q)] := by
    simp [curl, Layer.whisker]
  have eR : [((p, Piece.cup x, x :: q) : LinkLayer n),
      (p ++ [x], Piece.cross x.reverse x.reverse.reverse (!over), q),
      (p ++ [x], Piece.cap x.reverse, q)] =
      [(([], Piece.cup x, [x]) : LinkLayer n), ([x], Piece.cross x.reverse x (!over), [])].map
        (Layer.whisker p q) ++ [(p ++ [x], Piece.cap x.reverse, q)] := by
    simp [Layer.whisker]
  have hp' : IsTanglePath (p ++ [x] ++ q) [((p, Piece.cup x, x :: q) : LinkLayer n),
      (p ++ [x], Piece.cross x.reverse x.reverse.reverse (!over), q),
      (p ++ [x], Piece.cap x.reverse, q)] (p ++ [x] ++ q) := by
    simp [IsTanglePath, Diagram.Layered.IsPath, Layer.dom, Layer.cod, Piece.cup, Piece.cap,
      Piece.cross, Piece.dom, Piece.cod]
  obtain ⟨g⟩ := nonempty_pathComplex_cupTurn hΦ x.reverse x (!over) p (x :: q) (p ++ [x]) q rfl
    (by simp) (by simp) (by simpa [add_comm, add_left_comm, add_assoc] using he)
    (by simp; omega)
    (by rw [Strand.reverse_reverse]
        exact hasFactorialMultiplicity_zigzag (k := k) (s := s) p q x he (by omega)) hnil hp'
  rw [(turnDegree_reverse x (!over)).1, (turnDegree_reverse x (!over)).2] at g
  revert h g
  generalize_proofs
  revert hp'
  rw [eL, eR]
  intro hp' h g
  obtain ⟨f⟩ := nonempty_pathComplex_congr (A := []) (C := [(p ++ [x], Piece.cap x.reverse, q)])
    (fun u => completedObj Φ (stageWeight s u))
    (layerComplex Φ hΦ.additive hΦ.rickardBounded) h hp' fun w w' hA g₁ g₂ => by
      obtain rfl : p ++ [x] ++ q = w := hA
      exact nonempty_pathComplex_cupSlide hΦ x x over p q _ w' g₁ g₂
        (by simpa [add_comm, add_left_comm, add_assoc] using he) (by
          simp [FitsStage, Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cross, Piece.dom,
            Piece.cod]
          omega)
  exact ⟨f.trans g⟩

/-- A product of no divided powers in the degrees `e`, `t` is the identity shifted by `t`, moved
to the homological degree `e`. -/
theorem nonempty_killedMember_nil {m : ℕ} (lam : Fin m → ℤ)
    (hnil : lam + Udot.wtDiv (glRoot m) [] = lam) (e t : ℤ) :
    Nonempty (HomotopyEquiv (killedMember k n [] lam lam hnil e t).1
      (shiftHomComplex (killedUnitComplex (k := k) (n := n) lam t) (-e)).1) := by
  let _ := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
    (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  have : HasZeroObject (killedWeight (k := k) n lam ⟶ killedWeight n lam) :=
    hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨f⟩ := nonempty_killed_iso_of_wordMultiplicity (k := k)
    (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m) (c := glBubble k m) (C := glCartan m)
    (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j) (hQ0 := fun i => glQ_self k i)
    (hQ := glQ_isWeightedHomogeneous k) {nu | ¬ IsBounded n nu} (glQ_eq_rename_swap k)
    (isUnit_coeff_glQ k) ([] : List (ℤˣ × Fin (m - 1) × ℕ)) hnil
    (fun _ => by simpa [plainWord] using WordMultiplicity.nil (glKilledUnit k n lam))
  have f' : (toKilled (k := k) n lam lam).obj (glDivPowObj (k := k) [] lam lam hnil 0) ≅
      killedWord (k := k) n [] lam lam rfl 0 := f
  obtain ⟨g⟩ := nonempty_killedShift_divPow (k := k) (n := n) [] lam lam hnil 0 t
  obtain ⟨g'⟩ := nonempty_killedWord_comp (k := k) (n := n) [] [] lam lam lam rfl rfl rfl 0 t
  have e' : (toKilled (k := k) n lam lam).obj (glDivPowObj (k := k) [] lam lam hnil t) ≅
      killedWord (k := k) n [] lam lam rfl t :=
    eqToIso (by rw [add_zero]) ≪≫ g.symm ≪≫ (killedShiftFunctor (k := k) n lam lam t).mapIso f' ≪≫
      (killedShiftFunctorIso lam lam t).app _ ≪≫ g' ≪≫ eqToIso (by rw [zero_add]; rfl)
  exact ⟨.ofIso ((single _ (ComplexShape.up ℤ) e).mapIso e' ≪≫
    (((CochainComplex.singleFunctors _).shiftIso (-e) e 0 (neg_add_cancel e)).app _).symm)⟩

/-- **A curl in a diagram**: the complex of the diagram with the curl is the complex without it,
composed with the identity shifted by the quantum degree of the turn and moved by its homological
degree. -/
theorem nonempty_directComplex_curl (hΦ : IsFoamation n Φ) {D D' : LinkDiagram n}
    {A C : List (LinkLayer n)} {x : Strand n} {over : Bool} {p q : List (Strand n)}
    (hD : D.1 = A ++ C) (hD' : D'.1 = A ++ (curl x over).map (Layer.whisker p q) ++ C)
    (hfit : FitsStage (s - 1) D'.1) :
    Nonempty (HomotopyEquiv (directComplex hΦ D'.1 D'.2).1
      (hΦ.killedImage (shiftHomComplex (hcompComplex (killedDiagram k s D)
        (killedUnitComplex (k := k) (n := n) _ (turnQuantum x (!over))))
          (-turnDegree x (!over)))).1) := by
  obtain ⟨ls, h⟩ := D
  obtain ⟨ls', h'⟩ := D'
  subst hD hD'
  obtain ⟨w', hAM, hC⟩ := IsTanglePath.exists_of_append h'
  obtain ⟨w, hA, hM⟩ := IsTanglePath.exists_of_append hAM
  obtain rfl : w = p ++ [x] ++ q := by
    rw [hM.1]
    simp [Layer.whisker, Layer.dom, Piece.cup, Piece.dom]
  obtain rfl : w' = p ++ [x] ++ q := by
    rw [← hM.2.2.2]
    simp [Layer.whisker, Layer.cod, Piece.cap, Piece.cod]
  have he : Even (p.length + q.length + 1) := by
    simpa [add_comm, add_left_comm, add_assoc] using (IsTanglePath.even_length_iff hA).1 (by simp)
  have hs : p.length + q.length + 3 ≤ 2 * (s - 1) := by
    have := (hfit (Layer.whisker p q ([x], Piece.cup x, [])) (by simp [curl])).2
    simp [Layer.whisker, Layer.cod, Piece.cup, Piece.cod] at this
    omega
  have hnil : stageWeight s (p ++ [x] ++ q) + Udot.wtDiv (glRoot (2 * s)) [] =
      stageWeight s (p ++ [x] ++ q) := by simp [Udot.wtDiv]
  set e := turnDegree x (!over)
  set t := turnQuantum x (!over)
  let KA := pathComplex (fun u => killedWeight (k := k) n (stageWeight s u)) (killedLayer k s) A
    [] _ hA
  let KC := pathComplex (fun u => killedWeight (k := k) n (stageWeight s u)) (killedLayer k s) C
    _ [] hC
  obtain ⟨eA⟩ := hΦ.nonempty_pathComplex_killedLayer A _ _ hA
  obtain ⟨eC⟩ := hΦ.nonempty_pathComplex_killedLayer C _ _ hC
  obtain ⟨eM⟩ := nonempty_pathComplex_curl hΦ x over p q he hs hnil hM
  obtain ⟨eU⟩ := nonempty_killedMember_nil (k := k) (n := n) _ hnil e t
  -- the complex without unbounded weights
  obtain ⟨a₁⟩ := nonempty_hcompComplex_shiftHomComplex_right KA
    (killedUnitComplex (k := k) (n := n) (stageWeight s (p ++ [x] ++ q)) t) (-e)
  obtain ⟨a₂⟩ := nonempty_hcompComplex_shiftHomComplex_left
    (hcompComplex KA (killedUnitComplex (k := k) (n := n) (stageWeight s (p ++ [x] ++ q)) t)) KC
    (-e)
  obtain ⟨a₃⟩ := nonempty_hcompComplex_killedUnitComplex KC t
  obtain ⟨a₄⟩ := nonempty_pathComplex_append (fun u => killedWeight (k := k) n (stageWeight s u))
    (killedLayer k s) A C hA hC h
  obtain ⟨f⟩ := nonempty_homotopyEquiv_shift
    ((HomotopyEquiv.ofIso (hcompComplexAssociator KA _ KC)).trans
      ((hcompComplexHomotopyEquiv (.refl _) (.ofIso a₃)).trans
        ((HomotopyEquiv.ofIso (hcompComplexAssociator KA KC _).symm).trans
          (hcompComplexHomotopyEquiv a₄.symm (.refl _))))) (-e)
  have e₁ := ((hcompComplexHomotopyEquiv
    ((hcompComplexHomotopyEquiv (.refl _) eU).trans (.ofIso a₁))
    (HomotopyEquiv.refl KC.1)).trans (.ofIso a₂)).trans f
  -- its image
  obtain ⟨b₁⟩ := nonempty_pathComplex_append (fun u => completedObj Φ (stageWeight s u))
    (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ C hAM hC h'
  obtain ⟨b₂⟩ := nonempty_pathComplex_append (fun u => completedObj Φ (stageWeight s u))
    (layerComplex Φ hΦ.additive hΦ.rickardBounded) A _ hA hM hAM
  obtain ⟨c₁⟩ := hΦ.nonempty_killedImage_hcompComplex KA (killedMember k n [] _ _ hnil e t)
  obtain ⟨c₂⟩ := hΦ.nonempty_killedImage_hcompComplex
    (hcompComplex KA (killedMember k n [] _ _ hnil e t)) KC
  exact ⟨(b₁.trans (hcompComplexHomotopyEquiv ((b₂.trans (hcompComplexHomotopyEquiv eA eM)).trans
    (.ofIso c₁)) eC)).trans ((HomotopyEquiv.ofIso c₂).trans (hΦ.killedImageHomotopyEquiv e₁))⟩

end FurtherTheory.FoamComparison

end
