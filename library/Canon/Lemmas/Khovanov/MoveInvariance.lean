/-
The filtered Lee homology of a planar diagram code is unchanged by relabellings and by the
Reidemeister moves.
-/
import Canon.Lemmas.Khovanov.MatchingFiltration
import Canon.Lemmas.Khovanov.MoveCubes
import Canon.Lemmas.Khovanov.Rasmussen
import Canon.Lemmas.Khovanov.IsoInvariance
import Canon.Lemmas.Khovanov.MergeSplit
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Diagram.MoveForms
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.Lemmas.Diagram.PlanarChain
import Canon.Lemmas.KhovanovR3.FlipCube
import Canon.Lemmas.KhovanovR3.Flip

/-!
# Filtered Lee homology under relabellings and Reidemeister moves

For an oriented planar diagram code, Lee's complex is filtered by the `q`-grading
(`KhovanovB.qFiltration`).  This file shows that the filtered homology, in the sense of
`FilteredComplex.FilteredEquiv`, does not change when the code is relabelled, when a curl is
added (first Reidemeister move), when one strand is pushed over another (second Reidemeister
move) and when a strand is moved across a triangle (third Reidemeister move), all the codes
being planar and the orientations being carried along.  Hence it is the same for two oriented
codes joined by a chain of such steps (`Diagram.PD.PlanarChain`), and so are the gradings of the
nonzero classes, the numbers `s_min` and `s_max`, and Rasmussen's invariant.

## Main results

* `KhovanovB.filteredEquiv_cube_of_curl`, `KhovanovB.filteredEquiv_cube_of_bigon`: the cubes of
  resolutions, with the shifts of the degree.
* `KhovanovB.filteredEquiv_of_isoCarrying`: relabellings.
* `KhovanovB.filteredEquiv_of_addsOrientedCurl`: the first Reidemeister move.
* `KhovanovB.filteredEquiv_of_addsOrientedBigon`: the second Reidemeister move.
* `KhovanovB.filteredEquiv_of_flipsOrientedTriangle`: the third Reidemeister move.
* `KhovanovB.filteredEquiv_of_planarChain`, `KhovanovB.rasmussenS_eq_of_planarChain`: chains of
  moves through planar codes.
-/

namespace KhovanovB

open FilteredComplex Diagram Diagram.PD CubeCommutes CubeFace ReidemeisterII

section Cube

variable {D D' : PD}

/-- **The cube of resolutions of a diagram with a curl.**  Let `D` be the planar code `D'` with
the crossing of a curl erased, the curl being at the dart `d`.  The cubes of resolutions of `D'`
and `D` with Lee's structure constants have the same filtered homology, the degrees of `D'`
being shifted by `1` if `d` lies on the under strand and by `-2` if it lies on the over
strand. -/
theorem filteredEquiv_cube_of_curl (hD : D.IsPlanar) (hD' : D'.IsPlanar) {d : D'.Dart}
    (hd : D'.edge d = D'.rot d) {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    (h : D'.ErasesVia [d.1] D f r) (k : ℤ) :
    FilteredEquiv
      (Matrix.of fun x y : Σ s : D'.State, D'.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2))
          leeMulCoeff leeComulCoeff x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Σ s : D'.State, D'.Circle s → Bool))
        fun x => CubeDegree.qDegree x + (k + if D'.isOver d then -2 else 1))
      (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
          leeMulCoeff leeComulCoeff x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Σ s : D.State, D.Circle s → Bool))
        fun x => CubeDegree.qDegree x + k) := by
  obtain ⟨ext, φ, Z, hC⟩ := exists_isCurl_of_erasesVia hd h
  exact hC.filteredEquiv (isMergeSplit_of_isPlanar hD) (isMergeSplit_of_isPlanar hD')
    D'.circleOf_surjective (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide)
    (hD'.lee_mul_self leeMulCoeff leeComulCoeff (by decide) (by decide) _ fun _ _ => rfl) k

/-- **The cube of resolutions of a diagram with a bigon.**  Let `D'` be a planar code and `D` a
planar code such that `D'` is `D` with one strand pushed over another.  The cubes of resolutions
of `D'` and `D` with Lee's structure constants have the same filtered homology, the degrees of
`D'` being shifted by `-1`. -/
theorem filteredEquiv_cube_of_bigon (hD : D.IsPlanar) (hD' : D'.IsPlanar) (h : AddsBigon D D')
    (k : ℤ) :
    FilteredEquiv
      (Matrix.of fun x y : Σ s : D'.State, D'.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2))
          leeMulCoeff leeComulCoeff x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Σ s : D'.State, D'.Circle s → Bool))
        fun x => CubeDegree.qDegree x + (k - 1))
      (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
          leeMulCoeff leeComulCoeff x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Σ s : D.State, D.Circle s → Bool))
        fun x => CubeDegree.qDegree x + k) := by
  obtain ⟨a, b, W, A, B, f, ext, φ, hB, hF, hFa, hFb, hcases⟩ := h.exists_isBigon_face hD'
  exact filteredEquiv_of_isBigon hB hF hFa hFb hcases (isMergeSplit_of_isPlanar hD)
    (isMergeSplit_of_isPlanar hD') (by decide) (by decide)
    ⟨by decide, by decide, by decide, by decide⟩ (by decide) (by decide)
    (hD'.lee_mul_self leeMulCoeff leeComulCoeff (by decide) (by decide) _ fun _ _ => rfl) k

/-- **The cube of resolutions of a relabelled diagram.**  The cubes of resolutions of a planar
code `D` and of a relabelling `D'` of it, with Lee's structure constants, have the same filtered
homology for the same shift of the degree. -/
theorem filteredEquiv_cube_of_isIsoVia (hD : D.IsPlanar) {e : D.Crossing ≃ D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D.IsIsoVia D' e r) (k : ℤ) :
    FilteredEquiv
      (Matrix.of fun x y : Σ s : D'.State, D'.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
          (fun c => D'.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Σ s : D'.State, D'.Circle s → Bool))
        fun x => CubeDegree.qDegree x + k)
      (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Σ s : D.State, D.Circle s → Bool))
        fun x => CubeDegree.qDegree x + k) := by
  have hinc : ∀ x y : Σ s : D.State, D.Circle s → Bool,
      CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
          (fun c => D'.edgeOf (c, 2)) leeMulCoeff leeComulCoeff (PlanarCube.isoEquiv h x)
          (PlanarCube.isoEquiv h y) =
        CubeRelabel.reorderSign e x.1 * CubeRelabel.reorderSign e y.1 *
          CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
            (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y := fun x y =>
    CubeRelabel.cubeIncidence_enhancedEquiv D.circleOf_surjective D'.circleOf_surjective
      h.edgeMap_surjective h.circleOf_edgeMap_eq_iff (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2))
      leeMulCoeff leeComulCoeff (by decide) (by decide) (fun s c => h.circleOf_marked_cases s c)
      (fun s c hs hne => by
        rcases hD.circleOf_merge_or_split s c hs with ⟨-, h2, -⟩ | ⟨h1, -, -⟩
        · exact h2
        · exact absurd h1 hne)
      x y
  have hρ : ∀ s : D.State, (CubeRelabel.reorderSign e s : ℚ) * (CubeRelabel.reorderSign e s : ℚ)
      = 1 := fun s => by exact_mod_cast CubeRelabel.reorderSign_mul_self e s
  have key := filteredEquiv_reindex
    (Matrix.of fun x y : Σ s : D'.State, D'.Circle s → Bool =>
      (CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
        (fun c => D'.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ))
    (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
      (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ))
    (PlanarCube.isoEquiv h)
    (fun x => Units.mkOfMulEqOne (CubeRelabel.reorderSign e x.1 : ℚ)
      (CubeRelabel.reorderSign e x.1 : ℚ) (hρ x.1))
    (fun x y => by
      rw [Matrix.of_apply, Matrix.of_apply, hinc]
      show (CubeRelabel.reorderSign e x.1 : ℚ) * _ = _ * (CubeRelabel.reorderSign e y.1 : ℚ)
      push_cast
      linear_combination (CubeRelabel.reorderSign e y.1 : ℚ) *
        (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ) * hρ x.1)
    (fun x => CubeDegree.qDegree x + k)
  have hdeg : (fun x : Σ s : D.State, D.Circle s → Bool =>
      CubeDegree.qDegree (PlanarCube.isoEquiv h x) + k) = fun x => CubeDegree.qDegree x + k := by
    funext x
    rw [PlanarCube.qDegree_isoEquiv]
  rw [hdeg] at key
  exact key

end Cube

section Oriented

variable {X Y : Σ D : PD, D.Orientation}

/-- **Filtered Lee homology of a relabelled diagram.**  Two oriented planar codes that differ by
a relabelling carrying the directions have the same filtered Lee homology. -/
theorem filteredEquiv_of_isoCarrying (hX : X.1.IsPlanar) (hY : Y.1.IsPlanar)
    (h : IsoCarrying X.1 Y.1 X.2.out Y.2.out) :
    FilteredEquiv (leeDifferential Y.1) (qFiltration Y.1 Y.2) (leeDifferential X.1)
      (qFiltration X.1 X.2) := by
  have hp := h.card_filter_sign 1
  have hn := h.card_filter_sign (-1)
  obtain ⟨e, r, hvia, -⟩ := h.exists_isIsoVia
  have key := filteredEquiv_cube_of_isIsoVia hX hvia
    (((Finset.univ.filter fun c => X.1.sign X.2 c = 1).card : ℤ) -
      2 * ((Finset.univ.filter fun c => X.1.sign X.2 c = -1).card : ℤ))
  have key' := (filteredEquiv_cube Y.2 hY).symm
  rw [hp, hn] at key'
  exact (key'.trans key).trans (filteredEquiv_cube X.2 hX)

/-- **Filtered Lee homology and the first Reidemeister move.**  If the oriented planar code `Y`
is the oriented planar code `X` with a curl added, of any oriented form, the two codes have the
same filtered Lee homology. -/
theorem filteredEquiv_of_addsOrientedCurl (hX : X.1.IsPlanar) (hY : Y.1.IsPlanar)
    {ccw firstOver : Bool} (h : AddsOrientedCurl ccw firstOver X Y) :
    FilteredEquiv (leeDifferential Y.1) (qFiltration Y.1 Y.2) (leeDifferential X.1)
      (qFiltration X.1 X.2) := by
  obtain ⟨d, hd, -, -, hE⟩ := h
  have hp := hE.card_filter_sign 1
  have hn := hE.card_filter_sign (-1)
  have hs := Y.1.sign_of_edge_eq_rot Y.2 d hd
  obtain ⟨f, r, hvia, -⟩ := hE
  have key := filteredEquiv_cube_of_curl hX hY hd hvia
    (((Finset.univ.filter fun c => X.1.sign X.2 c = 1).card : ℤ) -
      2 * ((Finset.univ.filter fun c => X.1.sign X.2 c = -1).card : ℤ))
  have hk : (((Finset.univ.filter fun c => X.1.sign X.2 c = 1).card : ℤ) -
        2 * ((Finset.univ.filter fun c => X.1.sign X.2 c = -1).card : ℤ)) +
        (if Y.1.isOver d then -2 else 1) =
      ((Finset.univ.filter fun c => Y.1.sign Y.2 c = 1).card : ℤ) -
        2 * ((Finset.univ.filter fun c => Y.1.sign Y.2 c = -1).card : ℤ) := by
    rw [hp, hn, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.filter_singleton,
      Finset.filter_singleton, hs]
    cases Y.1.isOver d <;> simp <;> ring
  rw [hk] at key
  exact ((filteredEquiv_cube Y.2 hY).symm.trans key).trans (filteredEquiv_cube X.2 hX)

/-- **Filtered Lee homology and the second Reidemeister move.**  If the oriented planar code `Y`
is the oriented planar code `X` with one strand pushed over another, of any oriented form, the
two codes have the same filtered Lee homology. -/
theorem filteredEquiv_of_addsOrientedBigon (hX : X.1.IsPlanar) (hY : Y.1.IsPlanar)
    {parallel firstPositive : Bool} (h : AddsOrientedBigon parallel firstPositive X Y) :
    FilteredEquiv (leeDifferential Y.1) (qFiltration Y.1 Y.2) (leeDifferential X.1)
      (qFiltration X.1 X.2) := by
  obtain ⟨a, b, hne, hab, hba, hoa, hob, -, -, hE⟩ := h
  have hover : Y.1.isOver a ≠ Y.1.isOver b := by
    rw [hoa, hob]
    exact Bool.noConfusion
  have hp := hE.card_filter_sign 1
  have hn := hE.card_filter_sign (-1)
  have hs := Y.1.sign_add_sign_of_bigon Y.2 a b hab hba hover
  obtain ⟨f, r, hvia, -⟩ := hE
  have key := filteredEquiv_cube_of_bigon hX hY ⟨a, b, hne, hab, hba, hover, f, r, hvia⟩
    (((Finset.univ.filter fun c => X.1.sign X.2 c = 1).card : ℤ) -
      2 * ((Finset.univ.filter fun c => X.1.sign X.2 c = -1).card : ℤ))
  have hcard : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      (([a.1, b.1] : List Y.1.Crossing).toFinset.filter fun c' => Y.1.sign Y.2 c' = ε).card =
        1 := by
    intro ε hε
    rw [List.toFinset_cons, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.filter_insert, Finset.filter_singleton]
    rcases Y.1.sign_eq_one_or Y.2 a.1 with ha | ha <;>
      rcases Y.1.sign_eq_one_or Y.2 b.1 with hb | hb <;>
      rcases hε with rfl | rfl <;> rw [ha, hb] at hs <;> simp [ha, hb] at hs ⊢
  have hk : (((Finset.univ.filter fun c => X.1.sign X.2 c = 1).card : ℤ) -
        2 * ((Finset.univ.filter fun c => X.1.sign X.2 c = -1).card : ℤ)) - 1 =
      ((Finset.univ.filter fun c => Y.1.sign Y.2 c = 1).card : ℤ) -
        2 * ((Finset.univ.filter fun c => Y.1.sign Y.2 c = -1).card : ℤ) := by
    rw [hp, hn, hcard 1 (Or.inl rfl), hcard (-1) (Or.inr rfl)]
    push_cast
    ring
  rw [hk] at key
  exact ((filteredEquiv_cube Y.2 hY).symm.trans key).trans (filteredEquiv_cube X.2 hX)

/-- **Filtered Lee homology and the third Reidemeister move.**  If the oriented planar code `Y`
is obtained from the oriented planar code `X` by moving a strand across a triangle, for any
directions of the three strands, the two codes have the same filtered Lee homology. -/
theorem filteredEquiv_of_flipsOrientedTriangle (hX : X.1.IsPlanar) (hY : Y.1.IsPlanar)
    {tm tb mb : Bool} (h : FlipsOrientedTriangle tm tb mb X Y) :
    FilteredEquiv (leeDifferential Y.1) (qFiltration Y.1 Y.2) (leeDifferential X.1)
      (qFiltration X.1 X.2) := by
  have hpos := card_filter_sign_eq_of_isOrientedMove_triangle (τ := (tm, tb, mb)) (X := X)
    (Y := Y) h 1
  have hneg := card_filter_sign_eq_of_isOrientedMove_triangle (τ := (tm, tb, mb)) (X := X)
    (Y := Y) h (-1)
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, hoa, hoc, -, -, -, hiso⟩ :=
    flipsOrientedTriangle_iff.1 h
  have hT : KhovanovR3.IsTriangle X.1 a b c := ⟨hab, hbc, hac, h₁, h₂, h₃⟩
  obtain ⟨e, Φ, hF, hl⟩ := KhovanovR3.exists_isFlipVia hT hiso.iso
  have hov : ¬ (X.1.isOver a = X.1.isOver b ∧ X.1.isOver b = X.1.isOver c) := by
    rintro ⟨e1, e2⟩
    rw [← e1, hoa, hoc] at e2
    exact Bool.noConfusion e2
  obtain ⟨K, K', Wt, _, _, _, _, _, e₁, e₂, ε, ε', u, hε1, hε1', hu, hε, hε', hB, hK, hK', hW⟩ :=
    KhovanovR3.exists_cube_matchings_of_isFlipVia hT hF hl hX hY hov (m := leeMulCoeff)
      (Δ := leeComulCoeff) (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
  exact (filteredEquiv_of_cube_matchings X.2 Y.2 hX hY hpos hneg e₁ e₂ ε ε' u hε1 hε1' hu hε
    hε' hB hK hK' fun w => (hW w).2).symm

/-- **Filtered Lee homology and one oriented Reidemeister move.**  If the oriented planar code
`Y` is obtained from the oriented planar code `X` by a Reidemeister move of any oriented form,
the two codes have the same filtered Lee homology. -/
theorem filteredEquiv_of_isOrientedMove (hX : X.1.IsPlanar) (hY : Y.1.IsPlanar)
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} (h : IsOrientedMove τ X Y) :
    FilteredEquiv (leeDifferential Y.1) (qFiltration Y.1 Y.2) (leeDifferential X.1)
      (qFiltration X.1 X.2) := by
  rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
  · exact filteredEquiv_of_addsOrientedCurl hX hY h
  · exact filteredEquiv_of_addsOrientedBigon hX hY h.addsOrientedBigon
  · exact filteredEquiv_of_flipsOrientedTriangle hX hY h

/-- **Filtered Lee homology is invariant along chains of Reidemeister moves.**  Two oriented
codes joined by a finite sequence of relabellings and oriented Reidemeister moves, all the codes
of the sequence being planar, have the same filtered Lee homology. -/
theorem filteredEquiv_of_planarChain (h : PlanarChain X Y) :
    FilteredEquiv (leeDifferential X.1) (qFiltration X.1 X.2) (leeDifferential Y.1)
      (qFiltration Y.1 Y.2) := by
  refine PlanarChain.rel
    (R := fun X Y => FilteredEquiv (leeDifferential X.1) (qFiltration X.1 X.2)
      (leeDifferential Y.1) (qFiltration Y.1 Y.2))
    (fun X => FilteredEquiv.refl _ _) (fun _ _ _ h1 h2 => h1.trans h2) ?_ h
  rintro X Y ⟨hX, hY, hiso | ⟨τ, hm | hm⟩⟩
  · exact (filteredEquiv_of_isoCarrying hX hY hiso).symm
  · exact (filteredEquiv_of_isOrientedMove hX hY hm).symm
  · exact filteredEquiv_of_isOrientedMove hY hX hm

/-- The gradings of the nonzero classes of Lee homology are the same for two oriented codes
joined by a chain of Reidemeister moves through planar codes. -/
theorem gradings_eq_of_planarChain (h : PlanarChain X Y) :
    {i | ∃ x : LeeHomology X.1, x ≠ 0 ∧ HasGrading (leeFiltration X.1 X.2) x i} =
      {i | ∃ x : LeeHomology Y.1, x ≠ 0 ∧ HasGrading (leeFiltration Y.1 Y.2) x i} :=
  (filteredEquiv_of_planarChain h).gradings_eq

/-- The number `s_min` is the same for two oriented codes joined by a chain of Reidemeister
moves through planar codes. -/
theorem sMin_eq_of_planarChain (h : PlanarChain X Y) : sMin X.1 X.2 = sMin Y.1 Y.2 :=
  congrArg sInf (gradings_eq_of_planarChain h)

/-- The number `s_max` is the same for two oriented codes joined by a chain of Reidemeister
moves through planar codes. -/
theorem sMax_eq_of_planarChain (h : PlanarChain X Y) : sMax X.1 X.2 = sMax Y.1 Y.2 :=
  congrArg sSup (gradings_eq_of_planarChain h)

/-- **Rasmussen's invariant is invariant along chains of Reidemeister moves.**  Two oriented
codes joined by a finite sequence of relabellings and oriented Reidemeister moves through planar
codes have the same invariant `s`. -/
theorem rasmussenS_eq_of_planarChain (h : PlanarChain X Y) :
    rasmussenS X.1 X.2 = rasmussenS Y.1 Y.2 := by
  unfold rasmussenS
  rw [sMax_eq_of_planarChain h]

end Oriented

end KhovanovB
