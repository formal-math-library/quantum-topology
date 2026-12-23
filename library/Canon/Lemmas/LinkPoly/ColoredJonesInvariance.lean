/-
The coloured Jones polynomials of a diagram of a knot depend only on the knot.
-/
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Braid.ClosureDiagram.Stabilise
import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.LinkPoly.CableBracket
import Canon.Lemmas.LinkPoly.CableCurlMove
import Canon.Lemmas.LinkPoly.CableInvariance
import Canon.Lemmas.LinkPoly.CableKnot
import Canon.Lemmas.LinkPoly.MultiBracket
import Canon.Lemmas.WRT.KnotSurgery
import Canon.LinkPoly.ColoredJones

/-!
# The coloured Jones polynomials are invariants of knots

The coloured Jones polynomial `LinkPoly.coloredJones` is computed from an oriented diagram.  Two
diagrams of isotopic knots of the 3-sphere give the same polynomial, for every colour.

The brackets of the cables of a knot diagram depend only on the knot and the writhe
(`LinkPoly.bracketAt_cable_eq_of_isDiagramOfSphere`), and a curl changes the bracket cabled by a
Chebyshev polynomial by the twist factor (`LinkPoly.multiBracketAt_chebyshevS_of_addsCurl`), which
the writhe term of the coloured Jones polynomial cancels.  By Alexander's theorem the knot is the
closed braid of a word; stabilising the word adds curls of either sign to its closure diagram, so
the knot has closure diagrams of every writhe, all with the same coloured Jones polynomials, and
every diagram of the knot is compared with the one of its writhe.

## Main results

* `LinkPoly.multiBracket_kinkCode_mul_kinkCode`: the brackets cabled by `S_N` of the two
  one-crossing diagrams of the unknot multiply to the square of the value of the circle.
* `LinkPoly.coloredJones_eq_of_isOrientedMove_curl`: the coloured Jones polynomials do not change
  when a curl is added to a planar diagram of a knot.
* `Braid.IsClosedBraid.exists_isClosedBraid_writhe_add`: a closed braid that is a knot has closure
  diagrams of every writhe, joined by first Reidemeister moves.
* `LinkPoly.coloredJones_eq_closureDiagram`: a diagram of a knot has the coloured Jones
  polynomials of the closure diagram of a braid word whose closed braid is the knot.
* `LinkPoly.coloredJones_eq_of_isDiagramOfSphere`: two diagrams of isotopic knots of the 3-sphere
  have the same coloured Jones polynomials.
-/

open scoped Manifold ContDiff

open Diagram Polynomial LaurentPolynomial

namespace Braid

/-- **A diagram of the unknot with two opposite curls.**  The closure diagrams of the empty
word on one strand, of the word `σ₁` on two strands and of the word `σ₁ σ₂⁻¹` on three strands
are planar diagrams of the unknot of the 3-sphere; the second is the first with a positive curl
added, the third is the second with a negative curl added, and the third has writhe `0`. -/
theorem exists_unknot_two_curls :
    ∃ (w₁ : List (Fin (1 + 1 - 1) × Bool)) (w₂ : List (Fin (1 + 1 + 1 - 1) × Bool)),
      PD.AddsCurl true (closureDiagram ([] : List (Fin (1 - 1) × Bool))) (closureDiagram w₁) ∧
        PD.AddsCurl false (closureDiagram w₁) (closureDiagram w₂) ∧
        (closureDiagram ([] : List (Fin (1 - 1) × Bool))).IsDiagramOfSphere (closureOrientation [])
          Knot.unknot.toSphere ∧
        (closureDiagram w₁).IsDiagramOfSphere (closureOrientation w₁) Knot.unknot.toSphere ∧
        (closureDiagram w₂).IsDiagramOfSphere (closureOrientation w₂) Knot.unknot.toSphere ∧
        (closureDiagram w₂).writhe (closureOrientation w₂) = 0 := by
  have hL₀ := ClosedBraid.isClosedBraid_nil_unknot
  obtain ⟨L₁, hL₁, hiso₁⟩ := hL₀.exists_isotopic_stabilised ⟨0, by omega⟩ rfl true
  obtain ⟨L₂, hL₂, hiso₂⟩ := hL₁.exists_isotopic_stabilised ⟨1, by omega⟩ rfl false
  have hm₁ := Stabilise.isOrientedMove ([] : List (Fin (1 - 1) × Bool)) ⟨0, by omega⟩ true rfl
  have hm₂ := Stabilise.isOrientedMove
    (succWord ([] : List (Fin (1 - 1) × Bool)) ++ [(⟨0, by omega⟩, true)]) ⟨1, by omega⟩ false rfl
  refine ⟨_, _, Stabilise.addsCurl _ _ _ rfl, Stabilise.addsCurl _ _ _ rfl,
    hL₀.isDiagramOf.toSphere, hL₁.isDiagramOf.toSphere.of_isotopic hiso₁.symm.toSphere,
    hL₂.isDiagramOf.toSphere.of_isotopic (hiso₂.symm.trans hiso₁.symm).toSphere, ?_⟩
  have h0 : (closureDiagram ([] : List (Fin (1 - 1) × Bool))).writhe (closureOrientation []) = 0 :=
    LinkPoly.writhe_of_numCrossings_eq_zero _ _ rfl
  rw [PD.IsOrientedMove.writhe_curl hm₂, PD.IsOrientedMove.writhe_curl hm₁]
  dsimp only
  rw [h0]
  simp

/-- **Closure diagrams of a knot with every writhe.**  Let `F` be a function on oriented codes
that takes the same value on the two sides of every oriented first Reidemeister move between
planar codes with one component, and let the knot `L₀` be the closed braid of the word `w₀`.  For
every sign `b` and every `m` there is a braid word `w` whose closed braid is isotopic to `L₀`,
whose closure diagram has the writhe of the closure diagram of `w₀` plus `m` if `b` is true and
minus `m` otherwise, and on whose closure diagram `F` takes the same value as on the closure
diagram of `w₀`: the word `w₀` stabilised `m` times with the sign `b`. -/
theorem IsClosedBraid.exists_isClosedBraid_writhe_add {α : Type*}
    (F : (Σ D : PD, D.Orientation) → α)
    (hF : ∀ (X Y : Σ D : PD, D.Orientation) (τ : Bool × Bool), X.1.IsPlanar → Y.1.IsPlanar →
      Fintype.card X.1.Component = 1 → Fintype.card Y.1.Component = 1 →
      PD.IsOrientedMove (.inl τ) X Y → F X = F Y)
    {n₀ : ℕ} {w₀ : List (Fin (n₀ - 1) × Bool)}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₀ : IsClosedBraid w₀ L₀) (b : Bool) (m : ℕ) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool))
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      IsClosedBraid w L ∧ L.IsotopicB L₀ ∧
        (closureDiagram w).writhe (closureOrientation w) =
          (closureDiagram w₀).writhe (closureOrientation w₀) +
            (if b then (m : ℤ) else -(m : ℤ)) ∧
        F ⟨closureDiagram w, closureOrientation w⟩ =
          F ⟨closureDiagram w₀, closureOrientation w₀⟩ := by
  induction m with
  | zero => exact ⟨n₀, w₀, L₀, h₀, Knot.Link.IsotopicB.refl _, by simp, rfl⟩
  | succ m ih =>
    obtain ⟨n, w, L, hL, hiso, hw, hFw⟩ := ih
    have hn : 0 < n := by
      obtain ⟨f, -⟩ := hL
      exact (f 0).pos
    have hi : (⟨n - 1, by omega⟩ : Fin (n + 1 - 1)).val + 1 = n := by
      show n - 1 + 1 = n
      omega
    obtain ⟨L', hL', hiso'⟩ := hL.exists_isotopic_stabilised ⟨n - 1, by omega⟩ hi b
    have hmove := Stabilise.isOrientedMove w ⟨n - 1, by omega⟩ b hi
    refine ⟨n + 1, succWord w ++ [(⟨n - 1, by omega⟩, b)], L', hL', hiso'.symm.trans hiso, ?_, ?_⟩
    · rw [PD.IsOrientedMove.writhe_curl hmove]
      dsimp only
      rw [hw]
      cases b
      · simp
        ring
      · simp
        ring
    · rw [← hFw]
      exact (hF _ _ _ (isPlanar_closureDiagram w) (isPlanar_closureDiagram _)
        (PD.IsDiagramOfSphere.card_component hL.isDiagramOf.toSphere)
        (PD.IsDiagramOfSphere.card_component hL'.isDiagramOf.toSphere) hmove).symm

end Braid

namespace LinkPoly

/-- Two diagrams of isotopic knots of the 3-sphere with the same writhe have the same
multi-bracket, for every colour. -/
theorem multiBracket_eq_of_isDiagramOfSphere
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    (hP : P.IsDiagramOfSphere o K) (hP' : P'.IsDiagramOfSphere o' K') (hK : K.IsotopicB K')
    (hw : P.writhe o = P'.writhe o') (p : ℤ[T;T⁻¹][X]) :
    multiBracket P (fun _ => p) = multiBracket P' (fun _ => p) := by
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hP.card_component
  obtain ⟨u'⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hP'.card_component
  unfold multiBracket
  rw [multiBracketAt_of_unique, multiBracketAt_of_unique]
  simp only [bracketAt_cable_eq_of_isDiagramOfSphere _ hP hP' hK hw]

/-- **The product formula for the two one-crossing diagrams.**  The brackets cabled by `S_N` of
the diagrams of the unknot with one positive and with one negative crossing have the product
`S_N(δ) ^ 2`, the square of the value of the circle: the circle with a positive and a negative
curl is a diagram of the unknot with writhe `0`, like the circle. -/
theorem multiBracket_kinkCode_mul_kinkCode (N : ℕ) :
    multiBracket (Example.kinkCode true) (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) *
        multiBracket (Example.kinkCode false) (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue ^ 2 := by
  obtain ⟨w₁, w₂, hc₁, hc₂, hD₀, -, hD₂, hwr⟩ := Braid.exists_unknot_two_curls
  have hn₀ : (Braid.closureDiagram ([] : List (Fin (1 - 1) × Bool))).numComponentsB = 1 := by
    rw [← PD.card_component, hD₀.card_component]
  have e₀ := multiBracket_eq_eval_of_numCrossings_eq_zero
    (Braid.closureDiagram ([] : List (Fin (1 - 1) × Bool))) rfl hn₀
    (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ))
  have e₂ := multiBracket_eq_of_isDiagramOfSphere hD₂ hD₀ (Knot.Link.IsotopicB.refl _)
    (hwr.trans (writhe_of_numCrossings_eq_zero _ _ rfl).symm) (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ))
  exact multiBracket_chebyshevS_kinkCode_mul hn₀ rfl (Braid.isPlanar_closureDiagram _) hc₁ hc₂ N
    (e₂.trans e₀)

/-- **The coloured Jones polynomials and the first Reidemeister move.**  The coloured Jones
polynomial takes the same value on the two sides of an oriented first Reidemeister move that
adds a curl to a planar code with one component: the twist factor of the curl is cancelled by
the change of the writhe. -/
theorem coloredJones_eq_of_isOrientedMove_curl {X Y : Σ D : PD, D.Orientation}
    {τ : Bool × Bool} (hX : X.1.IsPlanar) (hc : Fintype.card X.1.Component = 1)
    (hc' : Fintype.card Y.1.Component = 1) (h : PD.IsOrientedMove (.inl τ) X Y) (n : ℕ) :
    coloredJones X.1 X.2 (n + 1) = coloredJones Y.1 Y.2 (n + 1) := by
  obtain ⟨ccw, firstOver⟩ := τ
  have h1 : X.1.numComponentsB = 1 := by rw [← PD.card_component, hc]
  have hcurl := multiBracketAt_chebyshevS_of_addsCurl (isUnit_T (R := ℤ) 1).unit hX h1
    (PD.IsOrientedMove.addsCurl h) n (multiBracket_kinkCode_mul_kinkCode n)
  have hμ : WRT.twistFactor (isUnit_T (R := ℤ) 1).unit n =
      (-1) ^ n * (isUnit_T (R := ℤ) 1).unit ^ (n * (n + 2)) := rfl
  rw [← hμ] at hcurl
  unfold coloredJones
  rw [WRT.coloredJonesAt_succ, WRT.coloredJonesAt_succ, hc, hc', hcurl,
    PD.IsOrientedMove.writhe_curl h]
  have hz : WRT.twistFactor (isUnit_T (R := ℤ) 1).unit n ^ (-X.1.writhe X.2) =
      WRT.twistFactor (isUnit_T (R := ℤ) 1).unit n ^
          (-(X.1.writhe X.2 + if (ccw != firstOver) = true then 1 else -1)) *
        WRT.twistFactor (isUnit_T (R := ℤ) 1).unit n ^
          (if (ccw != firstOver) = true then (1 : ℤ) else -1) := by
    rw [← zpow_add]
    congr 1
    ring
  rw [hz, Units.val_mul]
  ring

/-- **The coloured Jones polynomials of a knot from a closed braid.**  If a knot of the 3-sphere
is isotopic to the closed braid of the word `w₀`, every diagram of the knot has the coloured
Jones polynomials of the closure diagram of `w₀`. -/
theorem coloredJones_eq_closureDiagram {n₀ : ℕ} {w₀ : List (Fin (n₀ - 1) × Bool)}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₀ : Braid.IsClosedBraid w₀ L₀)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB L₀.toSphere) {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K)
    (n : ℕ) :
    coloredJones P o (n + 1) =
      coloredJones (Braid.closureDiagram w₀) (Braid.closureOrientation w₀) (n + 1) := by
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = P.writhe o -
      (Braid.closureDiagram w₀).writhe (Braid.closureOrientation w₀) := ⟨_, rfl⟩
  obtain ⟨n₁, v, L, hL, hiso, hwr, hFv⟩ := h₀.exists_isClosedBraid_writhe_add
    (fun X : Σ D : PD, D.Orientation => coloredJones X.1 X.2 (n + 1))
    (fun X Y τ hX _ hc hc' h => coloredJones_eq_of_isOrientedMove_curl hX hc hc' h n)
    (decide (0 ≤ d)) d.natAbs
  have hU : (Braid.closureDiagram v).IsDiagramOfSphere (Braid.closureOrientation v)
      L₀.toSphere := hL.isDiagramOf.toSphere.of_isotopic hiso.toSphere
  have hw : P.writhe o = (Braid.closureDiagram v).writhe (Braid.closureOrientation v) := by
    rw [hwr]
    by_cases h0 : 0 ≤ d
    · simp only [h0, decide_true, if_true]
      rw [Int.natAbs_of_nonneg h0, hd]
      ring
    · simp only [h0, decide_false, Bool.false_eq_true, if_false]
      rw [Int.ofNat_natAbs_of_nonpos (not_le.1 h0).le, neg_neg, hd]
      ring
  have hm := multiBracket_eq_of_isDiagramOfSphere hP hU hK hw (Chebyshev.S ℤ[T;T⁻¹] (n : ℤ))
  have h1 : coloredJones P o (n + 1) =
      coloredJones (Braid.closureDiagram v) (Braid.closureOrientation v) (n + 1) := by
    unfold coloredJones
    unfold multiBracket at hm
    rw [WRT.coloredJonesAt_succ, WRT.coloredJonesAt_succ, hP.card_component, hU.card_component,
      hw, hm]
  rw [h1]
  exact hFv

/-- **The coloured Jones polynomials are invariants of knots.**  Two diagrams of isotopic knots
of the 3-sphere have the same coloured Jones polynomial, for every colour: the polynomial does
not depend on the diagram chosen for the knot. -/
theorem coloredJones_eq_of_isDiagramOfSphere
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB K') {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    (hP : P.IsDiagramOfSphere o K) (hP' : P'.IsDiagramOfSphere o' K') (n : ℕ) :
    coloredJones P o n = coloredJones P' o' n := by
  cases n with
  | zero =>
    -- the colour `0` gives `0` on every code with a component
    have key : ∀ (D : PD) (u : D.Orientation), Fintype.card D.Component = 1 →
        coloredJones D u 0 = 0 := by
      intro D u hD
      obtain ⟨i⟩ := Fintype.card_pos_iff.1 (hD ▸ Nat.one_pos)
      have hS : Chebyshev.S ℤ[T;T⁻¹] (((0 : ℕ) : ℤ) - 1) = 0 := by
        rw [Nat.cast_zero, zero_sub, Chebyshev.S_neg_one]
      have hempty : (Fintype.piFinset fun _ : D.Component =>
          (Chebyshev.S ℤ[T;T⁻¹] (((0 : ℕ) : ℤ) - 1)).support) = ∅ := by
        rw [hS]
        ext m
        simp only [Fintype.mem_piFinset, Polynomial.support_zero, Finset.notMem_empty, iff_false,
          not_forall]
        exact ⟨i, fun h => h⟩
      show _ * _ * (∑ m ∈ Fintype.piFinset fun _ : D.Component =>
          (Chebyshev.S ℤ[T;T⁻¹] (((0 : ℕ) : ℤ) - 1)).support, _) = 0
      rw [hempty, Finset.sum_empty, mul_zero]
    rw [key P o hP.card_component, key P' o' hP'.card_component]
  | succ n =>
    obtain ⟨k, hk⟩ := K.exists_isotopic_toSphere
    obtain ⟨k₁, h01, hbr⟩ := k.exists_isotopic_braided
    obtain ⟨n₀, β, w₀, L₀, -, h₀, hiso₀⟩ := Braid.IsBraided.exists_isClosure (K := k₁) hbr
    have hK₀ : K.IsotopicB L₀.toSphere := hk.trans (h01.trans hiso₀.symm).toSphere
    rw [coloredJones_eq_closureDiagram h₀ hK₀ hP n,
      coloredJones_eq_closureDiagram h₀ (hK.symm.trans hK₀) hP' n]

end LinkPoly
