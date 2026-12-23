import Canon.Lemmas.Khovanov.MoveCubes
import Canon.Lemmas.Khovanov.CubeGauge
import Canon.Lemmas.Khovanov.CubeFaceDegree
import Canon.Lemmas.Khovanov.MatchingFiltration
import Canon.Lemmas.Khovanov.MergeSplit
import Canon.Lemmas.Khovanov.MoveHomology
import Canon.Lemmas.Khovanov.CubeRelabel
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Diagram.MoveForms

/-!
# Khovanov homology under the first and second Reidemeister moves

For planar codes `D`, `D'` such that `D'` is `D` with a curl added (`Diagram.PD.AddsCurl`) or with
one strand pushed over another (`Diagram.PD.AddsBigon`), the enhanced states of `D'` are divided
into two families that cancel against each other and a family that corresponds to the enhanced
states of `D`; the cancellation gives an equivalence of the Khovanov homologies.

## Main definitions and results

* `KhovanovB.HasMatching D D' a b`: the enhanced states of `D'` cancel down to the enhanced states
  of `D`, moved by `a` in height and by `b` in degree;
  `KhovanovB.HasMatching.nonempty_homologyEquiv`: the resulting equivalence of the Khovanov
  homologies.
* `KhovanovB.hasMatching_of_addsCurl`, `KhovanovB.hasMatching_of_addsBigon`: the cancellations at a
  curl and at a bigon.
* `KhovanovB.nonempty_homologyEquiv_of_orientedCurl`,
  `KhovanovB.nonempty_homologyEquiv_of_orientedBigon`: Khovanov homology is invariant under the
  oriented first and second Reidemeister moves between planar codes.
-/

namespace KhovanovB

open Diagram Function CubeCommutes ReidemeisterII CubeFace

universe u

section Matching

variable {D D' : PD}

/-- The enhanced states of the code `D'` cancel down to the enhanced states of the code `D`:
they are divided into two families indexed by the same type, such that the matrix of the Khovanov
differential of `D'` from the first to the second family is diagonal with entries `1` or `-1`,
and a family indexed by the enhanced states of `D`, on which the cancellation of the first two
families leaves the matrix of the Khovanov differential of `D` up to signs of the enhanced
states; the enhanced state of `D'` that corresponds to an enhanced state of `D` has height larger
by `a` and degree larger by `b`. -/
def HasMatching (D D' : PD) (a b : ℤ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K)
    (e : K ⊕ K ⊕ EnhancedState D ≃ EnhancedState D') (ε : K → ℤˣ) (u : EnhancedState D → ℤˣ),
    (∀ k k', incidence D' (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then ((ε k : ℤˣ) : ℤ) else 0) ∧
    (∀ x y, incidence D' (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inr y))) -
      ∑ k, incidence D' (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inl k))) *
        (((ε k)⁻¹ : ℤˣ) : ℤ) * incidence D' (e (Sum.inl k)) (e (Sum.inr (Sum.inr y))) =
      (u x : ℤ) * (u y : ℤ) * incidence D x y) ∧
    ∀ x : EnhancedState D, (e (Sum.inr (Sum.inr x))).height = x.height + a ∧
      (e (Sum.inr (Sum.inr x))).qDegree = x.qDegree + b

/-- A cancellation of the enhanced states of a planar code gives an equivalence of the Khovanov
homologies, for orientations such that the larger code has `a` more negative and `2 * a - b`
more positive crossings. -/
theorem HasMatching.nonempty_homologyEquiv {a b : ℤ} (h : HasMatching D D' a b)
    (R : Type u) [CommRing R] (hD' : D'.IsPlanar) (o : D.Orientation) (o' : D'.Orientation)
    (hneg : ((Finset.univ.filter fun c => D'.sign o' c = -1).card : ℤ) =
      (Finset.univ.filter fun c => D.sign o c = -1).card + a)
    (hpos : ((Finset.univ.filter fun c => D'.sign o' c = 1).card : ℤ) =
      (Finset.univ.filter fun c => D.sign o c = 1).card + 2 * a - b) (i j : ℤ) :
    Nonempty (homology R D' o' i j ≃ₗ[R] homology R D o i j) := by
  obtain ⟨K, _, _, e, ε, u, hε, hB, hdeg⟩ := h
  exact ⟨homologyEquivOfMatching R hD' e ε hε u hB a b hdeg o o' hneg hpos i j⟩

/-- A cancellation of generators of the cube of circles of a planar code, in which the matrix on
the third family is the matrix of the cube of a second planar code up to signs of the states and
no generator of the third family is joined through a cancelled pair to another one, is a
cancellation of enhanced states. -/
theorem hasMatching_of_cube (hD : D.IsPlanar) (hD' : D'.IsPlanar) {K : Type} [Fintype K]
    [DecidableEq K] (e : K ⊕ K ⊕ Gen D.Circle ≃ Gen D'.Circle) (ε : K → ℤ)
    (hε1 : ∀ k, ε k * ε k = 1)
    (hε : ∀ k k', PlanarCube.incidence D' (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then ε k else 0)
    (η : D.State → ℤ) (hη : ∀ s, η s * η s = 1)
    (hW : ∀ x y, PlanarCube.incidence D' (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inr y))) =
      η x.1 * PlanarCube.incidence D x y * η y.1)
    (hcross : ∀ x y k,
      PlanarCube.incidence D' (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inl k))) *
        PlanarCube.incidence D' (e (Sum.inl k)) (e (Sum.inr (Sum.inr y))) = 0)
    (a b : ℤ)
    (hdeg : ∀ x, CubeDegree.height (e (Sum.inr (Sum.inr x))) = CubeDegree.height x + a ∧
      CubeDegree.qDegree (e (Sum.inr (Sum.inr x))) = CubeDegree.qDegree x + b) :
    HasMatching D D' a b := by
  refine ⟨K, inferInstance, inferInstance,
    ((Equiv.sumCongr (Equiv.refl K) (Equiv.sumCongr (Equiv.refl K)
      (EnhancedState.equivSigma D))).trans e).trans (EnhancedState.equivSigma D').symm,
    fun k => Units.mkOfMulEqOne (ε k) (ε k) (hε1 k),
    fun x => Units.mkOfMulEqOne (η x.state) (η x.state) (hη x.state), fun k k' => ?_,
    fun x y => ?_, fun x => ?_⟩
  · rw [incidence_eq_planarCube hD']
    exact hε k k'
  · rw [Finset.sum_eq_zero, sub_zero, incidence_eq_planarCube hD', incidence_eq_planarCube hD]
    · have h1 := hW (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y)
      simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply]
      rw [h1]
      show η x.state * _ * η y.state = η x.state * η y.state * _
      ring
    · intro k _
      rw [incidence_eq_planarCube hD', incidence_eq_planarCube hD', mul_right_comm]
      have := hcross (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) k
      simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl,
        Equiv.refl_apply, Equiv.apply_symm_apply] at this ⊢
      rw [this, zero_mul]
  · rw [height_eq_cube, height_eq_cube, qDegree_eq_cube, qDegree_eq_cube]
    exact hdeg _

end Matching

section Curl

variable {n n' : ℕ} {X X' : Type*} {Circ : (Fin n → Bool) → Type*}
  {Circ' : (Fin n' → Bool) → Type*} [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)]
  {circ : ∀ s, X → Circ s} {p q : Fin n → X}
  {circ' : ∀ s, X' → Circ' s} {p' q' : Fin n' → X'} {j : Fin n → Fin n'} {κ : Fin n'}
  {ext : Bool → (Fin n → Bool) → Fin n' → Bool} {φ : X → X'} {W : Set X'} {Z : X'} {b : Bool}

/-- The degrees of a generator of a cube with a curl that lies over a generator of the small
cube, in a state with the small circle, and labels the small circle by `ℓ`. -/
theorem CubeFace.IsCurl.degree_lift (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b)
    (hMS' : ∀ (s' : Fin n' → Bool) (c' : Fin n'), s' c' = false →
      MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c')) {ℓ : Bool}
    {w : Gen Circ} {x' : Gen Circ'} (hx : Lift circ circ' (ext b) φ W ℓ w x') :
    CubeDegree.height x' = CubeDegree.height w + (if b then 1 else 0) ∧
      CubeDegree.qDegree x' =
        CubeDegree.qDegree w + (if ℓ then -1 else 1) + (if b then 1 else 0) := by
  classical
  have hcard : ((Finset.univ.filter fun c' => (∀ c, j c ≠ c') ∧ ext b w.1 c' = true).card : ℤ) =
      if b then 1 else 0 := by
    cases b
    · rw [Finset.card_eq_zero.2]
      · rfl
      · refine Finset.filter_eq_empty_iff.2 fun c' _ hc' => ?_
        rcases hC.cases c' with rfl | ⟨c, rfl⟩
        · rw [hC.ext_κ] at hc'
          exact Bool.noConfusion hc'.2
        · exact hc'.1 c rfl
    · have : (Finset.univ.filter fun c' => (∀ c, j c ≠ c') ∧ ext true w.1 c' = true) = {κ} := by
        ext c'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, -⟩
          rcases hC.cases c' with rfl | ⟨c, rfl⟩
          · rfl
          · exact absurd rfl (h1 c)
        · rintro rfl
          exact ⟨fun c => hC.j_ne c, hC.ext_κ true w.1⟩
      rw [this, Finset.card_singleton]
      rfl
  refine ⟨by rw [hx.height (hC.faceO hMS'), hcard], ?_⟩
  rw [hx.qDegree (hC.faceO hMS'), hcard, if_pos hC.nonempty]

end Curl

section Moves

variable {D D' : PD}

/-- **Cancellation at a curl.**  If the planar code `D'` is the planar code `D` with a curl
added, then the enhanced states of `D'` cancel down to the enhanced states of `D`: those with
the loop of the curl labelled `x`, of the same height and of degree one less, if the curl is
positive, and those with the loop labelled `1`, of height one more and degree two more, if it is
negative. -/
theorem hasMatching_of_addsCurl {positive : Bool} (h : PD.AddsCurl positive D D')
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    HasMatching D D' (if positive then 0 else 1) (if positive then -1 else 2) := by
  classical
  obtain ⟨f, κ, ext, φ, W, Z, hC⟩ := h.exists_isCurl
  have hMS := isMergeSplit_of_isPlanar hD
  have hMS' := isMergeSplit_of_isPlanar hD'
  obtain ⟨η, hη, hgauge⟩ := CubeGauge.exists_gauge_face f hC.face.inj (ext (!positive))
    (fun s c v => hC.ext_update (!positive) s c v) (hC.ext_j (!positive))
  have hI' := CubeFace.isCubeIncidence_cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
    (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
  have hI := (CubeFace.isCubeIncidence_cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff).gauge η
  cases positive
  · obtain ⟨e, -, -, hWl, hdiag, hoff, hinc, hcross⟩ := hC.exists_matching_true hMS' hMS hI hI'
      CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm isUnital_mulCoeff_comulCoeff
      hgauge
    exact hasMatching_of_cube hD hD' e (fun k => CubeCommutes.edgeSign (ext false k.1) κ)
      (fun k => CubeRelabel.edgeSign_mul_self _ _)
      (fun k k' => by
        by_cases hk : k = k'
        · subst hk
          rw [if_pos rfl]
          exact hdiag k
        · rw [if_neg hk]
          exact hoff k k' hk)
      η hη hinc (fun x y k => by
        have h0 := hcross x k
        change PlanarCube.incidence D' _ _ = 0 at h0
        rw [h0, zero_mul]) 1 2
      (fun x => by
        obtain ⟨h1, h2⟩ := hC.degree_lift hMS' (hWl x)
        simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false] at h1 h2
        exact ⟨h1, by rw [h2]; ring⟩)
  · obtain ⟨e, -, -, hWl, hdiag, hoff, hinc, hcross⟩ := hC.exists_matching_false hMS' hMS hI hI'
      CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm isUnital_mulCoeff_comulCoeff
      hgauge
    exact hasMatching_of_cube hD hD' e (fun k => CubeCommutes.edgeSign (ext false k.1) κ)
      (fun k => CubeRelabel.edgeSign_mul_self _ _)
      (fun k k' => by
        by_cases hk : k = k'
        · subst hk
          rw [if_pos rfl]
          exact hdiag k
        · rw [if_neg hk]
          exact hoff k k' hk)
      η hη hinc (fun x y k => by
        have h0 := hcross k y
        change PlanarCube.incidence D' _ _ = 0 at h0
        rw [h0, mul_zero]) 0 (-1)
      (fun x => by
        obtain ⟨h1, h2⟩ := hC.degree_lift hMS' (hWl x)
        simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false] at h1 h2
        exact ⟨h1, by rw [h2]; ring⟩)

/-- **Cancellation at a bigon.**  If the planar code `D'` is the planar code `D` with one strand
pushed over another, then the enhanced states of `D'` cancel down to the enhanced states of `D`,
which are those that smooth the two new crossings so as to separate the strands, of height and
degree one more. -/
theorem hasMatching_of_addsBigon (h : PD.AddsBigon D D') (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    HasMatching D D' 1 1 := by
  classical
  obtain ⟨a, b, W, A, B, f, ext, φ, hB, hF, hFa, hFb, hcases⟩ := h.exists_isBigon_face hD'
  have hMS := isMergeSplit_of_isPlanar hD
  have hMS' := isMergeSplit_of_isPlanar hD'
  obtain ⟨η, hη, hgauge⟩ := CubeGauge.exists_gauge_face f hF.inj ext hF.ext_update hF.ext_apply
  have hI' := CubeFace.isCubeIncidence_cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
    (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
  have hI := (CubeFace.isCubeIncidence_cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff).gauge η
  obtain ⟨e, -, -, -, -, hWl, hdiag₀, hdiag₁, hoff, hinc, hcross₀, hcross₁⟩ :=
    exists_matching_of_isBigon hB hF hFa hFb hcases hMS hMS' hI hI'
      CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm isUnital_mulCoeff_comulCoeff
      hgauge
  have hb : ∀ c, f c ≠ b := by
    intro c hc
    have h1 := hF.ext_apply (fun _ => false) c
    rw [hc, hFb] at h1
    exact Bool.noConfusion h1
  refine hasMatching_of_cube hD hD' e
    (Sum.elim (fun T => CubeCommutes.edgeSign T.1.1 a)
      fun T => CubeCommutes.edgeSign (e (Sum.inl (Sum.inr T))).1 b)
    (fun k => by
      rcases k with T | T <;> exact CubeRelabel.edgeSign_mul_self _ _)
    (fun k k' => by
      by_cases hk : k = k'
      · subst hk
        rw [if_pos rfl]
        rcases k with T | T
        · exact hdiag₀ T
        · exact hdiag₁ T
      · rw [if_neg hk]
        exact hoff k k' hk)
    η hη hinc (fun x y k => by
      rcases k with T | T
      · have h0 := hcross₀ x T
        change PlanarCube.incidence D' _ _ = 0 at h0
        rw [h0, zero_mul]
      · have h0 := hcross₁ T y
        change PlanarCube.incidence D' _ _ = 0 at h0
        rw [h0, mul_zero]) 1 1 (fun x => ?_)
  have hcard : ((Finset.univ.filter fun c' => (∀ c, f c ≠ c') ∧ ext x.1 c' = true).card : ℤ) =
      1 := by
    have : (Finset.univ.filter fun c' => (∀ c, f c ≠ c') ∧ ext x.1 c' = true) = {b} := by
      ext c'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        rcases hcases c' with rfl | rfl | ⟨c, rfl⟩
        · rw [hFa] at h2
          exact Bool.noConfusion h2
        · rfl
        · exact absurd rfl (h1 c)
      · rintro rfl
        exact ⟨hb, hFb x.1⟩
    rw [this, Finset.card_singleton]
    rfl
  refine ⟨by rw [(hWl x).height hF, hcard], ?_⟩
  rw [(hWl x).qDegree hF, hcard, if_neg Set.not_nonempty_empty, add_zero]

end Moves

section Oriented

variable {X Y : Σ D : PD, D.Orientation}

/-- An oriented first move adds one crossing, which is positive when the loop is passed
counterclockwise with the first passage under or clockwise with the first passage over, and
negative otherwise. -/
theorem card_filter_sign_of_orientedCurl {ccw firstOver : Bool}
    (h : PD.IsOrientedMove (.inl (ccw, firstOver)) X Y) :
    (Finset.univ.filter fun c => Y.1.sign Y.2 c = 1).card =
        (Finset.univ.filter fun c => X.1.sign X.2 c = 1).card +
          (if (ccw != firstOver) = true then 1 else 0) ∧
      (Finset.univ.filter fun c => Y.1.sign Y.2 c = -1).card =
        (Finset.univ.filter fun c => X.1.sign X.2 c = -1).card +
          (if (ccw != firstOver) = true then 0 else 1) := by
  obtain ⟨d, hd, hout, hover, he⟩ := h
  have hs := Y.1.sign_of_edge_eq_rot Y.2 d hd
  rw [Y.1.isOver_of_curl_form Y.2 d hout hover] at hs
  refine ⟨?_, ?_⟩
  · rw [he.card_filter_sign 1, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.filter_singleton, hs]
    cases ccw <;> cases firstOver <;> rfl
  · rw [he.card_filter_sign (-1), List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.filter_singleton, hs]
    cases ccw <;> cases firstOver <;> rfl

/-- An oriented second move adds one positive and one negative crossing. -/
theorem card_filter_sign_of_orientedBigon {parallel firstPositive : Bool}
    (h : PD.IsOrientedMove (.inr (.inl (parallel, firstPositive))) X Y) :
    (Finset.univ.filter fun c => Y.1.sign Y.2 c = 1).card =
        (Finset.univ.filter fun c => X.1.sign X.2 c = 1).card + 1 ∧
      (Finset.univ.filter fun c => Y.1.sign Y.2 c = -1).card =
        (Finset.univ.filter fun c => X.1.sign X.2 c = -1).card + 1 := by
  obtain ⟨a, b, hab, e1, e2, oa, ob, -, -, he⟩ := h.addsOrientedBigon
  have hover : Y.1.isOver a ≠ Y.1.isOver b := by
    rw [oa, ob]
    exact Bool.noConfusion
  have hs := Y.1.sign_add_sign_of_bigon Y.2 a b e1 e2 hover
  have key : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      (([a.1, b.1] : List Y.1.Crossing).toFinset.filter fun c' => Y.1.sign Y.2 c' = ε).card =
        1 := by
    intro ε hε
    rw [List.toFinset_cons, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.filter_insert, Finset.filter_singleton]
    rcases Y.1.sign_eq_one_or Y.2 a.1 with ha | ha <;>
      rcases Y.1.sign_eq_one_or Y.2 b.1 with hb | hb <;>
      rcases hε with rfl | rfl <;> rw [ha, hb] at hs <;> simp [ha, hb] at hs ⊢
  exact ⟨by rw [he.card_filter_sign 1, key 1 (Or.inl rfl)],
    by rw [he.card_filter_sign (-1), key (-1) (Or.inr rfl)]⟩

/-- **Invariance of Khovanov homology under the first Reidemeister move.**  If the oriented
planar code `Y` is the oriented planar code `X` with a curl added, of any of the four oriented
forms, then the Khovanov homologies of `Y` and of `X` are linearly equivalent in every
bidegree. -/
theorem nonempty_homologyEquiv_of_orientedCurl (R : Type u) [CommRing R] {ccw firstOver : Bool}
    (h : PD.IsOrientedMove (.inl (ccw, firstOver)) X Y) (hX : X.1.IsPlanar) (hY : Y.1.IsPlanar)
    (i j : ℤ) : Nonempty (homology R Y.1 Y.2 i j ≃ₗ[R] homology R X.1 X.2 i j) := by
  obtain ⟨hp, hn⟩ := card_filter_sign_of_orientedCurl h
  refine (hasMatching_of_addsCurl h.addsCurl hX hY).nonempty_homologyEquiv R hY X.2 Y.2 ?_ ?_ i j
  · rw [hn]
    cases (ccw != firstOver) <;> simp
  · rw [hp]
    cases (ccw != firstOver) <;> simp

/-- **Invariance of Khovanov homology under the second Reidemeister move.**  If the oriented
planar code `Y` is the oriented planar code `X` with one strand pushed over another, in any of
the four oriented forms, then the Khovanov homologies of `Y` and of `X` are linearly equivalent
in every bidegree. -/
theorem nonempty_homologyEquiv_of_orientedBigon (R : Type u) [CommRing R]
    {parallel firstPositive : Bool}
    (h : PD.IsOrientedMove (.inr (.inl (parallel, firstPositive))) X Y) (hX : X.1.IsPlanar)
    (hY : Y.1.IsPlanar) (i j : ℤ) :
    Nonempty (homology R Y.1 Y.2 i j ≃ₗ[R] homology R X.1 X.2 i j) := by
  obtain ⟨hp, hn⟩ := card_filter_sign_of_orientedBigon h
  refine (hasMatching_of_addsBigon h.addsBigon hX hY).nonempty_homologyEquiv R hY X.2 Y.2 ?_ ?_
    i j
  · rw [hn]
    push_cast
    ring
  · rw [hp]
    push_cast
    ring

end Oriented

end KhovanovB
