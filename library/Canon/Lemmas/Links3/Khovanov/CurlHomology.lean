/-
The chain map of a first Reidemeister move in homology.
-/
import Canon.Lemmas.Diagram.BigonSmoothings
import Canon.Lemmas.Khovanov.MoveCubes
import Canon.Lemmas.Khovanov.Thin.ResolveVanishing
import Canon.Lemmas.KhovanovR3.TriangleChains
import Canon.Lemmas.Links3.Khovanov.BracketRetract
import Canon.Published3.Khovanov.CurlMap

/-!
# The chain map of a first Reidemeister move in homology

At a positive curl the loop is a circle of its own in the states with the `0`-smoothing.  The chains
over the `1`-smoothing and those with the label `1` on the loop cancel, and what remains is a copy
of the complex of the diagram without the curl.

## Main results

* `Published3.Khovanov.differential_curlMap`: the chain map of a positive curl commutes with the
  differentials.
* `Published3.Khovanov.isRetract_curlMap`: the chain map of a positive curl is the inclusion of a
  deformation retract.
-/

namespace Published3.Khovanov

open Diagram KhovanovB KhovanovR3 ReidemeisterII

variable {D : PD} {d : D.Dart}

section Circle

variable (hd : D.edge d = D.rot d) (hu : D.isOver d = false)

include hd hu

/-- One of the two arcs at a positive curl is the loop and the other one is not. -/
theorem edgeOf_curl : (D.edgeOf (d.1, 0) ∈ ({D.edgeOf d} : Set D.Edge) ∧
      D.edgeOf (d.1, 2) ∉ ({D.edgeOf d} : Set D.Edge)) ∨
    (D.edgeOf (d.1, 2) ∈ ({D.edgeOf d} : Set D.Edge) ∧
      D.edgeOf (d.1, 0) ∉ ({D.edgeOf d} : Set D.Edge)) := by
  obtain ⟨ext, φ, Z, hC⟩ := PD.exists_isCurl_of_erasesVia hd
    (D.erasesVia_resolve_of_curl hd (β := true) hu)
  rcases hC.pq_κ with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact Or.inl ⟨h, hC.Z_notMem⟩
  · exact Or.inr ⟨h, hC.Z_notMem⟩

/-- In the states with the `0`-smoothing at a positive curl the loop is a circle of its own. -/
theorem circleOf_curl {s : D.State} (hs : s d.1 = false) : ∀ w ∈ ({D.edgeOf d} : Set D.Edge),
    ∀ y, D.circleOf s w = D.circleOf s y ↔ y ∈ ({D.edgeOf d} : Set D.Edge) := by
  obtain ⟨ext, φ, Z, hC⟩ := PD.exists_isCurl_of_erasesVia hd
    (D.erasesVia_resolve_of_curl hd (β := true) hu)
  rw [hu] at hC
  have h : s = ext false fun c => s (PD.skip d.1 c) := by
    funext c
    rcases hC.cases c with rfl | ⟨c, rfl⟩
    · rw [hC.ext_κ, hs]
    · rw [hC.ext_j]
  rw [h]
  exact hC.small _

/-- The `1`-smoothing at a positive curl joins the loop to the rest of its strand. -/
theorem absorbs_curl {s : D.State} (hs : s d.1 = false) :
    Absorbs (D.circleOf s) (D.circleOf (Function.update s d.1 true)) {D.edgeOf d} :=
  absorbs_of_merge (isMergeSplit_of_isPlanar D.isPlanar s d.1 hs) (circleOf_curl hd hu hs)
    (edgeOf_curl hd hu)

/-- Smoothing a positive curl by `0` instead of `1`, with a label on the loop, in terms of the cube
of circles. -/
theorem isSplitOff_curl_iff {T S : EnhancedState D} :
    IsSplitOff D d.1 d false T S ↔ T.state d.1 = true ∧
      S.state = Function.update T.state d.1 false ∧ SmallLift D.circleOf {D.edgeOf d} false
        (EnhancedState.equivSigma D T) (EnhancedState.equivSigma D S) :=
  isSplitOff_iff_smallLift (W := {D.edgeOf d}) rfl (edgeOf_curl hd hu)
    (circleOf_curl hd hu (Function.update_self _ _ _))

/-- An enhanced state with the `1`-smoothing at a positive curl gives exactly one with the
`0`-smoothing and the label `1` on the loop. -/
theorem exists_isSplitOff_curl {T : EnhancedState D} (hT : T.state d.1 = true) :
    ∃ S, ∀ S', IsSplitOff D d.1 d false T S' ↔ S' = S := by
  have hA := absorbs_curl hd hu (s := Function.update T.state d.1 false)
    (Function.update_self _ _ _)
  rw [Function.update_idem, ← hT, Function.update_eq_self] at hA
  obtain ⟨F, hF, hL⟩ :=
    exists_smallLift D.circleOf_surjective (EnhancedState.equivSigma D T) hA false
  obtain ⟨S, rfl⟩ := (EnhancedState.equivSigma D).surjective F
  refine ⟨S, fun S' => (isSplitOff_curl_iff hd hu).trans ⟨fun h => ?_, ?_⟩⟩
  · exact (EnhancedState.equivSigma D).injective
      (h.2.2.unique_fine D.circleOf_surjective hL (h.2.1.trans hF.symm))
  · rintro rfl
    exact ⟨hT, hF, hL⟩

/-- Every enhanced state with the `0`-smoothing at a positive curl and the label `1` on the loop
comes from one with the `1`-smoothing. -/
theorem exists_isSplitOff_curl' {S : EnhancedState D} (hS : S.state d.1 = false)
    (hl : S.label (D.dartCircle S.state d) = false) : ∃ T, IsSplitOff D d.1 d false T S := by
  obtain ⟨C, hC, hL⟩ := exists_coarse D.circleOf_surjective (EnhancedState.equivSigma D S)
    (absorbs_curl hd hu hS)
  obtain ⟨T, rfl⟩ := (EnhancedState.equivSigma D).surjective C
  have hT : T.state = Function.update S.state d.1 true := hC
  refine ⟨T, (isSplitOff_curl_iff hd hu).2 ⟨by rw [hT, Function.update_self], ?_, ?_, hL⟩⟩
  · rw [hT, Function.update_idem, ← hS, Function.update_eq_self]
  · rintro _ rfl
    exact hl

/-- The incidence numbers at a positive curl of an enhanced state with the label `1` on the loop. -/
theorem incidence_curl {T S T' : EnhancedState D} (h : IsSplitOff D d.1 d false T S)
    (hT' : T'.state d.1 = true) :
    incidence D S T' = if T' = T then edgeSign S.state d.1 else 0 := by
  obtain ⟨hT, hS, hL⟩ := (isSplitOff_curl_iff hd hu).1 h
  have hS' : S.state d.1 = false := by rw [hS, Function.update_self]
  have hI := CubeFace.isCubeIncidence_cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
  have hst : T.state = Function.update S.state d.1 true := by
    rw [hS, Function.update_idem, ← hT, Function.update_eq_self]
  rw [incidence_eq_planarCube D.isPlanar]
  split_ifs with hTT
  · subst hTT
    exact inc_merge_of_smallLift hI isUnital_mulCoeff_comulCoeff (W := {D.edgeOf d}) hS' hst
      (isMergeSplit_of_isPlanar D.isPlanar _ _ hS') (circleOf_curl hd hu hS') (edgeOf_curl hd hu) hL
  · by_cases hst' : T'.state = Function.update S.state d.1 true
    · refine inc_merge_eq_zero hI isUnital_mulCoeff_comulCoeff (W := {D.edgeOf d}) hS' hst'
        (isMergeSplit_of_isPlanar D.isPlanar _ _ hS') (circleOf_curl hd hu hS') (edgeOf_curl hd hu)
        hL.1 fun hL' => hTT ((EnhancedState.equivSigma D).injective ?_)
      have hA := absorbs_curl hd hu hS'
      rw [← hst'] at hA
      exact hL'.unique_coarse D.circleOf_surjective hA hL (hst'.trans hst.symm)
    · by_contra h0
      obtain ⟨c, hc, hc'⟩ := hI.support _ _ h0
      have h1 := congrFun hc' d.1
      by_cases hcd : d.1 = c
      · subst hcd
        exact hst' hc'
      · rw [Function.update_of_ne hcd] at h1
        exact Bool.false_ne_true (hS'.symm.trans (h1.symm.trans hT'))

/-- Away from a positive curl the differential keeps the label of the loop. -/
theorem label_curl {S S' : EnhancedState D} (hS : S.state d.1 = false) (hS' : S'.state d.1 = false)
    (h : incidence D S S' ≠ 0) :
    S'.label (D.dartCircle S'.state d) = S.label (D.dartCircle S.state d) := by
  rw [incidence_eq_planarCube D.isPlanar] at h
  have hI := CubeFace.isCubeIncidence_cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
  obtain ⟨c, hc, hc'⟩ := hI.support _ _ h
  have hcd : c ≠ d.1 := by
    rintro rfl
    have h1 := congrFun hc' d.1
    rw [Function.update_self] at h1
    exact Bool.false_ne_true (hS'.symm.trans h1)
  have hne : ∀ i, D.circleOf S.state (D.edgeOf d) ≠ D.circleOf S.state (D.edgeOf (c, i)) := by
    intro i hi
    have h1 : D.edgeOf (c, i) = D.edgeOf d := (circleOf_curl hd hu hS _ rfl _).1 hi
    rcases (edgeOf_eq_edgeOf_iff _ _).1 h1.symm with h2 | h2
    · exact hcd (congrArg Prod.fst h2)
    · rw [hd] at h2
      exact hcd (congrArg Prod.fst h2)
  by_contra hl
  exact h (hI.of_not_agree _ _ c hc hc' fun hA => hl (hA (D.edgeOf d) (hne 0) (hne 2)))

end Circle

section Chains

variable (R : Type*) [CommRing R]

/-- The differential of a basis vector. -/
theorem differential_single (x y : EnhancedState D) :
    differential R D (Pi.single x 1) y = (incidence D x y : R) := by
  rw [differential_apply, Finset.sum_eq_single x (fun z _ hz => by
    rw [Pi.single_eq_of_ne hz, zero_mul]) (fun h => absurd (Finset.mem_univ x) h),
    Pi.single_eq_same, one_mul]

omit [CommRing R] in
/-- The sign of an edge is `1` or `-1`. -/
theorem edgeSign_mul_self (s : D.State) (c : D.Crossing) : edgeSign s c * edgeSign s c = 1 :=
  CubeRelabel.edgeSign_mul_self s c

omit [CommRing R] in
/-- The sign of an edge is that of its crossing and of the other crossings. -/
theorem edgeSign_isSplitOff {c : D.Crossing} {w : D.Dart} {ℓ : Bool} {T S : EnhancedState D}
    (h : IsSplitOff D c w ℓ T S) : edgeSign T.state c = edgeSign S.state c := by
  have hT : T.state = Function.update S.state c true := by
    rw [h.2.1, Function.update_idem, ← h.1, Function.update_eq_self]
  rw [hT]
  exact (CubeCommutes.edgeSign_update S.state c c (by rw [h.2.1, Function.update_self])).trans
    (if_neg (lt_irrefl c))

/-- Multiplication of the coefficient of every enhanced state by the sign of the edge at the
crossing `c`. -/
def edgeSignMap (D : PD) (c : D.Crossing) : Module.End R (EnhancedState D → R) :=
  LinearMap.pi fun S => (edgeSign S.state c : R) • LinearMap.proj S

/-- The signs cancel when they are taken twice. -/
theorem edgeSignMap_edgeSignMap (c : D.Crossing) (f : EnhancedState D → R) :
    edgeSignMap R D c (edgeSignMap R D c f) = f := by
  funext S
  show (edgeSign S.state c : R) * ((edgeSign S.state c : R) * f S) = f S
  rw [← mul_assoc, ← Int.cast_mul, edgeSign_mul_self, Int.cast_one, one_mul]

/-- Multiplication by `x` at an arc does not change the signs. -/
theorem basepointMap_edgeSignMap (c : D.Crossing) (a : D.Edge) (f : EnhancedState D → R) :
    basepointMap R D a (edgeSignMap R D c f) = edgeSignMap R D c (basepointMap R D a f) := by
  funext S
  show _ = (edgeSign S.state c : R) * basepointMap R D a f S
  rw [basepointMap_apply, basepointMap_apply, mul_ite, mul_zero]
  rfl

/-- Labelling a circle that a crossing splits off by `1`, and then multiplying the label by `x`, is
labelling it by `x`. -/
theorem basepointMap_splitOff (c : D.Crossing) (w : D.Dart) (f : EnhancedState D → R) :
    basepointMap R D (D.edgeOf w) (splitOff R D c w false f) = splitOff R D c w true f := by
  funext S
  have h : ∀ ℓ (S : EnhancedState D), splitOff R D c w ℓ f S =
    ∑ T, f T * if IsSplitOff D c w ℓ T S then 1 else 0 := fun _ _ => rfl
  rw [basepointMap_apply, h, h]
  by_cases hl : S.label (D.circleOf S.state (D.edgeOf w)) = true
  · rw [if_pos hl]
    refine Finset.sum_congr rfl fun T _ => congrArg (f T * ·) (if_congr ?_ rfl rfl)
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr ?_ (and_congr ?_ ?_)
    · exact ⟨fun _ => hl, fun _ => Function.update_self _ _ _⟩
    · refine forall_congr' fun u => forall_congr' fun hu => ?_
      exact Eq.congr_left (Function.update_of_ne hu _ _)
    · refine forall_congr' fun l => ?_
      exact Eq.congr_left
        (Function.update_of_ne (D.dartCircle_ne_loopCircle S.state w l).symm false S.label)
  · rw [if_neg hl]
    refine (Finset.sum_eq_zero fun T _ => ?_).symm
    rw [if_neg fun h => hl h.2.2.2.1, mul_zero]

/-- Up to the signs of the edges at `c`, the differential anticommutes with the inclusion of the
chains of the diagram with the `1`-smoothing at `c`. -/
theorem differential_edgeSignMap_resolveIncl (c : D.Crossing)
    (z : EnhancedState (D.resolve c true) → R) :
    differential R D (edgeSignMap R D c (resolveIncl R D c true z)) =
      -edgeSignMap R D c (resolveIncl R D c true (differential R (D.resolve c true) z)) := by
  have hz : ∀ y : EnhancedState (D.resolve c true) → R,
      edgeSignMap R D c (resolveIncl R D c true y) =
        resolveIncl R D c true fun x => (edgeSign x.lift.state c : R) * y x := by
    intro y
    funext S
    show (edgeSign S.state c : R) * resolveIncl R D c true y S = _
    rw [resolveIncl_apply, resolveIncl_apply]
    split_ifs with hS
    · rw [S.lift_restrict hS]
    · rw [mul_zero]
  rw [hz, hz]
  funext T
  rw [Pi.neg_apply]
  by_cases hT : T.state c = true
  · rw [← T.lift_restrict hT, resolveIncl_apply_lift, differential_resolveIncl_apply_eq_sum,
      differential_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    set t := T.restrict c true
    rw [x.isResolveLift_lift.incidence_eq_gauge (isMergeSplit_of_isPlanar D.isPlanar)
      t.isResolveLift_lift]
    by_cases h0 : incidence (D.resolve c true) x t = 0
    · simp [h0]
    · have h1 := h0
      rw [incidence_eq_planarCube (D.resolve c true).isPlanar] at h1
      obtain ⟨k, hk, hkt⟩ := (CubeFace.isCubeIncidence_cubeIncidence _ _ _ _ _).support _ _ h1
      have hxt : t.lift.state = Function.update x.lift.state (PD.skip c k) true := by
        funext c'
        by_cases hc' : c' = c
        · rw [hc', t.lift_state_self, Function.update_of_ne (PD.skip_ne c k).symm,
            x.lift_state_self]
        · obtain ⟨k', rfl⟩ : ∃ k' : (D.resolve c true).Crossing, PD.skip c k' = c' :=
            ⟨_, PD.skip_unskip c c' hc'⟩
          refine (t.lift_state_skip k').trans ((congrFun hkt k').trans ?_)
          by_cases hk' : k' = k
          · subst hk'
            exact (Function.update_self _ _ _).trans
              (Function.update_self (PD.skip c k') true x.lift.state).symm
          · exact (Function.update_of_ne hk' _ _).trans ((x.lift_state_skip k').symm.trans
              (Function.update_of_ne (fun h => hk' (PD.skip_injective c h)) _ _).symm)
      have h2 := resolveGauge_mul_update (D := D) (c := c) true x.state k hk
      have h3 : edgeSign t.lift.state c = if PD.skip c k < c then -edgeSign x.lift.state c else
          edgeSign x.lift.state c := by
        rw [hxt]
        exact CubeCommutes.edgeSign_update x.lift.state (PD.skip c k) c
          ((x.lift_state_skip k).trans hk)
      have h4 : edgeSign x.lift.state c * (resolveGauge D c true x.state *
          resolveGauge D c true t.state) = -edgeSign t.lift.state c := by
        rw [show t.state = Function.update x.state k true from hkt, h2, h3]
        rcases lt_or_gt_of_ne (PD.skip_ne c k) with h | h
        · rw [if_neg fun h' => lt_asymm h h'.2, if_pos h, mul_one, neg_neg]
        · rw [if_pos ⟨rfl, h⟩, if_neg (lt_asymm h), mul_neg_one]
      have h5 := congrArg (Int.cast : ℤ → R) h4
      push_cast at h5 ⊢
      linear_combination (z x * incidence (D.resolve c true) x t : R) * h5
  · rw [resolveIncl_apply_of_ne R _ hT, neg_zero,
      differential_resolveIncl_true_apply R _ (Bool.eq_false_iff.2 hT)]

/-- The enhanced states with a circle split off, and their label there. -/
theorem of_splitOff_ne_zero {c : D.Crossing} {w : D.Dart} {ℓ : Bool} {f : EnhancedState D → R}
    {S : EnhancedState D} (hS : splitOff R D c w ℓ f S ≠ 0) :
    S.state c = false ∧ S.label (D.dartCircle S.state w) = ℓ := by
  obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  have h : IsSplitOff D c w ℓ T S := by
    by_contra h
    exact hT (by
      show f T * (if IsSplitOff D c w ℓ T S then 1 else 0) = 0
      rw [if_neg h, mul_zero])
  exact ⟨by rw [h.2.1, Function.update_self], h.2.2.2.1⟩

/-- Labelling the circle that is split off depends only on the part of a chain over the
`1`-smoothing. -/
theorem splitOff_congr {c : D.Crossing} {w : D.Dart} {ℓ : Bool} {f g : EnhancedState D → R}
    (h : ∀ T, T.state c = true → f T = g T) : splitOff R D c w ℓ f = splitOff R D c w ℓ g := by
  funext S
  refine Finset.sum_congr rfl fun T _ => ?_
  show f T * (if IsSplitOff D c w ℓ T S then 1 else 0) =
    g T * if IsSplitOff D c w ℓ T S then 1 else 0
  by_cases hT : IsSplitOff D c w ℓ T S
  · rw [h T hT.1]
  · rw [if_neg hT, mul_zero, mul_zero]

/-- A chain over the `0`-smoothing has no part on which a circle is split off. -/
theorem splitOff_eq_zero {c : D.Crossing} {w : D.Dart} {ℓ : Bool} {f : EnhancedState D → R}
    (h : ∀ T, f T ≠ 0 → T.state c = false) : splitOff R D c w ℓ f = 0 := by
  rw [← map_zero (splitOff R D c w ℓ)]
  refine splitOff_congr R fun T hT => ?_
  by_contra h0
  exact Bool.false_ne_true ((h T h0).symm.trans hT)

variable (hd : D.edge d = D.rot d) (hu : D.isOver d = false)

include hd hu

/-- The image of a basis vector over the `1`-smoothing. -/
theorem splitOff_single_curl {T S : EnhancedState D} (h : IsSplitOff D d.1 d false T S) :
    splitOff R D d.1 d false (Pi.single T 1) = Pi.single S 1 := by
  obtain ⟨S₀, hS₀⟩ := exists_isSplitOff_curl hd hu h.1
  obtain rfl := (hS₀ S).1 h
  funext S'
  show ∑ T', (Pi.single T 1 : EnhancedState D → R) T' *
    (if IsSplitOff D d.1 d false T' S' then 1 else 0) = _
  rw [Finset.sum_eq_single T (fun T' _ hT' => by rw [Pi.single_eq_of_ne hT', zero_mul])
    (fun h => absurd (Finset.mem_univ T) h), Pi.single_eq_same, one_mul, if_congr (hS₀ S') rfl rfl,
    Pi.single_apply]

/-- The range of the map consists of the chains over the `0`-smoothing with the label `1` on the
loop. -/
theorem mem_range_splitOff_curl {f : EnhancedState D → R} :
    f ∈ LinearMap.range (splitOff R D d.1 d false) ↔
      ∀ S, f S ≠ 0 → S.state d.1 = false ∧ S.label (D.dartCircle S.state d) = false := by
  constructor
  · rintro ⟨y, rfl⟩ S hS
    exact of_splitOff_ne_zero R hS
  · intro h
    rw [← Finset.univ_sum_single f]
    refine Submodule.sum_mem _ fun S _ => ?_
    by_cases hS : f S = 0
    · rw [hS, Pi.single_zero]
      exact Submodule.zero_mem _
    · obtain ⟨T, hT⟩ := exists_isSplitOff_curl' hd hu (h S hS).1 (h S hS).2
      refine ⟨f S • Pi.single T 1, ?_⟩
      rw [map_smul, splitOff_single_curl R hd hu hT, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- The differential of a chain over the `0`-smoothing with the label `1` on the loop determines the
chain. -/
theorem splitOff_differential_splitOff (y : EnhancedState D → R) :
    splitOff R D d.1 d false (edgeSignMap R D d.1 (differential R D
      (splitOff R D d.1 d false y))) = splitOff R D d.1 d false y := by
  refine apply_eq_of_forall_single (f := splitOff R D d.1 d false ∘ₗ edgeSignMap R D d.1 ∘ₗ
    differential R D ∘ₗ splitOff R D d.1 d false) (g := splitOff R D d.1 d false) fun T _ => ?_
  show splitOff R D d.1 d false (edgeSignMap R D d.1 (differential R D
      (splitOff R D d.1 d false (Pi.single T 1)))) = splitOff R D d.1 d false (Pi.single T 1)
  by_cases hT : T.state d.1 = true
  · obtain ⟨S, hS⟩ := exists_isSplitOff_curl hd hu hT
    have hTS := (hS S).2 rfl
    rw [splitOff_single_curl R hd hu hTS]
    refine (splitOff_congr R fun T' hT' => ?_).trans (splitOff_single_curl R hd hu hTS)
    show (edgeSign T'.state d.1 : R) * differential R D (Pi.single S 1) T' = _
    rw [differential_single, incidence_curl hd hu hTS hT', Pi.single_apply]
    split_ifs with h
    · rw [← Int.cast_mul, h, edgeSign_isSplitOff hTS, edgeSign_mul_self, Int.cast_one]
    · rw [Int.cast_zero, mul_zero]
  · have h0 : splitOff R D d.1 d false (Pi.single T 1 : EnhancedState D → R) = 0 := by
      rw [← map_zero (splitOff R D d.1 d false)]
      refine splitOff_congr R fun T' hT' => ?_
      exact Pi.single_eq_of_ne (by rintro rfl; exact hT hT') _
    rw [h0, map_zero, map_zero, map_zero]

/-- For a chain `y` over the `1`-smoothing, the part of the differential of `± y ⊗ 1` over the
`1`-smoothing is `y`. -/
theorem differential_splitOff_sub_mem {y : EnhancedState D → R}
    (hy : ∀ T, y T ≠ 0 → T.state d.1 = true) :
    differential R D (splitOff R D d.1 d false (edgeSignMap R D d.1 y)) - y ∈
      LinearMap.range (splitOff R D d.1 d false) := by
  let F : Module.End R (EnhancedState D → R) :=
    differential R D ∘ₗ splitOff R D d.1 d false ∘ₗ edgeSignMap R D d.1 - LinearMap.id
  have key : ∀ T : EnhancedState D, T.state d.1 = true →
      F (Pi.single T 1) ∈ LinearMap.range (splitOff R D d.1 d false) := by
    intro T hT
    obtain ⟨S, hS⟩ := exists_isSplitOff_curl hd hu hT
    have hTS := (hS S).2 rfl
    have hsgn : edgeSignMap R D d.1 (Pi.single T 1) =
        (edgeSign T.state d.1 : R) • Pi.single T 1 := by
      funext T'
      show (edgeSign T'.state d.1 : R) * (Pi.single T 1 : EnhancedState D → R) T' =
        (edgeSign T.state d.1 : R) * (Pi.single T 1 : EnhancedState D → R) T'
      by_cases h : T' = T
      · rw [h]
      · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]
    have hF : F (Pi.single T 1) = (edgeSign T.state d.1 : R) • differential R D (Pi.single S 1) -
        Pi.single T 1 := by
      show differential R D (splitOff R D d.1 d false (edgeSignMap R D d.1 (Pi.single T 1))) - _ = _
      rw [hsgn, map_smul, map_smul, splitOff_single_curl R hd hu hTS]
      rfl
    have hS0 : S.state d.1 = false := by rw [hTS.2.1, Function.update_self]
    refine (mem_range_splitOff_curl R hd hu).2 fun S' hS' => ?_
    rw [hF, Pi.sub_apply, Pi.smul_apply, differential_single, smul_eq_mul] at hS'
    by_cases h : S'.state d.1 = true
    · rw [incidence_curl hd hu hTS h, Pi.single_apply] at hS'
      refine absurd ?_ hS'
      split_ifs
      · rw [← Int.cast_mul, edgeSign_isSplitOff hTS, edgeSign_mul_self, Int.cast_one, sub_self]
      · rw [Int.cast_zero, mul_zero, sub_zero]
    · have h' : S'.state d.1 = false := Bool.eq_false_iff.2 h
      rw [Pi.single_eq_of_ne (by rintro rfl; exact h hT), sub_zero] at hS'
      refine ⟨h', (label_curl hd hu hS0 h' fun h0 => hS' ?_).trans hTS.2.2.2.1⟩
      rw [h0, Int.cast_zero, mul_zero]
  show F y ∈ _
  rw [← Finset.univ_sum_single y, map_sum]
  refine Submodule.sum_mem _ fun T _ => ?_
  by_cases hT : y T = 0
  · rw [hT, Pi.single_zero, map_zero]
    exact Submodule.zero_mem _
  · rw [← mul_one (y T), ← smul_eq_mul, Pi.single_smul, map_smul]
    exact Submodule.smul_mem _ _ (key T (hy T hT))

/-- On the chains over the `1`-smoothing the map `y ↦ ± y ⊗ 1` is a contraction. -/
theorem differential_splitOff_add {y : EnhancedState D → R}
    (hy : ∀ T, y T ≠ 0 → T.state d.1 = true) :
    differential R D (splitOff R D d.1 d false (edgeSignMap R D d.1 y)) +
      splitOff R D d.1 d false (edgeSignMap R D d.1 (differential R D y)) = y := by
  obtain ⟨w, hw⟩ := differential_splitOff_sub_mem R hd hu hy
  have h1 := splitOff_differential_splitOff R hd hu w
  rw [hw, map_sub, differential_differential, zero_sub, map_neg, map_neg] at h1
  rw [← neg_eq_iff_eq_neg.2 h1.symm]
  abel

/-- The chain map of a positive curl in terms of the label `1` on the loop. -/
theorem curlMap_eq (z : EnhancedState (D.resolve d.1 true) → R) :
    curlMap R hd hu z =
      basepointMap R D (D.edgeOf d) (splitOff R D d.1 d false (resolveIncl R D d.1 true z)) -
        splitOff R D d.1 d false (basepointMap R D (D.edgeOf d) (resolveIncl R D d.1 true z)) := by
  rw [basepointMap_splitOff]
  rfl

/-- The chain map of a positive curl commutes with the differentials. -/
theorem differential_curlMap (z : EnhancedState (D.resolve d.1 true) → R) :
    differential R D (curlMap R hd hu z) =
      curlMap R hd hu (differential R (D.resolve d.1 true) z) := by
  have hι : ∀ (z : EnhancedState (D.resolve d.1 true) → R) T,
      edgeSignMap R D d.1 (resolveIncl R D d.1 true z) T ≠ 0 → T.state d.1 = true := fun z T hT =>
    (mem_range_resolveIncl R).1 ⟨z, rfl⟩ T (right_ne_zero_of_mul hT)
  have h1 := differential_splitOff_add R hd hu (hι z)
  have h2 := differential_splitOff_add R hd hu
    (y := basepointMap R D (D.edgeOf d) (edgeSignMap R D d.1 (resolveIncl R D d.1 true z)))
    fun T hT => by
      rw [basepointMap_apply] at hT
      split_ifs at hT
      · have := hι z _ hT
        exact this
      · exact absurd rfl hT
  rw [differential_basepointMap, differential_edgeSignMap_resolveIncl, map_neg, map_neg, map_neg,
    basepointMap_edgeSignMap, basepointMap_edgeSignMap, edgeSignMap_edgeSignMap,
    edgeSignMap_edgeSignMap, ← sub_eq_add_neg, sub_eq_iff_eq_add] at h2
  rw [differential_edgeSignMap_resolveIncl, map_neg, map_neg, edgeSignMap_edgeSignMap,
    edgeSignMap_edgeSignMap, ← sub_eq_add_neg, sub_eq_iff_eq_add] at h1
  rw [curlMap_eq, curlMap_eq, map_sub, differential_basepointMap, h1, h2, map_add,
    basepointMap_edgeSignMap]
  abel

/-- Every chain is the sum of a chain over the `1`-smoothing, one with the label `1` and one with
the label `x` on the loop. -/
theorem exists_eq_add_splitOff (z : EnhancedState D → R) : ∃ y w w' : EnhancedState D → R,
    (∀ T, y T ≠ 0 → T.state d.1 = true) ∧ z = y + splitOff R D d.1 d false w +
      basepointMap R D (D.edgeOf d) (splitOff R D d.1 d false w') := by
  let P : EnhancedState D → Prop := fun S =>
    S.state d.1 = false ∧ S.label (D.circleOf S.state (D.edgeOf d)) = false
  let n' : EnhancedState D → R := fun S => if P S then
    z ⟨S.state, Function.update S.label (D.circleOf S.state (D.edgeOf d)) true⟩ else 0
  obtain ⟨w, hw⟩ := (mem_range_splitOff_curl R hd hu (f := fun S => if P S then z S else 0)).2
    fun S hS => by_contra fun h => hS (if_neg h)
  obtain ⟨w', hw'⟩ := (mem_range_splitOff_curl R hd hu (f := n')).2 fun S hS =>
    by_contra fun h => hS (if_neg h)
  refine ⟨fun S => if S.state d.1 = true then z S else 0, w, w',
    fun T hT => by_contra fun h => hT (if_neg h), funext fun S => ?_⟩
  rw [hw, hw']
  let S' : EnhancedState D :=
    ⟨S.state, Function.update S.label (D.circleOf S.state (D.edgeOf d)) false⟩
  show z S = (if S.state d.1 = true then z S else 0) + (if P S then z S else 0) +
    if S.label (D.circleOf S.state (D.edgeOf d)) = true then n' S' else 0
  have hn' : n' S' = if P S' then z ⟨S'.state, Function.update S'.label
    (D.circleOf S'.state (D.edgeOf d)) true⟩ else 0 := rfl
  by_cases h1 : S.state d.1 = true
  · have h2 : ∀ T : EnhancedState D, T.state d.1 = true → ¬ P T := fun T hT h =>
      Bool.false_ne_true (h.1.symm.trans hT)
    rw [if_pos h1, if_neg (h2 S h1), hn', if_neg (h2 S' h1), ite_self, add_zero, add_zero]
  · by_cases h2 : S.label (D.circleOf S.state (D.edgeOf d)) = true
    · have h3 : (⟨S'.state, Function.update S'.label (D.circleOf S'.state (D.edgeOf d)) true⟩ :
          EnhancedState D) = S := by
        refine congrArg (EnhancedState.mk S.state) ((Function.update_idem _ _ _).trans ?_)
        exact Function.update_eq_self_iff.2 h2.symm
      rw [if_neg h1, if_neg fun h => Bool.false_ne_true (h.2.symm.trans h2), if_pos h2, hn',
        if_pos ⟨Bool.eq_false_iff.2 h1, Function.update_self _ _ _⟩, h3, zero_add, zero_add]
    · rw [if_neg h1, if_pos ⟨Bool.eq_false_iff.2 h1, Bool.eq_false_iff.2 h2⟩, if_neg h2,
        zero_add, add_zero]

/-- **The chain map of a positive curl is the inclusion of a deformation retract.** -/
theorem isRetract_curlMap : IsRetract (differential R (D.resolve d.1 true)) (differential R D)
    (curlMap R hd hu) := by
  have hzero : ∀ f : EnhancedState D → R, (∀ S, f S ≠ 0 → S.state d.1 = false) →
      splitOff R D d.1 d false (edgeSignMap R D d.1 f) = 0 := fun f hf =>
    splitOff_eq_zero R fun S hS => hf S (right_ne_zero_of_mul hS)
  -- the map `y ↦ ± y ⊗ 1` kills the image
  have h0 : ∀ z, splitOff R D d.1 d false (edgeSignMap R D d.1 (curlMap R hd hu z)) = 0 := by
    refine fun z => hzero _ fun S hS => ?_
    by_contra hS'
    have h1 : ∀ ℓ y, splitOff R D d.1 d ℓ y S = 0 := fun ℓ y => by
      by_contra h
      exact hS' (of_splitOff_ne_zero R h).1
    refine hS ?_
    show splitOff R D d.1 d true _ S - splitOff R D d.1 d false _ S = 0
    rw [h1, h1, sub_zero]
  refine .of_range differential_differential ((injective_iff_map_eq_zero _).2 fun z hz => ?_)
    (differential_curlMap R hd hu) (splitOff R D d.1 d false ∘ₗ edgeSignMap R D d.1) (fun z => ?_)
    fun z => ?_
  · -- the coefficients with the label `x` on the loop give back the chain
    rw [curlMap_eq, sub_eq_zero] at hz
    have h1 : splitOff R D d.1 d false (resolveIncl R D d.1 true z) = 0 := by
      funext S
      by_contra hS
      have hl := (of_splitOff_ne_zero R hS).2
      let S' : EnhancedState D :=
        ⟨S.state, Function.update S.label (D.circleOf S.state (D.edgeOf d)) true⟩
      have hS' : S'.label (D.circleOf S'.state (D.edgeOf d)) = true := Function.update_self _ _ _
      have h2 := congrFun hz S'
      have h3 : (⟨S'.state, Function.update S'.label (D.circleOf S'.state (D.edgeOf d)) false⟩ :
          EnhancedState D) = S := by
        refine congrArg (EnhancedState.mk S.state) ((Function.update_idem _ _ _).trans ?_)
        exact Function.update_eq_self_iff.2 hl.symm
      rw [basepointMap_apply, if_pos hS', h3] at h2
      exact Bool.false_ne_true ((of_splitOff_ne_zero R (h2 ▸ hS)).2.symm.trans hS')
    refine (map_eq_zero_iff _ (resolveIncl_injective R)).1 (funext fun S => ?_)
    by_contra hS
    have h2 := differential_splitOff_add R hd hu
      (y := edgeSignMap R D d.1 (resolveIncl R D d.1 true z)) fun T hT =>
        (mem_range_resolveIncl R).1 ⟨z, rfl⟩ T (right_ne_zero_of_mul hT)
    rw [edgeSignMap_edgeSignMap, h1, map_zero, zero_add] at h2
    have hS1 := (mem_range_resolveIncl R).1 ⟨z, rfl⟩ S hS
    rw [← edgeSignMap_edgeSignMap R d.1 (resolveIncl R D d.1 true z), ← h2] at hS
    exact Bool.false_ne_true ((of_splitOff_ne_zero R (right_ne_zero_of_mul hS)).1.symm.trans hS1)
  · let e : Module.End R (EnhancedState D → R) := LinearMap.id -
      (differential R D ∘ₗ (splitOff R D d.1 d false ∘ₗ edgeSignMap R D d.1) +
        (splitOff R D d.1 d false ∘ₗ edgeSignMap R D d.1) ∘ₗ differential R D)
    have he : ∀ z, e z = z - (differential R D (splitOff R D d.1 d false (edgeSignMap R D d.1 z)) +
      splitOff R D d.1 d false (edgeSignMap R D d.1 (differential R D z))) := fun _ => rfl
    obtain ⟨y, w, w', hy, hz⟩ := exists_eq_add_splitOff R hd hu z
    have hey : e y = 0 := by rw [he, differential_splitOff_add R hd hu hy, sub_self]
    have hew : e (splitOff R D d.1 d false w) = 0 := by
      rw [he, splitOff_differential_splitOff R hd hu,
        hzero _ fun S hS => (of_splitOff_ne_zero R hS).1, map_zero, zero_add, sub_self]
    have hn' := splitOff_differential_splitOff R hd hu w'
    set n' := splitOff R D d.1 d false w'
    let z' : EnhancedState (D.resolve d.1 true) → R := fun x =>
      edgeSignMap R D d.1 (differential R D n') x.lift
    have hz' : ∀ T, T.state d.1 = true → resolveIncl R D d.1 true z' T =
        edgeSignMap R D d.1 (differential R D n') T := fun T hT => by
      rw [resolveIncl_apply, if_pos hT]
      show edgeSignMap R D d.1 (differential R D n') (T.restrict d.1 true).lift = _
      rw [T.lift_restrict hT]
    have hX : splitOff R D d.1 d false (basepointMap R D (D.edgeOf d)
        (resolveIncl R D d.1 true z')) = splitOff R D d.1 d false (basepointMap R D (D.edgeOf d)
          (edgeSignMap R D d.1 (differential R D n'))) := splitOff_congr R fun T hT => by
      have h1 := hz' ⟨T.state, Function.update T.label (D.circleOf T.state (D.edgeOf d)) false⟩ hT
      rw [basepointMap_apply, basepointMap_apply, h1]
    have hXn : splitOff R D d.1 d false (edgeSignMap R D d.1 (basepointMap R D (D.edgeOf d) n')) =
        0 := hzero _ fun S hS => by
      rw [basepointMap_apply] at hS
      split_ifs at hS
      · have := (of_splitOff_ne_zero R hS).1
        exact this
      · exact absurd rfl hS
    refine ⟨z', ?_⟩
    show _ = e z
    rw [hz, map_add, map_add, hey, hew, zero_add, zero_add, he, hXn, map_zero, zero_add,
      differential_basepointMap, ← basepointMap_edgeSignMap, curlMap_eq, splitOff_congr R hz', hn',
      hX]
  · show differential R D (splitOff R D d.1 d false (edgeSignMap R D d.1 (curlMap R hd hu z))) +
      splitOff R D d.1 d false (edgeSignMap R D d.1 (differential R D (curlMap R hd hu z))) = 0
    rw [differential_curlMap, h0, h0, map_zero, add_zero]

end Chains

end Published3.Khovanov
