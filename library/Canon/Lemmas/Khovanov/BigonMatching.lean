/-
A bigon in a cube of circles: the two matchings of the second Reidemeister move.
-/
import Canon.Lemmas.Khovanov.CurlCube

/-!
# The matchings of a bigon in a cube of circles

Let a cube of circles have a bigon at the crossings `a`, `b` (`ReidemeisterII.IsBigon`): in the
states with `a` resolved by `1` and `b` by `0` the points of a set `W` form a small circle.
Suppose moreover that the states with `a` resolved by `0` and `b` by `1` are a face of the cube
which is a copy of a smaller cube, as for a link diagram in which one strand has been pushed
over another.

The generators of the large cube are then of five kinds: those with both crossings resolved by
`0`; their lifts with the small circle split off and labelled `true`; the generators with both
crossings resolved by `1`; their lifts with the small circle labelled `false`; and the lifts of
the generators of the small cube.  The edge at `a` matches the first kind with the second and
the edge at `b` matches the fourth kind with the third, with incidence number the sign of the
edge on matched pairs and zero otherwise.  The fifth kind carries the incidence numbers of the
small cube and is not joined to the second kind, nor from the fourth.  This is the input of the
cancellation lemmas for the second Reidemeister move.

## Main result

* `KhovanovB.CubeFace.exists_matching_of_isBigon`.
-/

namespace KhovanovB

namespace CubeFace

open Function ReidemeisterII CubeCommutes

variable {Λ : Type*} [CommRing Λ]

variable {ι ι' X X' : Type*} [DecidableEq ι] [DecidableEq ι']
  {Circ : (ι → Bool) → Type*} {Circ' : (ι' → Bool) → Type*}
  {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι' → X'}
  {j : ι → ι'} {ext : (ι → Bool) → ι' → Bool} {φ : X → X'} {a b : ι'} {W : Set X'} {A B : X'}
  {m Δ : Bool → Bool → Bool → Λ} {sgn : (ι → Bool) → ι → Λ} {sgn' : (ι' → Bool) → ι' → Λ}
  {inc : Gen Circ → Gen Circ → Λ} {inc' : Gen Circ' → Gen Circ' → Λ}

omit [DecidableEq ι] in
/-- The edge at `a` from a generator with the crossing `a` of a bigon resolved by `0` to a
generator with the small circle labelled `true`: the sign of the edge if the second is the
lift of the first, zero otherwise. -/
theorem inc_counitLift (hB : IsBigon circ' p' q' a b W A B)
    (hMS' : ∀ (s' : ι' → Bool) (c' : ι'), s' c' = false →
      MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))
    (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc') (hU : IsUnital m Δ) {T T' S : Gen Circ'}
    (hTa : T.1 a = false) (hS : CounitLift circ' a b W T' S) :
    (T = T' → inc' T S = sgn' T.1 a) ∧ (T ≠ T' → inc' T S = 0) := by
  obtain ⟨hSa, hSb, hT', hW, hN⟩ := hS
  by_cases hst : S.1 = update T.1 a true
  · have hsm : ∀ w ∈ W, ∀ y, circ' (update T.1 a true) w = circ' (update T.1 a true) y ↔
        y ∈ W := by
      rw [← hst]
      exact hB.small S.1 hSa hSb
    have key := inc_split_small hI' hU hTa (hMS' T.1 a hTa) hB.A_notMem hsm hB.pq_a rfl hst hW
    constructor
    · rintro rfl
      exact key.1 hN
    · intro hne
      refine key.2 fun hM => hne ?_
      have hT : T.1 = update S.1 a false := by
        rw [hst, update_idem, update_eq_self_iff.2 hTa.symm]
      exact CounitLift.unique_left hB ⟨hSa, hSb, hT, hW, hM⟩ ⟨hSa, hSb, hT', hW, hN⟩
  · have h0 : inc' T S = 0 := by
      by_contra h0
      obtain ⟨c, -, hy⟩ := hI'.support _ _ h0
      by_cases hc : c = a
      · subst hc
        exact hst hy
      · have h1 := congrFun hy a
        rw [update_of_ne (Ne.symm hc), hSa, hTa] at h1
        exact Bool.noConfusion h1
    refine ⟨fun hTT => ?_, fun _ => h0⟩
    exfalso
    apply hst
    rw [hTT, hT', update_idem, update_eq_self_iff.2 hSa.symm]

omit [DecidableEq ι] in
/-- The edge at `b` from a generator with the small circle of a bigon labelled `false` to a
generator with both crossings resolved by `1`: the sign of the edge if the first is the lift of
the second, zero otherwise. -/
theorem inc_unitLift (hB : IsBigon circ' p' q' a b W A B)
    (hMS' : ∀ (s' : ι' → Bool) (c' : ι'), s' c' = false →
      MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))
    (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc') (hU : IsUnital m Δ) {T T' S : Gen Circ'}
    (hTb : T'.1 b = true) (hS : UnitLift circ' a b W T S) :
    (T' = T → inc' S T' = sgn' S.1 b) ∧ (T' ≠ T → inc' S T' = 0) := by
  obtain ⟨hSa, hSb, hT, hW, hN⟩ := hS
  by_cases hst : T'.1 = update S.1 b true
  · have key := inc_merge_small hI' hU hSb (hMS' S.1 b hSb) hB.B_notMem (hB.small S.1 hSa hSb)
      hB.pq_b rfl hst hW
    constructor
    · rintro rfl
      exact key.1 hN
    · intro hne
      refine key.2 fun hM => hne ?_
      exact UnitLift.unique_left hB ⟨hSa, hSb, hst, hW, hM⟩ ⟨hSa, hSb, hT, hW, hN⟩
  · have h0 : inc' S T' = 0 := by
      by_contra h0
      obtain ⟨c, -, hy⟩ := hI'.support _ _ h0
      by_cases hc : c = b
      · subst hc
        exact hst hy
      · have h1 := congrFun hy b
        rw [update_of_ne (Ne.symm hc), hSb, hTb] at h1
        exact Bool.noConfusion h1
    refine ⟨fun hTT => ?_, fun _ => h0⟩
    exfalso
    apply hst
    rw [hTT, hT]

/-- **The matchings of a bigon.**  Let the large cube have a bigon at `a`, `b` and let the
small cube be its face of the states with `a` resolved by `0` and `b` by `1`.  The generators of
the large cube are: the generators `T` with `a`, `b` resolved by `0` and the lifts of the
generators `T` with `a`, `b` resolved by `1` in which the small circle is labelled `false`
(the images of `inl`); the lifts of the former in which the small circle is labelled `true` and
the latter themselves (the images of `inr ∘ inl`); and the lifts of the generators of the small
cube (the images of `inr ∘ inr`).  The incidence numbers between the first two families are the
signs of the edges at `a` and at `b` on corresponding generators and zero otherwise; the third
family has the incidence numbers of the small cube, sends nothing to the lifts with the small
circle labelled `true` and receives nothing from those with the small circle labelled
`false`. -/
theorem exists_matching_of_isBigon (hB : IsBigon circ' p' q' a b W A B)
    (hF : IsFace circ p q circ' p' q' j ext φ ∅) (hFa : ∀ s, ext s a = false)
    (hFb : ∀ s, ext s b = true) (hcases : ∀ c', c' = a ∨ c' = b ∨ ∃ c, j c = c')
    (hMS : ∀ s c, s c = false → MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c))
    (hMS' : ∀ (s' : ι' → Bool) (c' : ι'), s' c' = false →
      MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc')
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    (hsgn : ∀ s c, s c = false → sgn' (ext s) (j c) = sgn s c) :
    ∃ e : ({T : Gen Circ' // T.1 a = false ∧ T.1 b = false} ⊕
            {T : Gen Circ' // T.1 a = true ∧ T.1 b = true}) ⊕
          ({T : Gen Circ' // T.1 a = false ∧ T.1 b = false} ⊕
            {T : Gen Circ' // T.1 a = true ∧ T.1 b = true}) ⊕ Gen Circ ≃ Gen Circ',
      (∀ T, e (Sum.inl (Sum.inl T)) = T.1) ∧
      (∀ T, UnitLift circ' a b W T.1 (e (Sum.inl (Sum.inr T)))) ∧
      (∀ T, CounitLift circ' a b W T.1 (e (Sum.inr (Sum.inl (Sum.inl T))))) ∧
      (∀ T, e (Sum.inr (Sum.inl (Sum.inr T))) = T.1) ∧
      (∀ w, Lift circ circ' ext φ ∅ false w (e (Sum.inr (Sum.inr w)))) ∧
      (∀ T, inc' (e (Sum.inl (Sum.inl T))) (e (Sum.inr (Sum.inl (Sum.inl T)))) = sgn' T.1.1 a) ∧
      (∀ T, inc' (e (Sum.inl (Sum.inr T))) (e (Sum.inr (Sum.inl (Sum.inr T)))) =
        sgn' (e (Sum.inl (Sum.inr T))).1 b) ∧
      (∀ k k', k ≠ k' → inc' (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) = 0) ∧
      (∀ w w', inc' (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) = inc w w') ∧
      (∀ w T, inc' (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl (Sum.inl T)))) = 0) ∧
      ∀ T w, inc' (e (Sum.inl (Sum.inr T))) (e (Sum.inr (Sum.inr w))) = 0 := by
  classical
  choose fU hfU using fun T : {T : Gen Circ' // T.1 a = true ∧ T.1 b = true} =>
    exists_unitLift_right hB T.2.1 T.2.2
  choose fC hfC using fun T : {T : Gen Circ' // T.1 a = false ∧ T.1 b = false} =>
    exists_counitLift_right hB T.2.1 T.2.2
  choose fW hfW using fun w : Gen Circ => exists_lift hF w false
  obtain ⟨w₀, hw₀⟩ := hB.nonempty
  -- the states of the five kinds of generators
  have hUa : ∀ T, (fU T).1 a = true := fun T => (hfU T).1
  have hUb : ∀ T, (fU T).1 b = false := fun T => (hfU T).2.1
  have hCa : ∀ T, (fC T).1 a = true := fun T => (hfC T).1
  have hCb : ∀ T, (fC T).1 b = false := fun T => (hfC T).2.1
  have hWa : ∀ w, (fW w).1 a = false := fun w => by rw [(hfW w).1, hFa]
  have hWb : ∀ w, (fW w).1 b = true := fun w => by rw [(hfW w).1, hFb]
  have hUW : ∀ T, (fU T).2 (circ' (fU T).1 w₀) = false := fun T => (hfU T).2.2.2.1 w₀ hw₀
  have hCW : ∀ T, (fC T).2 (circ' (fC T).1 w₀) = true := fun T => (hfC T).2.2.2.1 w₀ hw₀
  have hbool : ∀ {x y : Gen Circ'} {c : ι'} {v v' : Bool}, x.1 c = v → y.1 c = v' → v ≠ v' →
      x ≠ y := by
    rintro x y c v v' hx hy hv rfl
    exact hv (hx.symm.trans hy)
  have hft : false ≠ true := by decide
  have htf : true ≠ false := by decide
  obtain ⟨e, e1, e2, e3⟩ := exists_equiv_of_three
    (Sum.elim (fun T : {T : Gen Circ' // T.1 a = false ∧ T.1 b = false} => T.1) fU)
    (Sum.elim fC (fun T : {T : Gen Circ' // T.1 a = true ∧ T.1 b = true} => T.1)) fW
    (by
      rintro (T | T) (T' | T') h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd h (hbool T.2.1 (hUa T') hft)
      · exact absurd h (hbool (hUa T) T'.2.1 htf)
      · exact congrArg Sum.inr (Subtype.ext
          (UnitLift.unique_left hB (hfU T) (show UnitLift circ' a b W T'.1 (fU T) from
            (show fU T = fU T' from h) ▸ hfU T'))))
    (by
      rintro (T | T) (T' | T') h
      · exact congrArg Sum.inl (Subtype.ext
          (CounitLift.unique_left hB (hfC T) (show CounitLift circ' a b W T'.1 (fC T) from
            (show fC T = fC T' from h) ▸ hfC T')))
      · exact absurd h (hbool (hCb T) T'.2.2 hft)
      · exact absurd h (hbool T.2.2 (hCb T') htf)
      · exact congrArg Sum.inr (Subtype.ext h))
    (by
      intro w w' h
      exact Lift.unique_left hF (hfW w) (h ▸ hfW w'))
    (by
      rintro (T | T) (T' | T')
      · exact hbool T.2.1 (hCa T') hft
      · exact hbool T.2.1 T'.2.1 hft
      · intro h
        have h1 := hUW T
        rw [show fU T = fC T' from h, hCW T'] at h1
        exact Bool.noConfusion h1
      · exact hbool (hUb T) T'.2.2 hft)
    (by
      rintro (T | T) w
      · exact hbool T.2.2 (hWb w) hft
      · exact hbool (hUa T) (hWa w) htf)
    (by
      rintro (T | T) w
      · exact hbool (hCa T) (hWa w) htf
      · exact hbool T.2.1 (hWa w) htf)
    (by
      intro y
      cases hya : y.1 a <;> cases hyb : y.1 b
      · exact Or.inl ⟨Sum.inl ⟨y, hya, hyb⟩, rfl⟩
      · have hy : y.1 = ext fun c => y.1 (j c) := by
          funext c'
          rcases hcases c' with rfl | rfl | ⟨c, rfl⟩
          · rw [hFa, hya]
          · rw [hFb, hyb]
          · rw [hF.ext_apply]
        obtain ⟨x, ℓ, -, hx⟩ := exists_lift_of_state hF y _ hy
        exact Or.inr (Or.inr ⟨x, Lift.unique_right hF (hfW x)
          ⟨hx.1, hx.2.1, fun w hw => absurd hw (Set.notMem_empty w)⟩⟩)
      · by_cases hyW : y.2 (circ' y.1 w₀) = true
        · have hW' : ∀ w ∈ W, y.2 (circ' y.1 w) = true := fun w hw => by
            rw [← (hB.small y.1 hya hyb w₀ hw₀ w).2 hw]
            exact hyW
          obtain ⟨T, hT⟩ := exists_counitLift_left hB hya hyb hW'
          exact Or.inr (Or.inl ⟨Sum.inl ⟨T, hT.left_a, hT.left_b hB⟩,
            CounitLift.unique_right hB (hfC ⟨T, hT.left_a, hT.left_b hB⟩) hT⟩)
        · have hyW' : y.2 (circ' y.1 w₀) = false := by
            cases hv : y.2 (circ' y.1 w₀)
            · rfl
            · exact absurd hv hyW
          have hW' : ∀ w ∈ W, y.2 (circ' y.1 w) = false := fun w hw => by
            rw [← (hB.small y.1 hya hyb w₀ hw₀ w).2 hw]
            exact hyW'
          obtain ⟨T, hT⟩ := exists_unitLift_left hB hya hyb hW'
          exact Or.inl ⟨Sum.inr ⟨T, hT.left_a hB, hT.left_b⟩,
            UnitLift.unique_right hB (hfU ⟨T, hT.left_a hB, hT.left_b⟩) hT⟩
      · exact Or.inr (Or.inl ⟨Sum.inr ⟨y, hya, hyb⟩, rfl⟩))
  have hMSf : ∀ s c, s c = false → MergeOrSplit (circ' (ext s))
      (circ' (ext (update s c true))) (p' (j c)) (q' (j c)) := by
    intro s c hc
    rw [hF.ext_update]
    exact hMS' _ _ ((hF.ext_apply s c).trans hc)
  have hnoedge : ∀ {x y : Gen Circ'} {c₁ c₂ : ι'}, c₁ ≠ c₂ → x.1 c₁ ≠ y.1 c₁ →
      x.1 c₂ ≠ y.1 c₂ → inc' x y = 0 := by
    intro x y c₁ c₂ hc h1 h2
    by_contra h0
    obtain ⟨c, -, hy⟩ := hI'.support _ _ h0
    by_cases hc1 : c = c₁
    · apply h2
      rw [hy, update_of_ne (fun h => hc (hc1.symm.trans h.symm))]
    · apply h1
      rw [hy, update_of_ne (Ne.symm hc1)]
  have hnoback : ∀ {x y : Gen Circ'} {c : ι'}, x.1 c = true → y.1 c = false → inc' x y = 0 := by
    intro x y c hx hy
    by_contra h0
    obtain ⟨c₁, hc₁, hy'⟩ := hI'.support _ _ h0
    have h1 := congrFun hy' c
    by_cases hcc : c = c₁
    · subst hcc
      rw [hx] at hc₁
      exact Bool.noConfusion hc₁
    · rw [update_of_ne hcc, hx, hy] at h1
      exact Bool.noConfusion h1
  refine ⟨e, fun T => e1 (Sum.inl T), fun T => ?_, fun T => ?_, fun T => e2 (Sum.inr T),
    fun w => ?_, fun T => ?_, fun T => ?_, ?_, fun w w' => ?_, fun w T => ?_, fun T w => ?_⟩
  · rw [e1]
    exact hfU T
  · rw [e2]
    exact hfC T
  · rw [e3]
    exact hfW w
  · rw [e1, e2]
    exact (inc_counitLift hB hMS' hI' hU T.2.1 (hfC T)).1 rfl
  · rw [e1, e2]
    exact (inc_unitLift hB hMS' hI' hU T.2.2 (hfU T)).1 rfl
  · rintro (T | T) (T' | T') hkk'
    · rw [e1, e2]
      exact (inc_counitLift hB hMS' hI' hU T.2.1 (hfC T')).2
        fun h => hkk' (congrArg Sum.inl (Subtype.ext h))
    · rw [e1, e2]
      exact hnoedge hB.ne (show T.1.1 a ≠ T'.1.1 a by rw [T.2.1, T'.2.1]; exact hft)
        (show T.1.1 b ≠ T'.1.1 b by rw [T.2.2, T'.2.2]; exact hft)
    · rw [e1, e2]
      exact inc_unitLift_eq_zero hB hI' (hfU T) (fC T') (hCb T') ⟨w₀, hw₀, hCW T'⟩
    · rw [e1, e2]
      exact (inc_unitLift hB hMS' hI' hU T'.2.2 (hfU T)).2
        fun h => hkk' (congrArg Sum.inr (Subtype.ext h.symm))
  · rw [e3, e3]
    exact inc_lift hF hI hI' hm hΔ hsgn hMS hMSf (hfW w) (hfW w')
  · rw [e3, e2]
    exact hnoback (hWb w) (hCb T)
  · rw [e1, e3]
    exact hnoback (hUa T) (hWa w)

end CubeFace

end KhovanovB
