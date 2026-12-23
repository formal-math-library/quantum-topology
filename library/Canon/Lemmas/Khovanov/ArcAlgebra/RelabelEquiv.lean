/-
Renaming the crossings of a family of cubes of circles commutes with maps between the members.
-/
import Canon.Lemmas.Homology.MatchingHomotopy
import Canon.Lemmas.Khovanov.ArcAlgebra.CircleCube
import Canon.Lemmas.Khovanov.CubeFaceDegree
import Canon.Lemmas.Khovanov.CubeGauge
import Canon.Lemmas.Khovanov.CubeRelabel
import Canon.Lemmas.Khovanov.MatchingFiltration
import Canon.Lemmas.KhovanovR3.CubePullback

/-!
# Relabelled cubes of circles in a family

A relabelling of tangle diagram codes makes the cubes of their closures faces of one another with
no further crossings and no spectator circle.  The generators then correspond, and rescaling them
by signs gives homotopy equivalences that commute with all maps between the members of a family
that keep the states and correspond on the generators.  The special case of a cube read through a
bijection of its crossings is the one used at a third Reidemeister move.

## Main definitions and results

* `KhovanovB.CircleCube.pull`, `KhovanovB.CircleCube.isFace_pull`: a cube with renamed crossings.
* `KhovanovB.CircleCube.exists_equiv_of_isFace_bijective`: the natural equivalences.
-/

namespace KhovanovB

namespace CircleCube

open Function CubeCommutes ReidemeisterII CubeFace Homology Homology.LabelledHtpyEquiv

variable {n n' : ℕ}

/-- A cube of circles with its crossings renamed along a bijection: the state `s` has the circles
of the state `s ∘ e.symm`. -/
def pull (C : CircleCube n') (e : Fin n ≃ Fin n') : CircleCube n where
  Pt := C.Pt
  Circle := KhovanovR3.pullCirc e C.Circle
  circ := KhovanovR3.pullCircle e C.circ
  p := C.p ∘ e
  q := C.q ∘ e
  surj := KhovanovR3.surjective_pullCircle e C.surj
  ms := KhovanovR3.mergeOrSplit_pull e C.ms
  sq := by
    ext x z
    rw [Matrix.mul_apply]
    exact cubeIncidence_comp_self (KhovanovR3.pullCircle e C.circ) (C.p ∘ e) (C.q ∘ e)
      (KhovanovR3.surjective_pullCircle e C.surj)
      (fun s k hs => (KhovanovR3.mergeOrSplit_pull e C.ms s k hs).imp
        (fun h => ⟨h.1, h.2.1, h.2.2⟩) fun h => ⟨h.2.1, h.1, h.2.2⟩) x z

/-- A cube with renamed crossings is a face of the cube with no further crossings. -/
theorem isFace_pull (C : CircleCube n') (e : Fin n ≃ Fin n') :
    IsFace (C.pull e).circ (C.pull e).p (C.pull e).q C.circ C.p C.q e (fun s => s ∘ e.symm) id
      ∅ where
  surj := (C.pull e).surj
  surj' _ := C.surj _
  inj := e.injective
  ext_apply s c := by simp
  ext_update s c b := KhovanovR3.update_comp_equiv_symm e s c b
  ext_off _ _ c' h := absurd (e.apply_symm_apply c') (h _)
  iff _ _ _ := Iff.rfl
  cover _ x _ := ⟨x, rfl⟩
  spect _ _ hw := absurd hw (Set.notMem_empty _)
  notMem x := Set.notMem_empty (α := C.Pt) x
  marked _ _ := Or.inl ⟨rfl, rfl⟩

/-- **Renaming crossings is natural.**  Let the cubes `C i` be faces of the cubes `C' i` along a
bijection of the crossings, without spectator circles.  Then there are equivalences from `C' i`
to `C i` that keep degree and height, such that: if `M'` from `C' i` to `C' i'` keeps the states
and is `M` on corresponding generators, then `M'` and `M` commute with the equivalences of `i`
and `i'`. -/
theorem exists_equiv_of_isFace_bijective {I : Type*} (C : I → CircleCube n)
    (C' : I → CircleCube n') {j : Fin n → Fin n'} (hj : Bijective j)
    {ext : (Fin n → Bool) → Fin n' → Bool} {φ : ∀ i, (C i).Pt → (C' i).Pt}
    (hF : ∀ i, IsFace (C i).circ (C i).p (C i).q (C' i).circ (C' i).p (C' i).q j ext (φ i) ∅) :
    ∃ E : ∀ i, LabelledHtpyEquiv (C' i).mat (C i).mat CubeDegree.qDegree CubeDegree.qDegree
        CubeDegree.height CubeDegree.height,
      ∀ (i i' : I) (M' : Matrix (C' i).Gen (C' i').Gen ℤ) (M : Matrix (C i).Gen (C i').Gen ℤ),
        Supported M' (fun x y => x.1 = y.1) →
        (∀ w w' x y, Lift (C i).circ (C' i).circ ext (φ i) ∅ false w x →
          Lift (C i').circ (C' i').circ ext (φ i') ∅ false w' y → M' x y = M w w') →
        Intertwines (E i) (E i') M' M := by
  classical
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  obtain ⟨η, hη, hgauge⟩ := CubeGauge.exists_gauge_face j (hF i₀).inj ext (hF i₀).ext_update
    (hF i₀).ext_apply
  have key : ∀ i, ∃ β : (C i).Gen ≃ (C' i).Gen,
      ∀ w, Lift (C i).circ (C' i).circ ext (φ i) ∅ false w (β w) := by
    intro i
    choose g hg using fun w => exists_lift (hF i) w false
    refine ⟨Equiv.ofBijective g ⟨fun w w' h => ?_, fun x => ?_⟩, hg⟩
    · exact Lift.unique_left (hF i) (hg w) (h ▸ hg w')
    · obtain ⟨w, l, -, hw⟩ := exists_lift_of_state (hF i) x (x.1 ∘ j) (funext fun c => by
        obtain ⟨d, rfl⟩ := hj.2 c
        rw [(hF i).ext_apply]
        rfl)
      exact ⟨w, Lift.unique_right (hF i) (hg w)
        ⟨hw.1, hw.2.1, fun z hz => absurd hz (Set.notMem_empty _)⟩⟩
  choose β hβ using key
  have hoff : ∀ i s, (Finset.univ.filter fun c' => (∀ c, j c ≠ c') ∧ ext s c' = true) = ∅ ∧
      ¬(∅ : Set (C' i).Pt).Nonempty := fun i s =>
    ⟨Finset.filter_eq_empty_iff.2 fun c' _ h => (hj.2 c').elim fun c hc => h.1 c hc,
      Set.not_nonempty_empty⟩
  have hdeg : ∀ i w, CubeDegree.qDegree (β i w) = CubeDegree.qDegree w ∧
      CubeDegree.height (β i w) = CubeDegree.height w := fun i w => by
    rw [(hβ i w).qDegree (hF i), (hβ i w).height (hF i), if_neg (hoff i w.1).2, (hoff i w.1).1,
      Finset.card_empty, Nat.cast_zero, add_zero, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  have hmat : ∀ i w w', (C' i).mat (β i w) (β i w') = η w.1 * (C i).mat w w' * η w'.1 :=
    fun i w w' => inc_lift (hF i) ((C i).isCubeIncidence.gauge η) (C' i).isCubeIncidence
      CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm hgauge (C i).ms
      (fun s c hc => by
        rw [(hF i).ext_update]
        exact (C' i).ms _ _ (((hF i).ext_apply s c).trans hc))
      (hβ i w) (hβ i w')
  let u : ∀ i, (C i).Gen → ℤˣ := fun i w => Units.mkOfMulEqOne _ _ (hη w.1)
  have hscale : ∀ i x y, (u i x : ℤ) * (C' i).mat (β i x) (β i y) =
      (C i).mat x y * (u i y : ℤ) := fun i x y => by
    show η x.1 * (C' i).mat (β i x) (β i y) = (C i).mat x y * η y.1
    rw [hmat, ← mul_assoc, ← mul_assoc, hη, one_mul]
  refine ⟨fun i => LabelledHtpyEquiv.ofScaleEquiv (β i) (u i) (hscale i) (fun w => (hdeg i w).1)
      fun w => (hdeg i w).2, fun i i' M' M hst hlift => Intertwines.ofScaleEquiv fun x y => ?_⟩
  show η x.1 * M' (β i x) (β i' y) = M x y * η y.1
  rw [hlift _ _ _ _ (hβ i x) (hβ i' y)]
  by_cases h0 : M x y = 0
  · rw [h0, mul_zero, zero_mul]
  · have hne : M' (β i x) (β i' y) ≠ 0 := by
      rw [hlift _ _ _ _ (hβ i x) (hβ i' y)]
      exact h0
    have h := ((hβ i x).1.symm.trans (hst _ _ hne)).trans (hβ i' y).1
    rw [(hF i).ext_injective h, mul_comm]

end CircleCube

end KhovanovB
