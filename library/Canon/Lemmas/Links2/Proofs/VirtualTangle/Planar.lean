import Canon.Bridge.Proofs.Diagram.TangleCode
import Canon.Lemmas.CombinatorialMap.GenusZeroGluing
import Canon.Lemmas.CombinatorialMap.OrbitCount
import Canon.Lemmas.Tangle.CutOpenCounts
import Canon.Lemmas.Tangle.PlanarResolve

/-!
# Planar codes of tangles

A code `Canon.UnorientedVirtualTangleDiagram (a + b)` has its ends numbered round a disc and the
over strands on fixed slots.  The official codes of plane tangle diagrams are `TangleB.PD a b`, with
`a` ends on the bottom line of a strip and `b` on the top line.  Both kinds of code are planar when
they satisfy Euler's formula on the sphere.  So the official codes, read by
`TangleB.PD.toUnoriented`, are exactly the planar codes of the first kind.

## Main results

* `Published2.Links.VirtualTangle.isPlanar_iff_of_equiv`: the two conditions of planarity agree.
* `Published2.Links.VirtualTangle.isPlanar_toUnoriented`: official codes give planar codes.
* `Published2.Links.VirtualTangle.toUnoriented_ofUnoriented`: every planar code is given by an
  official one.
-/

open Canon Equiv CombinatorialMapB

namespace Published2.Links.VirtualTangle

variable {a b : ℕ}

/-- The classes under two maps are the orbits of two permutations when a bijection carries the maps
to the permutations. -/
theorem numClassesUnder_eq_numOrbits {α β : Type*} [Fintype α] [DecidableEq α] [Finite β]
    (φ : α ≃ β) {f g : α → α} {σ τ : Perm β} (hf : ∀ x, φ (f x) = σ (φ x))
    (hg : ∀ x, φ (g x) = τ (φ x)) : numClassesUnder f g = numOrbits {σ, τ} := by
  have inj : ∀ {f : α → α} {σ : Perm β}, (∀ x, φ (f x) = σ (φ x)) → Function.Injective f :=
    fun {_ σ} hf x y h => φ.injective (σ.injective ((hf x).symm.trans ((congrArg φ h).trans (hf y))))
  rw [numClassesUnder_eq_card_quotient (inj hf) (inj hg), numOrbits_pair]
  refine Nat.card_congr (Quotient.congr φ fun x y => ⟨fun h => ?_, fun h => ?_⟩)
  · induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact (le_sup_left : Perm.SameCycle.setoid σ ≤ _) ⟨1, by rw [zpow_one, hf]⟩
      · exact (le_sup_right : Perm.SameCycle.setoid τ ≤ _) ⟨1, by rw [zpow_one, hg]⟩
    | refl x => exact Setoid.refl' _ _
    | symm x y _ ih => exact Setoid.symm' _ ih
    | trans x y z _ _ ih ih' => exact Setoid.trans' _ ih ih'
  · have key : ∀ {h : α → α} {σ : Perm β}, (∀ x, φ (h x) = σ (φ x)) →
        (∀ x, generatedSetoid f g x (h x)) → Perm.SameCycle.setoid σ ≤
          (generatedSetoid f g).comap φ.symm := fun {h σ} hσ hh u v huv => by
      obtain ⟨n, rfl⟩ := huv.exists_nat_pow_eq
      show generatedSetoid f g (φ.symm u) (φ.symm ((σ ^ n) u))
      induction n with
      | zero => exact .refl _
      | succ n ih =>
        refine .trans _ _ _ (ih ⟨n, by simp⟩) ?_
        rw [pow_succ', Perm.mul_apply, show σ ((σ ^ n) u) = φ (h (φ.symm ((σ ^ n) u))) by
          rw [hσ, φ.apply_symm_apply], φ.symm_apply_apply]
        exact hh _
    have := sup_le (key hf fun x => .rel _ _ (Or.inl rfl)) (key hg fun x => .rel _ _ (Or.inr rfl)) h
    simpa [Setoid.comap_rel] using this

/-- The turn back by one place of a cyclic order. -/
theorem finRotate_symm_eq {m : ℕ} (i : Fin m) :
    (finRotate m).symm i = ⟨(i + (m - 1)) % m, Nat.mod_lt _ i.pos⟩ := by
  obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := i.pos; omega⟩
  rw [Equiv.symm_apply_eq, finRotate_apply]
  refine Fin.ext ?_
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_sub_cancel,
    Nat.add_assoc, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- The turn about the crossings and about the outside of the strip has one cycle for each crossing
and, if there are ends, one more. -/
theorem numOrbits_rotPerm (R : TangleB.RawPD a b) :
    numOrbits {R.rotPerm} = R.numCrossings + if a + b = 0 then 0 else 1 := by
  let c : R.Dart → Fin R.numCrossings ⊕ {_u : Unit // 0 < a + b} :=
    Sum.map Prod.fst fun p => ⟨(), (TangleB.RawPD.boundaryEquiv a b p).pos⟩
  refine (numOrbits_eq_card_of_classifier c ?_ ?_ ?_).trans ?_
  · rintro _ rfl (x | p)
    · exact (congrArg c (R.rotPerm_apply_inl x)).trans rfl
    · rfl
  · rintro (i | ⟨-, h⟩)
    · exact ⟨Sum.inl (i, 0), rfl⟩
    · exact ⟨Sum.inr ((TangleB.RawPD.boundaryEquiv a b).symm ⟨0, h⟩), rfl⟩
  · rintro (⟨i, s⟩ | p) (⟨j, t⟩ | q) h
    · obtain rfl : i = j := Sum.inl_injective h
      exact (orbitRel_closure_singleton_iff _ _ _).2
        ((R.sameCycle_rotPerm_inl i s).symm.trans (R.sameCycle_rotPerm_inl i t))
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact (orbitRel_closure_singleton_iff _ _ _).2 (R.sameCycle_rotPerm_inr p q)
  · rw [Nat.card_sum, Nat.card_fin]
    split_ifs with h
    · simp [h]
    · simp [Nat.pos_of_ne_zero h]

/-- Codes of the two kinds with the same arcs and turns are planar together: both conditions are
Euler's formula on the sphere. -/
theorem isPlanar_iff_of_equiv {D : UnorientedVirtualTangleDiagram (a + b)} {R : TangleB.RawPD a b}
    (φ : (Fin D.numCrossings × Fin 4) ⊕ Fin (a + b) ≃ R.Dart)
    (hedge : ∀ x, φ (D.edge x) = R.edge (φ x)) (hturn : ∀ x, φ (D.turn x) = R.rotPerm (φ x)) :
    R.IsPlanar ↔ D.IsPlanar := by
  have hn : 4 * D.numCrossings = 4 * R.numCrossings := by
    have := Fintype.card_congr φ
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card] at this
    omega
  have hF : D.numFaces = numOrbits {R.rotPerm * R.edgePerm} := by
    rw [← numOrbits_one_pair, Set.pair_comm]
    exact numClassesUnder_eq_numOrbits φ
      (fun x => (hturn _).trans (congrArg R.rotPerm (hedge x))) fun _ => rfl
  have hC : numClassesUnder D.edge D.turn = numOrbits {R.rotPerm, R.edgePerm} := by
    rw [Set.pair_comm]
    exact numClassesUnder_eq_numOrbits φ hedge hturn
  have hE : 2 * numOrbits {R.edgePerm} = 4 * R.numCrossings + (a + b) := by
    rw [two_mul_numOrbits_involution R.edgePerm R.edge_edge R.edge_ne]
    simp [mul_comm]
  rw [R.isPlanar_iff_euler, UnorientedVirtualTangleDiagram.IsPlanar, hF, hC, numOrbits_rotPerm]
  split_ifs <;> omega

/-- The code read off a plane tangle diagram is planar. -/
theorem isPlanar_toUnoriented (T : TangleB.PD a b) : T.toUnoriented.IsPlanar := by
  refine (isPlanar_iff_of_equiv (R := T.toRaw) T.placeMap T.placeMap_edge_toUnoriented ?_).1
    T.isPlanar_toRaw
  rintro (⟨c, s⟩ | i)
  · refine Eq.trans ?_ (T.toRaw.rotPerm_apply_inl _).symm
    exact congrArg Sum.inl (Prod.ext rfl (add_right_comm _ _ _))
  · refine congrArg (fun j => Sum.inr ((TangleB.RawPD.boundaryEquiv a b).symm j)) ?_
    refine (finRotate_symm_eq i).symm.trans (congrArg _ ?_)
    exact ((TangleB.RawPD.boundaryEquiv a b).apply_symm_apply i).symm

/-- The places of a code with `a + b` ends, numbered round the boundary of a strip, as the darts of
a code with `a` ends on the bottom line and `b` on the top line. -/
def dartEquiv (n a b : ℕ) :
    (Fin n × Fin 4) ⊕ Fin (a + b) ≃ (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b) :=
  Equiv.sumCongr (Equiv.refl (Fin n × ZMod 4)) (TangleB.PD.boundaryEquiv a b).symm

/-- A code with `a + b` ends as a code `TangleB.RawPD`, which need not be planar, with `a` ends on
the bottom line and `b` on the top line. The over strands run through the ends `1` and `3` of each
crossing. -/
abbrev toRaw (D : UnorientedVirtualTangleDiagram (a + b)) : TangleB.RawPD a b where
  numCrossings := D.numCrossings
  edge x := dartEquiv _ a b (D.edge ((dartEquiv _ a b).symm x))
  edge_edge x := by simp [D.edge_edge]
  edge_ne x h := D.edge_ne ((dartEquiv _ a b).symm x) ((Equiv.eq_symm_apply _).2 h)
  oddOver _ := true
  loops := D.numFreeCircles

/-- A code can be drawn in a disc exactly when the code `TangleB.RawPD` can be drawn in a strip. -/
theorem isPlanar_toRaw_iff (D : UnorientedVirtualTangleDiagram (a + b)) :
    (toRaw D).IsPlanar ↔ D.IsPlanar := by
  refine isPlanar_iff_of_equiv (dartEquiv _ a b) (fun x => ?_) ?_
  · exact congrArg (fun y => dartEquiv _ a b (D.edge y)) ((dartEquiv _ a b).symm_apply_apply x).symm
  · rintro (x | i)
    · exact ((toRaw D).rotPerm_apply_inl x).symm
    · refine congrArg (fun j => Sum.inr ((TangleB.RawPD.boundaryEquiv a b).symm j)) ?_
      refine (finRotate_symm_eq i).symm.trans (congrArg _ ?_)
      exact ((TangleB.RawPD.boundaryEquiv a b).apply_symm_apply i).symm

/-- **Planar codes are codes of plane tangle diagrams**: a planar code with `a + b` ends as an
official code with `a` ends on the bottom line and `b` on the top line. -/
def ofUnoriented (D : UnorientedVirtualTangleDiagram (a + b)) (h : D.IsPlanar) : TangleB.PD a b :=
  (toRaw D).toPD ((isPlanar_toRaw_iff D).2 h)

/-- Reading a planar code as an official code and back gives the code itself. -/
theorem toUnoriented_ofUnoriented (D : UnorientedVirtualTangleDiagram (a + b)) (h : D.IsPlanar) :
    (ofUnoriented D h).toUnoriented = D := by
  have hp : (ofUnoriented D h).placeMap = dartEquiv _ a b := by
    ext1 x
    rcases x with ⟨c, s⟩ | i
    · exact congrArg Sum.inl (Prod.ext rfl (add_zero _))
    · rfl
  have he : (ofUnoriented D h).toUnoriented.edge = D.edge := Equiv.ext fun x => by
    refine (ofUnoriented D h).placeMap.injective
      (((ofUnoriented D h).placeMap_edge_toUnoriented x).trans ?_)
    rw [hp]
    exact congrArg (fun y => dartEquiv _ a b (D.edge y)) ((dartEquiv _ a b).symm_apply_apply x)
  have key : ∀ {n k : ℕ} {E E' : Equiv.Perm ((Fin n × Fin 4) ⊕ Fin (a + b))} (h₁ h₂ h₃ h₄),
      E = E' → (⟨n, k, E, h₁, h₂⟩ : UnorientedVirtualTangleDiagram (a + b)) = ⟨n, k, E', h₃, h₄⟩ := by
    rintro n k E _ h₁ h₂ h₃ h₄ rfl
    rfl
  exact key _ _ D.edge_edge D.edge_ne he

end Published2.Links.VirtualTangle
