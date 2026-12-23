/-
Reflecting tangle diagram codes exchanges the two contractions.
-/
import Canon.Khovanov.ArcAlgebra.Bimodule
import Canon.Lemmas.Khovanov.ArcAlgebra.VerticalUnit
import Canon.Lemmas.Tangle.FlowPlanar

/-!
# Mirror images of flat tangles

Reflecting a tangle diagram in a horizontal line exchanges its bottom and top lines and, for
matchings `a`, `c`, sends the closure of a resolution by `a` and `c` to the closure of the
reflected one by `c` and `a`.  So it exchanges the contractions from the left and from the right.

## Main definitions and results

* `TangleB.PD.reflect D`: the reflected code, every crossing turned over so that a resolution
  keeps its name.
* `KhovanovArc.IsMirror`: a renaming of points that exchanges the two lines of two resolutions.
* `KhovanovArc.IsMirror.leftMul_eq`: it exchanges the two contractions.
-/

namespace CombinatorialMapB

open Equiv

variable {D : Type*} [Fintype D] [DecidableEq D] {σ α : Perm D}

omit [DecidableEq D] in
/-- A map with face potentials has them with the turns about its vertices reversed. -/
theorem HasPotentials.inverse (h : HasPotentials σ α) (hα : ∀ d, α (α d) = d) :
    HasPotentials σ⁻¹ α := by
  intro z hz hc
  obtain ⟨g, hg, hzg⟩ := h z hz fun u hu => hc u fun d => by
    have := hu (σ⁻¹ d)
    rwa [show σ (σ⁻¹ d) = d from σ.apply_symm_apply d, eq_comm] at this
  refine ⟨fun d => -g (α d), fun d => ?_, fun d => ?_⟩
  · have e := hg (α (σ⁻¹ (α d)))
    rw [hα, show σ (σ⁻¹ (α d)) = α d from σ.apply_symm_apply _] at e
    exact congrArg Neg.neg e.symm
  · have e := hzg d
    simp only [hα]
    linarith

end CombinatorialMapB

namespace TangleB.PD

variable {a b : ℕ}

/-- The darts of the reflected code as darts of the code: the ends at every crossing in the
opposite order, bottom and top end points exchanged. -/
def reflectDart (k a b : ℕ) :
    (Fin k × ZMod 4) ⊕ (Fin b ⊕ Fin a) ≃ (Fin k × ZMod 4) ⊕ (Fin a ⊕ Fin b) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)) (Equiv.sumComm _ _)

/-- Turning forwards and then reading from the other side is turning backwards. -/
theorem finRotate_rev : ∀ {N : ℕ} (x : Fin N),
    finRotate N (Fin.rev x) = Fin.rev ((finRotate N).symm x)
  | 0, x => x.elim0
  | N + 1, x => by
    obtain ⟨y, rfl⟩ := (finRotate (N + 1)).surjective x
    rw [Equiv.symm_apply_apply, finRotate_apply, finRotate_apply]
    apply Fin.ext
    rcases eq_or_ne y (Fin.last N) with rfl | h
    · simp [Fin.last_add_one, Fin.rev_last]
    · have hy : y.1 < N := Fin.val_lt_last h
      have h1 : (y + 1).1 = y.1 + 1 := Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 h)
      have h2 : Fin.rev (y + 1) ≠ Fin.last N := fun e => by
        have := congrArg Fin.val e
        simp only [Fin.val_rev, h1, Fin.val_last] at this
        omega
      rw [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 h2)]
      simp only [Fin.val_rev, h1]
      omega

/-- The places of the end points on the boundary of the reflected strip. -/
theorem boundaryEquiv_swap (p : Fin b ⊕ Fin a) :
    RawPD.boundaryEquiv a b p.swap =
      Fin.cast (Nat.add_comm b a) (Fin.rev (RawPD.boundaryEquiv b a p)) := by
  apply Fin.ext
  rcases p with i | j <;>
    simp [RawPD.boundaryEquiv, Fin.val_rev] <;> omega

/-- The reflected arcs as a raw code. -/
def reflectRaw (D : PD a b) : RawPD b a where
  numCrossings := D.numCrossings
  edge d := (reflectDart _ a b).symm (D.edge (reflectDart _ a b d))
  edge_edge d := by simp [D.edge_edge]
  edge_ne d h := D.edge_ne (reflectDart _ a b d) (by
    rw [Equiv.symm_apply_eq] at h
    exact h)
  oddOver c := !D.oddOver c
  loops := D.loops

/-- The reflected arcs are drawn in the strip. -/
theorem isPlanar_reflectRaw (D : PD a b) : D.reflectRaw.IsPlanar := by
  refine (RawPD.isPlanar_of_hasPotentials _ ?_)
  have h := (D.isPlanar_toRaw.hasPotentials).inverse D.edge_edge
  refine h.of_injective (reflectDart D.numCrossings a b) (reflectDart _ a b).injective
    (fun d => ?_) fun d => (reflectDart _ a b).apply_symm_apply _
  refine Equiv.Perm.eq_inv_iff_eq.2 ?_
  rcases d with ⟨c, i⟩ | p
  · show D.toRaw.rotPerm (reflectDart D.numCrossings a b (D.reflectRaw.rotPerm (Sum.inl (c, i))))
      = Sum.inl (c, -i)
    rw [RawPD.rotPerm_apply_inl]
    show D.toRaw.rotPerm (Sum.inl (c, -(i + 1))) = _
    rw [RawPD.rotPerm_apply_inl]
    exact congrArg (fun j => Sum.inl (c, j)) (by ring)
  · show D.toRaw.rotPerm (reflectDart D.numCrossings a b (D.reflectRaw.rotPerm (Sum.inr p))) =
      Sum.inr p.swap
    rw [RawPD.rotPerm_apply_inr]
    show D.toRaw.rotPerm (Sum.inr (Sum.swap _)) = _
    rw [RawPD.rotPerm_apply_inr]
    refine congrArg Sum.inr ((Equiv.symm_apply_eq _).2 ?_)
    rw [boundaryEquiv_swap, boundaryEquiv_swap, Equiv.apply_symm_apply]
    have key : ∀ {N M : ℕ} (e : N = M) (x : Fin N), (finRotate M).symm
        (Fin.cast e (Fin.rev ((finRotate N).symm x))) = Fin.cast e (Fin.rev x) := by
      rintro N _ rfl x
      rw [Fin.cast_eq_self, Fin.cast_eq_self, ← finRotate_rev, Equiv.symm_apply_apply]
    exact key _ _

/-- The code of the reflected diagram; every crossing is turned over, so that the 0-resolution
of the reflected diagram is the reflected 0-resolution. -/
def reflect (D : PD a b) : PD b a :=
  D.reflectRaw.toPD (isPlanar_reflectRaw D)

/-- The resolutions of the reflected code are those of the code, reflected. -/
theorem smooth_reflect (D : PD a b) (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    (D.smooth s (c, -i)) =
      ((D.reflect.smooth s (c, i)).1, -(D.reflect.smooth s (c, i)).2) := by
  have ho : D.isOver (c, -i) = !D.reflect.isOver (c, i) := by
    show (decide (-i = 1 ∨ -i = 3) == D.oddOver c) =
      !(decide (i = 1 ∨ i = 3) == !D.oddOver c)
    revert i
    cases D.oddOver c <;> decide
  unfold smooth
  simp only [ho]
  generalize D.reflect.isOver (c, i) = o
  cases o <;> cases s c <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
    Bool.true_eq_false, if_true, if_false] <;> exact Prod.ext rfl (by dsimp only; ring)

end TangleB.PD

open TangleB

namespace KhovanovArc

variable {m n : ℕ}

/-- The coefficient of a surface does not depend on the names of its circles and components. -/
theorem surfaceCoeff_relabel {C C' K E E' L : Type*} [Fintype C] [Fintype C'] [Fintype K]
    [DecidableEq K] [Fintype E] [Fintype E'] [Fintype L] [DecidableEq L] (eC : C ≃ E)
    (eC' : C' ≃ E') (eK : K ≃ L) {ι : C → K} {ο : C' → K} {σ : K → ℕ} {ι' : E → L}
    {ο' : E' → L} {σ' : L → ℕ} (hι : ∀ x, ι' (eC x) = eK (ι x))
    (hο : ∀ x, ο' (eC' x) = eK (ο x)) (hσ : ∀ k, σ' (eK k) = σ k) (ℓ : E → Bool)
    (ℓ' : E' → Bool) :
    surfaceCoeff ι ο (genusOfSaddles ι ο σ) (ℓ ∘ eC) (ℓ' ∘ eC') =
      surfaceCoeff ι' ο' (genusOfSaddles ι' ο' σ') ℓ ℓ' := by
  unfold surfaceCoeff genusOfSaddles
  refine Fintype.prod_equiv eK _ _ fun k => ?_
  have h1 : (Finset.univ.filter fun x => ι x = k).card =
      (Finset.univ.filter fun y => ι' y = eK k).card :=
    Finset.card_equiv eC fun x => by simp [hι]
  have h2 : (Finset.univ.filter fun x => ο x = k).card =
      (Finset.univ.filter fun y => ο' y = eK k).card :=
    Finset.card_equiv eC' fun x => by simp [hο]
  have h3 : (Finset.univ.filter fun x => ι x = k ∧ (ℓ ∘ eC) x = true).card =
      (Finset.univ.filter fun y => ι' y = eK k ∧ ℓ y = true).card :=
    Finset.card_equiv eC fun x => by simp [hι]
  have h4 : (Finset.univ.filter fun x => ο x = k ∧ (ℓ' ∘ eC') x = false).card =
      (Finset.univ.filter fun y => ο' y = eK k ∧ ℓ' y = false).card :=
    Finset.card_equiv eC' fun x => by simp [hο]
  rw [h1, h2, h3, h4, hσ]

/-- A renaming that carries one relation to another carries the generated equivalences. -/
theorem eqvGen_map_iff {α β : Type*} (e : α ≃ β) {r : α → α → Prop} {r' : β → β → Prop}
    (h : ∀ x y, r x y ↔ r' (e x) (e y)) (x y : α) :
    Relation.EqvGen r x y ↔ Relation.EqvGen r' (e x) (e y) := by
  constructor
  · intro hxy
    induction hxy with
    | rel a b hab => exact .rel _ _ ((h a b).1 hab)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  · intro hxy
    suffices ∀ u v, Relation.EqvGen r' u v → Relation.EqvGen r (e.symm u) (e.symm v) by
      simpa using this _ _ hxy
    intro u v huv
    induction huv with
    | rel a b hab => exact .rel _ _ ((h _ _).2 (by simpa using hab))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The renaming `e` of the points of the resolution `s'` of `D'` as those of `s` of `D` carries
every closure by `c` and `a` to that by `a` and `c` and exchanges the end points of the two
lines. -/
structure IsMirror (D : PD (2 * n) (2 * m)) (s : D.State) (D' : PD (2 * m) (2 * n))
    (s' : D'.State) (e : Point D' ≃ Point D) : Prop where
  linked : ∀ (a : Matching n) (c : Matching m) (p q : Point D'),
    Linked D' (closing D' s' c a) p q ↔ Linked D (closing D s a c) (e p) (e q)
  bottom : ∀ j, e (Sum.inl (Sum.inr (Sum.inl j))) = Sum.inl (Sum.inr (Sum.inr j))
  top : ∀ i, e (Sum.inl (Sum.inr (Sum.inr i))) = Sum.inl (Sum.inr (Sum.inl i))

/-- A bijection of the darts that carries arcs to arcs, resolutions to resolutions and exchanges
the lines, with one of the closed components, is a mirror. -/
theorem IsMirror.of_dart {D : PD (2 * n) (2 * m)} {s : D.State} {D' : PD (2 * m) (2 * n)}
    {s' : D'.State} (δ : D'.Crossing × ZMod 4 ≃ D.Crossing × ZMod 4)
    (ε : Fin D'.loops ≃ Fin D.loops)
    (hedge : ∀ x, Sum.map δ Sum.swap (D'.edge x) = D.edge (Sum.map δ Sum.swap x))
    (hsmooth : ∀ z, δ (D'.smooth s' z) = D.smooth s (δ z)) :
    IsMirror D s D' s'
      (Equiv.sumCongr (Equiv.sumCongr δ (Equiv.sumComm _ _)) ε) where
  bottom _ := rfl
  top _ := rfl
  linked a c p q := by
    let η : D'.Dart ≃ D.Dart := Equiv.sumCongr δ (Equiv.sumComm _ _)
    have hc : ∀ x, η (closing D' s' c a x) = closing D s a c (η x) := by
      rintro (z | i | j)
      · exact congrArg Sum.inl (hsmooth z)
      · rfl
      · rfl
    have he : ∀ x, η (D'.edge x) = D.edge (η x) := hedge
    rcases p with x | l <;> rcases q with y | l' <;> try exact Iff.rfl
    show y = D'.edge x ∨ y = closing D' s' c a x ↔
      η y = D.edge (η x) ∨ η y = closing D s a c (η x)
    rw [← he, ← hc, η.injective.eq_iff, η.injective.eq_iff]

/-- The vertical segments are their own mirror image. -/
def verticalMirror (p : ℕ) : Point (vertical p) ≃ Point (vertical p) :=
  Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)) (Equiv.refl _)

/-- The vertical segments are their own mirror image. -/
theorem isMirror_vertical (p : ℕ) :
    IsMirror (vertical p) (verticalState p) (vertical p) (verticalState p) (verticalMirror p) :=
  IsMirror.of_dart (Equiv.refl _) (Equiv.refl _)
    (by rintro (x | i | i) <;> first | exact x.1.elim0 | rfl) fun z => z.1.elim0

/-- The points of the reflected code as points of the code. -/
def reflectPoint (D : PD (2 * n) (2 * m)) : Point D.reflect ≃ Point D :=
  Equiv.sumCongr (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.neg _))
    (Equiv.sumComm _ _)) (Equiv.refl _)

/-- The reflected code is a mirror image of the code, resolution by resolution. -/
theorem isMirror_reflect (D : PD (2 * n) (2 * m)) (s : D.State) :
    IsMirror D s D.reflect s (reflectPoint D) := by
  refine IsMirror.of_dart (D := D) (D' := D.reflect) (s := s) (s' := s) (Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)) (Equiv.refl _)
    (fun x => (PD.reflectDart D.numCrossings (2 * n) (2 * m)).apply_symm_apply
      (D.edge (PD.reflectDart D.numCrossings (2 * n) (2 * m) x))) ?_
  rintro ⟨c, i⟩
  exact (D.smooth_reflect s c i).symm

namespace IsMirror

variable {D : PD (2 * n) (2 * m)} {s : D.State} {D' : PD (2 * m) (2 * n)} {s' : D'.State}
  {e : Point D' ≃ Point D} (h : IsMirror D s D' s' e)

include h in
/-- Mirror images are mirror images of each other. -/
theorem symm : IsMirror D' s' D s e.symm where
  linked c a p q := by rw [h.linked a c, e.apply_symm_apply, e.apply_symm_apply]
  bottom j := by rw [Equiv.symm_apply_eq]; exact (h.top j).symm
  top i := by rw [Equiv.symm_apply_eq]; exact (h.bottom i).symm

/-- The circles of the mirrored closures. -/
def circle (c : Matching m) (a : Matching n) : Circle D' s' c a ≃ Circle D s a c :=
  Quotient.congr e fun p q => eqvGen_map_iff e (h.linked a c) p q

/-- The components of the surfaces between the mirrored closures. -/
def piece (c c' : Matching m) (a a' : Matching n) :
    Piece D' (closing D' s' c a) (closing D' s' c' a') ≃
      Piece D (closing D s a c) (closing D s a' c') :=
  Quotient.congr e fun p q =>
    eqvGen_map_iff e (fun x y => or_congr (h.linked a c x y) (h.linked a' c' x y)) p q

/-- The basis vectors of the mirrored resolution. -/
def gen : Generator D' s' ≃ Generator D s where
  toFun v := ⟨(v.1.2, v.1.1), v.2 ∘ (h.circle v.1.1 v.1.2).symm⟩
  invFun v := ⟨(v.1.2, v.1.1), v.2 ∘ h.circle v.1.2 v.1.1⟩
  left_inv v := Sigma.ext rfl (heq_of_eq (funext fun z => congrArg v.2 (Equiv.symm_apply_apply _ z)))
  right_inv v := Sigma.ext rfl (heq_of_eq (funext fun z => congrArg v.2 (Equiv.apply_symm_apply _ z)))

/-- **A mirror exchanges the two contraction surfaces.** -/
theorem leftSurfaceCoeff_eq (c : Matching m) (a b : Matching n)
    (ℓ₁ : Circle (vertical n) (verticalState n) b a → Bool) (ℓ₂ : Circle D s a c → Bool)
    (ℓ' : Circle D s b c → Bool) :
    leftSurfaceCoeff D' s' c a b (ℓ₁ ∘ (isMirror_vertical n).circle a b) (ℓ₂ ∘ h.circle c a)
        (ℓ' ∘ h.circle c b) = rightSurfaceCoeff D s b a c ℓ₂ ℓ₁ ℓ' := by
  let eC := (Equiv.sumCongr ((isMirror_vertical n).circle a b) (h.circle c a)).trans
    (Equiv.sumComm _ _)
  have hlab : Sum.elim (ℓ₁ ∘ (isMirror_vertical n).circle a b) (ℓ₂ ∘ h.circle c a) =
      Sum.elim ℓ₂ ℓ₁ ∘ eC := by
    funext x
    rcases x with x | x <;> rfl
  unfold leftSurfaceCoeff rightSurfaceCoeff
  simp only []
  rw [hlab]
  refine surfaceCoeff_relabel eC (h.circle c b) (h.piece c c a b) ?_ ?_ ?_ _ _
  · rintro (x | x)
    · refine Quotient.inductionOn x fun p => ?_
      rcases p with (p | i | i) | l
      · exact p.1.elim0
      · exact congrArg (Quotient.mk _) (h.top i).symm
      · exact congrArg (Quotient.mk _) (h.top i).symm
      · exact l.elim0
    · exact Quotient.inductionOn x fun p => rfl
  · exact fun x => Quotient.inductionOn x fun p => rfl
  · intro k
    refine Quotient.inductionOn k fun p => congrArg (· / 2) ?_
    refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
    rw [← (h.piece c c a b).apply_eq_iff_eq]
    exact iff_of_eq (congrArg (fun z => Quotient.mk _ z = _) (h.top i).symm)

/-- A mirror exchanges the two actions on basis vectors. -/
theorem leftCoeff_eq (x : Generator (vertical n) (verticalState n)) (v w : Generator D' s') :
    leftCoeff D' s' x v w =
      rightCoeff D s (h.gen v) ((isMirror_vertical n).gen x) (h.gen w) := by
  obtain ⟨⟨a, b⟩, ℓ₁⟩ := x
  obtain ⟨⟨c, a'⟩, ℓ₂⟩ := v
  obtain ⟨⟨c', b'⟩, ℓ'⟩ := w
  show (if e₁ : a' = a ∧ c' = c ∧ b' = b then _ else 0) =
    if e₂ : a = a' ∧ b' = b ∧ c' = c then _ else 0
  by_cases e₁ : a' = a ∧ c' = c ∧ b' = b
  · obtain ⟨rfl, rfl, rfl⟩ := e₁
    rw [dif_pos ⟨rfl, rfl, rfl⟩, dif_pos ⟨rfl, rfl, rfl⟩]
    refine Eq.trans ?_ (h.leftSurfaceCoeff_eq c' a' b' _ _ _)
    congr 1 <;> funext z <;> simp only [gen, Function.comp_apply] <;>
      exact congrArg _ (Equiv.symm_apply_apply _ z).symm
  · rw [dif_neg e₁]
    have e₂ : ¬(a = a' ∧ b' = b ∧ c' = c) := fun e => e₁ ⟨e.1.symm, e.2.2, e.2.1⟩
    rw [dif_neg e₂]

/-- **A mirror exchanges the two actions.** -/
theorem leftMul_eq (x : Generator (vertical n) (verticalState n) → ℤ) (v : Generator D s → ℤ) :
    leftMul D' s' (x ∘ (isMirror_vertical n).gen) (v ∘ h.gen) = rightMul D s v x ∘ h.gen := by
  funext w
  show ∑ p, ∑ q, x ((isMirror_vertical n).gen p) * v (h.gen q) * leftCoeff D' s' p q w =
    ∑ q, ∑ p, v q * x p * rightCoeff D s q p (h.gen w)
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv h.gen _ _ fun q =>
    Fintype.sum_equiv (isMirror_vertical n).gen _ _ fun p => ?_
  rw [h.leftCoeff_eq, mul_comm (v _)]

end IsMirror

/-- Reflection reverses the product of the arc algebra. -/
theorem mul_comp_mirror (x y : ArcAlgebra n) :
    (show ArcAlgebra n from (y * x : ArcAlgebra n) ∘ (isMirror_vertical n).gen) =
      (show ArcAlgebra n from x ∘ (isMirror_vertical n).gen) *
        (show ArcAlgebra n from y ∘ (isMirror_vertical n).gen) :=
  (((isMirror_vertical n).leftMul_eq x y).trans
    (congrArg (· ∘ (isMirror_vertical n).gen) (rightMul_vertical (m := n) y x))).symm

end KhovanovArc
