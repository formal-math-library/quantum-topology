import Canon.Lemmas.Jacobi.InsertAssoc
import Canon.Lemmas.Jacobi.ConnSum

/-!
# Opening a closed diagram at a vertex

Removing a trivalent vertex `v` from a diagram without legs leaves a diagram with three legs, the
former half-edges of `v`. After alternation over the six orders of the legs, its class does not
depend on the vertex inside a connected diagram, and respects renaming, AS and IHX of the closed
diagram: the opening is a linear map from the space of closed diagrams to the space of diagrams
with three legs. It undoes, up to the alternation, the closing of the three legs by a new vertex.
This is the map used in Chmutov–Duzhin–Mostovoy, 7.6.4, to compare Vogel's algebra with the
closed connected diagrams.

Closing the three legs of a diagram by a new vertex commutes with insertion at a vertex, and
inserting `U` at the new vertex of the closure of `E` is symmetric in `U` and `E`: both are the
two diagrams glued along their legs.
-/

noncomputable section

namespace Jacobi

open Equiv

namespace Diagram

variable {V V' Z : Type*} [DecidableEq V]

/-- The half-edges of a diagram without legs, with the three half-edges at the vertex `v` turned
into legs. -/
def openEquiv (v : V) : HalfEdge V Empty ≃ HalfEdge {u : V // u ≠ v} (Fin 3) where
  toFun
    | Sum.inl (u, k) => if h : u = v then Sum.inr k else Sum.inl (⟨u, h⟩, k)
    | Sum.inr e => e.elim
  invFun
    | Sum.inl (u, k) => Sum.inl (u.1, k)
    | Sum.inr k => Sum.inl (v, k)
  left_inv := by
    rintro (⟨u, k⟩ | e)
    · by_cases h : u = v
      · subst h; simp
      · simp [h]
    · exact e.elim
  right_inv := by
    rintro (⟨u, k⟩ | k)
    · simp [u.2]
    · simp

/-- The half-edges at the removed vertex become the legs. -/
theorem openEquiv_self (v : V) (k : Fin 3) : openEquiv v (Sum.inl (v, k)) = Sum.inr k := by
  simp [openEquiv]

/-- The half-edges at the other vertices are kept. -/
theorem openEquiv_of_ne {u v : V} (h : u ≠ v) (k : Fin 3) :
    openEquiv v (Sum.inl (u, k)) = Sum.inl (⟨u, h⟩, k) := by
  simp [openEquiv, h]

/-- The diagram with three legs obtained from a diagram without legs by removing the vertex `v`:
the leg `k` is the former half-edge `(v, k)`. -/
def openAt (D : Diagram V Empty) (v : V) : Diagram {u : V // u ≠ v} (Fin 3) :=
  D.map (openEquiv v)

/-- Opening commutes with renaming the vertices. -/
theorem openAt_relabel [DecidableEq V'] (D : Diagram V Empty) (f : V ≃ V') (v : V) :
    (D.relabel f).openAt (f v) = (D.openAt v).relabel (subtypeNeEquiv f v) := by
  rw [openAt, openAt, relabel, relabel, map_map, map_map]
  congr 1
  ext x
  rcases x with ⟨u, k⟩ | e
  · by_cases h : u = v
    · subst h
      simp only [Equiv.trans_apply, vertexEquiv_inl, openEquiv_self]
      rfl
    · simp only [Equiv.trans_apply, vertexEquiv_inl, openEquiv_of_ne h,
        openEquiv_of_ne (f.injective.ne h)]
      rfl
  · exact e.elim

/-- A transposition of two half-edges becomes, after opening, the transposition of the
corresponding half-edges. -/
theorem openAt_conj_swap (D : Diagram V Empty) (v : V) (a b : HalfEdge V Empty) :
    (D.conj (swap a b)).openAt v = (D.openAt v).conj (swap (openEquiv v a) (openEquiv v b)) :=
  map_conj_swap _ a b D

end Diagram

section alt

variable (R : Type*) [CommRing R]

/-- The alternating sum over the six orders of the three legs. -/
def altLegs : Space R (Fin 3) →ₗ[R] Space R (Fin 3) :=
  ∑ σ : Perm (Fin 3), Perm.sign σ • Space.relabelLegs R σ

variable {R}

/-- The alternating sum of an element, written out. -/
theorem altLegs_apply (x : Space R (Fin 3)) :
    altLegs R x = ∑ σ : Perm (Fin 3), Perm.sign σ • Space.relabelLegs R σ x := by
  rw [altLegs, LinearMap.sum_apply]
  rfl

/-- The alternating sum of a renaming of the legs is the alternating sum, up to the sign. -/
theorem altLegs_relabelLegs (τ : Perm (Fin 3)) (x : Space R (Fin 3)) :
    altLegs R (Space.relabelLegs R τ x) = Perm.sign τ • altLegs R x := by
  rw [altLegs_apply, altLegs_apply, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  rw [Space.relabelLegs_relabelLegs, Equiv.coe_mulRight, smul_smul, Perm.sign_mul,
    ← mul_assoc, mul_comm (Perm.sign τ), mul_assoc, Int.units_mul_self, mul_one]
  rfl

/-- The alternating sum changes sign under a transposition of two legs. -/
theorem altLegs_relabelLegs_swap {i j : Fin 3} (hij : i ≠ j) (x : Space R (Fin 3)) :
    altLegs R (Space.relabelLegs R (swap i j) x) = - altLegs R x := by
  rw [altLegs_relabelLegs, Perm.sign_swap hij, Units.neg_smul, one_smul]

/-- On an element on which the permutations of the legs act by their sign, the alternating sum
is multiplication by `6`. -/
theorem altLegs_of_sign {u : Space R (Fin 3)}
    (hσ : ∀ σ : Perm (Fin 3), Space.relabelLegs R σ u = Perm.sign σ • u) :
    altLegs R u = (6 : R) • u := by
  rw [altLegs_apply]
  have : ∀ σ : Perm (Fin 3), Perm.sign σ • Space.relabelLegs R σ u = u := fun σ => by
    rw [hσ, smul_smul, Int.units_mul_self, one_smul]
  rw [Finset.sum_congr rfl fun σ _ => this σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul R]
  norm_num [Nat.factorial]

end alt

namespace Diagram

section legs

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {V L : Type*} [DecidableEq V]
  [DecidableEq L] [Fintype V] [Fintype L]

/-- The Kirchhoff law at the legs: moving a loop vertex `n` onto the edges of all the legs gives
classes with sum zero. -/
theorem kirchhoff_legs (B : Diagram V L) {n : V}
    (hloop : B.pair (Sum.inl (n, 1)) = Sum.inl (n, 2)) :
    ∑ l : L, (B.conj (swap (Sum.inr l) (Sum.inl (n, 2)))).cls R = 0 := by
  classical
  set term : HalfEdge V L → Space R L := fun h => (B.conj (swap h (Sum.inl (n, 2)))).cls R
    with hterm
  have hloop' : B.pair (Sum.inl (n, 2)) = Sum.inl (n, 1) := by rw [← hloop, B.pair_pair]
  -- the edges other than the loop cancel
  set T : Finset (HalfEdge V L) :=
    Finset.univ.filter fun h => h ≠ Sum.inl (n, 1) ∧ h ≠ Sum.inl (n, 2) with hT
  have h1 : ∑ h ∈ T, term h = 0 := by
    refine kirchhoff_sum B hloop T (fun h hh => ?_) (by simp [hT]) (by simp [hT])
    rw [hT, Finset.mem_filter] at hh ⊢
    refine ⟨Finset.mem_univ _, fun h' => hh.2.2 ?_, fun h' => hh.2.1 ?_⟩
    · rw [← B.pair_pair h, h', hloop]
    · rw [← B.pair_pair h, h', hloop']
  have h2 : ∑ h, term h = term (Sum.inl (n, 1)) + term (Sum.inl (n, 2)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun h => h ≠ Sum.inl (n, 1) ∧ h ≠ Sum.inl (n, 2)), ← hT, h1, zero_add]
    have : (Finset.univ.filter fun h : HalfEdge V L =>
        ¬ (h ≠ Sum.inl (n, 1) ∧ h ≠ Sum.inl (n, 2))) = {Sum.inl (n, 1), Sum.inl (n, 2)} := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    rw [this, Finset.sum_pair (by simp)]
  -- the three half-edges of each vertex other than `n` cancel
  have h3 : ∑ h, term h = (term (Sum.inl (n, 0)) + term (Sum.inl (n, 1)) + term (Sum.inl (n, 2)))
      + ∑ l : L, term (Sum.inr l) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    rw [Finset.sum_eq_single n (fun v _ hv => kirchhoff_vertex B hloop hv)
      (fun h => absurd (Finset.mem_univ n) h), Fin.sum_univ_three]
  have h4 : term (Sum.inl (n, 0)) = 0 := by
    rw [hterm]
    simp only
    rw [cls_swap_slots _ _ (by decide), cls_eq_zero_of_loop B hloop, neg_zero]
  rw [h3, h4, zero_add] at h2
  exact add_eq_left.mp h2

end legs

section openCls

variable (R : Type*) [CommRing R] {V V' : Type*} [DecidableEq V] [Fintype V]

/-- The alternating sum of the classes of the diagram opened at the vertex `v`. -/
def openCls (D : Diagram V Empty) (v : V) : Space R (Fin 3) :=
  altLegs R ((D.openAt v).cls R)

variable {R}

/-- The opening commutes with renaming the vertices. -/
theorem openCls_relabel [DecidableEq V'] [Fintype V'] (D : Diagram V Empty) (f : V ≃ V')
    (v : V) : openCls R (D.relabel f) (f v) = openCls R D v := by
  rw [openCls, openCls, openAt_relabel, cls_relabel]

/-- AS for the opening, at any vertex. -/
theorem openCls_conj_swap_slots (D : Diagram V Empty) (v w : V) {i j : Fin 3} (hij : i ≠ j) :
    openCls R (D.conj (swap (Sum.inl (w, i)) (Sum.inl (w, j)))) v = - openCls R D v := by
  rw [openCls, openCls, openAt_conj_swap]
  by_cases hw : w = v
  · subst hw
    rw [openEquiv_self, openEquiv_self]
    have : (D.openAt w).conj (swap (Sum.inr i) (Sum.inr j)) =
        (D.openAt w).relabelLegs (swap i j) := by
      rw [← Equiv.Perm.sumCongr_refl_swap]
      rfl
    rw [this, cls_relabelLegs, altLegs_relabelLegs_swap hij]
  · rw [openEquiv_of_ne hw, openEquiv_of_ne hw, cls_swap_slots _ _ hij, map_neg]

/-- The Kirchhoff law at the removed vertex. -/
theorem openCls_kirchhoff [Invertible (2 : R)] (D : Diagram V Empty) {v n : V} (hvn : v ≠ n)
    (hloop : D.pair (Sum.inl (n, 1)) = Sum.inl (n, 2)) :
    ∑ l : Fin 3, openCls R (D.conj (swap (Sum.inl (v, l)) (Sum.inl (n, 2)))) v = 0 := by
  have hloop' : (D.openAt v).pair (Sum.inl (⟨n, hvn.symm⟩, 1)) = Sum.inl (⟨n, hvn.symm⟩, 2) := by
    have := map_pair_apply (openEquiv v) D (Sum.inl (n, 1))
    rwa [hloop, openEquiv_of_ne hvn.symm, openEquiv_of_ne hvn.symm] at this
  have := kirchhoff_legs (R := R) (D.openAt v) hloop'
  simp only [openCls, openAt_conj_swap, openEquiv_self, openEquiv_of_ne hvn.symm]
  rw [← map_sum, this, map_zero]

/-- IHX for the opening, away from the removed vertex. -/
theorem openCls_ihx_of_ne (D : Diagram V Empty) {v w x : V} (hvw : v ≠ w) (hv : v ≠ x)
    (hw : w ≠ x) (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    openCls R D x =
      openCls R (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) x +
        openCls R (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) x := by
  simp only [openCls, openAt_conj_swap, openEquiv_of_ne hv, openEquiv_of_ne hw]
  rw [← map_add]
  congr 1
  refine cls_ihx _ (fun h' => hvw (by simpa using h')) ?_
  have := map_pair_apply (openEquiv x) D (Sum.inl (v, 0))
  rwa [h, openEquiv_of_ne hv, openEquiv_of_ne hw] at this

/-- The opening does not depend on the vertex inside a connected component. -/
theorem openCls_eq_of_linked [Invertible (2 : R)] (D : Diagram V Empty) {v w : V}
    (h : D.Linked (Sum.inl v) (Sum.inl w)) : openCls R D v = openCls R D w :=
  marked_eq_of_linked Space.eq_zero_of_add_self (fun D v => openCls R D v)
    (fun D f v => openCls_relabel D f v)
    (fun D v w _ _ hij => openCls_conj_swap_slots D v w hij)
    (fun D _ _ hvn hloop => openCls_kirchhoff D hvn hloop) D h

/-- IHX for the opening, at any vertex. -/
theorem openCls_ihx [Invertible (2 : R)] (D : Diagram V Empty) {v w : V} (hvw : v ≠ w)
    (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (x : V) :
    openCls R D x =
      openCls R (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) x +
        openCls R (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) x := by
  have hw : openCls R D w =
      openCls R (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) w +
        openCls R (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) w :=
    marked_ihx (fun D v => openCls R D v)
      (fun D v w _ _ hij => openCls_conj_swap_slots D v w hij)
      (fun D _ _ hvn hloop => openCls_kirchhoff D hvn hloop) D hvw h
  have hl : ∀ D' : Diagram V Empty, D'.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) →
      openCls R D' v = openCls R D' w := fun D' h' => by
    refine openCls_eq_of_linked D' ?_
    have := D'.linked_pair (Sum.inl (v, 0))
    rwa [h'] at this
  by_cases hxw : w = x
  · subst hxw
    exact hw
  by_cases hxv : v = x
  · subst hxv
    rw [hl D h, hl _ (conj_swap_pair_zero h (by decide) (by decide)),
      hl _ (conj_swap_pair_zero h (by decide) (by decide))]
    exact hw
  · exact openCls_ihx_of_ne D hvw hxv hxw h

end openCls

end Diagram

section openMap

variable (R : Type*) [CommRing R]

open Classical in
/-- The opening of a diagram on a standard vertex set at its first vertex, when the diagram is
connected; zero otherwise. -/
def openFirst : ∀ n : ℕ, Diagram (Fin n) Empty → Space R (Fin 3)
  | 0, _ => 0
  | _ + 1, D => if D.Connected then D.openCls R 0 else 0

variable {R} [Invertible (2 : R)]

/-- On a connected diagram the opening at the first vertex is the opening at any vertex. -/
theorem openFirst_eq (n : ℕ) (D : Diagram (Fin n) Empty) (hD : D.Connected) (v : Fin n) :
    openFirst R n D = D.openCls R v := by
  cases n with
  | zero => exact v.elim0
  | succ m =>
    rw [openFirst, if_pos hD]
    exact Diagram.openCls_eq_of_linked D (hD.2 _ _)

/-- The opening at the first vertex respects renaming of the vertices. -/
theorem openFirst_relabel (n : ℕ) (D : Diagram (Fin n) Empty) (e : Perm (Fin n)) :
    openFirst R n (D.relabel e) = openFirst R n D := by
  cases n with
  | zero => rfl
  | succ m =>
    by_cases hD : D.Connected
    · rw [openFirst_eq _ _ (hD.relabel e) (e 0), openFirst_eq _ _ hD 0,
        Diagram.openCls_relabel]
    · rw [openFirst, openFirst, if_neg hD,
        if_neg (fun h => hD ((Diagram.connected_relabel_iff e).mp h))]

/-- The opening at the first vertex respects AS. -/
theorem openFirst_swap_slots (n : ℕ) (D : Diagram (Fin n) Empty) (v : Fin n) (i j : Fin 3)
    (hij : i ≠ j) :
    openFirst R n (D.conj (swap (Sum.inl (v, i)) (Sum.inl (v, j)))) = - openFirst R n D := by
  cases n with
  | zero => exact v.elim0
  | succ m =>
    by_cases hD : D.Connected
    · rw [openFirst_eq _ _ (hD.conj_swap_slots v i j) 0, openFirst_eq _ _ hD 0,
        Diagram.openCls_conj_swap_slots D 0 v hij]
    · rw [openFirst, openFirst, if_neg hD,
        if_neg (fun h => hD ((Diagram.connected_conj_swap_slots_iff v i j).mp h)), neg_zero]

/-- The opening at the first vertex respects IHX. -/
theorem openFirst_ihx (n : ℕ) (D : Diagram (Fin n) Empty) (v w : Fin n) (hvw : v ≠ w)
    (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    openFirst R n D =
      openFirst R n (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) +
        openFirst R n (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
  cases n with
  | zero => exact v.elim0
  | succ m =>
    by_cases hD : D.Connected
    · rw [openFirst_eq _ _ hD 0,
        openFirst_eq _ _ (hD.conj_swap_ihx h (by decide) (by decide)) 0,
        openFirst_eq _ _ (hD.conj_swap_ihx h (by decide) (by decide)) 0]
      exact Diagram.openCls_ihx D hvw h 0
    · rw [openFirst, openFirst, openFirst, if_neg hD,
        if_neg (fun h' => hD ((Diagram.connected_conj_swap_ihx_iff h (by decide)
          (by decide)).mp h')),
        if_neg (fun h' => hD ((Diagram.connected_conj_swap_ihx_iff h (by decide)
          (by decide)).mp h')), add_zero]

variable (R)

/-- The opening of closed diagrams, as a linear map to the space of diagrams with three legs: a
connected diagram goes to the alternating sum of the diagram with one vertex removed; a diagram
that is not connected goes to zero. -/
def openMap : Space R Empty →ₗ[R] Space R (Fin 3) :=
  Space.lift (openFirst R) openFirst_relabel openFirst_swap_slots openFirst_ihx

variable {R}

/-- The opening of the class of a connected diagram is computed at any of its vertices. -/
theorem openMap_cls {V : Type*} [Fintype V] [DecidableEq V] (D : Diagram V Empty)
    (hD : D.Connected) (v : V) : openMap R (D.cls R) = D.openCls R v := by
  rw [Diagram.cls, openMap, Space.lift_of,
    openFirst_eq _ _ (hD.relabel _) (Fintype.equivFin V v), Diagram.openCls_relabel]

end openMap

namespace Diagram

variable {Z Z' : Type*}

/-- The half-edges of a diagram with three legs, the legs turned into the three half-edges of a
new trivalent vertex `none`. -/
def closeEquiv (Z : Type*) : HalfEdge Z (Fin 3) ≃ HalfEdge (Option Z) Empty where
  toFun
    | Sum.inl (z, k) => Sum.inl (some z, k)
    | Sum.inr k => Sum.inl (none, k)
  invFun
    | Sum.inl (some z, k) => Sum.inl (z, k)
    | Sum.inl (none, k) => Sum.inr k
    | Sum.inr e => e.elim
  left_inv := by rintro (⟨z, k⟩ | k) <;> rfl
  right_inv := by rintro (⟨_ | z, k⟩ | e) <;> first | rfl | exact e.elim

/-- The diagram without legs obtained from a diagram with three legs by joining the legs to a
new trivalent vertex `none`: the leg `k` becomes the half-edge `(none, k)`. -/
def close (U : Diagram Z (Fin 3)) : Diagram (Option Z) Empty :=
  U.map (closeEquiv Z)

/-- Closing commutes with renaming the vertices. -/
theorem close_relabel (U : Diagram Z (Fin 3)) (f : Z ≃ Z') :
    (U.relabel f).close = U.close.relabel (Equiv.optionCongr f) := by
  rw [close, close, relabel, relabel, map_map, map_map]
  congr 1
  ext x
  rcases x with ⟨z, k⟩ | k <;> rfl

/-- A transposition of two half-edges becomes, after closing, the transposition of the
corresponding half-edges. -/
theorem close_conj_swap [DecidableEq Z] (U : Diagram Z (Fin 3)) (a b : HalfEdge Z (Fin 3)) :
    (U.conj (swap a b)).close = U.close.conj (swap (closeEquiv Z a) (closeEquiv Z b)) :=
  map_conj_swap _ a b U

/-- Closing a connected diagram gives a connected diagram. -/
theorem Connected.close {U : Diagram Z (Fin 3)} (hU : U.Connected) : U.close.Connected := by
  have key : ∀ x y : HalfEdge Z (Fin 3),
      U.close.Linked (vertexOf (closeEquiv Z x)) (vertexOf (closeEquiv Z y)) := by
    intro x y
    refine Linked.map (closeEquiv Z) (fun z => map_pair_apply _ _ _) (fun x y hxy => ?_)
      (hU.2 (vertexOf x) (vertexOf y)) x y rfl rfl
    rcases x with ⟨z1, k1⟩ | l1 <;> rcases y with ⟨z2, k2⟩ | l2
    · have : z1 = z2 := by simpa [vertexOf] using hxy
      subst this; exact Linked.refl _ _
    · simp [vertexOf] at hxy
    · simp [vertexOf] at hxy
    · have : l1 = l2 := by simpa [vertexOf] using hxy
      subst this; exact Linked.refl _ _
  have hs : ∀ a : Option Z ⊕ Empty, ∃ x : HalfEdge Z (Fin 3), vertexOf (closeEquiv Z x) = a := by
    rintro ((_ | z) | e)
    · exact ⟨Sum.inr 0, rfl⟩
    · exact ⟨Sum.inl (z, 0), rfl⟩
    · exact e.elim
  refine ⟨⟨Sum.inl none⟩, fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := hs a
  obtain ⟨y, rfl⟩ := hs b
  exact key x y

/-- The vertices of a closed diagram other than the new one are the old ones. -/
def someEquiv (Z : Type*) : Z ≃ {a : Option Z // a ≠ none} where
  toFun z := ⟨some z, by simp⟩
  invFun
    | ⟨some z, _⟩ => z
    | ⟨none, h⟩ => absurd rfl h
  left_inv _ := rfl
  right_inv := by
    rintro ⟨_ | z, h⟩
    · exact absurd rfl h
    · rfl

/-- Opening a closed diagram at the new vertex gives the diagram back. -/
theorem close_openAt [DecidableEq Z] (U : Diagram Z (Fin 3)) :
    U.close.openAt none = U.relabel (someEquiv Z) := by
  rw [openAt, close, relabel, map_map]
  congr 1
  ext x
  rcases x with ⟨z, k⟩ | k
  · exact openEquiv_of_ne (v := (none : Option Z)) (u := some z) (by simp) k
  · exact openEquiv_self (none : Option Z) k

end Diagram

section closeMap

variable (R : Type*) [CommRing R]

/-- The closing of diagrams with three legs by a new trivalent vertex, as a linear map to the
space of diagrams without legs. -/
def closeMap : Space R (Fin 3) →ₗ[R] Space R Empty :=
  Space.lift (fun _ U => U.close.cls R)
    (fun n U f => by rw [Diagram.close_relabel, Diagram.cls_relabel])
    (fun n U v i j hij => by
      rw [Diagram.close_conj_swap]
      exact Diagram.cls_swap_slots _ _ hij)
    (fun n U v w hvw h => by
      rw [Diagram.close_conj_swap, Diagram.close_conj_swap]
      refine Diagram.cls_ihx _ (fun h' => hvw (by simpa using h')) ?_
      have := Diagram.map_pair_apply (Diagram.closeEquiv _) U (Sum.inl (v, 0))
      rwa [h] at this)

variable {R}

/-- The closing of the class of a diagram on a standard vertex set. -/
theorem closeMap_of (n : ℕ) (U : Diagram (Fin n) (Fin 3)) :
    closeMap R (Space.of R n U) = U.close.cls R :=
  Space.lift_of _ _ _ _ n U

/-- The closing of the class of a diagram is the class of the closed diagram. -/
theorem closeMap_cls {Z : Type*} [Fintype Z] (U : Diagram Z (Fin 3)) :
    closeMap R (U.cls R) = U.close.cls R := by
  rw [Diagram.cls, closeMap_of, Diagram.close_relabel, Diagram.cls_relabel]

/-- Opening after closing is the alternating sum over the orders of the legs, on the connected
part. -/
theorem openMap_closeMap [Invertible (2 : R)] {x : Space R (Fin 3)}
    (hx : x ∈ connSubmodule R (Fin 3)) : openMap R (closeMap R x) = altLegs R x := by
  refine Submodule.span_induction (p := fun x _ => openMap R (closeMap R x) = altLegs R x)
    ?_ ?_ ?_ ?_ hx
  · rintro x ⟨n, U, hU, rfl⟩
    rw [closeMap_of, openMap_cls _ hU.close none, Diagram.openCls, Diagram.close_openAt,
      Diagram.cls_relabel, Diagram.cls_fin]
  · simp
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy, map_add]
  · intro r x _ hx
    rw [map_smul, map_smul, hx, map_smul]

end closeMap

end Jacobi

namespace Jacobi

open Equiv

namespace Diagram

variable {V W Z L : Type*}

section inner

variable [DecidableEq V]

/-- The half-edges of the inserted diagram `E` inside the insertion at the vertex `v` of `D`: a
half-edge at a vertex of `E` is kept, a leg of `E` becomes the end of the partner in `D` of the
half-edge of `v` it replaces. -/
def replaceVertexInner (D : Diagram V L) (v : V) (E : Diagram W (Fin 3))
    (x : HalfEdge (W ⊕ {u : V // u ≠ v}) L) :
    HalfEdge W (Fin 3) → HalfEdge (W ⊕ {u : V // u ≠ v}) L
  | Sum.inl (w, i) => Sum.inl (Sum.inl w, i)
  | Sum.inr l => replaceVertexEnd v E x (D.pair (Sum.inl (v, l)))

/-- In the insertion the half-edges of the inserted diagram are paired as in it. -/
theorem replaceVertex_pair_replaceVertexInner (D : Diagram V L) (v : V) {E : Diagram W (Fin 3)}
    (hE : E.LegsOnVertices) (x : HalfEdge (W ⊕ {u : V // u ≠ v}) L) (s : HalfEdge W (Fin 3)) :
    (D.replaceVertex v E hE).pair (replaceVertexInner D v E x s) = replaceVertexInner D v E x (E.pair s) := by
  rcases s with ⟨w, i⟩ | l
  · rcases hp : E.pair (Sum.inl (w, i)) with ⟨w', i'⟩ | l
    · exact replaceVertex_pair_of_vertex D v hE hp
    · have h1 : replaceVertexEnd (L := L) v E x (Sum.inl (v, l)) = Sum.inl (Sum.inl w, i) :=
        replaceVertexEnd_self _ _ _ ((E.pair_eq_iff).mp hp).symm
      change (D.replaceVertex v E hE).pair (Sum.inl (Sum.inl w, i)) =
        replaceVertexEnd v E x (D.pair (Sum.inl (v, l)))
      rw [← h1, replaceVertex_pair_replaceVertexEnd D v hE x x]
  · obtain ⟨⟨w, i⟩, hp⟩ := hE l
    change (D.replaceVertex v E hE).pair (replaceVertexEnd v E x (D.pair (Sum.inl (v, l)))) =
      replaceVertexInner D v E x (E.pair (Sum.inr l))
    rw [replaceVertex_pair_replaceVertexEnd D v hE x x, D.pair_pair, hp, replaceVertexEnd_self _ _ _ hp]
    rfl

end inner

/-- In the closure the half-edges are paired as before. -/
theorem close_pair_apply (U : Diagram Z (Fin 3)) (x : HalfEdge Z (Fin 3)) :
    U.close.pair (closeEquiv Z x) = closeEquiv Z (U.pair x) :=
  map_pair_apply _ _ _

section close

variable [DecidableEq W]

/-- The vertices of the closure of an insertion, listed in two ways. -/
def closeInsertEquiv (y : W) (Z : Type*) :
    Option (Z ⊕ {w : W // w ≠ y}) ≃ Z ⊕ {a : Option W // a ≠ some y} where
  toFun
    | none => Sum.inr ⟨none, by simp⟩
    | some (Sum.inl z) => Sum.inl z
    | some (Sum.inr w) => Sum.inr ⟨some w.1, fun h => w.2 (Option.some_injective _ h)⟩
  invFun
    | Sum.inl z => some (Sum.inl z)
    | Sum.inr ⟨none, _⟩ => none
    | Sum.inr ⟨some w, h⟩ => some (Sum.inr ⟨w, fun hw => h (by rw [hw])⟩)
  left_inv := by rintro (_ | z | w) <;> rfl
  right_inv := by rintro (z | ⟨_ | w, h⟩) <;> rfl

/-- Closing commutes with insertion at a vertex. -/
theorem close_replaceVertex (E : Diagram W (Fin 3)) (y : W) {U : Diagram Z (Fin 3)}
    (hU : U.LegsOnVertices) :
    ((E.replaceVertex y U hU).close).relabel (closeInsertEquiv y Z) =
      E.close.replaceVertex (some y) U hU := by
  obtain ⟨⟨z0, j0⟩, -⟩ := hU 0
  set x0 : HalfEdge (Z ⊕ {w : W // w ≠ y}) (Fin 3) := Sum.inl (Sum.inl z0, j0) with hx0
  have hend : ∀ (x' : HalfEdge (Z ⊕ {a : Option W // a ≠ some y}) Empty)
      (s : HalfEdge W (Fin 3)), replaceVertexEnd (some y) U x' (closeEquiv W s) =
        vertexEquiv Empty (closeInsertEquiv y Z) (closeEquiv _ (replaceVertexEnd y U x0 s)) := by
    intro x' s
    rcases s with ⟨w, k⟩ | l
    · by_cases hw : w = y
      · subst hw
        obtain ⟨⟨z, j⟩, hk⟩ := hU k
        change replaceVertexEnd (some w) U x' (Sum.inl (some w, k)) = _
        rw [replaceVertexEnd_self _ _ _ hk, replaceVertexEnd_self _ _ _ hk]
        rfl
      · change replaceVertexEnd (some y) U x' (Sum.inl (some w, k)) = _
        rw [replaceVertexEnd_of_ne _ _ _ hw,
          replaceVertexEnd_of_ne _ _ _ (fun h => hw (Option.some_injective _ h))]
        rfl
    · change replaceVertexEnd (some y) U x' (Sum.inl (none, l)) = _
      rw [replaceVertexEnd_of_ne _ _ _ (by simp)]
      rfl
  refine eq_replaceVertex _ (some y) hU _ (fun x' t => ?_) (fun z j z' j' h => ?_)
  · obtain ⟨s, rfl⟩ := (closeEquiv W).surjective t
    rw [hend, relabel, map_pair_apply, close_pair_apply,
      replaceVertex_pair_replaceVertexEnd E y hU x0 x0, close_pair_apply, hend]
  · have h1 := map_pair_apply (vertexEquiv Empty (closeInsertEquiv y Z))
      (E.replaceVertex y U hU).close (closeEquiv _ (Sum.inl (Sum.inl z, j)))
    rw [close_pair_apply, replaceVertex_pair_of_vertex E y hU h] at h1
    exact h1

end close

section glue

variable [DecidableEq W] [DecidableEq Z]

/-- The vertices of two diagrams glued along their legs, listed in two ways. -/
def glueSymmEquiv (W Z : Type*) :
    W ⊕ {a : Option Z // a ≠ none} ≃ Z ⊕ {a : Option W // a ≠ none} where
  toFun
    | Sum.inl w => Sum.inr ⟨some w, by simp⟩
    | Sum.inr ⟨some z, _⟩ => Sum.inl z
    | Sum.inr ⟨none, h⟩ => absurd rfl h
  invFun
    | Sum.inl z => Sum.inr ⟨some z, by simp⟩
    | Sum.inr ⟨some w, _⟩ => Sum.inl w
    | Sum.inr ⟨none, h⟩ => absurd rfl h
  left_inv := by
    rintro (w | ⟨_ | z, h⟩)
    · rfl
    · exact absurd rfl h
    · rfl
  right_inv := by
    rintro (z | ⟨_ | w, h⟩)
    · rfl
    · exact absurd rfl h
    · rfl

/-- Inserting `U` at the new vertex of the closure of `E` and inserting `E` at the new vertex
of the closure of `U` give the same diagram: `E` and `U` glued along their legs. -/
theorem close_replaceVertex_none_symm {E : Diagram W (Fin 3)} (hE : E.LegsOnVertices)
    {U : Diagram Z (Fin 3)} (hU : U.LegsOnVertices) :
    (U.close.replaceVertex none E hE).relabel (glueSymmEquiv W Z) = E.close.replaceVertex none U hU := by
  obtain ⟨⟨w0, i0⟩, -⟩ := hE 0
  set x0 : HalfEdge (W ⊕ {a : Option Z // a ≠ none}) Empty := Sum.inl (Sum.inl w0, i0) with hx0
  set B := U.close.replaceVertex none E hE with hB
  -- the ends of the half-edges of the closure of `E`
  have hend : ∀ (x' : HalfEdge (Z ⊕ {a : Option W // a ≠ none}) Empty)
      (s : HalfEdge W (Fin 3)), replaceVertexEnd none U x' (closeEquiv W s) =
        vertexEquiv Empty (glueSymmEquiv W Z) (replaceVertexInner U.close none E x0 s) := by
    intro x' s
    rcases s with ⟨w, k⟩ | l
    · change replaceVertexEnd none U x' (Sum.inl (some w, k)) = _
      rw [replaceVertexEnd_of_ne _ _ _ (by simp)]
      rfl
    · obtain ⟨⟨z, j⟩, hl⟩ := hU l
      have h1 : U.close.pair (Sum.inl (none, l)) = Sum.inl (some z, j) := by
        have := close_pair_apply U (Sum.inr l)
        rw [hl] at this
        exact this
      change replaceVertexEnd none U x' (Sum.inl (none, l)) =
        vertexEquiv Empty (glueSymmEquiv W Z)
          (replaceVertexEnd none E x0 (U.close.pair (Sum.inl (none, l))))
      rw [replaceVertexEnd_self _ _ _ hl, h1, replaceVertexEnd_of_ne _ _ _ (by simp)]
      rfl
  refine eq_replaceVertex _ none hU _ (fun x' t => ?_) (fun z j z' j' h => ?_)
  · obtain ⟨s, rfl⟩ := (closeEquiv W).surjective t
    rw [hend, relabel, map_pair_apply, hB, replaceVertex_pair_replaceVertexInner U.close none hE x0,
      close_pair_apply, hend]
  · have h1 : U.close.pair (Sum.inl (some z, j)) = Sum.inl (some z', j') := by
      have := close_pair_apply U (Sum.inl (z, j))
      rw [h] at this
      exact this
    have h2 := replaceVertex_pair_replaceVertexEnd U.close none hE x0 x0 (Sum.inl (some z, j))
    rw [h1, replaceVertexEnd_of_ne _ _ _ (by simp), replaceVertexEnd_of_ne _ _ _ (by simp)] at h2
    have h3 := map_pair_apply (vertexEquiv Empty (glueSymmEquiv W Z)) B
      (Sum.inl (Sum.inr ⟨some z, by simp⟩, j))
    rw [hB, h2] at h3
    exact h3

end glue

end Diagram

section maps

variable (R : Type*) [CommRing R]

/-- The gluing of two elements of the space of diagrams with three legs along their legs: the
class of `E` and the class of `U` go to the class of `U` inserted at the new vertex of the
closure of `E`. -/
def glueMap : Space R (Fin 3) →ₗ[R] Space R (Fin 3) →ₗ[R] Space R Empty :=
  Space.lift (fun _ E => Diagram.insertAt R E.close none)
    (fun n E f => by
      rw [Diagram.close_relabel]
      exact Diagram.insertAt_relabel E.close (Equiv.optionCongr f) none)
    (fun n E v i j hij => by
      rw [Diagram.close_conj_swap]
      exact Diagram.insertAt_conj_swap_slots_of_ne E.close (v := none) (w := some v) (by simp)
        hij)
    (fun n E v w hvw h => by
      rw [Diagram.close_conj_swap, Diagram.close_conj_swap]
      refine Diagram.insertAt_ihx_of_ne E.close (v := some v) (w := some w) (x := none)
        (fun h' => hvw (Option.some_injective _ h')) (by simp) (by simp) ?_
      have := Diagram.close_pair_apply E (Sum.inl (v, 0))
      rwa [h] at this)

variable {R}

/-- The gluing with the class of a diagram on a standard vertex set is the insertion at the new
vertex of its closure. -/
theorem glueMap_of (n : ℕ) (E : Diagram (Fin n) (Fin 3)) :
    glueMap R (Space.of R n E) = Diagram.insertAt R E.close none :=
  Space.lift_of _ _ _ _ n E

/-- Closing commutes with the insertion of an element at a vertex. -/
theorem closeMap_insertAt {W : Type*} [Fintype W] [DecidableEq W] (E : Diagram W (Fin 3))
    (y : W) : closeMap R ∘ₗ Diagram.insertAt R E y = Diagram.insertAt R E.close (some y) :=
  Space.hom_ext fun n U => by
    rw [LinearMap.comp_apply, Diagram.insertAt_of, Diagram.insertAt_of]
    by_cases hU : U.LegsOnVertices
    · rw [Diagram.insertCls_of_legsOnVertices _ _ hU, Diagram.insertCls_of_legsOnVertices _ _ hU,
        closeMap_cls, ← Diagram.close_replaceVertex, Diagram.cls_relabel]
    · rw [Diagram.insertCls_of_not_legsOnVertices _ _ hU,
        Diagram.insertCls_of_not_legsOnVertices _ _ hU, map_zero]

/-- The gluing of two connected diagrams along their legs is symmetric. -/
theorem glueMap_of_of {n m : ℕ} {E : Diagram (Fin n) (Fin 3)} {U : Diagram (Fin m) (Fin 3)}
    (hE : E.Connected) (hU : U.Connected) :
    glueMap R (Space.of R n E) (Space.of R m U) = glueMap R (Space.of R m U) (Space.of R n E) := by
  rw [glueMap_of, glueMap_of, Diagram.insertAt_of, Diagram.insertAt_of,
    Diagram.insertCls_of_legsOnVertices _ _ hU.legsOnVertices,
    Diagram.insertCls_of_legsOnVertices _ _ hE.legsOnVertices,
    ← Diagram.close_replaceVertex_none_symm hE.legsOnVertices hU.legsOnVertices, Diagram.cls_relabel]

/-- The gluing along the legs is symmetric on the connected part. -/
theorem glueMap_comm {a b : Space R (Fin 3)} (ha : a ∈ connSubmodule R (Fin 3))
    (hb : b ∈ connSubmodule R (Fin 3)) : glueMap R a b = glueMap R b a := by
  refine Submodule.span_induction (p := fun a _ => glueMap R a b = glueMap R b a) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨n, E, hE, rfl⟩
    refine Submodule.span_induction
      (p := fun b _ => glueMap R (Space.of R n E) b = glueMap R b (Space.of R n E)) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨m, U, hU, rfl⟩
      exact glueMap_of_of hE hU
    · simp
    · intro x y _ _ hx hy
      rw [map_add, map_add, LinearMap.add_apply, hx, hy]
    · intro r x _ hx
      rw [map_smul, map_smul, LinearMap.smul_apply, hx]
  · simp
  · intro x y _ _ hx hy
    rw [map_add, map_add, LinearMap.add_apply, hx, hy]
  · intro r x _ hx
    rw [map_smul, map_smul, LinearMap.smul_apply, hx]

end maps

end Jacobi
