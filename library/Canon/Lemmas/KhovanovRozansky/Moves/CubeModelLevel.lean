import Canon.Lemmas.KhovanovRozansky.Moves.SoergelMoves

/-!
# A level of a braid on top of a free model by a cube of quotients

A level of a braid diagram is a crossing of two neighbouring strands with arcs at all the other
positions.  On top of a model of a complex of graded bimodules by a cube of quotients
(`KhovanovRozansky.CubeModel`) that is free over a set of variables, the crossing is one of the
functors `Fp`, `Fm` and each arc renames a top variable; the result is a free model over the
cube of the level, whose vertices are those of the old cube with the resolution of the crossing.

## Main definitions

* `KhovanovRozansky.QuotientCube.addIdeal`: a cube with one more ideal added at every vertex.
* `KhovanovRozansky.QuotientCube.congr`: a cube with its vertices renamed along a bijection.
* `KhovanovRozansky.QuotientCube.level`: the cube of a crossing and of arcs at the other
  positions on top of a cube.

## Main results

* `KhovanovRozansky.CubeModel.IsFree.reindex`: a free model stays free over an equal cube with
  reindexed vertices.
* `KhovanovRozansky.CubeModel.exists_isFree_arcs`: arcs on top of a set of strands.
* `KhovanovRozansky.CubeModel.exists_isFree_level`: a level of a braid on top of a free model.
-/

open MvPolynomial MatrixFactorization Soergel Soergel.BimoduleComplex

namespace KhovanovRozansky

variable {m : ℕ} {ι T T' : Type}

namespace QuotientCube

/-- A cube of quotients with one more ideal added at every vertex. -/
noncomputable def addIdeal (C : QuotientCube ι T) (J : Ideal (MvPolynomial ι ℚ)) :
    QuotientCube ι T where
  I t := C.I t ⊔ J
  deg := C.deg
  shift := C.shift
  coef := C.coef
  coef_mem t u p hp := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hp
    rw [mul_add]
    exact add_mem (Ideal.mem_sup_left (C.coef_mem t u a ha))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hb))
  coef_eq_zero := C.coef_eq_zero

/-- A cube of quotients with its vertices renamed along a bijection. -/
def congr (C : QuotientCube ι T) (e : T ≃ T') : QuotientCube ι T' where
  I t' := C.I (e.symm t')
  deg t' := C.deg (e.symm t')
  shift t' := C.shift (e.symm t')
  coef t' u' := C.coef (e.symm t') (e.symm u')
  coef_mem _ _ p hp := C.coef_mem _ _ p hp
  coef_eq_zero _ _ h := C.coef_eq_zero _ _ h

/-- The cube of a crossing of the strands `i`, `j` with arcs at the other positions, on top of
a cube: the new top variables are `new`, the old ones `top`. -/
noncomputable def level [DecidableEq T] (C : QuotientCube ι T) (n : ℕ) (s : Bool) (i j : Fin m)
    (top new : Fin m → ι) : QuotientCube ι (T × Bool) :=
  (C.tensor (crossing n s (new i) (new j) (top j) (top i))).addIdeal
    (Ideal.span ((fun p => (X (new p) - X (top p) : MvPolynomial ι ℚ)) '' {p | p ≠ i ∧ p ≠ j}))

end QuotientCube

namespace CubeModel

variable [Fintype T] [DecidableEq T] {Y : BimoduleComplex ℚ m} {C : QuotientCube ι T}
  {top bot : Fin m → ι} {a₀ b₀ : ℤ} {live : Set ι}

/-- The quotient map between the quotients by two equal ideals is injective. -/
private theorem factor_injective {I J : Ideal (MvPolynomial ι ℚ)} (h : I = J) :
    Function.Injective (Ideal.Quotient.factor (le_of_eq h)) := by
  subst h
  intro x y hxy
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact hxy

/-- A free model stays free over an equal cube with reindexed vertices. -/
theorem IsFree.reindex [Fintype T'] [DecidableEq T'] {M : CubeModel Y C top bot a₀ b₀}
    (h : M.IsFree live) (e : T ≃ T') (C' : QuotientCube ι T') (hI : ∀ t, C'.I (e t) = C.I t)
    (hdeg : ∀ t, C'.deg (e t) = C.deg t) (hshift : ∀ t, C'.shift (e t) = C.shift t)
    (hcoef : ∀ t u, C'.coef (e t) (e u) = C.coef t u) :
    (M.reindex e C' hI hdeg hshift hcoef).IsFree live := by
  refine ⟨fun t' => ?_, fun u t' => ?_, fun u v huv => ?_, fun t' A hA => ?_, h.top_mem⟩
  · obtain ⟨t, rfl⟩ := e.surjective t'
    obtain ⟨G, hG, hIG⟩ := h.gens t
    exact ⟨G, hG, by rw [hI, hIG]⟩
  · obtain ⟨t, rfl⟩ := e.surjective t'
    obtain ⟨A, hA, hΘ⟩ := h.val u t
    refine ⟨A, hA, ?_⟩
    change M.reindexΘ e C' hI u (e t) = _
    rw [reindexΘ_apply, hΘ, Ideal.Quotient.factor_mk]
  · refine h.inj (funext fun t => ?_)
    have ht : M.reindexΘ e C' hI u (e t) = M.reindexΘ e C' hI v (e t) := congrFun huv (e t)
    rw [reindexΘ_apply, reindexΘ_apply] at ht
    exact factor_injective (hI t).symm ht
  · obtain ⟨t, rfl⟩ := e.surjective t'
    obtain ⟨u, hu⟩ := h.surj t A hA
    refine ⟨u, funext fun s' => ?_⟩
    obtain ⟨s, rfl⟩ := e.surjective s'
    change M.reindexΘ e C' hI u (e s) = _
    rw [reindexΘ_apply, hu]
    by_cases hst : s = t
    · subst hst
      rw [Pi.single_eq_same, Pi.single_eq_same, Ideal.Quotient.factor_mk]
    · rw [Pi.single_eq_of_ne hst, Pi.single_eq_of_ne (e.injective.ne hst), map_zero]

/-- A free model stays one when arcs are put on top of the strands of a set of positions. -/
theorem exists_isFree_arcs (h : ∃ M : CubeModel Y C top bot a₀ b₀, M.IsFree live)
    (new : Fin m → ι) (S : Finset (Fin m)) (hnew : ∀ p ∈ S, new p ∉ live)
    (hinj : Set.InjOn new S) :
    ∃ M : CubeModel Y (C.addIdeal (Ideal.span ((fun p => X (new p) - X (top p)) '' S)))
        (fun p => if p ∈ S then new p else top p) bot a₀ b₀,
      M.IsFree (live ∪ new '' S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨M, hM⟩ := h
    have htop : (fun p => if p ∈ (∅ : Finset (Fin m)) then new p else top p) = top :=
      funext fun p => if_neg (Finset.notMem_empty p)
    have hlive : live ∪ new '' ((∅ : Finset (Fin m)) : Set (Fin m)) = live := by
      rw [Finset.coe_empty, Set.image_empty, Set.union_empty]
    rw [htop, hlive]
    have hI : ∀ t, (C.addIdeal (Ideal.span ((fun p => X (new p) - X (top p)) ''
        ((∅ : Finset (Fin m)) : Set (Fin m))))).I (Equiv.refl T t) = C.I t := fun t => by
      change C.I t ⊔ _ = C.I t
      rw [Finset.coe_empty, Set.image_empty, Ideal.span_empty, sup_bot_eq]
    exact ⟨M.reindex (Equiv.refl T) _ hI (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl),
      hM.reindex (Equiv.refl T) _ hI (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)⟩
  | insert p S hp ih =>
    have hS : ∀ q ∈ S, new q ∉ live := fun q hq => hnew q (Finset.mem_insert_of_mem hq)
    have hinjS : Set.InjOn new S := hinj.mono (by
      rw [Finset.coe_insert]
      exact Set.subset_insert _ _)
    have hpnew : new p ∉ live ∪ new '' (S : Set (Fin m)) := by
      rintro (hl | ⟨q, hq, hqp⟩)
      · exact hnew p (Finset.mem_insert_self p S) hl
      · have := hinj (by rw [Finset.coe_insert]; exact Or.inr hq)
          (by rw [Finset.coe_insert]; exact Or.inl rfl) hqp
        exact hp (this ▸ hq)
    obtain ⟨M, hM⟩ := exists_isFree_arc (ih hS hinjS) p (i₁ := new p) (j := top p)
      (if_neg hp) (top' := fun q => if q ∈ insert p S then new q else top q)
      (funext fun q => by
        by_cases hq : q = p
        · subst hq
          rw [Function.update_self, if_pos (Finset.mem_insert_self q S)]
        · rw [Function.update_of_ne hq]
          simp only [Finset.mem_insert, hq, false_or]) hpnew
    have hlive : live ∪ new '' (S : Set (Fin m)) ∪ {new p} =
        live ∪ new '' ((insert p S : Finset (Fin m)) : Set (Fin m)) := by
      rw [Finset.coe_insert, Set.image_insert_eq, Set.union_assoc, Set.union_singleton]
    rw [hlive] at hM
    have hI : ∀ t, (C.addIdeal (Ideal.span ((fun q => X (new q) - X (top q)) ''
        ((insert p S : Finset (Fin m)) : Set (Fin m))))).I (Equiv.prodPUnit T t) =
        ((C.addIdeal (Ideal.span ((fun q => X (new q) - X (top q)) '' (S : Set (Fin m))))).tensor
          (QuotientCube.arc (top p) (new p))).I t := fun t => by
      change C.I t.1 ⊔ _ = (C.I t.1 ⊔ _) ⊔ Ideal.span {X (new p) - X (top p)}
      rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, sup_assoc,
        sup_comm (Ideal.span {X (new p) - X (top p)})]
    have hcoef : ∀ t u, (C.addIdeal (Ideal.span ((fun q => X (new q) - X (top q)) ''
        ((insert p S : Finset (Fin m)) : Set (Fin m))))).coef (Equiv.prodPUnit T t)
          (Equiv.prodPUnit T u) =
        ((C.addIdeal (Ideal.span ((fun q => X (new q) - X (top q)) '' (S : Set (Fin m))))).tensor
          (QuotientCube.arc (top p) (new p))).coef t u := fun t u => by
      simp [QuotientCube.tensor, QuotientCube.arc, QuotientCube.addIdeal]
    have hdeg : ∀ t, (C.addIdeal (Ideal.span ((fun q => X (new q) - X (top q)) ''
        ((insert p S : Finset (Fin m)) : Set (Fin m))))).deg (Equiv.prodPUnit T t) =
        ((C.addIdeal (Ideal.span ((fun q => X (new q) - X (top q)) '' (S : Set (Fin m))))).tensor
          (QuotientCube.arc (top p) (new p))).deg t := fun t => by
      simp [QuotientCube.tensor, QuotientCube.arc, QuotientCube.addIdeal]
    have hshift : ∀ t, (C.addIdeal (Ideal.span ((fun q => X (new q) - X (top q)) ''
        ((insert p S : Finset (Fin m)) : Set (Fin m))))).shift (Equiv.prodPUnit T t) =
        ((C.addIdeal (Ideal.span ((fun q => X (new q) - X (top q)) '' (S : Set (Fin m))))).tensor
          (QuotientCube.arc (top p) (new p))).shift t := fun t => by
      simp [QuotientCube.tensor, QuotientCube.arc, QuotientCube.addIdeal]
    exact ⟨M.reindex (Equiv.prodPUnit T) _ hI hdeg hshift hcoef,
      hM.reindex (Equiv.prodPUnit T) _ hI hdeg hshift hcoef⟩

/-- A free model over a cube, seen over the cube with renamed vertices. -/
theorem exists_isFree_congr [Fintype T'] [DecidableEq T']
    (h : ∃ M : CubeModel Y C top bot a₀ b₀, M.IsFree live) (e : T ≃ T') :
    ∃ M : CubeModel Y (C.congr e) top bot a₀ b₀, M.IsFree live := by
  obtain ⟨M, hM⟩ := h
  have hI : ∀ t, (C.congr e).I (e t) = C.I t := fun t => by
    change C.I (e.symm (e t)) = C.I t
    rw [e.symm_apply_apply]
  have hdeg : ∀ t, (C.congr e).deg (e t) = C.deg t := fun t => by
    change C.deg (e.symm (e t)) = C.deg t
    rw [e.symm_apply_apply]
  have hshift : ∀ t, (C.congr e).shift (e t) = C.shift t := fun t => by
    change C.shift (e.symm (e t)) = C.shift t
    rw [e.symm_apply_apply]
  have hcoef : ∀ t u, (C.congr e).coef (e t) (e u) = C.coef t u := fun t u => by
    change C.coef (e.symm (e t)) (e.symm (e u)) = C.coef t u
    rw [e.symm_apply_apply, e.symm_apply_apply]
  exact ⟨M.reindex e _ hI hdeg hshift hcoef, hM.reindex e _ hI hdeg hshift hcoef⟩

/-- A free model stays one when a crossing of the strands `i`, `j` and arcs at the other
positions are put on top, with new top variables. -/
theorem exists_isFree_level (h : ∃ M : CubeModel Y C top bot a₀ b₀, M.IsFree live) (n : ℕ)
    (s : Bool) (i j : Fin m) (hij : i ≠ j) (new : Fin m → ι) (hnew : ∀ p, new p ∉ live)
    (hinj : Function.Injective new) :
    ∃ M : CubeModel (crossingModel s i j Y) (C.level n s i j top new) new bot
        (a₀ + if s then -(n : ℤ) else n) (b₀ + if s then 1 else -1),
      M.IsFree (live ∪ Set.range new) := by
  classical
  have A := exists_isFree_crossing h n s i j hij (i₁ := new i) (i₂ := new j) rfl rfl
    (top' := Function.update (Function.update top i (new i)) j (new j)) rfl (hnew i) (hnew j)
    (hinj.ne hij)
  have hS : ∀ p ∈ Finset.univ.filter fun p : Fin m => p ≠ i ∧ p ≠ j,
      new p ∉ live ∪ {new i, new j} := by
    intro p hp
    obtain ⟨hpi, hpj⟩ := (Finset.mem_filter.1 hp).2
    rintro (hl | hl | hl)
    · exact hnew p hl
    · exact hpi (hinj hl)
    · exact hpj (hinj hl)
  have B := exists_isFree_arcs A new (Finset.univ.filter fun p : Fin m => p ≠ i ∧ p ≠ j) hS
    hinj.injOn
  have hJ : (fun p => (X (new p) - X (Function.update (Function.update top i (new i)) j (new j) p)
        : MvPolynomial ι ℚ)) '' ((Finset.univ.filter fun p : Fin m => p ≠ i ∧ p ≠ j :
          Finset (Fin m)) : Set (Fin m)) =
      (fun p => (X (new p) - X (top p) : MvPolynomial ι ℚ)) '' {p | p ≠ i ∧ p ≠ j} := by
    rw [Finset.coe_filter]
    simp only [Finset.mem_univ, true_and]
    refine Set.image_congr fun p hp => ?_
    rw [Function.update_of_ne hp.2, Function.update_of_ne hp.1]
  have htop : (fun p => if p ∈ Finset.univ.filter fun p : Fin m => p ≠ i ∧ p ≠ j then new p
      else Function.update (Function.update top i (new i)) j (new j) p) = new := by
    funext p
    by_cases hpj : p = j
    · subst hpj
      rw [if_neg (by simp), Function.update_self]
    · by_cases hpi : p = i
      · subst hpi
        rw [if_neg (by simp), Function.update_of_ne hpj, Function.update_self]
      · rw [if_pos (by simp [hpi, hpj])]
  have hlive : live ∪ {new i, new j} ∪ new '' ((Finset.univ.filter fun p : Fin m =>
      p ≠ i ∧ p ≠ j : Finset (Fin m)) : Set (Fin m)) = live ∪ Set.range new := by
    rw [Set.union_assoc]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
      Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ((rfl | rfl) | ⟨p, _, rfl⟩)
      · exact ⟨i, rfl⟩
      · exact ⟨j, rfl⟩
      · exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      by_cases hpi : p = i
      · exact Or.inl (Or.inl (by rw [hpi]))
      · by_cases hpj : p = j
        · exact Or.inl (Or.inr (by rw [hpj]))
        · exact Or.inr ⟨p, ⟨hpi, hpj⟩, rfl⟩
  rw [hJ, htop, hlive] at B
  exact B

end CubeModel

end KhovanovRozansky
