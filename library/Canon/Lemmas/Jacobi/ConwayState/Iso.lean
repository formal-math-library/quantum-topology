import Canon.Lemmas.Jacobi.ConwayState

/-!
# The state sum on identified diagrams and under the antisymmetry relation

The state sum `Jacobi.TangleDiagram.conwayState` of a closed diagram does not change when the
trivalent vertices and the legs are renamed and the list of the legs is rotated, and it changes
its sign when two slots of a trivalent vertex exchange their partners. In both cases the
boundary walk of the ribbon graph is conjugated by a bijection of the half-edges, once the state
is transported: along the renaming of the vertices in the first case, and by changing the sign at
the vertex in the second one.

## Main results

* `Jacobi.TangleDiagram.conwayState_iso`: identified closed diagrams have the same state sum.
* `Jacobi.TangleDiagram.conwayState_swapSlots`: exchanging two slots of a trivalent vertex
  changes the sign of the state sum.
-/

namespace Jacobi.TangleDiagram

/-- Transporting a permutation along a bijection does not change whether all points lie in one
cycle. -/
private theorem forall_sameCycle_permCongr {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) :
    (∀ x y, (e.permCongr σ).SameCycle x y) ↔ ∀ x y, σ.SameCycle x y := by
  have key : ∀ (n : ℤ) (x : α), ((e.permCongr σ) ^ n) (e x) = e ((σ ^ n) x) := by
    intro n x
    have h : (e.permCongr σ) ^ n = e.permCongr (σ ^ n) := (map_zpow e.permCongrHom σ n).symm
    rw [h, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  constructor
  · intro h x y
    obtain ⟨n, hn⟩ := h (e x) (e y)
    exact ⟨n, e.injective (by rw [← key, hn])⟩
  · intro h x y
    obtain ⟨n, hn⟩ := h (e.symm x) (e.symm y)
    refine ⟨n, ?_⟩
    have h' := key n (e.symm x)
    rwa [hn, e.apply_symm_apply, e.apply_symm_apply] at h'

/-- The cyclic permutation of the image of a list under an injective map is the image of the
cyclic permutation of the list. -/
private theorem formPerm_map_apply {α β : Type*} [DecidableEq α] [DecidableEq β] {g : α → β}
    (hg : Function.Injective g) (l : List α) (x : α) :
    (l.map g).formPerm (g x) = g (l.formPerm x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.map_cons, List.map_cons, List.formPerm_cons_cons, List.formPerm_cons_cons,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← List.map_cons, ih, hg.swap_apply]

/-- The rotation at a half-edge of a trivalent vertex. -/
private theorem ribbonRot_inl (D : TangleDiagram Unit) (s : D.V → Bool) (w : D.V) (a : Fin 3) :
    D.ribbonRot s (Sum.inl (w, a)) =
      Sum.inl (w, (if s w then finRotate 3 else (finRotate 3).symm) a) :=
  rfl

/-- The rotation at a leg. -/
private theorem ribbonRot_inr (D : TangleDiagram Unit) (s : D.V → Bool) (l : D.L) :
    D.ribbonRot s (Sum.inr l) = Sum.inr (((D.legs ()).formPerm)⁻¹ l) :=
  rfl

/-- The rotation of an identified diagram, in the transported state, is the transported
rotation. -/
private theorem ribbonRot_iso {D E : TangleDiagram Unit} (f : D.V ≃ E.V) (g : D.L ≃ E.L)
    (hl : (E.legs ()).IsRotated ((D.legs ()).map g)) (s : D.V → Bool) :
    E.ribbonRot (s ∘ f.symm) =
      (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g).permCongr (D.ribbonRot s) := by
  have hform : ∀ m : D.L, (E.legs ()).formPerm (g m) = g ((D.legs ()).formPerm m) := by
    intro m
    rw [List.formPerm_eq_of_isRotated (E.legs_nodup ()) hl, formPerm_map_apply g.injective]
  have hinv : ∀ m : E.L,
      ((E.legs ()).formPerm)⁻¹ m = g (((D.legs ()).formPerm)⁻¹ (g.symm m)) := by
    intro m
    rw [Equiv.Perm.inv_eq_iff_eq, hform, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  ext x
  rcases x with ⟨w, a⟩ | m
  · rw [Equiv.permCongr_apply, ribbonRot_inl]
    simp [ribbonRot_inl]
  · rw [Equiv.permCongr_apply, ribbonRot_inr, hinv]
    simp [ribbonRot_inr]

/-- The boundary walk of an identified diagram, in the transported state, is the transported
boundary walk. -/
private theorem ribbonFace_iso {D E : TangleDiagram Unit} (f : D.V ≃ E.V) (g : D.L ≃ E.L)
    (hG : E.graph = D.graph.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g))
    (hl : (E.legs ()).IsRotated ((D.legs ()).map g)) (s : D.V → Bool) :
    E.ribbonFace (s ∘ f.symm) =
      (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g).permCongr (D.ribbonFace s) := by
  rw [ribbonFace, ribbonFace, ribbonRot_iso f g hl, hG]
  ext x
  simp [Equiv.permCongr_apply]

/-- The sign of a transported state. -/
private theorem stateSign_iso {D E : TangleDiagram Unit} (f : D.V ≃ E.V) (s : D.V → Bool) :
    E.stateSign (s ∘ f.symm) = D.stateSign s :=
  Fintype.prod_equiv f.symm _ _ fun _ => rfl

/-- Identified closed diagrams have the same state sum: the state sum does not change when the
trivalent vertices and the legs are renamed and the legs on the Wilson loop are rotated. -/
theorem conwayState_iso {D E : TangleDiagram Unit}
    (h : Iso (fun _ : Unit => SiteKind.circle) D E) : E.conwayState = D.conwayState := by
  obtain ⟨f, g, hG, hl⟩ := h
  have hl' : (E.legs ()).IsRotated ((D.legs ()).map g) := hl ()
  unfold conwayState
  refine (Fintype.sum_equiv (Equiv.arrowCongr f (Equiv.refl Bool)) _ _ fun s => ?_).symm
  have hs : (Equiv.arrowCongr f (Equiv.refl Bool)) s = s ∘ f.symm := rfl
  rw [hs, stateSign_iso, ribbonFace_iso f g hG hl']
  exact if_congr (forall_sameCycle_permCongr _ _).symm rfl rfl

/-- Conjugating a rotation of the three slots by a transposition gives the opposite rotation. -/
private theorem swap_rotate_swap :
    ∀ (b : Bool) (i j a : Fin 3), i ≠ j →
      Equiv.swap i j ((if b then finRotate 3 else (finRotate 3).symm) (Equiv.swap i j a)) =
        (if !b then finRotate 3 else (finRotate 3).symm) a := by
  decide

/-- Changing the sign of a state at the vertex `v` conjugates the rotation by the exchange of two
half-edges of `v`. -/
private theorem ribbonRot_update (D : TangleDiagram Unit) (v : D.V) {i j : Fin 3} (hij : i ≠ j)
    (s : D.V → Bool) :
    D.ribbonRot (Function.update s v (!s v)) =
      (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) : Equiv.Perm (HalfEdge D.V D.L)).permCongr
        (D.ribbonRot s) := by
  have hinj : Function.Injective fun a : Fin 3 => (Sum.inl (v, a) : HalfEdge D.V D.L) :=
    fun a b hab => by simpa using hab
  ext x
  rw [Equiv.permCongr_apply, Equiv.symm_swap]
  rcases x with ⟨w, a⟩ | l
  · by_cases hw : w = v
    · subst hw
      rw [hinj.swap_apply i j a, ribbonRot_inl, ribbonRot_inl, hinj.swap_apply i j,
        swap_rotate_swap _ _ _ _ hij, Function.update_self]
    · have h1 : ∀ b : Fin 3, Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))
          (Sum.inl (w, b) : HalfEdge D.V D.L) = Sum.inl (w, b) := fun b =>
        Equiv.swap_apply_of_ne_of_ne (by simp [hw]) (by simp [hw])
      rw [h1, ribbonRot_inl, ribbonRot_inl, h1, Function.update_of_ne hw]
  · have h1 : ∀ m : D.L, Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))
        (Sum.inr m : HalfEdge D.V D.L) = Sum.inr m := fun m =>
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    rw [h1, ribbonRot_inr, ribbonRot_inr, h1]

/-- Changing the sign of a state at one vertex changes the sign of the state. -/
private theorem stateSign_update (D : TangleDiagram Unit) (v : D.V) (s : D.V → Bool) :
    D.stateSign (Function.update s v (!s v)) = -D.stateSign s := by
  have key : ∀ w : D.V, (if Function.update s v (!s v) w then (1 : ℤ) else -1) =
      (if w = v then -1 else 1) * if s w then 1 else -1 := by
    intro w
    by_cases hw : w = v
    · subst hw
      cases hs : s w <;> simp
    · simp [hw]
  rw [stateSign, stateSign, Finset.prod_congr rfl fun w _ => key w, Finset.prod_mul_distrib,
    Finset.prod_ite_eq' Finset.univ v fun _ => (-1 : ℤ)]
  simp

/-- The antisymmetry relation for the state sum: exchanging the partners of two slots of a
trivalent vertex, which reverses the cyclic order at the vertex, changes the sign of the state
sum. -/
theorem conwayState_swapSlots (D : TangleDiagram Unit) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    (D.swapSlots v i j).conwayState = - D.conwayState := by
  have hinv : Function.Involutive fun s : D.V → Bool => Function.update s v (!s v) := by
    intro s
    funext w
    by_cases hw : w = v
    · subst hw
      simp
    · simp [hw]
  have hsum : (D.swapSlots v i j).conwayState =
      ∑ s : D.V → Bool, if ∀ x y : HalfEdge D.V D.L,
        (D.ribbonRot s * (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) :
          Equiv.Perm (HalfEdge D.V D.L)).permCongr D.graph.pair).SameCycle x y
        then D.stateSign s else 0 := rfl
  rw [hsum, conwayState, ← Finset.sum_neg_distrib]
  refine (Fintype.sum_equiv hinv.toPerm _ _ fun s => ?_).symm
  have hface : D.ribbonRot (Function.update s v (!s v)) *
      (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) :
        Equiv.Perm (HalfEdge D.V D.L)).permCongr D.graph.pair =
      (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) :
        Equiv.Perm (HalfEdge D.V D.L)).permCongr (D.ribbonFace s) := by
    rw [ribbonRot_update D v hij s, ribbonFace]
    ext x
    simp
  rw [Function.Involutive.coe_toPerm, hface, stateSign_update,
    if_congr (forall_sameCycle_permCongr _ (D.ribbonFace s)) rfl rfl]
  split_ifs <;> simp

end Jacobi.TangleDiagram
