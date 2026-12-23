import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.Agreement

/-!
# A graph doubled along a set of vertices

For a set `N` of vertices of a graph on a surface, the double keeps a copy of every vertex in `N`
and a mirror image of it, with the half-edges in the opposite order. A link between two such
vertices occurs in both copies. Any other half-edge at such a vertex is joined to its mirror
image, and every other half-edge and its mirror image make a vertex with two half-edges of their
own. A plaquette with all its vertices in `N` has a copy with the same boundary, and nothing in
the double depends on what the graph looks like away from `N`.

## Main definitions

* `FurtherTheory.StringNet.doubleMap`: the double.
* `FurtherTheory.StringNet.doublePlaquette`: the copy of a plaquette.

## Main results

* `FurtherTheory.StringNet.plaquetteHasVertex_double_iff`: the vertices of its boundary.
* `FurtherTheory.StringNet.plaquetteHasLink_double_iff`: the links of its boundary.
-/

universe t

namespace FurtherTheory.StringNet

open _root_.StringNet Function
open scoped Classical

variable {D V E F : Type t} [Finite D] (Γ : CombinatorialMapB D V E F) (N : V → Prop) (p : F)

/-- Turning around a vertex stays at the vertex. -/
theorem vert_rot (h : D) : Γ.vert (Γ.rot h) = Γ.vert h :=
  ((Γ.vert_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm

/-- Turning back around a vertex stays at the vertex. -/
theorem vert_rot_symm (h : D) : Γ.vert (Γ.rot.symm h) = Γ.vert h :=
  (Γ.vert_eq_iff _ _).2 ⟨1, by rw [zpow_one]; exact Γ.rot.apply_symm_apply h⟩

/-- The half-edge `h` is at a vertex in `N`. -/
abbrev IsNear (h : D) : Prop := N (Γ.vert h)

/-- The rotation of the double: that of the graph at a vertex in `N`, the opposite one
at its mirror image, and the exchange with the mirror image elsewhere. -/
noncomputable def doubleRot : Equiv.Perm (D × Bool) where
  toFun x := if IsNear Γ N x.1 then (if x.2 then Γ.rot⁻¹ x.1 else Γ.rot x.1, x.2)
    else (x.1, !x.2)
  invFun x := if IsNear Γ N x.1 then (if x.2 then Γ.rot x.1 else Γ.rot⁻¹ x.1, x.2)
    else (x.1, !x.2)
  left_inv := fun ⟨h, b⟩ => by
    by_cases hn : IsNear Γ N h
    · cases b <;> simp_all [IsNear, vert_rot, vert_rot_symm]
    · simp [hn]
  right_inv := fun ⟨h, b⟩ => by
    by_cases hn : IsNear Γ N h
    · cases b <;> simp_all [IsNear, vert_rot, vert_rot_symm]
    · simp [hn]

/-- The exchange of the two halves in the double: in each copy for a link between vertices in
`N`, with the mirror image otherwise. -/
noncomputable def doubleFlip : Equiv.Perm (D × Bool) :=
  Function.Involutive.toPerm
    (fun x => if IsNear Γ N x.1 ∧ IsNear Γ N (Γ.flip x.1) then (Γ.flip x.1, x.2)
      else (x.1, !x.2)) fun ⟨h, b⟩ => by
    by_cases hn : IsNear Γ N h ∧ IsNear Γ N (Γ.flip h)
    · simp [hn.1, hn.2, Γ.flip_flip]
    · simp [hn]

/-- The exchange at a link between two vertices in `N`. -/
theorem doubleFlip_of_near {h : D} (b : Bool) (h₁ : IsNear Γ N h)
    (h₂ : IsNear Γ N (Γ.flip h)) : doubleFlip Γ N (h, b) = (Γ.flip h, b) :=
  if_pos ⟨h₁, h₂⟩

/-- The exchange at any other half-edge. -/
theorem doubleFlip_of_not_near {h : D} (b : Bool)
    (hn : ¬ (IsNear Γ N h ∧ IsNear Γ N (Γ.flip h))) :
    doubleFlip Γ N (h, b) = (h, !b) :=
  if_neg hn

/-- The exchange is an involution. -/
theorem doubleFlip_doubleFlip (x : D × Bool) : doubleFlip Γ N (doubleFlip Γ N x) = x :=
  (doubleFlip Γ N).left_inv x

/-- The exchange moves every half-edge. -/
theorem doubleFlip_ne (x : D × Bool) : doubleFlip Γ N x ≠ x := by
  obtain ⟨h, b⟩ := x
  by_cases hn : IsNear Γ N h ∧ IsNear Γ N (Γ.flip h)
  · rw [doubleFlip_of_near Γ N b hn.1 hn.2]
    exact fun e => Γ.flip_ne h (congrArg Prod.fst e)
  · rw [doubleFlip_of_not_near Γ N b hn]
    simp

/-- The vertices of the double. -/
abbrev DoubleVert := Quotient (Equiv.Perm.SameCycle.setoid (doubleRot Γ N))

/-- The links of the double. -/
abbrev DoubleLink := Quotient (Equiv.Perm.SameCycle.setoid (doubleFlip Γ N))

/-- The plaquettes of the double. -/
abbrev DoubleFace :=
  Quotient (Equiv.Perm.SameCycle.setoid ((doubleRot Γ N)⁻¹ * doubleFlip Γ N))

/-- The double of a graph along the set `N` of vertices. -/
noncomputable def doubleMap :
    CombinatorialMapB (D × Bool) (DoubleVert Γ N) (DoubleLink Γ N) (DoubleFace Γ N) where
  rot := doubleRot Γ N
  flip := doubleFlip Γ N
  vert := Quotient.mk _
  edge := Quotient.mk _
  face := Quotient.mk _
  flip_flip := doubleFlip_doubleFlip Γ N
  flip_ne := doubleFlip_ne Γ N
  vert_surjective := Quotient.mk_surjective
  edge_surjective := Quotient.mk_surjective
  face_surjective := Quotient.mk_surjective
  vert_eq_iff _ _ := Quotient.eq
  edge_eq_iff d d' := by
    refine Quotient.eq.trans ⟨fun h => ?_, ?_⟩
    · obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        have h' := ih ⟨n, by rw [zpow_natCast]⟩
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases h' with h' | h'
        · exact Or.inr (by rw [h'])
        · exact Or.inl (by rw [h', doubleFlip_doubleFlip])
    · rintro (rfl | rfl)
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1, by rw [zpow_one]⟩
  face_eq_iff _ _ := Quotient.eq

/-- The copy of the plaquette `p` in the double. -/
noncomputable def doublePlaquette : DoubleFace Γ N :=
  (doubleMap Γ N).face (surjInv Γ.face_surjective p, false)

/-- A half-edge of the boundary of `p` and the other half of its link are at vertices in `N`, when
the boundary runs in `N`. -/
theorem isNear_of_plaquetteHasLink (hp : ∀ v, PlaquetteHasVertex Γ p v → N v) {h : D}
    (he : PlaquetteHasLink Γ p (Γ.edge h)) : IsNear Γ N h ∧ IsNear Γ N (Γ.flip h) :=
  ⟨hp _ (plaquetteHasVertex_of_plaquetteHasLink h he), hp _ (plaquetteHasVertex_of_plaquetteHasLink
    _ (by rwa [Γ.edge_flip_eq]))⟩

/-- The copies of two half-edges at one vertex in `N` are at one vertex. -/
theorem vert_double_eq {h h' : D} (b : Bool) (hn : IsNear Γ N h)
    (hv : Γ.vert h = Γ.vert h') :
    (doubleMap Γ N).vert (h, b) = (doubleMap Γ N).vert (h', b) := by
  refine ((doubleMap Γ N).vert_eq_iff _ _).2 ?_
  obtain ⟨n, rfl⟩ := ((Γ.vert_eq_iff _ _).1 hv).exists_nat_pow_eq
  clear hv
  induction n with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ n ih =>
    refine ih.trans ?_
    have hn' : IsNear Γ N ((Γ.rot ^ n) h) := by
      have : Γ.vert ((Γ.rot ^ n) h) = Γ.vert h :=
        ((Γ.vert_eq_iff _ _).2 ⟨n, by rw [zpow_natCast]⟩).symm
      exact (congrArg N this).mpr hn
    rw [pow_succ', Equiv.Perm.mul_apply]
    cases b with
    | false => exact ⟨1, by rw [zpow_one]; exact if_pos hn'⟩
    | true =>
      refine Equiv.Perm.SameCycle.symm ⟨1, ?_⟩
      rw [zpow_one]
      refine (if_pos (show IsNear Γ N (Γ.rot ((Γ.rot ^ n) h)) by
        simpa only [IsNear, vert_rot] using hn')).trans ?_
      simp

/-- A vertex of the double lies over one vertex, and over one copy of a vertex in `N`. -/
theorem vert_double_imp {x y : D × Bool} (h : (doubleMap Γ N).vert x = (doubleMap Γ N).vert y) :
    Γ.vert x.1 = Γ.vert y.1 ∧ (IsNear Γ N x.1 → x.2 = y.2) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (doubleRot Γ N ^ n) x = y :=
    (((doubleMap Γ N).vert_eq_iff _ _).1 h).exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    rw [pow_succ', Equiv.Perm.mul_apply]
    change Γ.vert x.1 = Γ.vert (doubleRot Γ N (((doubleRot Γ N) ^ n) x)).1 ∧
      (IsNear Γ N x.1 → x.2 = (doubleRot Γ N (((doubleRot Γ N) ^ n) x)).2)
    generalize hy : ((doubleRot Γ N) ^ n) x = y at *
    change Γ.vert x.1 = Γ.vert y.1 at ih₁
    change IsNear Γ N x.1 → x.2 = y.2 at ih₂
    obtain ⟨g, b⟩ := y
    by_cases hn : IsNear Γ N g
    · rw [show doubleRot Γ N (g, b) = (if b then Γ.rot⁻¹ g else Γ.rot g, b) from if_pos hn]
      refine ⟨?_, ih₂⟩
      cases b <;> simp [ih₁, vert_rot, vert_rot_symm]
    · rw [show doubleRot Γ N (g, b) = (g, !b) from if_neg hn]
      exact ⟨ih₁, fun hx => absurd ((congrArg N ih₁).mp hx) hn⟩

/-- The sides of the copy of `p` are the copies of those of `p`. -/
theorem face_double_iff (hp : ∀ v, PlaquetteHasVertex Γ p v → N v) (x : D × Bool) :
    (doubleMap Γ N).face x = doublePlaquette Γ N p ↔ x.2 = false ∧ Γ.face x.1 = p := by
  have hstep : ∀ g, Γ.face g = p →
      ((doubleRot Γ N)⁻¹ * doubleFlip Γ N) (g, false) = ((Γ.rot⁻¹ * Γ.flip) g, false) := by
    intro g hg
    obtain ⟨h₁, h₂⟩ := isNear_of_plaquetteHasLink Γ N p hp (h := g) ⟨g, hg, rfl⟩
    rw [Equiv.Perm.mul_apply, doubleFlip_of_near Γ N false h₁ h₂]
    exact (if_pos h₂).trans (by simp)
  have hface : ∀ g, Γ.face g = p → Γ.face ((Γ.rot⁻¹ * Γ.flip) g) = p := fun g hg =>
    ((Γ.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm.trans hg
  have hiter : ∀ (n : ℕ) g, Γ.face g = p →
      (((doubleRot Γ N)⁻¹ * doubleFlip Γ N) ^ n) (g, false) =
          (((Γ.rot⁻¹ * Γ.flip) ^ n) g, false) ∧ Γ.face (((Γ.rot⁻¹ * Γ.flip) ^ n) g) = p := by
    intro n g hg
    induction n with
    | zero => exact ⟨rfl, hg⟩
    | succ n ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih.1, hstep _ ih.2]
      exact ⟨rfl, hface _ ih.2⟩
  have hs := surjInv_eq Γ.face_surjective p
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (((doubleMap Γ N).face_eq_iff _ _).1 h.symm).exists_nat_pow_eq
    rw [← hn]
    obtain ⟨h₁, h₂⟩ := hiter n _ hs
    change ((((doubleRot Γ N)⁻¹ * doubleFlip Γ N) ^ n) _).2 = false ∧ _
    rw [h₁]
    exact ⟨rfl, by
      rw [show ((doubleMap Γ N).rot⁻¹ * (doubleMap Γ N).flip) =
        (doubleRot Γ N)⁻¹ * doubleFlip Γ N from rfl, h₁]
      exact h₂⟩
  · obtain ⟨g, b⟩ := x
    rintro ⟨rfl, hg⟩
    obtain ⟨n, hn⟩ := ((Γ.face_eq_iff _ _).1 (hs.trans hg.symm)).exists_nat_pow_eq
    refine (((doubleMap Γ N).face_eq_iff _ _).2 ⟨n, ?_⟩).symm
    rw [zpow_natCast]
    exact (hiter n _ hs).1.trans (congrArg (fun g => (g, false)) hn)

/-- The boundary of the copy of `p` passes through the copies of the vertices of the boundary
of `p`. -/
theorem plaquetteHasVertex_double_iff (hp : ∀ v, PlaquetteHasVertex Γ p v → N v)
    (v : DoubleVert Γ N) :
    PlaquetteHasVertex (doubleMap Γ N) (doublePlaquette Γ N p) v ↔
      ∃ h, PlaquetteHasVertex Γ p (Γ.vert h) ∧ (doubleMap Γ N).vert (h, false) = v := by
  constructor
  · rintro ⟨⟨g, b⟩, hg, rfl⟩
    obtain ⟨rfl, hg'⟩ := (face_double_iff Γ N p hp _).1 hg
    exact ⟨g, ⟨g, hg', rfl⟩, rfl⟩
  · rintro ⟨h, hn, rfl⟩
    obtain ⟨g, hg, hv⟩ := hn
    exact ⟨(g, false), (face_double_iff Γ N p hp _).2 ⟨rfl, hg⟩,
      vert_double_eq Γ N false (hp _ ⟨g, hg, rfl⟩) hv⟩

/-- The boundary of the copy of `p` runs along the copies of the links of the boundary
of `p`. -/
theorem plaquetteHasLink_double_iff (hp : ∀ v, PlaquetteHasVertex Γ p v → N v) (x : D × Bool) :
    PlaquetteHasLink (doubleMap Γ N) (doublePlaquette Γ N p) ((doubleMap Γ N).edge x) ↔
      x.2 = false ∧ PlaquetteHasLink Γ p (Γ.edge x.1) := by
  obtain ⟨h, b⟩ := x
  constructor
  · rintro ⟨⟨g, b'⟩, hg, he⟩
    obtain ⟨rfl, hg'⟩ := (face_double_iff Γ N p hp _).1 hg
    have hgl : PlaquetteHasLink Γ p (Γ.edge g) := ⟨g, hg', rfl⟩
    rcases ((doubleMap Γ N).edge_eq_iff _ _).1 he with e | e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨rfl, hgl⟩
    · have hn := isNear_of_plaquetteHasLink Γ N p hp hgl
      rw [show (doubleMap Γ N).flip (g, false) = (Γ.flip g, false) from
        doubleFlip_of_near Γ N false hn.1 hn.2] at e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨rfl, by rwa [Γ.edge_flip_eq]⟩
  · rintro ⟨rfl, hl⟩
    obtain ⟨g, hg, he⟩ := hl
    refine ⟨(g, false), (face_double_iff Γ N p hp _).2 ⟨rfl, hg⟩, ?_⟩
    rcases (Γ.edge_eq_iff _ _).1 he with e | e
    · exact congrArg (fun g => (doubleMap Γ N).edge (g, false)) e.symm
    · have hn := isNear_of_plaquetteHasLink Γ N p hp (h := g) ⟨g, hg, rfl⟩
      subst e
      exact ((doubleMap Γ N).edge_eq_iff _ _).2
        (Or.inr (doubleFlip_of_near Γ N false hn.1 hn.2).symm)

end FurtherTheory.StringNet
