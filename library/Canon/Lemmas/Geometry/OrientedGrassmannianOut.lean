import Canon.Geometry.Manifold.Instances.Grassmannian

/-!
# The orientation of an oriented plane does not depend on the frame

A point of the oriented Grassmannian is a class of frames of a plane, two frames being identified
when the change of frame has positive determinant. The orientation that the basis of a
representative frame gives the plane is the same for all representatives; in particular for the
one chosen by `Quot.out`.
-/

open Module

namespace OrientedGrassmannian

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

/-- Two frames of a plane `X` that represent the same oriented plane orient `X` in the same way. -/
theorem orientation_span_eq_of_mk_eq {a b : StiefelManifold ℝ V n}
    (h : (Quot.mk _ a : OrientedGrassmannian V n) = Quot.mk _ b) (X : Grassmannian ℝ V n)
    (ha : StiefelManifold.span a = X) (hb : StiefelManifold.span b = X) :
    ((Basis.span a.2).map (LinearEquiv.ofEq _ X.1 (congrArg Subtype.val ha))).orientation =
      ((Basis.span b.2).map (LinearEquiv.ofEq _ X.1 (congrArg Subtype.val hb))).orientation := by
  classical
  have key : ∀ a b : StiefelManifold ℝ V n,
      Relation.EqvGen (fun v w : StiefelManifold ℝ V n =>
        StiefelManifold.span v = StiefelManifold.span w ∧
          ∃ g : Matrix (Fin n) (Fin n) ℝ, 0 < g.det ∧ ∀ j, w.1 j = ∑ i, g i j • v.1 i) a b →
      ∀ (X : Grassmannian ℝ V n) (ha : StiefelManifold.span a = X)
        (hb : StiefelManifold.span b = X),
      ((Basis.span a.2).map (LinearEquiv.ofEq _ X.1 (congrArg Subtype.val ha))).orientation =
        ((Basis.span b.2).map (LinearEquiv.ofEq _ X.1 (congrArg Subtype.val hb))).orientation := by
    intro a b h
    induction h with
    | rel a b hr =>
      intro X ha hb
      obtain ⟨-, g, hdet, hg⟩ := hr
      set Ba := (Basis.span a.2).map (LinearEquiv.ofEq _ X.1 (congrArg Subtype.val ha)) with hBa
      set Bb := (Basis.span b.2).map (LinearEquiv.ofEq _ X.1 (congrArg Subtype.val hb)) with hBb
      have hB : ∀ j, Bb j = ∑ i, g i j • Ba i := fun j => by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        simp only [Submodule.coe_smul, hBa, hBb, Module.Basis.map_apply]
        exact (Module.Basis.coe_span_apply (hli := b.2) j).trans ((hg j).trans
          (Finset.sum_congr rfl fun i _ =>
            congrArg (g i j • ·) (Module.Basis.coe_span_apply (hli := a.2) i).symm))
      have hM : Ba.toMatrix Bb = g := by
        ext i j
        rw [Module.Basis.toMatrix_apply, hB j]
        simp [Finsupp.single_apply]
      rw [Module.Basis.orientation_eq_iff_det_pos, Module.Basis.det_apply, hM]
      exact hdet
    | refl a => intro X ha hb; rfl
    | symm a b _ ih => intro X ha hb; exact (ih X hb ha).symm
    | trans a b c hab _ ih1 ih2 =>
      intro X ha hc
      have hb : StiefelManifold.span b = X :=
        (congrArg OrientedGrassmannian.proj (Quot.eqvGen_sound hab)).symm.trans ha
      exact (ih1 X ha hb).trans (ih2 X hb hc)
  exact key a b (Quot.eqvGen_exact h) X ha hb

/-- The frame that `Quot.out` chooses in the oriented plane `[v]` orients it as `v` does. -/
theorem orientation_span_out_eq (v : StiefelManifold ℝ V n) (X : Grassmannian ℝ V n)
    (ha : StiefelManifold.span (Quot.mk _ v : OrientedGrassmannian V n).out = X)
    (hb : StiefelManifold.span v = X) :
    ((Basis.span (Quot.mk _ v : OrientedGrassmannian V n).out.2).map
        (LinearEquiv.ofEq _ X.1 (congrArg Subtype.val ha))).orientation =
      ((Basis.span v.2).map (LinearEquiv.ofEq _ X.1 (congrArg Subtype.val hb))).orientation :=
  orientation_span_eq_of_mk_eq (Quot.out_eq _) X ha hb

end OrientedGrassmannian
