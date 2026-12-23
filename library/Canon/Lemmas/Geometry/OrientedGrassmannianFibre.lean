import Canon.Lemmas.Geometry.OrientedGrassmannianOut

/-!
# The fibres of the oriented Grassmannian over the Grassmannian

A point of the oriented Grassmannian over a plane `X` is a class of frames of `X`, and the
orientation that a frame gives `X` is the same for all frames of the class
(`OrientedGrassmannian.orientation_span_eq_of_mk_eq`). Here is the converse: two frames of `X`
that orient it in the same way are in one class. Every basis of `X` is a frame of `X`, so every
orientation of `X` comes from a class; for planes of positive dimension there are therefore
exactly two classes over `X`.
-/

open Module

namespace OrientedGrassmannian

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

/-- Two frames of a plane `X` that orient `X` in the same way represent the same oriented
plane. -/
theorem mk_eq_of_orientation_span_eq {a b : StiefelManifold ℝ V n} (X : Grassmannian ℝ V n)
    (ha : StiefelManifold.span a = X) (hb : StiefelManifold.span b = X)
    (h : ((Basis.span a.2).map (LinearEquiv.ofEq _ X.1 (congrArg Subtype.val ha))).orientation =
      ((Basis.span b.2).map (LinearEquiv.ofEq _ X.1 (congrArg Subtype.val hb))).orientation) :
    (Quot.mk _ a : OrientedGrassmannian V n) = Quot.mk _ b := by
  classical
  set Ba := (Basis.span a.2).map (LinearEquiv.ofEq _ X.1 (congrArg Subtype.val ha)) with hBa
  set Bb := (Basis.span b.2).map (LinearEquiv.ofEq _ X.1 (congrArg Subtype.val hb)) with hBb
  refine Quot.sound ⟨ha.trans hb.symm, Ba.toMatrix Bb, ?_, fun j => ?_⟩
  · have hdet := (Module.Basis.orientation_eq_iff_det_pos Ba Bb).1 h
    rwa [Module.Basis.det_apply] at hdet
  · have h1 : ((Bb j : X.1) : V) = ((∑ i, Ba.toMatrix Bb i j • Ba i : X.1) : V) :=
      congrArg Subtype.val (Module.Basis.sum_toMatrix_smul_self Ba Bb j).symm
    rw [Submodule.coe_sum] at h1
    simp only [Submodule.coe_smul, hBa, hBb, Module.Basis.map_apply] at h1
    exact (Module.Basis.coe_span_apply (hli := b.2) j).symm.trans (h1.trans
      (Finset.sum_congr rfl fun i _ =>
        congrArg (_ • ·) (Module.Basis.coe_span_apply (hli := a.2) i)))

/-- The frame of a plane `X` made of the vectors of a basis of `X`. -/
noncomputable def frameOfBasis (X : Grassmannian ℝ V n) (b : Basis (Fin n) ℝ X.1) : StiefelManifold ℝ V n :=
  ⟨fun j => (b j : V), b.linearIndependent.map' X.1.subtype (Submodule.ker_subtype _)⟩

/-- The frame of a basis of `X` spans `X`. -/
theorem span_frameOfBasis (X : Grassmannian ℝ V n) (b : Basis (Fin n) ℝ X.1) :
    StiefelManifold.span (frameOfBasis X b) = X := by
  refine Subtype.ext ?_
  change Submodule.span ℝ (Set.range (⇑X.1.subtype ∘ ⇑b)) = X.1
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]

/-- The basis of `X` that the frame of a basis `b` gives is `b` again. -/
theorem basis_frameOfBasis (X : Grassmannian ℝ V n) (b : Basis (Fin n) ℝ X.1) :
    (Basis.span (frameOfBasis X b).2).map
      (LinearEquiv.ofEq _ X.1 (congrArg Subtype.val (span_frameOfBasis X b))) = b := by
  refine Module.Basis.eq_of_apply_eq fun j => Subtype.ext ?_
  rw [Module.Basis.map_apply]
  exact Module.Basis.coe_span_apply (hli := (frameOfBasis X b).2) j

/-- Every oriented plane over `X` is the class of the frame of a basis of `X` that gives `X` a
prescribed orientation or its opposite; so over a plane with a basis `b` there are at most the two
classes of `b` and of `b` with one vector negated. -/
theorem mk_eq_or_eq_of_span_eq (X : Grassmannian ℝ V n) (b : Basis (Fin n) ℝ X.1) (i : Fin n)
    (c : StiefelManifold ℝ V n) (hc : StiefelManifold.span c = X) :
    (Quot.mk _ c : OrientedGrassmannian V n) = Quot.mk _ (frameOfBasis X b) ∨
      (Quot.mk _ c : OrientedGrassmannian V n) =
        Quot.mk _ (frameOfBasis X (b.unitsSMul (Function.update 1 i (-1)))) := by
  classical
  rcases b.orientation_eq_or_eq_neg
    ((Basis.span c.2).map (LinearEquiv.ofEq _ X.1 (congrArg Subtype.val hc))).orientation
    with h | h
  · refine Or.inl (mk_eq_of_orientation_span_eq X hc (span_frameOfBasis X b) ?_)
    rw [basis_frameOfBasis]
    exact h
  · refine Or.inr (mk_eq_of_orientation_span_eq X hc (span_frameOfBasis X _) ?_)
    rw [basis_frameOfBasis, Module.Basis.orientation_neg_single]
    exact h

/-- The classes of a basis of `X` and of the same basis with one vector negated are different
oriented planes. -/
theorem mk_frameOfBasis_ne (X : Grassmannian ℝ V n) (b : Basis (Fin n) ℝ X.1) (i : Fin n) :
    (Quot.mk _ (frameOfBasis X b) : OrientedGrassmannian V n) ≠
      Quot.mk _ (frameOfBasis X (b.unitsSMul (Function.update 1 i (-1)))) := by
  classical
  intro h
  have h1 := orientation_span_eq_of_mk_eq h X (span_frameOfBasis X b) (span_frameOfBasis X _)
  rw [basis_frameOfBasis, basis_frameOfBasis, Module.Basis.orientation_neg_single] at h1
  exact Module.Ray.ne_neg_self _ h1

/-- Over a plane `X` of positive dimension there are exactly two oriented planes. -/
theorem exists_proj_preimage_eq_pair (hn : 1 ≤ n) (X : Grassmannian ℝ V n) :
    ∃ P Q : OrientedGrassmannian V n, P ≠ Q ∧ OrientedGrassmannian.proj ⁻¹' {X} = {P, Q} := by
  classical
  have := FiniteDimensional.of_rank_eq_nat X.2
  let b := Module.finBasisOfFinrankEq ℝ X.1 (Module.finrank_eq_of_rank_eq X.2)
  let i : Fin n := ⟨0, hn⟩
  refine ⟨Quot.mk _ (frameOfBasis X b),
    Quot.mk _ (frameOfBasis X (b.unitsSMul (Function.update 1 i (-1)))),
    mk_frameOfBasis_ne X b i, Set.ext fun R => ⟨fun hR => ?_, fun hR => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := Quot.exists_rep R
    exact mk_eq_or_eq_of_span_eq X b i c hR
  · rcases hR with rfl | rfl
    · exact span_frameOfBasis X b
    · exact span_frameOfBasis X _

end OrientedGrassmannian
