/-
Embedded tensors of a surface which is cut along two disjoint curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairSpheres
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.SelfGlueing
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.StarCentre
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Embedded tensors along two disjoint curves

Three surfaces are glued in two orders.  The iterated embeddings of a tensor agree, and the
component along one curve of a tensor which is embedded along the other is the embedded component.

## Main results

* `FarTopology.ConformalBlocks.pairEmbedding_assoc`,
  `FarTopology.ConformalBlocks.pairComponent_pairEmbedding_assoc`: three surfaces in a line.
* `FarTopology.ConformalBlocks.pairEmbedding_rightComm`: three surfaces in a star.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface AlgebraicTopology Set
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

/-- Tensors which have the same images under a family of maps of the first factor, whose only
common zero is zero, are equal. -/
theorem TensorProduct.eq_of_forall_map_eq {K ι M N : Type*} {N' : ι → Type*} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [∀ i, AddCommGroup (N' i)]
    [∀ i, Module K (N' i)] (f : ∀ i, N →ₗ[K] N' i) (hf : ∀ n, (∀ i, f i n = 0) → n = 0)
    {x y : N ⊗[K] M} (h : ∀ i, (f i).rTensor M x = (f i).rTensor M y) : x = y := by
  classical
  let b := Module.Basis.ofVectorSpace K M
  have key (i) (z : N ⊗[K] M) (j) : f i (equivFinsuppOfBasisRight b z j) =
      equivFinsuppOfBasisRight b ((f i).rTensor M z) j := by
    induction z with
    | zero => simp
    | tmul m n => simp
    | add z w hz hw => simp only [map_add, Finsupp.add_apply, hz, hw]
  refine (equivFinsuppOfBasisRight b).injective (Finsupp.ext fun j =>
    sub_eq_zero.1 (hf _ fun i => ?_))
  rw [map_sub, key, key, h, sub_self]

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ]

section Relabel

variable {A B Z : Labeled Λ} {a : A.toMarkedSurface.points} {b : B.toMarkedSurface.points} {c : _}
  {G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b) c
    Z.toMarkedSurface}

/-- The labels of a glueing with another label at a point of the second surface. -/
theorem IsPairLabelling.relabel_right (h : IsPairLabelling G) {z : Z.toMarkedSurface.points}
    {y : B.toMarkedSurface.points} (e : G.collapse z = Sum.inr y.1) (κ : Λ) :
    IsPairLabelling (A := A) (B := FarTopology.ConformalBlocks.relabel B y κ)
      (Z := FarTopology.ConformalBlocks.relabel Z z κ) G := by
  have hz := ((G.mem_points_iff z).1 z.2).1
  have hy : b ≠ y := by
    rintro rfl
    exact G.bijOn_collapse.mapsTo hz (Or.inr e)
  refine label_eq_of_collapse (L := (A.sum (FarTopology.ConformalBlocks.relabel B y κ)).label) G rfl
    ((relabel_label_of_ne B y κ hy).trans h.label_right) fun w x hw => ?_
  have hwx := (G.label_collapse _ _ w x hw).symm.trans (h x)
  by_cases hwz : w = z
  · subst hwz
    obtain rfl : x = sumInr _ _ y := Subtype.ext (hw.symm.trans e)
    exact (relabel_label_self Z w κ).trans (relabel_label_self B y κ).symm
  · refine (relabel_label_of_ne Z z κ hwz).trans (hwx.trans ?_)
    obtain ⟨(u | u), hu⟩ := x
    · rfl
    · refine (relabel_label_of_ne B y κ fun he => hwz (Subtype.ext ?_)).symm
      exact G.bijOn_collapse.injOn ((G.mem_points_iff w).1 w.2).1 hz
        (hw.trans ((congrArg Sum.inr (congrArg Subtype.val he)).trans e.symm))

/-- The labels of a glueing with another label at a point of the first surface. -/
theorem IsPairLabelling.relabel_left (h : IsPairLabelling G) {z : Z.toMarkedSurface.points}
    {x : A.toMarkedSurface.points} (e : G.collapse z = Sum.inl x.1) (κ : Λ) :
    IsPairLabelling (A := FarTopology.ConformalBlocks.relabel A x κ) (B := B)
      (Z := FarTopology.ConformalBlocks.relabel Z z κ) G := by
  have hz := ((G.mem_points_iff z).1 z.2).1
  have hx : a ≠ x := by
    rintro rfl
    exact G.bijOn_collapse.mapsTo hz (Or.inl e)
  have ha := relabel_label_of_ne A x κ hx
  refine label_eq_of_collapse (L := ((FarTopology.ConformalBlocks.relabel A x κ).sum B).label) G rfl
    (h.label_right.trans (congrArg LabelSet.dual ha.symm)) fun w y hw => ?_
  have hwy := (G.label_collapse _ _ w y hw).symm.trans (h y)
  by_cases hwz : w = z
  · subst hwz
    obtain rfl : y = sumInl _ _ x := Subtype.ext (hw.symm.trans e)
    exact (relabel_label_self Z w κ).trans (relabel_label_self A x κ).symm
  · refine (relabel_label_of_ne Z z κ hwz).trans (hwy.trans ?_)
    obtain ⟨(u | u), hu⟩ := y
    · refine (relabel_label_of_ne A x κ fun he => hwz (Subtype.ext ?_)).symm
      exact G.bijOn_collapse.injOn ((G.mem_points_iff w).1 w.2).1 hz
        (hw.trans ((congrArg Sum.inl (congrArg Subtype.val he)).trans e.symm))
    · rfl

variable [Finite Λ] {V : BordismB.ModularFunctor Λ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- An embedded tensor has no component of another label. -/
theorem pairComponent_relabel_pairEmbedding (h : IsPairLabelling G) {κ : Λ} (hκ : κ ≠ A.label a)
    (y : V.obj A ⊗[ℂ] V.obj B) :
    pairComponent V (h.relabel κ) (pairEmbedding V h y) = 0 :=
  (pairComponent_apply V (h.relabel κ) _).trans ((map_pairHom_eq_zero_iff (h.relabel κ) _).2
    (glueIso_pairEmbedding_of_ne V h y (by rwa [relabel_label_self])))

/-- Tensors with equal components have equal summands. -/
theorem rTensor_glueIso_eq (h : IsPairLabelling G) {κ : Λ} (hκ : A.label a = κ)
    {x y : V.obj Z ⊗[ℂ] M}
    (e : (pairComponent V h).rTensor M x = (pairComponent V h).rTensor M y) :
    (DirectSum.component ℂ Λ (fun μ => V.obj (Labeled.mk _ (G.label Z.label μ))) κ ∘ₗ
        (V.glueIso G Z.label).toLinearMap).rTensor M x =
      (DirectSum.component ℂ Λ (fun μ => V.obj (Labeled.mk _ (G.label Z.label μ))) κ ∘ₗ
        (V.glueIso G Z.label).toLinearMap).rTensor M y := by
  subst hκ
  let i := LinearEquiv.ofBijective (V.map (pairHom h)).hom.hom (bijective_map V _) ≪≫ₗ
    V.unionIso A B
  exact (i.rTensor M).injective ((LinearMap.rTensor_comp_apply M i.toLinearMap _ x).symm.trans
    (Eq.trans e (LinearMap.rTensor_comp_apply M i.toLinearMap _ y)))

/-- **Tensors with equal components are equal.** -/
theorem eq_of_rTensor_pairComponent (h : IsPairLabelling G) {x y : V.obj Z ⊗[ℂ] M}
    (h₀ : (pairComponent V h).rTensor M x = (pairComponent V h).rTensor M y)
    (h₁ : ∀ κ ≠ A.label a, (pairComponent V (h.relabel κ)).rTensor M x =
      (pairComponent V (h.relabel κ)).rTensor M y) : x = y := by
  refine TensorProduct.eq_of_forall_map_eq (fun κ =>
    DirectSum.component ℂ Λ (fun μ => V.obj (Labeled.mk _ (G.label Z.label μ))) κ ∘ₗ
      (V.glueIso G Z.label).toLinearMap) (fun n hn =>
        (V.glueIso G Z.label).map_eq_zero_iff.1 (DFinsupp.ext hn)) fun κ => ?_
  by_cases hκ : κ = A.label a
  · exact rTensor_glueIso_eq h hκ.symm h₀
  · exact rTensor_glueIso_eq (h.relabel κ) (relabel_label_self A a κ) (h₁ κ hκ)

/-- Tensors with equal components are equal, the glued surface second. -/
theorem eq_of_lTensor_pairComponent (h : IsPairLabelling G) {x y : M ⊗[ℂ] V.obj Z}
    (h₀ : (pairComponent V h).lTensor M x = (pairComponent V h).lTensor M y)
    (h₁ : ∀ κ ≠ A.label a, (pairComponent V (h.relabel κ)).lTensor M x =
      (pairComponent V (h.relabel κ)).lTensor M y) : x = y := by
  refine (TensorProduct.comm ℂ M (V.obj Z)).injective (eq_of_rTensor_pairComponent h ?_ ?_)
  · exact (LinearMap.rTensor_comm _ _).trans
      ((congrArg _ h₀).trans (LinearMap.rTensor_comm _ _).symm)
  · exact fun κ hκ => (LinearMap.rTensor_comm _ _).trans
      ((congrArg _ (h₁ κ hκ)).trans (LinearMap.rTensor_comm _ _).symm)

/-- Vectors with equal components are equal. -/
theorem eq_of_pairComponent (h : IsPairLabelling G) {x y : V.obj Z}
    (h₀ : pairComponent V h x = pairComponent V h y)
    (h₁ : ∀ κ ≠ A.label a, pairComponent V (h.relabel κ) x = pairComponent V (h.relabel κ) y) :
    x = y := by
  refine (TensorProduct.rid ℂ (V.obj Z)).symm.injective (eq_of_rTensor_pairComponent h ?_ ?_)
  · exact congrArg (· ⊗ₜ[ℂ] (1 : ℂ)) h₀
  · exact fun κ hκ => congrArg (· ⊗ₜ[ℂ] (1 : ℂ)) (h₁ κ hκ)

end Relabel

/-- Another label changes nothing in the cohomology. -/
instance subsingleton_cohomology_relabel (A : Labeled Λ) (a : A.toMarkedSurface.points) (κ : Λ)
    [h : Subsingleton (singularCohomologyB ℤ A.toMarkedSurface.surface.carrier ℤ 1)] :
    Subsingleton (singularCohomologyB ℤ (relabel A a κ).toMarkedSurface.surface.carrier ℤ 1) :=
  h

variable [Finite Λ]

section Line

variable {C A B AB CA Z : Labeled Λ} {p : C.toMarkedSurface.points}
  {j a : A.toMarkedSurface.points} {b : B.toMarkedSurface.points}
  {a' : CA.toMarkedSurface.points} {j' : AB.toMarkedSurface.points}
  {c₁ : _} {G : (C.toMarkedSurface.union A.toMarkedSurface).Glueing
    (sumInl _ _ p) (sumInr _ _ j) c₁ CA.toMarkedSurface}
  {d : _} {H : (A.toMarkedSurface.union B.toMarkedSurface).Glueing
    (sumInl _ _ a) (sumInr _ _ b) d AB.toMarkedSurface}
  {c₂ : _} {G' : (C.toMarkedSurface.union AB.toMarkedSurface).Glueing
    (sumInl _ _ p) (sumInr _ _ j') c₂ Z.toMarkedSurface}
  {d₁ : _} {H' : (CA.toMarkedSurface.union B.toMarkedSurface).Glueing
    (sumInl _ _ a') (sumInr _ _ b) d₁ Z.toMarkedSurface}
  [Subsingleton (singularCohomologyB ℤ C.toMarkedSurface.surface.carrier ℤ 1)]
  [Subsingleton (singularCohomologyB ℤ AB.toMarkedSurface.surface.carrier ℤ 1)]

/-- **The component of an embedded tensor** along the other glueing of a line. -/
theorem pairComponent_pairEmbedding_assoc
    (h : IsPairLabelling G) (k : IsPairLabelling H) (h' : IsPairLabelling G')
    (k' : IsPairLabelling H') (ha' : G.collapse a' = Sum.inr a.1)
    (hj' : H.collapse j' = Sum.inl j.1)
    (hcomm : ∀ y, y ∉ range H'.seam → y ∉ range G'.seam →
      Equiv.sumAssoc _ _ _ (Sum.map G.collapse id (H'.collapse y)) =
        Sum.map id H.collapse (G'.collapse y))
    (V : BordismB.ModularFunctor Λ) (x : V.obj C) (y : V.obj AB) :
    pairComponent V k' (pairEmbedding V h' (x ⊗ₜ y)) =
      (pairEmbedding V h ∘ₗ TensorProduct.mk ℂ _ _ x).rTensor _ (pairComponent V k y) := by
  refine eq_of_rTensor_pairComponent h ((TensorProduct.assoc ℂ _ _ _).injective ?_) fun κ hκ =>
    (TensorProduct.assoc ℂ _ _ _).injective ?_
  · refine (pairComponent_assoc_of_collapse h k h' k' ha' hj' hcomm V _).trans ?_
    rw [pairComponent_pairEmbedding]
    refine Eq.trans ?_ (congrArg _ (LinearMap.rTensor_comp_apply _ _ _ _))
    have e : pairComponent V h ∘ₗ pairEmbedding V h ∘ₗ TensorProduct.mk ℂ _ _ x =
        TensorProduct.mk ℂ _ _ x := LinearMap.ext fun y => pairComponent_pairEmbedding h _
    rw [e]
    change x ⊗ₜ pairComponent V k y = _
    induction pairComponent V k y with
    | zero => simp
    | tmul u v => rfl
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
  · have hk := k.relabel_left hj' (LabelSet.dual κ)
    refine (pairComponent_assoc_of_collapse (h.relabel κ) hk (h'.relabel κ) k' ha' hj' hcomm V
      _).trans ?_
    rw [pairComponent_relabel_pairEmbedding h' hκ, map_zero]
    refine Eq.trans ?_ (congrArg _ (LinearMap.rTensor_comp_apply _ _ _ _))
    have e : pairComponent V (h.relabel κ) ∘ₗ pairEmbedding V h ∘ₗ TensorProduct.mk ℂ _ _ x = 0 :=
      LinearMap.ext fun y => pairComponent_relabel_pairEmbedding h hκ _
    rw [e]
    simp

/-- The component along the first glueing of a line of a tensor which is embedded along the last. -/
theorem pairComponent_pairEmbedding_assoc_symm
    (h : IsPairLabelling G) (k : IsPairLabelling H) (h' : IsPairLabelling G')
    (k' : IsPairLabelling H') (ha' : G.collapse a' = Sum.inr a.1)
    (hj' : H.collapse j' = Sum.inl j.1)
    (hcomm : ∀ y, y ∉ range H'.seam → y ∉ range G'.seam →
      Equiv.sumAssoc _ _ _ (Sum.map G.collapse id (H'.collapse y)) =
        Sum.map id H.collapse (G'.collapse y))
    (V : BordismB.ModularFunctor Λ) (y : V.obj CA) (z : V.obj B) :
    pairComponent V h' (pairEmbedding V k' (y ⊗ₜ z)) =
      (pairEmbedding V k).lTensor _
        (TensorProduct.assoc ℂ _ _ _ (pairComponent V h y ⊗ₜ z)) := by
  have hν : CA.label a' = A.label a := (G.label_collapse _ _ a' (sumInr _ _ a) ha').symm.trans (h _)
  refine eq_of_lTensor_pairComponent k ?_ fun κ hκ => ?_
  · refine (pairComponent_assoc_of_collapse h k h' k' ha' hj' hcomm V _).symm.trans ?_
    rw [pairComponent_pairEmbedding]
    refine Eq.trans ?_ (LinearMap.lTensor_comp_apply _ _ _ _)
    have e : pairComponent V k ∘ₗ pairEmbedding V k = LinearMap.id :=
      LinearMap.ext fun y => pairComponent_pairEmbedding k _
    rw [e, LinearMap.lTensor_id]
    rfl
  · refine (pairComponent_assoc_of_collapse (h.relabel_right ha' κ) (k.relabel κ) h' (k'.relabel κ)
      ha' hj' hcomm V _).symm.trans ?_
    rw [pairComponent_relabel_pairEmbedding k' (hν ▸ hκ)]
    refine Eq.trans ?_ (LinearMap.lTensor_comp_apply _ _ _ _)
    have e : pairComponent V (k.relabel κ) ∘ₗ pairEmbedding V k = 0 :=
      LinearMap.ext fun y => pairComponent_relabel_pairEmbedding k hκ _
    rw [e]
    simp

/-- **The iterated embeddings of a line agree.** -/
theorem pairEmbedding_assoc
    (h : IsPairLabelling G) (k : IsPairLabelling H) (h' : IsPairLabelling G')
    (k' : IsPairLabelling H') (ha' : G.collapse a' = Sum.inr a.1)
    (hj' : H.collapse j' = Sum.inl j.1)
    (hcomm : ∀ y, y ∉ range H'.seam → y ∉ range G'.seam →
      Equiv.sumAssoc _ _ _ (Sum.map G.collapse id (H'.collapse y)) =
        Sum.map id H.collapse (G'.collapse y))
    (V : BordismB.ModularFunctor Λ) (x : V.obj C) (y : V.obj A) (z : V.obj B) :
    pairEmbedding V k' (pairEmbedding V h (x ⊗ₜ y) ⊗ₜ z) =
      pairEmbedding V h' (x ⊗ₜ pairEmbedding V k (y ⊗ₜ z)) := by
  refine eq_of_pairComponent k' ?_ fun κ hκ => ?_
  · rw [pairComponent_pairEmbedding,
      pairComponent_pairEmbedding_assoc h k h' k' ha' hj' hcomm, pairComponent_pairEmbedding]
    rfl
  · have hν : CA.label a' = A.label a :=
      (G.label_collapse _ _ a' (sumInr _ _ a) ha').symm.trans (h _)
    rw [pairComponent_relabel_pairEmbedding k' hκ]
    refine Eq.trans ?_ (pairComponent_pairEmbedding_assoc (h.relabel_right ha' κ) (k.relabel κ) h'
      (k'.relabel κ) ha' hj' hcomm V x _).symm
    rw [pairComponent_relabel_pairEmbedding k (hν ▸ hκ)]
    exact (map_zero _).symm

end Line

section Star

variable {A B C AB AC Z : Labeled Λ} {p q : A.toMarkedSurface.points}
  {b : B.toMarkedSurface.points} {c : C.toMarkedSurface.points}
  {q' : AB.toMarkedSurface.points} {p' : AC.toMarkedSurface.points}
  {c₁ : _} {G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing
    (sumInl _ _ p) (sumInr _ _ b) c₁ AB.toMarkedSurface}
  {d : _} {H : (A.toMarkedSurface.union C.toMarkedSurface).Glueing
    (sumInl _ _ q) (sumInr _ _ c) d AC.toMarkedSurface}
  {c₂ : _} {G' : (AC.toMarkedSurface.union B.toMarkedSurface).Glueing
    (sumInl _ _ p') (sumInr _ _ b) c₂ Z.toMarkedSurface}
  {d₁ : _} {H' : (AB.toMarkedSurface.union C.toMarkedSurface).Glueing
    (sumInl _ _ q') (sumInr _ _ c) d₁ Z.toMarkedSurface}
  [Subsingleton (singularCohomologyB ℤ A.toMarkedSurface.surface.carrier ℤ 1)]
  [Subsingleton (singularCohomologyB ℤ B.toMarkedSurface.surface.carrier ℤ 1)]
  [Subsingleton (singularCohomologyB ℤ C.toMarkedSurface.surface.carrier ℤ 1)]
  [Subsingleton (singularCohomologyB ℤ AB.toMarkedSurface.surface.carrier ℤ 1)]
  [Subsingleton (singularCohomologyB ℤ AC.toMarkedSurface.surface.carrier ℤ 1)]

/-- **The component of an embedded tensor** along the other glueing of a star. -/
theorem pairComponent_pairEmbedding_rightComm
    (h : IsPairLabelling G) (k : IsPairLabelling H) (h' : IsPairLabelling G')
    (k' : IsPairLabelling H') (hq' : G.collapse q' = Sum.inl q.1)
    (hp' : H.collapse p' = Sum.inl p.1)
    (hcomm : ∀ y ∉ range H'.seam, H'.collapse y ∉ Sum.inl '' range G.seam →
      Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
          (Sum.map G.collapse id (H'.collapse y)) =
        Sum.map H.collapse id (G'.collapse y))
    (V : BordismB.ModularFunctor Λ) (hV : HasSymmetricUnion V) (x : V.obj AB) (z : V.obj C) :
    pairComponent V h' (pairEmbedding V k' (x ⊗ₜ z)) =
      (pairEmbedding V k ∘ₗ (TensorProduct.mk ℂ _ _).flip z).rTensor _ (pairComponent V h x) := by
  have hν : AB.label q' = A.label q :=
    (G.label_collapse _ _ q' (sumInl _ _ q) hq').symm.trans (h _)
  refine eq_of_rTensor_pairComponent k ?_ fun κ hκ => ?_
  · refine (pairComponent_rightComm_of_doubleCut h k h' k' hq' hp' hcomm V hV _).symm.trans ?_
    rw [pairComponent_pairEmbedding]
    refine Eq.trans ?_ (LinearMap.rTensor_comp_apply _ _ _ _)
    have e : pairComponent V k ∘ₗ pairEmbedding V k ∘ₗ (TensorProduct.mk ℂ _ _).flip z =
        (TensorProduct.mk ℂ _ _).flip z := LinearMap.ext fun y => pairComponent_pairEmbedding k _
    rw [e]
    change TensorProduct.rightComm ℂ _ _ _ (pairComponent V h x ⊗ₜ z) = _
    induction pairComponent V h x with
    | zero => simp
    | tmul u v => rfl
    | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
  · refine (pairComponent_rightComm_of_doubleCut (h.relabel_left hq' κ) (k.relabel κ) h'
      (k'.relabel κ) hq' hp' hcomm V hV _).symm.trans ?_
    rw [pairComponent_relabel_pairEmbedding k' (hν ▸ hκ)]
    refine Eq.trans ?_ (LinearMap.rTensor_comp_apply _ _ _ _)
    have e : pairComponent V (k.relabel κ) ∘ₗ pairEmbedding V k ∘ₗ
        (TensorProduct.mk ℂ _ _).flip z = 0 :=
      LinearMap.ext fun y => pairComponent_relabel_pairEmbedding k hκ _
    rw [e]
    simp

/-- **The iterated embeddings of a star agree**, the centre first. -/
theorem pairEmbedding_rightComm
    (h : IsPairLabelling G) (k : IsPairLabelling H) (h' : IsPairLabelling G')
    (k' : IsPairLabelling H') (hq' : G.collapse q' = Sum.inl q.1)
    (hp' : H.collapse p' = Sum.inl p.1)
    (hcomm : ∀ y ∉ range H'.seam, H'.collapse y ∉ Sum.inl '' range G.seam →
      Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
          (Sum.map G.collapse id (H'.collapse y)) =
        Sum.map H.collapse id (G'.collapse y))
    (V : BordismB.ModularFunctor Λ) (hV : HasSymmetricUnion V) (x : V.obj A) (y : V.obj B)
    (z : V.obj C) :
    pairEmbedding V k' (pairEmbedding V h (x ⊗ₜ y) ⊗ₜ z) =
      pairEmbedding V h' (pairEmbedding V k (x ⊗ₜ z) ⊗ₜ y) := by
  refine eq_of_pairComponent h' ?_ fun κ hκ => ?_
  · rw [pairComponent_pairEmbedding,
      pairComponent_pairEmbedding_rightComm h k h' k' hq' hp' hcomm V hV,
      pairComponent_pairEmbedding]
    rfl
  · have hμ : AC.label p' = A.label p :=
      (H.label_collapse _ _ p' (sumInl _ _ p) hp').symm.trans (k _)
    rw [pairComponent_relabel_pairEmbedding h' hκ]
    refine (pairComponent_pairEmbedding_rightComm (h.relabel κ) (k.relabel_left hp' κ)
      (h'.relabel κ) k' hq' hp' hcomm V hV _ z).trans ?_
    rw [pairComponent_relabel_pairEmbedding h (hμ ▸ hκ)]
    exact map_zero _

end Star

end FarTopology.ConformalBlocks
