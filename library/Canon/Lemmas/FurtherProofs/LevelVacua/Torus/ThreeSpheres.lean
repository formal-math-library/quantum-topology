/-
Three spheres glued in a line or in a star, for all labels at once.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairSpheres
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SpherePairs

/-!
# Three spheres for all labels

Three spheres in a line, or in a star, are glued in two orders to one sphere.  The glued sphere, the
two glueings and the way in which their marked points correspond do not depend on the labels, and
for all labels the iterated components of the two orders agree.  When the components are injective,
which is so as soon as the other labels of the glued points have zero spaces, the embedded tensors
agree as well.

## Main results

* `LevelVacua.exists_line`, `LevelVacua.exists_star`: the two orders of glueing.
* `LevelVacua.injective_pairComponent`: when a component is injective.
* `LevelVacua.pairEmbedding_line`, `LevelVacua.pairEmbedding_star`: the embedded tensors.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface AlgebraicTopology Set
open FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace LevelVacua

variable {Λ : Type} [LabelSet Λ]

section Line

variable {C A B CA AB : MarkedSurface} {p : C.points} {j a : A.points} {b : B.points}
  {a' : CA.points} {j' : AB.points}

/-- **Three spheres in a line**, glued in the two orders for all labels at once. -/
theorem exists_line [Finite Λ] (hC : IsSphere C) (hA : IsSphere A) (hB : IsSphere B) (hja : j ≠ a)
    {c : _} (G : (C.union A).Glueing (sumInl _ _ p) (sumInr _ _ j) c CA)
    {d : _} (H : (A.union B).Glueing (sumInl _ _ a) (sumInr _ _ b) d AB)
    (ha' : G.collapse a' = Sum.inr a.1) (hj' : H.collapse j' = Sum.inl j.1) :
    ∃ (Z : MarkedSurface) (c₂ : _) (d₁ : _)
      (G' : (C.union AB).Glueing (sumInl _ _ p) (sumInr _ _ j') c₂ Z)
      (H' : (CA.union B).Glueing (sumInl _ _ a') (sumInr _ _ b) d₁ Z),
      IsSphere Z ∧ (∀ y : Z.points, Equiv.sumAssoc _ _ _ (Sum.map G.collapse id (H'.collapse y)) =
        Sum.map id H.collapse (G'.collapse y)) ∧
      ∀ (lC : C.points → Λ) (lA : A.points → Λ) (lB : B.points → Λ)
        (lCA : CA.points → Λ) (lAB : AB.points → Λ)
        (h : IsPairLabelling (A := Labeled.mk C lC) (B := Labeled.mk A lA)
          (Z := Labeled.mk CA lCA) G)
        (k : IsPairLabelling (A := Labeled.mk A lA) (B := Labeled.mk B lB)
          (Z := Labeled.mk AB lAB) H),
        ∃ (m : Z.points → Λ) (h' : IsPairLabelling (A := Labeled.mk C lC) (B := Labeled.mk AB lAB)
            (Z := Labeled.mk Z m) G')
          (k' : IsPairLabelling (A := Labeled.mk CA lCA) (B := Labeled.mk B lB)
            (Z := Labeled.mk Z m) H'),
          ∀ (U : BordismB.ModularFunctor Λ) (z : U.obj (Labeled.mk Z m)),
            TensorProduct.assoc ℂ _ _ _ (TensorProduct.map (pairComponent U h) LinearMap.id
              (pairComponent U k' z)) =
            TensorProduct.map LinearMap.id (pairComponent U k) (pairComponent U h' z) := by
  have hAB := isSphere_of_glueing hA hB H
  have hCA := isSphere_of_glueing hC hA G
  have := hC.subsingleton_cohomology
  have := hAB.subsingleton_cohomology
  have := subsingleton_cohomology_union C AB
  obtain ⟨_, G₁, hG₁⟩ := exists_glueing_union G B
  obtain ⟨_, G₂', hG₂'⟩ := exists_glueing_union_right (T := C) H
  let σ : Morphism.MarkedDiffeo ((C.union A).union B) (C.union (A.union B)) :=
    ⟨ClosedOrientedManifold.sumAssoc _ _ _, isMarkedDiffeo_sumAssoc _ _ _⟩
  obtain ⟨a₀, b₀, _, G₂, ha₀, hb₀, hG₂⟩ :=
    exists_glueing_of_source_markedDiffeo G₂' ⟨σ.1.symm, σ.2.symm⟩
  obtain rfl : a₀ = sumInl _ _ (sumInr _ _ a) := Subtype.ext ha₀.symm
  obtain rfl : b₀ = sumInr _ _ b := Subtype.ext hb₀.symm
  have hσ : ∀ w, σ.1 (G₂.collapse w) = Sum.map id H.collapse w := fun w => by
    rw [hG₂]
    exact (σ.1.apply_symm_apply _).trans (hG₂' w)
  obtain ⟨Z, d₀, G₀, hZ⟩ := exists_glueing_union_isSphere hCA hB a' b
  have := hZ.subsingleton_cohomology
  have ha : G₁.collapse (sumInl _ _ a').1 = (sumInl _ _ (sumInr _ _ a)).1 :=
    (hG₁ _).trans (congrArg Sum.inl ha')
  have hb : G₁.collapse (sumInr _ _ b).1 = (sumInr _ _ b).1 := hG₁ _
  have hp : G₂.collapse (sumInl _ _ p).1 = (sumInl _ _ (sumInl _ _ p)).1 :=
    σ.1.injective (hσ _)
  have hq : G₂.collapse (sumInr _ _ j').1 = (sumInl _ _ (sumInr _ _ j)).1 :=
    σ.1.injective ((hσ _).trans (congrArg Sum.inr hj'))
  obtain ⟨d₁, c₂, H', G', hG⟩ := exists_doubleGlueing G₁ G₂ G₀
    ⟨fun e => Sum.inl_ne_inr (Sum.inl_injective (congrArg Subtype.val e)),
      fun e => Sum.inl_ne_inr (congrArg Subtype.val e),
      fun e => hja (Subtype.ext (Sum.inr_injective (Sum.inl_injective (congrArg Subtype.val e)))),
      fun e => Sum.inl_ne_inr (congrArg Subtype.val e)⟩ ha hb hp hq
  have hcomm : ∀ y ∉ range H'.seam, H'.collapse y ∉ Sum.inl '' range G.seam →
      Equiv.sumAssoc _ _ _ (Sum.map G.collapse id (H'.collapse y)) =
        Sum.map id H.collapse (G'.collapse y) := by
    refine fun y hy hy' => (congrArg σ.1 (hG₁ (H'.collapse y))).symm.trans
      ((congrArg σ.1 (hG y hy fun hw => hy' ?_)).trans (hσ _))
    have key : ∀ u : CA.surface.carrier ⊕ B.surface.carrier,
        Sum.map G.collapse id u = Sum.inl (Sum.inl p.1) → u ∈ Sum.inl '' range G.seam := by
      rintro (u | u) e
      · exact ⟨u, (G.mem_range_seam_iff u).2 (Sum.inl_injective e), rfl⟩
      · exact absurd e Sum.inr_ne_inl
    exact key _ ((hG₁ _).symm.trans ((G₁.mem_range_seam_iff _).1 hw))
  have hpoints (y : Z.points) := hcomm y ((H'.mem_points_iff y).1 y.2).1 fun ⟨w, hw, he⟩ =>
    ((G.mem_points_iff w).1 (Finset.inl_mem_disjSum.1
      (he ▸ ((H'.mem_points_iff y).1 y.2).2))).1 hw
  refine ⟨Z, c₂, d₁, G', H', hZ, hpoints, fun lC lA lB lCA lAB h k => ?_⟩
  have hν : lCA a' = lA a :=
    (G.label_collapse _ _ a' (sumInr _ _ a) ha').symm.trans (h _)
  obtain ⟨m, k'⟩ := exists_isPairLabelling_of_glueing (A := Labeled.mk CA lCA)
    (B := Labeled.mk B lB) H' (k.label_right.trans (congrArg LabelSet.dual hν.symm))
  have h' : IsPairLabelling (A := Labeled.mk C lC) (B := Labeled.mk AB lAB)
      (Z := Labeled.mk Z m) G' := by
    have hj : lAB j' = lA j := k.label_eq j' (sumInl _ _ j) hj'
    refine label_eq_of_collapse G' rfl (hj.trans h.label_right) fun y x e => ?_
    have hy := hpoints y
    obtain ⟨s | s, hs⟩ := x <;> rw [e] at hy <;>
      rcases k'.point_cases y with ⟨w, -, hw, hl⟩ | ⟨w, -, hw, hl⟩ <;> rw [hw] at hy
    · rcases h.point_cases w with ⟨v, -, hv, hl'⟩ | ⟨v, -, hv, hl'⟩ <;>
        replace hy := (congrArg (Equiv.sumAssoc _ _ _ ∘ Sum.inl) hv).symm.trans hy
      · exact hl.trans (hl'.trans (congrArg lC (Subtype.ext (Sum.inl_injective hy))))
      · exact absurd hy Sum.inr_ne_inl
    · exact absurd hy Sum.inr_ne_inl
    · rcases h.point_cases w with ⟨v, -, hv, hl'⟩ | ⟨v, -, hv, hl'⟩ <;>
        replace hy := (congrArg (Equiv.sumAssoc _ _ _ ∘ Sum.inl) hv).symm.trans hy
      · exact absurd hy Sum.inl_ne_inr
      · exact hl.trans (hl'.trans (k.label_eq ⟨s, Finset.inr_mem_disjSum.1 hs⟩ (sumInl _ _ v)
          (Sum.inr_injective hy).symm).symm)
    · exact hl.trans (k.label_eq ⟨s, Finset.inr_mem_disjSum.1 hs⟩ (sumInr _ _ w)
        (Sum.inr_injective hy).symm).symm
  have : Subsingleton (singularCohomologyB ℤ (Labeled.mk C lC).toMarkedSurface.surface.carrier ℤ
    1) := hC.subsingleton_cohomology
  have : Subsingleton (singularCohomologyB ℤ (Labeled.mk AB lAB).toMarkedSurface.surface.carrier ℤ
    1) := hAB.subsingleton_cohomology
  exact ⟨m, h', k', fun U z => pairComponent_assoc_of_doubleCut h k h' k' ha' hj' hcomm U z⟩

end Line

section Star

variable {C A B CB AB : MarkedSurface} {p : C.points} {a : A.points} {i b : B.points}
  {b' : CB.points} {i' : AB.points}

/-- **Three spheres in a star**, glued in the two orders for all labels at once. -/
theorem exists_star [Finite Λ] (hC : IsSphere C) (hA : IsSphere A) (hB : IsSphere B) (hib : i ≠ b)
    {c : _} (G : (C.union B).Glueing (sumInl _ _ p) (sumInr _ _ i) c CB)
    {d : _} (H : (A.union B).Glueing (sumInl _ _ a) (sumInr _ _ b) d AB)
    (hb' : G.collapse b' = Sum.inr b.1) (hi' : H.collapse i' = Sum.inr i.1) :
    ∃ (Z : MarkedSurface) (c₂ : _) (d₁ : _)
      (G' : (C.union AB).Glueing (sumInl _ _ p) (sumInr _ _ i') c₂ Z)
      (H' : (A.union CB).Glueing (sumInl _ _ a) (sumInr _ _ b') d₁ Z),
      IsSphere Z ∧ (∀ y : Z.points, Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl
        (Sum.inr ∘ Sum.inr)) (Sum.map id G.collapse (H'.collapse y)) =
          Sum.map id H.collapse (G'.collapse y)) ∧
      ∀ (lC : C.points → Λ) (lA : A.points → Λ) (lB : B.points → Λ)
        (lCB : CB.points → Λ) (lAB : AB.points → Λ)
        (h : IsPairLabelling (A := Labeled.mk C lC) (B := Labeled.mk B lB)
          (Z := Labeled.mk CB lCB) G)
        (k : IsPairLabelling (A := Labeled.mk A lA) (B := Labeled.mk B lB)
          (Z := Labeled.mk AB lAB) H),
        ∃ (m : Z.points → Λ) (h' : IsPairLabelling (A := Labeled.mk C lC) (B := Labeled.mk AB lAB)
            (Z := Labeled.mk Z m) G')
          (k' : IsPairLabelling (A := Labeled.mk A lA) (B := Labeled.mk CB lCB)
            (Z := Labeled.mk Z m) H'),
          ∀ (U : BordismB.ModularFunctor Λ), HasSymmetricUnion U → ∀ z : U.obj (Labeled.mk Z m),
            TensorProduct.leftComm ℂ _ _ _ (TensorProduct.map LinearMap.id (pairComponent U h)
              (pairComponent U k' z)) =
            TensorProduct.map LinearMap.id (pairComponent U k) (pairComponent U h' z) := by
  have hAB := isSphere_of_glueing hA hB H
  have hCB := isSphere_of_glueing hC hB G
  have := hA.subsingleton_cohomology
  have := hCB.subsingleton_cohomology
  have := subsingleton_cohomology_union A CB
  obtain ⟨_, G₁', hG₁'⟩ := exists_glueing_union_right (T := A) G
  obtain ⟨_, G₂, hG₂⟩ := exists_glueing_union_right (T := C) H
  obtain ⟨τ, hτ₁, hτ₂, hτ₃⟩ := exists_markedDiffeo_leftExchange A C B
  obtain ⟨p₀, q₀, _, G₁, hp₀, hq₀, hG₁⟩ := exists_glueing_of_source_markedDiffeo G₁' τ
  obtain rfl : p₀ = sumInl _ _ p := Subtype.ext (hp₀.symm.trans (hτ₂ _))
  obtain rfl : q₀ = sumInr _ _ (sumInr _ _ i) := Subtype.ext (hq₀.symm.trans (hτ₃ _))
  have hτ : ∀ w, G₁.collapse w =
      Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
        (Sum.map id G.collapse w) := fun w => by
    have key : ∀ u, τ.1 u =
        Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) u := by
      rintro (u | u | u)
      exacts [hτ₁ u, hτ₂ u, hτ₃ u]
    exact (hG₁ w).trans ((congrArg τ.1 (hG₁' w)).trans (key _))
  obtain ⟨Z, d₀, G₀, hZ⟩ := exists_glueing_union_isSphere hA hCB a b'
  have := hZ.subsingleton_cohomology
  have ha : G₁.collapse (sumInl _ _ a).1 = (sumInr _ _ (sumInl _ _ a)).1 := hτ _
  have hb : G₁.collapse (sumInr _ _ b').1 = (sumInr _ _ (sumInr _ _ b)).1 :=
    (hτ _).trans (congrArg (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) hb')
  have hp : G₂.collapse (sumInl _ _ p).1 = (sumInl _ _ p).1 := hG₂ _
  have hq : G₂.collapse (sumInr _ _ i').1 = (sumInr _ _ (sumInr _ _ i)).1 :=
    (hG₂ _).trans (congrArg Sum.inr hi')
  obtain ⟨d₁, c₂, H', G', hG⟩ := exists_doubleGlueing G₁ G₂ G₀
    ⟨fun e => Sum.inl_ne_inr (congrArg Subtype.val e),
      fun e => Sum.inl_ne_inr (congrArg Subtype.val e),
      fun e => Sum.inr_ne_inl (Sum.inr_injective (congrArg Subtype.val e)),
      fun e => hib (Subtype.ext (Sum.inr_injective (Sum.inr_injective (congrArg Subtype.val e))))⟩
    ha hb hp hq
  have hcomm : ∀ y ∉ range H'.seam, H'.collapse y ∉ Sum.inr '' range G.seam →
      Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
          (Sum.map id G.collapse (H'.collapse y)) =
        Sum.map id H.collapse (G'.collapse y) := by
    refine fun y hy hy' => (hτ (H'.collapse y)).symm.trans
      ((hG y hy fun hw => hy' ?_).trans (hG₂ _))
    have key : ∀ u : A.surface.carrier ⊕ CB.surface.carrier,
        Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
            (Sum.map id G.collapse u) = Sum.inl p.1 →
          u ∈ Sum.inr '' range G.seam := by
      rintro (u | u) e
      · exact absurd e Sum.inr_ne_inl
      · refine ⟨u, (G.mem_range_seam_iff u).2 ?_, rfl⟩
        rcases hs : G.collapse u with s | s <;>
          replace e := (congrArg (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) hs).symm.trans e
        · exact congrArg Sum.inl (Sum.inl_injective e)
        · exact absurd e Sum.inr_ne_inl
    exact key _ ((hτ _).symm.trans ((G₁.mem_range_seam_iff _).1 hw))
  have hpoints (y : Z.points) := hcomm y ((H'.mem_points_iff y).1 y.2).1 fun ⟨w, hw, he⟩ =>
    ((G.mem_points_iff w).1 (Finset.inr_mem_disjSum.1
      (he ▸ ((H'.mem_points_iff y).1 y.2).2))).1 hw
  refine ⟨Z, c₂, d₁, G', H', hZ, hpoints, fun lC lA lB lCB lAB h k => ?_⟩
  have hbb : lCB b' = lB b := h.label_eq b' (sumInr _ _ b) hb'
  obtain ⟨m, k'⟩ := exists_isPairLabelling_of_glueing (A := Labeled.mk A lA)
    (B := Labeled.mk CB lCB) H' (hbb.trans k.label_right)
  have h' : IsPairLabelling (A := Labeled.mk C lC) (B := Labeled.mk AB lAB)
      (Z := Labeled.mk Z m) G' := by
    have hi : lAB i' = lB i := k.label_eq i' (sumInr _ _ i) hi'
    refine label_eq_of_collapse G' rfl (hi.trans h.label_right) fun y x e => ?_
    have hy := hpoints y
    obtain ⟨s | s, hs⟩ := x <;> rw [e] at hy <;>
      rcases k'.point_cases y with ⟨w, -, hw, hl⟩ | ⟨w, -, hw, hl⟩ <;> rw [hw] at hy
    · exact absurd hy Sum.inr_ne_inl
    · rcases h.point_cases w with ⟨v, -, hv, hl'⟩ | ⟨v, -, hv, hl'⟩ <;>
        replace hy := (congrArg (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) hv).symm.trans hy
      · exact hl.trans (hl'.trans (congrArg lC (Subtype.ext (Sum.inl_injective hy))))
      · exact absurd hy Sum.inr_ne_inl
    · exact hl.trans (k.label_eq ⟨s, Finset.inr_mem_disjSum.1 hs⟩ (sumInl _ _ w)
        (Sum.inr_injective hy).symm).symm
    · rcases h.point_cases w with ⟨v, -, hv, hl'⟩ | ⟨v, -, hv, hl'⟩ <;>
        replace hy := (congrArg (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) hv).symm.trans hy
      · exact absurd hy Sum.inl_ne_inr
      · exact hl.trans (hl'.trans (k.label_eq ⟨s, Finset.inr_mem_disjSum.1 hs⟩ (sumInr _ _ v)
          (Sum.inr_injective hy).symm).symm)
  have : Subsingleton (singularCohomologyB ℤ (Labeled.mk C lC).toMarkedSurface.surface.carrier ℤ
    1) := hC.subsingleton_cohomology
  have : Subsingleton (singularCohomologyB ℤ (Labeled.mk A lA).toMarkedSurface.surface.carrier ℤ
    1) := hA.subsingleton_cohomology
  have : Subsingleton (singularCohomologyB ℤ (Labeled.mk B lB).toMarkedSurface.surface.carrier ℤ
    1) := hB.subsingleton_cohomology
  have : Subsingleton (singularCohomologyB ℤ (Labeled.mk AB lAB).toMarkedSurface.surface.carrier ℤ
    1) := hAB.subsingleton_cohomology
  have : Subsingleton (singularCohomologyB ℤ (Labeled.mk CB lCB).toMarkedSurface.surface.carrier ℤ
    1) := hCB.subsingleton_cohomology
  exact ⟨m, h', k', fun U hU z =>
    pairComponent_leftComm_of_doubleCut h k h' k' hb' hi' hcomm U hU z⟩

end Star

section Embedding

variable [Finite Λ] {V : BordismB.ModularFunctor Λ}

section Pair

variable {A B Z : Labeled Λ} {a : A.toMarkedSurface.points} {b : B.toMarkedSurface.points} {c : _}
  {G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b) c
    Z.toMarkedSurface}

/-- When the other labels of the glued points have zero spaces, a vector is given by one
component. -/
theorem injective_pairComponent (h : IsPairLabelling G) (hs : ∀ μ, μ ≠ A.label a →
      Subsingleton (V.obj (relabel A a μ) ⊗[ℂ] V.obj (relabel B b (LabelSet.dual μ)))) :
    Function.Injective (pairComponent V h) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => eq_zero_of_pairComponent h fun μ => ?_
  by_cases hμ : μ = A.label a
  · subst hμ
    exact of_relabel_self h (fun la lb h' => pairComponent V h' x = 0 →
      pairComponent V (h.relabel (A.label a)) x = 0) (fun e => e) hx
  · have := hs μ hμ
    exact Subsingleton.elim _ _

/-- Then the embedding is the inverse of the component. -/
theorem pairEmbedding_pairComponent {h : IsPairLabelling G}
    (hs : Function.Injective (pairComponent V h)) (x : V.obj Z) :
    pairEmbedding V h (pairComponent V h x) = x :=
  hs (pairComponent_pairEmbedding h _)

end Pair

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
  {h : IsPairLabelling G} {k : IsPairLabelling H} {h' : IsPairLabelling G'}
  {k' : IsPairLabelling H'}

/-- **Embeddings of a line** of three surfaces, when two of its components are injective. -/
theorem pairEmbedding_line (hz : ∀ z, TensorProduct.assoc ℂ _ _ _ (TensorProduct.map
      (pairComponent V h) LinearMap.id (pairComponent V k' z)) =
        TensorProduct.map LinearMap.id (pairComponent V k) (pairComponent V h' z))
    (hi : Function.Injective (pairComponent V h) ∧ Function.Injective (pairComponent V k') ∨
      Function.Injective (pairComponent V k) ∧ Function.Injective (pairComponent V h'))
    (x : V.obj C) (y : V.obj A) (u : V.obj B) :
    pairEmbedding V h' (x ⊗ₜ pairEmbedding V k (y ⊗ₜ u)) =
      pairEmbedding V k' (pairEmbedding V h (x ⊗ₜ y) ⊗ₜ u) := by
  have h1 := hz (pairEmbedding V h' (x ⊗ₜ pairEmbedding V k (y ⊗ₜ u)))
  have h2 := hz (pairEmbedding V k' (pairEmbedding V h (x ⊗ₜ y) ⊗ₜ u))
  rw [pairComponent_pairEmbedding, TensorProduct.map_tmul, pairComponent_pairEmbedding] at h1 h2
  rcases hi with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · refine h4 (Module.Flat.rTensor_preserves_injective_linearMap (M := V.obj B) _ h3
      ((TensorProduct.assoc ℂ _ _ _).injective (h1.trans ?_)))
    rw [pairComponent_pairEmbedding, LinearMap.rTensor_tmul, pairComponent_pairEmbedding]
    rfl
  · refine h4 (Module.Flat.lTensor_preserves_injective_linearMap (M := V.obj C) _ h3
      (Eq.trans ?_ h2))
    rw [pairComponent_pairEmbedding, LinearMap.lTensor_tmul, pairComponent_pairEmbedding]
    rfl

end Line

section Star

variable {C A B CB AB Z : Labeled Λ} {p : C.toMarkedSurface.points}
  {a : A.toMarkedSurface.points} {i b : B.toMarkedSurface.points}
  {b' : CB.toMarkedSurface.points} {i' : AB.toMarkedSurface.points}
  {c₁ : _} {G : (C.toMarkedSurface.union B.toMarkedSurface).Glueing
    (sumInl _ _ p) (sumInr _ _ i) c₁ CB.toMarkedSurface}
  {d : _} {H : (A.toMarkedSurface.union B.toMarkedSurface).Glueing
    (sumInl _ _ a) (sumInr _ _ b) d AB.toMarkedSurface}
  {c₂ : _} {G' : (C.toMarkedSurface.union AB.toMarkedSurface).Glueing
    (sumInl _ _ p) (sumInr _ _ i') c₂ Z.toMarkedSurface}
  {d₁ : _} {H' : (A.toMarkedSurface.union CB.toMarkedSurface).Glueing
    (sumInl _ _ a) (sumInr _ _ b') d₁ Z.toMarkedSurface}
  {h : IsPairLabelling G} {k : IsPairLabelling H} {h' : IsPairLabelling G'}
  {k' : IsPairLabelling H'}

/-- **Embeddings of a star** of three surfaces, when two of its components are injective. -/
theorem pairEmbedding_star (hz : ∀ z, TensorProduct.leftComm ℂ _ _ _ (TensorProduct.map
      LinearMap.id (pairComponent V h) (pairComponent V k' z)) =
        TensorProduct.map LinearMap.id (pairComponent V k) (pairComponent V h' z))
    (hh : Function.Injective (pairComponent V h)) (hk : Function.Injective (pairComponent V k'))
    (x : V.obj C) (y : V.obj A) (u : V.obj B) :
    pairEmbedding V h' (x ⊗ₜ pairEmbedding V k (y ⊗ₜ u)) =
      pairEmbedding V k' (y ⊗ₜ pairEmbedding V h (x ⊗ₜ u)) := by
  have h1 := hz (pairEmbedding V h' (x ⊗ₜ pairEmbedding V k (y ⊗ₜ u)))
  rw [pairComponent_pairEmbedding, TensorProduct.map_tmul, pairComponent_pairEmbedding] at h1
  refine hk (Module.Flat.lTensor_preserves_injective_linearMap (M := V.obj A) _ hh
    ((TensorProduct.leftComm ℂ _ _ _).injective (h1.trans ?_)))
  rw [pairComponent_pairEmbedding, LinearMap.lTensor_tmul, pairComponent_pairEmbedding]
  rfl

end Star

end Embedding

end LevelVacua
