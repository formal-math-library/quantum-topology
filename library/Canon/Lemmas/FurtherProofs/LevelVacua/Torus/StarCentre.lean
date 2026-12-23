/-
The components of two surfaces glued to a first one agree in either order.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairStar

/-!
# Components of three surfaces in a star, the centre first

Two surfaces `B` and `C` are glued to two points of a surface `A`, which is the first summand of
each union.  The iterated components of the two orders agree after the exchange of the last two
factors.

## Main results

* `FarTopology.ConformalBlocks.rightComm_unionIso`: the exchange of the last two of three summands
  exchanges the factors.
* `FarTopology.ConformalBlocks.pairComponent_rightComm_of_doubleCut`: the two iterated components.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface AlgebraicTopology Set
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

/-- The exchange of the last two of three marked surfaces. -/
theorem exists_markedDiffeo_rightExchange (A B C : MarkedSurface) :
    ∃ τ : Morphism.MarkedDiffeo ((A.union B).union C) ((A.union C).union B),
      (∀ x, τ.1 (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inl x)) ∧
        (∀ y, τ.1 (Sum.inl (Sum.inr y)) = Sum.inr y) ∧
          ∀ z, τ.1 (Sum.inr z) = Sum.inl (Sum.inr z) := by
  obtain ⟨φ, hφ₁, hφ₂⟩ := Comparison.exists_markedDiffeo_exchange B C
  refine ⟨Morphism.MarkedDiffeo.trans (Morphism.MarkedDiffeo.trans
      (⟨ClosedOrientedManifold.sumAssoc _ _ _, isMarkedDiffeo_sumAssoc A B C⟩ :
        Morphism.MarkedDiffeo ((A.union B).union C) (A.union (B.union C)))
      (Morphism.MarkedDiffeo.sum ⟨Diffeomorph.refl _ _ _, Morphism.isMarkedDiffeo_refl A⟩ φ))
    (⟨(ClosedOrientedManifold.sumAssoc _ _ _).symm, (isMarkedDiffeo_sumAssoc A C B).symm⟩ :
      Morphism.MarkedDiffeo (A.union (C.union B)) ((A.union C).union B)),
    fun x => rfl, fun y => ?_, fun z => ?_⟩
  · exact congrArg (fun w => (Equiv.sumAssoc _ _ _).symm (Sum.inr w)) (hφ₁ y)
  · exact congrArg (fun w => (Equiv.sumAssoc _ _ _).symm (Sum.inr w)) (hφ₂ z)

variable {Λ : Type} [LabelSet Λ] [Finite Λ]

/-- **The exchange of the last two of three summands exchanges the factors.** -/
theorem rightComm_unionIso {U : BordismB.ModularFunctor Λ} (hU : HasSymmetricUnion U)
    (A B C : Labeled Λ)
    [Subsingleton (singularCohomologyB ℤ A.toMarkedSurface.surface.carrier ℤ 1)]
    [Subsingleton (singularCohomologyB ℤ B.toMarkedSurface.surface.carrier ℤ 1)]
    [Subsingleton (singularCohomologyB ℤ C.toMarkedSurface.surface.carrier ℤ 1)]
    (τ : Morphism.MarkedDiffeo ((A.sum B).sum C).toMarkedSurface
      ((A.sum C).sum B).toMarkedSurface)
    (h₁ : ∀ x, τ.1 (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inl x))
    (h₂ : ∀ y, τ.1 (Sum.inl (Sum.inr y)) = Sum.inr y)
    (h₃ : ∀ z, τ.1 (Sum.inr z) = Sum.inl (Sum.inr z))
    (T : (A.sum B).sum C ⟶ (A.sum C).sum B) (hT : T.toMorphism = ⟨Quot.mk _ τ, 0⟩)
    (x : U.obj ((A.sum B).sum C)) :
    TensorProduct.rightComm ℂ _ _ _ (TensorProduct.map (U.unionIso A B).toLinearMap LinearMap.id
        (U.unionIso (A.sum B) C x)) =
      TensorProduct.map (U.unionIso A C).toLinearMap LinearMap.id
        (U.unionIso (A.sum C) B (U.map T x)) := by
  obtain ⟨φ, hφ₁, hφ₂⟩ :=
    Comparison.exists_markedDiffeo_exchange B.toMarkedSurface C.toMarkedSurface
  let sw : B.sum C ⟶ C.sum B := ⟨⟨Quot.mk _ φ, 0⟩, Morphism.preservesLabels_of_mk φ rfl (by
    rintro ⟨(u | u), hu⟩
    · exact congrArg (C.sum B).label (Subtype.ext (hφ₁ u) : _ =
        sumInr C.toMarkedSurface B.toMarkedSurface ⟨u, Finset.inl_mem_disjSum.1 hu⟩)
    · exact congrArg (C.sum B).label (Subtype.ext (hφ₂ u) : _ =
        sumInl C.toMarkedSurface B.toMarkedSurface ⟨u, Finset.inr_mem_disjSum.1 hu⟩))⟩
  let g : A.sum (B.sum C) ⟶ A.sum (C.sum B) := ⟨_, preservesLabels_sum (𝟙 A) sw⟩
  have e : U.map (Labeled.sumAssoc A C B) (U.map T x) =
      U.map g (U.map (Labeled.sumAssoc A B C) x) := by
    refine (map_comp_apply U _ _ _).symm.trans ((map_congr_toMorphism ?_ _).trans
      (map_comp_apply U _ _ _))
    have := subsingleton_cohomology_union C.toMarkedSurface B.toMarkedSurface
    have : Subsingleton
        (singularCohomologyB ℤ (A.sum (C.sum B)).toMarkedSurface.surface.carrier ℤ 1) :=
      subsingleton_cohomology_union A.toMarkedSurface
        (C.toMarkedSurface.union B.toMarkedSurface)
    show (Labeled.sumAssoc A C B).toMorphism.comp T.toMorphism =
      g.toMorphism.comp (Labeled.sumAssoc A B C).toMorphism
    rw [hT]
    refine Morphism.ext (congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext ?_)))
      ((Morphism.comp_weight_of_subsingleton _ _).trans (Eq.trans (by rfl)
        (Morphism.comp_weight_of_subsingleton g.toMorphism
          (Labeled.sumAssoc A B C).toMorphism).symm))
    rintro ((u | u) | u)
    · exact congrArg (Equiv.sumAssoc _ _ _) (h₁ u)
    · exact (congrArg (Equiv.sumAssoc _ _ _) (h₂ u)).trans (congrArg Sum.inr (hφ₁ u)).symm
    · exact (congrArg (Equiv.sumAssoc _ _ _) (h₃ u)).trans (congrArg Sum.inr (hφ₂ u)).symm
  have key : ∀ w : (U.obj A ⊗[ℂ] U.obj B) ⊗[ℂ] U.obj C,
      TensorProduct.assoc ℂ _ _ _ (TensorProduct.rightComm ℂ _ _ _ w) =
        TensorProduct.map LinearMap.id (TensorProduct.comm ℂ (U.obj B) (U.obj C)).toLinearMap
          (TensorProduct.assoc ℂ _ _ _ w) := fun w => by
    induction w with
    | zero => simp
    | tmul u v =>
      induction u with
      | zero => simp
      | tmul u₁ u₂ => simp
      | add u₁ u₂ h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
    | add u v h h' => simp only [map_add, h, h']
  have hsw : (U.unionIso C B).toLinearMap ∘ₗ (U.map sw).hom.hom =
      (TensorProduct.comm ℂ (U.obj B) (U.obj C)).toLinearMap ∘ₗ (U.unionIso B C).toLinearMap :=
    LinearMap.ext fun v => hU B C sw φ rfl hφ₁ hφ₂ v
  refine (TensorProduct.assoc ℂ _ _ _).injective ?_
  rw [key, U.unionIso_assoc, U.unionIso_assoc, e, U.unionIso_map (𝟙 A) sw g rfl, U.map_id]
  refine (TensorProduct.map_map _ _ _ _ _).trans
    (Eq.trans ?_ (TensorProduct.map_map _ _ _ _ _).symm)
  exact LinearMap.congr_fun (congrArg (fun m => TensorProduct.map _ m) hsw).symm _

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

/-- **The iterated components of a star agree**, the centre first. -/
theorem pairComponent_rightComm_of_doubleCut
    [Subsingleton (singularCohomologyB ℤ A.toMarkedSurface.surface.carrier ℤ 1)]
    [Subsingleton (singularCohomologyB ℤ B.toMarkedSurface.surface.carrier ℤ 1)]
    [Subsingleton (singularCohomologyB ℤ C.toMarkedSurface.surface.carrier ℤ 1)]
    [Subsingleton (singularCohomologyB ℤ AB.toMarkedSurface.surface.carrier ℤ 1)]
    [Subsingleton (singularCohomologyB ℤ AC.toMarkedSurface.surface.carrier ℤ 1)]
    (h : IsPairLabelling G) (k : IsPairLabelling H) (h' : IsPairLabelling G')
    (k' : IsPairLabelling H') (hq' : G.collapse q' = Sum.inl q.1)
    (hp' : H.collapse p' = Sum.inl p.1)
    (hcomm : ∀ y ∉ range H'.seam, H'.collapse y ∉ Sum.inl '' range G.seam →
      Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
          (Sum.map G.collapse id (H'.collapse y)) =
        Sum.map H.collapse id (G'.collapse y))
    (U : BordismB.ModularFunctor Λ) (hU : HasSymmetricUnion U) (z : U.obj Z) :
    TensorProduct.rightComm ℂ _ _ _ (TensorProduct.map (pairComponent U h) LinearMap.id
        (pairComponent U k' z)) =
      TensorProduct.map (pairComponent U k) LinearMap.id (pairComponent U h' z) := by
  have := subsingleton_cohomology_union AB.toMarkedSurface C.toMarkedSurface
  have := subsingleton_cohomology_union A.toMarkedSurface C.toMarkedSurface
  have := subsingleton_cohomology_union (A.toMarkedSurface.union C.toMarkedSurface)
    B.toMarkedSurface
  obtain ⟨_, G₁', hG₁'⟩ := exists_glueing_union G C.toMarkedSurface
  obtain ⟨_, G₂, hG₂⟩ := exists_glueing_union H B.toMarkedSurface
  obtain ⟨τ, hτ₁, hτ₂, hτ₃⟩ :=
    exists_markedDiffeo_rightExchange A.toMarkedSurface B.toMarkedSurface C.toMarkedSurface
  obtain ⟨p₀, q₀, _, G₁, hp₀, hq₀, hG₁⟩ := exists_glueing_of_source_markedDiffeo G₁' τ
  obtain rfl : p₀ = sumInl _ _ (sumInl _ _ p) := Subtype.ext (hp₀.symm.trans (hτ₁ _))
  obtain rfl : q₀ = sumInr _ _ b := Subtype.ext (hq₀.symm.trans (hτ₂ _))
  have hτ : ∀ w, τ.1 w = Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr) w :=
    fun w => by rcases w with (u | u) | u; exacts [hτ₁ u, hτ₂ u, hτ₃ u]
  set μ := A.label p
  set ν := A.label q
  set l := Z.label
  have hμ : AC.label p' = μ := (H.label_collapse _ _ p' (sumInl _ _ p) hp').symm.trans (k _)
  have hν : AB.label q' = ν := (G.label_collapse _ _ q' (sumInl _ _ q) hq').symm.trans (h _)
  have hμl : ∀ w, G'.label l μ w = (AC.sum B).label w := hμ ▸ h'
  have hνl : ∀ w, H'.label l ν w = (AB.sum C).label w := hν ▸ k'
  let j₁ : Labeled.mk _ (H'.label l ν) ⟶ AB.sum C := idHom (funext hνl)
  let j₂ : Labeled.mk _ (G'.label l μ) ⟶ AC.sum B := idHom (funext hμl)
  rw [pairComponent_eq_of_eq k' hν j₁ rfl, pairComponent_eq_of_eq h' hμ j₂ rfl]
  set t₁ := U.glueIso H' l z ν
  set t₂ := U.glueIso G' l z μ
  obtain ⟨E₁, hE₁, e₁⟩ := map_pairComponent_unionIso_left h G₁' hG₁' (U.map j₁ t₁)
  obtain ⟨E₂, hE₂, e₂⟩ := map_pairComponent_unionIso_left k G₂ hG₂ (U.map j₂ t₂)
  obtain ⟨j₂', hj₂', e₂'⟩ := glueIso_map_idHom (V := U) G₂ j₂ rfl ν t₂
  -- the last two surfaces exchanged
  have hglued : G₁.IsGluedMorphism G₁' ⟨Quot.mk _ ⟨τ.1.symm, τ.2.symm⟩, 0⟩ j₁.toMorphism :=
    ⟨rfl, ⟨τ.1.symm, τ.2.symm⟩, ⟨_, Morphism.isMarkedDiffeo_refl _⟩, rfl, rfl,
      τ.1.injective ((τ.1.apply_symm_apply _).trans (hτ₁ _).symm),
      τ.1.injective ((τ.1.apply_symm_apply _).trans (hτ₂ _).symm), fun w _ => ((congrArg τ.1.symm
        (hG₁ w)).trans (τ.1.symm_apply_apply _)).symm⟩
  let F : ∀ μ, Labeled.mk _ (G₁.label (H'.label l ν) μ) ⟶
      Labeled.mk _ (G₁'.label (AB.sum C).label μ) := fun μ =>
    ⟨⟨Quot.mk _ ⟨τ.1.symm, τ.2.symm⟩, 0⟩,
      preservesLabels_of_isGluedMorphism hglued j₁.preservesLabels μ⟩
  have e₁' : U.glueIso G₁' (AB.sum C).label (U.map j₁ t₁) μ =
      U.map (F μ) (U.glueIso G₁ (H'.label l ν) t₁ μ) :=
    U.glueIso_map G₁ G₁' _ _ j₁ F (fun _ => hglued) t₁ μ
  let T : (A.sum B).sum C ⟶ (A.sum C).sum B := ⟨⟨Quot.mk _ τ, 0⟩,
    Morphism.preservesLabels_of_mk τ rfl (by
      rintro ⟨((u | u) | u), hu⟩
      · exact congrArg ((A.sum C).sum B).label (Subtype.ext (hτ₁ u) : _ = sumInl _ _
          (sumInl _ _ ⟨u, Finset.inl_mem_disjSum.1 (Finset.inl_mem_disjSum.1 hu)⟩))
      · exact congrArg ((A.sum C).sum B).label (Subtype.ext (hτ₂ u) : _ =
          sumInr _ _ ⟨u, Finset.inr_mem_disjSum.1 (Finset.inl_mem_disjSum.1 hu)⟩)
      · exact congrArg ((A.sum C).sum B).label (Subtype.ext (hτ₃ u) : _ =
          sumInl _ _ (sumInr _ _ ⟨u, Finset.inr_mem_disjSum.1 hu⟩)))⟩
  -- the two orders of glueing
  have ha : G₁.collapse (sumInl _ _ q').1 = (sumInl _ _ (sumInl _ _ q)).1 :=
    (hG₁ _).trans ((congrArg τ.1 ((hG₁' (Sum.inl q'.1)).trans (congrArg Sum.inl hq'))).trans
      (hτ₁ _))
  have hb : G₁.collapse (sumInr _ _ c).1 = (sumInl _ _ (sumInr _ _ c)).1 :=
    (hG₁ _).trans ((congrArg τ.1 (hG₁' _)).trans (hτ₃ _))
  have hp : G₂.collapse (sumInl _ _ p').1 = (sumInl _ _ (sumInl _ _ p)).1 :=
    (hG₂ _).trans (congrArg Sum.inl hp')
  have hq : G₂.collapse (sumInr _ _ b).1 = (sumInr _ _ b).1 := hG₂ _
  have hG : ∀ y ∉ range H'.seam, H'.collapse y ∉ range G₁.seam →
      G₁.collapse (H'.collapse y) = G₂.collapse (G'.collapse y) := fun y hy hy' => by
    refine ((hG₁ _).trans ((congrArg τ.1 (hG₁' _)).trans ((hτ _).trans ?_))).trans (hG₂ _).symm
    refine hcomm y hy fun ⟨u, hu, e⟩ => hy' ?_
    refine (G₁.mem_range_seam_iff _).2 ((hG₁ _).trans ((congrArg τ.1 (hG₁' _)).trans ?_))
    rw [← e]
    exact (congrArg (fun v => τ.1 (Sum.inl v)) ((G.mem_range_seam_iff u).1 hu)).trans (hτ₁ _)
  have hlab := label_label_eq_of_doubleCut G₁ H' G₂ G' ha hb hp hq hG l
  let ι : ∀ μ ν, Labeled.mk _ (G₁.label (H'.label l ν) μ) ⟶
      Labeled.mk _ (G₂.label (G'.label l μ) ν) := fun μ ν => idHom (funext (hlab μ ν))
  have hc : U.map (ι μ ν) (U.glueIso G₁ (H'.label l ν) t₁ μ) =
      U.glueIso G₂ (G'.label l μ) t₂ ν :=
    U.glueIso_comm G₁ H' G₂ G' l ι (fun _ _ => rfl) ha hb hp hq hG z μ ν
  rw [e₁, e₂, rightComm_unionIso hU A B C τ hτ₁ hτ₂ hτ₃ T rfl]
  refine congrArg (fun w => TensorProduct.map (U.unionIso A C).toLinearMap LinearMap.id
    (U.unionIso (A.sum C) B w)) ?_
  refine (congrArg (fun w => U.map T (U.map E₁ w)) e₁').trans ?_
  refine Eq.trans ?_ (congrArg (fun w => U.map E₂ w)
    (e₂'.trans (congrArg (fun w => U.map j₂' w) hc.symm))).symm
  refine (congrArg (fun w => U.map T w) (map_comp_apply U _ _ _).symm).trans
    ((map_comp_apply U _ _ _).symm.trans ?_)
  refine Eq.trans ?_ ((congrArg (fun w => U.map E₂ w) (map_comp_apply U _ _ _)).symm.trans
    (map_comp_apply U _ _ _).symm).symm
  refine map_congr_toMorphism ?_ _
  show Morphism.comp ⟨Quot.mk _ τ, 0⟩
      (E₁.toMorphism.comp ⟨Quot.mk _ ⟨τ.1.symm, τ.2.symm⟩, 0⟩) =
    E₂.toMorphism.comp (j₂'.toMorphism.comp (Morphism.id _))
  rw [hE₁, hE₂, hj₂']
  refine Eq.trans ?_ ((congrArg _ (Morphism.comp_id _)).trans (Morphism.comp_id _)).symm
  refine (congrArg _ (Morphism.id_comp _)).trans ?_
  exact Morphism.ext (congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext fun w =>
    τ.1.apply_symm_apply w))) (Morphism.comp_weight_of_subsingleton _ _)

end FarTopology.ConformalBlocks
