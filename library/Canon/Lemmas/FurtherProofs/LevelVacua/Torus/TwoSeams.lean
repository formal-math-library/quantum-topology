/-
The components of two surfaces glued at two pairs of points agree in either order.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairStar

/-!
# Two surfaces glued at two pairs of points

Two surfaces `A` and `B` are glued at a point of each, and the glued surface is glued with itself
at another point of each.  In a functor whose exchange of two summands exchanges the factors the
iterated components of the two orders agree after the exchange of the factors.

## Main results

* `FarTopology.ConformalBlocks.comm_pairComponent_glueIso`: the two iterated components.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface AlgebraicTopology Set
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {A B Z : Labeled Λ} {X Y : MarkedSurface}
  {p s : A.toMarkedSurface.points} {q n : B.toMarkedSurface.points}
  {a b : X.points} {a' b' : Y.points}
  {c : _} {G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing
    (sumInl _ _ p) (sumInr _ _ q) c X}
  {d : _} {K : X.Glueing a b d Z.toMarkedSurface}
  {c' : _} {H : (B.toMarkedSurface.union A.toMarkedSurface).Glueing
    (sumInl _ _ n) (sumInr _ _ s) c' Y}
  {d' : _} {L : Y.Glueing a' b' d' Z.toMarkedSurface}

/-- **Two surfaces glued at two pairs of points**: the iterated components of the two orders agree
after the exchange of the factors. -/
theorem comm_pairComponent_glueIso
    [Subsingleton (singularCohomologyB ℤ A.toMarkedSurface.surface.carrier ℤ 1)]
    [Subsingleton (singularCohomologyB ℤ B.toMarkedSurface.surface.carrier ℤ 1)]
    (V : BordismB.ModularFunctor Λ) (hV : HasSymmetricUnion V)
    (ha : G.collapse a = Sum.inr n.1) (hb : G.collapse b = Sum.inl s.1)
    (ha' : H.collapse a' = Sum.inr p.1) (hb' : H.collapse b' = Sum.inl q.1)
    (hcomm : ∀ y ∉ range K.seam, K.collapse y ∉ range G.seam →
      (G.collapse (K.collapse y)).swap = H.collapse (L.collapse y)) {μ ν : Λ}
    (h : IsPairLabelling (Z := Labeled.mk X (K.label Z.label μ)) G)
    (k : IsPairLabelling (Z := Labeled.mk Y (L.label Z.label ν)) H) (z : V.obj Z) :
    pairComponent V k (V.glueIso L Z.label z ν) =
      TensorProduct.comm ℂ _ _ (pairComponent V h (V.glueIso K Z.label z μ)) := by
  have := subsingleton_cohomology_union A.toMarkedSurface B.toMarkedSurface
  have := subsingleton_cohomology_union B.toMarkedSurface A.toMarkedSurface
  obtain ⟨φ, hφ₁, hφ₂⟩ :=
    Comparison.exists_markedDiffeo_exchange A.toMarkedSurface B.toMarkedSurface
  have hφ : ∀ w, φ.1 w = w.swap := fun w => by rcases w with u | u; exacts [hφ₁ u, hφ₂ u]
  obtain ⟨p₀, q₀, _, G₂, hp₀, hq₀, hG₂⟩ := exists_glueing_of_source_markedDiffeo_of_push H
    ⟨φ.1.symm, φ.2.symm⟩ (by ext x; rw [Subsingleton.elim x 0]; simp)
  obtain rfl : p₀ = sumInr _ _ n :=
    Subtype.ext (hp₀.symm.trans (φ.1.symm_apply_eq.2 (hφ₂ n.1).symm))
  obtain rfl : q₀ = sumInl _ _ s :=
    Subtype.ext (hq₀.symm.trans (φ.1.symm_apply_eq.2 (hφ₁ s.1).symm))
  have hφG : ∀ y, φ.1 (G₂.collapse y) = H.collapse y := fun y =>
    (congrArg φ.1 (hG₂ y)).trans (φ.1.apply_symm_apply _)
  -- the labels of the two seams
  have eν : A.label p = ν := (k (sumInr _ _ p)).symm.trans
    ((H.label_collapse _ _ a' (sumInr _ _ p) ha').trans (L.label_left _ _))
  have eμ : B.label n = μ := (h (sumInr _ _ n)).symm.trans
    ((G.label_collapse _ _ a (sumInr _ _ n) ha).trans (K.label_left _ _))
  set l := Z.label
  set t₁ := V.glueIso K l z μ
  set t₂ := V.glueIso L l z ν
  let j₁ : Labeled.mk _ (G.label (K.label l μ) ν) ⟶ A.sum B := idHom (funext (eν ▸ h))
  let j₂ : Labeled.mk _ (H.label (L.label l ν) μ) ⟶ B.sum A := idHom (funext (eμ ▸ k))
  rw [pairComponent_eq_of_eq h eν j₁ rfl, pairComponent_eq_of_eq k eμ j₂ rfl]
  -- the two orders of glueing
  have hp : G₂.collapse a' = (sumInl _ _ p).1 :=
    (hG₂ _).trans (φ.1.symm_apply_eq.2 (ha'.trans (hφ₁ _).symm))
  have hq : G₂.collapse b' = (sumInr _ _ q).1 :=
    (hG₂ _).trans (φ.1.symm_apply_eq.2 (hb'.trans (hφ₂ _).symm))
  have hG : ∀ y ∉ range K.seam, K.collapse y ∉ range G.seam →
      G.collapse (K.collapse y) = G₂.collapse (L.collapse y) := fun y hy hy' =>
    φ.1.injective ((hφ _).trans ((hcomm y hy hy').trans (hφG _).symm))
  let ι : ∀ κ ρ, Labeled.mk _ (G.label (K.label l ρ) κ) ⟶ Labeled.mk _ (G₂.label (L.label l κ) ρ) :=
    fun κ ρ => idHom (funext (label_label_eq_of_doubleCut G K G₂ L ha hb hp hq hG l κ ρ))
  have hc : V.map (ι ν μ) (V.glueIso G (K.label l μ) t₁ ν) = V.glueIso G₂ (L.label l ν) t₂ μ :=
    V.glueIso_comm G K G₂ L l ι (fun _ _ => rfl) ha hb hp hq hG z ν μ
  -- the two surfaces exchanged
  have hglued : G₂.IsGluedMorphism H ⟨Quot.mk _ φ, 0⟩ (Morphism.id Y) :=
    ⟨rfl, φ, ⟨_, Morphism.isMarkedDiffeo_refl _⟩, rfl, rfl, hφ₂ _, hφ₁ _, fun w _ => (hφG w).symm⟩
  let F : ∀ κ, Labeled.mk _ (G₂.label (L.label l ν) κ) ⟶ Labeled.mk _ (H.label (L.label l ν) κ) :=
    fun κ => ⟨⟨Quot.mk _ φ, 0⟩, preservesLabels_of_isGluedMorphism hglued
      (𝟙 (Labeled.mk Y (L.label l ν)) : _ ⟶ _).preservesLabels κ⟩
  have e : V.glueIso H (L.label l ν) (V.map (𝟙 _) t₂) μ =
      V.map (F μ) (V.glueIso G₂ (L.label l ν) t₂ μ) :=
    V.glueIso_map G₂ H _ _ (𝟙 _) F (fun _ => hglued) t₂ μ
  rw [V.map_id] at e
  let T : A.sum B ⟶ B.sum A := ⟨⟨Quot.mk _ φ, 0⟩, Morphism.preservesLabels_of_mk φ rfl (by
    rintro ⟨(u | u), hu⟩
    · exact congrArg (B.sum A).label (Subtype.ext (hφ₁ u) : _ =
        sumInr _ _ ⟨u, Finset.inl_mem_disjSum.1 hu⟩)
    · exact congrArg (B.sum A).label (Subtype.ext (hφ₂ u) : _ =
        sumInl _ _ ⟨u, Finset.inr_mem_disjSum.1 hu⟩))⟩
  refine Eq.trans (congrArg (V.unionIso B A) ?_) (hV A B T φ rfl hφ₁ hφ₂ _)
  refine (congrArg (fun w => V.map j₂ w) (e.trans ((congrArg (fun w => V.map (F μ) w) hc.symm).trans
    (map_comp_apply V _ _ _).symm))).trans ((map_comp_apply V _ _ _).symm.trans
      ((map_congr_toMorphism ?_ _).trans (map_comp_apply V _ _ _)))
  exact Morphism.id_comp _

end FarTopology.ConformalBlocks
