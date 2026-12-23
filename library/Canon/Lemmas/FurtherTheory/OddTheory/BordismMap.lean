/-
Linear maps of bordisms on exterior algebras of cohomology.
-/
import Canon.Bordism.Bend
import Canon.Bordism.SumDiffeomorph
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.FundamentalCycleGluing
import Canon.Lemmas.FurtherTheory.OddTheory.GluingTriangle
import Canon.Lemmas.FurtherTheory.OddTheory.Pairing
import Canon.Lemmas.FurtherTheory.OddTheory.SurfaceHomology
import Canon.Lemmas.SingularHomology.Basic

/-!
# The exterior algebra of the cohomology of surfaces

The space of a closed oriented surface is the exterior algebra of two copies of its total complex
cohomology.  A bordism, as a correspondence of total integral homology groups, gives a linear map.
Gluing goes to composition, cylinders to identities and disjoint unions to tensor products.

## Main definitions

* `FurtherTheory.OddTheory.Space M`: the space of a surface.
* `FurtherTheory.OddTheory.bordismMap W`: the map of a bordism.
* `FurtherTheory.OddTheory.sumIso M N`: the isomorphism for a disjoint union.
-/

open scoped Manifold ContDiff TensorProduct
open BordismB Module

noncomputable section

namespace FurtherTheory.OddTheory

section Homology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homotopic maps induce the same map. -/
theorem totalMap_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) : totalMap f = totalMap g := by
  have key : ∀ n, homologyHom n f = homologyHom n g := fun n =>
    congrArg (fun φ => (ModuleCat.Hom.hom φ).toAddMonoidHom)
      (AlgebraicTopology.singularHomologyFunctor_map_eq_of_homotopic _ n (f := TopCat.ofHom f)
        (g := TopCat.ofHom g) h)
  exact AddMonoidHom.ext fun x => funext fun n => DFunLike.congr_fun (key n) (x n)

/-- A map with a homotopy inverse induces an isomorphism. -/
theorem bijective_totalMap {f : C(X, Y)} {g : C(Y, X)} (h : (g.comp f).Homotopic (.id X))
    (h' : (f.comp g).Homotopic (.id Y)) : Function.Bijective (totalMap f) := by
  have e := totalMap_eq_of_homotopic h
  have e' := totalMap_eq_of_homotopic h'
  rw [totalMap_comp, totalMap_id] at e e'
  exact Function.bijective_iff_has_inverse.2
    ⟨totalMap g, DFunLike.congr_fun e, DFunLike.congr_fun e'⟩

/-- A homeomorphism induces an isomorphism. -/
theorem bijective_totalMap_homeomorph (e : X ≃ₜ Y) :
    Function.Bijective (totalMap (e : C(X, Y))) := by
  have h : (e.symm : C(Y, X)).comp (e : C(X, Y)) = .id X := ContinuousMap.ext e.symm_apply_apply
  have h' : (e : C(X, Y)).comp (e.symm : C(Y, X)) = .id Y := ContinuousMap.ext e.apply_symm_apply
  exact bijective_totalMap (g := (e.symm : C(Y, X))) (h ▸ .refl _) (h' ▸ .refl _)

/-- The inclusion of the first part of a disjoint union. -/
abbrev inlMap (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : C(X, X ⊕ Y) :=
  ⟨Sum.inl, continuous_inl⟩

/-- The inclusion of the second part of a disjoint union. -/
abbrev inrMap (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : C(Y, X ⊕ Y) :=
  ⟨Sum.inr, continuous_inr⟩

/-- The total homology of a disjoint union. -/
def sumHomology (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    TotalHomology X × TotalHomology Y ≃+ TotalHomology (X ⊕ Y) :=
  AddEquiv.ofBijective ((totalMap (inlMap X Y)).coprod (totalMap (inrMap X Y)))
    (bijective_totalMap_sum X Y)

/-- The part of a class of a disjoint union in the first space. -/
def sumFst (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    TotalHomology (X ⊕ Y) →+ TotalHomology X :=
  (AddMonoidHom.fst _ _).comp (sumHomology X Y).symm.toAddMonoidHom

/-- The part of a class of a disjoint union in the second space. -/
def sumSnd (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    TotalHomology (X ⊕ Y) →+ TotalHomology Y :=
  (AddMonoidHom.snd _ _).comp (sumHomology X Y).symm.toAddMonoidHom

theorem sumHomology_symm_inl (a : TotalHomology X) :
    (sumHomology X Y).symm (totalMap (inlMap X Y) a) = (a, 0) := by
  rw [AddEquiv.symm_apply_eq]
  show _ = totalMap (inlMap X Y) a + totalMap (inrMap X Y) 0
  rw [map_zero, add_zero]

theorem sumHomology_symm_inr (b : TotalHomology Y) :
    (sumHomology X Y).symm (totalMap (inrMap X Y) b) = (0, b) := by
  rw [AddEquiv.symm_apply_eq]
  show _ = totalMap (inlMap X Y) 0 + totalMap (inrMap X Y) b
  rw [map_zero, zero_add]

theorem sumFst_inl : (sumFst X Y).comp (totalMap (inlMap X Y)) = .id _ :=
  AddMonoidHom.ext fun a => congrArg Prod.fst (sumHomology_symm_inl a)

theorem sumFst_inr : (sumFst X Y).comp (totalMap (inrMap X Y)) = 0 :=
  AddMonoidHom.ext fun a => congrArg Prod.fst (sumHomology_symm_inr a)

theorem sumSnd_inl : (sumSnd X Y).comp (totalMap (inlMap X Y)) = 0 :=
  AddMonoidHom.ext fun a => congrArg Prod.snd (sumHomology_symm_inl a)

theorem sumSnd_inr : (sumSnd X Y).comp (totalMap (inrMap X Y)) = .id _ :=
  AddMonoidHom.ext fun a => congrArg Prod.snd (sumHomology_symm_inr a)

/-- Homomorphisms from the homology of a disjoint union are equal if they agree on both parts. -/
theorem sumHomology_hom_ext {G : Type*} [AddCommGroup G] {f g : TotalHomology (X ⊕ Y) →+ G}
    (h₁ : f.comp (totalMap (inlMap X Y)) = g.comp (totalMap (inlMap X Y)))
    (h₂ : f.comp (totalMap (inrMap X Y)) = g.comp (totalMap (inrMap X Y))) : f = g := by
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := (sumHomology X Y).surjective z
  show f (totalMap (inlMap X Y) a + totalMap (inrMap X Y) b) =
    g (totalMap (inlMap X Y) a + totalMap (inrMap X Y) b)
  rw [map_add, map_add]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun h₁ a) (DFunLike.congr_fun h₂ b)

/-- The map of a disjoint union of correspondences of spaces. -/
theorem corr_sum {X' Y' W W' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
    [TopologicalSpace W] [TopologicalSpace W'] [Module.Free ℤ (TotalHomology X)]
    [Module.Finite ℤ (TotalHomology X)] [Module.Free ℤ (TotalHomology X')]
    [Module.Finite ℤ (TotalHomology X')]
    [Module.Free ℤ (TotalHomology (X ⊕ X'))] [Module.Finite ℤ (TotalHomology (X ⊕ X'))]
    [Module.Finite ℤ (TotalHomology W)] [Module.Finite ℤ (TotalHomology W')]
    [Module.Finite ℤ (TotalHomology (W ⊕ W'))] {i : C(X, W)} {i' : C(X', W')} {o : C(Y, W)}
    {o' : C(Y', W')} {I : C(X ⊕ X', W ⊕ W')} {O : C(Y ⊕ Y', W ⊕ W')}
    (hi : I.comp (inlMap X X') = (inlMap W W').comp i)
    (hi' : I.comp (inrMap X X') = (inrMap W W').comp i')
    (ho : O.comp (inlMap Y Y') = (inlMap W W').comp o)
    (ho' : O.comp (inrMap Y Y') = (inrMap W W').comp o')
    (x : Polyvector (TotalHomology X →+ ℂ)) (y : Polyvector (TotalHomology X' →+ ℂ)) :
    corr (totalMap I) (totalMap O) (pull (sumFst X X') x * pull (sumSnd X X') y) =
      pull (sumFst Y Y') (corr (totalMap i) (totalMap o) x) *
        pull (sumSnd Y Y') (corr (totalMap i') (totalMap o') y) := by
  have key : ∀ {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {i : C(X, W)}
      {i' : C(X', W')} {I : C(X ⊕ X', W ⊕ W')} (_ : I.comp (inlMap X X') = (inlMap W W').comp i)
      (_ : I.comp (inrMap X X') = (inrMap W W').comp i'),
      ((totalMap i).prodMap (totalMap i')).comp (sumHomology X X').symm.toAddMonoidHom =
        (sumHomology W W').symm.toAddMonoidHom.comp (totalMap I) := by
    intro X X' _ _ i i' I h h'
    refine sumHomology_hom_ext (AddMonoidHom.ext fun a => ?_) (AddMonoidHom.ext fun b => ?_)
    · have e := DFunLike.congr_fun (congrArg totalMap h) a
      rw [totalMap_comp, totalMap_comp] at e
      refine (congrArg ((totalMap i).prodMap (totalMap i')) (sumHomology_symm_inl a)).trans ?_
      refine Eq.trans ?_ (congrArg (sumHomology W W').symm e).symm
      refine Eq.trans ?_ (sumHomology_symm_inl _).symm
      exact Prod.ext rfl (map_zero (totalMap i'))
    · have e := DFunLike.congr_fun (congrArg totalMap h') b
      rw [totalMap_comp, totalMap_comp] at e
      refine (congrArg ((totalMap i).prodMap (totalMap i')) (sumHomology_symm_inr b)).trans ?_
      refine Eq.trans ?_ (congrArg (sumHomology W W').symm e).symm
      refine Eq.trans ?_ (sumHomology_symm_inr _).symm
      exact Prod.ext (map_zero (totalMap i)) rfl
  have h := corr_pull (sumHomology X X').symm.bijective (sumHomology W W').symm.bijective
    (key hi hi') (key ho ho') (pull (.fst _ _) x * pull (.snd _ _) y)
  rw [corr_prodMap, map_mul (pull _), map_mul (pull _)] at h
  refine Eq.trans (congrArg _ (congrArg₂ (· * ·) ?_ ?_)) (h.trans (congrArg₂ (· * ·) ?_ ?_))
  · exact (pull_pull _ _ _).symm
  · exact (pull_pull _ _ _).symm
  · exact pull_pull _ _ _
  · exact pull_pull _ _ _

end Homology

variable {M N P : ClosedOrientedManifold 2}

instance (M : ClosedOrientedManifold 2) : Module.Finite ℤ (TotalHomology M.carrier) :=
  finite_totalHomology (𝓡 2) M.carrier

instance (M : ClosedOrientedManifold 2) : Module.Free ℤ (TotalHomology M.carrier) :=
  have := isTorsionFree_homologyGroup M
  have := finite_homologyGroup (𝓡 2) M.carrier
  have (n : ℕ) : Module.Free ℤ (HomologyGroup n M.carrier) :=
    Module.free_of_finite_type_torsion_free'
  inferInstance

instance (W : BordismB M N) : Module.Finite ℤ (TotalHomology W.carrier) :=
  finite_totalHomology (𝓡∂ (2 + 1)) W.carrier

/-- The space of a surface: the exterior algebra of two copies of its total complex cohomology. -/
abbrev Space (M : ClosedOrientedManifold 2) : Type :=
  Polyvector (TotalHomology M.carrier →+ ℂ)

/-- The map of a bordism. -/
def bordismMap (W : BordismB M N) : Space M →ₗ[ℂ] Space N :=
  corr (totalMap W.inEnd) (totalMap W.outEnd)

/-- Bordisms that are homeomorphic with their ends have the same map. -/
theorem bordismMap_congr {W W' : BordismB M N} (ψ : W.carrier ≃ₜ W'.carrier)
    (hi : ∀ x, ψ (W.inEnd x) = W'.inEnd x) (ho : ∀ x, ψ (W.outEnd x) = W'.outEnd x) :
    bordismMap W = bordismMap W' := by
  refine LinearMap.ext fun x => ?_
  have h := corr_pull (i := totalMap W.inEnd) (j := totalMap W.outEnd) (i' := totalMap W'.inEnd)
    (j' := totalMap W'.outEnd) (a := .id _) (b := .id _)
    (c := totalMap (ψ : C(W.carrier, W'.carrier)))
    Function.bijective_id (bijective_totalMap_homeomorph ψ)
    (by rw [← totalMap_comp, AddMonoidHom.comp_id]; exact congrArg _ (ContinuousMap.ext hi).symm)
    (by rw [← totalMap_comp, AddMonoidHom.comp_id]; exact congrArg _ (ContinuousMap.ext ho).symm) x
  rwa [pull_id, pull_id] at h

/-- Gluing goes to composition. -/
theorem bordismMap_gluing {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : W₁.IsGluing W₂ X j₁ j₂) :
    bordismMap X = bordismMap W₂ ∘ₗ bordismMap W₁ := by
  refine LinearMap.ext fun x => ?_
  have e := corr_corr (i := totalMap W₁.inEnd) (j := totalMap W₂.outEnd)
    (isExactTriangle_of_isGluing h (isTorsionFree_homologyGroup N)
      (subsingleton_homologyGroup_three N)) x
  rw [← totalMap_comp, ← totalMap_comp, h.comp_inEnd_eq, h.comp_outEnd_eq] at e
  exact e.symm

/-- The mapping cylinder of a diffeomorphism. -/
theorem bordismMap_relabelIn_cylinder (f : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (y : Space N) :
    bordismMap ((cylinder N).relabelIn f hf) (pull (totalMap ⟨f, f.continuous⟩) y) = y := by
  have h₁ : totalMap (cylinder N).inEnd = totalMap (cylinder N).outEnd :=
    totalMap_eq_of_homotopic (homotopic_inEnd_outEnd_cylinder N)
  have h₂ : Function.Bijective (totalMap (cylinder N).inEnd) :=
    bijective_totalMap (g := cylinderProj N) (by rw [cylinderProj_comp_inEnd])
      (homotopic_inEnd_comp_cylinderProj N)
  have h₃ : (⟨f, f.continuous⟩ : C(M.carrier, N.carrier)).comp
      (⟨f.symm, f.symm.continuous⟩ : C(N.carrier, M.carrier)) = .id _ :=
    ContinuousMap.ext f.apply_symm_apply
  have key : ∀ i : C(M.carrier, (cylinder N).carrier),
      i = (cylinder N).inEnd.comp ⟨f, f.continuous⟩ → corr (totalMap i)
        (totalMap (cylinder N).outEnd) (pull (totalMap ⟨f, f.continuous⟩) y) = y := by
    rintro i rfl
    have hi : Function.Bijective (totalMap ((cylinder N).inEnd.comp ⟨f, f.continuous⟩)) := by
      rw [totalMap_comp]
      exact h₂.comp (bijective_totalMap_homeomorph f.toHomeomorph)
    have hr : (totalMap ((cylinder N).inEnd.comp ⟨f, f.continuous⟩)).comp
        (totalMap (⟨f.symm, f.symm.continuous⟩ : C(N.carrier, M.carrier))) =
          totalMap (cylinder N).outEnd := by
      rw [← totalMap_comp, ContinuousMap.comp_assoc, h₃, ContinuousMap.comp_id, h₁]
    rw [corr_of_bijective hi hr, pull_pull, ← totalMap_comp, h₃, totalMap_id, pull_id]
  exact key _ rfl

/-- The isomorphism for a disjoint union. -/
def sumIso (M N : ClosedOrientedManifold 2) : Space M ⊗[ℂ] Space N ≃ₗ[ℂ] Space (M.sum N) :=
  sumTensor (sumHomology M.carrier N.carrier)

theorem sumIso_tmul (x : Space M) (y : Space N) : sumIso M N (x ⊗ₜ y) =
    (pull (sumFst M.carrier N.carrier) x * pull (sumSnd M.carrier N.carrier) y : Space (M.sum N)) :=
  sumTensor_tmul _ x y

/-- The isomorphisms for disjoint unions are natural. -/
theorem bordismMap_sum {M' N' : ClosedOrientedManifold 2} (W : BordismB M N) (W' : BordismB M' N')
    (x : Space M) (y : Space M') : bordismMap (W.sum W') (sumIso M M' (x ⊗ₜ y)) =
      sumIso N N' (bordismMap W x ⊗ₜ bordismMap W' y) := by
  have : Module.Free ℤ (TotalHomology (M.carrier ⊕ M'.carrier)) :=
    inferInstanceAs (Module.Free ℤ (TotalHomology (M.sum M').carrier))
  have : Module.Finite ℤ (TotalHomology (M.carrier ⊕ M'.carrier)) :=
    inferInstanceAs (Module.Finite ℤ (TotalHomology (M.sum M').carrier))
  have : Module.Finite ℤ (TotalHomology (W.carrier ⊕ W'.carrier)) :=
    inferInstanceAs (Module.Finite ℤ (TotalHomology (W.sum W').carrier))
  rw [sumIso_tmul, sumIso_tmul]
  exact corr_sum (I := (W.sum W').inEnd) (O := (W.sum W').outEnd) rfl rfl rfl rfl x y

end FurtherTheory.OddTheory

end
