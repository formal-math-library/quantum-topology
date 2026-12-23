/-
The second homology of a connected sum.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Duality
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumCollapse
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris
import Canon.Lemmas.SingularHomology.SphereTopology

/-!
# The second homology of a connected sum

Removing the centre of a four-ball does not change second homology, and the second homology of two
spaces glued along punctured four-balls is the product of theirs: the isomorphism is given by the
two collapses.

## Main definitions

* `HandleCalculus.Wall.push₂`: the map on second homology of a continuous map.

## Main results

* `HandleCalculus.Wall.bijective_push₂_compl`: removing a centre.
* `HandleCalculus.Wall.IsNeck.exists_sumCollapses`: the second homology of a sum.
-/

open Set Function Topology Metric CategoryTheory AlgebraicTopology SingularHomology

noncomputable section

namespace HandleCalculus.Wall

/-- Four-dimensional Euclidean space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The coefficient module. -/
private abbrev Zc : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The map on second homology of a continuous map. -/
def push₂ (f : C(X, Y)) : H₂ X →ₗ[ℤ] H₂ Y :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Zc).map (TopCat.ofHom f)).hom

/-- The identity acts as the identity. -/
theorem push₂_id (x : H₂ X) : push₂ (ContinuousMap.id X) x = x := by
  have e : TopCat.ofHom (ContinuousMap.id X) = 𝟙 (TopCat.of X) := rfl
  simp only [push₂, e, CategoryTheory.Functor.map_id]
  rfl

/-- The maps compose. -/
theorem push₂_comp (g : C(Y, Z)) (f : C(X, Y)) (x : H₂ X) :
    push₂ g (push₂ f x) = push₂ (g.comp f) x := by
  have e : TopCat.ofHom (g.comp f) = TopCat.ofHom f ≫ TopCat.ofHom g := rfl
  simp only [push₂, e, CategoryTheory.Functor.map_comp]
  rfl

/-- Homotopic maps act in the same way. -/
theorem push₂_congr {f g : C(X, Y)} (h : f.Homotopic g) : push₂ f = push₂ g :=
  congrArg ModuleCat.Hom.hom (singularHomologyFunctor_map_eq_of_homotopic Zc 2
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) h)

/-- A map into a contractible part acts as zero. -/
theorem push₂_eq_zero {f : C(X, Y)} {D : Set Y} [ContractibleSpace D] (h : ∀ x, f x ∈ D) :
    push₂ f = 0 := by
  have := subsingleton_singularHomology_of_contractibleSpace Zc (show (2 : ℕ) ≠ 0 by norm_num) D
  ext x
  have e : f = (⟨Subtype.val, continuous_subtype_val⟩ : C(D, Y)).comp
      ⟨fun x => ⟨f x, h x⟩, by fun_prop⟩ := rfl
  rw [e, ← push₂_comp, Subsingleton.elim (push₂ _ x) 0, map_zero]
  rfl

/-- A punctured Euclidean space has the homology of the three-sphere in degrees one and two. -/
theorem subsingleton_homology_punctured {k : ℕ} (hk : k ≠ 0) (hk' : k ≠ 3) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Zc).obj
      (TopCat.of ↥({0}ᶜ : Set R4))) := by
  obtain ⟨e⟩ := Metric.nonempty_homotopyEquiv_compl_zero_sphere (F := R4)
  have := subsingleton_singularHomology_sphere (M := Zc) (d := 3) hk hk'
  exact (singularHomologyLinearEquivOfHomotopyEquiv Zc k e).toEquiv.subsingleton

/-- A set homeomorphic to a punctured Euclidean space has no first or second homology. -/
theorem subsingleton_homology_of_punctured {Q : Set X} {f : ↥({0}ᶜ : Set R4) → X}
    (hf : IsEmbedding f) (hQ : range f = Q) {k : ℕ} (hk : k ≠ 0) (hk' : k ≠ 3) :
    Subsingleton (subspaceHomology Zc Q k) := by
  have := subsingleton_homology_punctured hk hk'
  exact (singularHomologyLinearEquivOfHomeomorph Zc k
    (hf.toHomeomorph.trans (Homeomorph.setCongr hQ))).symm.toEquiv.subsingleton

/-- The inclusion of a subspace, read on the whole space. -/
theorem univHomologyEquiv_incl {S : Set X} (x : subspaceHomology Zc S 2) :
    univHomologyEquiv Zc 2 (subspaceHomologyIncl Zc (subset_univ S) 2 x) =
      push₂ (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) x := by
  refine Eq.trans ?_ (push₂_comp (⟨Subtype.val, continuous_subtype_val⟩ : C(univ, X))
    (restrictPair (ContinuousMap.id X) (subset_univ S)) x)
  rfl

/-- Two open sets cover a space; if their meet has no first homology, every second class is a sum
of classes of the two sets. -/
theorem exists_add_of_cover {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (hU : A ∪ B = univ)
    [Subsingleton (subspaceHomology Zc (A ∩ B) 1)] (z : H₂ X) :
    ∃ u v, push₂ (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) u +
      push₂ (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) v = z := by
  have h : IsCoverSquare (A ∩ B) A B univ := ⟨hA, hB, rfl, hU⟩
  obtain ⟨u, v, huv⟩ := (h.bd_eq_zero_iff Zc 1 ((univHomologyEquiv Zc 2).symm z)).1
    (Subsingleton.elim _ _)
  refine ⟨u, -v, ?_⟩
  have e := congrArg (univHomologyEquiv Zc 2) huv
  rw [map_sub, LinearEquiv.apply_symm_apply, univHomologyEquiv_incl,
    univHomologyEquiv_incl] at e
  rw [map_neg, ← sub_eq_add_neg, e]

/-- **Removing the centre of a four-ball does not change second homology.** -/
theorem bijective_push₂_compl [T1Space X] {i : R4 → X} (hi : IsOpenEmbedding i) :
    Bijective (push₂ (⟨Subtype.val, continuous_subtype_val⟩ : C(({i 0}ᶜ : Set X), X))) := by
  have hU : ({i 0}ᶜ : Set X) ∪ range i = univ :=
    eq_univ_of_forall fun x => (em (x = i 0)).symm.imp id fun e => ⟨0, e.symm⟩
  have hQ : range (fun v : ↥({0}ᶜ : Set R4) => i v) = ({i 0}ᶜ : Set X) ∩ range i := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨fun e => v.2 (hi.injective e), v, rfl⟩
    · rintro ⟨hx, v, rfl⟩
      exact ⟨⟨v, fun e => hx (congrArg i e)⟩, rfl⟩
  have hf : IsEmbedding (fun v : ↥({0}ᶜ : Set R4) => i v) :=
    hi.isEmbedding.comp IsEmbedding.subtypeVal
  have := subsingleton_homology_of_punctured hf hQ (k := 1) (by norm_num) (by norm_num)
  have := subsingleton_homology_of_punctured hf hQ (k := 2) (by norm_num) (by norm_num)
  have : ContractibleSpace (range i) := hi.isEmbedding.toHomeomorph.symm.contractibleSpace
  have := subsingleton_singularHomology_of_contractibleSpace Zc (show (2 : ℕ) ≠ 0 by norm_num)
    (range i)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro u hu
    have h : IsCoverSquare (({i 0}ᶜ : Set X) ∩ range i) ({i 0}ᶜ) (range i) univ :=
      ⟨isOpen_compl_singleton, hi.isOpen_range, rfl, hU⟩
    obtain ⟨w, hw, -⟩ := (h.incl_eq_incl_iff Zc 2 u 0).1 <| by
      rw [map_zero]
      apply (univHomologyEquiv Zc 2).injective
      rw [univHomologyEquiv_incl, map_zero, hu]
    rw [← hw, Subsingleton.elim w 0, map_zero]
  · intro z
    obtain ⟨u, v, rfl⟩ := exists_add_of_cover isOpen_compl_singleton hi.isOpen_range hU z
    exact ⟨u, by rw [Subsingleton.elim v 0, map_zero, add_zero]⟩

/-- An embedding carries second homology onto that of its range. -/
theorem surjective_push₂_range {f : X → Y} (hf : IsEmbedding f) :
    Surjective (push₂ (⟨fun x => ⟨f x, mem_range_self x⟩, by fun_prop⟩ : C(X, range f))) :=
  (singularHomologyLinearEquivOfHomeomorph Zc 2 hf.toHomeomorph).surjective

variable {i₁ : R4 → X} {i₂ : R4 → Y} {j₁ : X → Z} {j₂ : Y → Z}

/-- The first gluing map, on the complement of the centre. -/
def IsNeck.glueLeft (h : IsNeck i₁ i₂ j₁ j₂) : C(({i₁ 0}ᶜ : Set X), Z) :=
  ⟨({i₁ 0}ᶜ : Set X).domRestrict j₁, h.emb₁.continuous⟩

/-- The inclusion of the complement of a point. -/
abbrev inclCompl (p : X) : C(({p}ᶜ : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- Every class of a sum is a sum of classes of the punctured summands. -/
theorem IsNeck.exists_add (h : IsNeck i₁ i₂ j₁ j₂) (z : H₂ Z) :
    ∃ u v, push₂ h.glueLeft u + push₂ h.symm.glueLeft v = z := by
  set f₁ := ({i₁ 0}ᶜ : Set X).domRestrict j₁
  set f₂ := ({i₂ 0}ᶜ : Set Y).domRestrict j₂
  have hU : range f₁ ∪ range f₂ = univ := by
    simp only [f₁, f₂, range_domRestrict]
    exact h.cover
  let g : ↥({0}ᶜ : Set R4) → Z := fun v => f₁ ⟨i₁ v, fun e => v.2 (h.left.injective e)⟩
  have hg : IsEmbedding g := h.emb₁.isEmbedding.comp
    (f := fun v : ↥({0}ᶜ : Set R4) =>
      (⟨i₁ v, fun e => v.2 (h.left.injective e)⟩ : ↥({i₁ 0}ᶜ : Set X)))
    ((h.left.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict ({i₁ 0}ᶜ : Set X)
      fun (v : ↥({0}ᶜ : Set R4)) e => v.2 (h.left.injective e))
  have hQ : range g = range f₁ ∩ range f₂ := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      have hv : (v : R4) ≠ 0 := v.2
      exact ⟨⟨_, rfl⟩, ⟨i₂ (EuclideanGeometry.inversion 0 1 (v : R4)), fun e =>
          hv ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 (h.right.injective e))⟩,
        ((h.meet _ _ (fun e => hv (h.left.injective e)) fun e =>
          hv ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 (h.right.injective e))).2
            ⟨v, hv, rfl, rfl⟩).symm⟩
    · rintro ⟨⟨x, rfl⟩, y, hy⟩
      obtain ⟨v, hv, hx, -⟩ := (h.meet x y x.2 y.2).1 hy.symm
      exact ⟨⟨v, hv⟩, congrArg f₁ (Subtype.ext hx.symm)⟩
  have := subsingleton_homology_of_punctured hg hQ (k := 1) (by norm_num) (by norm_num)
  obtain ⟨u, v, rfl⟩ := exists_add_of_cover h.emb₁.isOpen_range h.emb₂.isOpen_range hU z
  obtain ⟨u', rfl⟩ := surjective_push₂_range h.emb₁.isEmbedding u
  obtain ⟨v', rfl⟩ := surjective_push₂_range h.emb₂.isEmbedding v
  exact ⟨u', v', by rw [push₂_comp, push₂_comp]; rfl⟩

/-- A collapse onto the first summand is read on the first summand as the inclusion and kills
the second. -/
theorem IsNeck.push₂_collapse (h : IsNeck i₁ i₂ j₁ j₂) {c : C(Z, X)}
    {F : C(unitInterval × ↥({i₁ 0}ᶜ : Set X), X)} (hF1 : ∀ x, F (1, x) = x)
    (hF0 : ∀ x, F (0, x) = c (j₁ x)) (hr : ∀ y, y ≠ i₂ 0 → c (j₂ y) ∈ range i₁) (u) (v) :
    push₂ c (push₂ h.glueLeft u) = push₂ (inclCompl (i₁ 0)) u ∧
      push₂ c (push₂ h.symm.glueLeft v) = 0 := by
  have : ContractibleSpace (range i₁) := h.left.isEmbedding.toHomeomorph.symm.contractibleSpace
  refine ⟨?_, ?_⟩
  · rw [push₂_comp]
    exact LinearMap.congr_fun (push₂_congr ⟨⟨F, hF0, hF1⟩⟩) u
  · rw [push₂_comp, push₂_eq_zero (D := range i₁) (f := c.comp h.symm.glueLeft)
      fun y : ↥({i₂ 0}ᶜ : Set Y) => hr y y.2]
    rfl

/-- **The second homology of a sum is the product of those of the summands**, by the two
collapses, which are the inclusions on their own summand and kill the other. -/
theorem IsNeck.exists_sumCollapses [T2Space X] [T2Space Y] (h : IsNeck i₁ i₂ j₁ j₂) :
    ∃ (c₁ : C(Z, X)) (c₂ : C(Z, Y)),
      Bijective (fun z => (push₂ c₁ z, push₂ c₂ z)) ∧
      (∀ u v, push₂ c₁ (push₂ h.glueLeft u + push₂ h.symm.glueLeft v) =
        push₂ (inclCompl (i₁ 0)) u) ∧
      (∀ u v, push₂ c₂ (push₂ h.glueLeft u + push₂ h.symm.glueLeft v) =
        push₂ (inclCompl (i₂ 0)) v) ∧
      (∀ y, y ∉ i₂ '' closedBall 0 1 → c₁ (j₂ y) = i₁ 0) ∧
      (∀ x, x ∉ i₁ '' closedBall 0 1 → c₂ (j₁ x) = i₂ 0) ∧
      (∀ x, x ∉ i₁ '' closedBall 0 2 → c₁ (j₁ x) = x) ∧
      (∀ y, y ∉ i₂ '' closedBall 0 2 → c₂ (j₂ y) = y) ∧
      (∀ z, c₁ z ∉ i₁ '' closedBall 0 2 → z = j₁ (c₁ z)) ∧
      ∀ z, c₂ z ∉ i₂ '' closedBall 0 2 → z = j₂ (c₂ z) := by
  obtain ⟨c₁, F₁, a₁, b₁, r₁, z₁, o₁, p₁⟩ := h.exists_collapse
  obtain ⟨c₂, F₂, a₂, b₂, r₂, z₂, o₂, p₂⟩ := h.symm.exists_collapse
  refine ⟨c₁, c₂, ⟨?_, ?_⟩, fun u v => ?_, fun u v => ?_, z₁, z₂, o₁, o₂, p₁, p₂⟩
  · intro z z' e
    obtain ⟨u, v, rfl⟩ := h.exists_add z
    obtain ⟨u', v', rfl⟩ := h.exists_add z'
    simp only [map_add, (h.push₂_collapse a₁ b₁ r₁ u v).1, (h.push₂_collapse a₁ b₁ r₁ u v).2,
      (h.push₂_collapse a₁ b₁ r₁ u' v').1, (h.push₂_collapse a₁ b₁ r₁ u' v').2, Prod.mk.injEq,
      add_zero, zero_add, (h.symm.push₂_collapse a₂ b₂ r₂ v u).1,
      (h.symm.push₂_collapse a₂ b₂ r₂ v u).2, (h.symm.push₂_collapse a₂ b₂ r₂ v' u').1,
      (h.symm.push₂_collapse a₂ b₂ r₂ v' u').2] at e
    rw [(bijective_push₂_compl h.left).1 e.1, (bijective_push₂_compl h.right).1 e.2]
  · rintro ⟨x, y⟩
    obtain ⟨u, rfl⟩ := (bijective_push₂_compl h.left).2 x
    obtain ⟨v, rfl⟩ := (bijective_push₂_compl h.right).2 y
    refine ⟨push₂ h.glueLeft u + push₂ h.symm.glueLeft v, ?_⟩
    simp [(h.push₂_collapse a₁ b₁ r₁ u v).1, (h.push₂_collapse a₁ b₁ r₁ u v).2,
      (h.symm.push₂_collapse a₂ b₂ r₂ v u).1, (h.symm.push₂_collapse a₂ b₂ r₂ v u).2]
  · rw [map_add, (h.push₂_collapse a₁ b₁ r₁ u v).1, (h.push₂_collapse a₁ b₁ r₁ u v).2, add_zero]
  · rw [map_add, (h.symm.push₂_collapse a₂ b₂ r₂ v u).1,
      (h.symm.push₂_collapse a₂ b₂ r₂ v u).2, zero_add]

end HandleCalculus.Wall
