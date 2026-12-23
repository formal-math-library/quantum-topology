/-
Manifolds of trees with a common boundary torus are glued by a matrix.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Topology.TorusMeridianExtension
import Canon.Lemmas.FurtherProofs.GraphManifold.CollarIsotopy
import Canon.Lemmas.FurtherProofs.GraphManifold.Mirror
import Canon.Lemmas.Surface.TorusType

/-!
# Gluing along arbitrary homeomorphisms of the torus

Every homeomorphism of the torus is isotopic to a monomial one.  So a space made of the pieces of a
tree, which meets another piece along its boundary torus, is glued to it by an integer matrix, after
an isotopy in a collar and, if necessary, a change to the mirror image of the tree.

## Main results

* `GraphManifold.exists_isotopy_monomialHomeo`
* `GraphManifold.Code.Realises.exists_gluing`: a torus with two parametrisations.
* `GraphManifold.Code.Realises.attach`: the same at a node.
* `GraphManifold.ClosedCode.exists_realises_of_union`: the same for closed trees.
-/

open Topology Manifold3 Set
open scoped unitInterval

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

/-- A homeomorphism of the torus that is homotopic to the identity is isotopic to it. -/
theorem isotopicThrough_one_of_homotopic_id (g : Circle × Circle ≃ₜ Circle × Circle)
    (h : (g : C(Circle × Circle, Circle × Circle)).Homotopic (ContinuousMap.id _)) :
    Homeomorph.IsotopicThrough ⊤ g 1 := by
  have hT : Surface.IsOfType (Circle × Circle) 1 0 0 :=
    Surface.isOfType_of_homeomorph_standard Surface.torusHomeomorphStandard
  obtain ⟨p, hp⟩ := Canon.exists_mulEquiv_of_homotopic h (x := (1, 1)) rfl rfl
  refine hT.isotopicThrough_one_of_conj le_rfl g p 1 fun a => ?_
  have hm : ∀ F : C(Circle × Circle, Circle × Circle),
      FundamentalGroup.mapOfEq F (rfl : F (1, 1) = F (1, 1)) a =
        FundamentalGroup.map F (1, 1) a := fun F =>
    (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
  have h' := hp a
  rw [hm, hm] at h'
  simp only [map_one, MulAut.one_apply]
  exact h'.trans (Canon.fundamentalGroup_map_id a)

/-- **Every homeomorphism of the torus is isotopic to a monomial one**: followed by a suitable
monomial homeomorphism it is the end of an isotopy. -/
theorem exists_isotopy_monomialHomeo (θ : Circle × Circle ≃ₜ Circle × Circle) :
    ∃ (U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) (H : (Circle × Circle) × I → Circle × Circle),
      Continuous H ∧ (∀ x, H (x, 0) = x) ∧ (∀ t, Function.Bijective fun x => H (x, t)) ∧
        ∀ x, H (x, 1) = θ (Torus.monomialHomeo U x) := by
  obtain ⟨A, hA, -⟩ := Torus.exists_homotopic_monomialMap (θ : C(Circle × Circle, Circle × Circle))
  obtain ⟨B, hB, -⟩ :=
    Torus.exists_homotopic_monomialMap (θ.symm : C(Circle × Circle, Circle × Circle))
  have hAB : A * B = 1 := Torus.monomialMap_homotopic_iff.1 (by
    rw [Torus.monomialMap_mul, Torus.monomialMap_one,
      ← show (θ : C(Circle × Circle, Circle × Circle)).comp θ.symm = ContinuousMap.id _ from
        ContinuousMap.ext θ.apply_symm_apply]
    exact (hA.comp hB).symm)
  let U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := ⟨B, A, mul_eq_one_comm.1 hAB, hAB⟩
  have h : (((Torus.monomialHomeo U).trans θ : Circle × Circle ≃ₜ Circle × Circle) :
      C(Circle × Circle, Circle × Circle)).Homotopic (ContinuousMap.id _) := by
    refine (hA.comp (.refl (Torus.monomialMap B))).trans ?_
    rw [← Torus.monomialMap_mul, hAB, Torus.monomialMap_one]
  obtain ⟨F, h0, h1, hF⟩ :=
    Homeomorph.isotopicThrough_iff.1 (isotopicThrough_one_of_homotopic_id _ h)
  refine ⟨U, fun p => F (unitInterval.symm p.2, p.1), by fun_prop, fun x => ?_, fun t => ?_,
    fun x => ?_⟩
  · simpa using h1 x
  · obtain ⟨k, -, hk⟩ := hF (unitInterval.symm t)
    rw [show (fun x => F (unitInterval.symm t, x)) = k from funext fun x => (hk x).symm]
    exact k.bijective
  · simpa using h0 x

/-- **A boundary torus with two parametrisations.**  If the boundary torus of a space made of the
pieces of a tree is also parametrised by `ψ`, then the two are matched by a gluing, for the tree or
for its mirror image.  The first entry of the gluing is the degree of the first coordinate of `ψ`
along the first circle of the tree. -/
theorem Code.Realises.exists_gluing {c : Code} {M : Type u} [TopologicalSpace M] {K : Set M}
    {φ : Circle × Circle → K} (h : c.Realises K φ) {ψ : Circle × Circle → M}
    (hψ : IsEmbedding ψ) (hr : range (fun x => (φ x : M)) = range ψ) :
    ∃ (A : Gluing) (c' : Code) (f : Circle × Circle → K), (c' = c ∨ c' = c.mirror) ∧
      c'.Realises K f ∧ (∀ x, (f x : M) = ψ (Torus.monomialMap A.1 x)) ∧
      ∀ g : C(Circle, Circle × Circle), (∀ z, ψ (g z) = φ (z, 1)) →
        A.1 0 0 = Torus.loopClass g 0 := by
  have hφ : IsEmbedding fun x => (φ x : M) := IsEmbedding.subtypeVal.comp h.compact.2.2.isEmbedding
  let θ : Circle × Circle ≃ₜ Circle × Circle :=
    hψ.toHomeomorph.trans ((Homeomorph.setCongr hr.symm).trans hφ.toHomeomorph.symm)
  have hθ : ∀ x, (φ (θ x) : M) = ψ x := fun x =>
    congrArg Subtype.val (hφ.toHomeomorph.apply_symm_apply _)
  obtain ⟨U, H, hH, h0, hb, h1⟩ := exists_isotopy_monomialHomeo θ
  have h2 := h.isotopy hH h0 hb
  have h3 : ∀ x, (φ (H (x, 1)) : M) = ψ (Torus.monomialMap U x) := fun x => by
    rw [h1, hθ]
    rfl
  have h4 : ∀ g : C(Circle, Circle × Circle), (∀ z, ψ (g z) = φ (z, 1)) →
      U.1 0 0 = Torus.loopClass g 0 := fun g hg => by
    have hgθ : ∀ z, θ (g z) = (z, 1) := fun z =>
      hφ.injective (show (φ (θ (g z)) : M) = φ (z, 1) by rw [hθ, hg])
    have hh : ((θ : C(Circle × Circle, Circle × Circle)).comp g).Homotopic
        ((θ : C(Circle × Circle, Circle × Circle)).comp
          ((Torus.monomialMap U.1).comp Torus.loopFst)) :=
      ⟨{ toFun := fun p => H ((p.2, 1), p.1)
         continuous_toFun := by fun_prop
         map_zero_left := fun z => (h0 _).trans (hgθ z).symm
         map_one_left := fun z => h1 _ }⟩
    have hk : ∀ k : C(Circle, Circle × Circle),
        (θ.symm : C(Circle × Circle, Circle × Circle)).comp
          ((θ : C(Circle × Circle, Circle × Circle)).comp k) = k := fun k =>
      ContinuousMap.ext fun z => θ.symm_apply_apply _
    have h' := (ContinuousMap.Homotopic.refl
      (θ.symm : C(Circle × Circle, Circle × Circle))).comp hh
    rw [hk, hk] at h'
    rw [Torus.loopClass_eq_of_homotopic h', Torus.loopClass_monomialMap_comp,
      Torus.loopClass_loopFst]
    simp
  rcases Int.isUnit_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 U.isUnit) with hU | hU
  · refine ⟨⟨U.1 * !![1, 0; 0, -1], by simp [Matrix.det_mul, hU]⟩, c.mirror, _, .inr rfl, h2.mirror,
      fun x => (h3 _).trans (congrArg ψ ?_), fun g hg => ?_⟩
    · rw [Torus.monomialMap_mul, ContinuousMap.comp_apply]
      congr 1
      simp [Torus.monomialMap_apply]
    · rw [← h4 g hg]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  · exact ⟨⟨U, hU⟩, c, _, .inl rfl, h2, h3, h4⟩

/-- A space made of the pieces of a tree that meets the pair of pants times the circle along its
boundary torus is attached by a gluing, for the tree or for its mirror image. -/
theorem Code.Realises.attach {c : Code} {M : Type u} [TopologicalSpace M]
    {j : holedAnnulus 1 × Circle → M} (hj : IsClosedEmbedding j) {i : Fin 3} {K : Set M}
    (hK : IsClosed K) {φ : Circle × Circle → K} (h : c.Realises K φ)
    (hint : range j ∩ K = range (j ∘ pantsTorus i))
    (hφ : range (fun x => (φ x : M)) = range (j ∘ pantsTorus i)) :
    ∃ (A : Gluing) (c' : Code) (f : Circle × Circle → K), (c' = c ∨ c' = c.mirror) ∧
      IsAttached j i A K f ∧ c'.Realises K f := by
  obtain ⟨A, c', f, hc, h', hf, -⟩ :=
    h.exists_gluing (hj.comp (isClosedEmbedding_pantsTorus i)).isEmbedding hφ
  exact ⟨A, c', f, hc, ⟨hK, hint, hf⟩, h'⟩

/-- Two spaces made of the pieces of trees that meet along their boundary tori make a space of a
closed tree. -/
theorem ClosedCode.exists_realises_of_union {Y : Type u} [TopologicalSpace Y] {K L : Set Y}
    (hK : IsClosed K) (hL : IsClosed L) (hKL : K ∪ L = univ) {s t : Code}
    {f : Circle × Circle → K} {g : Circle × Circle → L} (hs : s.Realises K f) (ht : t.Realises L g)
    (hf : range (fun x => (f x : Y)) = K ∩ L) (hg : range (fun x => (g x : Y)) = K ∩ L) :
    ∃ (A : Gluing) (t' : Code), (t' = t ∨ t' = t.mirror) ∧
      (⟨s, A, t'⟩ : ClosedCode).Realises Y := by
  obtain ⟨A, t', g', ht', h, hg', -⟩ := ht.exists_gluing
    (ψ := fun x => (f x : Y)) (IsEmbedding.subtypeVal.comp hs.compact.2.2.isEmbedding)
    (hg.trans hf.symm)
  exact ⟨A, t', ht', K, L, f, g', hK, hL, hs, h, hKL, hf.symm, hg'⟩

end FurtherProofs.GraphManifold
