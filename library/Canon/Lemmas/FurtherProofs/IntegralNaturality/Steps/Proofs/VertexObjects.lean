/-
The functor of steps of objects that are read in a theory of bends.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.Proofs.NaturalFunctor
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.StabilisationSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.OtherSide.Proofs.ConjugateSystem
import Canon.Lemmas.FurtherProofs.IntegralNaturality.Steps.Proofs.Along

/-!
# Objects at the vertices, read from both sides

The objects at the vertices of a based manifold are read in a theory of bends through the diagrams
of the vertices, and also through the conjugate diagrams, in which the two sides of the surface are
exchanged. Suppose that every diffeomorphism isotopic to the identity and every stabilisation with a
long neck has an isomorphism that belongs to it in both readings. Then the objects are those of a
functor of steps.

## Main definitions

* `FurtherProofs.IntegralNaturality.VertexObjects`: objects at the vertices, with both readings;
* `FurtherProofs.IntegralNaturality.VertexObjects.HasMoves`: the isomorphisms exist;
* `FurtherProofs.IntegralNaturality.VertexObjects.HasMoves.steps`: the functor of steps.

## Main results

* `FurtherProofs.IntegralNaturality.VertexObjects.HasMoves.isLocal_steps`,
  `FurtherProofs.IntegralNaturality.VertexObjects.HasMoves.isNatural_steps`: its properties.
-/

noncomputable section

open CategoryTheory Set Metric Topology Canon FloerAnalysis HeegaardFloer
open HeegaardFloer.Conjugation FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality FurtherProofs.FloerNaturality.BasedSurface
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.IntegralNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Five isomorphisms, bracketed in two ways. -/
private theorem trans_assoc₅ {C : Type*} [Category C] {A₁ A₂ A₃ A₄ A₅ A₆ : C} (a : A₁ ≅ A₂)
    (i : A₂ ≅ A₃) (m : A₃ ≅ A₄) (c : A₄ ≅ A₅) (b : A₅ ≅ A₆) :
    a ≪≫ (i ≪≫ m ≪≫ c) ≪≫ b = (a ≪≫ i) ≪≫ m ≪≫ c ≪≫ b := by
  simp only [Iso.trans_assoc]

variable {C : Type u} [Category.{v} C] {X : BasedThreeManifold}

/-- Objects at the vertices of a based manifold, read in a model of a theory of bends through the
diagrams and through the conjugate diagrams. -/
structure VertexObjects (f : Flavour) (s : X.SpinClass) (M : ModelTheory bodyPairs C) where
  /-- The object at a vertex. -/
  obj : FloerVertex X f s → C
  /-- The reading through the diagram. -/
  reading (n : FloerVertex X f s) : DiagramReading M s n.diagram (obj n)
  /-- The reading through the conjugate diagram. -/
  conjReading (n : FloerVertex X f s) :
    DiagramReading M (SmoothEulerStructure.conj s) (conjugateVertex rfl n).diagram (obj n)

namespace VertexObjects

variable {f : Flavour} {s : X.SpinClass} {M : ModelTheory bodyPairs C} (A : VertexObjects f s M)
  {n n' n'' : FloerVertex X f s} {δ ε : BasedDiffeomorphism X X}

/-- The isomorphism belongs to a diffeomorphism, in both readings. -/
structure IsAlong (δ : BasedDiffeomorphism X X) (m : A.obj n ≅ A.obj n') : Prop where
  reading : (A.reading n).IsAlong (A.reading n') δ m.hom
  conjReading : (A.conjReading n).IsAlong (A.conjReading n') δ m.hom

/-- The isomorphism belongs to a stabilisation, in both readings. -/
structure IsStabilisation (K : StabilisationDatum n.diagram n.path) (ε : ℝ)
    (J' : n'.diagram.StructurePath) (m : A.obj n ≅ A.obj n') : Prop where
  reading (hε : ε ∈ Ioo (0 : ℝ) (1 / 4)) (h : K.ConnectedSum ⟨ε, hε⟩ ≃ₜ n'.diagram.Surface) :
    K.IsPlacedBy ⟨ε, hε⟩ n'.diagram J' h →
      (A.reading n).IsStabilisation (A.reading n') K ⟨ε, hε⟩ h m.hom
  conjReading (hε : ε ∈ Ioo (0 : ℝ) (1 / 4))
    (h : K.conjugate.ConnectedSum ⟨ε, hε⟩ ≃ₜ (conjugateVertex rfl n').diagram.Surface) :
    K.conjugate.IsPlacedBy ⟨ε, hε⟩ (conjugateVertex rfl n').diagram
        (conjPath (isAntiBiholomorphic_conjugateHomeomorph n'.diagram) J') h →
      (A.conjReading n).IsStabilisation (A.conjReading n') K.conjugate ⟨ε, hε⟩ h m.hom

/-- All vertices have circles and generators, and every diffeomorphism isotopic to the identity from
one side to another and every stabilisation with a long neck has an isomorphism. -/
structure HasMoves : Prop where
  genus_pos (n : FloerVertex X f s) : 0 < n.diagram.genus
  nonempty (n : FloerVertex X f s) : (n.diagram.spinGenerators s).Nonempty
  exists_isAlong {n n' : FloerVertex X f s} {δ : BasedDiffeomorphism X X} (hδ : δ.IsIsotopicToId)
    (h : n.side.image δ = n'.side) : ∃ m : A.obj n ≅ A.obj n', A.IsAlong δ m
  exists_isStabilisation {n n' : FloerVertex X f s} {K : StabilisationDatum n.diagram n.path}
    {ε : ℝ} {J' : n'.diagram.StructurePath} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (hs : n.diagram.IsAdmissibleFor Flavour.minus s) (hK : K.IsGeneralPosition s)
    (hlong : IsLongNeck K ε s J') (hφ : IsStabilisationChainMap n n' K ε J' φ) :
    ∃ m : A.obj n ≅ A.obj n', A.IsStabilisation K ε J' m

variable {A}

/-- The conjugates of the vertices have generators when the vertices have. -/
theorem nonempty_conj (h : ∀ n : FloerVertex X f s, (n.diagram.spinGenerators s).Nonempty)
    (n : FloerVertex X f (SmoothEulerStructure.conj s)) :
    (n.diagram.spinGenerators (SmoothEulerStructure.conj s)).Nonempty := by
  obtain ⟨e, -⟩ := (isConjugateDiagram_conjugateDiagram n.diagram).exists_matching
    (s := SmoothEulerStructure.conj s) (s' := s) (conj_conj_class s) rfl
  obtain ⟨x, hx⟩ := h (conjugateVertex (conj_conj_class s) n)
  exact ⟨_, (e.symm ⟨x, hx⟩).2⟩

/-- A diffeomorphism from one side to another carries the sides of the conjugates along. -/
theorem side_image_conjugateVertex (h : n.side.image δ = n'.side) :
    (conjugateVertex rfl n).side.image δ = (conjugateVertex rfl n').side :=
  (congrArg (BasedSide.image · δ) (side_conjugateVertex rfl n)).trans
    ((BasedSide.ext (image_otherSide (congrArg BasedSide.carrier h))).trans
      (side_conjugateVertex rfl n').symm)

/-- The isomorphism of a composite of diffeomorphisms. -/
theorem IsAlong.trans (hne : ∀ n : FloerVertex X f s, (n.diagram.spinGenerators s).Nonempty)
    {m : A.obj n ≅ A.obj n'} {m' : A.obj n' ≅ A.obj n''} (hm : A.IsAlong δ m)
    (hm' : A.IsAlong ε m') (hδ : δ.IsIsotopicToId) (h : n.side.image δ = n'.side) :
    A.IsAlong (ε.comp δ) (m ≪≫ m') where
  reading := hm.reading.trans hne (pushesForward_of_isIsotopicToId hδ s) h hm'.reading
  conjReading := hm.conjReading.trans (nonempty_conj hne) (pushesForward_of_isIsotopicToId hδ _)
    (side_image_conjugateVertex h) hm'.conjReading

/-- The isomorphism of an inverse diffeomorphism. -/
theorem IsAlong.symm {m : A.obj n ≅ A.obj n'} (hm : A.IsAlong δ m) : A.IsAlong δ.inv m.symm where
  reading := hm.reading.symm δ.apply_inv_apply
  conjReading := hm.conjReading.symm δ.apply_inv_apply

/-- The isomorphism of a diffeomorphism is that of every other one with the same values. -/
theorem IsAlong.congr {m : A.obj n ≅ A.obj n'} (hm : A.IsAlong δ m) (h : ∀ x, ε x = δ x) :
    A.IsAlong ε m :=
  BasedDiffeomorphism.ext h ▸ hm

/-- The identity belongs to the diffeomorphisms that fix the surface. -/
theorem isAlong_refl {n : FloerVertex X f s}
    (h : ∀ p, δ (n.diagram.inclusion p) = n.diagram.inclusion p) :
    A.IsAlong δ (Iso.refl (A.obj n)) where
  reading := (A.reading n).isAlong_id h
  conjReading := (A.conjReading n).isAlong_id fun _ => h _

/-- The identity belongs to the isotopies that keep the side. -/
theorem isAlong_refl_of_isSideIsotopy {n : FloerVertex X f s} {Ψ : ℝ → BasedDiffeomorphism X X}
    (hΨ : IsSideIsotopy n.diagram.lowerBody Ψ) : A.IsAlong (Ψ 1) (Iso.refl (A.obj n)) where
  reading := (A.reading n).isAlong_id_of_isSideIsotopy hΨ n.inclusion_basepoint
  conjReading := (A.conjReading n).isAlong_id_of_isSideIsotopy
    ⟨hΨ.contMDiff, hΨ.apply_zero, fun t => image_upperBody_eq (hΨ.image_eq t)⟩
    (conjugateVertex rfl n).inclusion_basepoint

namespace HasMoves

variable (H : A.HasMoves)
include H

/-- **The isomorphism of a diffeomorphism is unique.** -/
theorem unique {m m' : A.obj n ≅ A.obj n'} (hδ : δ.IsIsotopicToId)
    (h : n.side.image δ = n'.side) (hm : A.IsAlong δ m) (hm' : A.IsAlong δ m') : m = m' :=
  Iso.ext (hm.reading.unique H.nonempty (H.genus_pos n') (pushesForward_of_isIsotopicToId hδ s) h
    hm'.reading)

/-- **The functor of steps** of the objects at the vertices. -/
def steps : SideFunctor X C where
  obj U := A.obj (vertexOver f s U)
  carry d hd h := (H.exists_isAlong hd (image_side_vertexOver h)).choose
  carry_trans d e c hd he hc hU hV hcde hW :=
    H.unique hc (image_side_vertexOver hW)
      ((((H.exists_isAlong hd (image_side_vertexOver hU)).choose_spec).trans H.nonempty
        (H.exists_isAlong he (image_side_vertexOver hV)).choose_spec hd
          (image_side_vertexOver hU)).congr hcde)
      (H.exists_isAlong hc (image_side_vertexOver hW)).choose_spec
  IsBend {U V} ψ φ := ∃ (n n' : FloerVertex X f s) (K : StabilisationDatum n.diagram n.path) (ε : ℝ)
    (J' : n'.diagram.StructurePath) (α δ : BasedDiffeomorphism X X)
    (i : A.obj (vertexOver f s U) ≅ A.obj n) (m : A.obj n ≅ A.obj n')
    (c : A.obj n' ≅ A.obj (vertexOver f s V)), α.IsIsotopicToId ∧ δ.IsIsotopicToId ∧
      U.image α = n.side ∧ n'.side.image δ = V ∧
      IsPlacedIn (α.toDiffeomorph '' (ψ.symm '' closedBall 0 128)) K ε n'.diagram J' ∧
      (∀ x ∉ ψ.symm '' closedBall 0 128, ∀ᶠ y in 𝓝 x, δ (α y) = y) ∧ A.IsAlong α i ∧
      A.IsStabilisation K ε J' m ∧ A.IsAlong δ c ∧ φ = i ≪≫ m ≪≫ c
  exists_isBend {U V ψ} hψ hw := by
    obtain ⟨n, n', -, hU, hV, K, ε, J', φ, -, hs, hK, hlong, hp, hφ, -⟩ :=
      exists_isPlacedIso_of_bend (f := f) (s := s) hψ hw
    have hid : ∀ W : BasedSide X, W.image (BasedDiffeomorphism.id X) = W := fun W =>
      BasedSide.ext (image_id _)
    have hi := BasedDiffeomorphism.isIsotopicToId_id X
    obtain ⟨i, hi'⟩ := H.exists_isAlong hi
      (((hid _).trans (side_vertexOver U)).trans hU.symm : (vertexOver f s U).side.image _ = n.side)
    obtain ⟨m, hm⟩ := H.exists_isStabilisation hs hK hlong hφ
    obtain ⟨c, hc⟩ := H.exists_isAlong hi
      (((hid _).trans hV).trans (side_vertexOver V).symm : n'.side.image _ = _)
    refine ⟨_, n, n', K, ε, J', _, _, i, m, c, hi, hi, (hid U).trans hU.symm, (hid _).trans hV, ?_,
      fun _ _ => Filter.Eventually.of_forall fun _ => rfl, hi', hm, hc, rfl⟩
    rwa [show (BasedDiffeomorphism.id X).toDiffeomorph '' (ψ.symm '' closedBall 0 128) =
      ψ.symm '' closedBall 0 128 from image_id _]

/-- The isomorphism of a diffeomorphism in the functor of steps. -/
theorem isAlong_carry {U V : BasedSide X} {d : BasedDiffeomorphism X X} (hd : d.IsIsotopicToId)
    (h : d.toDiffeomorph '' U.carrier = V.carrier) : A.IsAlong d (H.steps.carry d hd h) :=
  (H.exists_isAlong hd (image_side_vertexOver h)).choose_spec

/-- Diffeomorphisms at rest near the boundary of a side act trivially. -/
theorem isLocal_steps : H.steps.IsLocal where
  carry_of_germ d hd U h hU := by
    refine H.unique hd (image_side_vertexOver h) (H.isAlong_carry hd h) (isAlong_refl fun p => ?_)
    have h1 := range_inclusion_eq_frontier (vertexOver f s U)
    rw [side_vertexOver] at h1
    exact (hU _ (h1.le (mem_range_self p))).self_of_nhds

/-- **The functor of steps is natural.** -/
theorem isNatural_steps : H.steps.IsNatural where
  carry_of_keep {U Ψ} hΨ h0 hU hd := by
    refine H.unique hd (image_side_vertexOver (hU 1)) (H.isAlong_carry hd (hU 1))
      (isAlong_refl_of_isSideIsotopy ⟨hΨ, h0, fun t => ?_⟩)
    rw [← closure_side, side_vertexOver]
    exact ((Ψ t).toDiffeomorph.toHomeomorph.image_closure _).trans (congrArg closure (hU t))
  isBend_restr _ _ hφ _ _ _ := hφ
  isBend_carry {U V U' V' ψ φ} _ _ hφ d hd hU hV := by
    obtain ⟨n, n', K, ε, J', α, δ, i, m, c, hα, hδ, hUn, hVn, hp, hr, hi, hm, hc, rfl⟩ := hφ
    have hinv := isIsotopicToId_inv hd
    have hball : (d.toDiffeomorph.toHomeomorph.transOpenPartialHomeomorph ψ).symm ''
        closedBall 0 128 = d.inv.toDiffeomorph '' (ψ.symm '' closedBall 0 128) :=
      image_comp d.inv.toDiffeomorph ψ.symm _
    have hp' : (α.comp d).toDiffeomorph '' (d.inv.toDiffeomorph '' (ψ.symm '' closedBall 0 128)) =
        α.toDiffeomorph '' (ψ.symm '' closedBall 0 128) :=
      (image_image _ _ _).trans (image_congr fun x _ => congrArg α (d.apply_inv_apply x))
    have hUd : U'.image d = U := BasedSide.ext hU
    have hVd : V.image d.inv = V' := BasedSide.ext (by
      show d.inv.toDiffeomorph '' V.carrier = V'.carrier
      rw [← hV, image_image]
      exact (image_congr fun x _ => d.inv_apply_apply x).trans (image_id _))
    refine ⟨n, n', K, ε, J', α.comp d, d.inv.comp δ, H.steps.carry d hd hU ≪≫ i, m,
      c ≪≫ (H.steps.carry d hd hV).symm, isIsotopicToId_comp hd hα, isIsotopicToId_comp hδ hinv,
      by rw [side_image_comp, hUd, hUn], by rw [side_image_comp, hVn, hVd], by rwa [hball, hp'],
      fun x hx => ?_, (H.isAlong_carry hd hU).trans H.nonempty hi hd (image_side_vertexOver hU), hm,
      hc.trans H.nonempty (H.isAlong_carry hd hV).symm hδ (hVn.trans (side_vertexOver V).symm),
      trans_assoc₅ _ _ _ _ _⟩
    have hx' : d x ∉ ψ.symm '' closedBall 0 128 := fun ⟨z, hz, hzx⟩ =>
      hx ⟨z, hz, (congrArg d.inv hzx).trans (d.inv_apply_apply x)⟩
    filter_upwards [(d.toDiffeomorph.contMDiff.continuous.tendsto x).eventually (hr _ hx')]
      with y hy
    exact (congrArg d.inv hy).trans (d.inv_apply_apply y)

end HasMoves

end VertexObjects

end FurtherProofs.IntegralNaturality

end
