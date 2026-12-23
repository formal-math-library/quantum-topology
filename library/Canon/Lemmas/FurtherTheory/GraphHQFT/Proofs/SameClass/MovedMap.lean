/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.MovedImage
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.SameClass.MapMove

/-!
# The surgery theory and homotopies of the map

A surgery theory gives a filling the same vector when its map is moved by a homotopy relative to the
boundary, and its colouring along the homotopy.

## Main results

* `FurtherTheory.GraphHQFT.MapMove.vector_eq`: the vectors are equal.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT AlgebraicTopology
open FieldTheoryResults FieldTheoryResults.SurgeryHQFT ShortProofs.SurgeryHQFT
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.MapMove

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} [PathConnectedSpace X]
  {P : ExtendedFilling S φ} (K : MapMove P.toFilling)

omit [PathConnectedSpace X] in
theorem map_incl₁ (m : P.toFilling.bare.base₁.M) :
    K.map ⟨P.toFilling.bare.incl₁ m, P.toFilling.incl₁_mem m⟩ =
      P.toFilling.map ⟨P.toFilling.bare.incl₁ m, P.toFilling.incl₁_mem m⟩ :=
  (K.homotopy.fst_eq_snd ⟨m, rfl⟩).symm

/-- The extended filling with the moved map. -/
@[reducible] def extended : ExtendedFilling S φ where
  toFilling := K.filling
  lagrangian := P.lagrangian
  isLagrangian := P.isLagrangian
  weight := P.weight

/-- An isomorphism from the surface of a filling, for the filling with the moved map. -/
def isoFrom {M : ExtendedXSurface X x} (e : P.surface.Iso M) : K.extended.surface.Iso M where
  toXHomeomorph :=
    { toDiffeomorph := e.toXHomeomorph.toDiffeomorph
      isPreserving := e.toXHomeomorph.isPreserving
      image_basepoints := e.toXHomeomorph.image_basepoints
      charMap_comp := fun m => (e.toXHomeomorph.charMap_comp m).trans (K.map_incl₁ m).symm }
  map_lagrangian := e.map_lagrangian

/-- An isomorphism onto the surface of a filling, for the filling with the moved map. -/
def isoTo {M : ExtendedXSurface X x} (e : M.Iso P.surface) : M.Iso K.extended.surface where
  toXHomeomorph :=
    { toDiffeomorph := e.toXHomeomorph.toDiffeomorph
      isPreserving := e.toXHomeomorph.isPreserving
      image_basepoints := e.toXHomeomorph.image_basepoints
      charMap_comp := fun m => (K.map_incl₁ _).trans (e.toXHomeomorph.charMap_comp m) }
  map_lagrangian := e.map_lagrangian

/-- The moved fillings of a disjoint union fill the disjoint union. -/
def disjointUnion {P P' Q : ExtendedFilling S φ} (K : MapMove P.toFilling)
    (K' : MapMove P'.toFilling) (L : MapMove Q.toFilling)
    (D : P.surface.DisjointUnion P'.surface Q.surface) :
    K.extended.surface.DisjointUnion K'.extended.surface L.extended.surface where
  toDisjointUnion :=
    { D.toDisjointUnion with
      charMap_i := fun m => (L.map_incl₁ _).trans
        ((D.toDisjointUnion.charMap_i m).trans (K.map_incl₁ m).symm)
      charMap_j := fun m => (L.map_incl₁ _).trans
        ((D.toDisjointUnion.charMap_j m).trans (K'.map_incl₁ m).symm) }
  lagrangian_eq := D.lagrangian_eq

/-- The constant homotopy. -/
def refl (P : Filling S φ) : MapMove P :=
  ⟨P.map, .refl _ _⟩

/-- Along the constant homotopy only the tracks change, to homotopic ones. -/
theorem moved_refl (P : Filling S φ) : Moved P.colouring (refl P).filling.colouring := by
  have h : ∀ {a : ↥P.graph.supportᶜ} (p : Path x (P.map a)),
      (p.trans ((refl P).homotopy.toHomotopy.evalAt a)).Homotopic p := fun {a} p => by
    have : (refl P).homotopy.toHomotopy.evalAt a = Path.refl (P.map a) := rfl
    rw [this]
    exact ⟨Path.Homotopy.transRefl p⟩
  exact Moved.of_tracks P.colouring (fun a => h _) (fun c => h _)
    (refl P).filling.colouring.degree_eq (refl P).filling.colouring.inElem_eq
    (refl P).filling.colouring.outElem_eq

variable [RightRigidCategory C] [PivotalCategoryB C] {E : ExtendedHQFT X x k} {D : k}

/-- **A surgery theory does not see homotopies of the map** relative to the boundary: a filling has
the vector of the filling with the moved map. -/
theorem vector_eq (hX : IsEilenbergMacLaneOneB G X) (hS : S.IsGModular)
    (v : ∀ P : ExtendedFilling S φ, E.space P.surface)
    (hspan : ∀ M : ExtendedXSurface X x, Submodule.span k
      {y | ∃ (P : ExtendedFilling S φ) (e : P.surface.Iso M), y = E.act e (v P)} = ⊤)
    (hpush : ∀ (P : ExtendedFilling S φ) (W : WeightedXCobordism X x) (Q : ExtendedFilling S φ)
      (f : P.surface.Iso W.base₀)
      (g : XCobordism.Gluing P.bare.toXCobordism W.forgetTarget.toXCobordism Q.bare.toXCobordism
        (P.attachIso W f).toXHomeomorph)
      (e : W.base₁.Iso Q.surface) (F : P.toFilling.GraphImage Q.toFilling g.j₀),
      (∀ m, e.toXHomeomorph.toDiffeomorph m = g.base₁.toDiffeomorph m) →
      Function.Bijective F.index →
      (∀ w h, Q.toFilling.map ⟨g.j₁ w, h⟩ = W.toXCobordism.charMap w) →
      WeightedXCobordism.IsGluing P.bare W.forgetTarget Q.bare (P.attachIso W f) g →
      v Q = E.act e (E.τ W (E.act f (v P))))
    (hunion : ∀ (P P' Q : ExtendedFilling S φ)
      (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
      (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
      (F : P.toFilling.GraphImage Q.toFilling D₀.i)
      (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
      (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
      (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
      IsCompl (Set.range F.index) (Set.range F'.index) →
      Q.weight = P.weight + P'.weight → E.tensorIso D₁ (v Q) = v P ⊗ₜ v P')
    (hclosed : ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
      ConnectedSpace P.toFilling.bare.W →
      ∀ (Q : SurgeryHQFT.SurgeryPresentation P.toFilling) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
        (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)),
        E.unitIso P.surface h (v P) = P.presentedValue Q D N R fun a => (hR a).mem)
    (hpres : ∀ P : Filling S φ, IsEmpty P.surface.M → ConnectedSpace P.bare.W →
      Nonempty (SurgeryHQFT.SurgeryPresentation P))
    {M : ExtendedXSurface X x} (e : P.surface.Iso M) :
    E.act (K.isoFrom e) (v K.extended) = E.act e (v P) := by
  obtain ⟨N, R, hR⟩ := hS.1.exists_representativeSet
  have hR' := fun a => hR.isRepresentativeSimples a
  let b : ∀ (P : ExtendedFilling S φ) (K : MapMove P.toFilling), E.space P.surface := fun P K =>
    E.act (K.isoFrom (isoRefl P.surface)) (v K.extended)
  have hb : ∀ (P : ExtendedFilling S φ) (K : MapMove P.toFilling) {M} (e : P.surface.Iso M),
      E.act (K.isoFrom e) (v K.extended) = E.act e (b P K) := fun P K M e =>
    LinearEquiv.congr_fun (E.act_comp (K.isoFrom (isoRefl P.surface)) e (K.isoFrom e)
      fun _ => rfl) _
  have hbU : ∀ (P P' Q : ExtendedFilling S φ) (K : MapMove P.toFilling) (K' : MapMove P'.toFilling)
      (L : MapMove Q.toFilling)
      (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
      (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
      (F : K.filling.GraphImage L.filling D₀.i) (F' : K'.filling.GraphImage L.filling D₀.j),
      (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
      (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) → IsCompl (range F.index) (range F'.index) →
      Q.weight = P.weight + P'.weight → E.tensorIso D₁ (b Q L) = b P K ⊗ₜ b P' K' := by
    intro P P' Q K K' L D₀ D₁ F F' hi hj hc hw
    refine (LinearMap.congr_fun (E.tensorIso_natural (K.disjointUnion K' L D₁) D₁
      (K.isoFrom (isoRefl P.surface)) (K'.isoFrom (isoRefl P'.surface))
      (L.isoFrom (isoRefl Q.surface)) (fun _ => rfl) fun _ => rfl) (v L.extended)).trans ?_
    exact congrArg (TensorProduct.map _ _) (hunion K.extended K'.extended L.extended D₀
      (K.disjointUnion K' L D₁) F F' hi hj hc hw)
  -- on a closed filling both vectors are the scalar of the surgery formula
  let R' : ∀ P : ExtendedFilling S φ, E.space P.surface → Prop := fun P y => ∃ K, y = b P K
  have hrefl : ∀ P : ExtendedFilling S φ, b P (refl P.toFilling) = v P := fun P =>
    (act_eq_refl E ((refl P.toFilling).isoFrom (isoRefl P.surface)) (fun _ => rfl) _).trans
      (isTwinRelation_moved.vector_eq hX hS v hspan hpush hunion hclosed hpres P _
        (moved_refl P.toFilling))
  have hval : ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M) y y', R' P y →
      R' P y' → E.unitIso P.surface h y = E.unitIso P.surface h y' := by
    refine unitIso_eq_of_related ?_ ?_ ?_
    · rintro P P' Q D₀ D₁ F F' h h' hi hj hc hw _ ⟨L, rfl⟩
      obtain ⟨K, K', F₁, F₁', h₁, h₁'⟩ := L.exists_part D₀ F F' hc
      exact ⟨_, _, ⟨K, rfl⟩, ⟨K', rfl⟩, hbU P P' Q K K' L D₀ D₁ F₁ F₁' hi hj
        (by rw [h₁, h₁']; exact hc) hw⟩
    · rintro P h hW _ _ ⟨⟨g, H⟩, rfl⟩ ⟨⟨g', H'⟩, rfl⟩
      obtain rfl : g = g' := ContinuousMap.ext fun z => hW.elim z.1
      obtain rfl : H = H' := DFunLike.ext _ _ fun z => hW.elim z.2.1
      rfl
    · have key : ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
          ConnectedSpace P.toFilling.bare.W → ∀ y, R' P y →
          E.unitIso P.surface h y = E.unitIso P.surface h (v P) := by
        rintro P h hc _ ⟨K, rfl⟩
        obtain ⟨Q⟩ := hpres P.toFilling h hc
        obtain ⟨Q', -, hσ, hv⟩ := exists_presentation_moved P.toFilling _ K.homotopy.toHomotopy Q
        rw [hclosed P h hc Q N R hR']
        refine (unitIso_act E _ (M := K.extended.surface) h h _).trans ?_
        refine (hclosed K.extended h hc Q' N R hR').trans ?_
        rw [ExtendedFilling.presentedValue, ExtendedFilling.presentedValue, hσ, hv]
      exact fun P h hc y y' hy hy' => (key P h hc y hy).trans (key P h hc y' hy').symm
  let I : Type _ := Σ P : ExtendedFilling S φ, MapMove P.toFilling
  have h : IsVectorSystem (E := E) (E' := E) (fun i : I => i.1.surface) (fun i => v i.1)
      (fun i => b i.1 i.2) :=
    { glue := by
        rintro ⟨P, K⟩ W f
        obtain ⟨Q, g, e, F, he, hF, hmap, hgl⟩ := exists_extendedFilling_glued P W f
        obtain ⟨L, F', hF', hmap'⟩ := K.exists_glue g F hmap
        refine ⟨⟨Q, L⟩, e, hpush P W Q f g e F he hF hmap hgl, ?_⟩
        refine (congrArg (E.act (L.isoFrom (isoRefl Q.surface))) (hpush K.extended W L.extended
          (K.isoFrom f) g (L.isoTo e) F' he (hF' ▸ hF) hmap' hgl)).trans ?_
        rw [hb P K f]
        exact (LinearEquiv.congr_fun (E.act_comp (L.isoTo e) (L.isoFrom (isoRefl Q.surface)) e
          fun _ => rfl) _).symm
      union := by
        rintro ⟨P, K⟩ ⟨P', K'⟩
        obtain ⟨Q, D₀, D₁, F, F', hi, hj, hc, hw⟩ := exists_extendedFilling_sum P P'
        obtain ⟨L, F₁, F₁', h₁, h₁'⟩ := K.exists_union K' D₀ F F'
        refine ⟨⟨Q, L⟩, D₁, hunion P P' Q D₀ D₁ F F' hi hj hc hw, ?_⟩
        exact hbU P P' Q K K' L D₀ D₁ F₁ F₁' hi hj (by rw [h₁, h₁']; exact hc) hw
      closed := fun ⟨P, K⟩ h => hval P h _ _ ⟨_, (hrefl P).symm⟩ ⟨K, rfl⟩ }
  have hspan' : ∀ M, Submodule.span k {y | ∃ (i : I) (e : i.1.surface.Iso M),
      y = E.act e (b i.1 i.2)} = ⊤ := fun M => by
    refine le_antisymm le_top ((hspan M).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨P, e, rfl⟩
    exact ⟨⟨P, refl P.toFilling⟩, e, congrArg (E.act e) (hrefl P).symm⟩
  have hmem := fun K : MapMove P.toFilling => mk_mem_systemPairs (E := E) (E' := E)
    (s := fun i : I => i.1.surface) (a := fun i => v i.1) (b := fun i => b i.1 i.2) ⟨P, K⟩
    (isoRefl P.surface)
  have h₀ := h.snd_eq_zero hspan' (M := P.surface)
    (by simpa using Submodule.sub_mem _ (hmem K) (hmem (refl P.toFilling)))
  rw [hb, (E.act (isoRefl P.surface)).injective (sub_eq_zero.1 h₀), hrefl]

end FurtherTheory.GraphHQFT.MapMove

end
