/-
Automorphisms of the cells of the componentwise-signature bordism bicategory with any signature.
-/
import Canon.Lemmas.BordismPresentation.Signature.WeightShift
import Canon.Lemmas.FurtherTheory.SignatureCircle.ForcedWeights

/-!
# Automorphisms of any signature

Projective planes summed to the bounding 4-manifold of an identity 2-cell change its signature and
not its class of bordisms.  Where signatures determine the 2-cells, the result is invertible.

## Main results

* `FurtherTheory.SignatureCircle.exists_iso_hasTotalSignature`: automorphisms of any signature.
-/

open Set TopologicalSpace CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open BordismPresentation.Signature
open scoped Manifold

noncomputable section

namespace FurtherTheory.SignatureCircle

/-- The bounding 4-manifold over the cylinder of a 1-morphism with a connected bounding 3-manifold
is connected. -/
theorem preconnectedSpace_bounding_of_bordismClass_eq_id {A A' : CSig.Obj} {f : CSig.Hom A A'}
    [PreconnectedSpace f.bounding.carrier] (x : TwoHom f f)
    (hx : (TwoClass.mk x).bordismClass = TwoBordism.Class.id f.bordism) :
    PreconnectedSpace x.bounding.carrier := by
  obtain ⟨ψ, -, s, hs, hψ, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1 hx.symm
  obtain ⟨⟨cS, -, cX, -, -⟩, -⟩ := x.continuous_incl_and_cover
  have cb : Continuous x.boundaryIncl :=
    x.bounding.isLocalDiffeomorph_collar.contMDiff.continuous.comp (by fun_prop)
  have key : ∀ w, ∃ v, x.boundaryIncl (x.inclSource v) ∈ connectedComponent w := fun w => by
    obtain ⟨p, hp⟩ := x.exists_boundaryIncl_inclBordism_mem w
    obtain ⟨r, rfl⟩ := ψ.surjective p
    refine ⟨f.boundaryIncl (f.inclBordism r.2), mem_connectedComponent_trans ?_ hp⟩
    rw [← x.incl_faces.1, ← hψ _ (by
      simpa [Manifold.halfLineCoord] using
        (Manifold.halfLineCoord_mk_of_nonneg (le_refl (0 : ℝ))).trans_lt hs)]
    exact mem_connectedComponent_map (cb.comp (cX.comp ψ.continuous))
      (sourceCollar_cylinder_mem f.bordism r)
  refine ⟨isPreconnected_of_forall_pair fun w _ w' _ => ?_⟩
  obtain ⟨v, hv⟩ := key w
  obtain ⟨v', hv'⟩ := key w'
  refine ⟨connectedComponent w, subset_univ _, mem_connectedComponent, ?_,
    isPreconnected_connectedComponent⟩
  have h : x.boundaryIncl (x.inclSource v') ∈ connectedComponent (x.boundaryIncl (x.inclSource v)) :=
    (isPreconnected_range (cb.comp cS)).subset_connectedComponent (mem_range_self v)
      (mem_range_self v')
  rw [connectedComponent_eq hv, connectedComponent_eq h, ← connectedComponent_eq hv']
  exact mem_connectedComponent

variable {B : ComponentwiseSignatureBordismBicategory} {a b : B.toSymMonBicat.carrier}

/-- A 2-cell of signature zero over an identity has signature weight zero. -/
theorem HasTotalSignature.hasZeroSignature_of_bordismClass_eq_id {f : a ⟶ b}
    [PreconnectedSpace (B.hom f).bounding.carrier] {η : f ⟶ f}
    (h : HasTotalSignature (B := B) η 0)
    (hη : (B.hom₂ η).bordismClass = TwoBordism.Class.id (B.hom f).bordism) :
    (B.hom₂ η).HasZeroSignature := by
  obtain ⟨-, x, hx, hs⟩ := h
  have := preconnectedSpace_bounding_of_bordismClass_eq_id x (hx ▸ hη)
  refine ⟨x, hx, fun U hU => ?_⟩
  rcases isClopen_iff.1 (⟨hU, U.2⟩ : IsClopen (U : Set x.bounding.carrier)) with h | h
  · obtain rfl : U = ⊥ := Opens.ext h
    obtain ⟨t, ht⟩ := x.bounding.exists_isSignature_restrictOpens finrank_closedModel ⊥ hU
    have h2 := x.bounding.isSignature_add hU hU (by simp) (T := ⊥) (by simp) ht ht
    have h3 : t + t = t := x.bounding.isSignature_restrictOpens_unique ⊥ hU h2 ht
    obtain rfl : t = 0 := by omega
    exact ht
  · obtain rfl : U = ⊤ := Opens.ext h
    exact hs

/-- Over every identity there are 2-cells of every signature. -/
theorem exists_hasTotalSignature (f : a ⟶ b) [TietzeExtension.{0, 0} (B.hom f).bounding.carrier]
    (n : ℤ) : ∃ η : f ⟶ f, (B.hom₂ η).bordismClass = TwoBordism.Class.id (B.hom f).bordism ∧
      HasTotalSignature (B := B) η n := by
  have hid := B.cells.hom₂_id f
  have hcomp : ∀ {η θ : f ⟶ f} {m k : ℤ},
      (B.hom₂ η).bordismClass = TwoBordism.Class.id (B.hom f).bordism ∧
        HasTotalSignature (B := B) η m →
      (B.hom₂ θ).bordismClass = TwoBordism.Class.id (B.hom f).bordism ∧
        HasTotalSignature (B := B) θ k →
      (B.hom₂ (η ≫ θ)).bordismClass = TwoBordism.Class.id (B.hom f).bordism ∧
        HasTotalSignature (B := B) (η ≫ θ) (m + k) := fun hη hθ =>
    ⟨(bordismClass_comp_eq_id (hη.1.trans hid.symm) (hθ.1.trans hid.symm)).trans hid,
      hη.2.comp hθ.2⟩
  have hone : ∀ {e : ℤ}, e = 1 ∨ e = -1 → ∃ η : f ⟶ f,
      (B.hom₂ η).bordismClass = TwoBordism.Class.id (B.hom f).bordism ∧
        HasTotalSignature (B := B) η e := fun he => by
    obtain ⟨x, hx, h0⟩ := B.bicategoryCells.hom₂_id f
    obtain ⟨v⟩ := nonempty_of_tietzeExtension (B.hom f).bounding.carrier
    obtain ⟨W, hW, hs⟩ := x.exists_signature_shift (x.inclSource v) he
    obtain ⟨U, hU, hUx, hUs⟩ := hs ⊤ isClosed_univ
    obtain rfl : U = ⊤ := Opens.ext <| eq_univ_of_forall fun w => by
      obtain ⟨p, hp⟩ := hW.1 w
      exact IsClopen.connectedComponent_subset ⟨hU, U.2⟩
        ((hUx p).2 trivial) (connectedComponent_eq hp ▸ mem_connectedComponent)
    obtain ⟨t, ht⟩ := W.exists_isSignature_restrictOpens finrank_closedModel ⊤ isClosed_univ
    have hte := (hUs 0 t (h0 ⊤ isClosed_univ) ht).1 trivial
    rw [zero_add] at hte
    refine ⟨B.hom₂.symm (TwoClass.mk { x with bounding := W, componentwise := hW }), ?_,
      isTargetGoodCell_of_tietzeExtension _, _, (B.hom₂.apply_symm_apply _).symm, hte ▸ ht⟩
    rw [B.hom₂.apply_symm_apply, ← hid, ← hx]
    rfl
  obtain ⟨η, hη⟩ := hone (.inl rfl)
  obtain ⟨θ, hθ⟩ := hone (.inr rfl)
  induction n with
  | zero => exact ⟨𝟙 f, hid, (isWeighting B).id f⟩
  | succ n ih => exact ih.elim fun κ hκ => ⟨κ ≫ η, hcomp hκ hη⟩
  | pred n ih => exact ih.elim fun κ hκ => ⟨κ ≫ θ, hcomp hκ hθ⟩

/-- **Automorphisms of every signature over the identity.**  Where signatures determine the
2-cells, a 1-cell whose bounding 3-manifold has the extension property, such as a ball, has an
automorphism of any given signature whose class of bordisms is that of the identity. -/
theorem exists_iso_hasTotalSignature (hdet : WeightsDetermine (B.obj a) (B.obj b)) (f : a ⟶ b)
    [TietzeExtension.{0, 0} (B.hom f).bounding.carrier] (n : ℤ) :
    ∃ s : f ≅ f, (B.hom₂ s.hom).bordismClass = TwoBordism.Class.id (B.hom f).bordism ∧
      HasTotalSignature (B := B) s.hom n := by
  have := preconnectedSpace_of_tietzeExtension (B.hom f).bounding.carrier
  have hid := B.cells.hom₂_id f
  have key : ∀ {η θ : f ⟶ f} {m : ℤ},
      (B.hom₂ η).bordismClass = TwoBordism.Class.id (B.hom f).bordism ∧
        HasTotalSignature (B := B) η m →
      (B.hom₂ θ).bordismClass = TwoBordism.Class.id (B.hom f).bordism ∧
        HasTotalSignature (B := B) θ (-m) → η ≫ θ = 𝟙 f := fun {η θ m} hη hθ => by
    have hc := (bordismClass_comp_eq_id (hη.1.trans hid.symm) (hθ.1.trans hid.symm)).trans hid
    have hs := hη.2.comp hθ.2
    rw [add_neg_cancel] at hs
    exact B.hom₂.injective (hdet.eq_of_hasZeroSignature
      (hs.hasZeroSignature_of_bordismClass_eq_id hc) (B.bicategoryCells.hom₂_id f)
      (hc.trans hid.symm))
  obtain ⟨η, hη⟩ := exists_hasTotalSignature (B := B) f n
  obtain ⟨θ, hθ⟩ := exists_hasTotalSignature (B := B) f (-n)
  exact ⟨⟨η, θ, key hη hθ, key hθ (by rwa [neg_neg])⟩, hη⟩

end FurtherTheory.SignatureCircle
