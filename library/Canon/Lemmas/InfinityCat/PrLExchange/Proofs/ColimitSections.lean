import Canon.Lemmas.InfinityCat.CompactObjects.CompactVertices
import Canon.Lemmas.InfinityCat.LocalObjects.OverContraction
import Canon.Lemmas.InfinityCat.PrLExchange.Proofs.ColimitAdjoint
import Canon.Lemmas.InfinityCat.PrLExchange.Proofs.ColimitDescent
import Canon.Lemmas.InfinityCat.PrLExchange.Proofs.TransportAdjoint
import Canon.Lemmas.InfinityCat.PrLExchange.Proofs.TransportColimit
import Canon.Lemmas.InfinityCat.RelativeAdjoint.PullbackBase

/-!
# Colimits of presentable infinity-categories are Cartesian sections

Let `Q` be an infinity-category equivalent to `Pr^L`, with its family `q`, and let `c` be a colimit
cocone in `Q` under a small diagram, with vertex `x`.  The Cartesian sections of `q` over the cone
restrict to equivalences with the fibre over `x` and with the Cartesian sections over the diagram.

Transport along the canonical cocone on the slice over `x` has a right adjoint over the slice, whose
values are Cartesian.  It gives a family of Cartesian sections over the cone.  Over the diagram
these are all the Cartesian sections, as transport along `c` is a colimit of the family.

See more: Lurie, *Higher topos theory*, Corollary 3.3.3.2 and Theorem 5.5.3.18.

## Main results

* `InfinityCat.IsColimitCocone.descends_op`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.MarkedPair (Descends)
open FurtherNotions (IsTransportToFibre exists_isTransportToFibre)

noncomputable section

namespace InfinityCat

open TwoCells (timesQCat)

attribute [local instance] Adjunction.quasicategory_obj

/-- The objects over `x` contract onto the identity of `x`, along their arrows to `x`. -/
theorem altSliceOver.exists_contraction_forget {C : SSet.{u}} (x : C _⦋0⦌) :
    ∃ (v : (altSliceOver (SSet.yonedaEquiv.symm x : Δ[0] ⟶ C)) _⦋0⦌)
      (φ : altSliceOver (SSet.yonedaEquiv.symm x : Δ[0] ⟶ C) ⊗ Δ[1] ⟶ altSliceOver _),
      ι₀ ≫ φ = 𝟙 _ ∧ ι₁ ≫ φ = SSet.const v ∧
        φ ≫ altSliceOver.forget _ = altSliceOver.cocone x ∧
        ∀ Z : SSet.{u}, (SSet.const v : Z ⟶ _) ▷ Δ[1] ≫ altSliceOver.cocone x = SSet.const x := by
  let K := altSliceOver (SSet.yonedaEquiv.symm x : Δ[0] ⟶ C)
  obtain ⟨f, hf, -⟩ := exists_lift_of_cocone (Z := Δ[0]) (z := x) (SSet.const x) (SSet.const x)
    (comp_const _ _) (comp_const _ _)
  let v : K _⦋0⦌ := SSet.yonedaEquiv f
  have hfv : (SSet.const v : Δ[0] ⟶ K) = f := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  let m : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ K ⊗ Δ[1] := CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _)
    (CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ intervalJoin)
  have hm₀ : ι₀ ≫ m = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x; rfl) ?_
    ext d ⟨r, t⟩
    exact SSet.stdSimplex.ext _ _ fun l => max_eq_left (Fin.zero_le _)
  have hm₁ : ι₁ ≫ m = fst K Δ[1] ≫ ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x; rfl) ?_
    ext d ⟨r, t⟩
    exact SSet.stdSimplex.ext _ _ fun l => max_eq_right (Fin.le_last _)
  obtain ⟨φ, hφ, hφf⟩ := exists_lift_of_cocone (z := x) (altSliceOver.cocone x)
    (m ≫ altSliceOver.cocone x) (by rw [← Category.assoc, hm₀, Category.id_comp])
    (by rw [← Category.assoc, hm₁, Category.assoc, altSliceOver.ι₁_cocone, comp_const])
  have hv : ∀ Z : SSet.{u}, (SSet.const v : Z ⟶ K) ▷ Δ[1] ≫ altSliceOver.cocone x =
      SSet.const x := fun Z => by
    rw [← comp_const (stdSimplex.isTerminalObj₀.from Z) v, comp_whiskerRight_assoc, hfv, hf,
      comp_const]
  refine ⟨v, φ, hom_ext_cocone ?_, hom_ext_cocone ?_, hφf, hv⟩
  · rw [comp_whiskerRight_assoc, hφ, id_whiskerRight, Category.id_comp]
    have : (ι₀ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1] ≫ m = 𝟙 _ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x; rfl) ?_
      ext d ⟨r, t⟩
      exact SSet.stdSimplex.ext _ _ fun l => max_eq_right (Fin.zero_le _)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) this).trans (Category.id_comp _))
  · rw [comp_whiskerRight_assoc, hφ, hv]
    have : (ι₁ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1] ≫ m = fst K Δ[1] ≫ ι₁ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x; rfl) ?_
      ext d ⟨r, t⟩
      exact SSet.stdSimplex.ext _ _ fun l => max_eq_left (Fin.le_last _)
    rw [← Category.assoc, this, Category.assoc, altSliceOver.ι₁_cocone, comp_const]

/-- A constant family pulls back to a constant family. -/
theorem isPullback_whiskerRight_fst {J L : SSet.{u}} (f : J ⟶ L) (E : SSet.{u}) :
    IsPullback (f ▷ E) (fst J E) (fst L E) f :=
  ⟨⟨whiskerRight_fst _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift s.snd (s.fst ≫ snd L E))
    (fun s => CartesianMonoidalCategory.hom_ext _ _ (by simp [s.condition]) (by simp))
    (fun s => lift_fst _ _) fun s m h₁ h₂ => CartesianMonoidalCategory.hom_ext _ _
      (by simpa using h₂) (by simp [← h₁])⟩⟩

/-- The part of a constant family over a vertex. -/
theorem isPullback_lift_const_fst {L : SSet.{u}} (v : L _⦋0⦌) (E : SSet.{u}) :
    IsPullback (lift (SSet.const v) (𝟙 E)) (stdSimplex.isTerminalObj₀.from E) (fst L E)
      (SSet.const v : Δ[0] ⟶ L) :=
  ⟨⟨by rw [lift_fst, comp_const]⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ snd L E)
    (fun s => CartesianMonoidalCategory.hom_ext _ _
      (by simpa [comp_const] using s.condition.symm) (by simp))
    (fun s => stdSimplex.isTerminalObj₀.hom_ext _ _) fun s m h₁ _ => by simp [← h₁]⟩⟩

variable {J X Q : SSet.{u}} [Quasicategory Q]
  {E : SSet.uliftFunctor.{u + 1, u}.obj Q ⟶ PrL.{w, u}} {q : X ⟶ Q}
  {e : catElements (E ≫ PrL.inclusion) ⟶ X} {B : Type u} [Category.{0} B]

/-- **Colimits in `Pr^L` are Cartesian sections**: these descend from the cone of a colimit cocone
to the diagram and to the vertex. -/
theorem IsColimitCocone.descends_op (hE : IsEquivalence E)
    (he : IsClassifyingEquivalence (E ≫ PrL.inclusion) q e) (ψ : J ≅ nerve B)
    (hJ : ∀ n, Small.{w} (J.obj n)) {c : J ⊗ Δ[1] ⟶ Q} {x : Q _⦋0⦌} (h : IsColimitCocone c x)
    (hx : ι₁ ≫ c = SSet.const x) :
    Descends (opFunctor.map q) (opFunctor.map (coneDesc c x hx)) (opFunctor.map (coneBase J)) ∧
      Descends (opFunctor.map q) (opFunctor.map (coneDesc c x hx))
        (opFunctor.map (conePoint J)) := by
  obtain ⟨hfib, htr⟩ := he.range_le_iff.1 range_comp_inclusion_le
  have hq := he.1
  have hq₁ := hq.1
  have hq' := isCoCartesianFibration_op_of_adjunctions hq
    (hasRightAdjointTransport_of_presentable hq hfib htr)
  refine ⟨?_, descends_op_conePoint hq' _⟩
  -- transport along the canonical cocone on the slice over `x`
  let κ := altSliceOver.cocone x
  have hκ₀ : ι₀ ≫ κ = altSliceOver.forget _ := altSliceOver.ι₀_cocone x
  have hκ₁ : ι₁ ≫ κ = SSet.const x := altSliceOver.ι₁_cocone x
  let L : SSet.QCat.{u} := ⟨_, quasicategory_altSliceOver x⟩
  have : Quasicategory L.obj := L.property
  let r : pullback q (ι₀ ≫ κ) ⟶ L.obj := pullback.snd _ _
  let t : pullback q (ι₀ ≫ κ) ⟶ X := pullback.fst _ _
  have sq : IsPullback t r q (ι₀ ≫ κ) := IsPullback.of_hasPullback _ _
  have := (hq.of_isPullback sq).1
  let Y : SSet.QCat.{u} := ⟨pullback q (ι₀ ≫ κ), quasicategory_of_innerFibration r⟩
  obtain ⟨hx', -⟩ := hfib x
  let D : SSet.QCat.{u} := ⟨(fibre q x : SSet.{u}), hx'⟩
  obtain ⟨I, hI⟩ := exists_isTransportToFibre hq (H := r ▷ Δ[1] ≫ κ) (s := x) t
    (by rw [ι₀_comp_assoc, sq.w]) (by rw [ι₁_comp_assoc, hκ₁, comp_const])
  obtain ⟨G, adj, hadj, hcart⟩ := exists_rightAdjoint_transport hq hfib htr (L := L) (Y := Y) hκ₁ sq
    (ObjectProperty.homMk I : Y ⟶ D) hI
  let g : L.obj ⊗ D.obj ⟶ pullback q (ι₀ ≫ κ) := G.hom
  have hgr : g ≫ r = fst _ _ := hadj.2.1
  -- the cone over the slice
  obtain ⟨f, hf, hff⟩ := exists_lift_of_cocone (z := x) (ι₀ ≫ c) c rfl hx
  obtain ⟨v, ω, hω₀, hω₁, hωκ, hv⟩ := altSliceOver.exists_contraction_forget x
  let y : cone J ⟶ L.obj := coneDesc (f ▷ Δ[1] ≫ ω) v (by rw [ι₁_comp_assoc, hω₁, comp_const])
  have hyb : coneBase J ≫ y = f := by
    rw [coneBase_coneDesc, ι₀_comp_assoc, hω₀, Category.comp_id]
  have hyp : conePoint J ≫ y = SSet.const v := pushout.inr_desc _ _ _
  have hvx : ∀ Z : SSet.{u}, (SSet.const v : Z ⟶ L.obj) ≫ ι₀ ≫ κ = SSet.const x := fun Z => by
    have := congrArg (ι₀ ≫ ·) (hv Z)
    rwa [ι₀_comp_assoc, comp_const] at this
  have hy : y ≫ ι₀ ≫ κ = coneDesc c x hx := by
    rw [hκ₀]
    refine pushout.hom_ext ?_ ?_
    · refine (pushout.inl_desc_assoc _ _ _ _).trans (Eq.trans ?_ (pushout.inl_desc _ _ _).symm)
      rw [Category.assoc, hωκ, hf]
    · refine (pushout.inr_desc_assoc _ _ _ _).trans (Eq.trans ?_ (pushout.inr_desc _ _ _).symm)
      rw [← hκ₀]
      exact hvx _
  -- over the diagram
  have hJq : Quasicategory J := quasicategory_of_iso ψ.symm
  let J' : SSet.QCat.{u} := ⟨J, hJq⟩
  let pR : pullback r f ⟶ J := pullback.snd _ _
  let tR : pullback r f ⟶ Y.obj := pullback.fst _ _
  have sR : IsPullback tR pR r f := IsPullback.of_hasPullback _ _
  have := ((hq.of_isPullback sq).of_isPullback sR).1
  let R : SSet.QCat.{u} := ⟨pullback r f, quasicategory_of_innerFibration pR⟩
  obtain ⟨F', G', adj', hadj', hF', hG', -⟩ := hadj.exists_of_isPullback (C' := R)
    (D' := timesQCat J' D) sR (isPullback_whiskerRight_fst f D.obj)
  obtain rfl : F' = ObjectProperty.homMk (lift pR (tR ≫ I)) := InducedCategory.hom_ext
    (CartesianMonoidalCategory.hom_ext _ _ (hadj'.1.trans (lift_fst _ _).symm)
      ((congrArg (F'.hom ≫ ·) (whiskerRight_snd f D.obj).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) hF').trans
          ((Category.assoc _ _ _).trans ((congrArg (tR ≫ ·) (lift_snd r I)).trans
            (lift_snd _ _).symm))))))
  have sqR : IsPullback (tR ≫ t) pR q (ι₀ ≫ c) := by
    have := sR.paste_horiz sq
    rwa [show f ≫ ι₀ ≫ κ = ι₀ ≫ c by rw [hκ₀]; exact hff] at this
  have hτ : IsTransportToFibre q (pR ▷ Δ[1] ≫ c) (tR ≫ t) (tR ≫ I) := by
    have := hI.comp_left tR
    rwa [← comp_whiskerRight_assoc, sR.w, comp_whiskerRight_assoc, hf] at this
  obtain ⟨C, j₀, γ, hj₀, hγ, hj⟩ := h.exists_isFamilyColimit_transport hE he sqR hτ
  obtain ⟨Gc, hGc, hGcG⟩ := exists_isEquivalence_cartesianSections (J := J') (R := R) (E := D)
    (τ := ObjectProperty.homMk (tR ≫ I)) ψ hJ hj₀ hγ hj hadj' fun a ha =>
      IsCartesianEdge.of_isPullback sR
        ((congrArg (fun φ : J ⊗ D.obj ⟶ Y.obj => SSet.IsCartesianEdge r (φ.app _ a)) hG').mpr
          (hcart ((f ▷ D.obj).app _ a) ha))
  -- over the vertex
  let ρ : D.obj ⟶ Y.obj := sq.lift (fibre q x).ι (SSet.const v)
    ((fibre_ι_comp q x).trans (hvx _).symm)
  have hρt : ρ ≫ t = (fibre q x).ι := sq.lift_fst _ _ _
  have hρr : ρ ≫ r = SSet.const v := sq.lift_snd _ _ _
  have sP : IsPullback ρ (stdSimplex.isTerminalObj₀.from D.obj) r
      (SSet.const v : Δ[0] ⟶ L.obj) := by
    refine IsPullback.of_right (h₁₂ := t) (h₂₂ := ι₀ ≫ κ) (v₁₃ := q) ?_ ?_ sq
    · rw [hρt, hvx]
      exact isPullback_fibre_const q x
    · rw [hρr, comp_const]
  obtain ⟨F₂, G₂, adj₂, -, hF₂, hG₂, -⟩ := hadj.exists_of_isPullback (C' := D) (D' := D) sP
    (isPullback_lift_const_fst v D.obj)
  have hF₂' : F₂.hom = ρ ≫ I :=
    (Category.comp_id _).symm.trans ((congrArg (F₂.hom ≫ ·) (lift_snd _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) hF₂).trans
        ((Category.assoc _ _ _).trans (congrArg (ρ ≫ ·) (lift_snd r I))))))
  have hG₂e : IsEquivalence G₂.hom := adj₂.isEquivalence_right (by
    have hρI := hI.comp_left ρ
    rw [← comp_whiskerRight_assoc, hρr, hv, hρt] at hρI
    rw [hF₂']
    exact (isEquivalence_of_isIso (𝟙 D.obj)).of_areNaturallyEquivalent
      (FurtherNotions.IsTransportToFibre.areNaturallyEquivalent_of_const hq.1 (f₀ := 𝟙 _)
        (by rwa [Category.id_comp])))
  -- the family over the cone
  have hyE : (coneBase J ▷ D.obj) ≫ y ▷ D.obj = f ▷ D.obj := by rw [← comp_whiskerRight, hyb]
  refine descends_op_coneBase_of_family hq₁ hq' (p := pR) (t := tR ≫ t) (E := D.obj)
    (by rwa [coneBase_coneDesc]) (y ▷ D.obj ≫ g ≫ t) ?_ ?_ (s := x) (pushout.inr_desc _ _ _)
    hG₂e ?_ hGc ?_
  · rw [Category.assoc, Category.assoc, sq.w, reassoc_of% hgr, whiskerRight_fst_assoc, hy]
  · intro a b
    refine (isCartesianEdge_app_iff_of_isPullback hq' sq _).2 (hcart _ ?_)
    exact ⟨(Edge.InvStruct.invStructId b).ofEq rfl⟩
  · have hG₂' : G₂.hom ≫ ρ = lift (SSet.const v) (𝟙 D.obj) ≫ g := hG₂
    have hv' : y.app _ ((conePoint J).app _ (stdSimplex.obj₀Equiv.symm 0)) = v :=
      (congrArg (fun φ : Δ[0] ⟶ L.obj => φ.app _ (stdSimplex.obj₀Equiv.symm 0)) hyp).trans
        (const_app_vertex v _)
    rw [← hρt, reassoc_of% hG₂', lift_whiskerRight_assoc, const_comp, hv']
  · have hG'' : G'.hom ≫ tR = f ▷ D.obj ≫ g := hG'
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ tR ≫ t) hGcG).trans ?_)
    rw [reassoc_of% hyE]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) hG'').trans (Category.assoc _ _ _))

end InfinityCat

end
