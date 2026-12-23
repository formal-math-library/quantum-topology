import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceFibration
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceInitial
import Canon.Lemmas.InfinityCat.AltSliceOpposite

/-!
# The slice under a point as the simplicial set of arrows out of it

The slice `C^{s/}` under a vertex `s` and the fibre over `s` of the source map on arrows of `C`
are the same simplicial set; an arrow corresponds to the object of the slice given by its edge.

## Main results

* `InfinityCat.LeftLocalization.isIso_altSliceOfSlice`: the comparison is an isomorphism.
* `InfinityCat.LeftLocalization.isStronglyInitial_edgeVertex`: initiality in sets of arrows
  passes to the slice.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

variable {S : SSet.{u}} (s : S _⦋0⦌)

/-- The comparison from arrows out of a point to the slice under it. -/
def altSliceOfSlice : slice s ⟶ altSlice (SSet.const s : Δ[0] ⟶ S) :=
  altSlice.lift (toCylinder _ ≫ sliceEval s) (sliceEnd s)
    (by rw [reassoc_of% (ι_toCylinder (slice s)).1, endIncl_zero_sliceEval, SSet.comp_const,
      SSet.comp_const])
    (by rw [reassoc_of% (ι_toCylinder (slice s)).2, endIncl_one_sliceEval])

/-- Passing to a family along a map commutes with the change of shape. -/
theorem whiskerRight_toCylinder {Z Z' : SSet.{u}} (t : Z ⟶ Z') :
    ((Δ[0] ◁ t) ▷ Δ[1]) ≫ toCylinder Z' = toCylinder Z ≫ (Δ[1] ◁ t) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [toCylinder]

/-- The change of shape is inverted by the other one. -/
theorem toCylinder_ofCylinder (Z : SSet.{u}) : toCylinder Z ≫ ofCylinder Z = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) ?_ <;> simp [toCylinder, ofCylinder]

/-- **Arrows out of a point form the slice under it.** -/
theorem isIso_altSliceOfSlice : IsIso (altSliceOfSlice s) := by
  let p : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  obtain ⟨G, v, h₀, h₁, hid⟩ := altSlice.exists_lift_eq (𝟙 (altSlice p))
  have hG₀ : endIncl 0 (altSlice p) ≫ ofCylinder _ ≫ G = SSet.const s := by
    rw [reassoc_of% (endIncl_ofCylinder (altSlice p)).1, h₀, lift_fst_assoc, SSet.comp_const]
  let f : altSlice p ⟶ slice s := sliceLift (ofCylinder _ ≫ G) hG₀
  have hf : (Δ[1] ◁ f) ≫ sliceEval s = ofCylinder _ ≫ G := whiskerLeft_sliceLift_sliceEval _ _
  have hfe : f ≫ sliceEnd s = v := by
    rw [← endIncl_one_sliceEval, ← Category.assoc,
      show f ≫ endIncl 1 (slice s) = endIncl 1 (altSlice p) ≫ (Δ[1] ◁ f) from by simp [endIncl],
      Category.assoc, hf, reassoc_of% (endIncl_ofCylinder (altSlice p)).2, h₁, lift_snd_assoc,
      Category.id_comp]
  refine ⟨f, ?_, ?_⟩
  · refine slice_hom_ext ?_
    have e : altSliceOfSlice s ≫ altSlice.lift G v h₀ h₁ = altSliceOfSlice s := by
      rw [hid]
      exact Category.comp_id _
    rw [altSlice.comp_lift] at e
    obtain ⟨eG, -⟩ := altSlice.eq_of_lift_eq e
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, hf, reassoc_of% (whiskerLeft_ofCylinder (altSliceOfSlice s)), eG, reassoc_of% (ofCylinder_toCylinder (slice s))]
  · rw [altSliceOfSlice, altSlice.comp_lift, ← hid]
    congr 1
    rw [reassoc_of% (whiskerRight_toCylinder f), hf, ← Category.assoc, toCylinder_ofCylinder,
      Category.id_comp]

variable {s}

/-- The object of the slice of an arrow is that of its edge. -/
theorem altSliceOfSlice_app (c : (slice s) _⦋0⦌) :
    (altSliceOfSlice s).app _ c = altSlice.edgeVertex s (sliceEdge c) := by
  refine altSlice.obj_ext ?_ ?_
  · ext ⟨⟨m⟩⟩ ⟨⟨-, z⟩, t⟩
    obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
    change (sliceEval s).app _ (cyl (SSet.stdSimplex.objEquiv.symm θ)
        ((SSet.yonedaEquiv.symm c).app _ z)) =
      (SSet.yonedaEquiv.symm (sliceEdge c).edge).app _ (SSet.stdSimplex.objEquiv.symm θ)
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
    refine Eq.trans (congrArg ((sliceEval s).app _) (Prod.ext ?_ ?_))
      (NatTrans.naturality_apply (sliceEval s) θ.op (cyl arrow ((slice s).σ 0 c)))
    · exact SSet.stdSimplex.ext _ _ fun _ ↦ rfl
    · rw [SSet.yonedaEquiv_symm_zero]
      change (slice s).map _ c = (slice s).map _ ((slice s).map _ c)
      rw [← Functor.map_comp_apply]
      exact congrArg (fun f ↦ (slice s).map f c) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
  · change SSet.yonedaEquiv.symm c ≫ sliceEnd s = SSet.const ((sliceEnd s).app _ c)
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]

/-- The object of the slice of an edge depends only on the edge as a simplex. -/
theorem edgeVertex_congr {y y' : S _⦋0⦌} (e : SSet.Edge s y) (e' : SSet.Edge s y')
    (h : e.edge = e'.edge) : altSlice.edgeVertex s e = altSlice.edgeVertex s e' := by
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg (S.δ 0) h).trans e'.tgt_eq)
  rw [SSet.Edge.ext h]

/-- An isomorphism carries initial objects of full subcomplexes to initial objects. -/
theorem isStronglyInitial_fullSubcomplex_app {X Y : SSet.{u}} (φ : X ⟶ Y) [IsIso φ]
    {P : Set (X _⦋0⦌)} {Q : Set (Y _⦋0⦌)} (hPQ : ∀ a, φ.app _ a ∈ Q ↔ a ∈ P) {c : X _⦋0⦌}
    (hc : c ∈ P)
    (h : IsStronglyInitial (X := (fullSubcomplex X P : SSet.{u}))
      ⟨c, (vertex_mem_fullSubcomplex_iff _).2 hc⟩) :
    IsStronglyInitial (X := (fullSubcomplex Y Q : SSet.{u}))
      ⟨φ.app _ c, (vertex_mem_fullSubcomplex_iff _).2 ((hPQ c).2 hc)⟩ := by
  intro n σ hσ
  have hφ : ∀ a, φ.app _ ((inv φ).app _ a) = a := fun a =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id φ) (op ⦋0⦌)) a
  let σ₀ := σ ≫ (fullSubcomplex Y Q).ι ≫ inv φ
  have hσ₀ : ∀ y, σ₀.app _ y ∈ P := fun y => (hPQ _).1
    (Set.mem_of_eq_of_mem (hφ _) ((vertex_mem_fullSubcomplex_iff _).1 (σ.app _ y).2))
  obtain ⟨l, hl⟩ := h n (SSet.Subcomplex.lift σ₀ (range_le_fullSubcomplex _ hσ₀)) (by
    refine Subtype.ext ?_
    show (inv φ).app (op ⦋0⦌) (σ.app (op ⦋0⦌) (boundaryVertex n 0)).1 = c
    rw [hσ]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id φ) (op ⦋0⦌)) c)
  refine ⟨SSet.Subcomplex.lift (l ≫ (fullSubcomplex X P).ι ≫ φ) (range_le_fullSubcomplex _
    fun y => (hPQ _).2 ((vertex_mem_fullSubcomplex_iff _).1 (l.app _ y).2)), ?_⟩
  rw [← cancel_mono (fullSubcomplex Y Q).ι, Category.assoc, SSet.Subcomplex.lift_ι,
    reassoc_of% hl, SSet.Subcomplex.lift_ι_assoc]
  simp [σ₀]

/-- **Initial arrows give initial objects of the slice.** -/
theorem isStronglyInitial_edgeVertex {P : Set ((slice s) _⦋0⦌)}
    {Q : Set ((altSlice (SSet.const s : Δ[0] ⟶ S)) _⦋0⦌)}
    (hPQ : ∀ a, (altSliceOfSlice s).app _ a ∈ Q ↔ a ∈ P) {c : (slice s) _⦋0⦌} (hc : c ∈ P)
    (h : IsStronglyInitial (X := (fullSubcomplex (slice s) P : SSet.{u}))
      ⟨c, (vertex_mem_fullSubcomplex_iff _).2 hc⟩)
    {y : S _⦋0⦌} (e : SSet.Edge s y) (hce : (sliceEdge c).edge = e.edge) :
    ∃ he : altSlice.edgeVertex s e ∈ Q,
      IsStronglyInitial (X := (fullSubcomplex _ Q : SSet.{u}))
        ⟨altSlice.edgeVertex s e, (vertex_mem_fullSubcomplex_iff _).2 he⟩ := by
  have := isIso_altSliceOfSlice s
  have key : ∀ v, (altSliceOfSlice s).app _ c = v → ∃ he : v ∈ Q,
      IsStronglyInitial (X := (fullSubcomplex _ Q : SSet.{u}))
        ⟨v, (vertex_mem_fullSubcomplex_iff _).2 he⟩ := by
    rintro _ rfl
    exact ⟨(hPQ c).2 hc, isStronglyInitial_fullSubcomplex_app _ hPQ hc h⟩
  exact key _ ((altSliceOfSlice_app c).trans (edgeVertex_congr _ _ hce))

end InfinityCat.LeftLocalization

end
