import Canon.InfinityCat.ClassifyingDiagram
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Other.Proofs.HigherCategory.Quasicategory.Basic

/-!
# Cores, equivalences, cocones and colimits of quasicategories

The edges of a quasicategory with one inverse on both sides are the edges with a left and a right
inverse, so the core, and the equivalences between quasicategories, are the same for the two.  The
simplicial set of cocones under a diagram is isomorphic to the alternative slice.  In a
quasicategory a cocone from which the boundaries of simplices of cocones can be filled is one with
contractible mapping spaces to all cocones.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace Published3.Links.Quasicategory

variable {K X Y : SSet.{u}}

/-! ### Invertible edges -/

/-- In a quasicategory an edge has an inverse on both sides exactly when it has a left inverse and
a right inverse. -/
theorem isEquivalenceEdge_iff [Quasicategory X] {x y : X _⦋0⦌} (e : Edge x y) :
    IsEquivalenceEdge_o e ↔ InfinityCat.IsInvertibleEdge e := by
  constructor
  · rintro ⟨I⟩
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  · rintro ⟨g, l, ⟨s⟩, ⟨t⟩⟩
    obtain ⟨I⟩ := isInvertibleEdge_of_left_right e s t
    exact ⟨I.ofEq rfl⟩

/-- The two cores of a quasicategory are the same simplicial subset. -/
theorem core_eq [Quasicategory X] : SSet.core X = InfinityCat.core X := by
  ext a s
  exact forall_congr' fun f ↦ isEquivalenceEdge_iff _

/-! ### Equivalences -/

/-- The edge traced by a vertex under a homotopy is the component of the homotopy there. -/
theorem track_edge {f g : X ⟶ Y} (H : Homotopy f g) (x : X _⦋0⦌) :
    (H.track x).edge = yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H.h) := by
  rw [SSet.yonedaEquiv_comp]
  refine congrArg (H.h.app _) (Prod.ext ?_ ?_)
  · show X.σ 0 x = X.map _ x
    refine congrArg (fun t ↦ X.map t x) (Quiver.Hom.unop_inj ?_)
    exact SimplexCategory.isTerminalZero.hom_ext _ _
  · show stdSimplex.objMk₁ 1 = yonedaEquiv (𝟙 Δ[1])
    ext k
    fin_cases k <;> rfl

/-- A homotopy between maps to a quasicategory is invertible exactly when it is an invertible
natural transformation. -/
theorem isInvertible_iff [Quasicategory Y] {f g : X ⟶ Y} (H : Homotopy f g) :
    H.IsInvertible ↔ InfinityCat.IsInvertibleTransformation H.h :=
  forall_congr' fun x ↦ (isEquivalenceEdge_iff _).trans
    ⟨InfinityCat.isInvertibleEdge_of_edge_eq (track_edge H x),
      InfinityCat.isInvertibleEdge_of_edge_eq (track_edge H x).symm⟩

/-- Two maps to a quasicategory are joined by an invertible homotopy exactly when they are
naturally equivalent. -/
theorem exists_isInvertible_iff [Quasicategory Y] {f g : X ⟶ Y} :
    (∃ H : Homotopy f g, H.IsInvertible) ↔ InfinityCat.AreNaturallyEquivalent f g := by
  constructor
  · rintro ⟨H, hH⟩
    exact ⟨H.h, H.h₀, H.h₁, (isInvertible_iff H).1 hH⟩
  · rintro ⟨h, h₀, h₁, hh⟩
    exact ⟨{ h := h, h₀ := h₀, h₁ := h₁, rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim },
      (isInvertible_iff _).2 hh⟩

/-- A map between quasicategories is an equivalence in the one sense exactly when it is one in the
other. -/
theorem isCategoricalEquivalence_iff [hX : Quasicategory X] [hY : Quasicategory Y] (F : X ⟶ Y) :
    IsCategoricalEquivalence_o F ↔ InfinityCat.IsEquivalence F := by
  simp only [IsCategoricalEquivalence_o, InfinityCat.IsEquivalence, hX, hY, true_and,
    exists_isInvertible_iff]

/-! ### Cocones -/

/-- A simplex of the simplicial set of cocones under `F`, as a simplex of the alternative slice:
the map from the cylinder, and the map classifying the apex. -/
noncomputable def coconeSimplexEquiv (F : K ⟶ X) (m : SimplexCategoryᵒᵖ) :
    CoconeSimplex F m ≃ (InfinityCat.altSlice F).obj m where
  toFun s := ⟨⟨s.hom, yonedaEquiv.symm s.apex⟩, s.hom_zero, s.hom_one⟩
  invFun t := ⟨yonedaEquiv t.1.2, t.1.1, t.2.1, by rw [Equiv.symm_apply_apply]; exact t.2.2⟩
  left_inv s := CoconeSimplex.ext (Equiv.apply_symm_apply _ _) rfl
  right_inv t := Subtype.ext (Prod.ext rfl (Equiv.symm_apply_apply _ _))

/-- The simplicial set of cocones under a diagram is isomorphic to the alternative slice. -/
noncomputable def coconeSpaceIso (F : K ⟶ X) : coconeSpace_o F ≅ InfinityCat.altSlice F :=
  NatIso.ofComponents (fun m ↦ (coconeSimplexEquiv F m).toIso) fun {m m'} a ↦ by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    exact InfinityCat.altSlice.obj_ext rfl
      (SSet.yonedaEquiv_symm_naturality_left a.unop (CoconeSimplex.apex s)).symm

/-- The isomorphism from the simplicial set of cocones to the alternative slice takes the cone
point to the projection of the slice. -/
theorem coconeSpaceIso_hom_forget (F : K ⟶ X) :
    (coconeSpaceIso F).hom ≫ InfinityCat.altSlice.forget F = coconeSpace_o.apex F :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    Equiv.apply_symm_apply yonedaEquiv s.apex)

/-! ### Colimits -/

/-- A vertex is initial, in that boundaries starting there can be filled, exactly when it is
strongly initial. -/
theorem isInitialVertex_iff (x : X _⦋0⦌) :
    IsInitialVertex_o x ↔ InfinityCat.IsStronglyInitial x :=
  Iff.rfl

/-- The simplicial sets of cocones under a diagram are isomorphic: both are isomorphic to the
alternative slice. -/
noncomputable def coconeSpaceEquiv (F : K ⟶ X) : coconeSpace F ≅ coconeSpace_o F :=
  asIso (coconeSpaceToAltSlice F) ≪≫ (coconeSpaceIso F).symm

/-- The isomorphism of the simplicial sets of cocones keeps the apex. -/
theorem apex_coconeSpaceEquiv (F : K ⟶ X) (c : (coconeSpace F) _⦋0⦌) :
    (coconeSpace_o.apex F).app _ ((coconeSpaceEquiv F).hom.app _ c) = coconeApex c := by
  have h : (coconeSpaceEquiv F).hom ≫ coconeSpace_o.apex F = Limits.pullback.snd _ _ := by
    rw [← coconeSpaceIso_hom_forget, ← coconeSpaceToAltSlice_comp_proj]
    simp [coconeSpaceEquiv]
  exact congrArg (fun φ : coconeSpace F ⟶ X ↦ φ.app _ c) h

/-- In any simplicial set a cocone, as a vertex of the simplicial set of cocones, is initial
exactly when its legs and its apex are a colimit cocone. -/
theorem isColimitCocone_iff_coconeCylinder {F : K ⟶ X} (c : (coconeSpace F) _⦋0⦌) :
    IsColimitCocone_o ((coconeSpaceEquiv F).hom.app _ c) ↔
      InfinityCat.IsColimitCocone (coconeCylinder c) (coconeApex c) := by
  rw [InfinityCat.isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ (ι₀_coconeCylinder c)
    (ι₁_coconeCylinder c), ← coconeSpaceToAltSlice_app_zero,
    InfinityCat.isStronglyInitial_app_iff_of_isIso]
  exact (isInitialVertex_iff _).trans (InfinityCat.isStronglyInitial_app_iff_of_isIso _ _)

/-- In a quasicategory a cocone is a colimit cocone, in that boundaries of simplices of cocones
starting there can be filled, exactly when it has contractible mapping spaces to every cocone. -/
theorem isColimitCocone_iff [Quasicategory X] {F : K ⟶ X} (c : (coconeSpace F) _⦋0⦌) :
    IsColimitCocone_o ((coconeSpaceEquiv F).hom.app _ c) ↔ SSet.IsColimitCocone c :=
  (isColimitCocone_iff_coconeCylinder c).trans
    ⟨fun hc ↦ hc.sset, InfinityCat.isColimitCocone_of_sset⟩

end Published3.Links.Quasicategory
