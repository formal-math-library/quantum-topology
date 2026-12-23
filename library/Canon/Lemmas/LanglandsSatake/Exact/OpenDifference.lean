import Canon.Lemmas.LanglandsSatake.Exact.ImmersedSupport
import Canon.Lemmas.LanglandsSatake.Exact.SmallPieces

/-!
# Restriction of cohomology to an immersed subvariety

Let `i` be an immersion into a smooth variety `X`, whose image is the part of the support of a
holonomic complex `K` in an open set `W`.  Then the de Rham cohomology of `K` maps to that of
`i^! K`, and the difference is bounded by the cohomology of `K` on small pieces outside `W`.

## Main result

* `LanglandsSatake.exists_triangle_of_isImmersion`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedGeometry TopologicalSpace
open ClassicalLanglands ClassicalLanglands.ProperComparison DerivedCategory

namespace LanglandsSatake

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)

omit [IsAlgClosed k] in
/-- The last complex of a triangle is in degrees at least `m` when the second one is and the first
one is in degrees at least `m + 1`. -/
private theorem isGE_obj₃_of_triangle {X : SmoothVariety k} {T : Triangle (Hol.{w} X)}
    (hT : T ∈ distTriang _) {m : ℤ} (h₁ : T.obj₁.obj.IsGE (m + 1)) (h₂ : T.obj₂.obj.IsGE m) :
    T.obj₃.obj.IsGE m := by
  refine isGE_obj₂ (rot_of_distTriang _
    ((holonomicComplexes X.obj).ι.map_distinguished _ hT)) m h₂ ?_
  have : TStructure.t.IsGE T.obj₁.obj (m + 1) := h₁
  exact TStructure.t.isGE_shift T.obj₁.obj (m + 1) 1 m (by omega)

/-- **Restriction of cohomology to an immersed subvariety.** -/
theorem exists_triangle_of_isImmersion {S X : SmoothVariety k} (i : S ⟶ X)
    [IsImmersion (toSchemeHom i)] (W : X.obj.left.Opens) (hi : Set.range (toSchemeHom i) ⊆ W)
    (K : Hol.{w} X) (hK : ∀ x : point ⟶ X, pointImage x ∈ W →
      pointImage x ∉ Set.range (toSchemeHom i) → IsZero ((P.holPull x).obj K)) (m : ℤ)
    (h : ∀ (Y : SmoothVariety k) (l : Y ⟶ X), IsImmersion (toSchemeHom l) → IsAffine Y.obj.left →
      IrreducibleSpace Y.obj.left → Disjoint (Set.range (toSchemeHom l)) W →
        ∃ V : Y.obj.left.Opens, (V : Set Y.obj.left).Nonempty ∧
          ∀ V' ≤ V, (V' : Set Y.obj.left).Nonempty → IsAffineOpen V' →
            ((P.holPush (toPoint (restrictOpen Y V'))).obj
              ((P.holPull (openInclusion Y V' ≫ l)).obj K)).obj.IsGE (m + 1)) :
    ∃ T ∈ distTriang (Hol.{w} (point (k := k))),
      Nonempty (T.obj₁ ≅ (P.holPush (toPoint X)).obj K) ∧
      Nonempty (T.obj₂ ≅ (P.holPush (toPoint S)).obj ((P.holPull i).obj K)) ∧
      T.obj₃.obj.IsGE m := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  let j := openInclusion X W
  let L := (P.holPush j).obj ((P.holPull j).obj K)
  let η : K ⟶ L := (P.holOpenAdjunction j).unit.app K
  obtain ⟨C, g, δ, hT⟩ := distinguished_cocone_triangle η
  have hL (x : point ⟶ X) (hx : pointImage x ∉ W) : IsZero ((P.holPull x).obj L) :=
    isZero_pull_push_openInclusion P I W _ x hx
  have hη (x : point ⟶ X) (hx : pointImage x ∈ W) : IsIso ((P.holPull x).map η) :=
    isIso_pull_map_unit P W K x hx
  have hC (x : point ⟶ X) (hx : pointImage x ∈ W) : IsZero ((P.holPull x).obj C) :=
    Triangle.isZero₃_of_isIso₁ _ ((P.holPull x).map_distinguished _ hT) (hη x hx)
  have key {Y : SmoothVariety k} (l : Y ⟶ X) {M : Hol.{w} X}
      (hM : ∀ x, IsZero ((P.holPull (x ≫ l)).obj M)) : IsZero ((P.holPull l).obj M) :=
    isZero_of_isZero_pull P fun x => by
      obtain ⟨e⟩ := P.nonempty_holPullComp x l
      exact (hM x).of_iso (e.app M)
  refine ⟨_, (P.holPush (toPoint X)).map_distinguished _ hT, ⟨Iso.refl _⟩, ?_, ?_⟩
  · -- the second term lives on the immersed subvariety
    obtain ⟨e⟩ := nonempty_push_pull_iso_of_isImmersion P I i L fun x hx => by
      by_cases hxW : pointImage x ∈ W
      · have := hη x hxW
        exact (hK x hxW hx).of_iso (asIso ((P.holPull x).map η)).symm
      · exact hL x hxW
    have : IsIso ((P.holPull i).map η) :=
      (Triangle.isZero₃_iff_isIso₁ _ ((P.holPull i).map_distinguished _ hT)).1
        (key i fun x => hC _ (hi ⟨pointImage x, rfl⟩))
    obtain ⟨e'⟩ := I.operations.nonempty_pushComp_eq i (toPoint X) (eq_toPoint (i ≫ toPoint X))
    exact ⟨(P.holPush (toPoint X)).mapIso e.symm ≪≫ e'.app _ ≪≫
      (P.holPush (toPoint S)).mapIso (asIso ((P.holPull i).map η)).symm⟩
  · refine isGE_push_point_of_pieces P C m fun Y l hl hYa hYi => ?_
    have key' {V : Y.obj.left.Opens} {M : Hol.{w} X}
        (hM : ∀ x, IsZero ((P.holPull (x ≫ openInclusion Y V ≫ l)).obj M)) :
        IsZero ((P.holPush (toPoint (restrictOpen Y V))).obj
          ((P.holPull (openInclusion Y V ≫ l)).obj M)) :=
      (P.holPush _).map_isZero (key _ hM)
    by_cases hY : ((toSchemeHom l ⁻¹ᵁ W : Y.obj.left.Opens) : Set Y.obj.left).Nonempty
    · exact ⟨_, hY, fun V hV _ _ => isGE_obj_of_isZero
        (key' fun x => hC _ (hV (pointImage x).2)) _⟩
    · have hdis : Disjoint (Set.range (toSchemeHom l)) W := by
        rw [Set.disjoint_left]
        rintro _ ⟨y, rfl⟩ hy
        exact hY ⟨y, hy⟩
      obtain ⟨V, hVne, hV⟩ := h Y l hl hYa hYi hdis
      refine ⟨V, hVne, fun V' hV' hne ha => ?_⟩
      have h₁ := (P.holPull (openInclusion Y V' ≫ l)).map_distinguished _ hT
      have h₂ := (P.holPush (toPoint (restrictOpen Y V'))).map_distinguished _ h₁
      have h₃ := key' (V := V') (M := L) fun x => hL _ fun hx => hY ⟨_, hx⟩
      exact isGE_obj₃_of_triangle h₂ (hV V' hV' hne ha) (isGE_obj_of_isZero h₃ _)

end LanglandsSatake

end
