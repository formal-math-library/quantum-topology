import Canon.Lemmas.LanglandsSatake.Fibre.DegreeBounds
import Canon.Lemmas.LanglandsSatake.Fibre.LowestTruncation

/-!
# The lowest cohomology of a family restricts to the fibres

Let `i : T₀ ⟶ T` be a fibre of a family and `M` a holonomic complex on `T` in degrees at least
`n`. Suppose that over the opens of a finite cover `M` is zero or the direct image from a product
`T₁` of an inverse image from `V`, the fibre of `T₁` being `V`. Then `i^!` of the lowest truncation
of `M` is in the single degree `n + c`, `c` the dimension of the base, and is the lowest
truncation of `i^! M`.

## Main results

* `LanglandsSatake.exists_lowestTruncation_triangle`
* `LanglandsSatake.bounds_pull_of_chart`: the fibre over one chart.
* `LanglandsSatake.bounds_pull_lowestTruncation`: the fibre of the truncations.
* `LanglandsSatake.isIso_truncLE_map_pull`: the comparison.
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory

noncomputable section

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)

omit [IsAlgClosed k] in
/-- Holonomic complexes in degrees at least `n` have holonomic truncations at `n`. -/
theorem exists_lowestTruncation_triangle {X : SmoothVariety k} (M : Hol.{w} X) (n : ℤ)
    (hn : M.obj.IsGE n) :
    ∃ (hL : holonomicComplexes X.obj ((TStructure.t.truncLE n).obj M.obj)) (G : Hol.{w} X)
      (b : M ⟶ G) (c : G ⟶ (⟨_, hL⟩ : Hol.{w} X)⟦(1 : ℤ)⟧),
      Triangle.mk (ObjectProperty.homMk ((TStructure.t.truncLEι n).app M.obj) :
        (⟨_, hL⟩ : Hol.{w} X) ⟶ M) b c ∈ distTriang _ ∧ G.obj.IsGE (n + 1) := by
  obtain ⟨⟨-, u, hu⟩, hM⟩ := M.property
  let T := (TStructure.t.triangleLEGT n).obj M.obj
  have hT : T ∈ distTriang (DerivedCategory _) := lowestTriangle_mem
  have : TStructure.t.IsGE M.obj n := hn
  have h₁ : T.obj₁.IsLE n :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLE n).obj M.obj) n)
  have h₁' : T.obj₁.IsGE n :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncLE n).obj M.obj) n)
  have h₃ : T.obj₃.IsGE (n + 1) :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGT n).obj M.obj) (n + 1))
  have hmem := fun i => homology_truncLE_mem (S := IsHolonomicDModule)
    (fun Z hZ => isHolonomicDModule_of_isZero X hZ) hn hM i
  have h₃' : T.obj₃.IsLE (max u n) := (isLE_iff _ _).2 fun i hi =>
    (HomologySequence.exact₃ T hT i (i + 1) rfl).isZero_of_both_zeros
      ((isZero_of_isLE M.obj u i (by omega)).eq_of_src _ _)
      ((isZero_of_isLE T.obj₁ n (i + 1) (by omega)).eq_of_tgt _ _)
  let L : Hol.{w} X := ⟨T.obj₁, ⟨⟨n, h₁'⟩, ⟨n, h₁⟩⟩, fun i => (hmem i).1⟩
  let G : Hol.{w} X := ⟨T.obj₃, ⟨⟨n + 1, h₃⟩, ⟨max u n, h₃'⟩⟩, fun i => (hmem i).2⟩
  refine ⟨L.property, G, ObjectProperty.homMk T.mor₂,
    ObjectProperty.homMk (T.mor₃ ≫ ((holonomicComplexes X.obj).ι.commShiftIso (1 : ℤ)).inv.app L),
    ?_, h₃⟩
  refine isomorphic_distinguished _ hT _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
  show ((T.mor₃ ≫ ((holonomicComplexes X.obj).ι.commShiftIso (1 : ℤ)).inv.app L) ≫
    ((holonomicComplexes X.obj).ι.commShiftIso (1 : ℤ)).hom.app L) ≫
      (𝟙 T.obj₁)⟦(1 : ℤ)⟧' = 𝟙 T.obj₃ ≫ T.mor₃
  simp only [Category.assoc, Category.id_comp, Iso.inv_hom_id_app]
  exact (congrArg (_ ≫ ·) ((Category.id_comp _).trans
    ((shiftFunctor _ (1 : ℤ)).map_id _))).trans (Category.comp_id _)

section Chart

variable {T T₁ V T₀ V₀ : SmoothVariety k} (j : T₁ ⟶ T) [IsClosedImmersion (toSchemeHom j)]
  (q : T₁ ⟶ V) {c : ℕ} [SmoothOfRelativeDimension c q.hom.left] (i : T₀ ⟶ T) (i₁ : V₀ ⟶ T₁)
  (j₀ : V₀ ⟶ T₀) [IsClosedImmersion (toSchemeHom j₀)]
  (hsq : IsPullback (toSchemeHom i₁) (toSchemeHom j₀) (toSchemeHom j) (toSchemeHom i))
  [SmoothOfRelativeDimension 0 (i₁ ≫ q).hom.left]
  (Δ : Triangle (Hol.{w} T)) (hΔ : Δ ∈ distTriang _) (n : ℤ)
  (h₁ : Δ.obj₁.obj.IsLE n) (h₃ : Δ.obj₃.obj.IsGE (n + 1))
  (Z : Hol.{w} V) (e : Δ.obj₂ ≅ (P.holPush j).obj ((P.holPull q).obj Z))
  (hZ : Z.obj.IsGE (n + c))

include I hsq hΔ h₁ h₃ e hZ in
/-- **The fibre over one chart.** If the middle term of a truncation triangle at `n` is the direct
image of an inverse image from `V`, the fibres of the outer terms are in degree `n + c` and in
degrees above it. -/
theorem bounds_pull_of_chart :
    ((P.holPull i).obj Δ.obj₁).obj.IsLE (n + c) ∧ ((P.holPull i).obj Δ.obj₁).obj.IsGE (n + c) ∧
      ((P.holPull i).obj Δ.obj₃).obj.IsGE (n + c + 1) := by
  obtain ⟨hLZ, G, b, d, hd, hG⟩ := exists_lowestTruncation_triangle Z (n + c) hZ
  let L : Hol.{w} V := ⟨_, hLZ⟩
  let a : L ⟶ Z := ObjectProperty.homMk ((TStructure.t.truncLEι (n + (c : ℤ))).app Z.obj)
  have hL : L.obj.IsLE (n + c) :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLE (n + (c : ℤ))).obj Z.obj) (n + c))
  have hL' : L.obj.IsGE (n + c) :=
    haveI : TStructure.t.IsGE Z.obj (n + (c : ℤ)) := hZ
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncLE (n + (c : ℤ))).obj Z.obj) (n + c))
  let F := P.holPull q ⋙ P.holPush j
  let Δ' := F.mapTriangle.obj (Triangle.mk a b d)
  have hΔ' : Δ' ∈ distTriang _ := F.map_distinguished _ hd
  have k₁ : Δ'.obj₁.obj.IsLE (n + c + -(c : ℤ) + 0) := isLE_holPush_of_closedImmersion P j _ _
    (isLE_holPull_of_smooth P q c L _ hL)
  have k₃ : Δ'.obj₃.obj.IsGE (n + c + 1 + -(c : ℤ) + 0) := isGE_holPush_of_closedImmersion P j _ _
    (isGE_holPull_of_smooth P q c G _ hG)
  rw [show n + c + -(c : ℤ) + 0 = n by omega] at k₁
  rw [show n + c + 1 + -(c : ℤ) + 0 = n + 1 by omega] at k₃
  let ι := (holonomicComplexes T.obj).ι
  obtain ⟨φ, -⟩ := Triangulated.TStructure.triangle_iso_exists TStructure.t
    (ι.map_distinguished _ hΔ) (ι.map_distinguished _ hΔ') (ι.mapIso e) n (n + 1) h₁ h₃ k₁ k₃
  let e₁ : Δ.obj₁ ≅ Δ'.obj₁ := ι.preimageIso (Triangle.π₁.mapIso φ)
  let e₃ : Δ.obj₃ ≅ Δ'.obj₃ := ι.preimageIso (Triangle.π₃.mapIso φ)
  obtain ⟨bc⟩ := I.operations.baseChange i₁ j₀ j i hsq
  obtain ⟨cp⟩ := I.operations.pullComp i₁ q
  have key : ∀ (A : Hol.{w} V), Nonempty ((P.holPull i).obj (F.obj A) ≅
      (P.holPush j₀).obj ((P.holPull (i₁ ≫ q)).obj A)) := fun A =>
    ⟨bc.app ((P.holPull q).obj A) ≪≫ (P.holPush j₀).mapIso (cp.app A)⟩
  obtain ⟨f₁⟩ := key L
  obtain ⟨f₃⟩ := key G
  have m₁ := isLE_holPush_of_closedImmersion P j₀ _ _ (isLE_holPull_of_smooth P (i₁ ≫ q) 0 L _ hL)
  have m₁' := isGE_holPush_of_closedImmersion P j₀ _ _ (isGE_holPull_of_smooth P (i₁ ≫ q) 0 L _ hL')
  have m₃ := isGE_holPush_of_closedImmersion P j₀ _ _ (isGE_holPull_of_smooth P (i₁ ≫ q) 0 G _ hG)
  simp only [Nat.cast_zero, neg_zero, add_zero] at m₁ m₁' m₃
  let g₁ := (holonomicComplexes T₀.obj).ι.mapIso ((P.holPull i).mapIso e₁ ≪≫ f₁)
  let g₃ := (holonomicComplexes T₀.obj).ι.mapIso ((P.holPull i).mapIso e₃ ≪≫ f₃)
  exact ⟨@Triangulated.TStructure.isLE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ g₁.symm _ m₁,
    @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ g₁.symm _ m₁',
    @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ g₃.symm _ m₃⟩

end Chart

/-- The opens of a fibre lying over the members of a cover. -/
abbrev fibreOpen {T T₀ : SmoothVariety k} (i : T₀ ⟶ T) (W : T.obj.left.Opens) :
    T₀.obj.left.Opens :=
  toSchemeHom i ⁻¹ᵁ W

variable {T T₀ : SmoothVariety k} (i : T₀ ⟶ T) {c : ℕ} {M : Hol.{w} T} {n : ℤ}
  {κ : Type*} (W : κ → T.obj.left.Opens) (hW : ∀ p, ∃ x, p ∈ W x)
  (hloc : ∀ x, IsZero ((P.holPull (openInclusion T (W x))).obj M) ∨
    ∃ (T₁ V V₀ : SmoothVariety k) (j : T₁ ⟶ restrictOpen T (W x)) (q : T₁ ⟶ V) (i₁ : V₀ ⟶ T₁)
      (j₀ : V₀ ⟶ restrictOpen T₀ (fibreOpen i (W x))) (Z : Hol.{w} V),
      IsClosedImmersion (toSchemeHom j) ∧ IsClosedImmersion (toSchemeHom j₀) ∧
      SmoothOfRelativeDimension c q.hom.left ∧ SmoothOfRelativeDimension 0 (i₁ ≫ q).hom.left ∧
      IsPullback (toSchemeHom i₁) (toSchemeHom j₀) (toSchemeHom j)
        (toSchemeHom (restrictHom i (W x) _ le_rfl)) ∧
      Z.obj.IsGE (n + c) ∧
      Nonempty ((P.holPull (openInclusion T (W x))).obj M ≅
        (P.holPush j).obj ((P.holPull q).obj Z)))
  {L G : Hol.{w} T} {a : L ⟶ M} {b : M ⟶ G} {d : G ⟶ L⟦(1 : ℤ)⟧}
  (hd : Triangle.mk a b d ∈ distTriang _) (hL : L.obj.IsLE n) 
  (hG : G.obj.IsGE (n + 1))

include I hW hloc hd hL hG in
/-- **The fibre of the lowest truncation.** It is in the single degree `n + c`, and the fibre of
the rest is above it. -/
theorem bounds_pull_lowestTruncation :
    ((P.holPull i).obj L).obj.IsLE (n + c) ∧ ((P.holPull i).obj L).obj.IsGE (n + c) ∧
      ((P.holPull i).obj G).obj.IsGE (n + c + 1) := by
  have key : ∀ x,
      ((P.holPull (openInclusion T₀ (fibreOpen i (W x)))).obj ((P.holPull i).obj L)).obj.IsLE (n + c) ∧
      ((P.holPull (openInclusion T₀ (fibreOpen i (W x)))).obj ((P.holPull i).obj L)).obj.IsGE (n + c) ∧
      ((P.holPull (openInclusion T₀ (fibreOpen i (W x)))).obj
        ((P.holPull i).obj G)).obj.IsGE (n + c + 1) := fun x => by
    let w := openInclusion T (W x)
    have : SmoothOfRelativeDimension 0 w.hom.left :=
      inferInstanceAs (SmoothOfRelativeDimension 0 (W x).ι)
    let Δ := (P.holPull w).mapTriangle.obj (Triangle.mk a b d)
    have hΔ : Δ ∈ distTriang _ := (P.holPull w).map_distinguished _ hd
    have h₁ := isLE_holPull_of_smooth P w 0 L n hL
    have h₃ := isGE_holPull_of_smooth P w 0 G (n + 1) hG
    simp only [Nat.cast_zero, neg_zero, add_zero] at h₁ h₃
    let r := restrictHom i (W x) _ le_rfl
    obtain ⟨c₁⟩ := I.operations.pullComp r w
    obtain ⟨c₂⟩ := I.operations.pullComp (openInclusion T₀ (fibreOpen i (W x))) i
    let s := c₂ ≪≫ eqToIso (congrArg P.holPull (restrictHom_comp i (W x) _ le_rfl).symm) ≪≫ c₁.symm
    let ι₀ := (holonomicComplexes (restrictOpen T₀ (fibreOpen i (W x))).obj).ι
    suffices h : ((P.holPull r).obj Δ.obj₁).obj.IsLE (n + c) ∧
        ((P.holPull r).obj Δ.obj₁).obj.IsGE (n + c) ∧
        ((P.holPull r).obj Δ.obj₃).obj.IsGE (n + c + 1) by
      exact ⟨@Triangulated.TStructure.isLE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
          (ι₀.mapIso (s.app L)).symm _ h.1,
        @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
          (ι₀.mapIso (s.app L)).symm _ h.2.1,
        @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
          (ι₀.mapIso (s.app G)).symm _ h.2.2⟩
    rcases hloc x with hz | ⟨T₁, V, V₀, j, q, i₁, j₀, Z, hj, hj₀, hq, hq₀, hsq, hZ, ⟨e⟩⟩
    · let ι := (holonomicComplexes (restrictOpen T (W x)).obj).ι
      let Δz := ι.mapTriangle.obj Δ
      have hΔz : Δz ∈ distTriang _ := ι.map_distinguished _ hΔ
      have hz₂ : IsZero Δz.obj₂ := ι.map_isZero hz
      have hz₁ : IsZero Δz.obj₁ := by
        obtain ⟨φ, -⟩ := Triangulated.TStructure.triangle_iso_exists TStructure.t hΔz
          (contractible_distinguished₁ Δz.obj₂) (Iso.refl _) n (n + 1) h₁ h₃
          (TStructure.t.isLE_of_isZero (isZero_zero _) n)
          (TStructure.t.isGE_of_isZero hz₂ (n + 1))
        exact (isZero_zero _).of_iso (Triangle.π₁.mapIso φ)
      have hz₃ : IsZero Δz.obj₃ := (Triangle.isZero₃_iff_isIso₁ _ hΔz).2 ⟨0,
        hz₁.eq_of_src _ _, hz₂.eq_of_src _ _⟩
      have a₁ := (holonomicComplexes _).ι.map_isZero
        ((P.holPull r).map_isZero (IsZero.of_full_of_faithful_of_isZero ι _ hz₁))
      have a₃ := (holonomicComplexes _).ι.map_isZero
        ((P.holPull r).map_isZero (IsZero.of_full_of_faithful_of_isZero ι _ hz₃))
      exact ⟨TStructure.t.isLE_of_isZero a₁ _, TStructure.t.isGE_of_isZero a₁ _,
        TStructure.t.isGE_of_isZero a₃ _⟩
    · exact bounds_pull_of_chart P I j q r i₁ j₀ hsq Δ hΔ n h₁ h₃ Z e hZ
  have hcov : ∀ p, ∃ x, p ∈ fibreOpen i (W x) := fun p => hW (toSchemeHom i p)
  exact ⟨isLE_of_cover P I _ hcov _ _ fun x => (key x).1,
    isGE_of_cover P I _ hcov _ _ fun x => (key x).2.1,
    isGE_of_cover P I _ hcov _ _ fun x => (key x).2.2⟩

include I hW hloc hd hL hG in
/-- **The fibre of the lowest truncation is the lowest truncation of the fibre.** -/
theorem isIso_truncLE_map_pull :
    IsIso ((TStructure.t.truncLE (n + c)).map ((P.holPull i).map a).hom) :=
  TStructure.t.isIso₁_truncLE_map_of_isGE _
    ((holonomicComplexes T₀.obj).ι.map_distinguished _ ((P.holPull i).map_distinguished _ hd))
    (n + c) (n + c + 1) rfl
    (bounds_pull_lowestTruncation P I i W hW hloc hd hL hG).2.2

end LanglandsSatake

end
