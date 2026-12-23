import Canon.Lemmas.LanglandsSatake.Exact.CostalkBound
import Canon.Lemmas.LanglandsSatake.HolonomicOperations

/-!
# Lower bounds of de Rham cohomology on small pieces

Let a holonomic complex have de Rham cohomology in degrees at least `m` on all small affine pieces
of affine subvarieties.  Then it has so on the whole variety.

The proof is by Noetherian induction on a closed set which carries the costalks: on a small affine
open the complex is the direct image of its restriction to this set, and the difference with the
direct image from this open lives on a smaller closed set.

## Main result

* `LanglandsSatake.isGE_push_point_of_pieces`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedGeometry TopologicalSpace
open ClassicalLanglands ClassicalLanglands.ProperComparison DerivedCategory

namespace LanglandsSatake

variable {k : Type u} [Field k] [CharZero k] {X : SmoothVariety k}

omit [CharZero k] in
/-- A piece of a closed set in an open is closed there. -/
private theorem isClosedImmersion_restrictHom {S : SmoothVariety k} (l : S ⟶ X)
    [IsImmersion (toSchemeHom l)] {Z : Closeds X.obj.left} {U W : X.obj.left.Opens}
    (hl : Set.range (toSchemeHom l) = (Z : Set X.obj.left) ∩ U) (hWU : W ≤ U) :
    IsClosedImmersion (toSchemeHom (restrictHom l W _ le_rfl)) ∧
      Set.range (toSchemeHom (restrictHom l W _ le_rfl)) = W.ι ⁻¹' (Z : Set X.obj.left) := by
  let u := openInclusion S (toSchemeHom l ⁻¹ᵁ W)
  let i := restrictHom l W _ le_rfl
  have hsq : i ≫ openInclusion X W = u ≫ l := restrictHom_comp l W _ le_rfl
  have hap (z) : W.ι (toSchemeHom i z) = toSchemeHom l (toSchemeHom u z) :=
    congrArg (fun f => (toSchemeHom f) z) hsq
  have hi : Set.range (toSchemeHom i) = W.ι ⁻¹' (Z : Set X.obj.left) := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      show W.ι (toSchemeHom i z) ∈ (Z : Set X.obj.left)
      exact hap z ▸ (hl.le ⟨_, rfl⟩).1
    · intro hw
      obtain ⟨z, hz⟩ := hl.ge ⟨hw, hWU w.2⟩
      refine ⟨⟨z, show toSchemeHom l z ∈ W from hz ▸ w.2⟩, W.ι.isEmbedding.injective ?_⟩
      exact (hap _).trans hz
  have : IsImmersion (toSchemeHom i) := by
    have : IsImmersion (toSchemeHom i ≫ W.ι) := by
      rw [show toSchemeHom i ≫ W.ι = toSchemeHom u ≫ toSchemeHom l from congrArg toSchemeHom hsq]
      infer_instance
    exact IsImmersion.of_comp _ W.ι
  exact ⟨IsClosedImmersion.of_isPreimmersion _ (hi ▸ Z.isClosed.preimage W.ι.continuous), hi⟩

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)

/-- The last complex of a triangle is in degrees at least `m - 1` when the second one is and the
first one is in degrees at least `m`. -/
private theorem isGE_obj₃_of_triangle {T : Triangle (Hol.{w} X)} (hT : T ∈ distTriang _) {m : ℤ}
    (h₁ : T.obj₁.obj.IsGE m) (h₂ : T.obj₂.obj.IsGE (m - 1)) : T.obj₃.obj.IsGE (m - 1) := by
  refine isGE_obj₂ (rot_of_distTriang _
    ((holonomicComplexes X.obj).ι.map_distinguished _ hT)) (m - 1) h₂ ?_
  have : TStructure.t.IsGE T.obj₁.obj m := h₁
  exact TStructure.t.isGE_shift T.obj₁.obj m 1 (m - 1) (by omega)

/-- On small affine pieces of affine subvarieties the restriction of `K` has de Rham cohomology in
degrees at least `m`. -/
private def BoundedOnPieces (K : Hol.{w} X) (m : ℤ) : Prop :=
  ∀ (Y : SmoothVariety k) (l : Y ⟶ X), IsImmersion (toSchemeHom l) → IsAffine Y.obj.left →
    IrreducibleSpace Y.obj.left → ∃ V : Y.obj.left.Opens, (V : Set Y.obj.left).Nonempty ∧
      ∀ V' ≤ V, (V' : Set Y.obj.left).Nonempty → IsAffineOpen V' →
        ((P.holPush (toPoint (restrictOpen Y V'))).obj
          ((P.holPull (openInclusion Y V' ≫ l)).obj K)).obj.IsGE m

variable [IsAlgClosed k]

/-- The difference of a complex and of one which lives over an open. -/
private theorem BoundedOnPieces.of_triangle {K L C : Hol.{w} X} {f : K ⟶ L} {g : L ⟶ C}
    {h : C ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang _) {m : ℤ}
    (hK : BoundedOnPieces P K m) {W : X.obj.left.Opens}
    (hC : ∀ x : point ⟶ X, pointImage x ∈ W → IsZero ((P.holPull x).obj C))
    (hL : ∀ x : point ⟶ X, pointImage x ∉ W → IsZero ((P.holPull x).obj L)) :
    BoundedOnPieces P C (m - 1) := fun Y l hl hYa hYi => by
  have key {V : Y.obj.left.Opens} {M : Hol.{w} X}
      (hM : ∀ x, IsZero ((P.holPull (x ≫ openInclusion Y V ≫ l)).obj M)) :
      IsZero ((P.holPush (toPoint (restrictOpen Y V))).obj
        ((P.holPull (openInclusion Y V ≫ l)).obj M)) :=
    (P.holPush _).map_isZero (isZero_of_isZero_pull P fun x => by
      obtain ⟨e⟩ := P.nonempty_holPullComp x (openInclusion Y V ≫ l)
      exact (hM x).of_iso (e.app M))
  by_cases hY : ((toSchemeHom l ⁻¹ᵁ W : Y.obj.left.Opens) : Set Y.obj.left).Nonempty
  · exact ⟨_, hY, fun V hV _ _ => isGE_obj_of_isZero
      (key fun x => hC _ (hV (pointImage x).2)) _⟩
  · obtain ⟨V, hVne, hV⟩ := hK Y l hl hYa hYi
    refine ⟨V, hVne, fun V' hV' hne ha => ?_⟩
    have h1 := (P.holPull (openInclusion Y V' ≫ l)).map_distinguished _ hT
    have h2 := (P.holPush (toPoint (restrictOpen Y V'))).map_distinguished _ h1
    have h3 := key (V := V') (M := L) fun x => hL _ fun hx => hY ⟨_, hx⟩
    exact isGE_obj₃_of_triangle h2 (hV V' hV' hne ha) (isGE_obj_of_isZero h3 (m - 1))

/-- The bound for complexes whose costalks vanish outside a closed set. -/
private theorem isGE_push_of_boundedOnPieces (I : HolonomicInputs P) (Z : Closeds X.obj.left) :
    ∀ (K : Hol.{w} X) (m : ℤ), (∀ x : point ⟶ X, pointImage x ∉ Z → IsZero ((P.holPull x).obj K)) →
      BoundedOnPieces P K m → ((P.holPush (toPoint X)).obj K).obj.IsGE m := by
  have : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  have : CompactSpace X.obj.left := compactSpace_of_quasiCompact X.obj
  have : IsNoetherian X.obj.left := { }
  induction Z using WellFoundedLT.induction with
  | _ Z ih =>
    intro K m hK h
    rcases Set.eq_empty_or_nonempty (Z : Set X.obj.left) with hne | hne
    · have hK0 : IsZero K := isZero_of_isZero_pull P fun x => hK x fun hx => (hne.le hx).elim
      exact isGE_obj_of_isZero ((P.holPush (toPoint X)).map_isZero hK0) m
    -- an affine piece of the closed set
    obtain ⟨S₀, l₀, U, -, -, hl₀, hirr, hrange, -, -, -⟩ :=
      exists_smooth_stratum Z hne (fun _ : Unit => (Z : Set X.obj.left))
        (by rw [Set.iUnion_const, Z.isClosed.closure_eq])
    obtain ⟨s₀⟩ : Nonempty S₀.obj.left := inferInstance
    obtain ⟨_, ⟨(W₀ : X.obj.left.Opens), hW₀, rfl⟩, hsW₀, hW₀U⟩ :=
      X.obj.left.isBasis_affineOpens.exists_subset_of_mem_open (hrange.le ⟨s₀, rfl⟩).2 U.isOpen
    let S := restrictOpen S₀ (toSchemeHom l₀ ⁻¹ᵁ W₀)
    let l : S ⟶ X := openInclusion S₀ _ ≫ l₀
    have hl : IsImmersion (toSchemeHom l) := by
      have : IsImmersion (toSchemeHom (openInclusion S₀ (toSchemeHom l₀ ⁻¹ᵁ W₀))) :=
        inferInstanceAs (IsImmersion (Scheme.Opens.ι _))
      exact inferInstanceAs (IsImmersion (toSchemeHom (openInclusion S₀ _) ≫ toSchemeHom l₀))
    have hlr : Set.range (toSchemeHom l) = (Z : Set X.obj.left) ∩ W₀ := by
      have h1 : Set.range (toSchemeHom l) =
          toSchemeHom l₀ '' (toSchemeHom l₀ ⁻¹' (W₀ : Set X.obj.left)) := by
        refine (Set.range_comp (toSchemeHom l₀) (toSchemeHom l₀ ⁻¹ᵁ W₀).ι).trans ?_
        rw [Scheme.Opens.range_ι]
        rfl
      rw [h1, Set.image_preimage_eq_inter_range, hrange]
      exact Set.ext fun x => ⟨fun hx => ⟨hx.2.1, hx.1⟩, fun hx => ⟨hx.2, hx.1, hW₀U hx.2⟩⟩
    have hSaff : IsAffine S.obj.left := by
      have h1 := (isClosedImmersion_restrictHom l₀ hrange hW₀U).1
      have : IsAffine (restrictOpen X W₀).obj.left := hW₀
      exact isAffine_of_isAffineHom (toSchemeHom (restrictHom l₀ W₀ _ le_rfl))
    have hSirr : IrreducibleSpace S.obj.left := by
      refine isIrreducible_iff_irreducibleSpace.1 ⟨⟨s₀, hsW₀⟩, ?_⟩
      exact (PreirreducibleSpace.isPreirreducible_univ).open_subset
        (toSchemeHom l₀ ⁻¹ᵁ W₀).isOpen (Set.subset_univ _)
    obtain ⟨V, ⟨s, hs⟩, hV⟩ := h S l hl hSaff hSirr
    -- a smaller one
    obtain ⟨V', hV', hVV'⟩ := (toSchemeHom l).isEmbedding.isInducing.isOpen_iff.1 V.isOpen
    obtain ⟨_, ⟨(W : X.obj.left.Opens), hW, rfl⟩, hsW, hWV⟩ :=
      X.obj.left.isBasis_affineOpens.exists_subset_of_mem_open
        (show toSchemeHom l s ∈ V' ∩ (W₀ : Set X.obj.left) from ⟨hVV'.ge hs, (hlr.le ⟨s, rfl⟩).2⟩)
        (hV'.inter W₀.isOpen)
    let i := restrictHom l W _ le_rfl
    obtain ⟨hi, hir⟩ := isClosedImmersion_restrictHom l hlr (fun _ hx => (hWV hx).2)
    have : IsAffine (restrictOpen X W).obj.left := hW
    have : IsClosedImmersion (toSchemeHom i) := hi
    have hSW : IsAffine (restrictOpen S (toSchemeHom l ⁻¹ᵁ W)).obj.left :=
      isAffine_of_isAffineHom (toSchemeHom i)
    have hN := hV (toSchemeHom l ⁻¹ᵁ W) (fun _ hx => hVV'.le (hWV hx).1) ⟨s, hsW⟩ hSW
    let A := (P.holPull (openInclusion X W)).obj K
    obtain ⟨eA⟩ := nonempty_push_pull_iso_of_support P I i A fun x hx => by
      obtain ⟨e⟩ := P.nonempty_holPullComp x (openInclusion X W)
      exact (hK (x ≫ openInclusion X W) fun hxZ => hx (hir ▸ hxZ)).of_iso (e.app K)
    let η := (P.holOpenAdjunction (openInclusion X W)).unit.app K
    let L := (P.holPush (openInclusion X W)).obj A
    have hL : ((P.holPush (toPoint X)).obj L).obj.IsGE m := by
      obtain ⟨e₁⟩ := I.operations.nonempty_pushComp_eq (openInclusion X W) (toPoint X)
        (eq_toPoint (openInclusion X W ≫ toPoint X))
      obtain ⟨e₂⟩ := I.operations.nonempty_pushComp_eq i (toPoint (restrictOpen X W))
        (eq_toPoint (i ≫ toPoint (restrictOpen X W)))
      obtain ⟨e₃⟩ := I.operations.nonempty_pullComp_eq i (openInclusion X W)
        (restrictHom_comp l W _ le_rfl)
      exact isGE_obj_of_iso ((P.holPush (toPoint (restrictOpen S _))).mapIso (e₃.app K).symm ≪≫
        (e₂.app _).symm ≪≫ (P.holPush (toPoint (restrictOpen X W))).mapIso eA ≪≫
          (e₁.app A).symm) hN
    obtain ⟨C, g, h', hTr⟩ := distinguished_cocone_triangle η
    -- the difference lives on a smaller closed set
    let Z' : Closeds X.obj.left := ⟨(Z : Set X.obj.left) ∩ (W : Set X.obj.left)ᶜ,
      Z.isClosed.inter W.isOpen.isClosed_compl⟩
    have hCW (x : point ⟶ X) (hxW : pointImage x ∈ W) : IsZero ((P.holPull x).obj C) :=
      Triangle.isZero₃_of_isIso₁ _ ((P.holPull x).map_distinguished _ hTr)
        (isIso_pull_map_unit P W K x hxW)
    have hC (x : point ⟶ X) (hx : pointImage x ∉ Z') : IsZero ((P.holPull x).obj C) := by
      by_cases hxW : pointImage x ∈ W
      · exact hCW x hxW
      · exact Triangle.isZero₃_of_isIso₁ _ ((P.holPull x).map_distinguished _ hTr)
          ⟨0, (hK x fun hxZ => hx ⟨hxZ, hxW⟩).eq_of_src _ _,
            (isZero_pull_push_openInclusion P I W A x hxW).eq_of_src _ _⟩
    have hlt : Z' < Z := by
      refine lt_of_le_of_ne Set.inter_subset_left fun he => ?_
      have h1 : toSchemeHom l s ∈ Z' := he.symm ▸ (hlr.le ⟨s, rfl⟩).1
      exact h1.2 hsW
    exact isGE_obj₁_of_triangle ((P.holPush (toPoint X)).map_distinguished _ hTr) hL
      (ih Z' hlt C (m - 1) hC (h.of_triangle P hTr hCW fun x hx =>
        isZero_pull_push_openInclusion P I W A x hx))

/-- **Lower bounds of de Rham cohomology are checked on small affine pieces.** -/
theorem isGE_push_point_of_pieces (K : Hol.{w} X) (m : ℤ)
    (h : ∀ (Y : SmoothVariety k) (l : Y ⟶ X), IsImmersion (toSchemeHom l) → IsAffine Y.obj.left →
      IrreducibleSpace Y.obj.left → ∃ V : Y.obj.left.Opens, (V : Set Y.obj.left).Nonempty ∧
        ∀ V' ≤ V, (V' : Set Y.obj.left).Nonempty → IsAffineOpen V' →
          ((P.holPush (toPoint (restrictOpen Y V'))).obj
            ((P.holPull (openInclusion Y V' ≫ l)).obj K)).obj.IsGE m) :
    ((P.holPush (toPoint X)).obj K).obj.IsGE m := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  exact isGE_push_of_boundedOnPieces P I ⊤ K m (fun x hx => (hx trivial).elim) h

end LanglandsSatake

end
