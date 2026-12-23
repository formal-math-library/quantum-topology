import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.Operations
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Direct images glue over open covers

For the formal operations on holonomic complexes, let `π : Z ⟶ S` be a map, `P` a triangulated
property of the objects over `S` and `M` an object over `Z`. If for a family of opens, closed under
intersections and covering `Z` by finitely many members, the direct images of the restrictions of
`M` have the property, then so has the direct image of `M`.

## Main results

* `LanglandsSatake.push_extension_sup`: two opens.
* `LanglandsSatake.push_of_cover`: a finite cover.
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace

noncomputable section

namespace LanglandsSatake

open ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {X Y Z S : SmoothVariety k}

/-- The direct image of the restriction to an open. -/
abbrev openExtension (U : Z.obj.left.Opens) : H Z ⥤ H Z :=
  O.pull (openInclusion Z U) ⋙ O.push (openInclusion Z U)

/-- The objects receiving nothing from the objects that vanish on an open. -/
def comesFrom (W : Z.obj.left.Opens) : ObjectProperty (H Z) := fun M =>
  ∀ T : H Z, O.vanishesOn Z W T → ∀ f : T ⟶ M, f = 0

/-- A direct image along an open immersion receives nothing from the objects that the inverse
image kills. -/
theorem eq_zero_of_isZero_pull (j : X ⟶ Z) [IsOpenImmersion (toSchemeHom j)] {T : H Z} {N : H X}
    (hT : IsZero ((O.pull j).obj T)) (f : T ⟶ (O.push j).obj N) : f = 0 := by
  have : Subsingleton (T ⟶ (O.push j).obj N) :=
    haveI : Subsingleton ((O.pull j).obj T ⟶ N) := ⟨fun a b => hT.eq_of_src a b⟩
    ((O.openAdj j).homEquiv T N).symm.injective.subsingleton
  exact Subsingleton.elim _ _

/-- The direct image from an open inside `W` comes from `W`. -/
theorem comesFrom_openExtension {U W : Z.obj.left.Opens} (h : U ≤ W) (M : H Z) :
    comesFrom O W ((openExtension O U).obj M) := fun _ hT f =>
  eq_zero_of_isZero_pull O (openInclusion Z U) (O.vanishesOn_mono h hT) f

/-- In a triangle whose first two members come from `W` and vanish together with the third on it,
the third is zero, and the third comes from `W` as soon as the first two do. -/
theorem comesFrom_obj₃ {W : Z.obj.left.Opens} (T : Triangle (H Z)) (hT : T ∈ distTriang _)
    (h₁ : comesFrom O W T.obj₁) (h₂ : comesFrom O W T.obj₂) : comesFrom O W T.obj₃ := by
  intro A hA f
  have hA' : O.vanishesOn Z W (A⟦(-1 : ℤ)⟧) :=
    ((shiftFunctor _ (-1 : ℤ)).map_isZero hA).of_iso
      (((O.pull (openInclusion Z W)).commShiftIso (-1 : ℤ)).app A)
  have hm : f ≫ T.mor₃ = 0 := by
    let e : (A⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ A :=
      (shiftFunctorCompIsoId (H Z) (-1 : ℤ) 1 (by simp)).app A
    apply (cancel_epi e.hom).1
    obtain ⟨g, hg⟩ := (shiftFunctor (H Z) (1 : ℤ)).map_surjective (e.hom ≫ f ≫ T.mor₃)
    rw [h₁ _ hA' g, Functor.map_zero] at hg
    rw [comp_zero]
    exact hg.symm
  obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₃ _ hT f hm
  rw [h₂ _ hA g, zero_comp]

/-- Restricting to `U ≤ W` forgets the extension from `W`. -/
theorem nonempty_pull_openExtension {U W : Z.obj.left.Opens} (h : U ≤ W) (M : H Z) :
    Nonempty ((O.pull (openInclusion Z U)).obj ((openExtension O W).obj M) ≅
      (O.pull (openInclusion Z U)).obj M) := by
  have := O.isIso_openAdj_counit (openInclusion Z W)
  have hc := (O.pullComp (restrictLE Z h) (openInclusion Z W)).some ≪≫
    eqToIso (congrArg O.pull (restrictLE_comp Z h))
  exact ⟨(hc.app _).symm ≪≫ (O.pull (restrictLE Z h)).mapIso
    ((asIso (O.openAdj (openInclusion Z W)).counit).app _) ≪≫ hc.app M⟩

/-- The cone of the unit of the extension from `U` vanishes on `U`. -/
theorem vanishesOn_cone_unit (U : Z.obj.left.Opens) (M : H Z) {C : H Z}
    {b : (openExtension O U).obj M ⟶ C} {c : C ⟶ M⟦(1 : ℤ)⟧}
    (h : Triangle.mk ((O.openAdj (openInclusion Z U)).unit.app M) b c ∈ distTriang _) :
    O.vanishesOn Z U C := by
  let j := openInclusion Z U
  have := O.isIso_openAdj_counit j
  refine Triangle.isZero₃_of_isIso₁ _ ((O.pull j).map_distinguished _ h) ?_
  have ht := (O.openAdj j).left_triangle_components M
  have : IsIso ((O.pull j).map ((O.openAdj j).unit.app M) ≫
      (O.openAdj j).counit.app ((O.pull j).obj M)) := by
    rw [ht]; exact IsIso.id _
  have : IsIso ((O.openAdj j).counit.app ((O.pull j).obj M)) :=
    (NatIso.isIso_app_of_isIso (O.openAdj j).counit _)
  exact IsIso.of_isIso_comp_right ((O.pull j).map ((O.openAdj j).unit.app M))
    ((O.openAdj j).counit.app ((O.pull j).obj M))

/-- An object vanishing on two opens vanishes on their union. -/
theorem vanishesOn_sup {U V : Z.obj.left.Opens} {M : H Z} (hU : O.vanishesOn Z U M)
    (hV : O.vanishesOn Z V M) : O.vanishesOn Z (U ⊔ V) M := by
  let j := openInclusion Z (U ⊔ V)
  refine O.isZero_of_cover (fun b : Bool => toSchemeHom j ⁻¹ᵁ cond b U V) (fun p => ?_) fun b => ?_
  · rcases p.2 with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · cases b
    · exact O.vanishesOn_pull j hV
    · exact O.vanishesOn_pull j hU

/-- The extension from `V` of the extension from `U` is that from `U ⊓ V`. -/
theorem nonempty_openExtension_comp (M : H Z) (U V : Z.obj.left.Opens) :
    Nonempty ((openExtension O V).obj ((openExtension O U).obj M) ≅
      (openExtension O (U ⊓ V)).obj M) := by
  let N := (openExtension O V).obj ((openExtension O U).obj M)
  let j := openInclusion Z U
  let j' := openInclusion Z V
  let r := restrictHom j V (toSchemeHom j ⁻¹ᵁ V) le_rfl
  have hr : IsOpenImmersion (toSchemeHom r) := by
    have : IsOpenImmersion ((toSchemeHom (openInclusion Z U)) ∣_ V) := inferInstance
    change IsOpenImmersion ((toSchemeHom j).resLE V _ le_rfl)
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    exact this
  obtain ⟨e⟩ := O.nonempty_push_pull j V
  have hN : comesFrom O (U ⊓ V) N := by
    intro T hT f
    have hle : toSchemeHom j ⁻¹ᵁ V ≤ toSchemeHom j ⁻¹ᵁ (U ⊓ V) := fun x hx => ⟨x.2, hx⟩
    have h0 : IsZero ((O.pull r).obj ((O.pull j').obj T)) :=
      (O.vanishesOn_mono hle (O.vanishesOn_pull j hT)).of_iso
        (((O.pullComp r j').some ≪≫ eqToIso (congrArg O.pull (restrictHom_comp j V _ le_rfl)) ≪≫
          (O.pullComp (openInclusion _ (toSchemeHom j ⁻¹ᵁ V)) j).some.symm).app T)
    apply ((O.openAdj j').homEquiv _ _).symm.injective
    apply (cancel_mono (e.hom.app ((O.pull j).obj M))).1
    exact (eq_zero_of_isZero_pull O r h0 _).trans (eq_zero_of_isZero_pull O r h0 _).symm
  obtain ⟨D, b, c, hD⟩ :=
    distinguished_cocone_triangle ((O.openAdj (openInclusion Z (U ⊓ V))).unit.app N)
  have hDz : IsZero D := by
    rw [IsZero.iff_id_eq_zero]
    exact comesFrom_obj₃ O _ hD hN (comesFrom_openExtension O le_rfl N) D
      (vanishesOn_cone_unit O _ N hD) (𝟙 D)
  have : IsIso ((O.openAdj (openInclusion Z (U ⊓ V))).unit.app N) :=
    (Triangle.isZero₃_iff_isIso₁ _ hD).1 hDz
  obtain ⟨e₁⟩ := nonempty_pull_openExtension O (inf_le_right : U ⊓ V ≤ V)
    ((openExtension O U).obj M)
  obtain ⟨e₂⟩ := nonempty_pull_openExtension O (inf_le_left : U ⊓ V ≤ U) M
  exact ⟨asIso ((O.openAdj (openInclusion Z (U ⊓ V))).unit.app N) ≪≫
    (O.push _).mapIso (e₁ ≪≫ e₂)⟩

variable (π : Z ⟶ S) (P : ObjectProperty (H S)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

/-- **Two opens.** If the direct images from `U`, from `V` and from their intersection have a
triangulated property, so has that from `U ⊔ V`. -/
theorem push_extension_sup (M : H Z) (U V : Z.obj.left.Opens)
    (hU : P ((O.push π).obj ((openExtension O U).obj M)))
    (hV : P ((O.push π).obj ((openExtension O V).obj M)))
    (hUV : P ((O.push π).obj ((openExtension O (U ⊓ V)).obj M))) :
    P ((O.push π).obj ((openExtension O (U ⊔ V)).obj M)) := by
  let Q := openExtension O (U := U) (Z := Z)
  let R := openExtension O (U := V) (Z := Z)
  let N := (openExtension O (U ⊔ V)).obj M
  obtain ⟨eU⟩ := nonempty_pull_openExtension O (le_sup_left : U ≤ U ⊔ V) M
  obtain ⟨eV⟩ := nonempty_pull_openExtension O (le_sup_right : V ≤ U ⊔ V) M
  have iU : Q.obj N ≅ Q.obj M := (O.push _).mapIso eU
  have iV : R.obj N ≅ R.obj M := (O.push _).mapIso eV
  obtain ⟨C, b, c, hC⟩ := distinguished_cocone_triangle ((O.openAdj (openInclusion Z U)).unit.app N)
  have hCU : O.vanishesOn Z U C := vanishesOn_cone_unit O U N hC
  have hCW : comesFrom O (U ⊔ V) C := comesFrom_obj₃ O _ hC
    (comesFrom_openExtension O le_rfl M) (comesFrom_openExtension O le_sup_left N)
  obtain ⟨D, b', c', hD⟩ := distinguished_cocone_triangle ((O.openAdj (openInclusion Z V)).unit.app C)
  have hRU : O.vanishesOn Z U (R.obj C) := by
    exact O.vanishesOn_push _ (O.vanishesOn_pull _ hCU)
  have hDU : O.vanishesOn Z U D :=
    Triangle.isZero₃_of_isIso₁ _ ((O.pull _).map_distinguished _ hD)
      (isIso_of_source_target_iso_zero _ hCU.isoZero (IsZero.isoZero hRU))
  have hDz : IsZero D := by
    rw [IsZero.iff_id_eq_zero]
    exact comesFrom_obj₃ O _ hD hCW (comesFrom_openExtension O le_sup_right C) D
      (vanishesOn_sup O hDU (vanishesOn_cone_unit O V C hD)) (𝟙 D)
  have : IsIso ((O.openAdj (openInclusion Z V)).unit.app C) :=
    (Triangle.isZero₃_iff_isIso₁ _ hD).1 hDz
  have hRQ : Nonempty (R.obj (Q.obj M) ≅ (openExtension O (U ⊓ V)).obj M) :=
    nonempty_openExtension_comp O M U V
  have hC' : P ((O.push π).obj C) := by
    refine P.prop_of_iso ((O.push π).mapIso (asIso ((O.openAdj (openInclusion Z V)).unit.app C))).symm ?_
    exact P.ext_of_isTriangulatedClosed₃ _
      ((R ⋙ O.push π).map_distinguished _ hC)
      (P.prop_of_iso ((O.push π).mapIso iV).symm hV)
      (P.prop_of_iso ((O.push π).mapIso (R.mapIso iU ≪≫ hRQ.some)).symm hUV)
  exact P.ext_of_isTriangulatedClosed₁ _ ((O.push π).map_distinguished _ hC)
    (P.prop_of_iso ((O.push π).mapIso iU).symm hU) hC'

/-- The extension from the whole space is the identity. -/
theorem nonempty_openExtension_top (M : H Z) : Nonempty (M ≅ (openExtension O ⊤).obj M) := by
  have := O.isIso_unit_app_of_vanishesOn (U := ⊥) (W := ⊤) (fun p => Or.inr trivial)
    (O.vanishesOn_bot M)
  exact ⟨asIso ((O.openAdj (openInclusion Z ⊤)).unit.app M)⟩

/-- A finite union of opens of a family closed under intersections. -/
theorem push_extension_list (G : Set Z.obj.left.Opens)
    (hG : ∀ U ∈ G, ∀ V ∈ G, U ⊓ V ∈ G) (M : H Z)
    (hM : ∀ U ∈ G, P ((O.push π).obj ((openExtension O U).obj M)))
    (l : List Z.obj.left.Opens) (hl : ∀ U ∈ l, U ∈ G) :
    P ((O.push π).obj ((openExtension O (l.foldr (· ⊔ ·) ⊥)).obj M)) := by
  induction hn : l.length generalizing l with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero hn]
    exact P.prop_of_iso (IsZero.isoZero
      ((O.push π).map_isZero ((O.push _).map_isZero (O.vanishesOn_bot M)))).symm P.prop_zero
  | succ n ih =>
    obtain ⟨U, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hn
    have hU : U ∈ G := hl U List.mem_cons_self
    have hl' : ∀ V ∈ l, V ∈ G := fun V hV => hl V (List.mem_cons_of_mem _ hV)
    have hlen : l.length = n := by simpa using hn
    have hmap : U ⊓ l.foldr (· ⊔ ·) ⊥ = (l.map (U ⊓ ·)).foldr (· ⊔ ·) ⊥ := by
      clear hl hl' hlen hn
      induction l with
      | nil => simp
      | cons V l h => simp [inf_sup_left, h]
    refine push_extension_sup O π P M U _ (hM U hU) (ih l hl' hlen) ?_
    rw [hmap]
    refine ih _ (fun V hV => ?_) (by rw [List.length_map, hlen])
    obtain ⟨W, hW, rfl⟩ := List.mem_map.1 hV
    exact hG U hU W (hl' W hW)

/-- **Gluing.** If the opens of a family closed under intersections cover `Z` by finitely many of
them and the direct images of the restrictions to each have a triangulated property, so has the
direct image. -/
theorem push_of_cover {ι : Type*} [Finite ι] (U : ι → Z.obj.left.Opens)
    (hU : ∀ p, ∃ i, p ∈ U i) (G : Set Z.obj.left.Opens)
    (hG : ∀ U ∈ G, ∀ V ∈ G, U ⊓ V ∈ G) (hUG : ∀ i, U i ∈ G) (M : H Z)
    (hM : ∀ U ∈ G, P ((O.push π).obj ((openExtension O U).obj M))) :
    P ((O.push π).obj M) := by
  have := Fintype.ofFinite ι
  let l := (Finset.univ.toList.map U)
  have htop : l.foldr (· ⊔ ·) ⊥ = ⊤ := by
    refine top_le_iff.1 fun p _ => ?_
    obtain ⟨i, hi⟩ := hU p
    have hle : ∀ (l' : List Z.obj.left.Opens) (V : Z.obj.left.Opens), V ∈ l' →
        V ≤ l'.foldr (· ⊔ ·) ⊥ := fun l' V hV => by
      induction l' with
      | nil => simp at hV
      | cons W l' h =>
        rcases List.mem_cons.1 hV with rfl | hV
        · exact le_sup_left
        · exact le_sup_of_le_right (h hV)
    exact hle l (U i) (List.mem_map.2 ⟨i, Finset.mem_toList.2 (Finset.mem_univ i), rfl⟩) hi
  have h := push_extension_list O π P G hG M hM l (fun V hV => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hV
    exact hUG i)
  rw [htop] at h
  exact P.prop_of_iso ((O.push π).mapIso (nonempty_openExtension_top O M).some).symm h

end LanglandsSatake

end
