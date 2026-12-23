import Canon.Lemmas.GeometricCanonicalBasis.Fourier.Localisation

/-!
# Stout objects of triangulated categories

Let `S` be a property of the objects of a triangulated category, for instance the support condition
for complexes of sheaves, and let `P` be the property that defines a triangulated subcategory. An
object of the subcategory with the property `S` is stout if every nonzero morphism to it from such
an object has a cone `Q` such that `Q⟦-1⟧` has the property `S`.
-/

open CategoryTheory Limits Pretriangulated Triangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The middle object of a distinguished triangle can be replaced by an isomorphic object. -/
theorem mk_comp_mem_distTriang {X Y Y' Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (b : Y ≅ Y') :
    Triangle.mk (f ≫ b.hom) (b.inv ≫ g) h ∈ distTriang C :=
  isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl X) b.symm (Iso.refl Z)
    (show (f ≫ b.hom) ≫ b.inv = 𝟙 X ≫ f by simp) (Category.comp_id (b.inv ≫ g))
    (show h ≫ (𝟙 X)⟦(1 : ℤ)⟧' = 𝟙 Z ≫ h by simp))

/-- An object `K` with the properties `P` and `S` is stout if it is not zero, if there are no
nonzero morphisms `L ⟶ K` for `L` with the property `P` such that `L⟦-1⟧` has the property `S`, and
if the cone `Q` of every nonzero morphism `L ⟶ K` from an object with the properties `P` and `S` is
such that `Q⟦-1⟧` has the property `S`. -/
structure IsStoutIn (P S : ObjectProperty C) (K : C) : Prop where
  left : P K
  right : S K
  not_isZero : ¬ IsZero K
  eq_zero {L : C} (f : L ⟶ K) : P L → S (L⟦(-1 : ℤ)⟧) → f = 0
  prop_cone {L Q : C} (f : L ⟶ K) (g : K ⟶ Q) (h : Q ⟶ L⟦(1 : ℤ)⟧) :
    Triangle.mk f g h ∈ distTriang C → P L → S L → f ≠ 0 → S (Q⟦(-1 : ℤ)⟧)

variable {P S : ObjectProperty C} [S.IsClosedUnderIsomorphisms]

/-- An object that is isomorphic to a stout object is stout. -/
theorem IsStoutIn.of_iso [P.IsClosedUnderIsomorphisms] {K K' : C} (b : K ≅ K')
    (hK : IsStoutIn P S K) : IsStoutIn P S K' := by
  refine ⟨P.prop_of_iso b hK.left, S.prop_of_iso b hK.right, fun h ↦ hK.not_isZero (h.of_iso b),
    fun f hL hS ↦ (cancel_mono b.inv).1 ((hK.eq_zero _ hL hS).trans zero_comp.symm),
    fun f g h hT hL hS h₀ ↦ hK.prop_cone _ _ _ (mk_comp_mem_distTriang hT b.symm) hL hS fun h₁ ↦ h₀
      ((cancel_mono b.inv).1 (h₁.trans zero_comp.symm))⟩

/-- A shift of a stout object is stout for the shifted property. -/
theorem IsStoutIn.shift [P.IsStableUnderShift ℤ] {n : ℤ} {K : C}
    (hK : IsStoutIn P (S.shift n) K) : IsStoutIn P S (K⟦n⟧) := by
  let b : K⟦n⟧⟦-n⟧ ≅ K := (shiftFunctorCompIsoId C n (-n) (by simp)).app K
  let c (L : C) (m : ℤ) : (L⟦-n⟧)⟦m⟧⟦n⟧ ≅ L⟦m⟧ := (shiftFunctor C n).mapIso (shiftComm L (-n) m) ≪≫
    (shiftFunctorCompIsoId C (-n) n (by simp)).app (L⟦m⟧)
  have hf {L : C} (f : L ⟶ K⟦n⟧) (h : f⟦-n⟧' ≫ b.hom = 0) : f = 0 :=
    (shiftFunctor C (-n)).map_injective (((cancel_mono b.hom).1 (h.trans zero_comp.symm)).trans
      (Functor.map_zero _ _ _).symm)
  refine ⟨P.le_shift n _ hK.left, hK.right, fun h ↦ hK.not_isZero
    (((shiftFunctor C (-n)).map_isZero h).of_iso b.symm), fun {L} f hL hS ↦ hf f
      (hK.eq_zero _ (P.le_shift (-n) _ hL) (S.prop_of_iso (c L (-1)).symm hS)),
      fun {L Q} f g h hT hL hS h₀ ↦ S.prop_of_iso (c Q (-1)) (hK.prop_cone _ _ _
        (mk_comp_mem_distTriang (Triangle.shift_distinguished _ hT (-n)) b) (P.le_shift (-n) _ hL)
        (S.prop_of_iso ((shiftFunctorCompIsoId C (-n) n (by simp)).symm.app L) hS) fun h₁ ↦ ?_)⟩
  have h₂ : ((-n).negOnePow • (shiftFunctor C (-n)).map f) ≫ b.hom = 0 := h₁
  rw [Linear.units_smul_comp, smul_eq_zero_iff_eq] at h₂
  exact h₀ (hf f h₂)

end

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

section Equivalence

variable {P S : ObjectProperty C} {P' S' : ObjectProperty D} [S.IsClosedUnderIsomorphisms]
  [S'.IsClosedUnderIsomorphisms]
  {F : C ⥤ D} {G : D ⥤ C} [F.CommShift ℤ] [F.IsTriangulated] [G.CommShift ℤ] [G.IsTriangulated]

/-- Stout objects are preserved by functors that are mutually inverse on the given triangulated
subcategories and preserve the property `S`. -/
theorem IsStoutIn.obj [P'.IsTriangulated] [P'.IsClosedUnderIsomorphisms] (e : F ⋙ G ⟶ 𝟭 C)
    (e' : G ⋙ F ⟶ 𝟭 D) (he : ∀ K, P K → IsIso (e.app K)) (he' : ∀ K, P' K → IsIso (e'.app K))
    (hF : ∀ K, P K → P' (F.obj K)) (hG : ∀ K, P' K → P (G.obj K))
    (hFS : ∀ K, P K → S K → S' (F.obj K)) (hGS : ∀ K, P' K → S' K → S (G.obj K)) {K : C}
    (hK : IsStoutIn P S K) : IsStoutIn P' S' (F.obj K) := by
  have := he K hK.left
  have hQ {Q : D} (h : S ((G.obj Q)⟦(-1 : ℤ)⟧)) : S (G.obj (Q⟦(-1 : ℤ)⟧)) :=
    S.prop_of_iso ((G.commShiftIso (-1 : ℤ)).symm.app Q) h
  have hf {L : D} (f : L ⟶ F.obj K) (hL : P' L) (h : G.map f ≫ e.app K = 0) : f = 0 := by
    have := he' L hL
    have h₁ : G.map f = 0 := (cancel_mono (e.app K)).1 (h.trans zero_comp.symm)
    have h₂ := e'.naturality f
    rw [Functor.comp_map, h₁, Functor.map_zero, zero_comp, Functor.id_map] at h₂
    exact (cancel_epi (e'.app L)).1 (h₂.symm.trans comp_zero.symm)
  refine ⟨hF K hK.left, hFS K hK.left hK.right,
    fun h ↦ hK.not_isZero ((G.map_isZero h).of_iso (asIso (e.app K)).symm), fun f hL hS ↦ ?_,
    fun {L Q} f g h hT hL hS h₀ ↦ ?_⟩
  · refine hf f hL (hK.eq_zero _ (hG _ hL) ?_)
    exact S.prop_of_iso ((G.commShiftIso (-1 : ℤ)).app _) (hGS _ (P'.le_shift (-1 : ℤ) _ hL) hS)
  · have hQ' : P' (Q⟦(-1 : ℤ)⟧) :=
      P'.le_shift (-1 : ℤ) _ (P'.ext_of_isTriangulatedClosed₃ _ hT hL (hF K hK.left))
    have := he' _ hQ'
    let b : G.obj (F.obj K) ≅ K := asIso (e.app K)
    exact S'.prop_of_iso (asIso (e'.app _)) (hFS _ (hG _ hQ') (hQ (hK.prop_cone _ _ _
      (mk_comp_mem_distTriang (G.map_distinguished _ hT) b) (hG _ hL) (hGS _ hL hS)
      fun h₁ ↦ h₀ (hf f hL h₁))))

end Equivalence

section Fibre

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ] [F.IsTriangulated] [G.Full]
  [G.Faithful]

omit [HasShift D ℤ] [F.CommShift ℤ] [F.IsTriangulated] [G.Faithful] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- Let `e` be a functor that is faithful on the image of the right adjoint. If a morphism `f` to an
object with `e Y = 0` vanishes on the fibre of the unit, then the left adjoint sends `f` to zero. -/
theorem map_eq_zero_of_comp_eq_zero {E : Type*} [Category* E] {e : C ⥤ E} [(G ⋙ e).Faithful]
    [F.PreservesZeroMorphisms] {X Y A : C} (hY : IsZero (e.obj Y)) {q : A ⟶ X}
    {δ : G.obj (F.obj X) ⟶ A⟦(1 : ℤ)⟧} (hA : Triangle.mk q (adj.unit.app X) δ ∈ distTriang C)
    (f : X ⟶ Y) (h : q ≫ f = 0) : F.map f = 0 := by
  obtain ⟨w, hw⟩ : ∃ w : G.obj (F.obj X) ⟶ Y, f = adj.unit.app X ≫ w :=
    Triangle.yoneda_exact₂ _ hA f h
  obtain ⟨m, hm⟩ := G.map_surjective (w ≫ adj.unit.app Y)
  have hm' : m = F.map f := (adj.homEquiv _ _).injective (by
    rw [adj.homEquiv_unit, adj.homEquiv_unit, hm, ← Category.assoc, ← hw]
    exact adj.unit.naturality f)
  refine (G ⋙ e).map_injective ?_
  rw [Functor.comp_map, ← hm', hm, e.map_comp, hY.eq_of_tgt (e.map w) (e.map 0), ← e.map_comp,
    zero_comp, Functor.comp_map, G.map_zero]

variable [G.CommShift ℤ] [G.IsTriangulated]

/-- A version of `exists_distTriang_unit_of_isZero` for shifted triangles. -/
theorem exists_distTriang_unit_shift {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : IsZero (F.obj T.obj₁)) (h₃ : G.essImage T.obj₃) {n : ℤ} {K : C} (b : T.obj₂⟦n⟧ ≅ K) :
    ∃ (p : T.obj₁⟦n⟧ ⟶ K) (δ : G.obj (F.obj K) ⟶ T.obj₁⟦n⟧⟦(1 : ℤ)⟧),
      Triangle.mk p (adj.unit.app K) δ ∈ distTriang C :=
  ⟨_, exists_distTriang_unit_of_isZero adj
    (mk_comp_mem_distTriang (Triangle.shift_distinguished _ hT n) b)
    (((shiftFunctor D n).map_isZero h₁).of_iso ((F.commShiftIso n).app T.obj₁))
    (G.essImage.le_shift n _ h₃)⟩

variable {S : ObjectProperty C}

/-- Let `i` be a functor that detects the property `S'`. If some `N⟦n⟧` has the property `S'` and
the fibre of the unit of `i N` has the property `S`, then `N` has the property `S'`. -/
theorem prop_of_distTriang_unit_obj {i : D ⥤ C} [i.CommShift ℤ] {S' : ObjectProperty D}
    [S.IsTriangulatedClosed₂] [S.IsClosedUnderIsomorphisms] [S'.IsClosedUnderIsomorphisms]
    (hS : ∀ K, S K → S (K⟦(1 : ℤ)⟧)) (hi : ∀ N, S (i.obj N) → S' N)
    (hi' : ∀ N, S' N → S ((G.obj (F.obj (i.obj N)))⟦(-1 : ℤ)⟧)) (n : ℕ) {N : D} {J : C}
    {p : J ⟶ i.obj N} {δ : G.obj (F.obj (i.obj N)) ⟶ J⟦(1 : ℤ)⟧} (hN : S' (N⟦(n : ℤ)⟧))
    (hJ : Triangle.mk p (adj.unit.app (i.obj N)) δ ∈ distTriang C) (h : S J) : S' N := by
  induction n generalizing N J with
  | zero => exact S'.prop_of_iso ((shiftFunctorZero D ℤ).app N) hN
  | succ n ih =>
    obtain ⟨q, ε, hq⟩ := exists_distTriang_unit_shift adj hJ (isZero_fibre adj hJ)
      (G.obj_mem_essImage _) ((i.commShiftIso (1 : ℤ)).symm.app N)
    have hN' := ih (S'.prop_of_iso ((shiftFunctorAdd' D (1 : ℤ) n (n + 1 : ℕ) (by omega)).app N) hN)
      hq (hS _ h)
    exact hi _ (S.ext_of_isTriangulatedClosed₂ _ hJ h (S.prop_of_iso
      ((shiftFunctor C (-1 : ℤ)).mapIso (((i ⋙ F ⋙ G).commShiftIso (1 : ℤ)).app N) ≪≫
        (shiftFunctorCompIsoId C (1 : ℤ) (-1) (by simp)).app _) (hi' _ hN')))

variable [IsTriangulated C]

/-- The fibre of the unit of a stout object is stout among the objects that the left adjoint sends
to zero. -/
theorem IsStoutIn.of_distTriang_unit
    (hS : ∀ ⦃E' E : C⦄ (i : E' ⟶ E) (δ : G.obj (F.obj E) ⟶ E'⟦(1 : ℤ)⟧),
      Triangle.mk i (adj.unit.app E) δ ∈ distTriang C → S E → S E') {J K : C} {p : J ⟶ K}
    {δ : G.obj (F.obj K) ⟶ J⟦(1 : ℤ)⟧} (hJ : Triangle.mk p (adj.unit.app K) δ ∈ distTriang C)
    (hK : IsStoutIn ⊤ S K) (h₀ : ¬ IsZero J) : IsStoutIn (fun L ↦ IsZero (F.obj L)) S J := by
  have h₁ := isZero_fibre adj hJ
  have hp {L : C} (hL : IsZero (F.obj L)) (f : L ⟶ J) (h : f ≫ p = 0) : f = 0 :=
    (bijective_comp_fibre adj hJ hL).1 (h.trans zero_comp.symm)
  refine ⟨h₁, hS _ _ hJ hK.right, h₀, fun f hL hLS ↦ hp hL f (hK.eq_zero _ trivial hLS),
    fun {L Q} f g h hT hL hLS hf ↦ ?_⟩
  obtain ⟨Q', v, w, hQ⟩ := distinguished_cocone_triangle (f ≫ p)
  let o := someOctahedron rfl hT hJ hQ
  have hQ₀ : IsZero (F.obj Q) := Triangle.isZero₃_of_isZero₁₂ _ (F.map_distinguished _ hT) hL h₁
  obtain ⟨_, _, h'⟩ := exists_distTriang_unit_shift adj o.mem hQ₀ (G.obj_mem_essImage _)
    (Iso.refl _)
  exact hS _ _ h' (hK.prop_cone _ _ _ hQ trivial hLS fun h ↦ hf (hp hL f h))

/-- Let `i` be a functor such that the fibre of the unit of every `i N` determines whether `N` has
the property `S'`. If the fibre of the unit of `i M` is stout among the objects that the left
adjoint sends to zero, then `M` is stout. -/
theorem IsStoutIn.of_distTriang_unit_obj {E : Type*} [Category* E] {i : D ⥤ C} [i.CommShift ℤ]
    [i.IsTriangulated] [(i ⋙ F).Faithful] {e : C ⥤ E} (he : ∀ N, IsZero (e.obj (i.obj N)))
    [(G ⋙ e).Faithful] {S' : ObjectProperty D}
    (hS : ∀ ⦃E' E : C⦄ (i : E' ⟶ E) (δ : G.obj (F.obj E) ⟶ E'⟦(1 : ℤ)⟧),
      Triangle.mk i (adj.unit.app E) δ ∈ distTriang C → S E → S E')
    (hi : ∀ N, S' N → S (i.obj N))
    (hi' : ∀ ⦃N J⦄ (p : J ⟶ i.obj N) (δ : G.obj (F.obj (i.obj N)) ⟶ J⟦(1 : ℤ)⟧),
      Triangle.mk p (adj.unit.app (i.obj N)) δ ∈ distTriang C → S J → S' N) {M : D} {J : C}
    {p : J ⟶ i.obj M} {δ : G.obj (F.obj (i.obj M)) ⟶ J⟦(1 : ℤ)⟧}
    (hJ : Triangle.mk p (adj.unit.app (i.obj M)) δ ∈ distTriang C)
    (hM : IsStoutIn (fun L ↦ IsZero (F.obj L)) S J) : IsStoutIn ⊤ S' M := by
  have h₁ := isZero_fibre adj hJ
  have hf {L : D} (f : L ⟶ M) {A : C} {q : A ⟶ i.obj L} {ε : G.obj (F.obj (i.obj L)) ⟶ A⟦(1 : ℤ)⟧}
      (hA : Triangle.mk q (adj.unit.app (i.obj L)) ε ∈ distTriang C) (h : q ≫ i.map f = 0) :
      f = 0 :=
    (i ⋙ F).map_injective ((map_eq_zero_of_comp_eq_zero adj (he M) hA (i.map f) h).trans
      ((i ⋙ F).map_zero _ _).symm)
  have hψ {L : D} (f : L ⟶ M) {A : C} {q : A ⟶ i.obj L} {ε : G.obj (F.obj (i.obj L)) ⟶ A⟦(1 : ℤ)⟧}
      (hA : Triangle.mk q (adj.unit.app (i.obj L)) ε ∈ distTriang C) :
      ∃ g : A ⟶ J, q ≫ i.map f = g ≫ p :=
    Triangle.coyoneda_exact₂ _ hJ (q ≫ i.map f)
      ((adj.homEquiv _ _).symm.injective ((isZero_fibre adj hA).eq_of_src _ _))
  refine ⟨trivial, hi' _ _ hJ hM.right, fun h ↦ hM.not_isZero ?_, fun {L} f _ hL ↦ ?_,
    fun {L Q} f g h hT _ hL hf₀ ↦ ?_⟩
  · exact Triangle.isZero₁_of_isZero₂₃ _ hJ (i.map_isZero h)
      (G.map_isZero (F.map_isZero (i.map_isZero h)))
  · obtain ⟨A, q, ε, hA⟩ := distinguished_cocone_triangle₁ (adj.unit.app (i.obj L))
    obtain ⟨g, hg⟩ := hψ f hA
    obtain ⟨_, _, h'⟩ := exists_distTriang_unit_shift adj hA (isZero_fibre adj hA)
      (G.obj_mem_essImage _) ((i.commShiftIso (-1 : ℤ)).symm.app L)
    refine hf f hA ?_
    rw [hg, hM.eq_zero g (isZero_fibre adj hA) (hS _ _ h' (hi _ hL)), zero_comp]
  · obtain ⟨A, q, ε, hA⟩ := distinguished_cocone_triangle₁ (adj.unit.app (i.obj L))
    obtain ⟨g', hg⟩ := hψ f hA
    have hA₀ := isZero_fibre adj hA
    obtain ⟨B, u, v, hB⟩ := distinguished_cocone_triangle g'
    obtain ⟨R, u', v', hR⟩ := distinguished_cocone_triangle (q ≫ i.map f)
    let o := someOctahedron rfl hA (i.map_distinguished _ hT) hR
    let o' := someOctahedron hg.symm hB hJ hR
    have hB₀ : IsZero (F.obj B) := Triangle.isZero₃_of_isZero₁₂ _ (F.map_distinguished _ hB) hA₀ h₁
    have hB' := hM.prop_cone _ _ _ hB hA₀ (hS _ _ hA (hi _ hL)) fun h' ↦ hf₀ (hf f hA (by
      rw [hg, h', zero_comp]))
    obtain ⟨W, _, _, hW⟩ := distinguished_cocone_triangle (o'.m₁ ≫ o.m₃)
    obtain ⟨_, _, h'⟩ := exists_distTriang_unit_shift adj hW hB₀
      (G.essImage.ext_of_isTriangulatedClosed₂ _
        (someOctahedron rfl o'.mem (rot_of_distTriang _ o.mem) hW).mem (G.obj_mem_essImage _)
        (G.essImage.le_shift (1 : ℤ) _ (G.obj_mem_essImage _)))
      ((i.commShiftIso (-1 : ℤ)).symm.app Q)
    exact hi' _ _ h' hB'

/-- Let `i` be a section of `F` and let `e` be a left inverse of `G` up to the shift by `2` that
sends the image of `i` to zero. Then `M` is stout if and only if the fibre of the unit of `i M` is
stout among the objects that `F` sends to zero. -/
theorem isStoutIn_fibre_iff {i : D ⥤ C} [i.CommShift ℤ] [i.IsTriangulated] {e : C ⥤ D}
    (h₁ : i ⋙ F ≅ 𝟭 D) (h₂ : G ⋙ e ≅ shiftFunctor D (2 : ℤ)) (he : ∀ N, IsZero (e.obj (i.obj N)))
    {S : ObjectProperty C} {S' : ObjectProperty D} [S.IsTriangulatedClosed₂]
    [S.IsClosedUnderIsomorphisms] [S'.IsClosedUnderIsomorphisms]
    (hS : ∀ ⦃E' E : C⦄ (i : E' ⟶ E) (δ : G.obj (F.obj E) ⟶ E'⟦(1 : ℤ)⟧),
      Triangle.mk i (adj.unit.app E) δ ∈ distTriang C → S E → S E')
    (hS₁ : ∀ K, S K → S (K⟦(1 : ℤ)⟧)) (hi : ∀ N, S (i.obj N) ↔ S' N)
    (hG : ∀ N, S ((G.obj N)⟦(-1 : ℤ)⟧) ↔ S' N) (hS' : ∀ N, ∃ n : ℕ, S' (N⟦(n : ℤ)⟧)) {M : D} {J : C}
    (hM : IsStoutIn ⊤ S' M → IsStoutIn ⊤ S (i.obj M)) {p : J ⟶ i.obj M}
    {δ : G.obj (F.obj (i.obj M)) ⟶ J⟦(1 : ℤ)⟧}
    (hJ : Triangle.mk p (adj.unit.app (i.obj M)) δ ∈ distTriang C) :
    IsStoutIn F.kernel S J ↔ IsStoutIn ⊤ S' M := by
  have : (i ⋙ F).Faithful := .of_iso h₁.symm
  have : (G ⋙ e).Faithful := .of_iso h₂.symm
  refine ⟨fun h ↦ ?_, fun h ↦ .of_distTriang_unit adj hS hJ (hM h) fun h' ↦ h.not_isZero ?_⟩
  · refine IsStoutIn.of_distTriang_unit_obj adj he hS (fun N ↦ (hi N).2)
      (fun N J p δ hT hJ ↦ ?_) hJ h
    obtain ⟨n, hn⟩ := hS' N
    exact prop_of_distTriang_unit_obj adj hS₁ (fun N ↦ (hi N).1) (fun N hN ↦ S.prop_of_iso
      ((shiftFunctor C (-1 : ℤ)).mapIso (G.mapIso (h₁.symm.app N))) ((hG N).2 hN)) n hn hT hJ
  · have : IsIso (adj.unit.app (i.obj M)) := (Triangle.isZero₁_iff_isIso₂ _ hJ).1 h'
    have h₃ : IsZero (M⟦(2 : ℤ)⟧) := (he M).of_iso (((shiftFunctor D (2 : ℤ)).mapIso
      (h₁.symm.app M) ≪≫ h₂.symm.app _) ≪≫ e.mapIso (asIso (adj.unit.app (i.obj M))).symm)
    exact ((shiftFunctor D (-2 : ℤ)).map_isZero h₃).of_iso
      ((shiftFunctorCompIsoId D (2 : ℤ) (-2) (by simp)).symm.app M)

end Fibre

end ComparisonTheorems.GeometricCanonicalBasis
