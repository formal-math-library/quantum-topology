import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Exact triangles from commutative squares

A commutative square with the corners `Q`, `X`, `Y` and `N` in a triangulated category is homotopy
cartesian if it gives an exact triangle `Q ⟶ X ⊞ Y ⟶ N ⟶ Q⟦1⟧`. This is the form in which we use
the Mayer-Vietoris sequence.

## Main results

* `exists_triangle_of_square`: a square gives an exact triangle if it does so locally.
* `map_triangle_of_square`: the image of the exact triangle under a functor.
* `isIso_biprod_desc_of_square`: the first corner is a sum if the other three are.
-/

open CategoryTheory Limits Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A complement of the first object of an exact triangle maps isomorphically to the third one. -/
theorem isIso_comp_of_distTriang {Q M C X Y : D} {f : Q ⟶ M} {g : M ⟶ C} {δ : C ⟶ Q⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g δ ∈ distTriang D) {j : Y ⟶ M} {p : M ⟶ X} {ε : X ⟶ Y⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk j p ε ∈ distTriang D) (h : IsIso (f ≫ p)) : IsIso (j ≫ g) := by
  have h₁ : δ = 0 := Triangle.mor₃_eq_zero_of_mono₁ _ hT (mono_of_mono f p)
  have h₂ : ε = 0 := by
    have : p ≫ ε = 0 := comp_distTriang_mor_zero₂₃ _ hT'
    rw [← cancel_epi (f ≫ p), Category.assoc, this, comp_zero, comp_zero]
  have h₃ : Mono j := Triangle.mono₁ _ hT' h₂
  have h₄ : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have h₅ : j ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ hT'
  refine isIso_of_yoneda_map_bijective _ fun W ↦ ⟨fun x y hxy ↦ sub_eq_zero.1 ?_, fun c ↦ ?_⟩
  · obtain ⟨z, hz⟩ : ∃ z, (x - y) ≫ j = z ≫ f := Triangle.coyoneda_exact₂ _ hT _ (by
      change ((x - y) ≫ j) ≫ g = 0
      rw [Preadditive.sub_comp, Preadditive.sub_comp, sub_eq_zero]
      simpa using hxy)
    have hz₀ : z ≫ f ≫ p = 0 := by rw [← reassoc_of% hz, h₅, comp_zero]
    rw [← cancel_mono j, hz, (cancel_mono (f ≫ p)).1 (hz₀.trans zero_comp.symm), zero_comp,
      zero_comp]
  · obtain ⟨m, rfl⟩ : ∃ m, c = m ≫ g := Triangle.coyoneda_exact₃ _ hT c (by
      change c ≫ δ = 0
      rw [h₁, comp_zero])
    obtain ⟨y, hy⟩ : ∃ y, m - (m ≫ p ≫ inv (f ≫ p)) ≫ f = y ≫ j :=
      Triangle.coyoneda_exact₂ _ hT' _ (by
        change (m - (m ≫ p ≫ inv (f ≫ p)) ≫ f) ≫ p = 0
        simp)
    refine ⟨y, ?_⟩
    change y ≫ j ≫ g = m ≫ g
    rw [← reassoc_of% hy]
    simp [h₄]

section Map

variable {D₁ : Type*} [Category* D₁] [Preadditive D₁] [HasShift D₁ ℤ] [HasZeroObject D₁]
  [∀ n : ℤ, (shiftFunctor D₁ n).Additive] [Pretriangulated D₁]

/-- Let `f` and `j` be the first morphisms of two exact triangles with the same second object. If a
functor takes `f` to a complement of `j`, then it takes a morphism `γ` from the third object of the
first triangle to an isomorphism if this is true for its restriction along `j`. -/
theorem isIso_map_of_distTriang (P : D ⥤ D₁) [P.CommShift ℤ] [P.IsTriangulated] {Q M C X Y N : D}
    {f : Q ⟶ M} {g : M ⟶ C} {δ : C ⟶ Q⟦(1 : ℤ)⟧} (hT : Triangle.mk f g δ ∈ distTriang D) {j : Y ⟶ M}
    {p : M ⟶ X} {ε : X ⟶ Y⟦(1 : ℤ)⟧} (hT' : Triangle.mk j p ε ∈ distTriang D) {γ : C ⟶ N}
    (h : IsIso (P.map (f ≫ p))) (h' : IsIso (P.map (j ≫ g ≫ γ))) : IsIso (P.map γ) := by
  have h₁ : Triangle.mk (P.map f) (P.map g) (P.map δ ≫ (P.commShiftIso (1 : ℤ)).hom.app Q) ∈
    distTriang D₁ := P.map_distinguished _ hT
  have h₂ : Triangle.mk (P.map j) (P.map p) (P.map ε ≫ (P.commShiftIso (1 : ℤ)).hom.app Y) ∈
    distTriang D₁ := P.map_distinguished _ hT'
  rw [P.map_comp] at h
  have := isIso_comp_of_distTriang h₁ h₂ h
  rw [P.map_comp, P.map_comp, ← Category.assoc] at h'
  exact IsIso.of_isIso_comp_left (P.map j ≫ P.map g) _

/-- The image of the exact triangle of a square. -/
theorem map_triangle_of_square {P : D ⥤ D₁} [P.CommShift ℤ] [P.IsTriangulated] {Q X Y N : D}
    {p : Q ⟶ X} {q : Q ⟶ Y} {a : X ⟶ N} {b : Y ⟶ N} {δ : N ⟶ Q⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (biprod.lift p q) (biprod.desc a (-b)) δ ∈ distTriang D) {X' Y' N' : D₁}
    (eX : P.obj X ≅ X') (eY : P.obj Y ≅ Y') (eN : P.obj N ≅ N') {a' : X' ⟶ N'} {b' : Y' ⟶ N'}
    (ha : P.map a ≫ eN.hom = eX.hom ≫ a') (hb : P.map b ≫ eN.hom = eY.hom ≫ b') :
    Triangle.mk (biprod.lift (P.map p ≫ eX.hom) (P.map q ≫ eY.hom)) (biprod.desc a' (-b'))
      (eN.inv ≫ P.map δ ≫ (P.commShiftIso (1 : ℤ)).hom.app Q) ∈ distTriang D₁ := by
  let f : P.obj (X ⊞ Y) ⟶ X' ⊞ Y' :=
    biprod.lift (P.map biprod.fst ≫ eX.hom) (P.map biprod.snd ≫ eY.hom)
  let g : X' ⊞ Y' ⟶ P.obj (X ⊞ Y) :=
    biprod.desc (eX.inv ≫ P.map biprod.inl) (eY.inv ≫ P.map biprod.inr)
  have hfg : f ≫ g = 𝟙 _ := by
    rw [biprod.lift_desc, Category.assoc, Category.assoc, eX.hom_inv_id_assoc, eY.hom_inv_id_assoc,
      ← P.map_comp, ← P.map_comp, ← P.map_add, biprod.total, P.map_id]
  have hgf : g ≫ f = 𝟙 _ := by
    have h {A B : D} (i : A ⟶ X ⊞ Y) (r : X ⊞ Y ⟶ B) : P.map i ≫ P.map r = P.map (i ≫ r) :=
      (P.map_comp _ _).symm
    refine biprod.hom_ext' _ _ (biprod.hom_ext _ _ ?_ ?_) (biprod.hom_ext _ _ ?_ ?_) <;>
      simp [f, g, reassoc_of% h]
  refine isomorphic_distinguished _ (P.map_distinguished _ hT) _
    (Triangle.isoMk _ _ (Iso.refl _) ⟨g, f, hgf, hfg⟩ eN.symm ?_ ?_ ?_)
  · change biprod.lift (P.map p ≫ eX.hom) (P.map q ≫ eY.hom) ≫ g = 𝟙 _ ≫ P.map (biprod.lift p q)
    rw [biprod.lift_desc, Category.assoc, Category.assoc, eX.hom_inv_id_assoc, eY.hom_inv_id_assoc,
      biprod.lift_eq, P.map_add, P.map_comp, P.map_comp, Category.id_comp]
  · change biprod.desc a' (-b') ≫ eN.inv = g ≫ P.map (biprod.desc a (-b))
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, Category.assoc, ← P.map_comp,
        biprod.inl_desc, Iso.comp_inv_eq, Category.assoc, ha, eX.inv_hom_id_assoc]
    · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc, Category.assoc, ← P.map_comp,
        biprod.inr_desc, Iso.comp_inv_eq, Category.assoc, P.map_neg, Preadditive.neg_comp, hb,
        Preadditive.comp_neg, eY.inv_hom_id_assoc]
  · exact (congrArg (_ ≫ ·) ((shiftFunctor D₁ (1 : ℤ)).map_id _)).trans (Category.comp_id _)

end Map

variable {D₁ D₂ : Type*} [Category* D₁] [Preadditive D₁] [HasShift D₁ ℤ] [HasZeroObject D₁]
  [∀ n : ℤ, (shiftFunctor D₁ n).Additive] [Pretriangulated D₁]
  [Category* D₂] [Preadditive D₂] [HasShift D₂ ℤ] [HasZeroObject D₂]
  [∀ n : ℤ, (shiftFunctor D₂ n).Additive] [Pretriangulated D₂]

/-- A commutative square gives an exact triangle if it does so locally. -/
theorem exists_triangle_of_square {P₁ : D ⥤ D₁} {P₂ : D ⥤ D₂} [P₁.CommShift ℤ] [P₁.IsTriangulated]
    [P₂.CommShift ℤ] [P₂.IsTriangulated] (hP : ∀ {K L : D} (f : K ⟶ L), IsIso (P₁.map f) →
      IsIso (P₂.map f) → IsIso f) {Q X Y N : D} {p : Q ⟶ X} {q : Q ⟶ Y} {a : X ⟶ N} {b : Y ⟶ N}
    (h : p ≫ a = q ≫ b) (hp : IsIso (P₁.map p)) (hb : IsIso (P₁.map b)) (hq : IsIso (P₂.map q))
    (ha : IsIso (P₂.map a)) :
    ∃ δ, Triangle.mk (biprod.lift p q) (biprod.desc a (-b)) δ ∈ distTriang D := by
  obtain ⟨C, g, δ, hT⟩ := distinguished_cocone_triangle (biprod.lift p q)
  obtain ⟨γ, hγ⟩ : ∃ γ, biprod.desc a (-b) = g ≫ γ := Triangle.yoneda_exact₂ _ hT _ (by
    change biprod.lift p q ≫ biprod.desc a (-b) = 0
    simp [h])
  have hT₁ : Triangle.mk (biprod.inl : X ⟶ X ⊞ Y) biprod.snd (0 : Y ⟶ X⟦(1 : ℤ)⟧) ∈ distTriang D :=
    binaryBiproductTriangle_distinguished X Y
  have hT₂ : Triangle.mk (biprod.inr : Y ⟶ X ⊞ Y) biprod.fst (0 : X ⟶ Y⟦(1 : ℤ)⟧) ∈
      distTriang D := by
    refine isomorphic_distinguished _ (binaryBiproductTriangle_distinguished Y X) _
      (Triangle.isoMk _ _ (Iso.refl _) (biprod.braiding X Y) (Iso.refl _) ?_ ?_ ?_)
    · change biprod.inr ≫ (biprod.braiding X Y).hom = 𝟙 Y ≫ biprod.inl
      exact biprod.hom_ext _ _ (by simp) (by simp)
    · change biprod.fst ≫ 𝟙 X = (biprod.braiding X Y).hom ≫ biprod.snd
      simp
    · exact zero_comp.trans comp_zero.symm
  have h₁ : IsIso (P₁.map γ) := isIso_map_of_distTriang P₁ hT hT₂ (by rwa [biprod.lift_fst]) (by
    rw [← hγ, biprod.inr_desc, P₁.map_neg]
    exact ⟨-inv (P₁.map b), by simp, by simp⟩)
  have h₂ : IsIso (P₂.map γ) := isIso_map_of_distTriang P₂ hT hT₁ (by rwa [biprod.lift_snd]) (by
    rwa [← hγ, biprod.inl_desc])
  have := hP γ h₁ h₂
  refine ⟨inv γ ≫ δ, isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (asIso γ).symm ?_ ?_ ?_)⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change biprod.desc a (-b) ≫ inv γ = 𝟙 _ ≫ g
    simp [hγ]
  · change (inv γ ≫ δ) ≫ (𝟙 Q)⟦(1 : ℤ)⟧' = inv γ ≫ δ
    simp

/-- Let `Q ⟶ X ⊞ Y ⟶ N ⟶ Q⟦1⟧` be the exact triangle of a square. If `v : L ⟶ Q` is an isomorphism
to `X` and to `Y`, and if `N` is the sum of `L` and `L⟦-1⟧`, then `Q` is the sum of `L` and
`L⟦-2⟧`. -/
theorem isIso_biprod_desc_of_square {L Q X Y N : D} {p : Q ⟶ X} {q : Q ⟶ Y} {a : X ⟶ N} {b : Y ⟶ N}
    {δ : N ⟶ Q⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (biprod.lift p q) (biprod.desc a (-b)) δ ∈ distTriang D) {v : L ⟶ Q}
    [IsIso (v ≫ p)] [IsIso (v ≫ q)] {d : L ⟶ N⟦(1 : ℤ)⟧}
    (hd : IsIso (biprod.desc ((v ≫ p ≫ a)⟦(1 : ℤ)⟧' ) d)) :
    IsIso (biprod.desc ((v⟦(1 : ℤ)⟧' )⟦(1 : ℤ)⟧' ) (d ≫ δ⟦(1 : ℤ)⟧' )) := by
  let S := shiftFunctor D (1 : ℤ)
  have h₀ : p ≫ a = q ≫ b := by
    have : biprod.lift p q ≫ biprod.desc a (-b) = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rwa [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero] at this
  have h₁ : a ≫ δ = 0 := by
    have : biprod.desc a (-b) ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hT
    simpa using biprod.inl ≫= this
  have h₁' : δ ≫ S.map p = 0 := by
    have : δ ≫ S.map (biprod.lift p q) = 0 := comp_distTriang_mor_zero₃₁ _ hT
    simpa [← Functor.map_comp] using this =≫ S.map biprod.fst
  have hT' := rot_of_distTriang _ (rot_of_distTriang _ (rot_of_distTriang _ hT))
  have h₂ {W : D} (f : W ⟶ S.obj (S.obj Q)) (hp : f ≫ S.map (S.map p) = 0)
      (hq : f ≫ S.map (S.map q) = 0) : ∃ g : W ⟶ S.obj N, f = g ≫ S.map δ := by
    obtain ⟨g, hg⟩ : ∃ g : W ⟶ S.obj N, f = g ≫ (-S.map δ) :=
      Triangle.coyoneda_exact₁ _ hT' f (by
        change f ≫ S.map (-S.map (biprod.lift p q)) = 0
        rw [biprod.lift_eq]
        simp [reassoc_of% hp, reassoc_of% hq])
    exact ⟨-g, by simpa using hg⟩
  have h₃ {W : D} (g : W ⟶ S.obj N) (hg : g ≫ S.map δ = 0) :
      ∃ (x : W ⟶ S.obj X) (y : W ⟶ S.obj Y), g = x ≫ S.map a - y ≫ S.map b := by
    obtain ⟨m, hm⟩ : ∃ m : W ⟶ S.obj (X ⊞ Y), g = m ≫ (-S.map (biprod.desc a (-b))) :=
      Triangle.coyoneda_exact₃ _ hT' g (by
        change g ≫ (-S.map δ) = 0
        rw [Preadditive.comp_neg, hg, neg_zero])
    refine ⟨-m ≫ S.map biprod.fst, -m ≫ S.map biprod.snd, ?_⟩
    rw [hm, biprod.desc_eq]
    simp
    abel
  let u := v ≫ p ≫ a
  have hu : v ≫ q ≫ b = u := by rw [← h₀]
  have h₄ : IsIso (S.map (S.map (v ≫ p))) := inferInstance
  have h₅ : IsIso (S.map (S.map (v ≫ q))) := inferInstance
  have h₆ {W : D} (x : W ⟶ S.obj L) (y : W ⟶ L) (h : x ≫ S.map u + y ≫ d = 0) : y = 0 := by
    have : biprod.lift x y ≫ biprod.desc (S.map u) d = 0 := by rw [biprod.lift_desc, h]
    have := (cancel_mono (biprod.desc (S.map u) d)).1 (this.trans zero_comp.symm)
    simpa using this =≫ biprod.snd
  have h₇ : Mono (S.map (S.map u)) := by
    have : S.map u = biprod.inl ≫ biprod.desc (S.map u) d := (biprod.inl_desc _ _).symm
    have : IsSplitMono (S.map u) := by
      rw [this]
      infer_instance
    infer_instance
  refine isIso_of_yoneda_map_bijective _ fun W ↦ ⟨fun x y hxy ↦ sub_eq_zero.1 ?_, fun f ↦ ?_⟩
  · set z := x - y
    have hz : z ≫ biprod.fst ≫ S.map (S.map v) + z ≫ biprod.snd ≫ d ≫ S.map δ = 0 := by
      rw [← Preadditive.comp_add, ← biprod.desc_eq, Preadditive.sub_comp, sub_eq_zero]
      exact hxy
    have hz₁ : z ≫ biprod.fst = 0 := by
      have := hz =≫ S.map (S.map p)
      rw [← cancel_mono (S.map (S.map (v ≫ p)))]
      simpa [← Functor.map_comp, h₁'] using this
    rw [reassoc_of% hz₁, zero_comp, zero_add] at hz
    obtain ⟨x', y', h⟩ := h₃ (z ≫ biprod.snd ≫ d) (by simpa using hz)
    refine biprod.hom_ext _ _ (by simpa using hz₁) ?_
    refine (h₆ (y' ≫ inv (S.map (v ≫ q)) - x' ≫ inv (S.map (v ≫ p))) _ ?_).trans zero_comp.symm
    have h₈ : inv (S.map (v ≫ p)) ≫ S.map u = S.map a := by
      rw [IsIso.inv_comp_eq, ← S.map_comp, Category.assoc]
    have h₉ : inv (S.map (v ≫ q)) ≫ S.map u = S.map b := by
      rw [IsIso.inv_comp_eq, ← S.map_comp, Category.assoc, hu]
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, Category.assoc, h₈, h₉, h]
    abel
  · obtain ⟨l, hl₀⟩ : ∃ l, l ≫ S.map (S.map (v ≫ p)) = f ≫ S.map (S.map p) :=
      ⟨f ≫ S.map (S.map p) ≫ inv (S.map (S.map (v ≫ p))), by simp only [Category.assoc,
        IsIso.inv_hom_id, Category.comp_id]⟩
    have hl : (f - l ≫ S.map (S.map v)) ≫ S.map (S.map p) = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, ← S.map_comp, ← S.map_comp, hl₀, sub_self]
    have hl' : (f - l ≫ S.map (S.map v)) ≫ S.map (S.map q) = 0 := by
      obtain ⟨l', hl'⟩ : ∃ l', l' ≫ S.map (S.map (v ≫ q)) =
          (f - l ≫ S.map (S.map v)) ≫ S.map (S.map q) :=
        ⟨(f - l ≫ S.map (S.map v)) ≫ S.map (S.map q) ≫ inv (S.map (S.map (v ≫ q))), by
          simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
      have h : l' ≫ S.map (S.map u) = 0 := by
        rw [← hu, ← Category.assoc, S.map_comp _ b, S.map_comp, reassoc_of% hl', ← S.map_comp,
          ← S.map_comp, ← h₀, S.map_comp, S.map_comp, reassoc_of% hl, zero_comp]
      rw [← hl', (cancel_mono (S.map (S.map u))).1 (h.trans zero_comp.symm), zero_comp]
    obtain ⟨n, hn⟩ := h₂ _ hl hl'
    obtain ⟨m, rfl⟩ : ∃ m, n = m ≫ biprod.desc (S.map u) d :=
      ⟨n ≫ inv (biprod.desc (S.map u) d), by simp⟩
    refine ⟨biprod.lift l (m ≫ biprod.snd), ?_⟩
    have h₈ : S.map u ≫ S.map δ = 0 := by
      rw [← S.map_comp, Category.assoc, Category.assoc, h₁, comp_zero, comp_zero, S.map_zero]
    have h₉ : (m ≫ biprod.desc (S.map u) d) ≫ S.map δ = (m ≫ biprod.snd) ≫ d ≫ S.map δ := by
      rw [biprod.desc_eq, Category.assoc, Preadditive.add_comp, Category.assoc, h₈, comp_zero,
        zero_add, Category.assoc, Category.assoc]
    change biprod.lift l (m ≫ biprod.snd) ≫ biprod.desc (S.map (S.map v)) (d ≫ S.map δ) = f
    rw [biprod.lift_desc, ← h₉, ← hn, add_sub_cancel]

end ComparisonTheorems.GeometricCanonicalBasis
