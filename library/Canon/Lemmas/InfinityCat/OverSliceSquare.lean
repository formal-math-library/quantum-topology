import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.StronglyInitialExtension
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Filling the square of a cocone in a fat slice

A cocone with values in a fat slice `C // t` is a square of maps into `C`: one side is the
diagram, the opposite corner is constant at `t`.  Such a square on a simplicial set `Z`, given on
a simplicial subset `A` together with its side at the cocone in `C`, is filled in four steps:
the triangle below the diagonal by an inner horn, the triangle above it by a path starting at a
strongly initial vertex of the slice of `C`, the two diagonals are matched by an inner horn of
dimension `3`, and the two triangles are glued.

The simplices of a product are written as tuples; `r` is the direction of the slice and `s` that
of the cocone.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The minimum `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`. -/
def minOne : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  mapOfPair ⟨fun x ↦ min x.1 x.2, fun _ _ h ↦ min_le_min h.1 h.2⟩

/-- A simplex of `Δ[1]` all of whose vertices are `i` is constant. -/
theorem eq_endSimplex {m : ℕ} {w : (Δ[1] : SSet.{u}) _⦋m⦌} {i : Fin 2} (h : ∀ k, w k = i) :
    w = endSimplex (op ⦋m⦌) i :=
  stdSimplex.ext _ _ fun k ↦ h k

variable {K Y Z C : SSet.{u}} [Quasicategory C] {t : Y ⟶ C} {p₀ : K ⟶ C}
  {P : (K ⊗ Y) ⊗ Δ[1] ⟶ C} {A : Z.Subcomplex}
  {H : (((K ⊗ (A : SSet.{u})) ⊗ Δ[1]) ⊗ Y) ⊗ Δ[1] ⟶ C}

/-- The triangle below the diagonal. -/
theorem exists_lowerTriangle
    (hP : ∀ d k y, P.app d ((k, y), endSimplex d 1) = t.app d y)
    (hH₀ : ∀ d k a y r, H.app d ((((k, a), endSimplex d 0), y), r) = P.app d ((k, y), r))
    (hH₁ : ∀ d k a y s, H.app d ((((k, a), s), y), endSimplex d 1) = t.app d y) :
    ∃ T : ((K ⊗ Z) ⊗ Y) ⊗ Δ[2] ⟶ C,
      (∀ d k (a : (A : SSet.{u}).obj d) y (w : (Δ[2] : SSet.{u}).obj d),
        T.app d (((k, a.1), y), w) = H.app d ((((k, a), (stdSimplex.map (SimplexCategory.σ 0)).app d w),
          y), (stdSimplex.map (SimplexCategory.σ 1)).app d w)) ∧
      (∀ d k z y (w : (Δ[2] : SSet.{u}).obj d),
        w ∈ (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).obj d →
          T.app d (((k, z), y), w) =
            P.app d ((k, y), (stdSimplex.map (SimplexCategory.σ 1)).app d w)) ∧
      ∀ d k z y (w : (Δ[2] : SSet.{u}).obj d),
        w ∈ (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj d →
          T.app d (((k, z), y), w) = t.app d y := by
  let M : SSet.{u} := (K ⊗ Z) ⊗ Y
  let AM : M.Subcomplex := A.preimage (fst _ Y ≫ snd K Z)
  let PA : (M ⊗ Δ[2]).Subcomplex := AM.preimage (fst M Δ[2])
  let P₀₁ : (M ⊗ Δ[2]).Subcomplex :=
    (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).preimage (snd M Δ[2])
  let P₁₂ : (M ⊗ Δ[2]).Subcomplex :=
    (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).preimage (snd M Δ[2])
  let πA : (PA : SSet.{u}) ⟶ (A : SSet.{u}) :=
    Subcomplex.lift (PA.ι ≫ fst _ _ ≫ fst _ Y ≫ snd K Z) (by
      rintro d _ ⟨x, rfl⟩
      exact x.2)
  let fA : (PA : SSet.{u}) ⟶ C := CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (PA.ι ≫ fst _ _ ≫ fst _ Y ≫ fst K Z) πA)
      (PA.ι ≫ snd _ _ ≫ stdSimplex.map (SimplexCategory.σ 0)))
    (PA.ι ≫ fst _ _ ≫ snd _ Y)) (PA.ι ≫ snd _ _ ≫ stdSimplex.map (SimplexCategory.σ 1)) ≫ H
  let f₀₁ : M ⊗ Δ[2] ⟶ C := CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ Y ≫ fst K Z) (fst _ _ ≫ snd _ Y))
    (snd _ _ ≫ stdSimplex.map (SimplexCategory.σ 1)) ≫ P
  let f₁₂ : M ⊗ Δ[2] ⟶ C := fst _ _ ≫ snd _ Y ≫ t
  have hr : ∀ (m : ℕ) (w : (Δ[2] : SSet.{u}) _⦋m⦌),
      w ∈ (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) →
        (stdSimplex.map (SimplexCategory.σ 1)).app _ w = endSimplex (op ⦋m⦌) 1 := fun m w hw ↦
    eq_endSimplex fun j ↦ by
      have := (stdSimplex.mem_face_iff _ w).1 hw j
      change Fin.predAbove 1 (w j) = 1
      generalize w j = i at this
      fin_cases i <;> simp_all <;> rfl
  have hs : ∀ (m : ℕ) (w : (Δ[2] : SSet.{u}) _⦋m⦌),
      w ∈ (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) →
        (stdSimplex.map (SimplexCategory.σ 0)).app _ w = endSimplex (op ⦋m⦌) 0 := fun m w hw ↦
    eq_endSimplex fun j ↦ by
      have := (stdSimplex.mem_face_iff _ w).1 hw j
      change Fin.predAbove 0 (w j) = 0
      generalize w j = i at this
      fin_cases i <;> simp_all
  obtain ⟨g, hg₀₁, hg₁₂⟩ := exists_glue P₀₁ P₁₂ (P₀₁ ⊔ P₁₂) le_rfl (P₀₁.ι ≫ f₀₁)
    (P₁₂.ι ≫ f₁₂) (by
      rintro ⟨⟨m⟩⟩ ⟨⟨⟨k, z⟩, y⟩, w⟩ _ h₂
      change P.app _ ((k, y), (stdSimplex.map (SimplexCategory.σ 1)).app _ w) = t.app _ y
      rw [hr m w h₂]
      exact hP _ k y)
  have hhorn : ∀ (d : SimplexCategoryᵒᵖ) (w : (Δ[2] : SSet.{u}).obj d),
      w ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj d →
        w ∈ (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).obj d ∨
        w ∈ (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj d := by
    intro d w hw
    rw [← horn₂₁.sq.sup_eq] at hw
    exact hw
  obtain ⟨F, hFA, hF⟩ := exists_glue PA (P₀₁ ⊔ P₁₂) (AM.unionProd Λ[2, 1]) (by
      intro d x hx
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with h | h
      · exact Or.inr ((hhorn d x.2 h).imp id id)
      · exact Or.inl h) fA g (by
    rintro ⟨⟨m⟩⟩ ⟨⟨⟨k, z⟩, y⟩, w⟩ hA hB
    rcases id hB with h | h
    · refine Eq.trans ?_ (hg₀₁ _ _ hB h).symm
      change H.app _ ((((k, ⟨z, hA⟩), (stdSimplex.map (SimplexCategory.σ 0)).app _ w), y),
        (stdSimplex.map (SimplexCategory.σ 1)).app _ w) = P.app _ ((k, y), _)
      rw [hs m w h]
      exact hH₀ _ _ _ _ _
    · refine Eq.trans ?_ (hg₁₂ _ _ hB h).symm
      change H.app _ ((((k, ⟨z, hA⟩), (stdSimplex.map (SimplexCategory.σ 0)).app _ w), y),
        (stdSimplex.map (SimplexCategory.σ 1)).app _ w) = t.app _ y
      rw [hr m w h]
      exact hH₁ _ _ _ _ _)
  obtain ⟨T, hT⟩ := exists_inner_extension (innerAnodyneExtensions_unionProd_ι AM
    (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex)
    (innerAnodyneExtensions.horn_ι (by decide) (by decide))) F
  have hmem : ∀ (d : SimplexCategoryᵒᵖ) (x : (M ⊗ Δ[2]).obj d)
      (hx : x ∈ (AM.unionProd Λ[2, 1]).obj d), T.app d x = F.app d ⟨x, hx⟩ :=
    fun d x hx ↦ congrArg (fun φ ↦ φ.app d ⟨x, hx⟩) hT
  have h₀₁le : (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex) ≤ Λ[2, 1] :=
    horn₂₁.sq.le₂₄
  have h₁₂le : (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex) ≤ Λ[2, 1] :=
    horn₂₁.sq.le₃₄
  refine ⟨T, fun d k a y w ↦ ?_, fun d k z y w hw ↦ ?_, fun d k z y w hw ↦ ?_⟩
  · have hq : (((k, a.1), y), w) ∈ (AM.unionProd Λ[2, 1]).obj d :=
      (Subcomplex.mem_unionProd_iff AM Λ[2, 1] _).2 (Or.inr a.2)
    exact (hmem d (((k, a.1), y), w) hq).trans (hFA d (((k, a.1), y), w) hq a.2)
  · have hq : (((k, z), y), w) ∈ (AM.unionProd Λ[2, 1]).obj d :=
      (Subcomplex.mem_unionProd_iff AM Λ[2, 1] _).2 (Or.inl (h₀₁le _ hw))
    exact (hmem d (((k, z), y), w) hq).trans
      ((hF d (((k, z), y), w) hq (Or.inl hw)).trans
        (hg₀₁ d (((k, z), y), w) (Or.inl hw) hw))
  · have hq : (((k, z), y), w) ∈ (AM.unionProd Λ[2, 1]).obj d :=
      (Subcomplex.mem_unionProd_iff AM Λ[2, 1] _).2 (Or.inl (h₁₂le _ hw))
    exact (hmem d (((k, z), y), w) hq).trans
      ((hF d (((k, z), y), w) hq (Or.inr hw)).trans
        (hg₁₂ d (((k, z), y), w) (Or.inr hw) hw))

omit [Quasicategory C] in
/-- The triangle above the diagonal: a path from the given vertices of the slice of `C` to the
diagonal. -/
theorem exists_upperPath {U : (K ⊗ Z) ⊗ Δ[1] ⟶ C} {v : Z ⟶ C}
    {hU₀ : ι₀ ≫ U = fst K Z ≫ p₀} {hU₁ : ι₁ ≫ U = snd K Z ≫ v}
    {ga : ((A : SSet.{u}) ⊗ Y) ⊗ Δ[1] ⟶ C} {T : ((K ⊗ Z) ⊗ Y) ⊗ Δ[2] ⟶ C}
    {x : (altSlice p₀) _⦋0⦌} (hx : IsStronglyInitial x)
    (hu : ∀ (m : ℕ) (z : Z _⦋m⦌), z ∉ A.obj (op ⦋m⦌) →
      (altSlice.lift U v hU₀ hU₁).app _ (Z.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op z) = x)
    (hP : ∀ d k y, P.app d ((k, y), endSimplex d 0) = p₀.app d k)
    (hH₀ : ∀ d k a y r, H.app d ((((k, a), endSimplex d 0), y), r) = P.app d ((k, y), r))
    (hH₁ : ∀ d k a y r, H.app d ((((k, a), endSimplex d 1), y), r) = ga.app d ((a, y), r))
    (hH₂ : ∀ d k (a : (A : SSet.{u}).obj d) y s,
      H.app d ((((k, a), s), y), endSimplex d 0) = U.app d ((k, a.1), s))
    (hga₀ : ∀ d (a : (A : SSet.{u}).obj d) y, ga.app d ((a, y), endSimplex d 0) = v.app d a.1)
    (hga₁ : ∀ d a y, ga.app d ((a, y), endSimplex d 1) = t.app d y)
    (hT : ∀ d k (a : (A : SSet.{u}).obj d) y (w : (Δ[2] : SSet.{u}).obj d),
      T.app d (((k, a.1), y), w) = H.app d ((((k, a), (stdSimplex.map (SimplexCategory.σ 0)).app d w),
        y), (stdSimplex.map (SimplexCategory.σ 1)).app d w))
    (hT₀₁ : ∀ d k z y (w : (Δ[2] : SSet.{u}).obj d),
      w ∈ (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).obj d →
        T.app d (((k, z), y), w) =
          P.app d ((k, y), (stdSimplex.map (SimplexCategory.σ 1)).app d w))
    (hT₁₂ : ∀ d k z y (w : (Δ[2] : SSet.{u}).obj d),
      w ∈ (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj d →
        T.app d (((k, z), y), w) = t.app d y) :
    ∃ (Φ : (K ⊗ ((Z ⊗ Y) ⊗ Δ[1])) ⊗ Δ[1] ⟶ C) (φ : (Z ⊗ Y) ⊗ Δ[1] ⟶ C),
      (∀ d k q, Φ.app d ((k, q), endSimplex d 0) = p₀.app d k) ∧
      (∀ d k q, Φ.app d ((k, q), endSimplex d 1) = φ.app d q) ∧
      (∀ d k z y c, Φ.app d ((k, ((z, y), endSimplex d 0)), c) = U.app d ((k, z), c)) ∧
      (∀ d k z y c, Φ.app d ((k, ((z, y), endSimplex d 1)), c) =
        T.app d (((k, z), y), (stdSimplex.map (SimplexCategory.δ 1)).app d c)) ∧
      (∀ d k (a : (A : SSet.{u}).obj d) y e c, Φ.app d ((k, ((a.1, y), e)), c) =
        H.app d ((((k, a), c), y), minOne.app d (e, c))) ∧
      (∀ d z y, φ.app d ((z, y), endSimplex d 0) = v.app d z) ∧
      (∀ d z y, φ.app d ((z, y), endSimplex d 1) = t.app d y) ∧
      ∀ d (a : (A : SSet.{u}).obj d) y e, φ.app d ((a.1, y), e) = ga.app d ((a, y), e) := by
  let N : SSet.{u} := Z ⊗ Y
  let AN : N.Subcomplex := A.preimage (fst Z Y)
  let πA : (AN : SSet.{u}) ⟶ (A : SSet.{u}) :=
    Subcomplex.lift (AN.ι ≫ fst Z Y) (by rintro d _ ⟨x, rfl⟩; exact x.2)
  have hmin₁ : ∀ (d : SimplexCategoryᵒᵖ) (e : (Δ[1] : SSet.{u}).obj d),
      minOne.app d (e, endSimplex d 1) = e := by
    rintro ⟨⟨m⟩⟩ e
    refine stdSimplex.ext _ _ fun k ↦ ?_
    change min (e k) 1 = e k
    exact min_eq_left (Fin.le_last _)
  have hmin₁' : ∀ (d : SimplexCategoryᵒᵖ) (e : (Δ[1] : SSet.{u}).obj d),
      minOne.app d (endSimplex d 1, e) = e := by
    rintro ⟨⟨m⟩⟩ e
    refine stdSimplex.ext _ _ fun k ↦ ?_
    change min 1 (e k) = e k
    exact min_eq_right (Fin.le_last _)
  have hmin₀' : ∀ (d : SimplexCategoryᵒᵖ) (e : (Δ[1] : SSet.{u}).obj d),
      minOne.app d (endSimplex d 0, e) = endSimplex d 0 := by
    rintro ⟨⟨m⟩⟩ e
    exact eq_endSimplex fun k ↦ min_eq_left (Fin.zero_le _)
  have hmin₀ : ∀ (d : SimplexCategoryᵒᵖ) (e : (Δ[1] : SSet.{u}).obj d),
      minOne.app d (e, endSimplex d 0) = endSimplex d 0 := by
    rintro ⟨⟨m⟩⟩ e
    exact eq_endSimplex fun k ↦ min_eq_right (Fin.zero_le _)
  have hδ₁ : ∀ (d : SimplexCategoryᵒᵖ) (c : (Δ[1] : SSet.{u}).obj d),
      (stdSimplex.map (SimplexCategory.σ 0)).app d
          ((stdSimplex.map (SimplexCategory.δ 1)).app d c) = c ∧
      (stdSimplex.map (SimplexCategory.σ 1)).app d
          ((stdSimplex.map (SimplexCategory.δ 1)).app d c) = c := by
    rintro ⟨⟨m⟩⟩ c
    constructor <;> refine stdSimplex.ext _ _ fun k ↦ ?_
    · change Fin.predAbove 0 (Fin.succAbove 1 (c k)) = c k
      generalize c k = i
      fin_cases i <;> rfl
    · change Fin.predAbove 1 (Fin.succAbove 1 (c k)) = c k
      generalize c k = i
      fin_cases i <;> rfl
  let D : (K ⊗ N) ⊗ Δ[1] ⟶ C := CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (fst _ _ ≫ fst K N) (fst _ _ ≫ snd K N ≫ fst Z Y))
      (fst _ _ ≫ snd K N ≫ snd Z Y))
    (snd _ _ ≫ stdSimplex.map (SimplexCategory.δ 1)) ≫ T
  have hD₀ : ι₀ ≫ D = fst K N ≫ p₀ := by
    ext ⟨⟨m⟩⟩ ⟨k, z, y⟩
    change T.app _ (((k, z), y), (stdSimplex.map (SimplexCategory.δ 1)).app _
      (endSimplex (op ⦋m⦌) 0)) = p₀.app _ k
    rw [hT₀₁ _ _ _ _ _ ((stdSimplex.mem_face_iff _ _).2 fun j ↦ by
      change Fin.succAbove (1 : Fin 3) 0 ∈ _
      decide), (hδ₁ _ _).2]
    exact hP _ k y
  have hD₁ : ι₁ ≫ D = snd K N ≫ snd Z Y ≫ t := by
    ext ⟨⟨m⟩⟩ ⟨k, z, y⟩
    exact hT₁₂ _ k z y _ ((stdSimplex.mem_face_iff _ _).2 fun j ↦ by
      change Fin.succAbove (1 : Fin 3) 1 ∈ _
      decide)
  let Gc : (K ⊗ ((AN : SSet.{u}) ⊗ Δ[1])) ⊗ Δ[1] ⟶ C := CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (fst _ _ ≫ fst K _) (fst _ _ ≫ snd K _ ≫ fst _ _ ≫ πA))
      (snd _ _)) (fst _ _ ≫ snd K _ ≫ fst _ _ ≫ AN.ι ≫ snd Z Y))
    (CartesianMonoidalCategory.lift (fst _ _ ≫ snd K _ ≫ snd _ _) (snd _ _) ≫ minOne) ≫ H
  let gv : (AN : SSet.{u}) ⊗ Δ[1] ⟶ C := CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _ ≫ πA) (fst _ _ ≫ AN.ι ≫ snd Z Y)) (snd _ _) ≫ ga
  have hG₀ : ι₀ ≫ Gc = fst K _ ≫ p₀ := by
    ext d ⟨k, ⟨⟨⟨z, y⟩, hz⟩, e⟩⟩
    change H.app d ((((k, ⟨z, hz⟩), endSimplex d 0), y), minOne.app d (e, endSimplex d 0)) =
      p₀.app d k
    rw [hmin₀]
    exact (hH₀ d k _ y _).trans (hP d k y)
  have hG₁ : ι₁ ≫ Gc = snd K _ ≫ gv := by
    ext d ⟨k, ⟨⟨⟨z, y⟩, hz⟩, e⟩⟩
    change H.app d ((((k, ⟨z, hz⟩), endSimplex d 1), y), minOne.app d (e, endSimplex d 1)) =
      ga.app d ((⟨z, hz⟩, y), e)
    rw [hmin₁]
    exact hH₁ d k _ y e
  obtain ⟨f, hf₀, hf₁, hf⟩ := exists_glueEnds AN (altSlice.lift Gc gv hG₀ hG₁)
    (fst Z Y ≫ altSlice.lift U v hU₀ hU₁) (altSlice.lift D (snd Z Y ≫ t) hD₀ hD₁) (by
      rw [← Category.assoc AN.ι, altSlice.comp_lift, altSlice.comp_lift]
      congr 1
      · ext d ⟨⟨k, ⟨⟨z, y⟩, hz⟩⟩, c⟩
        change H.app d ((((k, ⟨z, hz⟩), c), y), minOne.app d (endSimplex d 0, c)) =
          U.app d ((k, z), c)
        rw [hmin₀']
        exact hH₂ d k _ y c
      · ext d ⟨⟨z, y⟩, hz⟩
        exact hga₀ d ⟨z, hz⟩ y) (by
      rw [altSlice.comp_lift, altSlice.comp_lift]
      congr 1
      · ext d ⟨⟨k, ⟨⟨z, y⟩, hz⟩⟩, c⟩
        change H.app d ((((k, ⟨z, hz⟩), c), y), minOne.app d (endSimplex d 1, c)) =
          T.app d (((k, z), y), (stdSimplex.map (SimplexCategory.δ 1)).app d c)
        rw [hmin₁', hT d k ⟨z, hz⟩, (hδ₁ d c).1, (hδ₁ d c).2]
      · ext d ⟨⟨z, y⟩, hz⟩
        exact hga₁ d ⟨z, hz⟩ y)
  have hend : ∀ (d : SimplexCategoryᵒᵖ) (q : N.obj d) (i : Fin 2),
      (q, endSimplex d i) ∈ (AN.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d :=
    fun d q i ↦ (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  obtain ⟨F, hF⟩ := hx.exists_extension (AN.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex))
    (fun b ↦ (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ])))
    f (fun m b _ hb ↦ by
      obtain ⟨⟨z, y⟩, e⟩ := b
      have he : ∀ k, (∀ j, e j = k) → False := fun k hk ↦ hb ((Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inl ((mem_boundary_iff_notMem_range e).2 ⟨1 - k, by
          rintro ⟨j, hj⟩
          have key : ∀ i : Fin 2, i ≠ 1 - i := by decide
          exact key k ((hk j).symm.trans hj)⟩)))
      have hz : z ∉ A.obj _ := fun h ↦ hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
      have he₀ : e 0 = 0 := by
        by_contra h
        refine he 1 fun j ↦ Fin.eq_one_of_ne_zero _ fun hj ↦ h ?_
        exact le_antisymm
          (((stdSimplex.objEquiv e).toOrderHom.monotone (Fin.zero_le j)).trans_eq hj)
          (Fin.zero_le _)
      refine (hf₀ _ _ (eq_endSimplex fun j ↦ ?_)).trans (hu _ z hz)
      rw [Subsingleton.elim (α := Fin 1) j 0]
      exact he₀)
  have hF' : ∀ d q (hq : q ∈ (AN.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d),
      F.app d q = f.app d ⟨q, hq⟩ := fun d q hq ↦ congrArg (fun φ ↦ φ.app d ⟨q, hq⟩) hF
  have e₀ : ι₀ ≫ F = fst Z Y ≫ altSlice.lift U v hU₀ hU₁ := by
    ext d q
    exact (hF' d _ (hend d q 0)).trans (hf₀ d _ rfl)
  have e₁ : ι₁ ≫ F = altSlice.lift D (snd Z Y ≫ t) hD₀ hD₁ := by
    ext d q
    exact (hF' d _ (hend d q 1)).trans (hf₁ d _ rfl)
  have eA : (AN.ι ▷ Δ[1]) ≫ F = altSlice.lift Gc gv hG₀ hG₁ := by
    ext d q
    exact (hF' d _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr q.1.2))).trans (hf d _ q.1.2)
  obtain ⟨Φ, φ, hΦ₀, hΦ₁, rfl⟩ := altSlice.exists_lift_eq F
  rw [altSlice.comp_lift, altSlice.comp_lift] at e₀
  rw [altSlice.comp_lift] at e₁ eA
  obtain ⟨e₀, e₀'⟩ := altSlice.eq_of_lift_eq e₀
  obtain ⟨e₁, e₁'⟩ := altSlice.eq_of_lift_eq e₁
  obtain ⟨eA, eA'⟩ := altSlice.eq_of_lift_eq eA
  exact ⟨Φ, φ, fun d k q ↦ congrArg (fun f ↦ f.app d (k, q)) hΦ₀,
    fun d k q ↦ congrArg (fun f ↦ f.app d (k, q)) hΦ₁,
    fun d k z y c ↦ congrArg (fun f ↦ f.app d ((k, (z, y)), c)) e₀,
    fun d k z y c ↦ congrArg (fun f ↦ f.app d ((k, (z, y)), c)) e₁,
    fun d k a y e c ↦ congrArg (fun f ↦ f.app d ((k, (⟨(a.1, y), a.2⟩, e)), c)) eA,
    fun d z y ↦ congrArg (fun f ↦ f.app d (z, y)) e₀',
    fun d z y ↦ congrArg (fun f ↦ f.app d (z, y)) e₁',
    fun d a y e ↦ congrArg (fun f ↦ f.app d (⟨(a.1, y), a.2⟩, e)) eA'⟩


/-- The triangle below the diagonal, changed so that its diagonal is that of the triangle
above. -/
theorem exists_matchingTriangle {T : ((K ⊗ Z) ⊗ Y) ⊗ Δ[2] ⟶ C}
    {Φ : (K ⊗ ((Z ⊗ Y) ⊗ Δ[1])) ⊗ Δ[1] ⟶ C}
    (hP : ∀ d k y, P.app d ((k, y), endSimplex d 0) = p₀.app d k)
    (hT : ∀ d k (a : (A : SSet.{u}).obj d) y (w : (Δ[2] : SSet.{u}).obj d),
      T.app d (((k, a.1), y), w) = H.app d ((((k, a), (stdSimplex.map (SimplexCategory.σ 0)).app d w),
        y), (stdSimplex.map (SimplexCategory.σ 1)).app d w))
    (hT₀₁ : ∀ d k z y (w : (Δ[2] : SSet.{u}).obj d),
      w ∈ (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).obj d →
        T.app d (((k, z), y), w) =
          P.app d ((k, y), (stdSimplex.map (SimplexCategory.σ 1)).app d w))
    (hT₁₂ : ∀ d k z y (w : (Δ[2] : SSet.{u}).obj d),
      w ∈ (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj d →
        T.app d (((k, z), y), w) = t.app d y)
    (hΦ₀ : ∀ d k q, Φ.app d ((k, q), endSimplex d 0) = p₀.app d k)
    (hΦ₁ : ∀ d k z y c, Φ.app d ((k, ((z, y), endSimplex d 1)), c) =
      T.app d (((k, z), y), (stdSimplex.map (SimplexCategory.δ 1)).app d c))
    (hΦA : ∀ d k (a : (A : SSet.{u}).obj d) y e c, Φ.app d ((k, ((a.1, y), e)), c) =
      H.app d ((((k, a), c), y), minOne.app d (e, c))) :
    ∃ S : ((K ⊗ Z) ⊗ Y) ⊗ Δ[2] ⟶ C,
      (∀ d k (a : (A : SSet.{u}).obj d) y (w : (Δ[2] : SSet.{u}).obj d),
        S.app d (((k, a.1), y), w) = H.app d ((((k, a), (stdSimplex.map (SimplexCategory.σ 0)).app d w),
          y), (stdSimplex.map (SimplexCategory.σ 1)).app d w)) ∧
      (∀ d k z y (w : (Δ[2] : SSet.{u}).obj d),
        w ∈ (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).obj d →
          S.app d (((k, z), y), w) =
            P.app d ((k, y), (stdSimplex.map (SimplexCategory.σ 1)).app d w)) ∧
      (∀ d k z y (w : (Δ[2] : SSet.{u}).obj d),
        w ∈ (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj d →
          S.app d (((k, z), y), w) = t.app d y) ∧
      ∀ d k z y (w : (Δ[2] : SSet.{u}).obj d),
        w ∈ (stdSimplex.face {0, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj d →
          S.app d (((k, z), y), w) =
            Φ.app d ((k, ((z, y), (stdSimplex.map (SimplexCategory.σ 0)).app d w)),
              (stdSimplex.map (SimplexCategory.σ 0)).app d w) := by
  let M : SSet.{u} := (K ⊗ Z) ⊗ Y
  let AM : M.Subcomplex := A.preimage (fst _ Y ≫ snd K Z)
  let Bot : (Δ[3] : SSet.{u}).Subcomplex := stdSimplex.face {0, 1, 2} ⊔ stdSimplex.face {1, 2, 3}
  let L : (M ⊗ Δ[3]).Subcomplex := AM.preimage (fst M Δ[3]) ⊔ Bot.preimage (snd M Δ[3])
  let R : (M ⊗ Δ[3]).Subcomplex :=
    (stdSimplex.face {0, 1, 3} : (Δ[3] : SSet.{u}).Subcomplex).preimage (snd M Δ[3])
  let eMap : (Δ[3] : SSet.{u}) ⟶ Δ[1] :=
    stdSimplex.map (SimplexCategory.σ 1 ≫ SimplexCategory.σ 1)
  let cMap : (Δ[3] : SSet.{u}) ⟶ Δ[1] :=
    stdSimplex.map (SimplexCategory.σ 0 ≫ SimplexCategory.σ 1)
  let low : M ⊗ Δ[3] ⟶ C := (M ◁ stdSimplex.map (SimplexCategory.σ 0)) ≫ T
  let up : M ⊗ Δ[3] ⟶ C := CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ Y ≫ fst K Z) (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ Y ≫ snd K Z) (fst _ _ ≫ snd _ Y))
      (snd _ _ ≫ eMap))) (snd _ _ ≫ cMap) ≫ Φ
  have hhorn : ∀ (d : SimplexCategoryᵒᵖ) (w : (Δ[3] : SSet.{u}).obj d),
      w ∈ (Λ[3, 1] : (Δ[3] : SSet.{u}).Subcomplex).obj d →
        w ∈ Bot.obj d ∨ w ∈ (stdSimplex.face {0, 1, 3} : (Δ[3] : SSet.{u}).Subcomplex).obj d := by
    rintro ⟨⟨m⟩⟩ w hw
    have h₀ : ∀ i : Fin 4, i ≠ 0 → i ∈ ({1, 2, 3} : Finset (Fin 4)) := by decide
    have h₂ : ∀ i : Fin 4, i ≠ 2 → i ∈ ({0, 1, 3} : Finset (Fin 4)) := by decide
    have h₃ : ∀ i : Fin 4, i ≠ 3 → i ∈ ({0, 1, 2} : Finset (Fin 4)) := by decide
    obtain ⟨j, hj, hjw⟩ := (mem_horn_iff_notMem_range w 1).1 hw
    have hne : ∀ k, w k ≠ j := fun k hk ↦ hjw ⟨k, hk⟩
    fin_cases j
    · exact Or.inl (Or.inr ((stdSimplex.mem_face_iff _ w).2 fun k ↦ h₀ _ (hne k)))
    · exact absurd rfl hj
    · exact Or.inr ((stdSimplex.mem_face_iff _ w).2 fun k ↦ h₂ _ (hne k))
    · exact Or.inl (Or.inl ((stdSimplex.mem_face_iff _ w).2 fun k ↦ h₃ _ (hne k)))
  obtain ⟨F, hFL, hFR⟩ := exists_glue L R (AM.unionProd Λ[3, 1]) (by
    intro d x hx
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with h | h
    · exact (hhorn d x.2 h).imp Or.inr id
    · exact Or.inl (Or.inl h)) (L.ι ≫ low) (R.ι ≫ up) (by
    rintro ⟨⟨m⟩⟩ ⟨⟨⟨k, z⟩, y⟩, w⟩ hL hR
    change T.app _ (((k, z), y), (stdSimplex.map (SimplexCategory.σ 0)).app _ w) =
      Φ.app _ ((k, ((z, y), eMap.app _ w)), cMap.app _ w)
    have h013 : ∀ i : Fin 4, i ∈ ({0, 1, 3} : Finset (Fin 4)) → i = 0 ∨ i = 1 ∨ i = 3 := by
      decide
    have hw : ∀ j, w j = 0 ∨ w j = 1 ∨ w j = 3 := fun j ↦
      h013 _ ((stdSimplex.mem_face_iff _ w).1 hR j)
    rcases hL with hz | hw' | hw'
    · refine ((hT _ k ⟨z, hz⟩ y _).trans ?_).trans (hΦA _ k ⟨z, hz⟩ y _ _).symm
      refine congrArg (H.app _) (Prod.ext (Prod.ext (Prod.ext rfl
        (stdSimplex.ext _ _ fun j ↦ ?_)) rfl) (stdSimplex.ext _ _ fun j ↦ ?_))
      · change Fin.predAbove 0 (Fin.predAbove 0 (w j)) = Fin.predAbove 1 (Fin.predAbove 0 (w j))
        rcases hw j with h | h | h <;> rw [h] <;> rfl
      · change Fin.predAbove 1 (Fin.predAbove 0 (w j)) =
          min (Fin.predAbove 1 (Fin.predAbove 1 (w j))) (Fin.predAbove 1 (Fin.predAbove 0 (w j)))
        rcases hw j with h | h | h <;> rw [h] <;> rfl
    · have h01 : ∀ i : Fin 4, (i = 0 ∨ i = 1 ∨ i = 3) → i ∈ ({0, 1, 2} : Finset (Fin 4)) →
          i = 0 ∨ i = 1 := by decide
      have hv : ∀ j, w j = 0 ∨ w j = 1 := fun j ↦
        h01 _ (hw j) ((stdSimplex.mem_face_iff _ w).1 hw' j)
      have hc : cMap.app _ w = endSimplex (op ⦋m⦌) 0 := eq_endSimplex fun j ↦ by
        change Fin.predAbove 1 (Fin.predAbove 0 (w j)) = 0
        rcases hv j with h | h <;> rw [h] <;> rfl
      rw [hc]
      refine ((hT₀₁ _ _ _ _ _ ((stdSimplex.mem_face_iff _ _).2 fun j ↦ ?_)).trans ?_).trans
        (hΦ₀ _ k _).symm
      · change Fin.predAbove 0 (w j) ∈ _
        rcases hv j with h | h <;> rw [h] <;> decide
      · exact (congrArg (fun r ↦ P.app _ ((k, y), r)) (eq_endSimplex (i := 0) fun j ↦ by
          change Fin.predAbove 1 (Fin.predAbove 0 (w j)) = 0
          rcases hv j with h | h <;> rw [h] <;> rfl)).trans (hP _ k y)
    · have h13 : ∀ i : Fin 4, (i = 0 ∨ i = 1 ∨ i = 3) → i ∈ ({1, 2, 3} : Finset (Fin 4)) →
          i = 1 ∨ i = 3 := by decide
      have hv : ∀ j, w j = 1 ∨ w j = 3 := fun j ↦
        h13 _ (hw j) ((stdSimplex.mem_face_iff _ w).1 hw' j)
      have he : eMap.app _ w = endSimplex (op ⦋m⦌) 1 := eq_endSimplex fun j ↦ by
        change Fin.predAbove 1 (Fin.predAbove 1 (w j)) = 1
        rcases hv j with h | h <;> rw [h] <;> rfl
      rw [he]
      refine Eq.trans ?_ (hΦ₁ _ k z y _).symm
      refine congrArg (T.app _) (Prod.ext rfl (stdSimplex.ext _ _ fun j ↦ ?_))
      change Fin.predAbove 0 (w j) = Fin.succAbove 1 (Fin.predAbove 1 (Fin.predAbove 0 (w j)))
      rcases hv j with h | h <;> rw [h] <;> rfl)
  obtain ⟨G, hG⟩ := exists_inner_extension (innerAnodyneExtensions_unionProd_ι AM
    (Λ[3, 1] : (Δ[3] : SSet.{u}).Subcomplex)
    (innerAnodyneExtensions.horn_ι (by decide) (by decide))) F
  have hmem : ∀ (d : SimplexCategoryᵒᵖ) (x : (M ⊗ Δ[3]).obj d)
      (hx : x ∈ (AM.unionProd Λ[3, 1]).obj d), G.app d x = F.app d ⟨x, hx⟩ :=
    fun d x hx ↦ congrArg (fun φ ↦ φ.app d ⟨x, hx⟩) hG
  have hσδ : ∀ (d : SimplexCategoryᵒᵖ) (w : (Δ[2] : SSet.{u}).obj d),
      (stdSimplex.map (SimplexCategory.σ 0)).app d
        ((stdSimplex.map (SimplexCategory.δ 1)).app d w) = w := by
    rintro ⟨⟨m⟩⟩ w
    refine stdSimplex.ext _ _ fun j ↦ ?_
    change Fin.predAbove 0 (Fin.succAbove 1 (w j)) = w j
    generalize w j = i
    fin_cases i <;> rfl
  have hbot : ∀ (d : SimplexCategoryᵒᵖ) (m : M.obj d) (w : (Δ[2] : SSet.{u}).obj d),
      (stdSimplex.map (SimplexCategory.δ 1)).app d w ∈ Bot.obj d →
      (stdSimplex.map (SimplexCategory.δ 1)).app d w ∈
          (Λ[3, 1] : (Δ[3] : SSet.{u}).Subcomplex).obj d →
      G.app d (m, (stdSimplex.map (SimplexCategory.δ 1)).app d w) = T.app d (m, w) := by
    intro d m w hB hΛ
    have hq : (m, (stdSimplex.map (SimplexCategory.δ 1)).app d w) ∈
        (AM.unionProd Λ[3, 1]).obj d :=
      (Subcomplex.mem_unionProd_iff AM Λ[3, 1] _).2 (Or.inl hΛ)
    refine (hmem d _ hq).trans ((hFL d _ hq (Or.inr hB)).trans ?_)
    exact congrArg (fun w ↦ T.app d (m, w)) (hσδ d w)
  refine ⟨(M ◁ stdSimplex.map (SimplexCategory.δ 1)) ≫ G, fun d k a y w ↦ ?_, ?_, ?_, ?_⟩
  · have hq : (((k, a.1), y), (stdSimplex.map (SimplexCategory.δ 1)).app d w) ∈
        (AM.unionProd Λ[3, 1]).obj d :=
      (Subcomplex.mem_unionProd_iff AM Λ[3, 1] _).2 (Or.inr a.2)
    refine ((hmem d _ hq).trans (hFL d _ hq (Or.inl a.2))).trans ?_
    exact (congrArg (fun w ↦ T.app d (((k, a.1), y), w)) (hσδ d w)).trans (hT d k a y w)
  · rintro ⟨⟨m⟩⟩ k z y w hw
    have hv : ∀ j, w j = 0 ∨ w j = 1 := fun j ↦ by
      simpa using (stdSimplex.mem_face_iff _ w).1 hw j
    refine (hbot _ ((k, z), y) w (Or.inl ((stdSimplex.mem_face_iff _ _).2 fun j ↦ ?_))
      ((mem_horn_iff_notMem_range _ _).2 ⟨3, by decide, ?_⟩)).trans (hT₀₁ _ k z y w hw)
    · change Fin.succAbove 1 (w j) ∈ _
      rcases hv j with h | h <;> rw [h] <;> decide
    · rintro ⟨j, hj⟩
      change Fin.succAbove 1 (w j) = 3 at hj
      rcases hv j with h | h <;> rw [h] at hj <;> exact absurd hj (by decide)
  · rintro ⟨⟨m⟩⟩ k z y w hw
    have hv : ∀ j, w j = 1 ∨ w j = 2 := fun j ↦ by
      simpa using (stdSimplex.mem_face_iff _ w).1 hw j
    refine (hbot _ ((k, z), y) w (Or.inr ((stdSimplex.mem_face_iff _ _).2 fun j ↦ ?_))
      ((mem_horn_iff_notMem_range _ _).2 ⟨0, by decide, ?_⟩)).trans (hT₁₂ _ k z y w hw)
    · change Fin.succAbove 1 (w j) ∈ _
      rcases hv j with h | h <;> rw [h] <;> decide
    · rintro ⟨j, hj⟩
      change Fin.succAbove 1 (w j) = 0 at hj
      rcases hv j with h | h <;> rw [h] at hj <;> exact absurd hj (by decide)
  · rintro ⟨⟨m⟩⟩ k z y w hw
    have hv : ∀ j, w j = 0 ∨ w j = 2 := fun j ↦ by
      simpa using (stdSimplex.mem_face_iff _ w).1 hw j
    let w' := (stdSimplex.map (SimplexCategory.δ 1)).app (op ⦋m⦌) w
    have hR : w' ∈ (stdSimplex.face {0, 1, 3} : (Δ[3] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) :=
      (stdSimplex.mem_face_iff _ _).2 fun j ↦ by
        change Fin.succAbove 1 (w j) ∈ _
        rcases hv j with h | h <;> rw [h] <;> decide
    have hΛ : w' ∈ (Λ[3, 1] : (Δ[3] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) :=
      (mem_horn_iff_notMem_range _ _).2 ⟨2, by decide, by
        rintro ⟨j, hj⟩
        change Fin.succAbove 1 (w j) = 2 at hj
        rcases hv j with h | h <;> rw [h] at hj <;> exact absurd hj (by decide)⟩
    have hq : (((k, z), y), w') ∈ (AM.unionProd Λ[3, 1]).obj (op ⦋m⦌) :=
      (Subcomplex.mem_unionProd_iff AM Λ[3, 1] _).2 (Or.inl hΛ)
    refine ((hmem _ _ hq).trans (hFR _ _ hq hR)).trans ?_
    refine congrArg (Φ.app _) (Prod.ext (Prod.ext rfl (Prod.ext rfl
      (stdSimplex.ext _ _ fun j ↦ ?_))) (stdSimplex.ext _ _ fun j ↦ ?_))
    · change Fin.predAbove 1 (Fin.predAbove 1 (Fin.succAbove 1 (w j))) = Fin.predAbove 0 (w j)
      rcases hv j with h | h <;> rw [h] <;> rfl
    · change Fin.predAbove 1 (Fin.predAbove 0 (Fin.succAbove 1 (w j))) = Fin.predAbove 0 (w j)
      rcases hv j with h | h <;> rw [h] <;> rfl

end InfinityCat
