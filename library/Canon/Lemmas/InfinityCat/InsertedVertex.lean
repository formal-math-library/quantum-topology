import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase

/-!
# Filling a horn at the first vertex through an inserted vertex

A horn at the first vertex of `Δ[n + 2]`, read on the vertices of `Δ[n + 3]` other than an inserted
vertex `b`, and some faces on `b` and a vertex `a` next to it, extend to all of `Δ[n + 3]` as soon
as the facet without `a` has a filler: the two last faces are filled by inner horns at `b`.

## Main results

* `InfinityCat.InsertedVertex.exists_hornWithout`: the horn, read on the other vertices.
* `InfinityCat.InsertedVertex.exists_extend_top`: the last three faces.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- The map of finite orders which sends the first vertex to `0` and all others to `1`. -/
def collapseFirst (n : ℕ) : (⦋n + 2⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if i = 0 then 0 else 1, fun i j h => by
    dsimp only
    split_ifs with hi hj hj
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (le_antisymm (hj ▸ h) (Fin.zero_le _)) hi
    · exact le_rfl⟩

namespace InsertedVertex

open CoCartesianCancel SSet.stdSimplex

variable {n : ℕ}

/-- The faces of `Δ[n + 3]` without the vertex `b` which miss another vertex different from
`0`. -/
def hornWithout (b : Fin (n + 4)) : LowerSet (Finset (Fin (n + 4))) where
  carrier := {V | b ∉ V ∧ ∃ j, j ≠ 0 ∧ j ≠ b ∧ j ∉ V}
  lower' _ _ h := fun ⟨hb, j, h₀, h₁, hj⟩ => ⟨fun h' => hb (h h'), j, h₀, h₁, fun h' => hj (h h')⟩

/-- The sets of vertices over which the faces on `a` and `b` are filled. -/
def partTail (a b : Fin (n + 4)) : Finset (Finset (Fin (n + 4))) :=
  ((Finset.univ.erase a).erase b).powerset.filter fun Q => ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ b ∧ j ∉ Q

/-- Membership among the sets of vertices over which the faces on `a` and `b` are filled. -/
theorem mem_partTail {a b : Fin (n + 4)} {Q : Finset (Fin (n + 4))} : Q ∈ partTail a b ↔
    (a ∉ Q ∧ b ∉ Q) ∧ ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ b ∧ j ∉ Q := by
  simp only [partTail, Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase,
    Finset.subset_univ, true_and]

/-- The sets of vertices over which the faces are filled are closed downwards. -/
theorem isLowerSet_partTail (a b : Fin (n + 4)) :
    IsLowerSet (partTail a b : Set (Finset (Fin (n + 4)))) := by
  intro Q R hRQ hQ
  obtain ⟨⟨ha, hb⟩, j, h₀, h₁, h₂, hj⟩ := mem_partTail.1 hQ
  exact mem_partTail.2 ⟨⟨fun h => ha (hRQ h), fun h => hb (hRQ h)⟩, j, h₀, h₁, h₂,
    fun h => hj (hRQ h)⟩

/-- The sets of vertices over which the faces are filled avoid `a` and `b`. -/
theorem disjoint_partTail {a b : Fin (n + 4)} {Q : Finset (Fin (n + 4))} (hQ : Q ∈ partTail a b) :
    Disjoint {a, b} Q := by
  obtain ⟨⟨ha, hb⟩, -⟩ := mem_partTail.1 hQ
  simp [Finset.disjoint_left, ha, hb]

/-- The facet of a face on `a`, `b` opposite to `b` lies in the horn. -/
theorem erase_mem_hornWithout {a b : Fin (n + 4)} {Q : Finset (Fin (n + 4))}
    (hQ : Q ∈ partTail a b) : (({a, b} : Finset _) ∪ Q).erase b ∈ hornWithout b := by
  obtain ⟨-, j, h₀, h₁, h₂, hj⟩ := mem_partTail.1 hQ
  exact ⟨Finset.notMem_erase _ _, j, h₀, h₂, fun h => by simp [h₁, h₂, hj] at h⟩

variable (i : Fin (n + 3))

/-- The faces of the horn lie in the faces without the inserted vertex. -/
theorem δ_mem_hornWithout (hb0 : i.castSucc ≠ 0) {j : SimplexCategoryᵒᵖ}
    (y : (Λ[n + 2, 0] : SSet.{u}).obj j) :
    (stdSimplex.δ.{u} i.castSucc).app j y.1 ∈ (facesIn.{u} (hornWithout i.castSucc)).obj j := by
  obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).1 y.2
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or] at hl
  refine ⟨fun h => ?_, i.castSucc.succAbove l, ?_, Fin.succAbove_ne _ _, fun h => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
    exact Fin.succAbove_ne _ _ hk
  · rw [← Fin.succAbove_ne_zero_zero hb0]
    exact fun h => hl.2 (Fin.succAbove_right_injective h)
  · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
    exact hl.1 ⟨k, Fin.succAbove_right_injective hk⟩

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- A horn at the first vertex, read on the vertices other than an inserted one. -/
theorem exists_hornWithout (hb0 : i.castSucc ≠ 0) (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X)
    (v : (Δ[n + 3] : SSet.{u}) ⟶ S)
    (hσ₀ : σ₀ ≫ p = Λ[n + 2, 0].ι ≫ stdSimplex.δ i.castSucc ≫ v) :
    ∃ φ : (facesIn.{u} (hornWithout i.castSucc) : SSet.{u}) ⟶ X,
      φ ≫ p = (facesIn (hornWithout i.castSucc)).ι ≫ v ∧
      ∀ (j : SimplexCategoryᵒᵖ) (y : (Λ[n + 2, 0] : SSet.{u}).obj j) (z) (hz),
        z = (stdSimplex.δ.{u} i.castSucc).app j y.1 → φ.app j ⟨z, hz⟩ = σ₀.app j y := by
  let r : (facesIn.{u} (hornWithout i.castSucc) : SSet.{u}) ⟶ (Λ[n + 2, 0] : SSet.{u}) :=
    Subcomplex.lift ((facesIn (hornWithout i.castSucc)).ι ≫ stdSimplex.σ i) (by
      rintro j _ ⟨⟨x, hb, l, hl0, hlb, hl⟩, rfl⟩
      rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
      refine ⟨i.predAbove l, ?_⟩
      rintro (⟨k, hk⟩ | hk)
      · refine hl (Finset.mem_image.2 ⟨k, Finset.mem_univ _, ?_⟩)
        have hxb : asOrderHom x k ≠ i.castSucc := fun h =>
          hb (Finset.mem_image.2 ⟨k, Finset.mem_univ _, h⟩)
        have hk' : i.predAbove (asOrderHom x k) = i.predAbove l := hk
        rw [← Fin.succAbove_predAbove hxb, hk', Fin.succAbove_predAbove hlb]
      · refine hl0 ?_
        rw [← Fin.succAbove_predAbove hlb, Set.mem_singleton_iff.1 hk,
          Fin.succAbove_ne_zero_zero hb0])
  have hr : ∀ (j : SimplexCategoryᵒᵖ) (x : (facesIn.{u} (hornWithout i.castSucc)).obj j),
      (stdSimplex.δ.{u} i.castSucc).app j (r.app j x).1 = x.1 := fun j x => by
    refine stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
    exact Fin.succAbove_predAbove fun h =>
      x.2.1 (Finset.mem_image.2 ⟨k, Finset.mem_univ _, h⟩)
  refine ⟨r ≫ σ₀, ?_, fun j y z hz hzy => ?_⟩
  · ext j x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ j) (r.app j x)).trans
      (congrArg (fun z => v.app j z) (hr j x))
  · refine congrArg (σ₀.app j) (Subtype.ext ?_)
    subst hzy
    refine stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
    exact Fin.predAbove_succAbove i _

variable {a b : Fin (n + 4)} {𝓐₀ : LowerSet (Finset (Fin (n + 4)))}

/-- The last three faces: the facet without `a`, filled by hypothesis, then the facet without the
first vertex and the whole simplex, by inner horns at `b`. -/
theorem exists_extend_top [InnerFibration p] (ha0 : a ≠ 0) (hab : a ≠ b) (hb1 : 1 < b.val)
    (hblast : b.val < n + 3) (hle : hornWithout b ≤ 𝓐₀)
    (hnew₀ : ∀ V : Finset (Fin (n + 4)), (∀ j, j ≠ 0 → j ≠ a → j ≠ b → j ∈ V) →
      (a ∈ V ∨ b ∈ V) → V ∉ 𝓐₀)
    (v : (Δ[n + 3] : SSet.{u}) ⟶ S)
    (φ : (facesIn.{u} (𝓐₀ ⊔ stars {a, b} (partTail a b)) : SSet.{u}) ⟶ X)
    (w : φ ≫ p = (facesIn (𝓐₀ ⊔ stars {a, b} (partTail a b))).ι ≫ v)
    (fill : ∀ (σ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X),
      σ ≫ p = Λ[n + 2, 0].ι ≫ faceMap (Fin.succAboveOrderEmb a) ≫ v →
      (∀ (j : SimplexCategoryᵒᵖ) (y : (Λ[n + 2, 0] : SSet.{u}).obj j) (hy),
        σ.app j y = φ.app j ⟨(faceMap.{u} (Fin.succAboveOrderEmb a)).app j y.1, hy⟩) →
      ∃ τ : Δ[n + 2] ⟶ X, Λ[n + 2, 0].ι ≫ τ = σ ∧
        τ ≫ p = faceMap (Fin.succAboveOrderEmb a) ≫ v) :
    ∃ ψ : (Δ[n + 3] : SSet.{u}) ⟶ X, ψ ≫ p = v ∧
      (facesIn (𝓐₀ ⊔ stars {a, b} (partTail a b))).ι ≫ ψ = φ := by
  have hb0 : b ≠ 0 := fun h => by
    rw [h] at hb1
    exact absurd hb1 (by simp)
  let 𝓐 := 𝓐₀ ⊔ stars {a, b} (partTail a b)
  -- sets with all but three vertices are new
  have hnew : ∀ V : Finset (Fin (n + 4)), (∀ j, j ≠ 0 → j ≠ a → j ≠ b → j ∈ V) →
      (a ∈ V ∨ b ∈ V) → V ∉ 𝓐 := by
    rintro V hV hab' (h | ⟨Q, hQ, h⟩)
    · exact hnew₀ V hV hab' h
    · obtain ⟨-, j, h0, h1, h2, hj⟩ := mem_partTail.1 hQ
      have := h (hV j h0 h1 h2)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim (fun h => h.elim h1 h2) hj
  -- facets opposite to a vertex outside `{0, a, b}` are old
  have hold : ∀ l, l ≠ 0 → l ≠ a → l ≠ b → Finset.univ.erase l ∈ 𝓐 := fun l h0 h1 h2 =>
    Or.inr ⟨((Finset.univ.erase a).erase b).erase l,
      mem_partTail.2 ⟨by simp, l, h0, h1, h2, by simp⟩, fun x hx => by
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_univ, and_true] at hx ⊢
        tauto⟩
  have himage : ∀ f : Fin (n + 4), Finset.univ.image (Fin.succAboveOrderEmb f) =
      Finset.univ.erase f := fun f => by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun ⟨k, hk⟩ => hk ▸ Fin.succAbove_ne f k, Fin.exists_succAbove_eq⟩
  -- the facet without `a`
  let e₁ : Fin (n + 3) ↪o Fin (n + 4) := Fin.succAboveOrderEmb a
  have he₁ : ∀ k, (Finset.univ.erase k).image e₁ = (Finset.univ.erase a).erase (e₁ k) :=
    fun k => by rw [Finset.image_erase e₁.injective, himage]
  have he₁0 : e₁ 0 = 0 := Fin.succAbove_ne_zero_zero ha0
  obtain ⟨φ₁, hφ₁, w₁⟩ := exists_extend_horn p 𝓐 e₁ 0
    (by
      rw [he₁, he₁0]
      exact hnew _ (fun j h0 h1 _ => by simp [h0, h1]) (Or.inr (by simp [hb0, hab.symm])))
    (fun k hk => by
      have hk0 : e₁ k ≠ 0 := fun h => hk (e₁.injective (h.trans he₁0.symm))
      rw [he₁]
      by_cases hkb : e₁ k = b
      · exact Or.inl (hle ⟨by rw [hkb]; exact Finset.notMem_erase _ _, a, ha0, hab, by simp⟩)
      · exact 𝓐.lower (fun x hx => Finset.mem_erase.2
          ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ _⟩)
          (hold _ hk0 (Fin.succAbove_ne _ _) hkb))
    φ v w fill
  -- the facet without the first vertex
  let e₂ : Fin (n + 3) ↪o Fin (n + 4) := Fin.succAboveOrderEmb 0
  have he₂ : ∀ k, (Finset.univ.erase k).image e₂ = (Finset.univ.erase 0).erase (e₂ k) :=
    fun k => by rw [Finset.image_erase e₂.injective, himage]
  let b₂ : Fin (n + 3) := ⟨b.val - 1, by omega⟩
  have hb₂ : e₂ b₂ = b := Fin.ext (by simp [e₂, b₂]; omega)
  let 𝓐₁ := 𝓐 ⊔ LowerSet.Iic (Finset.univ.image e₁)
  have hnot₁ : ∀ V : Finset (Fin (n + 4)), (∀ j, j ≠ 0 → j ≠ b → j ∈ V) → V ∉ 𝓐₁ := by
    rintro V hV (h | h)
    · exact hnew V (fun j h0 _ h2 => hV j h0 h2) (Or.inl (hV a ha0 hab)) h
    · have := h (hV a ha0 hab)
      rw [himage] at this
      exact Finset.notMem_erase _ _ this
  obtain ⟨φ₂, hφ₂, w₂⟩ := exists_extend_horn p 𝓐₁ e₂ b₂
    (by
      rw [he₂, hb₂]
      exact hnot₁ _ fun j h0 h2 => by simp [h0, h2])
    (fun k hk => by
      have hkb : e₂ k ≠ b := fun h => hk (e₂.injective (h.trans hb₂.symm))
      rw [he₂]
      by_cases hka : e₂ k = a
      · refine Or.inr ?_
        rw [himage, hka]
        intro x hx
        exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ _⟩
      · exact Or.inl (𝓐.lower (fun x hx => Finset.mem_erase.2
          ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ _⟩)
          (hold _ (Fin.succAbove_ne (0 : Fin (n + 4)) k) hka hkb)))
    φ₁ v w₁ fun σ hσ _ => exists_fill_innerFibration b₂
      (show 0 < b.val - 1 by omega) (show b.val - 1 < n + 2 by omega) σ _ hσ
  -- the whole simplex
  let e₃ : Fin (n + 4) ↪o Fin (n + 4) := (OrderIso.refl _).toOrderEmbedding
  have hid : ∀ T : Finset (Fin (n + 4)), T.image e₃ = T := fun T => by ext; simp [e₃]
  obtain ⟨φ₃, hφ₃, w₃⟩ := exists_extend_horn p (𝓐₁ ⊔ LowerSet.Iic (Finset.univ.image e₂)) e₃ b
    (by
      rw [hid]
      rintro (h | h)
      · exact hnot₁ _ (fun j _ h2 => by simp [h2]) h
      · have := h (show (0 : Fin (n + 4)) ∈ Finset.univ.erase b by simp [hb0.symm])
        rw [himage] at this
        exact Finset.notMem_erase _ _ this)
    (fun k hk => by
      rw [hid]
      by_cases hk0 : k = 0
      · exact Or.inr (by rw [hk0, himage]; exact Finset.Subset.refl _)
      by_cases hka : k = a
      · exact Or.inl (Or.inr (by rw [hka, himage]; exact Finset.Subset.refl _))
      · exact Or.inl (Or.inl (hold k hk0 hka hk)))
    φ₂ v w₂ fun σ hσ _ => exists_fill_innerFibration b
      (show 0 < b.val by omega) (show b.val < n + 3 from hblast) σ _ hσ
  let ι : (Δ[n + 3] : SSet.{u}) ⟶ (facesIn.{u} (𝓐₁ ⊔ LowerSet.Iic (Finset.univ.image e₂) ⊔
      LowerSet.Iic (Finset.univ.image e₃)) : SSet.{u}) :=
    Subcomplex.lift (𝟙 _) fun _ _ _ => Or.inr fun l _ => by rw [hid]; exact Finset.mem_univ l
  refine ⟨ι ≫ φ₃, by rw [Category.assoc, w₃]; rfl, ?_⟩
  ext j x
  exact ((ConcreteCategory.congr_hom (NatTrans.congr_app hφ₃ j) ⟨x.1, Or.inl (Or.inl x.2)⟩).trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hφ₂ j) ⟨x.1, Or.inl x.2⟩).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₁ j) ⟨x.1, x.2⟩)))

end InsertedVertex

end InfinityCat
