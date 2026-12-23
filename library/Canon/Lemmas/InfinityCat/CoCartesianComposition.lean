import Canon.Lemmas.InfinityCat.CoCartesianCancel

/-!
# Composition of coCartesian edges

Let `p : X ⟶ N(D)` be an inner fibration to the nerve of a category and let a triangle of `X`
have coCartesian first and last edges.  Then its long edge is coCartesian
(`InfinityCat.IsCoCartesianEdge.comp_triangle`), the if half of HTT 2.4.1.7.

A horn on the long edge, lying on the vertices other than the second, is extended by inner horns
at the third vertex to the faces missing one of the later vertices, then by the horns at the
first and second vertices on the two given edges, and last by an inner horn at the second vertex.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace CoCartesianComposition

open SSet.stdSimplex CoCartesianCancel

variable {n : ℕ}

/-- The faces of `Δ[n + 3]` in the horn at `0` on the vertices other than `1`. -/
def longFaces (n : ℕ) : LowerSet (Finset (Fin (n + 4))) where
  carrier := {V | 1 ∉ V ∧ ∃ i : Fin (n + 4), i ≠ 0 ∧ i ≠ 1 ∧ i ∉ V}
  lower' _ _ h := fun ⟨h₁, i, hi₀, hi₁, hi⟩ =>
    ⟨fun h' => h₁ (h h'), i, hi₀, hi₁, fun h' => hi (h h')⟩

/-- The faces given at the start. -/
def longStart (n : ℕ) : LowerSet (Finset (Fin (n + 4))) :=
  longFaces n ⊔ LowerSet.Iic (Finset.univ.image (firstThree n))

/-- The vertices after the first three. -/
def laterVertices (n : ℕ) : Finset (Fin (n + 4)) :=
  (tail n).erase 2

/-- The faces on the first three vertices and a member of a collection of sets of later ones. -/
def overThree (D : Finset (Finset (Fin (n + 4)))) : LowerSet (Finset (Fin (n + 4))) where
  carrier := {V | ∃ Q ∈ D, V ⊆ insert 0 (insert 1 (insert 2 Q))}
  lower' := fun _ _ h ⟨Q, hQ, hV⟩ => ⟨Q, hQ, h.trans hV⟩

/-- The value of the third vertex. -/
theorem val_two (n : ℕ) : ((2 : Fin (n + 4)) : ℕ) = 2 :=
  Nat.mod_eq_of_lt (show 2 < n + 4 by omega)

/-- Two is less than the number of vertices. -/
theorem two_mod (n : ℕ) : 2 % (n + 4) = 2 :=
  Nat.mod_eq_of_lt (show 2 < n + 4 by omega)

/-- The later vertices are those from the fourth on. -/
theorem mem_laterVertices {i : Fin (n + 4)} : i ∈ laterVertices n ↔ 3 ≤ i.val := by
  simp only [laterVertices, tail, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff,
    val_two, Fin.val_zero, Fin.val_one]
  omega

variable {X S : SSet.{u}} (p : X ⟶ S)

/-- The faces on the first three vertices and proper sets of later ones are filled by inner
horns at the third vertex. -/
theorem exists_extend_overThree (hp : InnerFibration p)
    (φ : (facesIn.{u} (longStart n) : SSet.{u}) ⟶ X) (v : (Δ[n + 3] : SSet.{u}) ⟶ S)
    (w : φ ≫ p = (facesIn (longStart n)).ι ≫ v) (D : Finset (Finset (Fin (n + 4))))
    (hlow : IsLowerSet (D : Set (Finset (Fin (n + 4))))) (hD : ∀ Q ∈ D, Q ⊂ laterVertices n) :
    ∃ ψ : (facesIn.{u} (longStart n ⊔ overThree D) : SSet.{u}) ⟶ X,
      Subcomplex.homOfLE (facesIn_mono le_sup_left) ≫ ψ = φ ∧
        ψ ≫ p = (facesIn (longStart n ⊔ overThree D)).ι ≫ v := by
  classical
  induction D using Finset.induction_on_max_value (fun Q : Finset (Fin (n + 4)) => Q.card) with
  | empty =>
    have hle : longStart n ⊔ overThree ∅ ≤ longStart n :=
      sup_le le_rfl fun V ⟨Q, hQ, _⟩ => absurd hQ (Finset.notMem_empty Q)
    exact ⟨Subcomplex.homOfLE (facesIn_mono hle) ≫ φ, rfl, by rw [Category.assoc, w]; rfl⟩
  | insert Q s hQs hmax ih =>
    have hs : IsLowerSet (s : Set (Finset (Fin (n + 4)))) := fun R R' hR'R hR => by
      rcases Finset.mem_insert.1 (hlow hR'R (Finset.mem_insert_of_mem hR)) with rfl | h
      · exact absurd (Finset.eq_of_subset_of_card_le hR'R (hmax R hR) ▸ hR) hQs
      · exact h
    obtain ⟨φ₁, hφ₁, w₁⟩ := ih hs fun R hR => hD R (Finset.mem_insert_of_mem hR)
    have hQsub : Q ⊂ laterVertices n := hD Q (Finset.mem_insert_self Q s)
    have hge : ∀ i ∈ Q, 3 ≤ i.val := fun i hi => mem_laterVertices.1 (hQsub.1 hi)
    have hne3 : ∀ i ∈ Q, i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 := fun i hi => by
      have := hge i hi
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [ne_eq, Fin.ext_iff, val_two, Fin.val_zero, Fin.val_one] <;> omega
    obtain rfl | ⟨b, hb⟩ := Q.eq_empty_or_nonempty
    · have hle : longStart n ⊔ overThree (insert ∅ s) ≤ longStart n ⊔ overThree s := by
        refine sup_le le_sup_left fun V ⟨R, hR, hV⟩ => ?_
        rcases Finset.mem_insert.1 hR with rfl | hR
        · refine Or.inl (Or.inr fun i hi => ?_)
          have hi3 : i.val < 3 := by
            have := hV hi
            simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at this
            rcases this with rfl | rfl | rfl <;> simp [two_mod]
          exact Finset.mem_image.2 ⟨⟨i.val, hi3⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · exact Or.inr ⟨R, hR, hV⟩
      exact ⟨Subcomplex.homOfLE (facesIn_mono hle) ≫ φ₁,
        (Subcomplex.homOfLE_comp_assoc _ _ _).trans hφ₁,
        by rw [Category.assoc, w₁]; rfl⟩
    -- one inner horn at `2` on each of `{1, 2} ∪ Q` and `{0, 1, 2} ∪ Q`
    have fill : ∀ {d : ℕ} (e : Fin (d + 1) ↪o Fin (n + 4)) (j : Fin (d + 1)), e j = 2 →
        (1 : Fin (n + 4)) ∈ Finset.univ.image e → b ∈ Finset.univ.image e →
        ∀ σ : (Λ[d, j] : SSet.{u}) ⟶ X,
          σ ≫ p = (Λ[d, j] : (Δ[d] : SSet.{u}).Subcomplex).ι ≫ faceMap e ≫ v →
          ∃ τ : (Δ[d] : SSet.{u}) ⟶ X, (Λ[d, j] : (Δ[d] : SSet.{u}).Subcomplex).ι ≫ τ = σ ∧
            τ ≫ p = faceMap e ≫ v := by
      intro d e j hj h1 h3 σ hσ
      obtain ⟨a', -, ha'⟩ := Finset.mem_image.1 h1
      obtain ⟨b', -, hb'⟩ := Finset.mem_image.1 h3
      have haj : a' < j := e.lt_iff_lt.1 (by rw [ha', hj, Fin.lt_def]; simp [two_mod])
      have hjb : j < b' := e.lt_iff_lt.1 (by
        rw [hb', hj, Fin.lt_def, val_two]
        exact hge b hb)
      have := mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions.{u}
        (lt_of_le_of_lt (Fin.zero_le a') haj) (lt_of_lt_of_le hjb (Fin.le_last b')))
      have sq : CommSq σ (Λ[d, j] : (Δ[d] : SSet.{u}).Subcomplex).ι p (faceMap e ≫ v) := ⟨hσ⟩
      exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
    obtain ⟨k, hk, hkQ⟩ := Finset.exists_of_ssubset hQsub
    have hk3 := mem_laterVertices.1 hk
    have hk012 : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [ne_eq, Fin.ext_iff, val_two, Fin.val_zero, Fin.val_one] <;> omega
    have hbs : ∀ {V : Finset (Fin (n + 4))}, Q ⊆ V → V ∉ overThree s := fun hV ⟨R, hR, hVR⟩ => by
      refine hQs (hs (fun i hi => ?_) hR)
      have := hVR (hV hi)
      simpa [hne3 i hi] using this
    have hers : ∀ x ∈ Q, Q.erase x ∈ s := fun x hx => by
      rcases Finset.mem_insert.1
        (hlow (Finset.erase_subset _ Q) (Finset.mem_insert_self Q s)) with h' | h'
      · exact absurd (by rw [h']; exact hx) (Finset.notMem_erase x Q)
      · exact h'
    let T₁ := insert 1 (insert 2 Q)
    obtain ⟨d₁, hd₁⟩ : ∃ d, T₁.card = d + 1 := ⟨T₁.card - 1, by
      have := (show T₁.Nonempty from ⟨1, Finset.mem_insert_self _ _⟩).card_pos
      omega⟩
    let e₁ := T₁.orderEmbOfFin hd₁
    have he₁ : Finset.univ.image e₁ = T₁ := Finset.image_orderEmbOfFin_univ T₁ hd₁
    obtain ⟨j₁, -, hj₁⟩ := Finset.mem_image.1 (show (2 : Fin (n + 4)) ∈ Finset.univ.image e₁ by
      rw [he₁]; simp [T₁])
    obtain ⟨φ₂, hφ₂, w₂⟩ := exists_extend_horn p (longStart n ⊔ overThree s) e₁ j₁
      (by
        rw [Finset.image_erase e₁.injective, he₁, hj₁]
        have hbT : b ∈ T₁.erase 2 := by simp [T₁, hb, (hne3 b hb).2.2]
        rintro ((h | h) | h)
        · exact h.1 (by simp [T₁, Fin.ext_iff, two_mod])
        · exact not_subset_image_firstThree hbT (hge b hb) h
        · exact hbs (fun i hi => by simp [T₁, hi, (hne3 i hi).2.2]) h)
      (fun i hi => by
        rw [Finset.image_erase e₁.injective, he₁]
        have hne : e₁ i ≠ 2 := fun h => hi (e₁.injective (h.trans hj₁.symm))
        rcases Finset.mem_insert.1 (show e₁ i ∈ T₁ by rw [← he₁]; simp) with h | h
        · exact Or.inl (Or.inl ⟨by rw [h]; simp, k, hk012.1, hk012.2.1,
            by simp [T₁, hkQ, hk012.2.1, hk012.2.2]⟩)
        rcases Finset.mem_insert.1 h with h | h
        · exact absurd h hne
        · refine Or.inr ⟨Q.erase (e₁ i), hers _ h, fun l hl => ?_⟩
          simp only [T₁, Finset.mem_erase, Finset.mem_insert] at hl ⊢
          tauto)
      φ₁ v w₁ fun σ hσ _ => fill e₁ j₁ hj₁ (by rw [he₁]; simp [T₁])
        (by rw [he₁]; simp [T₁, hb]) σ hσ
    let T₀ := insert 0 (insert 1 (insert 2 Q))
    obtain ⟨d₀, hd₀⟩ : ∃ d, T₀.card = d + 1 := ⟨T₀.card - 1, by
      have := (show T₀.Nonempty from ⟨0, Finset.mem_insert_self _ _⟩).card_pos
      omega⟩
    let e₀ := T₀.orderEmbOfFin hd₀
    have he₀ : Finset.univ.image e₀ = T₀ := Finset.image_orderEmbOfFin_univ T₀ hd₀
    obtain ⟨j₀, -, hj₀⟩ := Finset.mem_image.1 (show (2 : Fin (n + 4)) ∈ Finset.univ.image e₀ by
      rw [he₀]; simp [T₀])
    obtain ⟨φ₃, hφ₃, w₃⟩ := exists_extend_horn p _ e₀ j₀
      (by
        rw [Finset.image_erase e₀.injective, he₀, hj₀]
        have hbT : b ∈ T₀.erase 2 := by simp [T₀, hb, (hne3 b hb).2.2]
        rintro (((h | h) | h) | h)
        · exact h.1 (by simp [T₀, Fin.ext_iff, two_mod])
        · exact not_subset_image_firstThree hbT (hge b hb) h
        · exact hbs (fun i hi => by simp [T₀, hi, (hne3 i hi).2.2]) h
        · have h0 : (0 : Fin (n + 4)) ∈ T₁ := he₁.le (h (by simp [T₀, Fin.ext_iff, two_mod]))
          simp only [T₁, Finset.mem_insert, Fin.ext_iff] at h0
          rcases h0 with h0 | h0 | h0
          · simp at h0
          · simp [two_mod] at h0
          · exact absurd (hge 0 h0) (by simp))
      (fun i hi => by
        rw [Finset.image_erase e₀.injective, he₀]
        have hne : e₀ i ≠ 2 := fun h => hi (e₀.injective (h.trans hj₀.symm))
        rcases Finset.mem_insert.1 (show e₀ i ∈ T₀ by rw [← he₀]; simp) with h | h
        · refine Or.inr (LowerSet.mem_Iic_iff.2 ?_)
          rw [he₁, h]
          exact Finset.erase_insert_subset _ _
        rcases Finset.mem_insert.1 h with h | h
        · exact Or.inl (Or.inl (Or.inl ⟨by rw [h]; simp, k, hk012.1, hk012.2.1,
            by simp [T₀, hkQ, hk012]⟩))
        rcases Finset.mem_insert.1 h with h | h
        · exact absurd h hne
        · refine Or.inl (Or.inr ⟨Q.erase (e₀ i), hers _ h, fun l hl => ?_⟩)
          simp only [T₀, Finset.mem_erase, Finset.mem_insert] at hl ⊢
          tauto)
      φ₂ v w₂ fun σ hσ _ => fill e₀ j₀ hj₀ (by rw [he₀]; simp [T₀])
        (by rw [he₀]; simp [T₀, hb]) σ hσ
    have hle : longStart n ⊔ overThree (insert Q s) ≤ longStart n ⊔ overThree s ⊔
        LowerSet.Iic (Finset.univ.image e₁) ⊔ LowerSet.Iic (Finset.univ.image e₀) := by
      refine sup_le ((le_sup_left.trans le_sup_left).trans le_sup_left) fun V ⟨R, hR, hV⟩ => ?_
      rcases Finset.mem_insert.1 hR with rfl | hR
      · exact Or.inr (hV.trans he₀.ge)
      · exact Or.inl (Or.inl (Or.inr ⟨R, hR, hV⟩))
    exact ⟨Subcomplex.homOfLE (facesIn_mono hle) ≫ φ₃, by
        rw [← hφ₁, ← hφ₂, ← hφ₃]
        simp only [Subcomplex.homOfLE_comp_assoc],
      by rw [Category.assoc, w₃]; rfl⟩

/-- Collapsing the second vertex and skipping it again changes no other vertex. -/
theorem succAbove_predAbove_of_ne_one {m : ℕ} {i : Fin (m + 4)} (h : i ≠ 1) :
    Fin.succAbove 1 ((0 : Fin (m + 3)).predAbove i) = i := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
  · rw [Fin.succAbove_ne_zero_zero (show (1 : Fin (m + 4)) ≠ 0 from one_ne_zero)]
    rfl
  · rw [Fin.one_succAbove_succ, Fin.predAbove_zero_succ]
    exact Fin.one_succAbove_succ k

/-- Skipping the second vertex and collapsing it changes nothing. -/
theorem predAbove_one_succAbove {m : ℕ} (k : Fin (m + 3)) :
    (0 : Fin (m + 3)).predAbove (Fin.succAbove 1 k) = k :=
  Fin.succAbove_right_injective (succAbove_predAbove_of_ne_one (Fin.succAbove_ne 1 k))

/-- A horn on the long edge of a triangle and the triangle form a map on the faces given at the
start. -/
theorem exists_longStart (t : X _⦋2⦌) (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X)
    (v : (Δ[n + 3] : SSet.{u}) ⟶ S) (hσ₀ : σ₀ ≫ p = Λ[n + 2, 0].ι ≫ stdSimplex.δ 1 ≫ v)
    (hd : σ₀.app _ (hornInitialEdge n) = X.δ 1 t)
    (ht : SSet.yonedaEquiv.symm t ≫ p = faceMap (firstThree n) ≫ v) :
    ∃ φ : (facesIn.{u} (longStart n) : SSet.{u}) ⟶ X, φ ≫ p = (facesIn (longStart n)).ι ≫ v ∧
      (∀ (j : SimplexCategoryᵒᵖ) (y : (Λ[n + 2, 0] : SSet.{u}).obj j) (hy),
        φ.app j ⟨(stdSimplex.δ.{u} (1 : Fin (n + 4))).app j y.1, hy⟩ = σ₀.app j y) ∧
      ∀ (j : SimplexCategoryᵒᵖ) (y : (Δ[2] : SSet.{u}).obj j) (hy),
        φ.app j ⟨(faceMap.{u} (firstThree n)).app j y, hy⟩ =
          (SSet.yonedaEquiv.symm t).app j y := by
  let r : (facesIn.{u} (longFaces n) : SSet.{u}) ⟶ (Λ[n + 2, 0] : SSet.{u}) :=
    Subcomplex.lift ((facesIn (longFaces n)).ι ≫ stdSimplex.σ (0 : Fin (n + 3))) (by
      rintro j _ ⟨⟨x, h1, i, hi0, hi1, hi⟩, rfl⟩
      rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
      refine ⟨(0 : Fin (n + 3)).predAbove i, ?_⟩
      rintro (⟨k, hk⟩ | hk)
      · refine hi (Finset.mem_image.2 ⟨k, Finset.mem_univ _, ?_⟩)
        have h1' : asOrderHom x k ≠ 1 := fun h =>
          h1 (Finset.mem_image.2 ⟨k, Finset.mem_univ _, h⟩)
        have hk' : (0 : Fin (n + 3)).predAbove (asOrderHom x k) =
            (0 : Fin (n + 3)).predAbove i := hk
        rw [← succAbove_predAbove_of_ne_one h1', hk', succAbove_predAbove_of_ne_one hi1]
      · refine hi0 ?_
        rw [← succAbove_predAbove_of_ne_one hi1, Set.mem_singleton_iff.1 hk]
        exact Fin.succAbove_ne_zero_zero (show (1 : Fin (n + 4)) ≠ 0 from one_ne_zero))
  have hr : ∀ (j : SimplexCategoryᵒᵖ) (x : (facesIn.{u} (longFaces n)).obj j),
      (stdSimplex.δ.{u} (1 : Fin (n + 4))).app j (r.app j x).1 = x.1 := fun j x => by
    refine stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
    exact succAbove_predAbove_of_ne_one fun h =>
      x.2.1 (Finset.mem_image.2 ⟨k, Finset.mem_univ _, h⟩)
  have w₀ : (r ≫ σ₀) ≫ p = (facesIn (longFaces n)).ι ≫ v := by
    ext j x
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ j) (r.app j x)
    exact h.trans (congrArg (fun z => v.app j z) (hr j x))
  have hedge : SSet.yonedaEquiv.symm (hornInitialEdge n) ≫ σ₀ =
      stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm t := by
    rw [yonedaEquiv_symm_comp, hd, stdSimplex.δ_comp_yonedaEquiv_symm]
  have hagree : ∀ (j : SimplexCategoryᵒᵖ) (y : (Δ[2] : SSet.{u}).obj j)
      (hy : (faceMap.{u} (firstThree n)).app j y ∈ (facesIn.{u} (longFaces n)).obj j),
      (r ≫ σ₀).app j ⟨_, hy⟩ = (SSet.yonedaEquiv.symm t).app j y := by
    intro j y hy
    let y' := (stdSimplex.σ.{u} (0 : Fin 2)).app j y
    have h1 : ∀ k, asOrderHom y k ≠ 1 := fun k h =>
      hy.1 (Finset.mem_image.2 ⟨k, Finset.mem_univ _, by rw [asOrderHom_faceMap, h]; rfl⟩)
    have hy' : (stdSimplex.δ.{u} (1 : Fin 3)).app j y' = y := by
      refine stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
      change Fin.succAbove 1 ((0 : Fin 2).predAbove (asOrderHom y k)) = asOrderHom y k
      have := h1 k
      revert this
      generalize asOrderHom y k = i
      revert i
      decide
    have hk : r.app j ⟨_, hy⟩ = (SSet.yonedaEquiv.symm (hornInitialEdge.{u} n)).app j y' := by
      apply Subtype.ext
      refine stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
      exact predAbove_firstThree n (asOrderHom y k)
    change σ₀.app j (r.app j ⟨_, hy⟩) = _
    rw [hk]
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hedge j) y'
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    rw [h, hy']
  obtain ⟨φ, hφ₀, w, hφt⟩ :=
    exists_extend p (longFaces n) (firstThree n) (r ≫ σ₀) v w₀ (SSet.yonedaEquiv.symm t) ht hagree
  refine ⟨φ, w, fun j y hy => ?_, hφt⟩
  have hy' : (stdSimplex.δ.{u} (1 : Fin (n + 4))).app j y.1 ∈
      (facesIn.{u} (longFaces n)).obj j := by
    obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).1 y.2
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or] at hl
    refine ⟨fun h => ?_, Fin.succAbove 1 l, ?_, Fin.succAbove_ne 1 l, fun h => ?_⟩
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
      exact Fin.succAbove_ne 1 _ hk
    · exact fun h => hl.2 ((Fin.succAbove_eq_zero_iff
        (show (1 : Fin (n + 4)) ≠ 0 from one_ne_zero)).1 h)
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
      exact hl.1 ⟨k, Fin.succAbove_right_injective hk⟩
  have hry : r.app j ⟨_, hy'⟩ = y := by
    apply Subtype.ext
    refine stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
    exact predAbove_one_succAbove _
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₀ j) ⟨_, hy'⟩).trans ?_
  exact congrArg (fun z => σ₀.app j z) hry

/-- The proper sets of vertices after the first three. -/
def properLater (n : ℕ) : Finset (Finset (Fin (n + 4))) :=
  (laterVertices n).powerset.erase (laterVertices n)

theorem mem_properLater {Q : Finset (Fin (n + 4))} :
    Q ∈ properLater n ↔ Q ⊂ laterVertices n := by
  rw [properLater, Finset.mem_erase, Finset.mem_powerset, Finset.ssubset_iff_subset_ne, and_comm]

/-- A set missing a later vertex is among the faces on the first three vertices and proper sets
of later ones. -/
theorem mem_overThree_properLater {V : Finset (Fin (n + 4))} {i : Fin (n + 4)} (hi : 3 ≤ i.val)
    (hV : i ∉ V) : V ∈ overThree (properLater n) := by
  refine ⟨(laterVertices n).erase i,
    mem_properLater.2 (Finset.erase_ssubset (mem_laterVertices.2 hi)), fun l hl => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_erase, mem_laterVertices]
  rcases (show l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ 3 ≤ l.val by omega) with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext (h.trans (Fin.val_one _).symm)))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext (h.trans (val_two n).symm))))
  · exact Or.inr (Or.inr (Or.inr ⟨fun e => hV (e ▸ hl), h⟩))

/-- A set with the second vertex and all later ones is not among the faces filled first. -/
theorem notMem_of_one_mem {V : Finset (Fin (n + 4))}
    (h₁ : (1 : Fin (n + 4)) ∈ V) (hV : ∀ i : Fin (n + 4), 3 ≤ i.val → i ∈ V) :
    V ∉ longStart n ⊔ overThree (properLater n) := by
  rintro ((h | h) | ⟨R, hR, hVR⟩)
  · exact h.1 h₁
  · exact not_subset_image_firstThree (hV (Fin.last (n + 3)) (by simp)) (by simp) h
  · refine (mem_properLater.1 hR).not_subset fun i hi => ?_
    have hi3 := mem_laterVertices.1 hi
    have := hVR (hV i hi3)
    simp only [Finset.mem_insert, Fin.ext_iff, val_two, Fin.val_zero, Fin.val_one] at this
    rcases this with h | h | h | h
    · omega
    · omega
    · omega
    · exact h

/-- An edge of the triangle, as an edge of any faces extending those given at the start. -/
theorem app_faceMap_edge_long {𝓐 : LowerSet (Finset (Fin (n + 4)))} (t : X _⦋2⦌)
    (φ : (facesIn.{u} (longStart n) : SSet.{u}) ⟶ X)
    (ht : ∀ (j : SimplexCategoryᵒᵖ) (y : (Δ[2] : SSet.{u}).obj j) (hy),
      φ.app j ⟨(faceMap.{u} (firstThree n)).app j y, hy⟩ = (SSet.yonedaEquiv.symm t).app j y)
    (h : longStart n ≤ 𝓐) (ψ : (facesIn.{u} 𝓐 : SSet.{u}) ⟶ X)
    (hψ : Subcomplex.homOfLE (facesIn_mono h) ≫ ψ = φ) (i : Fin 3)
    (z : (Δ[n + 3] : SSet.{u}) _⦋1⦌) (hz : z ∈ (facesIn.{u} 𝓐).obj _)
    (hzi : z = (faceMap.{u} (firstThree n)).app _
      ((Δ[2] : SSet.{u}).δ i (SSet.yonedaEquiv (𝟙 _)))) :
    ψ.app _ ⟨z, hz⟩ = X.δ i t := by
  subst hzi
  have h3 : (faceMap.{u} (firstThree n)).app _
      ((Δ[2] : SSet.{u}).δ i (SSet.yonedaEquiv (𝟙 _))) ∈ (facesIn.{u} (longStart n)).obj _ :=
    Or.inr fun l hl => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
      exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hψ _) ⟨_, h3⟩).trans
    ((ht _ _ h3).trans ?_)
  refine (δ_naturality_apply (SSet.yonedaEquiv.symm t) i _).trans ?_
  exact congrArg (fun z => X.δ i z) (yonedaEquiv_symm_app_id t)

/-- After the inner horns at the third vertex, the horns at the first and second vertices are
filled by the given edges and the whole simplex by an inner horn. -/
theorem exists_extend_all (hp : InnerFibration p) (t : X _⦋2⦌)
    (he : IsCoCartesianEdge p (X.δ 2 t)) (hf : IsCoCartesianEdge p (X.δ 0 t))
    (v : (Δ[n + 3] : SSet.{u}) ⟶ S) (φ : (facesIn.{u} (longStart n) : SSet.{u}) ⟶ X)
    (ht : ∀ (j : SimplexCategoryᵒᵖ) (y : (Δ[2] : SSet.{u}).obj j) (hy),
      φ.app j ⟨(faceMap.{u} (firstThree n)).app j y, hy⟩ = (SSet.yonedaEquiv.symm t).app j y)
    (φ₁ : (facesIn.{u} (longStart n ⊔ overThree (properLater n)) : SSet.{u}) ⟶ X)
    (hφ₁ : Subcomplex.homOfLE (facesIn_mono le_sup_left) ≫ φ₁ = φ)
    (w₁ : φ₁ ≫ p = (facesIn (longStart n ⊔ overThree (properLater n))).ι ≫ v) :
    ∃ (𝓐 : LowerSet (Finset (Fin (n + 4)))) (h : longStart n ≤ 𝓐) (_ : ∀ V, V ∈ 𝓐)
      (ψ : (facesIn.{u} 𝓐 : SSet.{u}) ⟶ X),
      Subcomplex.homOfLE (facesIn_mono h) ≫ ψ = φ ∧ ψ ≫ p = (facesIn 𝓐).ι ≫ v := by
  have hedge : ∀ {𝓐 : LowerSet (Finset (Fin (n + 4)))} (h : longStart n ≤ 𝓐) (i : Fin 3)
      {z : (Δ[n + 3] : SSet.{u}) _⦋1⦌}, z = (faceMap.{u} (firstThree n)).app _
        ((Δ[2] : SSet.{u}).δ i (SSet.yonedaEquiv (𝟙 _))) → z ∈ (facesIn.{u} 𝓐).obj _ := by
    rintro 𝓐 h i _ rfl
    exact h (Or.inr fun l hl => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
      exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩)
  let e₁ : Fin (n + 3) ↪o Fin (n + 4) := Fin.succAboveOrderEmb 2
  let e₂ : Fin (n + 3) ↪o Fin (n + 4) := Fin.succAboveOrderEmb 0
  let e₃ : Fin (n + 4) ↪o Fin (n + 4) := (OrderIso.refl _).toOrderEmbedding
  have he₁ : Finset.univ.image e₁ = Finset.univ.erase 2 := by
    ext l
    simp [e₁, Fin.exists_succAbove_eq_iff]
  have he₂ : Finset.univ.image e₂ = Finset.univ.erase 0 := by
    ext l
    simp [e₂]
  have h20 : (2 : Fin (n + 4)) ≠ 0 := fun h => by
    have := congrArg Fin.val h
    rw [val_two] at this
    simp at this
  have hz₁ : e₁ 0 = 0 := by
    show Fin.succAbove (2 : Fin (n + 4)) (0 : Fin (n + 3)) = 0
    exact Fin.succAbove_ne_zero_zero h20
  have ho₁ : e₁ 1 = 1 := by
    show Fin.succAbove (2 : Fin (n + 4)) (1 : Fin (n + 3)) = 1
    rw [Fin.succAbove_of_castSucc_lt]
    · rfl
    · rw [Fin.lt_def, val_two]
      simp
  have hz₂ : e₂ 0 = 1 := rfl
  have hfar : ∀ {l : Fin (n + 4)}, l ≠ 0 → l ≠ 1 → l ≠ 2 → 3 ≤ l.val := fun h₀ h₁ h₂ => by
    simp only [ne_eq, Fin.ext_iff, val_two, Fin.val_zero, Fin.val_one] at h₀ h₁ h₂
    omega
  -- the horn at `0` on all vertices but the third
  obtain ⟨φ₂, hφ₂, w₂⟩ := exists_extend_horn p _ e₁ 0
    (by
      rw [Finset.image_erase e₁.injective, he₁, hz₁]
      exact notMem_of_one_mem (by simp [Fin.ext_iff, two_mod]) fun i hi => by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, val_two,
          Fin.val_zero]
        omega)
    (fun i hi => by
      rw [Finset.image_erase e₁.injective, he₁]
      have h0 : e₁ i ≠ 0 := fun h => hi (e₁.injective (h.trans hz₁.symm))
      by_cases h1 : e₁ i = 1
      · exact Or.inl (Or.inl ⟨by rw [h1]; simp, 2, by simp [Fin.ext_iff, two_mod],
          by simp [Fin.ext_iff, two_mod], by simp⟩)
      · exact Or.inr (mem_overThree_properLater (hfar h0 h1 (Fin.succAbove_ne 2 i)) (by simp)))
    φ₁ v w₁ fun σ hσ hσφ => he n σ _ hσ (by
      have hmem : (faceMap.{u} e₁).app _ (hornInitialEdge.{u} n).1 =
          (faceMap.{u} (firstThree n)).app _
            ((Δ[2] : SSet.{u}).δ 2 (SSet.yonedaEquiv (𝟙 _))) :=
        edge_ext hz₁ ho₁
      rw [hσφ _ _ (hedge le_sup_left 2 hmem)]
      exact app_faceMap_edge_long t φ ht le_sup_left φ₁ hφ₁ 2 _ _ hmem)
  have hφ₂' : Subcomplex.homOfLE (facesIn_mono (le_sup_left.trans le_sup_left :
      longStart n ≤ _)) ≫ φ₂ = φ :=
    (Subcomplex.homOfLE_comp_assoc _ _ _).symm.trans
      ((congrArg (Subcomplex.homOfLE (facesIn_mono le_sup_left) ≫ ·) hφ₂).trans hφ₁)
  -- the horn at `1` on all vertices but the first
  obtain ⟨φ₃, hφ₃, w₃⟩ := exists_extend_horn p _ e₂ 0
    (by
      rw [Finset.image_erase e₂.injective, he₂, hz₂]
      rintro (((h | h) | h) | h)
      · obtain ⟨i, hi0, hi1, hi⟩ := h.2
        exact hi (by simp [hi0, hi1])
      · exact not_subset_image_firstThree (i := Fin.last (n + 3))
          (by simp [Fin.ext_iff]) (by simp) h
      · obtain ⟨R, hR, hVR⟩ := h
        refine (mem_properLater.1 hR).not_subset fun i hi => ?_
        have hi3 := mem_laterVertices.1 hi
        have := hVR (show i ∈ (Finset.univ.erase (0 : Fin (n + 4))).erase 1 by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff,
            Fin.val_zero, Fin.val_one]; omega)
        simp only [Finset.mem_insert, Fin.ext_iff, val_two, Fin.val_zero, Fin.val_one] at this
        rcases this with h | h | h | h
        · omega
        · omega
        · omega
        · exact h
      · have h2 := he₁.le (h (show (2 : Fin (n + 4)) ∈ _ by simp [Fin.ext_iff, two_mod]))
        simp at h2)
    (fun i hi => by
      rw [Finset.image_erase e₂.injective, he₂]
      have h1 : e₂ i ≠ 1 := fun h => hi (e₂.injective (h.trans hz₂.symm))
      by_cases h2 : e₂ i = 2
      · refine Or.inr (LowerSet.mem_Iic_iff.2 ?_)
        rw [he₁, h2]
        exact Finset.erase_subset_erase _ (Finset.erase_subset _ _)
      · exact Or.inl (Or.inr
          (mem_overThree_properLater (hfar (Fin.succAbove_ne 0 i) h1 h2) (by simp [e₂]))))
    φ₂ v w₂ fun σ hσ hσφ => hf n σ _ hσ (by
      have hmem : (faceMap.{u} e₂).app _ (hornInitialEdge.{u} n).1 =
          (faceMap.{u} (firstThree n)).app _
            ((Δ[2] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 _))) :=
        edge_ext rfl rfl
      rw [hσφ _ _ (hedge (le_sup_left.trans le_sup_left) 0 hmem)]
      exact app_faceMap_edge_long t φ ht (le_sup_left.trans le_sup_left) φ₂ hφ₂' 0 _ _ hmem)
  -- the inner horn at `1` on all vertices
  have hid : ∀ T : Finset (Fin (n + 4)), T.image e₃ = T := fun T => by ext; simp [e₃]
  obtain ⟨φ₄, hφ₄, w₄⟩ := exists_extend_horn p _ e₃ 1
    (by
      rw [hid]
      rintro ((((h | h) | h) | h) | h)
      · obtain ⟨i, hi0, hi1, hi⟩ := h.2
        exact hi (by simp [hi1])
      · exact not_subset_image_firstThree (i := Fin.last (n + 3))
          (by simp [Fin.ext_iff]) (by simp) h
      · obtain ⟨R, hR, hVR⟩ := h
        refine (mem_properLater.1 hR).not_subset fun i hi => ?_
        have hi3 := mem_laterVertices.1 hi
        have := hVR (show i ∈ Finset.univ.erase (1 : Fin (n + 4)) by simp [Fin.ext_iff]; omega)
        simp only [Finset.mem_insert, Fin.ext_iff, val_two, Fin.val_zero, Fin.val_one] at this
        rcases this with h | h | h | h
        · omega
        · omega
        · omega
        · exact h
      · have h2 := he₁.le (h (show (2 : Fin (n + 4)) ∈ _ by simp [Fin.ext_iff, two_mod]))
        simp at h2
      · have h0 := he₂.le (h (show (0 : Fin (n + 4)) ∈ _ by simp))
        simp at h0)
    (fun i hi => by
      rw [hid]
      by_cases h0 : i = 0
      · exact Or.inr (LowerSet.mem_Iic_iff.2 (by rw [he₂, h0]))
      by_cases h2 : i = 2
      · exact Or.inl (Or.inr (LowerSet.mem_Iic_iff.2 (by rw [he₁, h2])))
      exact Or.inl (Or.inl (Or.inr (mem_overThree_properLater (hfar h0 hi h2) (by simp)))))
    φ₃ v w₃ fun σ hσ _ => by
      have := mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions.{u}
        (i := (1 : Fin (n + 4))) (by simp) (by simp [Fin.lt_def]))
      have sq : CommSq σ (Λ[n + 3, 1] : (Δ[n + 3] : SSet.{u}).Subcomplex).ι p (faceMap e₃ ≫ v) :=
        ⟨hσ⟩
      exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  refine ⟨_, ((le_sup_left.trans le_sup_left).trans le_sup_left).trans le_sup_left,
    fun V => ?_, φ₄, ?_, w₄⟩
  · exact Or.inr fun l _ => Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩
  · rw [← hφ₂', ← hφ₃, ← hφ₄, Subcomplex.homOfLE_comp_assoc, Subcomplex.homOfLE_comp_assoc]

end CoCartesianComposition

open CoCartesianCancel CoCartesianComposition

/-- In an inner fibration over the nerve of a category, the long edge of a triangle whose first
and last edges are coCartesian is coCartesian. -/
theorem IsCoCartesianEdge.comp_triangle {D : Type u} [Category.{0} D] {X : SSet.{u}}
    {q : X ⟶ nerve D} (hq : InnerFibration q) (t : X _⦋2⦌)
    (he : IsCoCartesianEdge q (X.δ 2 t)) (hf : IsCoCartesianEdge q (X.δ 0 t)) :
    IsCoCartesianEdge q (X.δ 1 t) := by
  intro n σ₀ τ hσ₀ hd
  let y : ComposableArrows D 2 := q.app _ t
  let c : ComposableArrows D (n + 2) := yonedaEquiv τ
  -- the image of the long edge is the first arrow of the base simplex
  have hd' : (nerve D).δ 1 (q.app _ t) =
      τ.app _ (hornInitialEdge n).1 := by
    rw [← δ_naturality_apply, ← hd]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ _) (hornInitialEdge n)
  replace hd' : (nerve D).δ 1 (q.app _ t) = (nerve D).map
      (stdSimplex.objEquiv (hornInitialEdge.{u} n).1).op (SSet.yonedaEquiv τ) := by
    refine hd'.trans ?_
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply τ]
    rfl
  have h₀ : y.obj' 0 = c.obj' 0 :=
    (congrArg (fun z : ComposableArrows D 1 => z.obj 0) hd' :)
  have h₂ : y.obj' 2 = c.obj' 1 :=
    (congrArg (fun z : ComposableArrows D 1 => z.obj 1) hd' :)
  have hc : y.map' 0 2 = eqToHom h₀ ≫ c.map' 0 1 ≫ eqToHom h₂.symm :=
    Functor.congr_hom hd' (homOfLE (by simp : (0 : Fin 2) ≤ 1))
  let v : (Δ[n + 3] : SSet.{u}) ⟶ nerve D :=
    SSet.yonedaEquiv.symm ((c.δ₀.precomp (y.map' 1 2 ≫ eqToHom h₂)).precomp (y.map' 0 1))
  have hv : stdSimplex.δ 1 ≫ v = τ := by
    apply SSet.yonedaEquiv.injective
    refine (stdSimplex.yonedaEquiv_δ_comp v 1).trans ?_
    refine (congrArg (fun z => (nerve D).δ 1 z) (Equiv.apply_symm_apply _ _)).trans ?_
    refine ComposableArrows.ext_succ h₀ rfl ?_
    change y.map' 0 1 ≫ y.map' 1 2 ≫ eqToHom h₂ = eqToHom h₀ ≫ c.map' 0 1 ≫ eqToHom rfl
    rw [eqToHom_refl, Category.comp_id, ← Category.assoc, ← y.map'_comp 0 1 2, hc,
      Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have ht : SSet.yonedaEquiv.symm t ≫ q = faceMap (firstThree n) ≫ v := by
    apply SSet.yonedaEquiv.injective
    have hlhs : SSet.yonedaEquiv (SSet.yonedaEquiv.symm t ≫ q) = y := by
      rw [SSet.yonedaEquiv_comp]
      exact congrArg (fun z => q.app _ z) (Equiv.apply_symm_apply _ _)
    have hrhs : SSet.yonedaEquiv (faceMap (firstThree n) ≫ v) =
        (nerve D).map (Quiver.Hom.op (X := ⦋2⦌) (Y := ⦋n + 3⦌)
          (SimplexCategory.Hom.mk (firstThree n).toOrderHom))
          ((c.δ₀.precomp (y.map' 1 2 ≫ eqToHom h₂)).precomp (y.map' 0 1)) := by
      refine (SSet.yonedaEquiv_naturality _ v).symm.trans ?_
      exact congrArg (fun z => (nerve D).map _ z) (Equiv.apply_symm_apply _ _)
    rw [hlhs, hrhs]
    refine ComposableArrows.ext₂ rfl rfl h₂ ?_ ?_
    · change y.map' 0 1 = eqToHom rfl ≫ y.map' 0 1 ≫ eqToHom rfl
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    · change y.map' 1 2 = eqToHom rfl ≫ (y.map' 1 2 ≫ eqToHom h₂) ≫ eqToHom h₂.symm
      rw [eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
  obtain ⟨φ, w, hφh, hφt⟩ := exists_longStart q t σ₀ v (by rw [hv]; exact hσ₀) hd ht
  have hlow : IsLowerSet (properLater n : Set (Finset (Fin (n + 4)))) := fun R R' h hR =>
    mem_properLater.2 ((mem_properLater.1 hR).trans_le' h)
  obtain ⟨φ₁, hφ₁, w₁⟩ := exists_extend_overThree q hq φ v w (properLater n) hlow
    fun Q hQ => mem_properLater.1 hQ
  obtain ⟨𝓐, h𝓐, hall, ψ, hψ, wψ⟩ := exists_extend_all q hq t he hf v φ hφt φ₁ hφ₁ w₁
  let ι : (Δ[n + 2] : SSet.{u}) ⟶ (facesIn.{u} 𝓐 : SSet.{u}) :=
    Subcomplex.lift (stdSimplex.δ 1) fun _ _ _ => hall _
  refine ⟨ι ≫ ψ, ?_, by rw [Category.assoc, wψ]; exact hv⟩
  ext j x
  have hx : (stdSimplex.δ.{u} (1 : Fin (n + 4))).app j x.1 ∈
      (facesIn.{u} (longStart n)).obj j := by
    obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).1 x.2
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or] at hl
    refine Or.inl ⟨fun h => ?_, Fin.succAbove 1 l, ?_, Fin.succAbove_ne 1 l, fun h => ?_⟩
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
      exact Fin.succAbove_ne 1 _ hk
    · exact fun h => hl.2 ((Fin.succAbove_eq_zero_iff
        (show (1 : Fin (n + 4)) ≠ 0 from one_ne_zero)).1 h)
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
      exact hl.1 ⟨k, Fin.succAbove_right_injective hk⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hψ j) ⟨_, hx⟩).trans (hφh j x hx)

end InfinityCat
