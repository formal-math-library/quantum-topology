import Canon.Lemmas.InfinityCat.CoCartesianCancel
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# CoCartesian edges of inner fibrations over a quasicategory

`IsCoCartesianEdge.of_triangle` treats a nerve as base.  Here the base `S` is any quasicategory:
a face of a simplex and a triangle meeting it extend to the simplex, which reduces the statements
to horns upstairs.

## Main results

* `InfinityCat.IsCoCartesianEdge.second_of_triangle`: if two edges of a triangle out of its first
  vertex are coCartesian, so is the third (Lurie, *Higher topos theory*, Proposition 2.4.1.7).
* `InfinityCat.IsCoCartesianEdge.long_of_triangle`: a composite of coCartesian edges is
  coCartesian.
* `InfinityCat.isCoCartesianEdge_of_isInvertibleEdge`: invertible edges are coCartesian.

Invertibility of coCartesian edges over degenerate edges is in `CoCartesianInvertible`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace CoCartesianCancel

open SSet.stdSimplex

variable {M : ℕ} {X S : SSet.{u}} {p : X ⟶ S}

/-- The faces on the sets `F ∪ Q` for `Q` in a collection. -/
def stars (F : Finset (Fin (M + 1))) (D : Finset (Finset (Fin (M + 1)))) :
    LowerSet (Finset (Fin (M + 1))) where
  carrier := {V | ∃ Q ∈ D, V ⊆ F ∪ Q}
  lower' := fun _ _ h ⟨Q, hQ, hV⟩ => ⟨Q, hQ, h.trans hV⟩

/-- Membership among the faces on `F ∪ Q`. -/
theorem mem_stars {F : Finset (Fin (M + 1))} {D : Finset (Finset (Fin (M + 1)))}
    {V : Finset (Fin (M + 1))} : V ∈ stars F D ↔ ∃ Q ∈ D, V ⊆ F ∪ Q := Iff.rfl

/-- A map on a union of faces extends over the faces `F ∪ Q`, `Q` in a lower collection `D`, by
horns at the vertex `c` of `F`, in increasing dimension, when the facets opposite to the other
vertices of `F` are given and each such horn has a filler. -/
theorem exists_extend_stars (𝓐 : LowerSet (Finset (Fin (M + 1)))) (F : Finset (Fin (M + 1)))
    (c : Fin (M + 1)) (hc : c ∈ F) (D : Finset (Finset (Fin (M + 1))))
    (hlow : IsLowerSet (D : Set (Finset (Fin (M + 1))))) (hdisj : ∀ Q ∈ D, Disjoint F Q)
    (hfacet : ∀ Q ∈ D, ∀ f ∈ F, f ≠ c → (F ∪ Q).erase f ∈ 𝓐)
    (hnew : ∀ Q ∈ D, F ∪ Q ∉ 𝓐 → (F ∪ Q).erase c ∉ 𝓐)
    (φ : (facesIn.{u} 𝓐 : SSet.{u}) ⟶ X) (v : (Δ[M] : SSet.{u}) ⟶ S)
    (w : φ ≫ p = (facesIn 𝓐).ι ≫ v)
    (fill : ∀ Q ∈ D, F ∪ Q ∉ 𝓐 → ∀ (d : ℕ) (e : Fin (d + 1) ↪o Fin (M + 1)) (i₀ : Fin (d + 1)),
      e i₀ = c → Finset.univ.image e = F ∪ Q →
      ∀ σ : (Λ[d, i₀] : SSet.{u}) ⟶ X,
      σ ≫ p = (Λ[d, i₀] : (Δ[d] : SSet.{u}).Subcomplex).ι ≫ faceMap e ≫ v →
      (∀ (j : SimplexCategoryᵒᵖ) (y : (Λ[d, i₀] : SSet.{u}).obj j)
        (hy : (faceMap.{u} e).app j y.1 ∈ (facesIn.{u} 𝓐).obj j),
        σ.app j y = φ.app j ⟨_, hy⟩) →
      ∃ τ : (Δ[d] : SSet.{u}) ⟶ X, (Λ[d, i₀] : (Δ[d] : SSet.{u}).Subcomplex).ι ≫ τ = σ ∧
        τ ≫ p = faceMap e ≫ v) :
    ∃ ψ : (facesIn.{u} (𝓐 ⊔ stars F D) : SSet.{u}) ⟶ X,
      Subcomplex.homOfLE (facesIn_mono le_sup_left) ≫ ψ = φ ∧
        ψ ≫ p = (facesIn (𝓐 ⊔ stars F D)).ι ≫ v := by
  classical
  induction D using Finset.induction_on_max_value (fun Q : Finset (Fin (M + 1)) => Q.card) with
  | empty =>
    have hle : 𝓐 ⊔ stars F ∅ ≤ 𝓐 :=
      sup_le le_rfl fun V ⟨Q, hQ, _⟩ => absurd hQ (Finset.notMem_empty Q)
    exact ⟨Subcomplex.homOfLE (facesIn_mono hle) ≫ φ, rfl, by rw [Category.assoc, w]; rfl⟩
  | insert Q s hQs hmax ih =>
    have hs : IsLowerSet (s : Set (Finset (Fin (M + 1)))) := fun R R' hR'R hR => by
      rcases Finset.mem_insert.1 (hlow hR'R (Finset.mem_insert_of_mem hR)) with rfl | h
      · exact absurd (Finset.eq_of_subset_of_card_le hR'R (hmax R hR) ▸ hR) hQs
      · exact h
    have hm : ∀ R ∈ s, R ∈ insert Q s := fun R => Finset.mem_insert_of_mem
    obtain ⟨φ₁, hφ₁, w₁⟩ := ih hs (fun R hR => hdisj R (hm R hR))
      (fun R hR => hfacet R (hm R hR)) (fun R hR => hnew R (hm R hR))
      (fun R hR => fill R (hm R hR))
    by_cases hA : F ∪ Q ∈ 𝓐
    · have hle : 𝓐 ⊔ stars F (insert Q s) ≤ 𝓐 ⊔ stars F s := by
        refine sup_le le_sup_left fun V ⟨R, hR, hV⟩ => ?_
        rcases Finset.mem_insert.1 hR with rfl | hR
        · exact Or.inl (𝓐.lower hV hA)
        · exact Or.inr ⟨R, hR, hV⟩
      exact ⟨Subcomplex.homOfLE (facesIn_mono hle) ≫ φ₁, hφ₁,
        by rw [Category.assoc, w₁]; rfl⟩
    have hQ := Finset.mem_insert_self Q s
    obtain ⟨d, hd⟩ : ∃ d, (F ∪ Q).card = d + 1 := ⟨(F ∪ Q).card - 1, by
      have := (show (F ∪ Q).Nonempty from ⟨c, Finset.mem_union_left _ hc⟩).card_pos
      omega⟩
    let e := (F ∪ Q).orderEmbOfFin hd
    have he : Finset.univ.image e = F ∪ Q := Finset.image_orderEmbOfFin_univ _ hd
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, e i₀ = c := by
      have h : c ∈ Finset.univ.image e := by rw [he]; exact Finset.mem_union_left _ hc
      simpa using h
    have herase : ∀ i, (Finset.univ.erase i).image e = (F ∪ Q).erase (e i) := fun i => by
      rw [Finset.image_erase e.injective, he]
    obtain ⟨ψ, hψ, hψp⟩ := exists_extend_horn p (𝓐 ⊔ stars F s) e i₀
      (by
        rw [herase, hi₀]
        rintro (h | ⟨R, hR, hV⟩)
        · exact hnew Q hQ hA h
        · refine hQs (hs (fun i hi => ?_) hR)
          have hiF : i ∉ F := fun h => Finset.disjoint_left.1 (hdisj Q hQ) h hi
          have := hV (Finset.mem_erase.2
            ⟨fun h : i = c => hiF (h ▸ hc), Finset.mem_union_right _ hi⟩)
          exact (Finset.mem_union.1 this).resolve_left hiF)
      (fun i hi => by
        rw [herase]
        have hne : e i ≠ c := fun h => hi (e.injective (h.trans hi₀.symm))
        rcases Finset.mem_union.1 (show e i ∈ F ∪ Q by rw [← he]; simp) with h | h
        · exact Or.inl (hfacet Q hQ _ h hne)
        · refine Or.inr ⟨Q.erase (e i), ?_, fun l hl => ?_⟩
          · rcases Finset.mem_insert.1 (hlow (Finset.erase_subset _ Q) hQ) with h' | h'
            · exact absurd (by rw [h']; exact h) (Finset.notMem_erase (e i) Q)
            · exact h'
          · simp only [Finset.mem_erase, Finset.mem_union] at hl ⊢
            tauto)
      φ₁ v w₁ fun σ hσ hσφ => fill Q hQ hA d e i₀ hi₀ he σ hσ fun j y hy =>
        (hσφ j y (facesIn_mono le_sup_left j hy)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₁ j) ⟨_, hy⟩)
    have hle : 𝓐 ⊔ stars F (insert Q s) ≤
        𝓐 ⊔ stars F s ⊔ LowerSet.Iic (Finset.univ.image e) := by
      refine sup_le (le_sup_left.trans le_sup_left) fun V ⟨R, hR, hV⟩ => ?_
      rcases Finset.mem_insert.1 hR with rfl | hR
      · exact Or.inr (hV.trans he.ge)
      · exact Or.inl (Or.inr ⟨R, hR, hV⟩)
    exact ⟨Subcomplex.homOfLE (facesIn_mono hle) ≫ ψ,
      (congrArg (Subcomplex.homOfLE (facesIn_mono le_sup_left) ≫ ·) hψ).trans hφ₁,
      by rw [Category.assoc, hψp]; rfl⟩

/-- A vertex of a face strictly between two others of it is an inner vertex. -/
theorem inner_index {d : ℕ} (e : Fin (d + 1) ↪o Fin (M + 1)) {i₀ : Fin (d + 1)}
    {a b : Fin (M + 1)} (ha : a ∈ Finset.univ.image e) (hb : b ∈ Finset.univ.image e)
    (hac : a < e i₀) (hcb : e i₀ < b) : 0 < i₀ ∧ i₀ < Fin.last d := by
  obtain ⟨a', -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨b', -, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨lt_of_le_of_lt (Fin.zero_le a') (e.lt_iff_lt.1 hac),
    lt_of_lt_of_le (e.lt_iff_lt.1 hcb) (Fin.le_last b')⟩

/-- An inner horn of a face in a quasicategory has a filler. -/
theorem exists_fill_quasicategory [Quasicategory S] {d : ℕ} (i₀ : Fin (d + 1)) (h₀ : 0 < i₀)
    (h₁ : i₀ < Fin.last d) (σ : (Λ[d, i₀] : SSet.{u}) ⟶ S) :
    ∃ τ : (Δ[d] : SSet.{u}) ⟶ S, (Λ[d, i₀] : (Δ[d] : SSet.{u}).Subcomplex).ι ≫ τ = σ := by
  obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h₀ h₁ σ
  exact ⟨τ, hτ.symm⟩

/-- An inner horn of a face lifts against an inner fibration. -/
theorem exists_fill_innerFibration [InnerFibration p] {d : ℕ} (i₀ : Fin (d + 1)) (h₀ : 0 < i₀)
    (h₁ : i₀ < Fin.last d) (σ : (Λ[d, i₀] : SSet.{u}) ⟶ X) (v : (Δ[d] : SSet.{u}) ⟶ S)
    (hσ : σ ≫ p = (Λ[d, i₀] : (Δ[d] : SSet.{u}).Subcomplex).ι ≫ v) :
    ∃ τ : (Δ[d] : SSet.{u}) ⟶ X, (Λ[d, i₀] : (Δ[d] : SSet.{u}).Subcomplex).ι ≫ τ = σ ∧
      τ ≫ p = v := by
  have := mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions.{u} h₀ h₁)
  have sq : CommSq σ (Λ[d, i₀] : (Δ[d] : SSet.{u}).Subcomplex).ι p v := ⟨hσ⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- A map on a union of faces that has every face extends to the whole simplex. -/
theorem exists_desc_of_forall_mem {𝓐 : LowerSet (Finset (Fin (M + 1)))} (h : ∀ V, V ∈ 𝓐)
    (ψ : (facesIn.{u} 𝓐 : SSet.{u}) ⟶ X) :
    ∃ σ : (Δ[M] : SSet.{u}) ⟶ X, (facesIn 𝓐).ι ≫ σ = ψ :=
  ⟨Subcomplex.lift (𝟙 _) (fun _ _ _ => h _) ≫ ψ, by
    ext j ⟨x, hx⟩
    rfl⟩

variable (n : ℕ)

/-- The list of all vertices but the first. -/
def skipFirst : Fin (n + 3) ↪o Fin (n + 4) :=
  Fin.succAboveOrderEmb (0 : Fin (n + 4))

/-- The facet opposite to the first vertex. -/
theorem image_skipFirst :
    Finset.univ.image (skipFirst n) = Finset.univ.erase (0 : Fin (n + 4)) := by
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  exact ⟨fun ⟨k, hk⟩ => hk ▸ (Fin.succAbove_ne (0 : Fin (n + 4)) k : _), fun h => Fin.exists_succAbove_eq h⟩

/-- The facet opposite to the second vertex. -/
theorem image_skipSecond :
    Finset.univ.image (skipSecond n) = Finset.univ.erase (1 : Fin (n + 4)) := by
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  exact ⟨fun ⟨k, hk⟩ => hk ▸ (Fin.succAbove_ne (1 : Fin (n + 4)) k : _), fun h => Fin.exists_succAbove_eq h⟩

/-- The first three vertices are those of value below three. -/
theorem mem_image_firstThree {i : Fin (n + 4)} :
    i ∈ Finset.univ.image (firstThree n) ↔ i.val < 3 := by
  constructor
  · intro h
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
    exact k.isLt
  · exact fun h => Finset.mem_image.2 ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- A face outside the given ones has a vertex after the third. -/
theorem exists_three_le {Q : Finset (Fin (n + 4))} {F : Finset (Fin (n + 4))}
    {𝓐 : LowerSet (Finset (Fin (n + 4)))} (hF : ∀ i ∈ F, i.val < 3)
    (h𝓐 : LowerSet.Iic (Finset.univ.image (firstThree n)) ≤ 𝓐) (h : F ∪ Q ∉ 𝓐) :
    ∃ b ∈ Q, 3 ≤ b.val := by
  by_contra hne
  simp only [not_exists, not_and, not_le] at hne
  exact h (h𝓐 fun i hi => (mem_image_firstThree n).2
    ((Finset.mem_union.1 hi).elim (hF i) (hne i)))

/-- The facet opposite to the first or second vertex and a triangle on the first three vertices
agreeing with it are glued. -/
theorem exists_start_face (e₁ : Fin (n + 3) ↪o Fin (n + 4)) (i : Fin 3) (x : (Δ[n + 2] : SSet.{u}) ⟶ X)
    (t : (Δ[2] : SSet.{u}) ⟶ X)
    (hgap : ∀ k : Fin 3, firstThree n k ∈ Finset.univ.image e₁ → k ≠ i)
    (ℓ : Fin 2 → Fin (n + 3)) (hℓ : ∀ k, e₁ (ℓ k) = firstThree n (i.succAbove k))
    (hℓm : Monotone ℓ)
    (hxt : stdSimplex.δ i ≫ t = stdSimplex.{u}.map (SimplexCategory.Hom.mk (a := ⦋1⦌) (b := ⦋n + 2⦌) ⟨ℓ, hℓm⟩) ≫ x) :
    ∃ φ : (facesIn.{u} (LowerSet.Iic (Finset.univ.image e₁) ⊔
        LowerSet.Iic (Finset.univ.image (firstThree n))) : SSet.{u}) ⟶ X,
      (∀ (j : SimplexCategoryᵒᵖ) (y : (Δ[n + 2] : SSet.{u}).obj j) (hy),
        φ.app j ⟨(faceMap.{u} e₁).app j y, hy⟩ = x.app j y) ∧
      ∀ (j : SimplexCategoryᵒᵖ) (y : (Δ[2] : SSet.{u}).obj j) (hy),
        φ.app j ⟨(faceMap.{u} (firstThree n)).app j y, hy⟩ = t.app j y := by
  classical
  have hp : ∀ {Y : SSet.{u}} (f g : Y ⟶ Δ[0]), f = g :=
    fun f g => stdSimplex.isTerminalObj₀.hom_ext f g
  let p₀ : X ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from X
  let v₀ : (Δ[n + 3] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have : IsEmpty ((facesIn.{u} (⊥ : LowerSet (Finset (Fin (n + 4)))) : SSet.{u}) _⦋0⦌) :=
    ⟨fun z => z.2⟩
  obtain ⟨φ₀⟩ := nonempty_hom_of_isEmpty
    (X := (facesIn.{u} (⊥ : LowerSet (Finset (Fin (n + 4)))) : SSet.{u})) X
  obtain ⟨φ₁, -, w₁, hφ₁⟩ := exists_extend p₀ ⊥ e₁ φ₀ v₀ (hp _ _) x (hp _ _)
    fun j y hy => absurd hy (by intro h; exact h)
  obtain ⟨φ₂, hφ₂, -, hφ₂t⟩ := exists_extend p₀ _ (firstThree n) φ₁ v₀ w₁ t (hp _ _)
    fun j y hy => by
      have hy' : Finset.univ.image (asOrderHom ((faceMap.{u} (firstThree n)).app j y)) ⊆
          Finset.univ.image e₁ := by
        rcases hy with h | h
        · exact absurd h (fun h => h)
        · exact h
      have hne : ∀ k, asOrderHom y k ≠ i := fun k =>
        hgap _ (hy' (Finset.mem_image.2 ⟨k, Finset.mem_univ _, asOrderHom_faceMap _ _ _⟩))
      have hex : ∀ k, ∃ k', i.succAbove k' = asOrderHom y k := fun k =>
        Fin.exists_succAbove_eq (hne k)
      choose f hf using hex
      let y' : (Δ[1] : SSet.{u}).obj j := stdSimplex.objMk ⟨f, fun a b hab => by
        have := (asOrderHom y).monotone hab
        rw [← hf a, ← hf b] at this
        exact (Fin.succAbove_le_succAbove_iff).1 this⟩
      have h₁ : (stdSimplex.δ.{u} i).app j y' = y := stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hf)))
      let z : (Δ[n + 2] : SSet.{u}).obj j :=
        (stdSimplex.{u}.map (SimplexCategory.Hom.mk (a := ⦋1⦌) (b := ⦋n + 2⦌) ⟨ℓ, hℓm⟩)).app j y'
      have h₂ : (faceMap.{u} e₁).app j z = (faceMap.{u} (firstThree n)).app j y :=
        stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun k => (hℓ (f k)).trans (congrArg (firstThree n) (hf k)))))
      have hz : (faceMap.{u} e₁).app j z ∈
          (facesIn.{u} (⊥ ⊔ LowerSet.Iic (Finset.univ.image e₁))).obj j := h₂.symm ▸ hy
      have h₃ := hφ₁ j z hz
      have h₄ := ConcreteCategory.congr_hom (NatTrans.congr_app hxt j) y'
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h₄
      rw [h₁] at h₄
      rw [h₄]
      refine Eq.trans (congrArg (fun a => φ₁.app j a) (Subtype.ext h₂.symm)) h₃
  refine ⟨Subcomplex.homOfLE (facesIn_mono (sup_le_sup_right le_sup_right _)) ≫ φ₂,
    fun j y hy => ?_, fun j y hy => hφ₂t j y _⟩
  have hy₁ : (faceMap.{u} e₁).app j y ∈
      (facesIn.{u} (⊥ ⊔ LowerSet.Iic (Finset.univ.image e₁))).obj j :=
    Or.inr fun l hl => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
      exact Finset.mem_image.2 ⟨asOrderHom y k, Finset.mem_univ _, rfl⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₂ j) ⟨_, hy₁⟩).trans (hφ₁ j y hy₁)

variable {n}

/-- In a quasicategory the facet opposite to the first vertex and a triangle on the first three
vertices that agree extend to a simplex. -/
theorem exists_simplex_of_first_face [Quasicategory S] (x : (Δ[n + 2] : SSet.{u}) ⟶ S)
    (t : S _⦋2⦌) (h : S.δ 0 t = x.app _ (hornInitialEdge n).1) :
    ∃ v : (Δ[n + 3] : SSet.{u}) ⟶ S, stdSimplex.δ 0 ≫ v = x ∧
      faceMap (firstThree n) ≫ v = SSet.yonedaEquiv.symm t := by
  classical
  obtain ⟨φ, hφx, hφt⟩ := exists_start_face n (skipFirst n) 0 x (SSet.yonedaEquiv.symm t)
    (fun k hk => by
      rintro rfl
      rw [image_skipFirst] at hk
      exact Finset.ne_of_mem_erase hk rfl)
    ![0, 1] (fun k => by fin_cases k <;> rfl)
    (fun a b hab => by fin_cases a <;> fin_cases b <;> first | exact le_rfl | exact Fin.zero_le _
                                                             | exact absurd hab (by decide))
    (by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, h, SSet.yonedaEquiv_comp]
      exact congrArg (fun z => x.app _ z) (edge_ext rfl rfl))
  let R : Finset (Fin (n + 4)) := (Finset.univ.erase 0).erase 1
  have hR : ∀ Q ∈ R.powerset, ∀ i ∈ Q, i ≠ 0 ∧ i ≠ 1 := fun Q hQ i hi => by
    have := Finset.mem_powerset.1 hQ hi
    simp only [R, Finset.mem_erase] at this
    exact ⟨this.2.1, this.1⟩
  let p₀ : S ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from S
  obtain ⟨ψ, hψ, -⟩ := exists_extend_stars (p := p₀)
    (LowerSet.Iic (Finset.univ.image (skipFirst n)) ⊔
      LowerSet.Iic (Finset.univ.image (firstThree n)))
    {0, 1} 1 (by simp) R.powerset
    (fun a b hab ha => Finset.mem_powerset.2 (hab.trans (Finset.mem_powerset.1 ha)))
    (fun Q hQ => by
      rw [Finset.disjoint_left]
      intro i hi hiQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      exact hi.elim (hR Q hQ i hiQ).1 (hR Q hQ i hiQ).2)
    (fun Q hQ f hf hf1 => by
      obtain rfl : f = 0 := by simpa [hf1] using hf
      exact Or.inl fun i hi => (image_skipFirst n).symm ▸
        Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hi, Finset.mem_univ _⟩)
    (fun Q hQ hA h => by
      obtain ⟨b, hb, hb3⟩ := exists_three_le n (fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp) le_sup_right hA
      rcases h with h | h
      · refine Finset.ne_of_mem_erase ((image_skipFirst n).le (h (Finset.mem_erase.2
          ⟨?_, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩))) rfl
        simp
      · exact not_subset_image_firstThree (Finset.mem_erase.2
          ⟨(hR Q hQ b hb).2, Finset.mem_union_right _ hb⟩) hb3 h)
    φ (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun Q hQ hA d e i₀ hi₀ he σ _ _ => by
      obtain ⟨b, hb, hb3⟩ := exists_three_le n (fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp) le_sup_right hA
      obtain ⟨h₀, h₁⟩ := inner_index e (i₀ := i₀) (a := 0) (b := b) (by rw [he]; simp)
        (by rw [he]; exact Finset.mem_union_right _ hb) (by rw [hi₀]; simp)
        (by rw [hi₀, Fin.lt_def, Fin.val_one]; omega)
      obtain ⟨τ, hτ⟩ := exists_fill_quasicategory i₀ h₀ h₁ σ
      exact ⟨τ, hτ, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
  obtain ⟨v, hv⟩ := exists_desc_of_forall_mem (fun V => by
    refine Or.inr ⟨R, Finset.mem_powerset.2 le_rfl, fun i _ => ?_⟩
    simp only [R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
      Finset.mem_univ, and_true]
    tauto) ψ
  have key : ∀ (j : SimplexCategoryᵒᵖ) (z : (Δ[n + 3] : SSet.{u}).obj j) (hz),
      v.app j z = φ.app j ⟨z, hz⟩ := fun j z hz =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hv j)
      ⟨z, facesIn_mono le_sup_left j hz⟩).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hψ j) ⟨z, hz⟩)
  refine ⟨v, ?_, ?_⟩
  · ext j y
    have hy : (stdSimplex.δ.{u} (0 : Fin (n + 4))).app j y ∈
        (facesIn.{u} (LowerSet.Iic (Finset.univ.image (skipFirst n)) ⊔
          LowerSet.Iic (Finset.univ.image (firstThree n)))).obj j :=
      Or.inl fun l hl => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
        exact Finset.mem_image.2 ⟨asOrderHom y k, Finset.mem_univ _, rfl⟩
    exact (key j _ hy).trans (hφx j y hy)
  · ext j y
    have hy : (faceMap.{u} (firstThree n)).app j y ∈
        (facesIn.{u} (LowerSet.Iic (Finset.univ.image (skipFirst n)) ⊔
          LowerSet.Iic (Finset.univ.image (firstThree n)))).obj j :=
      Or.inr fun l hl => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
        exact Finset.mem_image.2 ⟨asOrderHom y k, Finset.mem_univ _, rfl⟩
    exact (key j _ hy).trans (hφt j y hy)

/-- The subsets of a set form a lower collection. -/
theorem isLowerSet_powerset (R : Finset (Fin (M + 1))) :
    IsLowerSet (R.powerset : Set (Finset (Fin (M + 1)))) :=
  fun _ _ hab ha => Finset.mem_powerset.2 (hab.trans (Finset.mem_powerset.1 ha))

/-- A member of a subset of the vertices after the third has value at least three. -/
theorem val_three_le_of_mem {Q : Finset (Fin (n + 4))}
    (hQ : Q ⊆ Finset.univ.filter fun i : Fin (n + 4) => 3 ≤ i.val) {i : Fin (n + 4)} (hi : i ∈ Q) :
    3 ≤ i.val := (Finset.mem_filter.1 (hQ hi)).2

/-- Two is reduced modulo the number of vertices. -/
theorem two_mod (n : ℕ) : 2 % (n + 4) = 2 := Nat.mod_eq_of_lt (by omega)

/-- The value of the third vertex. -/
theorem val_two (n : ℕ) : ((2 : Fin (n + 4)) : ℕ) = 2 := by simp [two_mod]

/-- In a quasicategory the facet opposite to the second vertex and a triangle on the first three
vertices that agree extend to a simplex: first the facet opposite to the first vertex is filled,
then the whole, all by inner horns at the third vertex. -/
theorem exists_simplex_of_second_face [Quasicategory S] (x : (Δ[n + 2] : SSet.{u}) ⟶ S)
    (t : S _⦋2⦌) (h : S.δ 1 t = x.app _ (hornInitialEdge n).1) :
    ∃ v : (Δ[n + 3] : SSet.{u}) ⟶ S, stdSimplex.δ 1 ≫ v = x ∧
      faceMap (firstThree n) ≫ v = SSet.yonedaEquiv.symm t := by
  classical
  obtain ⟨φ, hφx, hφt⟩ := exists_start_face n (skipSecond n) 1 x (SSet.yonedaEquiv.symm t)
    (fun k hk => by
      rintro rfl
      rw [image_skipSecond] at hk
      exact Finset.ne_of_mem_erase hk rfl)
    ![0, 1] (fun k => by
      fin_cases k
      · exact skipSecond_zero n
      · exact Fin.succAbove_of_le_castSucc (1 : Fin (n + 4)) (1 : Fin (n + 3)) le_rfl)
    (fun a b hab => by fin_cases a <;> fin_cases b <;> first | exact le_rfl | exact Fin.zero_le _
                                                             | exact absurd hab (by decide))
    (by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, h, SSet.yonedaEquiv_comp]
      exact congrArg (fun z => x.app _ z) (edge_ext rfl rfl))
  let R : Finset (Fin (n + 4)) := Finset.univ.filter fun i => 3 ≤ i.val
  have hR : ∀ Q ∈ R.powerset, ∀ i ∈ Q, 3 ≤ i.val := fun Q hQ i hi =>
    val_three_le_of_mem (Finset.mem_powerset.1 hQ) hi
  let p₀ : S ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from S
  let 𝓐₀ : LowerSet (Finset (Fin (n + 4))) := LowerSet.Iic (Finset.univ.image (skipSecond n)) ⊔
    LowerSet.Iic (Finset.univ.image (firstThree n))
  obtain ⟨ψ₁, hψ₁, w₁⟩ := exists_extend_stars (p := p₀) 𝓐₀ {1, 2} 2 (by simp) R.powerset
    (isLowerSet_powerset R)
    (fun Q hQ => by
      rw [Finset.disjoint_left]
      intro i hi hiQ
      have := hR Q hQ i hiQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [two_mod] at this)
    (fun Q hQ f hf hf2 => by
      obtain rfl : f = 1 := by simpa [hf2] using hf
      exact Or.inl fun i hi => (image_skipSecond n).symm ▸
        Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hi, Finset.mem_univ _⟩)
    (fun Q hQ hA h => by
      obtain ⟨b, hb, hb3⟩ := exists_three_le n (fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [two_mod]) le_sup_right hA
      rcases h with h | h
      · refine Finset.ne_of_mem_erase ((image_skipSecond n).le (h (Finset.mem_erase.2
          ⟨?_, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩))) rfl
        simp [Fin.ext_iff, two_mod]
      · exact not_subset_image_firstThree (Finset.mem_erase.2
          ⟨fun h' => by rw [h'] at hb3; simp [two_mod] at hb3, Finset.mem_union_right _ hb⟩) hb3 h)
    φ (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun Q hQ hA d e i₀ hi₀ he σ _ _ => by
      obtain ⟨b, hb, hb3⟩ := exists_three_le n (fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [two_mod]) le_sup_right hA
      obtain ⟨h₀, h₁⟩ := inner_index e (i₀ := i₀) (a := 1) (b := b) (by rw [he]; simp)
        (by rw [he]; exact Finset.mem_union_right _ hb) (by rw [hi₀, Fin.lt_def]; simp [two_mod])
        (by rw [hi₀, Fin.lt_def, val_two]; omega)
      obtain ⟨τ, hτ⟩ := exists_fill_quasicategory i₀ h₀ h₁ σ
      exact ⟨τ, hτ, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
  obtain ⟨ψ₂, hψ₂, -⟩ := exists_extend_stars (p := p₀) (𝓐₀ ⊔ stars {1, 2} R.powerset)
    {0, 1, 2} 2 (by simp) R.powerset (isLowerSet_powerset R)
    (fun Q hQ => by
      rw [Finset.disjoint_left]
      intro i hi hiQ
      have := hR Q hQ i hiQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> simp [two_mod] at this)
    (fun Q hQ f hf hf2 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · refine Or.inr ⟨Q, hQ, fun i hi => ?_⟩
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hi ⊢
        tauto
      · exact Or.inl (Or.inl fun i hi => (image_skipSecond n).symm ▸
          Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hi, Finset.mem_univ _⟩)
      · exact absurd rfl hf2)
    (fun Q hQ hA h => by
      obtain ⟨b, hb, hb3⟩ := exists_three_le n (fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> simp [two_mod]) (le_sup_right.trans le_sup_left) hA
      have h1 : (1 : Fin (n + 4)) ∈ (({0, 1, 2} : Finset (Fin (n + 4))) ∪ Q).erase 2 :=
        Finset.mem_erase.2 ⟨by simp [Fin.ext_iff, two_mod], by simp⟩
      have h0 : (0 : Fin (n + 4)) ∈ (({0, 1, 2} : Finset (Fin (n + 4))) ∪ Q).erase 2 :=
        Finset.mem_erase.2 ⟨by simp [Fin.ext_iff, two_mod], by simp⟩
      rcases h with (h | h) | ⟨Q', hQ', h⟩
      · exact Finset.ne_of_mem_erase ((image_skipSecond n).le (h h1)) rfl
      · exact not_subset_image_firstThree (Finset.mem_erase.2
          ⟨fun h' => by rw [h'] at hb3; simp [two_mod] at hb3, Finset.mem_union_right _ hb⟩) hb3 h
      · rcases Finset.mem_union.1 (h h0) with h | h
        · simp [Fin.ext_iff, two_mod] at h
        · simpa using hR Q' hQ' _ h)
    ψ₁ (stdSimplex.isTerminalObj₀.from _) w₁
    (fun Q hQ hA d e i₀ hi₀ he σ _ _ => by
      obtain ⟨b, hb, hb3⟩ := exists_three_le n (fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> simp [two_mod]) (le_sup_right.trans le_sup_left) hA
      obtain ⟨h₀, h₁⟩ := inner_index e (i₀ := i₀) (a := 1) (b := b) (by rw [he]; simp)
        (by rw [he]; exact Finset.mem_union_right _ hb) (by rw [hi₀, Fin.lt_def]; simp [two_mod])
        (by rw [hi₀, Fin.lt_def, val_two]; omega)
      obtain ⟨τ, hτ⟩ := exists_fill_quasicategory i₀ h₀ h₁ σ
      exact ⟨τ, hτ, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
  obtain ⟨v, hv⟩ := exists_desc_of_forall_mem (fun V => by
    refine Or.inr ⟨R, Finset.mem_powerset.2 le_rfl, fun i _ => ?_⟩
    simp only [R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_zero, Fin.val_one, val_two]
    omega) ψ₂
  have key : ∀ (j : SimplexCategoryᵒᵖ) (z : (Δ[n + 3] : SSet.{u}).obj j) (hz),
      v.app j z = φ.app j ⟨z, hz⟩ := fun j z hz =>
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hv j)
      ⟨z, facesIn_mono (le_sup_left.trans le_sup_left) j hz⟩).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hψ₂ j)
        ⟨z, facesIn_mono le_sup_left j hz⟩)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hψ₁ j) ⟨z, hz⟩)
  refine ⟨v, ?_, ?_⟩
  · ext j y
    have hy : (stdSimplex.δ.{u} (1 : Fin (n + 4))).app j y ∈ (facesIn.{u} 𝓐₀).obj j :=
      Or.inl fun l hl => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
        exact Finset.mem_image.2 ⟨asOrderHom y k, Finset.mem_univ _, rfl⟩
    exact (key j _ hy).trans (hφx j y hy)
  · ext j y
    have hy : (faceMap.{u} (firstThree n)).app j y ∈ (facesIn.{u} 𝓐₀).obj j :=
      Or.inr fun l hl => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
        exact Finset.mem_image.2 ⟨asOrderHom y k, Finset.mem_univ _, rfl⟩
    exact (key j _ hy).trans (hφt j y hy)

/-- A horn at the first vertex of the facet opposite to the second and a triangle on the first
three vertices that agree are glued. -/
theorem exists_start_second (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X) (t : X _⦋2⦌)
    (v : (Δ[n + 3] : SSet.{u}) ⟶ S) (hσ₀ : σ₀ ≫ p = Λ[n + 2, 0].ι ≫ stdSimplex.δ 1 ≫ v)
    (hd : σ₀.app _ (hornInitialEdge n) = X.δ 1 t)
    (ht : SSet.yonedaEquiv.symm t ≫ p = faceMap (firstThree n) ≫ v) :
    ∃ (𝓑 : LowerSet (Finset (Fin (n + 4))))
      (φ : (facesIn.{u} (𝓑 ⊔ LowerSet.Iic (Finset.univ.image (firstThree n))) : SSet.{u}) ⟶ X),
      (∀ V, V ∈ 𝓑 ↔ 1 ∉ V ∧ ∃ i, i ≠ 0 ∧ i ≠ 1 ∧ i ∉ V) ∧
      φ ≫ p = (facesIn (𝓑 ⊔ LowerSet.Iic (Finset.univ.image (firstThree n)))).ι ≫ v ∧
      (∀ (j : SimplexCategoryᵒᵖ) (y : (Λ[n + 2, 0] : SSet.{u}).obj j) (hy),
        φ.app j ⟨(stdSimplex.δ.{u} (1 : Fin (n + 4))).app j y.1, hy⟩ = σ₀.app j y) ∧
      ∀ (j : SimplexCategoryᵒᵖ) (y : (Δ[2] : SSet.{u}).obj j) (hy),
        φ.app j ⟨(faceMap.{u} (firstThree n)).app j y, hy⟩ =
          (SSet.yonedaEquiv.symm t).app j y := by
  classical
  let 𝓑 : LowerSet (Finset (Fin (n + 4))) :=
    { carrier := {V | 1 ∉ V ∧ ∃ i : Fin (n + 4), i ≠ 0 ∧ i ≠ 1 ∧ i ∉ V}
      lower' := fun _ _ h ⟨h₀, i, hi₀, hi₁, hi⟩ =>
        ⟨fun h' => h₀ (h h'), i, hi₀, hi₁, fun h' => hi (h h')⟩ }
  have hret : ∀ b : Fin (n + 4), b ≠ 1 → skipSecond n ((0 : Fin (n + 3)).predAbove b) = b := by
    intro b hb
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hb
    have : (0 : Fin (n + 3)).predAbove ((1 : Fin (n + 4)).succAbove k) = k := by
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
      · rw [Fin.succAbove_ne_zero_zero (show (1 : Fin (n + 4)) ≠ 0 from one_ne_zero)]
        rfl
      · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]), Fin.predAbove_zero_succ]
    rw [← hk, this]
    rfl
  let r : (facesIn.{u} 𝓑 : SSet.{u}) ⟶ (Λ[n + 2, 0] : SSet.{u}) :=
    Subcomplex.lift ((facesIn 𝓑).ι ≫ stdSimplex.σ (0 : Fin (n + 3))) (by
      rintro j _ ⟨⟨x, h1, i, hi0, hi1, hi⟩, rfl⟩
      rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
      refine ⟨(0 : Fin (n + 3)).predAbove i, ?_⟩
      rintro (⟨k, hk⟩ | hk)
      · refine hi (Finset.mem_image.2 ⟨k, Finset.mem_univ _, ?_⟩)
        have h1' : asOrderHom x k ≠ 1 := fun h =>
          h1 (Finset.mem_image.2 ⟨k, Finset.mem_univ _, h⟩)
        rw [← hret _ h1', ← hret _ hi1]
        exact congrArg (skipSecond n) hk
      · rw [Set.mem_singleton_iff] at hk
        exact hi0 (((hret i hi1).symm.trans (congrArg (skipSecond n) hk)).trans
          (skipSecond_zero n)))
  have hr : ∀ (j : SimplexCategoryᵒᵖ) (x : (facesIn.{u} 𝓑).obj j),
      (stdSimplex.δ.{u} (1 : Fin (n + 4))).app j (r.app j x).1 = x.1 := fun j x => by
    refine stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
    exact hret (asOrderHom x.1 k) fun h => x.2.1 (Finset.mem_image.2 ⟨k, Finset.mem_univ _, h⟩)
  have w₀ : (r ≫ σ₀) ≫ p = (facesIn 𝓑).ι ≫ v := by
    ext j x
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ j) (r.app j x)
    exact h.trans (congrArg (fun z => v.app j z) (hr j x))
  have hedge : SSet.yonedaEquiv.symm (hornInitialEdge n) ≫ σ₀ =
      stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm t := by
    rw [yonedaEquiv_symm_comp, hd, stdSimplex.δ_comp_yonedaEquiv_symm]
  obtain ⟨φ, hφ₀, w, hφt⟩ :=
    exists_extend p 𝓑 (firstThree n) (r ≫ σ₀) v w₀ (SSet.yonedaEquiv.symm t) ht (by
      intro j y hy
      have h1 : ∀ k, asOrderHom y k ≠ 1 := fun k h =>
        hy.1 (Finset.mem_image.2 ⟨k, Finset.mem_univ _, by rw [asOrderHom_faceMap, h]; rfl⟩)
      let y' := (stdSimplex.σ.{u} (0 : Fin 2)).app j y
      have hy' : (stdSimplex.δ.{u} (1 : Fin 3)).app j y' = y := by
        refine stdSimplex.objEquiv.injective
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
        have := h1 k
        change Fin.succAbove 1 ((0 : Fin 2).predAbove (asOrderHom y k)) = asOrderHom y k
        revert this
        generalize asOrderHom y k = b
        revert b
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
      rw [h, hy'])
  refine ⟨𝓑, φ, fun V => Iff.rfl, w, fun j y hy => ?_, hφt⟩
  have hy' : (stdSimplex.δ.{u} (1 : Fin (n + 4))).app j y.1 ∈ (facesIn.{u} 𝓑).obj j := by
    obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).1 y.2
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or] at hl
    refine ⟨fun h => ?_, skipSecond n l, fun h => hl.2 ((skipSecond n).injective
      (h.trans (skipSecond_zero n).symm)), Fin.succAbove_ne (1 : Fin (n + 4)) l, fun h => ?_⟩
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
      exact Fin.succAbove_ne (1 : Fin (n + 4)) _ hk
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
      exact hl.1 ⟨k, (skipSecond n).injective hk⟩
  have hry : r.app j ⟨_, hy'⟩ = y := by
    apply Subtype.ext
    refine stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
    exact (skipSecond n).injective (hret _ (Fin.succAbove_ne (1 : Fin (n + 4)) (asOrderHom y.1 k)))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₀ j) ⟨_, hy'⟩).trans ?_
  exact congrArg (fun z => σ₀.app j z) hry

end CoCartesianCancel

open CoCartesianCancel

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- In an inner fibration over a quasicategory, the third edge of a triangle whose edges out of
the first vertex are coCartesian is coCartesian. -/
theorem IsCoCartesianEdge.second_of_triangle [Quasicategory S] (hp : InnerFibration p)
    (t : X _⦋2⦌) (he : IsCoCartesianEdge p (X.δ 2 t)) (hf : IsCoCartesianEdge p (X.δ 1 t)) :
    IsCoCartesianEdge p (X.δ 0 t) := by
  intro n σ₀ τ hσ₀ hd
  obtain ⟨v, hv, ht⟩ := exists_simplex_of_first_face τ (p.app _ t) (by
    rw [← δ_naturality_apply, ← hd]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ _) (hornInitialEdge n))
  subst hv
  exact exists_fill_of_triangle hp t he hf n σ₀ v hσ₀ hd
    ((yonedaEquiv_symm_comp _ _).trans ht.symm)

/-- In an inner fibration over a quasicategory, a composite of coCartesian edges is
coCartesian. -/
theorem IsCoCartesianEdge.long_of_triangle [Quasicategory S] (hp : InnerFibration p)
    (t : X _⦋2⦌) (he : IsCoCartesianEdge p (X.δ 2 t)) (hg : IsCoCartesianEdge p (X.δ 0 t)) :
    IsCoCartesianEdge p (X.δ 1 t) := by
  classical
  intro n σ₀ τ hσ₀ hd
  obtain ⟨v, hv, ht⟩ := exists_simplex_of_second_face τ (p.app _ t) (by
    rw [← δ_naturality_apply, ← hd]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ _) (hornInitialEdge n))
  subst hv
  obtain ⟨𝓑, φ, h𝓑, w, hφh, hφt⟩ := exists_start_second σ₀ t v hσ₀ hd
    ((yonedaEquiv_symm_comp _ _).trans ht.symm)
  let 𝓐 := 𝓑 ⊔ LowerSet.Iic (Finset.univ.image (firstThree n))
  have hpt : ∀ Q ∈ properTail n, ∀ i ∈ Q, i ≠ 0 ∧ i ≠ 1 := fun Q hQ i hi => by
    have := (mem_properTail.1 hQ).1 hi
    simp only [CoCartesianCancel.tail, Finset.mem_erase] at this
    exact ⟨this.2.1, this.1⟩
  -- the edge of the faces given at the start over an edge of the triangle
  have hedge : ∀ (i : Fin 3) (z : (Δ[n + 3] : SSet.{u}) _⦋1⦌) (hz : z ∈ (facesIn.{u} 𝓐).obj _),
      z = (faceMap.{u} (firstThree n)).app _
        ((Δ[2] : SSet.{u}).δ i (SSet.yonedaEquiv (𝟙 _))) → φ.app _ ⟨z, hz⟩ = X.δ i t := by
    intro i z hz hzi
    subst hzi
    refine (hφt _ _ hz).trans ((δ_naturality_apply (SSet.yonedaEquiv.symm t) i _).trans ?_)
    exact congrArg (fun z => X.δ i z) (yonedaEquiv_symm_app_id t)
  obtain ⟨φ₁, hφ₁, w₁⟩ := exists_extend_stars (p := p) 𝓐 {0, 1} 0 (by simp) (properTail n)
    (fun a b hab ha => mem_properTail.2 ((mem_properTail.1 ha).trans_le' hab))
    (fun Q hQ => by
      rw [Finset.disjoint_left]
      intro i hi hiQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      exact hi.elim (hpt Q hQ i hiQ).1 (hpt Q hQ i hiQ).2)
    (fun Q hQ f hf hf0 => by
      obtain rfl : f = 1 := by simpa [hf0] using hf
      obtain ⟨k, hk, hkQ⟩ := Finset.exists_of_ssubset (mem_properTail.1 hQ)
      simp only [CoCartesianCancel.tail, Finset.mem_erase] at hk
      refine Or.inl ((h𝓑 _).2 ⟨Finset.notMem_erase _ _, k, hk.2.1, hk.1, fun h => ?_⟩)
      simp [hkQ, hk.1, hk.2.1] at h)
    (fun Q hQ hA h => by
      obtain ⟨b, hb, hb3⟩ := exists_three_le n (fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp) le_sup_right hA
      rcases h with h | h
      · exact ((h𝓑 _).1 h).1 (Finset.mem_erase.2 ⟨one_ne_zero, by simp⟩)
      · exact not_subset_image_firstThree (Finset.mem_erase.2
          ⟨(hpt Q hQ b hb).1, Finset.mem_union_right _ hb⟩) hb3 h)
    φ v w (fun Q hQ hA d e i₀ hi₀ heimg σ hσ hagree => by
      obtain ⟨b, hb, hb3⟩ := exists_three_le n (fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp) le_sup_right hA
      have hmem : ∀ i ∈ ({0, 1} : Finset (Fin (n + 4))) ∪ Q, ∃ i', e i' = i := fun i hi => by
        rw [← heimg] at hi
        simpa using hi
      obtain ⟨o, ho⟩ := hmem 1 (by simp)
      obtain ⟨b', hb'⟩ := hmem b (Finset.mem_union_right _ hb)
      have h0o : i₀ < o := e.lt_iff_lt.1 (by rw [hi₀, ho]; simp)
      have hob : o < b' := e.lt_iff_lt.1 (by rw [ho, hb', Fin.lt_def, Fin.val_one]; omega)
      obtain rfl : i₀ = 0 := le_antisymm (e.le_iff_le.1 (by rw [hi₀]; exact Fin.zero_le _))
        (Fin.zero_le _)
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by
        have := b'.isLt
        have : o.val < b'.val := hob
        have : 0 < o.val := h0o
        omega⟩
      have ho1 : o = 1 := by
        have h1 : e 1 ≤ e o := e.le_iff_le.2 (Fin.le_def.2 (show 1 ≤ o.val from h0o))
        have h2 : e 0 < e 1 := e.lt_iff_lt.2 (by simp)
        refine e.injective (le_antisymm ?_ h1)
        rw [ho]
        rw [hi₀] at h2
        rw [Fin.le_def, Fin.val_one]
        exact h2
      subst ho1
      refine he m σ _ hσ ?_
      have hzeq : (faceMap.{u} e).app _ (hornInitialEdge.{u} m).1 =
          (faceMap.{u} (firstThree n)).app _
            ((Δ[2] : SSet.{u}).δ 2 (SSet.yonedaEquiv (𝟙 _))) := edge_ext hi₀ ho
      have hz : (faceMap.{u} e).app _ (hornInitialEdge.{u} m).1 ∈ (facesIn.{u} 𝓐).obj _ := by
        rw [hzeq]
        exact Or.inr fun l hl => by
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
          exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
      exact (hagree _ _ hz).trans (hedge 2 _ hz hzeq))
  let e₀ := skipFirst n
  have hmem₁ : ∀ V ∈ 𝓐 ⊔ stars {0, 1} (properTail n),
      ¬ CoCartesianCancel.tail n ⊆ V := by
    intro V hV htail
    have hb : ∀ i : Fin (n + 4), i ≠ 0 → i ≠ 1 → i ∈ V := fun i h0 h1 =>
      htail (by simp [CoCartesianCancel.tail, h0, h1])
    rcases hV with (h | h) | ⟨R, hR, hVR⟩
    · obtain ⟨-, i, hi0, hi1, hi⟩ := (h𝓑 V).1 h
      exact hi (hb i hi0 hi1)
    · exact not_subset_image_firstThree
        (hb (Fin.last (n + 3)) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])) (by simp) h
    · refine (mem_properTail.1 hR).not_subset fun i hi => ?_
      simp only [CoCartesianCancel.tail, Finset.mem_erase, Finset.mem_univ, and_true] at hi
      simpa [hi.1, hi.2] using hVR (hb i hi.2 hi.1)
  have hover : ∀ i : Fin (n + 4), i ≠ 0 → i ≠ 1 →
      Finset.univ.erase i ∈ stars {0, 1} (properTail n) := fun i hi0 hi1 =>
    ⟨(CoCartesianCancel.tail n).erase i,
      mem_properTail.2 (Finset.erase_ssubset (by simp [CoCartesianCancel.tail, hi0, hi1])),
      fun l hl => by
        simp only [CoCartesianCancel.tail, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_union, Finset.mem_univ, and_true] at hl ⊢
        tauto⟩
  obtain ⟨φ₂, hφ₂, w₂⟩ := exists_extend_horn p _ e₀ 0
    (fun h => hmem₁ _ h fun i hi => by
      simp only [CoCartesianCancel.tail, Finset.mem_erase, Finset.mem_univ, and_true] at hi
      obtain ⟨k, hk⟩ : ∃ k, e₀ k = i := Fin.exists_succAbove_eq hi.2
      refine Finset.mem_image.2 ⟨k, Finset.mem_erase.2 ⟨fun h0 => hi.1 ?_, Finset.mem_univ _⟩, hk⟩
      rw [← hk, h0]
      rfl)
    (fun i hi => by
      refine Or.inr (LowerSet.lower _ (fun l hl => ?_) (hover (e₀ i) (Fin.succAbove_ne (0 : Fin (n + 4)) i : _)
        (fun h => hi (e₀.injective h))))
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
      exact Finset.mem_erase.2
        ⟨fun h => Finset.ne_of_mem_erase hk (e₀.injective h), Finset.mem_univ _⟩)
    φ₁ v w₁ fun σ hσ hσφ => hg n σ _ hσ (by
      have hzeq : (faceMap.{u} e₀).app _ (hornInitialEdge.{u} n).1 =
          (faceMap.{u} (firstThree n)).app _
            ((Δ[2] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 _))) := edge_ext rfl rfl
      have hz : (faceMap.{u} e₀).app _ (hornInitialEdge.{u} n).1 ∈ (facesIn.{u} 𝓐).obj _ := by
        rw [hzeq]
        exact Or.inr fun l hl => by
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
          exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
      rw [hσφ _ _ (facesIn_mono le_sup_left _ hz)]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₁ _) ⟨_, hz⟩).trans
        (hedge 0 _ hz hzeq))
  let e₃ : Fin (n + 4) ↪o Fin (n + 4) := (OrderIso.refl _).toOrderEmbedding
  have hid : ∀ T : Finset (Fin (n + 4)), T.image e₃ = T := fun T => by ext; simp [e₃]
  obtain ⟨φ₃, hφ₃, w₃⟩ := exists_extend_horn p _ e₃ 1
    (by
      rw [hid]
      rintro (h | h)
      · exact hmem₁ _ h fun i hi => Finset.mem_erase.2
          ⟨Finset.ne_of_mem_erase hi, Finset.mem_univ _⟩
      · obtain ⟨k, -, hk⟩ := Finset.mem_image.1
          (h (Finset.mem_erase.2 ⟨(by simp : (0 : Fin (n + 4)) ≠ 1), Finset.mem_univ _⟩))
        exact Fin.succAbove_ne (0 : Fin (n + 4)) k hk)
    (fun i hi => by
      rw [hid]
      by_cases hi0 : i = 0
      · refine Or.inr fun l hl => ?_
        obtain ⟨k, hk⟩ : ∃ k, e₀ k = l :=
          Fin.exists_succAbove_eq fun h => Finset.ne_of_mem_erase hl (h.trans hi0.symm)
        exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩
      · exact Or.inl (Or.inr (hover i hi0 hi)))
    φ₂ v w₂ fun σ hσ _ => exists_fill_innerFibration (p := p) 1 Fin.zero_lt_one
      (by rw [Fin.lt_def, Fin.val_one, Fin.val_last]; omega) σ _ hσ
  obtain ⟨σ, hσ⟩ := exists_desc_of_forall_mem
    (fun V => Or.inr fun l _ => Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩) φ₃
  refine ⟨stdSimplex.δ 1 ≫ σ, ?_, ?_⟩
  · ext j y
    have hy : (stdSimplex.δ.{u} (1 : Fin (n + 4))).app j y.1 ∈ (facesIn.{u} 𝓐).obj j := by
      refine Or.inl ((h𝓑 _).2 ?_)
      obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).1 y.2
      simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or] at hl
      refine ⟨fun h => ?_, skipSecond n l, fun h => hl.2 ((skipSecond n).injective
        (h.trans (skipSecond_zero n).symm)), Fin.succAbove_ne (1 : Fin (n + 4)) l, fun h => ?_⟩
      · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
        exact Fin.succAbove_ne (1 : Fin (n + 4)) _ hk
      · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
        exact hl.1 ⟨k, (skipSecond n).injective hk⟩
    refine ((((ConcreteCategory.congr_hom (NatTrans.congr_app hσ j) ⟨_,
      facesIn_mono ((le_sup_left.trans le_sup_left).trans le_sup_left) j hy⟩).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₃ j) ⟨_,
        facesIn_mono (le_sup_left.trans le_sup_left) j hy⟩)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₂ j) ⟨_,
        facesIn_mono le_sup_left j hy⟩)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₁ j) ⟨_, hy⟩)).trans (hφh j y hy)
  · rw [Category.assoc]
    congr 1
    ext j y
    have hy : y ∈ (facesIn.{u} (𝓐 ⊔ stars {0, 1} (properTail n) ⊔
        LowerSet.Iic (Finset.univ.image e₀) ⊔ LowerSet.Iic (Finset.univ.image e₃))).obj j :=
      Or.inr fun l _ => Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩
    exact (congrArg (fun z => p.app j z)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hσ j) ⟨y, hy⟩)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app w₃ j) ⟨y, hy⟩)

/-- In an inner fibration over a quasicategory an invertible edge is coCartesian. -/
theorem isCoCartesianEdge_of_isInvertibleEdge [Quasicategory S] (hp : InnerFibration p)
    {x y : X _⦋0⦌} (e : Edge x y) (he : X.IsInvertibleEdge e.edge) :
    IsCoCartesianEdge p e.edge :=
  fun n σ₀ τ w hd => by
    have := hp
    obtain ⟨I⟩ := he
    exact SSet.JoyalHorn.exists_lift_horn_zero_of_isEquivalenceEdge σ₀ τ w (hornInitialEdge n)
      rfl rfl ⟨I.ofEq hd.symm⟩

/-- A degenerate edge is coCartesian for an inner fibration over a quasicategory. -/
theorem isCoCartesianEdge_σ [Quasicategory S] (hp : InnerFibration p) (x : X _⦋0⦌) :
    IsCoCartesianEdge p (X.σ 0 x) :=
  isCoCartesianEdge_of_isInvertibleEdge hp (Edge.id x) ⟨(Edge.InvStruct.invStructId x).ofEq rfl⟩

end InfinityCat
