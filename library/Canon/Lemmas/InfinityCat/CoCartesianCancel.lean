import Canon.InfinityCat.CoCartesian
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.Order.UpperLower.Principal

/-!
# Cancellation of coCartesian edges

Let `p : X ⟶ N(D)` be an inner fibration to the nerve of a category and let a triangle of `X`
have coCartesian edges out of its first vertex.  Then its third edge is coCartesian
(`InfinityCat.IsCoCartesianEdge.of_triangle`), the only-if half of HTT 2.4.1.7.

A horn on the third edge is filled by coning it off at the new first vertex: the faces that
contain the new vertex are filled by inner horns, in increasing dimension, and the last two
faces by the horns at the new vertex, whose first edges are the two given coCartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace CoCartesianCancel

open SSet.stdSimplex

variable {M d : ℕ}

/-- The union of those faces of `Δ[M]` whose sets of vertices belong to `𝓐`. -/
def facesIn (𝓐 : LowerSet (Finset (Fin (M + 1)))) : (Δ[M] : SSet.{u}).Subcomplex where
  obj _ := {x | Finset.univ.image (asOrderHom x) ∈ 𝓐}
  map {_ _} a x hx := 𝓐.lower (fun i hi => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_image.2 ⟨a.unop.toOrderHom j, Finset.mem_univ _, rfl⟩) hx

theorem facesIn_mono {𝓐 𝓐' : LowerSet (Finset (Fin (M + 1)))} (h : 𝓐 ≤ 𝓐') :
    facesIn.{u} 𝓐 ≤ facesIn 𝓐' :=
  fun _ _ hx => h hx

/-- The map of standard simplices onto a face, given by the increasing list of its vertices. -/
def faceMap (e : Fin (d + 1) ↪o Fin (M + 1)) : (Δ[d] : SSet.{u}) ⟶ Δ[M] :=
  stdSimplex.map (SimplexCategory.Hom.mk e.toOrderHom)

theorem asOrderHom_faceMap (e : Fin (d + 1) ↪o Fin (M + 1)) {j : SimplexCategoryᵒᵖ}
    (y : (Δ[d] : SSet.{u}).obj j) (i : Fin (j.unop.len + 1)) :
    asOrderHom ((faceMap.{u} e).app j y) i = e (asOrderHom y i) :=
  rfl

instance (e : Fin (d + 1) ↪o Fin (M + 1)) : Mono (faceMap.{u} e) := by
  have : ∀ j, Mono ((faceMap.{u} e).app j) := fun j => by
    refine (mono_iff_injective _).2 fun x y h => stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => e.injective ?_)))
    exact congrArg (fun z : (Δ[M] : SSet.{u}).obj j => asOrderHom z i) h
  exact NatTrans.mono_of_mono_app _

/-- The simplices of `Δ[d]` sent into a union of faces are those of the horn at `i₀`, if all
facets of the image but the one opposite to `i₀` belong to the union. -/
theorem preimage_facesIn_faceMap {𝓐 : LowerSet (Finset (Fin (M + 1)))}
    (e : Fin (d + 1) ↪o Fin (M + 1)) (i₀ : Fin (d + 1))
    (hT : (Finset.univ.erase i₀).image e ∉ 𝓐)
    (hA : ∀ i, i ≠ i₀ → (Finset.univ.erase i).image e ∈ 𝓐) :
    (facesIn.{u} 𝓐).preimage (faceMap e) = Λ[d, i₀] := by
  ext j y
  change Finset.univ.image (asOrderHom ((faceMap.{u} e).app j y)) ∈ 𝓐 ↔
    Set.range (asOrderHom y) ∪ {i₀} ≠ Set.univ
  constructor
  · intro hy h
    refine hT (𝓐.lower (fun i hi => ?_) hy)
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hi
    rcases Set.eq_univ_iff_forall.1 h i' with ⟨k, rfl⟩ | h'
    · exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩
    · exact absurd h' (Finset.ne_of_mem_erase hi')
  · intro h
    obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).1 h
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or] at hl
    refine 𝓐.lower (fun i hi => ?_) (hA l hl.2)
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_image.2
      ⟨_, Finset.mem_erase.2 ⟨fun h' => hl.1 ⟨k, h'⟩, Finset.mem_univ _⟩, rfl⟩

variable {X S : SSet.{u}} (p : X ⟶ S)

/-- A map on a union of faces over `v` extends over one more face, along a simplex of it that
agrees with the map on the overlap. -/
theorem exists_extend (𝓐 : LowerSet (Finset (Fin (M + 1))))
    (e : Fin (d + 1) ↪o Fin (M + 1)) (φ : (facesIn.{u} 𝓐 : SSet.{u}) ⟶ X)
    (v : (Δ[M] : SSet.{u}) ⟶ S) (w : φ ≫ p = (facesIn 𝓐).ι ≫ v) (τ : (Δ[d] : SSet.{u}) ⟶ X)
    (hτ : τ ≫ p = faceMap e ≫ v)
    (hagree : ∀ (j : SimplexCategoryᵒᵖ) (y : (Δ[d] : SSet.{u}).obj j)
      (hy : (faceMap.{u} e).app j y ∈ (facesIn.{u} 𝓐).obj j),
      φ.app j ⟨_, hy⟩ = τ.app j y) :
    ∃ ψ : (facesIn.{u} (𝓐 ⊔ LowerSet.Iic (Finset.univ.image e)) : SSet.{u}) ⟶ X,
      Subcomplex.homOfLE (facesIn_mono le_sup_left) ≫ ψ = φ ∧
        ψ ≫ p = (facesIn (𝓐 ⊔ LowerSet.Iic (Finset.univ.image e))).ι ≫ v ∧
        ∀ (j : SimplexCategoryᵒᵖ) (y : (Δ[d] : SSet.{u}).obj j) (hy),
          ψ.app j ⟨(faceMap.{u} e).app j y, hy⟩ = τ.app j y := by
  let g := faceMap.{u} e
  have sq : Subcomplex.BicartSq (facesIn 𝓐 ⊓ Subcomplex.range g) (facesIn 𝓐)
      (Subcomplex.range g) (facesIn 𝓐 ⊔ Subcomplex.range g) := ⟨rfl, rfl⟩
  have hw : Subcomplex.homOfLE sq.le₁₂ ≫ φ =
      Subcomplex.homOfLE sq.le₁₃ ≫ inv (Subcomplex.toRange g) ≫ τ := by
    ext j ⟨x, hx, y, rfl⟩
    have : (inv (Subcomplex.toRange g)).app j ((Subcomplex.toRange g).app j y) = y := by
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, IsIso.hom_inv_id]
      rfl
    exact (hagree j y hx).trans (congrArg (τ.app j) this.symm)
  let χ := sq.isPushout.desc φ (inv (Subcomplex.toRange g) ≫ τ) hw
  have hχ₂ : Subcomplex.toRange g ≫ Subcomplex.homOfLE sq.le₃₄ ≫ χ = τ := by
    rw [sq.isPushout.inr_desc, IsIso.hom_inv_id_assoc]
  have hle : facesIn.{u} (𝓐 ⊔ LowerSet.Iic (Finset.univ.image e)) ≤
      facesIn 𝓐 ⊔ Subcomplex.range g := by
    intro j x hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · refine Or.inr ?_
      have hmem : ∀ k, ∃ i, e i = asOrderHom x k := fun k => by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1
          (hx (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩))
        exact ⟨i, hi⟩
      choose f hf using hmem
      refine ⟨stdSimplex.objMk ⟨f, fun a b hab => e.le_iff_le.1 ?_⟩, ?_⟩
      · rw [hf, hf]
        exact (asOrderHom x).monotone hab
      · exact stdSimplex.objEquiv.injective
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hf)))
  refine ⟨Subcomplex.homOfLE hle ≫ χ, sq.isPushout.inl_desc _ _ hw, ?_, fun j y hy => ?_⟩
  · have : χ ≫ p = (facesIn 𝓐 ⊔ Subcomplex.range g).ι ≫ v := by
      apply sq.isPushout.hom_ext
      · rw [sq.isPushout.inl_desc_assoc]
        exact w
      · rw [sq.isPushout.inr_desc_assoc, Category.assoc, hτ]
        exact IsIso.inv_hom_id_assoc (Subcomplex.toRange g) ((Subcomplex.range g).ι ≫ v)
    rw [Category.assoc, this]
    rfl
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hχ₂ j) y

/-- A map on a union of faces over `v` extends over one more face of which exactly the facet
opposite to `i₀` is new, if the horn so obtained has a filler. -/
theorem exists_extend_horn (𝓐 : LowerSet (Finset (Fin (M + 1))))
    (e : Fin (d + 1) ↪o Fin (M + 1)) (i₀ : Fin (d + 1))
    (hT : (Finset.univ.erase i₀).image e ∉ 𝓐)
    (hA : ∀ i, i ≠ i₀ → (Finset.univ.erase i).image e ∈ 𝓐)
    (φ : (facesIn.{u} 𝓐 : SSet.{u}) ⟶ X) (v : (Δ[M] : SSet.{u}) ⟶ S)
    (w : φ ≫ p = (facesIn 𝓐).ι ≫ v)
    (fill : ∀ σ : (Λ[d, i₀] : SSet.{u}) ⟶ X,
      σ ≫ p = (Λ[d, i₀] : (Δ[d] : SSet.{u}).Subcomplex).ι ≫ faceMap e ≫ v →
      (∀ (j : SimplexCategoryᵒᵖ) (y : (Λ[d, i₀] : SSet.{u}).obj j)
        (hy : (faceMap.{u} e).app j y.1 ∈ (facesIn.{u} 𝓐).obj j),
        σ.app j y = φ.app j ⟨_, hy⟩) →
      ∃ τ : (Δ[d] : SSet.{u}) ⟶ X, (Λ[d, i₀] : (Δ[d] : SSet.{u}).Subcomplex).ι ≫ τ = σ ∧
        τ ≫ p = faceMap e ≫ v) :
    ∃ ψ : (facesIn.{u} (𝓐 ⊔ LowerSet.Iic (Finset.univ.image e)) : SSet.{u}) ⟶ X,
      Subcomplex.homOfLE (facesIn_mono le_sup_left) ≫ ψ = φ ∧
        ψ ≫ p = (facesIn (𝓐 ⊔ LowerSet.Iic (Finset.univ.image e))).ι ≫ v := by
  have hh := preimage_facesIn_faceMap.{u} e i₀ hT hA
  obtain ⟨τ, hτ, hτp⟩ := fill
    (Subcomplex.homOfLE hh.ge ≫ (facesIn 𝓐).fromPreimage (faceMap e) ≫ φ)
    (by rw [Category.assoc, Category.assoc, w]; rfl) fun _ _ _ => rfl
  obtain ⟨ψ, h₁, h₂, -⟩ := exists_extend p 𝓐 e φ v w τ hτp fun j y hy =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hτ j) ⟨y, hh.le j hy⟩).symm
  exact ⟨ψ, h₁, h₂⟩

variable {n : ℕ}

/-- The faces of `Δ[n + 3]` in the horn on the vertices other than `0`. -/
def hornFaces (n : ℕ) : LowerSet (Finset (Fin (n + 4))) where
  carrier := {V | 0 ∉ V ∧ ∃ i : Fin (n + 4), i ≠ 0 ∧ i ≠ 1 ∧ i ∉ V}
  lower' _ _ h := fun ⟨h₀, i, hi₀, hi₁, hi⟩ =>
    ⟨fun h' => h₀ (h h'), i, hi₀, hi₁, fun h' => hi (h h')⟩

/-- The vertices after the first two. -/
def tail (n : ℕ) : Finset (Fin (n + 4)) :=
  (Finset.univ.erase 0).erase 1

/-- The faces on the first two vertices and a member of a collection of sets of later ones. -/
def over (D : Finset (Finset (Fin (n + 4)))) : LowerSet (Finset (Fin (n + 4))) where
  carrier := {V | ∃ Q ∈ D, V ⊆ insert 0 (insert 1 Q)}
  lower' := fun _ _ h ⟨Q, hQ, hV⟩ => ⟨Q, hQ, h.trans hV⟩

/-- The increasing list of the first three vertices. -/
def firstThree (n : ℕ) : Fin 3 ↪o Fin (n + 4) :=
  Fin.castLEOrderEmb (by omega)

/-- The faces given at the start. -/
def start (n : ℕ) : LowerSet (Finset (Fin (n + 4))) :=
  hornFaces n ⊔ LowerSet.Iic (Finset.univ.image (firstThree n))

theorem not_subset_image_firstThree {V : Finset (Fin (n + 4))} {i : Fin (n + 4)}
    (hi : i ∈ V) (h : 3 ≤ i.val) : ¬ V ⊆ Finset.univ.image (firstThree n) := fun hV => by
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (hV hi)
  have : i.val = k.val := by rw [← hk]; rfl
  omega

/-- The faces on the first two vertices and proper sets of later ones are filled by inner
horns. -/
theorem exists_extend_over (hp : InnerFibration p)
    (φ : (facesIn.{u} (start n) : SSet.{u}) ⟶ X) (v : (Δ[n + 3] : SSet.{u}) ⟶ S)
    (w : φ ≫ p = (facesIn (start n)).ι ≫ v) (D : Finset (Finset (Fin (n + 4))))
    (hlow : IsLowerSet (D : Set (Finset (Fin (n + 4))))) (hD : ∀ Q ∈ D, Q ⊂ tail n) :
    ∃ ψ : (facesIn.{u} (start n ⊔ over D) : SSet.{u}) ⟶ X,
      Subcomplex.homOfLE (facesIn_mono le_sup_left) ≫ ψ = φ ∧
        ψ ≫ p = (facesIn (start n ⊔ over D)).ι ≫ v := by
  classical
  induction D using Finset.induction_on_max_value (fun Q : Finset (Fin (n + 4)) => Q.card) with
  | empty =>
    have hle : start n ⊔ over ∅ ≤ start n :=
      sup_le le_rfl fun V ⟨Q, hQ, _⟩ => absurd hQ (Finset.notMem_empty Q)
    exact ⟨Subcomplex.homOfLE (facesIn_mono hle) ≫ φ, rfl, by rw [Category.assoc, w]; rfl⟩
  | insert Q s hQs hmax ih =>
    have hs : IsLowerSet (s : Set (Finset (Fin (n + 4)))) := fun R R' hR'R hR => by
      rcases Finset.mem_insert.1 (hlow hR'R (Finset.mem_insert_of_mem hR)) with rfl | h
      · exact absurd (Finset.eq_of_subset_of_card_le hR'R (hmax R hR) ▸ hR) hQs
      · exact h
    obtain ⟨φ₁, hφ₁, w₁⟩ := ih hs fun R hR => hD R (Finset.mem_insert_of_mem hR)
    obtain ⟨hQ, hQne⟩ := Finset.ssubset_iff_subset_ne.1 (hD Q (Finset.mem_insert_self Q s))
    have h01 : ∀ i ∈ Q, i ≠ 0 ∧ i ≠ 1 := fun i hi => by
      have := hQ hi
      simp only [tail, Finset.mem_erase] at this
      exact ⟨this.2.1, this.1⟩
    by_cases hsmall : ∀ i ∈ Q, i.val < 3
    · have hle : start n ⊔ over (insert Q s) ≤ start n ⊔ over s := by
        refine sup_le le_sup_left fun V ⟨R, hR, hV⟩ => ?_
        rcases Finset.mem_insert.1 hR with rfl | hR
        · refine Or.inl (Or.inr fun i hi => ?_)
          have hi3 : i.val < 3 := by
            rcases Finset.mem_insert.1 (hV hi) with rfl | hi'
            · simp
            rcases Finset.mem_insert.1 hi' with rfl | hi'
            · simp
            · exact hsmall i hi'
          exact Finset.mem_image.2 ⟨⟨i.val, hi3⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · exact Or.inr ⟨R, hR, hV⟩
      exact ⟨Subcomplex.homOfLE (facesIn_mono hle) ≫ φ₁,
        by rw [Subcomplex.homOfLE_comp_assoc, hφ₁], by rw [Category.assoc, w₁]; rfl⟩
    simp only [not_forall, not_lt] at hsmall
    obtain ⟨b, hb, hb3⟩ := hsmall
    let T := insert 0 (insert 1 Q)
    obtain ⟨d, hd⟩ : ∃ d, T.card = d + 1 := ⟨T.card - 1, by
      have := (show T.Nonempty from ⟨0, Finset.mem_insert_self _ _⟩).card_pos
      omega⟩
    let e := T.orderEmbOfFin hd
    have he : Finset.univ.image e = T := Finset.image_orderEmbOfFin_univ T hd
    have hmem : ∀ i ∈ T, ∃ i', e i' = i := fun i hi => by
      rw [← he] at hi
      simpa using hi
    obtain ⟨a', ha'⟩ := hmem 0 (Finset.mem_insert_self _ _)
    obtain ⟨j', hj'⟩ := hmem 1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨b', hb'⟩ := hmem b (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb))
    have haj : a' < j' := e.lt_iff_lt.1 (by rw [ha', hj']; simp)
    have hjb : j' < b' := e.lt_iff_lt.1 (by rw [hj', hb', Fin.lt_def, Fin.val_one]; omega)
    have herase : ∀ i, (Finset.univ.erase i).image e = T.erase (e i) := fun i => by
      rw [Finset.image_erase e.injective, he]
    obtain ⟨ψ, hψ, hψp⟩ := exists_extend_horn p (start n ⊔ over s) e j'
      (by
        rw [herase, hj']
        have h0 : (0 : Fin (n + 4)) ∈ T.erase 1 := by simp [T]
        have hbT : b ∈ T.erase 1 := Finset.mem_erase.2
          ⟨(h01 b hb).2, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb)⟩
        rintro ((h | h) | ⟨R, hR, hV⟩)
        · exact h.1 h0
        · exact not_subset_image_firstThree hbT hb3 h
        · refine hQs (hs (fun i hi => ?_) hR)
          have hiV := hV (Finset.mem_erase.2 ⟨(h01 i hi).2,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi)⟩)
          rcases Finset.mem_insert.1 hiV with h | h
          · exact absurd h (h01 i hi).1
          rcases Finset.mem_insert.1 h with h | h
          · exact absurd h (h01 i hi).2
          · exact h)
      (fun i hi => by
        rw [herase]
        have hne : e i ≠ 1 := fun h => hi (e.injective (h.trans hj'.symm))
        rcases Finset.mem_insert.1 (show e i ∈ T by rw [← he]; simp) with h | h
        · -- the facet without the new vertex lies in the horn
          obtain ⟨k, hk, hkQ⟩ := Finset.exists_of_ssubset (hD Q (Finset.mem_insert_self Q s))
          simp only [tail, Finset.mem_erase] at hk
          refine Or.inl (Or.inl ⟨by rw [h]; simp, k, hk.2.1, hk.1, fun hk' => ?_⟩)
          simp only [T, Finset.mem_erase, Finset.mem_insert, hkQ, hk.1, hk.2.1,
            or_self, and_false] at hk'
        rcases Finset.mem_insert.1 h with h | h
        · exact absurd h hne
        · refine Or.inr ⟨Q.erase (e i), ?_, fun l hl => ?_⟩
          · rcases Finset.mem_insert.1
              (hlow (Finset.erase_subset _ Q) (Finset.mem_insert_self Q s)) with h' | h'
            · exact absurd (by rw [h']; exact h) (Finset.notMem_erase (e i) Q)
            · exact h'
          · simp only [T, Finset.mem_erase, Finset.mem_insert] at hl ⊢
            tauto)
      φ₁ v w₁ fun σ hσ _ => by
        have := mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions.{u}
          (lt_of_le_of_lt (Fin.zero_le a') haj) (lt_of_lt_of_le hjb (Fin.le_last b')))
        have sq : CommSq σ (Λ[d, j'] : (Δ[d] : SSet.{u}).Subcomplex).ι p (faceMap e ≫ v) := ⟨hσ⟩
        exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
    have hle : start n ⊔ over (insert Q s) ≤
        start n ⊔ over s ⊔ LowerSet.Iic (Finset.univ.image e) := by
      refine sup_le (le_sup_left.trans le_sup_left) fun V ⟨R, hR, hV⟩ => ?_
      rcases Finset.mem_insert.1 hR with rfl | hR
      · exact Or.inr (hV.trans he.ge)
      · exact Or.inl (Or.inr ⟨R, hR, hV⟩)
    exact ⟨Subcomplex.homOfLE (facesIn_mono hle) ≫ ψ,
      by rw [← hφ₁, ← hψ, Subcomplex.homOfLE_comp_assoc, Subcomplex.homOfLE_comp_assoc],
      by rw [Category.assoc, hψp]; rfl⟩

theorem predAbove_firstThree (n : ℕ) (i : Fin 3) :
    (0 : Fin (n + 3)).predAbove (firstThree n i) = ![0, 1] ((0 : Fin 2).predAbove i) := by
  rcases i with ⟨_ | _ | _ | _, h⟩
  · rfl
  · rfl
  · rfl
  · omega

/-- A horn on the third edge of a triangle and the triangle form a map on the faces given at
the start. -/
theorem exists_start (t : X _⦋2⦌) (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X)
    (v : (Δ[n + 3] : SSet.{u}) ⟶ S) (hσ₀ : σ₀ ≫ p = Λ[n + 2, 0].ι ≫ stdSimplex.δ 0 ≫ v)
    (hd : σ₀.app _ (hornInitialEdge n) = X.δ 0 t)
    (ht : SSet.yonedaEquiv.symm t ≫ p = faceMap (firstThree n) ≫ v) :
    ∃ φ : (facesIn.{u} (start n) : SSet.{u}) ⟶ X, φ ≫ p = (facesIn (start n)).ι ≫ v ∧
      (∀ (j : SimplexCategoryᵒᵖ) (y : (Λ[n + 2, 0] : SSet.{u}).obj j) (hy),
        φ.app j ⟨(stdSimplex.δ.{u} (0 : Fin (n + 4))).app j y.1, hy⟩ = σ₀.app j y) ∧
      ∀ (j : SimplexCategoryᵒᵖ) (y : (Δ[2] : SSet.{u}).obj j) (hy),
        φ.app j ⟨(faceMap.{u} (firstThree n)).app j y, hy⟩ =
          (SSet.yonedaEquiv.symm t).app j y := by
  -- the horn, moved to the vertices after the first
  let r : (facesIn.{u} (hornFaces n) : SSet.{u}) ⟶ (Λ[n + 2, 0] : SSet.{u}) :=
    Subcomplex.lift ((facesIn (hornFaces n)).ι ≫ stdSimplex.σ (0 : Fin (n + 3))) (by
      rintro j _ ⟨⟨x, h0, i, hi0, hi1, hi⟩, rfl⟩
      rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
      refine ⟨i.pred hi0, ?_⟩
      rintro (⟨k, hk⟩ | hk)
      · refine hi (Finset.mem_image.2 ⟨k, Finset.mem_univ _, ?_⟩)
        have h0' : asOrderHom x k ≠ 0 := fun h =>
          h0 (Finset.mem_image.2 ⟨k, Finset.mem_univ _, h⟩)
        have hk' : (0 : Fin (n + 3)).predAbove (asOrderHom x k) = i.pred hi0 := hk
        rw [Fin.predAbove_zero_of_ne_zero h0'] at hk'
        exact Fin.pred_inj.1 hk'
      · exact hi1 (by rw [← Fin.succ_pred i hi0, Set.mem_singleton_iff.1 hk]; rfl))
  have hr : ∀ (j : SimplexCategoryᵒᵖ) (x : (facesIn.{u} (hornFaces n)).obj j),
      (stdSimplex.δ.{u} (0 : Fin (n + 4))).app j (r.app j x).1 = x.1 := fun j x => by
    refine stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
    have h0' : asOrderHom x.1 k ≠ 0 := fun h =>
      x.2.1 (Finset.mem_image.2 ⟨k, Finset.mem_univ _, h⟩)
    change Fin.succAbove 0 ((0 : Fin (n + 3)).predAbove (asOrderHom x.1 k)) = asOrderHom x.1 k
    rw [Fin.predAbove_zero_of_ne_zero h0', Fin.zero_succAbove, Fin.succ_pred]
  have w₀ : (r ≫ σ₀) ≫ p = (facesIn (hornFaces n)).ι ≫ v := by
    ext j x
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ j) (r.app j x)
    exact h.trans (congrArg (fun z => v.app j z) (hr j x))
  -- the triangle agrees with it on their common edge
  have hedge : SSet.yonedaEquiv.symm (hornInitialEdge n) ≫ σ₀ =
      stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm t := by
    rw [yonedaEquiv_symm_comp, hd, stdSimplex.δ_comp_yonedaEquiv_symm]
  have hagree : ∀ (j : SimplexCategoryᵒᵖ) (y : (Δ[2] : SSet.{u}).obj j)
      (hy : (faceMap.{u} (firstThree n)).app j y ∈ (facesIn.{u} (hornFaces n)).obj j),
      (r ≫ σ₀).app j ⟨_, hy⟩ = (SSet.yonedaEquiv.symm t).app j y := by
    intro j y hy
    let y' := (stdSimplex.σ.{u} (0 : Fin 2)).app j y
    have h0 : ∀ k, asOrderHom y k ≠ 0 := fun k h =>
      hy.1 (Finset.mem_image.2 ⟨k, Finset.mem_univ _, by rw [asOrderHom_faceMap, h]; rfl⟩)
    have hy' : (stdSimplex.δ.{u} (0 : Fin 3)).app j y' = y := by
      refine stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
      change Fin.succAbove 0 ((0 : Fin 2).predAbove (asOrderHom y k)) = asOrderHom y k
      rw [Fin.predAbove_zero_of_ne_zero (h0 k), Fin.zero_succAbove, Fin.succ_pred]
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
    exists_extend p (hornFaces n) (firstThree n) (r ≫ σ₀) v w₀ (SSet.yonedaEquiv.symm t) ht hagree
  refine ⟨φ, w, fun j y hy => ?_, hφt⟩
  have hy' : (stdSimplex.δ.{u} (0 : Fin (n + 4))).app j y.1 ∈
      (facesIn.{u} (hornFaces n)).obj j := by
    obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).1 y.2
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or] at hl
    refine ⟨fun h => ?_, l.succ, Fin.succ_ne_zero l,
      fun h => hl.2 (Fin.succ_injective _ h), fun h => ?_⟩
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
      exact Fin.succ_ne_zero _ hk
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
      exact hl.1 ⟨k, Fin.succ_injective _ hk⟩
  have hry : r.app j ⟨_, hy'⟩ = y := by
    apply Subtype.ext
    refine stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
    exact Fin.predAbove_zero_succ
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₀ j) ⟨_, hy'⟩).trans ?_
  exact congrArg (fun z => σ₀.app j z) hry

/-- The proper sets of later vertices. -/
def properTail (n : ℕ) : Finset (Finset (Fin (n + 4))) :=
  (tail n).powerset.erase (tail n)

theorem mem_properTail {Q : Finset (Fin (n + 4))} : Q ∈ properTail n ↔ Q ⊂ tail n := by
  rw [properTail, Finset.mem_erase, Finset.mem_powerset, Finset.ssubset_iff_subset_ne, and_comm]

/-- The facets opposite to the later vertices lie over proper sets of later ones. -/
theorem erase_mem_over {i : Fin (n + 4)} (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
    Finset.univ.erase i ∈ over (properTail n) := by
  refine ⟨(tail n).erase i, mem_properTail.2 (Finset.erase_ssubset ?_), fun l hl => ?_⟩
  · simp [tail, hi0, hi1]
  · simp only [tail, Finset.mem_erase, Finset.mem_insert, Finset.mem_univ, and_true] at hl ⊢
    tauto

/-- A set with all later vertices is not among the faces filled by inner horns. -/
theorem notMem_of_forall_mem {V : Finset (Fin (n + 4))}
    (hV : ∀ i, i ≠ 0 → i ≠ 1 → i ∈ V) : V ∉ start n ⊔ over (properTail n) := by
  intro h
  rcases h with (h | h) | ⟨R, hR, hVR⟩
  · obtain ⟨i, hi0, hi1, hi⟩ := h.2
    exact hi (hV i hi0 hi1)
  · exact not_subset_image_firstThree
      (hV (Fin.last (n + 3)) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])) (by simp) h
  · refine (mem_properTail.1 hR).not_subset fun i hi => ?_
    simp only [tail, Finset.mem_erase, Finset.mem_univ, and_true] at hi
    simpa [hi.1, hi.2] using hVR (hV i hi.2 hi.1)

/-- The edges of the triangle out of its first vertex, as edges of the faces given at the
start. -/
theorem app_faceMap_edge {𝓐 : LowerSet (Finset (Fin (n + 4)))} (t : X _⦋2⦌)
    (φ : (facesIn.{u} (start n) : SSet.{u}) ⟶ X)
    (ht : ∀ (j : SimplexCategoryᵒᵖ) (y : (Δ[2] : SSet.{u}).obj j) (hy),
      φ.app j ⟨(faceMap.{u} (firstThree n)).app j y, hy⟩ = (SSet.yonedaEquiv.symm t).app j y)
    (h : start n ≤ 𝓐) (ψ : (facesIn.{u} 𝓐 : SSet.{u}) ⟶ X)
    (hψ : Subcomplex.homOfLE (facesIn_mono h) ≫ ψ = φ) (i : Fin 3)
    (z : (Δ[n + 3] : SSet.{u}) _⦋1⦌) (hz : z ∈ (facesIn.{u} 𝓐).obj _)
    (hzi : z = (faceMap.{u} (firstThree n)).app _
      ((Δ[2] : SSet.{u}).δ i (SSet.yonedaEquiv (𝟙 _)))) :
    ψ.app _ ⟨z, hz⟩ = X.δ i t := by
  subst hzi
  have h3 : (faceMap.{u} (firstThree n)).app _
      ((Δ[2] : SSet.{u}).δ i (SSet.yonedaEquiv (𝟙 _))) ∈ (facesIn.{u} (start n)).obj _ :=
    Or.inr fun l hl => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
      exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hψ _) ⟨_, h3⟩).trans
    ((ht _ _ h3).trans ?_)
  refine (δ_naturality_apply (SSet.yonedaEquiv.symm t) i _).trans ?_
  exact congrArg (fun z => X.δ i z) (yonedaEquiv_symm_app_id t)

/-- The list of all vertices but the second. -/
def skipSecond (n : ℕ) : Fin (n + 3) ↪o Fin (n + 4) :=
  Fin.succAboveOrderEmb (1 : Fin (n + 4))

theorem skipSecond_zero (n : ℕ) : skipSecond n 0 = 0 :=
  Fin.succAbove_ne_zero_zero (show (1 : Fin (n + 4)) ≠ 0 from one_ne_zero)

/-- Two edges of a standard simplex with the same two vertices are equal. -/
theorem edge_ext {N : ℕ} {a b : (Δ[N] : SSet.{u}) _⦋1⦌}
    (h₀ : asOrderHom a 0 = asOrderHom b 0) (h₁ : asOrderHom a 1 = asOrderHom b 1) : a = b := by
  refine stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
  fin_cases k
  · exact h₀
  · exact h₁

/-- The face opposite to the second vertex is filled by the coCartesian edge to that of its
second vertex, and then the whole simplex by the other coCartesian edge. -/
theorem exists_extend_top (t : X _⦋2⦌) (he : IsCoCartesianEdge p (X.δ 2 t))
    (hf : IsCoCartesianEdge p (X.δ 1 t)) (v : (Δ[n + 3] : SSet.{u}) ⟶ S)
    (φ : (facesIn.{u} (start n) : SSet.{u}) ⟶ X)
    (ht : ∀ (j : SimplexCategoryᵒᵖ) (y : (Δ[2] : SSet.{u}).obj j) (hy),
      φ.app j ⟨(faceMap.{u} (firstThree n)).app j y, hy⟩ = (SSet.yonedaEquiv.symm t).app j y)
    (φ₁ : (facesIn.{u} (start n ⊔ over (properTail n)) : SSet.{u}) ⟶ X)
    (hφ₁ : Subcomplex.homOfLE (facesIn_mono le_sup_left) ≫ φ₁ = φ)
    (w₁ : φ₁ ≫ p = (facesIn (start n ⊔ over (properTail n))).ι ≫ v) :
    ∃ (𝓐 : LowerSet (Finset (Fin (n + 4)))) (h : start n ≤ 𝓐) (_ : ∀ V, V ∈ 𝓐)
      (ψ : (facesIn.{u} 𝓐 : SSet.{u}) ⟶ X),
      Subcomplex.homOfLE (facesIn_mono h) ≫ ψ = φ ∧ ψ ≫ p = (facesIn 𝓐).ι ≫ v := by
  obtain ⟨φ₂, hφ₂, w₂⟩ := exists_extend_horn p _ (skipSecond n) 0
    (notMem_of_forall_mem fun i hi0 hi1 => by
      obtain ⟨k, hk⟩ : ∃ k, skipSecond n k = i := Fin.exists_succAbove_eq hi1
      exact Finset.mem_image.2 ⟨k, Finset.mem_erase.2
        ⟨fun h => hi0 (by rw [← hk, h, skipSecond_zero]), Finset.mem_univ _⟩, hk⟩)
    (fun i hi => by
      refine Or.inr (LowerSet.lower _ (fun l hl => ?_) (erase_mem_over
        (fun h => hi ((skipSecond n).injective (h.trans (skipSecond_zero n).symm)))
        (Fin.succAbove_ne (1 : Fin (n + 4)) i)))
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
      exact Finset.mem_erase.2
        ⟨fun h => Finset.ne_of_mem_erase hk ((skipSecond n).injective h), Finset.mem_univ _⟩)
    φ₁ v w₁ fun σ hσ hσφ => hf n σ _ hσ (by
      have hmem : (faceMap.{u} (skipSecond n)).app _ (hornInitialEdge.{u} n).1 =
          (faceMap.{u} (firstThree n)).app _
            ((Δ[2] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 _))) := by
        refine edge_ext ?_ ?_
        · exact skipSecond_zero n
        · exact Fin.succAbove_of_le_castSucc (1 : Fin (n + 4)) (1 : Fin (n + 3)) le_rfl
      have hz : (faceMap.{u} (skipSecond n)).app _ (hornInitialEdge.{u} n).1 ∈
          (facesIn.{u} (start n ⊔ over (properTail n))).obj _ := by
        rw [hmem]
        exact Or.inl (Or.inr fun l hl => by
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
          exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩)
      rw [hσφ _ _ hz]
      exact app_faceMap_edge t φ ht le_sup_left φ₁ hφ₁ 1 _ hz hmem)
  have hφ₂' : Subcomplex.homOfLE (facesIn_mono (le_sup_left.trans le_sup_left :
      start n ≤ _)) ≫ φ₂ = φ := by
    rw [← hφ₁, ← hφ₂, Subcomplex.homOfLE_comp_assoc]
  let e₃ : Fin (n + 4) ↪o Fin (n + 4) := (OrderIso.refl _).toOrderEmbedding
  have hid : ∀ T : Finset (Fin (n + 4)), T.image e₃ = T := fun T => by ext; simp [e₃]
  obtain ⟨φ₃, hφ₃, w₃⟩ := exists_extend_horn p _ e₃ 0
    (by
      rw [hid]
      rintro (h | h)
      · exact notMem_of_forall_mem
          (fun i hi0 _ => Finset.mem_erase.2 ⟨hi0, Finset.mem_univ _⟩) h
      · obtain ⟨k, -, hk⟩ := Finset.mem_image.1
          (h (Finset.mem_erase.2 ⟨(by simp : (1 : Fin (n + 4)) ≠ 0),
            Finset.mem_univ _⟩))
        exact Fin.succAbove_ne _ _ hk)
    (fun i hi => by
      rw [hid]
      by_cases hi1 : i = 1
      · refine Or.inr fun l hl => ?_
        obtain ⟨k, hk⟩ : ∃ k, skipSecond n k = l :=
          Fin.exists_succAbove_eq fun h => Finset.ne_of_mem_erase hl (h.trans hi1.symm)
        exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩
      · exact Or.inl (Or.inr (erase_mem_over hi hi1)))
    φ₂ v w₂ fun σ hσ hσφ => he (n + 1) σ _ hσ (by
      have hmem : (faceMap.{u} e₃).app _ (hornInitialEdge.{u} (n + 1)).1 =
          (faceMap.{u} (firstThree n)).app _
            ((Δ[2] : SSet.{u}).δ 2 (SSet.yonedaEquiv (𝟙 _))) := by
        exact edge_ext rfl rfl
      have hz : (faceMap.{u} e₃).app _ (hornInitialEdge.{u} (n + 1)).1 ∈
          (facesIn.{u} (start n ⊔ over (properTail n) ⊔
            LowerSet.Iic (Finset.univ.image (skipSecond n)))).obj _ := by
        rw [hmem]
        exact Or.inl (Or.inl (Or.inr fun l hl => by
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
          exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩))
      rw [hσφ _ _ hz]
      exact app_faceMap_edge t φ ht (le_sup_left.trans le_sup_left) φ₂ hφ₂' 2 _ hz hmem)
  refine ⟨_, le_sup_left.trans (le_sup_left.trans le_sup_left),
    fun V => ?_, φ₃, ?_, w₃⟩
  · exact Or.inr fun l _ => Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩
  · rw [← hφ₂', ← hφ₃, Subcomplex.homOfLE_comp_assoc]

end CoCartesianCancel

open CoCartesianCancel

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- If a triangle of `X` has coCartesian edges out of its first vertex and `p` is an inner
fibration, a horn on the third edge that lies over the opposite face of a simplex of `S`
extending the image of the triangle has a filler over that face. -/
theorem exists_fill_of_triangle (hp : InnerFibration p) (t : X _⦋2⦌)
    (he : IsCoCartesianEdge p (X.δ 2 t)) (hf : IsCoCartesianEdge p (X.δ 1 t)) (n : ℕ)
    (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X) (v : (Δ[n + 3] : SSet.{u}) ⟶ S)
    (hσ₀ : σ₀ ≫ p = Λ[n + 2, 0].ι ≫ stdSimplex.δ 0 ≫ v)
    (hd : σ₀.app _ (hornInitialEdge n) = X.δ 0 t)
    (ht : SSet.yonedaEquiv.symm t ≫ p = faceMap (firstThree n) ≫ v) :
    ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = stdSimplex.δ 0 ≫ v := by
  obtain ⟨φ, w, hφh, hφt⟩ := exists_start p t σ₀ v hσ₀ hd ht
  have hlow : IsLowerSet (properTail n : Set (Finset (Fin (n + 4)))) := fun R R' h hR =>
    mem_properTail.2 ((mem_properTail.1 hR).trans_le' h)
  obtain ⟨φ₁, hφ₁, w₁⟩ := exists_extend_over p hp φ v w (properTail n) hlow
    fun Q hQ => mem_properTail.1 hQ
  obtain ⟨𝓐, h𝓐, hall, ψ, hψ, wψ⟩ := exists_extend_top p t he hf v φ hφt φ₁ hφ₁ w₁
  let ι : (Δ[n + 2] : SSet.{u}) ⟶ (facesIn.{u} 𝓐 : SSet.{u}) :=
    Subcomplex.lift (stdSimplex.δ 0) fun _ _ _ => hall _
  refine ⟨ι ≫ ψ, ?_, by rw [Category.assoc, wψ]; rfl⟩
  ext j y
  have hy : (stdSimplex.δ.{u} (0 : Fin (n + 4))).app j y.1 ∈ (facesIn.{u} (start n)).obj j := by
    obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).1 y.2
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or] at hl
    refine Or.inl ⟨fun h => ?_, l.succ, Fin.succ_ne_zero l,
      fun h => hl.2 (Fin.succ_injective _ h), fun h => ?_⟩
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
      exact Fin.succ_ne_zero _ hk
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
      exact hl.1 ⟨k, Fin.succ_injective _ hk⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hψ j) ⟨_, hy⟩).trans (hφh j y hy)

/-- In an inner fibration over the nerve of a category, the third edge of a triangle whose
edges out of the first vertex are coCartesian is coCartesian. -/
theorem IsCoCartesianEdge.of_triangle {D : Type u} [Category.{0} D] {q : X ⟶ nerve D}
    (hq : InnerFibration q) (t : X _⦋2⦌) (he : IsCoCartesianEdge q (X.δ 2 t))
    (hf : IsCoCartesianEdge q (X.δ 1 t)) : IsCoCartesianEdge q (X.δ 0 t) := by
  intro n σ₀ τ hσ₀ hd
  let y : ComposableArrows D 2 := q.app _ t
  let c : ComposableArrows D (n + 2) := yonedaEquiv τ
  -- the image of the third edge is the first arrow of the base simplex
  have hd' : (nerve D).δ 0 (q.app _ t) =
      τ.app _ (hornInitialEdge n).1 := by
    rw [← δ_naturality_apply, ← hd]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ _) (hornInitialEdge n)
  replace hd' : (nerve D).δ 0 (q.app _ t) = (nerve D).map
      (stdSimplex.objEquiv (hornInitialEdge.{u} n).1).op (SSet.yonedaEquiv τ) := by
    refine hd'.trans ?_
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply τ]
    rfl
  have h₁ : y.obj' 1 = c.obj' 0 :=
    (congrArg (fun z : ComposableArrows D 1 => z.obj 0) hd' :)
  have h₂ : y.obj' 2 = c.obj' 1 :=
    (congrArg (fun z : ComposableArrows D 1 => z.obj 1) hd' :)
  let v : (Δ[n + 3] : SSet.{u}) ⟶ nerve D :=
    SSet.yonedaEquiv.symm (c.precomp (y.map' 0 1 ≫ eqToHom h₁))
  have hv : stdSimplex.δ 0 ≫ v = τ := by
    apply SSet.yonedaEquiv.injective
    refine (stdSimplex.yonedaEquiv_δ_comp v 0).trans ?_
    refine (congrArg (fun z => (nerve D).δ 0 z) (Equiv.apply_symm_apply _ _)).trans ?_
    exact nerve.δ₀_eq.trans rfl
  have ht : SSet.yonedaEquiv.symm t ≫ q = faceMap (firstThree n) ≫ v := by
    apply SSet.yonedaEquiv.injective
    have hlhs : SSet.yonedaEquiv (SSet.yonedaEquiv.symm t ≫ q) = y := by
      rw [SSet.yonedaEquiv_comp]
      exact congrArg (fun z => q.app _ z) (Equiv.apply_symm_apply _ _)
    have hrhs : SSet.yonedaEquiv (faceMap (firstThree n) ≫ v) =
        (nerve D).map (Quiver.Hom.op (X := ⦋2⦌) (Y := ⦋n + 3⦌)
          (SimplexCategory.Hom.mk (firstThree n).toOrderHom))
          (c.precomp (y.map' 0 1 ≫ eqToHom h₁)) := by
      refine (SSet.yonedaEquiv_naturality _ v).symm.trans ?_
      exact congrArg (fun z => (nerve D).map _ z) (Equiv.apply_symm_apply _ _)
    rw [hlhs, hrhs]
    refine ComposableArrows.ext₂ rfl h₁ h₂ ?_ ?_
    · change y.map' 0 1 = eqToHom rfl ≫ (y.map' 0 1 ≫ eqToHom h₁) ≫ eqToHom h₁.symm
      rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, eqToHom_refl,
        Category.comp_id]
    · change y.map' 1 2 = eqToHom h₁ ≫ c.map' 0 1 ≫ eqToHom h₂.symm
      exact Functor.congr_hom hd' (homOfLE (by simp : (0 : Fin 2) ≤ 1))
  obtain ⟨σ, h, h'⟩ := exists_fill_of_triangle hq t he hf n σ₀ v
    (by rw [hv]; exact hσ₀) hd ht
  exact ⟨σ, h, by rw [h', hv]⟩

end InfinityCat
