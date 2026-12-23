import Canon.Lemmas.InfinityCat.RelativeAdjoint.Adjunction
import Canon.Lemmas.InfinityCat.RelativeAdjoint.AdjunctionExtension
import Canon.Lemmas.InfinityCat.StronglyFinal
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Prisms ending at relatively final maps

Let `π : Z ⟶ S` be a map.  A homotopy in `S` between the images of two maps `K ⟶ Z` lifts to a
homotopy between them when the values of the second are final over `π`, and three homotopies
forming a triangle over a prism of `S` bound a prism of `Z` when the values at its last vertex
are final over `π`; dually for initial values at the first vertex.  Over an inner fibration,
three sides of a prism on `Δ[3]` over a constant base determine the fourth.

## Main results

* `InfinityCat.exists_homotopy_of_isFinalOver`, `InfinityCat.exists_prism_of_isFinalOver`.
* `InfinityCat.exists_prism_of_isInitialOver`.
* `InfinityCat.exists_triangle_of_homotopic`: a triangle whose composite is homotopic to the
  identity bounds a prism with the identity as composite.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed

namespace InfinityCat

variable {K Z S : SSet.{u}}

/-- Two composites of faces of standard simplices are equal when they agree on vertices. -/
theorem δ_comp_δ_congr {n : ℕ} {i i' : Fin (n + 2)} {j j' : Fin (n + 3)}
    (h : ∀ l, j.succAbove (i.succAbove l) = j'.succAbove (i'.succAbove l)) :
    stdSimplex.δ i ≫ stdSimplex.δ.{u} j = stdSimplex.δ i' ≫ stdSimplex.δ j' :=
  ((SSet.stdSimplex.map_comp _ _).symm.trans (congrArg SSet.stdSimplex.map
    (SimplexCategory.Hom.ext (SimplexCategory.δ i ≫ SimplexCategory.δ j)
      (SimplexCategory.δ i' ≫ SimplexCategory.δ j') (OrderHom.ext _ _ (funext h))))).trans
    (SSet.stdSimplex.map_comp _ _)

section

variable {π : Z ⟶ S} {n : ℕ} {G : K ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ Z} {τ : K ⊗ Δ[n + 1] ⟶ S}

/-- The family of boundaries as a simplicial subset of the family of simplices. -/
abbrev boundaryPrism (K : SSet.{u}) (n : ℕ) : (K ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
  (∂Δ[n + 1] : Subcomplex.{u} _).preimage (snd K Δ[n + 1])

/-- A simplex outside a family of boundaries passes through every vertex. -/
theorem exists_asOrderHom_eq_of_notMem {m : ℕ} {b : (K ⊗ Δ[n + 1] : SSet.{u}) _⦋m⦌}
    (hb : b ∉ (boundaryPrism K n).obj (op ⦋m⦌)) (a : Fin (n + 2)) :
    ∃ l, stdSimplex.asOrderHom b.2 l = a := by
  by_contra h
  exact hb fun hs => h (hs a)

/-- A family of boundaries over a family of simplices fills when it ends at final values. -/
theorem exists_extension_of_isFinalOver (w : G ≫ π = K ◁ ∂Δ[n + 1].ι ≫ τ)
    (h : ∀ k : K _⦋0⦌, IsFinalOver π
      (G.app _ ((k, boundaryVertex n (Fin.last (n + 1))) :
        (K ⊗ (∂Δ[n + 1] : SSet.{u}) : SSet.{u}) _⦋0⦌))) :
    ∃ L : K ⊗ Δ[n + 1] ⟶ Z, K ◁ ∂Δ[n + 1].ι ≫ L = G ∧ L ≫ π = τ := by
  let A := boundaryPrism K n
  let e : (A : SSet.{u}) ⟶ K ⊗ (∂Δ[n + 1] : SSet.{u}) :=
    lift (A.ι ≫ fst _ _) (Subcomplex.lift (A.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2))
  have hA : ∀ b : (K ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    change b.2 ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌)
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨L, hL, hLπ⟩ := IsFinalOver.exists_extension (π := π) A hA (e ≫ G) τ
    (by rw [Category.assoc, w, ← Category.assoc]; rfl)
    fun m b _ hbA => by
      have hl : ((K ⊗ Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b).2 =
          (boundaryVertex.{u} n (Fin.last (n + 1))).1 := by
        obtain ⟨l, hl⟩ := exists_asOrderHom_eq_of_notMem hbA (Fin.last (n + 1))
        refine asOrderHom_injective fun i => le_antisymm (Fin.le_last _) ?_
        exact hl.ge.trans ((stdSimplex.asOrderHom b.2).monotone (Fin.le_last l))
      convert h ((K ⊗ Δ[n + 1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b).1 using 1
      exact congrArg (G.app _) (Prod.ext rfl (Subtype.ext hl))
  refine ⟨L, ?_, hLπ⟩
  ext d ⟨k, z⟩
  exact congrArg (fun φ : (A : SSet.{u}) ⟶ Z => φ.app d ⟨(k, z.1), z.2⟩) hL

/-- A family of boundaries over a family of simplices fills when it starts at initial values. -/
theorem exists_extension_of_isInitialOver (w : G ≫ π = K ◁ ∂Δ[n + 1].ι ≫ τ)
    (h : ∀ k : K _⦋0⦌, IsInitialOver π
      (G.app _ ((k, boundaryVertex n 0) : (K ⊗ (∂Δ[n + 1] : SSet.{u}) : SSet.{u}) _⦋0⦌))) :
    ∃ L : K ⊗ Δ[n + 1] ⟶ Z, K ◁ ∂Δ[n + 1].ι ≫ L = G ∧ L ≫ π = τ := by
  let A := boundaryPrism K n
  let e : (A : SSet.{u}) ⟶ K ⊗ (∂Δ[n + 1] : SSet.{u}) :=
    lift (A.ι ≫ fst _ _) (Subcomplex.lift (A.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2))
  have hA : ∀ b : (K ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    change b.2 ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌)
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨L, hL, hLπ⟩ := IsInitialOver.exists_extension (π := π) A hA (e ≫ G) τ
    (by rw [Category.assoc, w, ← Category.assoc]; rfl)
    fun m b _ hbA => by
      have hl : ((K ⊗ Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b).2 = (boundaryVertex.{u} n 0).1 := by
        obtain ⟨l, hl⟩ := exists_asOrderHom_eq_of_notMem hbA 0
        refine asOrderHom_injective fun i => le_antisymm ?_ (Fin.zero_le _)
        exact ((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le l)).trans hl.le
      convert h ((K ⊗ Δ[n + 1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b).1 using 1
      exact congrArg (G.app _) (Prod.ext rfl (Subtype.ext hl))
  refine ⟨L, ?_, hLπ⟩
  ext d ⟨k, z⟩
  exact congrArg (fun φ : (A : SSet.{u}) ⟶ Z => φ.app d ⟨(k, z.1), z.2⟩) hL

end

section

variable {π : Z ⟶ S}

/-- Maps out of the two ends of a family of intervals. -/
theorem exists_boundaryOne_family (a b : K ⟶ Z) (c : K ⊗ Δ[1] ⟶ S) (c₀ : ι₀ ≫ c = a ≫ π)
    (c₁ : ι₁ ≫ c = b ≫ π) :
    ∃ G : K ⊗ (∂Δ[1] : SSet.{u}) ⟶ Z, G ≫ π = K ◁ ∂Δ[1].ι ≫ c ∧
      K ◁ boundary.ι (1 : Fin 2) ≫ G = fst _ _ ≫ a ∧
      K ◁ boundary.ι (0 : Fin 2) ≫ G = fst _ _ ≫ b := by
  obtain ⟨φ, hφ⟩ := boundary.exists_desc₁ (X := (ihom K).obj Z)
    ![curry (fst K Δ[0] ≫ b), curry (fst K Δ[0] ≫ a)]
  have hj : ∀ j, K ◁ boundary.ι j ≫ uncurry φ =
      ![fst K Δ[0] ≫ b, fst K Δ[0] ≫ a] j := fun j => by
    rw [← uncurry_natural_left, hφ]
    fin_cases j <;> exact uncurry_curry _
  refine ⟨uncurry φ, curry_injective (boundary.hom_ext fun j => ?_), hj 1, hj 0⟩
  rw [← curry_natural_left, ← curry_natural_left, ← Category.assoc, hj,
    ← MonoidalCategory.whiskerLeft_comp_assoc, boundary.ι_ι]
  fin_cases j
  · exact congrArg curry ((Category.assoc _ _ _).trans
      (by rw [← c₁, ← Category.assoc, ← whiskerLeft_δ_zero_eq]; rfl))
  · exact congrArg curry ((Category.assoc _ _ _).trans
      (by rw [← c₀, ← Category.assoc, ← whiskerLeft_δ_one_eq]; rfl))

/-- A filler of a family of intervals has the prescribed ends. -/
theorem ends_of_boundaryOne {G : K ⊗ (∂Δ[1] : SSet.{u}) ⟶ Z} {a b : K ⟶ Z}
    {L : K ⊗ Δ[1] ⟶ Z} (hL : K ◁ ∂Δ[1].ι ≫ L = G)
    (ha : K ◁ boundary.ι (1 : Fin 2) ≫ G = fst _ _ ≫ a)
    (hb : K ◁ boundary.ι (0 : Fin 2) ≫ G = fst _ _ ≫ b) : ι₀ ≫ L = a ∧ ι₁ ≫ L = b := by
  rw [← hL, ← MonoidalCategory.whiskerLeft_comp_assoc, boundary.ι_ι, whiskerLeft_δ_one_eq,
    Category.assoc] at ha
  rw [← hL, ← MonoidalCategory.whiskerLeft_comp_assoc, boundary.ι_ι, whiskerLeft_δ_zero_eq,
    Category.assoc] at hb
  have key : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ fst K Δ[0] = 𝟙 K :=
    lift_fst _ _
  exact ⟨by simpa [reassoc_of% key] using
      congrArg (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·) ha,
    by simpa [reassoc_of% key] using
      congrArg (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·) hb⟩

/-- A homotopy of the base lifts to one that ends at a map with final values. -/
theorem exists_homotopy_of_isFinalOver (a b : K ⟶ Z) (c : K ⊗ Δ[1] ⟶ S) (c₀ : ι₀ ≫ c = a ≫ π)
    (c₁ : ι₁ ≫ c = b ≫ π) (hb : ∀ k, IsFinalOver π (b.app _ k)) :
    ∃ l : K ⊗ Δ[1] ⟶ Z, ι₀ ≫ l = a ∧ ι₁ ≫ l = b ∧ l ≫ π = c := by
  obtain ⟨G, hG, ha', hb'⟩ := exists_boundaryOne_family a b c c₀ c₁
  obtain ⟨L, hL, hLπ⟩ := exists_extension_of_isFinalOver hG fun k => by
    have e : (boundary.ι.{u} (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        boundaryVertex 0 (Fin.last 1) := boundary_ι_app_vertex 0 0 0
    rw [← e]
    exact (congrArg (fun f : K ⊗ Δ[0] ⟶ Z => f.app _ ((k, stdSimplex.obj₀Equiv.symm 0) :
      (K ⊗ Δ[0] : SSet.{u}) _⦋0⦌)) hb').symm ▸ hb k
  obtain ⟨h₀, h₁⟩ := ends_of_boundaryOne hL ha' hb'
  exact ⟨L, h₀, h₁, hLπ⟩

/-- Three homotopies forming a triangle over a prism of the base form a family of boundaries. -/
theorem exists_boundaryTwo_family (f₀ f₁ f₂ : K ⊗ Δ[1] ⟶ Z) (τ : K ⊗ Δ[2] ⟶ S)
    (e₀₁ : ι₁ ≫ f₀ = ι₁ ≫ f₁) (e₀₂ : ι₀ ≫ f₀ = ι₁ ≫ f₂) (e₁₂ : ι₀ ≫ f₁ = ι₀ ≫ f₂)
    (t₀ : K ◁ stdSimplex.δ 0 ≫ τ = f₀ ≫ π) (t₁ : K ◁ stdSimplex.δ 1 ≫ τ = f₁ ≫ π)
    (t₂ : K ◁ stdSimplex.δ 2 ≫ τ = f₂ ≫ π) :
    ∃ G : K ⊗ (∂Δ[2] : SSet.{u}) ⟶ Z, G ≫ π = K ◁ ∂Δ[2].ι ≫ τ ∧
      ∀ j, K ◁ boundary.ι j ≫ G = ![f₀, f₁, f₂] j := by
  obtain ⟨φ, hφ⟩ := boundary.exists_desc (X := (ihom K).obj Z) (n := 0)
    (fun j => curry (![f₀, f₁, f₂] j)) (fun j k hjk => by
      rw [← curry_natural_left, ← curry_natural_left]
      refine congrArg curry ?_
      fin_cases j <;> fin_cases k <;> first | (exact absurd hjk (by decide)) | skip
      · change K ◁ stdSimplex.δ (0 : Fin 2) ≫ f₀ = K ◁ stdSimplex.δ (0 : Fin 2) ≫ f₁
        rw [whiskerLeft_δ_zero_eq, Category.assoc, Category.assoc, e₀₁]
      · change K ◁ stdSimplex.δ (1 : Fin 2) ≫ f₀ = K ◁ stdSimplex.δ (0 : Fin 2) ≫ f₂
        rw [whiskerLeft_δ_zero_eq, whiskerLeft_δ_one_eq, Category.assoc, Category.assoc, e₀₂]
      · change K ◁ stdSimplex.δ (1 : Fin 2) ≫ f₁ = K ◁ stdSimplex.δ (1 : Fin 2) ≫ f₂
        rw [whiskerLeft_δ_one_eq, Category.assoc, Category.assoc, e₁₂])
  have hj : ∀ j, K ◁ boundary.ι j ≫ uncurry φ = ![f₀, f₁, f₂] j := fun j => by
    rw [← uncurry_natural_left, hφ, uncurry_curry]
  refine ⟨uncurry φ, curry_injective (boundary.hom_ext fun j => ?_), hj⟩
  rw [← curry_natural_left, ← curry_natural_left, ← Category.assoc, hj,
    ← MonoidalCategory.whiskerLeft_comp_assoc, boundary.ι_ι]
  fin_cases j
  exacts [congrArg curry t₀.symm, congrArg curry t₁.symm, congrArg curry t₂.symm]

/-- Three homotopies over a prism of the base bound a prism when they end at final values. -/
theorem exists_prism_of_isFinalOver (f₀ f₁ f₂ : K ⊗ Δ[1] ⟶ Z) (τ : K ⊗ Δ[2] ⟶ S)
    (e₀₁ : ι₁ ≫ f₀ = ι₁ ≫ f₁) (e₀₂ : ι₀ ≫ f₀ = ι₁ ≫ f₂) (e₁₂ : ι₀ ≫ f₁ = ι₀ ≫ f₂)
    (t₀ : K ◁ stdSimplex.δ 0 ≫ τ = f₀ ≫ π) (t₁ : K ◁ stdSimplex.δ 1 ≫ τ = f₁ ≫ π)
    (t₂ : K ◁ stdSimplex.δ 2 ≫ τ = f₂ ≫ π) (h : ∀ k, IsFinalOver π ((ι₁ ≫ f₀).app _ k)) :
    ∃ σ : K ⊗ Δ[2] ⟶ Z, K ◁ stdSimplex.δ 2 ≫ σ = f₂ ∧ K ◁ stdSimplex.δ 0 ≫ σ = f₀ ∧
      K ◁ stdSimplex.δ 1 ≫ σ = f₁ ∧ σ ≫ π = τ := by
  obtain ⟨G, hG, hj⟩ := exists_boundaryTwo_family f₀ f₁ f₂ τ e₀₁ e₀₂ e₁₂ t₀ t₁ t₂
  obtain ⟨L, hL, hLπ⟩ := exists_extension_of_isFinalOver hG fun k => by
    have e : (boundary.ι.{u} (0 : Fin 3)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        boundaryVertex 1 (Fin.last 2) := boundary_ι_app_vertex 1 0 1
    have e' := congrArg (fun f : K ⊗ Δ[1] ⟶ Z => f.app _ ((k, stdSimplex.obj₀Equiv.symm 1) :
      (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌)) (hj 0)
    have hk := h k
    rw [NatTrans.comp_app_apply, ι₁_app_zero] at hk
    rw [← e]
    exact e'.symm ▸ hk
  refine ⟨L, ?_, ?_, ?_, hLπ⟩
  all_goals
    rw [← boundary.ι_ι, MonoidalCategory.whiskerLeft_comp_assoc, hL, hj]
    rfl

/-- Three homotopies over a prism of the base bound a prism when they start at initial
values. -/
theorem exists_prism_of_isInitialOver (f₀ f₁ f₂ : K ⊗ Δ[1] ⟶ Z) (τ : K ⊗ Δ[2] ⟶ S)
    (e₀₁ : ι₁ ≫ f₀ = ι₁ ≫ f₁) (e₀₂ : ι₀ ≫ f₀ = ι₁ ≫ f₂) (e₁₂ : ι₀ ≫ f₁ = ι₀ ≫ f₂)
    (t₀ : K ◁ stdSimplex.δ 0 ≫ τ = f₀ ≫ π) (t₁ : K ◁ stdSimplex.δ 1 ≫ τ = f₁ ≫ π)
    (t₂ : K ◁ stdSimplex.δ 2 ≫ τ = f₂ ≫ π) (h : ∀ k, IsInitialOver π ((ι₀ ≫ f₂).app _ k)) :
    ∃ σ : K ⊗ Δ[2] ⟶ Z, K ◁ stdSimplex.δ 2 ≫ σ = f₂ ∧ K ◁ stdSimplex.δ 0 ≫ σ = f₀ ∧
      K ◁ stdSimplex.δ 1 ≫ σ = f₁ ∧ σ ≫ π = τ := by
  obtain ⟨G, hG, hj⟩ := exists_boundaryTwo_family f₀ f₁ f₂ τ e₀₁ e₀₂ e₁₂ t₀ t₁ t₂
  obtain ⟨L, hL, hLπ⟩ := exists_extension_of_isInitialOver hG fun k => by
    have e : (boundary.ι.{u} (2 : Fin 3)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        boundaryVertex 1 0 := boundary_ι_app_vertex 1 2 0
    have e' := congrArg (fun f : K ⊗ Δ[1] ⟶ Z => f.app _ ((k, stdSimplex.obj₀Equiv.symm 0) :
      (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌)) (hj 2)
    have hk := h k
    rw [NatTrans.comp_app_apply, ι₀_app_zero] at hk
    rw [← e]
    exact e'.symm ▸ hk
  refine ⟨L, ?_, ?_, ?_, hLπ⟩
  all_goals
    rw [← boundary.ι_ι, MonoidalCategory.whiskerLeft_comp_assoc, hL, hj]
    rfl

end

section Horn

variable {N : SSet.{u}} {q : N ⟶ S} [InnerFibration q]

omit [InnerFibration q] in
/-- A face of a family over a constant base lies over the constant base. -/
theorem curry_face_comp {f : K ⊗ Δ[2] ⟶ N} {c : K ⟶ S} (hf : f ≫ q = fst _ _ ≫ c) :
    curry f ≫ (ihom K).map q = curry (fst K Δ[2] ≫ c) := by
  rw [← curry_natural_right, hf]

/-- A family of inner horns on `Δ[3]` over a constant base fills. -/
theorem exists_prism_of_horn {i : Fin 4} (h₀ : 0 < i) (h₃ : i < Fin.last 3)
    (φ : (Λ[3, i] : SSet.{u}) ⟶ (ihom K).obj N) (c : K ⟶ S)
    (hφ : ∀ j (hj : j ≠ i), horn.ι i j hj ≫ φ ≫ (ihom K).map q = curry (fst K Δ[2] ≫ c)) :
    ∃ L : K ⊗ Δ[3] ⟶ N, L ≫ q = fst _ _ ≫ c ∧ ∀ j (hj : j ≠ i),
      curry (K ◁ stdSimplex.δ j ≫ L) = horn.ι i j hj ≫ φ := by
  have : HasLiftingProperty (Λ[3, i] : Subcomplex.{u} _).ι ((ihom K).map q) :=
    mem_innerFibrations ((ihom K).map q) _ (horn_ι_mem_innerHornInclusions h₀ h₃)
  have sq : CommSq φ (Λ[3, i] : Subcomplex.{u} _).ι ((ihom K).map q)
      (curry (fst K Δ[3] ≫ c)) := ⟨horn.hom_ext' fun j hj => by
    rw [hφ j hj, horn.ι_ι_assoc, ← curry_natural_left, whiskerLeft_fst_assoc]⟩
  refine ⟨uncurry sq.lift, ?_, fun j hj => ?_⟩
  · rw [← uncurry_natural_right, sq.fac_right, uncurry_curry]
  · rw [curry_natural_left, curry_uncurry, ← horn.ι_ι i j hj, Category.assoc, sq.fac_left]

omit [InnerFibration q] in
/-- The degeneracy of a homotopy over a constant base lies over the constant base. -/
theorem whiskerLeft_comp_proj {T : SSet.{u}} (f : T ⟶ Δ[1]) {u' : K ⊗ Δ[1] ⟶ N} {c : K ⟶ S}
    (hu : u' ≫ q = fst _ _ ≫ c) : (K ◁ f ≫ u') ≫ q = fst _ _ ≫ c := by
  rw [Category.assoc, hu, whiskerLeft_fst_assoc]

/-- **Homotopic composites.**  If `A` exhibits `t` as a composite of `u` and `v` and `B` exhibits
`t` as a composite of identities, then, relative to the base, the composite of `u` and `v` is
the identity. -/
theorem exists_triangle_of_homotopic {x : K ⟶ N} {u v t : K ⊗ Δ[1] ⟶ N} {c : K ⟶ S}
    (hv₁ : ι₁ ≫ v = x) (hx : x ≫ q = c) (hv : v ≫ q = fst _ _ ≫ c)
    (A B : K ⊗ Δ[2] ⟶ N) (hA : A ≫ q = fst _ _ ≫ c) (hB : B ≫ q = fst _ _ ≫ c)
    (A₂ : K ◁ stdSimplex.δ 2 ≫ A = u) (A₀ : K ◁ stdSimplex.δ 0 ≫ A = v)
    (A₁ : K ◁ stdSimplex.δ 1 ≫ A = t) (B₂ : K ◁ stdSimplex.δ 2 ≫ B = fst _ _ ≫ x)
    (B₀ : K ◁ stdSimplex.δ 0 ≫ B = fst _ _ ≫ x) (B₁ : K ◁ stdSimplex.δ 1 ≫ B = t) :
    ∃ σ : K ⊗ Δ[2] ⟶ N, K ◁ stdSimplex.δ 2 ≫ σ = u ∧ K ◁ stdSimplex.δ 0 ≫ σ = v ∧
      K ◁ stdSimplex.δ 1 ≫ σ = fst _ _ ≫ x ∧ σ ≫ q = fst _ _ ≫ c := by
  let e : K ⊗ Δ[2] ⟶ N := fst _ _ ≫ x
  have he : e ≫ q = fst _ _ ≫ c := by rw [Category.assoc, hx]
  have hej : ∀ j : Fin 3, K ◁ stdSimplex.δ j ≫ e = fst _ _ ≫ x := fun j =>
    whiskerLeft_fst_assoc _ _ _
  -- `t` followed by the identity is the identity
  let φ₁ := horn₃₁.desc (curry e) (curry e) (curry B)
    (by rw [← curry_natural_left, ← curry_natural_left, hej, B₀])
    (by rw [← curry_natural_left, ← curry_natural_left, hej, hej])
    (by rw [← curry_natural_left, ← curry_natural_left, hej, B₂])
  obtain ⟨L₁, hL₁q, hL₁⟩ := exists_prism_of_horn (q := q) (i := 1) (by decide) (by decide) φ₁ c
    (fun j hj => by
      fin_cases j
      · exact (horn₃₁.ι₀_desc_assoc _ _ _ _ _ _ _).trans (curry_face_comp he)
      · exact absurd rfl hj
      · exact (horn₃₁.ι₂_desc_assoc _ _ _ _ _ _ _).trans (curry_face_comp he)
      · exact (horn₃₁.ι₃_desc_assoc _ _ _ _ _ _ _).trans (curry_face_comp hB))
  have f₀ : K ◁ stdSimplex.δ 0 ≫ L₁ = e :=
    curry_injective ((hL₁ 0 (by decide)).trans (horn₃₁.ι₀_desc _ _ _ _ _ _))
  have f₂ : K ◁ stdSimplex.δ 2 ≫ L₁ = e :=
    curry_injective ((hL₁ 2 (by decide)).trans (horn₃₁.ι₂_desc _ _ _ _ _ _))
  have f₃ : K ◁ stdSimplex.δ 3 ≫ L₁ = B :=
    curry_injective ((hL₁ 3 (by decide)).trans (horn₃₁.ι₃_desc _ _ _ _ _ _))
  let R : K ⊗ Δ[2] ⟶ N := K ◁ stdSimplex.δ 1 ≫ L₁
  have hR : R ≫ q = fst _ _ ≫ c := by rw [Category.assoc, hL₁q, whiskerLeft_fst_assoc]
  have face : ∀ {j : Fin 4} {i : Fin 3} {j' : Fin 4} {i' : Fin 3},
      stdSimplex.δ i ≫ stdSimplex.δ.{u} j = stdSimplex.δ i' ≫ stdSimplex.δ j' →
        K ◁ stdSimplex.δ i ≫ K ◁ stdSimplex.δ j ≫ L₁ =
          K ◁ stdSimplex.δ i' ≫ K ◁ stdSimplex.δ j' ≫ L₁ := fun {j i j' i'} h => by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc]
  have R₂ : K ◁ stdSimplex.δ 2 ≫ R = t := by
    rw [face (j' := 3) (i' := 1) (δ_comp_δ_congr (by decide)), f₃, B₁]
  have R₀ : K ◁ stdSimplex.δ 0 ≫ R = fst _ _ ≫ x := by
    rw [face (j' := 0) (i' := 0) (δ_comp_δ_congr (by decide)), f₀, hej]
  have R₁ : K ◁ stdSimplex.δ 1 ≫ R = fst _ _ ≫ x := by
    rw [face (j' := 2) (i' := 1) (δ_comp_δ_congr (by decide)), f₂,
      hej]
  -- the composite of `u` and `v` is the identity
  obtain ⟨a₁, -, b₁, -, d₁, -⟩ := δ_σ_comp.{u}
  let D : K ⊗ Δ[2] ⟶ N := K ◁ stdSimplex.σ 1 ≫ v
  have hD : D ≫ q = fst _ _ ≫ c := whiskerLeft_comp_proj _ hv
  have D₂ : K ◁ stdSimplex.δ 2 ≫ D = v := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, a₁,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have D₁ : K ◁ stdSimplex.δ 1 ≫ D = v := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, d₁,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have D₀ : K ◁ stdSimplex.δ 0 ≫ D = fst _ _ ≫ x := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, b₁, whiskerLeft_const_one, Category.assoc, hv₁]
  let φ₂ := horn₃₂.desc (curry D) (curry R) (curry A)
    (by rw [← curry_natural_left, ← curry_natural_left, R₂, A₁])
    (by rw [← curry_natural_left, ← curry_natural_left, D₂, A₀])
    (by rw [← curry_natural_left, ← curry_natural_left, D₀, R₀])
  obtain ⟨L₂, hL₂q, hL₂⟩ := exists_prism_of_horn (q := q) (i := 2) (by decide) (by decide) φ₂ c
    (fun j hj => by
      fin_cases j
      · exact (horn₃₂.ι₀_desc_assoc _ _ _ _ _ _ _).trans (curry_face_comp hD)
      · exact (horn₃₂.ι₁_desc_assoc _ _ _ _ _ _ _).trans (curry_face_comp hR)
      · exact absurd rfl hj
      · exact (horn₃₂.ι₃_desc_assoc _ _ _ _ _ _ _).trans (curry_face_comp hA))
  have g₀ : K ◁ stdSimplex.δ 0 ≫ L₂ = D :=
    curry_injective ((hL₂ 0 (by decide)).trans (horn₃₂.ι₀_desc _ _ _ _ _ _))
  have g₁ : K ◁ stdSimplex.δ 1 ≫ L₂ = R :=
    curry_injective ((hL₂ 1 (by decide)).trans (horn₃₂.ι₁_desc _ _ _ _ _ _))
  have g₃ : K ◁ stdSimplex.δ 3 ≫ L₂ = A :=
    curry_injective ((hL₂ 3 (by decide)).trans (horn₃₂.ι₃_desc _ _ _ _ _ _))
  have face₂ : ∀ {j : Fin 4} {i : Fin 3} {j' : Fin 4} {i' : Fin 3},
      stdSimplex.δ i ≫ stdSimplex.δ.{u} j = stdSimplex.δ i' ≫ stdSimplex.δ j' →
        K ◁ stdSimplex.δ i ≫ K ◁ stdSimplex.δ j ≫ L₂ =
          K ◁ stdSimplex.δ i' ≫ K ◁ stdSimplex.δ j' ≫ L₂ := fun {j i j' i'} h => by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc]
  refine ⟨K ◁ stdSimplex.δ 2 ≫ L₂, ?_, ?_, ?_, ?_⟩
  · rw [face₂ (j' := 3) (i' := 2) (δ_comp_δ_congr (by decide)), g₃, A₂]
  · rw [face₂ (j' := 0) (i' := 1) (δ_comp_δ_congr (by decide)), g₀, D₁]
  · rw [face₂ (j' := 1) (i' := 1) (δ_comp_δ_congr (by decide)), g₁, R₁]
  · rw [Category.assoc, hL₂q, whiskerLeft_fst_assoc]

end Horn

end InfinityCat
