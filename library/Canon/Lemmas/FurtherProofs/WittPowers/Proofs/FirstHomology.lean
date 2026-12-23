/-
The first homology of the space of objects of a complete Segal space.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PathArrows
import Canon.Lemmas.FurtherProofs.Hurewicz.Surjectivity
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.Loops

/-!
# The first homology of the space of objects

In a complete Segal space the loops of objects at `x` are the automorphisms of `x` in the homotopy
category, and triangles of loops are composites. So the class of a loop in the first homology
depends on its automorphism only, and it is additive in it. Hence the first homology of the path
component of `x` is divisible when the automorphisms of `x` have roots.

## Main results

* `FurtherProofs.WittPowers.divisible_homology_one`
-/

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace FusionFieldTheory
  HigherFusion Hurewicz CoherentPoint

noncomputable section

namespace FurtherProofs.WittPowers

variable {X : NUpleSimplicialSpace.{0} 1} {x : X.Obj}

/-- The constant simplex of dimension zero. -/
theorem constSimplex_zero {K : SSet.{0}} (v : K _⦋0⦌) : constSimplex v 0 = v := by
  rw [constSimplex, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id]
  exact ConcreteCategory.congr_hom (K.map_id _) v

/-- The ends of a loop of objects. -/
theorem δ_loop (p : Sphere (basePoint X.core x) 0) (i : Fin 2) : X.core.δ i p.1.1 = x :=
  congrArg Subtype.val ((p.2 i).trans (constSimplex_zero _))

/-- A loop of objects as a path of the lowest level of the arrows. -/
abbrev loopPath (p : Sphere (basePoint X.core x) 0) : Δ[1] ⟶ X.zeroSlice _⦋0⦌ :=
  SSet.yonedaEquiv.symm p.1.1 ≫ toLevel X

/-- The path of a loop starts and ends at the object. -/
theorem loopPath_ends (p : Sphere (basePoint X.core x) 0) :
    intervalVertex 0 ≫ loopPath p = SSet.const (X.objZero x) ∧
      intervalVertex 1 ≫ loopPath p = SSet.const (X.objZero x) :=
  let e : SSet.Edge (X := X.core) x x := ⟨p.1.1, δ_loop p 1, δ_loop p 0⟩
  ⟨toLevel_ends (intervalVertex_zero_comp_edge e), toLevel_ends (intervalVertex_one_comp_edge e)⟩

/-- The automorphism of a loop of objects. -/
abbrev loopHom (p : Sphere (basePoint X.core x) 0) : hoCat.mk x ⟶ hoCat.mk x :=
  hoCat.homOfPath (loopPath p) (loopPath_ends p).1 (loopPath_ends p).2

/-- The automorphisms of the sides of a triangle compose. -/
theorem loopHom_comp {p q r : Sphere (basePoint X.core x) 0} (z : (component X.core x) _⦋2⦌)
    (hp : (component X.core x).δ 2 z = p.1) (hq : (component X.core x).δ 0 z = q.1)
    (hr : (component X.core x).δ 1 z = r.1) : loopHom p ≫ loopHom q = loopHom r := by
  have key : ∀ {s : Sphere (basePoint X.core x) 0} (i : Fin 3)
      (_ : (component X.core x).δ i z = s.1),
      SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm z.1 ≫ toLevel X = loopPath s := by
    intro s i hs
    rw [← Category.assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg (fun t => SSet.yonedaEquiv.symm t ≫ toLevel X) (congrArg Subtype.val hs)
  exact RotationSphere.homOfPath_triangle (SSet.yonedaEquiv.symm z.1 ≫ toLevel X) (key 2 hp)
    (key 0 hq) (key 1 hr) _ _ _ _ _ _

/-- A simplex of objects with a face in the path component of `x` lies in it. -/
theorem mem_component_of_δ {m : ℕ} (z : X.core _⦋m + 1⦌) (i : Fin (m + 2))
    (h : X.core.δ i z ∈ (componentsSubcomplex X.core {SSet.π₀.mk x}).obj (op ⦋m⦌)) :
    z ∈ (componentsSubcomplex X.core {SSet.π₀.mk x}).obj (op ⦋m + 1⦌) := by
  refine mem_componentsSubcomplex_of_vertex ((SimplexCategory.δ i).toOrderHom 0) ?_
  rw [← vertex_map]
  exact h 0

/-- A loop with trivial automorphism has trivial class. -/
theorem simplexClass_eq_zero (hX : IsCompleteNFoldSegal X) {p : Sphere (basePoint X.core x) 0}
    (h : loopHom p = 𝟙 _) : simplexClass p.1 = 0 := by
  have : IsIso (toLevel X) := isIso_map_toZero X
  obtain ⟨t, h₂, h₀, h₁⟩ := exists_triangle_of_homOfPath_eq_id hX _ _ _ h
  let z : X.core _⦋2⦌ := SSet.yonedaEquiv (t ≫ inv (toLevel X))
  have hz (i : Fin 3) : X.core.δ i z =
      SSet.yonedaEquiv ((SSet.stdSimplex.δ i ≫ t) ≫ inv (toLevel X)) := by
    rw [Category.assoc, SSet.stdSimplex.yonedaEquiv_δ_comp]
  have hz₂ : X.core.δ 2 z = p.1.1 := by
    rw [hz, h₂, Category.assoc, IsIso.hom_inv_id, Category.comp_id, Equiv.apply_symm_apply]
  let z' : (component X.core x) _⦋2⦌ := ⟨z, mem_component_of_δ z 2 (hz₂ ▸ p.1.2)⟩
  have e₂ : (component X.core x).δ 2 z' = p.1 := Subtype.ext hz₂
  have hz₁ : X.core.δ 1 z = X.core.δ 0 z := by rw [hz, hz, h₁, h₀]
  have e₁ : (component X.core x).δ 1 z' = (component X.core x).δ 0 z' := Subtype.ext hz₁
  have := sum_simplexClass z'
  rw [Fin.sum_univ_three, e₂, e₁] at this
  simpa using this

/-- Every automorphism is that of a loop of objects. -/
theorem exists_loopHom_eq (hX : IsCompleteNFoldSegal X) (u : hoCat.mk x ⟶ hoCat.mk x) [IsIso u] :
    ∃ p : Sphere (basePoint X.core x) 0, loopHom p = u := by
  obtain ⟨c, rfl⟩ := exists_pathHom_eq hX u
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨Q, h₀, h₁, rfl⟩ := exists_pathVertex_eq (K := X.core) (x := x) (y := x) v
  have hQ (i : Fin 2) : X.core.δ i (SSet.yonedaEquiv Q) = x := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_const x]
    refine congrArg SSet.yonedaEquiv ?_
    obtain rfl | rfl : i = 0 ∨ i = 1 := by lia
    · rwa [SSet.stdSimplex.δ_zero_eq_const]
    · rwa [SSet.stdSimplex.δ_one_eq_const]
  let p : Sphere (basePoint X.core x) 0 :=
    ⟨⟨SSet.yonedaEquiv Q, mem_component_of_δ _ 0 (hQ 0 ▸ (basePoint X.core x).2)⟩, fun i => by
      rw [constSimplex_zero]
      exact Subtype.ext (hQ i)⟩
  have e : loopPath p = Q ≫ toLevel X := congrArg (· ≫ toLevel X) (Equiv.symm_apply_apply _ Q)
  have key : ∀ (A B : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (_ : A = B) a₀ a₁ b₀ b₁,
      hoCat.homOfPath (x := x) (y := x) A a₀ a₁ = hoCat.homOfPath (x := x) (y := x) B b₀ b₁ := by
    rintro A _ rfl _ _ _ _
    rfl
  exact ⟨p, (key _ _ e _ _ _ _).trans (pathHom_mk Q h₀ h₁).symm⟩

/-- The class of a loop is additive in its automorphism. -/
theorem simplexClass_eq_add (hX : IsCompleteNFoldSegal X) {p q r : Sphere (basePoint X.core x) 0}
    (h : loopHom p ≫ loopHom q = loopHom r) :
    simplexClass r.1 = simplexClass p.1 + simplexClass q.1 := by
  have : SSet.KanComplex X.core := hX.2.1 _
  have : SSet.KanComplex (component X.core x) := kanComplex_componentsSubcomplex _
  have : SSet.KanComplex (X.zeroSlice _⦋0⦌) := (isCompleteSegalSpace_zeroSlice hX).1.1 0
  let K := component X.core x
  obtain ⟨s, z, hs, hz⟩ := exists_simplex_of_spheres 1 ![q, q, p]
  obtain ⟨w, z', hw, hz'⟩ := exists_simplex_of_spheres 0 ![q, r, s]
  have z₀ : K.δ 0 z = q.1 := hz 0 (by decide)
  have z₂ : K.δ 2 z = p.1 := hz 2 (by decide)
  have z₁' : K.δ 1 z' = r.1 := hz' 1 (by decide)
  have z₂' : K.δ 2 z' = s.1 := hz' 2 (by decide)
  have : IsIso (loopHom s) := RotationSphere.isIso_homOfPath_of_kan _ _ _
  have h₂ : loopHom w = 𝟙 _ := by
    rw [← cancel_epi (loopHom s), loopHom_comp z' z₂' hw z₁', Category.comp_id, ← h]
    exact loopHom_comp z z₂ z₀ hs
  have e₁ := sum_simplexClass z
  have e₂ := sum_simplexClass z'
  rw [Fin.sum_univ_three, z₀, hs, z₂] at e₁
  rw [Fin.sum_univ_three, hw, z₁', z₂', simplexClass_eq_zero hX h₂] at e₂
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
    even_two, Even.neg_pow, one_pow, zero_add] at e₁ e₂
  rw [neg_add_eq_zero.1 e₂, ← sub_eq_zero, ← neg_eq_zero, ← e₁]
  abel

/-- **The first homology of the path component of `x` is divisible** when the automorphisms of `x`
have roots. -/
theorem divisible_homology_one (hX : IsCompleteNFoldSegal X) (x : X.Obj)
    (h : ∀ N : ℕ, N ≠ 0 → ∀ f : Aut (hoCat.mk x), ∃ g : Aut (hoCat.mk x), g ^ N = f) :
    Divisible ((homology 1).obj (component X.core x)) := fun N hN a => by
  have : SSet.KanComplex X.core := hX.2.1 _
  have : SSet.KanComplex (component X.core x) := kanComplex_componentsSubcomplex _
  have : SSet.KanComplex (X.zeroSlice _⦋0⦌) := (isCompleteSegalSpace_zeroSlice hX).1.1 0
  obtain ⟨p, hp⟩ := homologyι_mem_sphereClasses (n := 0) (fun m hm => by
    obtain rfl | rfl : m = 0 ∨ m = 1 := by lia
    · exact fills_component_zero _ _
    · exact fills_component_succ_of_loops (K := X.core) x fun f =>
        ⟨hoPullback.lift (a := 𝟙 _) (b := 𝟙 _) rfl, by ext⟩) (basePoint X.core x) a
  have h₀ : simplexClass (constSimplex (basePoint X.core x) 1) = 0 := by
    have e := sum_simplexClass (constSimplex (basePoint X.core x) 2)
    simp only [δ_constSimplex] at e
    rw [Fin.sum_univ_three] at e
    simpa using e
  have : IsIso (loopHom p) := RotationSphere.isIso_homOfPath_of_kan _ _ _
  obtain ⟨g, hg⟩ := h N hN (asIso (loopHom p))
  have hu (u : Aut (hoCat.mk x)) : ∃ r : Sphere (basePoint X.core x) 0, loopHom r = u.hom :=
    have : IsIso u.hom := Iso.isIso_hom u
    exists_loopHom_eq hX u.hom
  obtain ⟨q, hq⟩ := hu g
  have key (k : ℕ) : ∀ r : Sphere (basePoint X.core x) 0, loopHom r = (g ^ k).hom →
      simplexClass r.1 = k • simplexClass q.1 := by
    induction k with
    | zero => exact fun r hr => (simplexClass_eq_zero hX hr).trans (zero_smul _ _).symm
    | succ k ih =>
      intro r hr
      obtain ⟨s, hs⟩ := hu (g ^ k)
      rw [simplexClass_eq_add hX (p := q) (q := s) (r := r) (by rw [hq, hs, hr, pow_succ]; rfl),
        ih s hs, succ_nsmul']
  obtain ⟨b, hb⟩ := exists_homology (simplexClass q.1) (by
    rw [fromOpcycles_simplexClass, Fin.sum_univ_two, q.2, q.2]
    simp)
  refine ⟨b, homologyι_injective ?_⟩
  refine (map_nsmul (((component X.core x).chainComplex (AddCommGrpCat.of ℤ)).homologyι 1).hom N
    b).trans ?_
  refine (congrArg (N • ·) hb).trans (((key N p (by rw [hg]; rfl)).symm.trans ?_).trans hp.symm)
  exact ((congrArg _ h₀).trans (sub_zero _)).symm

end FurtherProofs.WittPowers

end
