import Canon.Lemmas.InfinityCat.SelfTensored
import Canon.Lemmas.InfinityCat.SliceLifting
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Extending families of edges

Let `p : X ⟶ S` be a map of simplicial sets.  A family of edges of `X` over a family of edges of
`S` extends along a monomorphism from its family of starts, with coCartesian values, if `p` is a
coCartesian fibration; so does a family of squares from its starts and two of its sides.  Along an
inner anodyne inclusion a family of edges extends with both ends prescribed if `p` is an inner
fibration.

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_edges`
* `InfinityCat.IsCoCartesianFibration.exists_squares`
* `InfinityCat.exists_edges_of_innerAnodyne`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- A family of coCartesian edges extends along a monomorphism from its family of starts. -/
theorem IsCoCartesianFibration.exists_edges (hp : IsCoCartesianFibration p) {A K : SSet.{u}}
    (i : A ⟶ K) [Mono i] (u : K ⟶ (ihom (Δ[1] : SSet.{u})).obj S) (a : K ⟶ X)
    (g : A ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (ha : a ≫ p = u ≫ arrowEnd S 0)
    (hg : g ≫ (ihom (Δ[1] : SSet.{u})).map p = i ≫ u) (hg₀ : g ≫ arrowEnd X 0 = i ≫ a)
    (hgc : ∀ x : A _⦋0⦌, IsCoCartesianEdge p (ihomEdge (g.app _ x))) :
    ∃ k : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      i ≫ k = g ∧ k ≫ (ihom (Δ[1] : SSet.{u})).map p = u ∧ k ≫ arrowEnd X 0 = a ∧
        ∀ x : K _⦋0⦌, IsCoCartesianEdge p (ihomEdge (k.app _ x)) := by
  obtain ⟨l, hl₁, hl₂, hl₃, hl₄⟩ := hp.exists_transport_of_mono i a (uncurry u) (uncurry g)
    (by rw [lift_const_uncurry, ha])
    (by rw [← uncurry_natural_right, hg, uncurry_natural_left])
    (by rw [lift_const_uncurry, hg₀])
    (fun x => by rw [← ihomEdge_app]; exact hgc x)
  refine ⟨curry l, ?_, ?_, ?_, fun x => ?_⟩
  · rw [← curry_natural_left, hl₂, curry_uncurry]
  · rw [← curry_natural_right, hl₁, curry_uncurry]
  · rw [curry_arrowEnd, hl₃]
  · rw [ihomEdge_app, uncurry_curry]
    exact hl₄ x

/-- A family of squares with two opposite coCartesian sides extends from a simplicial subset,
those two sides and the side through their starts. -/
theorem IsCoCartesianFibration.exists_squares (hp : IsCoCartesianFibration p) {K : SSet.{u}}
    (A : K.Subcomplex) (H : K ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj S) (s : K ⊗ Δ[1] ⟶ X)
    (g₀ g₁ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (G : (A : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (hs : s ≫ p = H ≫ arrowEnd S 0)
    (hg₀ : g₀ ≫ (ihom (Δ[1] : SSet.{u})).map p = ι₀ ≫ H)
    (hg₁ : g₁ ≫ (ihom (Δ[1] : SSet.{u})).map p = ι₁ ≫ H)
    (hG : G ≫ (ihom (Δ[1] : SSet.{u})).map p = A.ι ▷ Δ[1] ≫ H)
    (hs₀ : g₀ ≫ arrowEnd X 0 = ι₀ ≫ s) (hs₁ : g₁ ≫ arrowEnd X 0 = ι₁ ≫ s)
    (hGs : G ≫ arrowEnd X 0 = A.ι ▷ Δ[1] ≫ s)
    (h₀ : ι₀ ≫ G = A.ι ≫ g₀) (h₁ : ι₁ ≫ G = A.ι ≫ g₁)
    (hc₀ : ∀ x : K _⦋0⦌, IsCoCartesianEdge p (ihomEdge (g₀.app _ x)))
    (hc₁ : ∀ x : K _⦋0⦌, IsCoCartesianEdge p (ihomEdge (g₁.app _ x))) :
    ∃ L : K ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      A.ι ▷ Δ[1] ≫ L = G ∧ ι₀ ≫ L = g₀ ∧ ι₁ ≫ L = g₁ ∧
        L ≫ (ihom (Δ[1] : SSet.{u})).map p = H ∧ L ≫ arrowEnd X 0 = s ∧
        ∀ x : (K ⊗ Δ[1]) _⦋0⦌, IsCoCartesianEdge p (ihomEdge (L.app _ x)) := by
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds A G g₀ g₁ h₀ h₁
  let U := A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hcases : ∀ (d : SimplexCategoryᵒᵖ) (y : (U : SSet.{u}).obj d),
      (∃ hy : y.1.1 ∈ A.obj d, f.app d y = G.app d (⟨y.1.1, hy⟩, y.1.2)) ∨
        (y.1 = (ι₀ : K ⟶ K ⊗ Δ[1]).app d y.1.1 ∧ f.app d y = g₀.app d y.1.1) ∨
        (y.1 = (ι₁ : K ⟶ K ⊗ Δ[1]).app d y.1.1 ∧ f.app d y = g₁.app d y.1.1) := by
    intro d y
    rcases (Subcomplex.mem_unionProd_iff A _ y.1).1 y.2 with h | h
    · obtain ⟨j, hj⟩ := exists_eq_endSimplex_of_mem_boundary h
      fin_cases j
      · exact Or.inr (Or.inl ⟨Prod.ext rfl hj, hf₀ d y hj⟩)
      · exact Or.inr (Or.inr ⟨Prod.ext rfl hj, hf₁ d y hj⟩)
    · exact Or.inl ⟨h, hfG d y h⟩
  have hmap : f ≫ (ihom (Δ[1] : SSet.{u})).map p = U.ι ≫ H := by
    ext d y
    change ((ihom (Δ[1] : SSet.{u})).map p).app d (f.app d y) = H.app d y.1
    rcases hcases d y with ⟨hy, h⟩ | ⟨hy, h⟩ | ⟨hy, h⟩
    · rw [h]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hG d)
        ((⟨y.1.1, hy⟩, y.1.2) : ((A : SSet.{u}) ⊗ Δ[1]).obj d)
    · rw [h, hy]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hg₀ d) y.1.1
    · rw [h, hy]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hg₁ d) y.1.1
  have hstart : f ≫ arrowEnd X 0 = U.ι ≫ s := by
    ext d y
    change (arrowEnd X 0).app d (f.app d y) = s.app d y.1
    rcases hcases d y with ⟨hy, h⟩ | ⟨hy, h⟩ | ⟨hy, h⟩
    · rw [h]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hGs d)
        ((⟨y.1.1, hy⟩, y.1.2) : ((A : SSet.{u}) ⊗ Δ[1]).obj d)
    · rw [h, hy]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hs₀ d) y.1.1
    · rw [h, hy]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hs₁ d) y.1.1
  have hvert : ∀ y : (K ⊗ Δ[1]) _⦋0⦌,
      y.2 = endSimplex (op ⦋0⦌) 0 ∨ y.2 = endSimplex (op ⦋0⦌) 1 := fun y => by
    obtain ⟨j, hj⟩ := exists_eq_endSimplex_of_mem_boundary (t := y.2)
      (by rw [boundary_obj_eq_univ 0 1 Nat.one_pos]; exact Set.mem_univ _)
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj
  obtain ⟨L, hL, hLp, hLs, hLc⟩ := hp.exists_edges U.ι H s f hs hmap hstart fun y => by
    rcases hvert y.1 with h | h
    · rw [hf₀ _ y h]; exact hc₀ _
    · rw [hf₁ _ y h]; exact hc₁ _
  have hend : ∀ (d : SimplexCategoryᵒᵖ) (x : K.obj d) (j : Fin 2),
      (x, endSimplex d j) ∈ U.obj d := fun d x j =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  refine ⟨L, ?_, ?_, ?_, hLp, hLs, hLc⟩
  · ext d ⟨a, t⟩
    have hy : ((a.1, t) : (K ⊗ Δ[1]).obj d) ∈ U.obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr a.2)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hL d) ⟨_, hy⟩).trans (hfG d _ a.2)
  · ext d x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hL d) ⟨_, hend d x 0⟩).trans
      (hf₀ d _ rfl)
  · ext d x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hL d) ⟨_, hend d x 1⟩).trans
      (hf₁ d _ rfl)

/-- Along an inner anodyne inclusion a family of edges extends with both ends prescribed. -/
theorem exists_edges_of_innerAnodyne [InnerFibration p] {K : SSet.{u}} (A : K.Subcomplex)
    (hA : innerAnodyneExtensions A.ι) (u : K ⟶ (ihom (Δ[1] : SSet.{u})).obj S) (x₀ x₁ : K ⟶ X)
    (g : (A : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (hx₀ : x₀ ≫ p = u ≫ arrowEnd S 0) (hx₁ : x₁ ≫ p = u ≫ arrowEnd S 1)
    (hg : g ≫ (ihom (Δ[1] : SSet.{u})).map p = A.ι ≫ u)
    (hg₀ : g ≫ arrowEnd X 0 = A.ι ≫ x₀) (hg₁ : g ≫ arrowEnd X 1 = A.ι ≫ x₁) :
    ∃ k : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      A.ι ≫ k = g ∧ k ≫ (ihom (Δ[1] : SSet.{u})).map p = u ∧
        k ≫ arrowEnd X 0 = x₀ ∧ k ≫ arrowEnd X 1 = x₁ := by
  obtain ⟨G, hGdef⟩ : ∃ G : (A : SSet.{u}) ⊗ Δ[1] ⟶ X,
      G = lift (snd _ _) (fst _ _) ≫ uncurry g := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H : K ⊗ Δ[1] ⟶ S, H = lift (snd _ _) (fst _ _) ≫ uncurry u := ⟨_, rfl⟩
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds A G x₀ x₁
    (by rw [hGdef, ← hg₀, ← lift_const_uncurry g 0]; ext n x; rfl)
    (by rw [hGdef, ← hg₁, ← lift_const_uncurry g 1]; ext n x; rfl)
  have hGH : G ≫ p = A.ι ▷ Δ[1] ≫ H := by
    rw [hGdef, hHdef, Category.assoc, ← uncurry_natural_right, hg, uncurry_natural_left]
    ext n x
    rfl
  have hH₀ : x₀ ≫ p = ι₀ ≫ H := by
    rw [hHdef, hx₀, ← lift_const_uncurry u 0]; ext n x; rfl
  have hH₁ : x₁ ≫ p = ι₁ ≫ H := by
    rw [hHdef, hx₁, ← lift_const_uncurry u 1]; ext n x; rfl
  let U := A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hfp : f ≫ p = U.ι ≫ H := by
    ext d y
    change p.app d (f.app d y) = H.app d y.1
    rcases (Subcomplex.mem_unionProd_iff A _ y.1).1 y.2 with h | h
    · obtain ⟨j, hj⟩ := exists_eq_endSimplex_of_mem_boundary h
      fin_cases j
      · rw [hf₀ d y hj, show y.1 = (ι₀ : K ⟶ K ⊗ Δ[1]).app d y.1.1 from Prod.ext rfl hj]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ d) y.1.1
      · rw [hf₁ d y hj, show y.1 = (ι₁ : K ⟶ K ⊗ Δ[1]).app d y.1.1 from Prod.ext rfl hj]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ d) y.1.1
    · rw [hfG d y h]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hGH d)
        ((⟨y.1.1, h⟩, y.1.2) : ((A : SSet.{u}) ⊗ Δ[1]).obj d)
  have hanod : innerAnodyneExtensions U.ι :=
    innerAnodyneExtensions_pushoutObjObjι' (Subcomplex.unionProd.pushoutObjObj A _) hA
  have := hanod p (mem_innerFibrations p)
  have sq : CommSq f U.ι p H := ⟨hfp⟩
  have hend : ∀ (d : SimplexCategoryᵒᵖ) (x : K.obj d) (j : Fin 2),
      (x, endSimplex d j) ∈ U.obj d := fun d x j =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  let Φ : Δ[1] ⊗ K ⟶ X := lift (snd _ _) (fst _ _) ≫ sq.lift
  refine ⟨curry Φ, ?_, ?_, ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have : IsIso (lift (snd (A : SSet.{u}) Δ[1]) (fst (A : SSet.{u}) Δ[1])) :=
      (β_ (A : SSet.{u}) Δ[1]).isIso_hom
    rw [← cancel_epi (lift (snd (A : SSet.{u}) Δ[1]) (fst (A : SSet.{u}) Δ[1])), ← hGdef]
    ext d ⟨a, t⟩
    have hy : ((a.1, t) : (K ⊗ Δ[1]).obj d) ∈ U.obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr a.2)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left d) ⟨_, hy⟩).trans
      (hfG d _ a.2)
  · apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, Category.assoc, sq.fac_right, hHdef,
      ← Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_snd, Category.id_comp]
  · rw [curry_arrowEnd]
    ext d x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left d) ⟨_, hend d x 0⟩).trans
      (hf₀ d _ rfl)
  · rw [curry_arrowEnd]
    ext d x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left d) ⟨_, hend d x 1⟩).trans
      (hf₁ d _ rfl)

end InfinityCat
