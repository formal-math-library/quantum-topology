/-
The walking chain of invertible edges and Rezk's test object.
-/
import Canon.AlgebraicTopology.SimplicialSpace.Segal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# The walking chain of invertible edges

`Canon.SimplicialSpace.invertibleChainShape` consists of two triangles with collapsed long edges,
glued along an edge.  Rezk's test object `SSet.rezkTestObject` is a tetrahedron with the same two
collapsed edges.  The first is contained in the second, which is obtained from it by filling inner
horns.  So the two have the same maps into every Segal space, up to homotopy, and completeness may
be tested on either of them.  As simplicial sets they are different, since the walking chain has no
nondegenerate tetrahedron.

## Main results

* `Published3.Links.WalkingChain.innerAnodyneExtensions_toRezk`: the inclusion is inner anodyne.
* `Published3.Links.WalkingChain.restrictionEquivalences_toRezk`: the maps into a Segal space agree.
* `Published3.Links.WalkingChain.isCompleteSegalSpace_iff`: completeness on Rezk's test object.
* `Published3.Links.WalkingChain.isEmpty_iso`: the two simplicial sets are not isomorphic.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite SSet
open Canon.SimplicialSpace

universe u

namespace Published3.Links.WalkingChain

/-- The cosimplicial identities, before a further map. -/
theorem δ_comp_δ {n : ℕ} {i j : Fin (n + 2)} (H : i ≤ j) {Z : SSet.{u}} (f : Δ[n + 2] ⟶ Z) :
    SSet.stdSimplex.δ i ≫ SSet.stdSimplex.δ j.succ ≫ f =
      SSet.stdSimplex.δ j ≫ SSet.stdSimplex.δ i.castSucc ≫ f := by
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ f) (CosimplicialObject.δ_comp_δ SSet.stdSimplex H)

/-- A tetrahedron with two given outer faces lifts along an inner fibration. -/
theorem exists_tetrahedron {Y B : SSet.{u}} {p : Y ⟶ B} (hp : innerFibrations p)
    {t₃ t₀ : Δ[2] ⟶ Y} (h : SSet.stdSimplex.δ 0 ≫ t₃ = SSet.stdSimplex.δ 2 ≫ t₀) {q : Δ[3] ⟶ B}
    (h₃ : t₃ ≫ p = SSet.stdSimplex.δ 3 ≫ q) (h₀ : t₀ ≫ p = SSet.stdSimplex.δ 0 ≫ q) :
    ∃ Q : Δ[3] ⟶ Y, SSet.stdSimplex.δ 3 ≫ Q = t₃ ∧ SSet.stdSimplex.δ 0 ≫ Q = t₀ ∧ Q ≫ p = q := by
  have l₂ := hp _ (horn_ι_mem_innerHornInclusions (n := 2) (i := 1) (by decide) (by decide))
  have l₃ := hp _ (horn_ι_mem_innerHornInclusions (n := 3) (i := 1) (by decide) (by decide))
  -- the edges of the face which omits the third vertex
  have he : SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.δ 2 ≫ t₃ =
      SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.δ 1 ≫ t₀ := by
    have e₁ := δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide) t₃
    have e₂ := δ_comp_δ (i := (1 : Fin 2)) (j := 1) le_rfl t₀
    exact e₁.trans ((congrArg (_ ≫ ·) h).trans e₂)
  let φ := horn₂₁.isPushout.desc _ _ he
  have hφ₂ : horn₂₁.ι₀₁ ≫ φ = SSet.stdSimplex.δ 2 ≫ t₃ := horn₂₁.isPushout.inl_desc _ _ he
  have hφ₀ : horn₂₁.ι₁₂ ≫ φ = SSet.stdSimplex.δ 1 ≫ t₀ := horn₂₁.isPushout.inr_desc _ _ he
  have sq : CommSq φ Λ[2, 1].ι p (SSet.stdSimplex.δ 2 ≫ q) := by
    refine ⟨horn₂₁.isPushout.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, hφ₂, Category.assoc, h₃, horn.ι_ι_assoc]
      exact δ_comp_δ (i := (2 : Fin 3)) (j := 2) le_rfl q
    · rw [← Category.assoc, hφ₀, Category.assoc, h₀, horn.ι_ι_assoc]
      exact (δ_comp_δ (i := (0 : Fin 3)) (j := 1) (by decide) q).symm
  obtain ⟨⟨s, hs, hs'⟩⟩ := (l₂.sq_hasLift sq).exists_lift
  have hs₂ : SSet.stdSimplex.δ 2 ≫ s = SSet.stdSimplex.δ 2 ≫ t₃ := by
    rw [← hφ₂, ← hs, horn.ι_ι_assoc]
  have hs₀ : SSet.stdSimplex.δ 0 ≫ s = SSet.stdSimplex.δ 1 ≫ t₀ := by
    rw [← hφ₀, ← hs, horn.ι_ι_assoc]
  obtain ⟨ψ, hψ₀, hψ₂, hψ₃⟩ := horn₃₁.exists_desc t₀ s t₃ h.symm hs₀.symm hs₂
  have sq' : CommSq ψ Λ[3, 1].ι p q := by
    refine ⟨horn.hom_ext _ _ fun j hj => ?_⟩
    have key : horn.ι 1 j hj ≫ ψ ≫ p = horn.ι 1 j hj ≫ Λ[3, 1].ι ≫ q := by
      rw [← Category.assoc, horn.ι_ι_assoc]
      fin_cases j
      · exact (congrArg (· ≫ p) hψ₀).trans h₀
      · exact absurd rfl hj
      · exact (congrArg (· ≫ p) hψ₂).trans hs'
      · exact (congrArg (· ≫ p) hψ₃).trans h₃
    have := congrArg SSet.yonedaEquiv key
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, horn.yonedaEquiv_ι] at this
  obtain ⟨⟨Q, hQ, hQ'⟩⟩ := (l₃.sq_hasLift sq').exists_lift
  refine ⟨Q, ?_, ?_, hQ'⟩
  · rw [← hψ₃, ← hQ, horn.ι_ι_assoc]
  · rw [← hψ₀, ← hQ, horn.ι_ι_assoc]

/-! ### Rezk's test object -/

/-- The tetrahedron of Rezk's test object. -/
abbrev rezkSimplex : Δ[3] ⟶ rezkTestObject.{u} := pushout.inl _ _

/-- The image of the collapsed edge `{0, 2}` in Rezk's test object. -/
abbrev evenVertex : Δ[0] ⟶ rezkTestObject.{u} := coprod.inl ≫ pushout.inr _ _

/-- The image of the collapsed edge `{1, 3}` in Rezk's test object. -/
abbrev oddVertex : Δ[0] ⟶ rezkTestObject.{u} := coprod.inr ≫ pushout.inr _ _

variable {Y : SSet.{u}}

/-- An edge of the tetrahedron is one of its outer faces. -/
theorem map_mkOfLe_even (f : Δ[3] ⟶ Y) :
    SSet.stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin 4) 2 (by decide)) ≫ f =
      SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ SSet.stdSimplex.δ 3 ≫ f := by
  rw [← Category.assoc]
  refine congrArg (· ≫ f) ((congrArg SSet.stdSimplex.map ?_).trans (SSet.stdSimplex.map_comp _ _))
  ext i
  fin_cases i <;> rfl

/-- An edge of the tetrahedron is one of its outer faces. -/
theorem map_mkOfLe_odd (f : Δ[3] ⟶ Y) :
    SSet.stdSimplex.map (SimplexCategory.mkOfLe (1 : Fin 4) 3 (by decide)) ≫ f =
      SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ SSet.stdSimplex.δ 0 ≫ f := by
  rw [← Category.assoc]
  refine congrArg (· ≫ f) ((congrArg SSet.stdSimplex.map ?_).trans (SSet.stdSimplex.map_comp _ _))
  ext i
  fin_cases i <;> rfl

/-- The degeneracy of a vertex. -/
theorem map_const_eq (v : Δ[0] ⟶ Y) :
    SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ v =
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ v :=
  congrArg (· ≫ v) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The edge `{0, 2}` of the tetrahedron is collapsed. -/
theorem rezkSimplex_even :
    SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ SSet.stdSimplex.δ 3 ≫ rezkSimplex.{u} =
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ evenVertex := by
  have h : coprod.inl ≫ coprod.desc _ _ ≫ rezkSimplex.{u} =
    coprod.inl ≫ coprod.map _ _ ≫ pushout.inr _ _ := coprod.inl ≫= pushout.condition
  rw [coprod.inl_desc_assoc, coprod.inl_map_assoc] at h
  exact (map_mkOfLe_even _).symm.trans (h.trans (map_const_eq _))

/-- The edge `{1, 3}` of the tetrahedron is collapsed. -/
theorem rezkSimplex_odd :
    SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ SSet.stdSimplex.δ 0 ≫ rezkSimplex.{u} =
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ oddVertex := by
  have h : coprod.inr ≫ coprod.desc _ _ ≫ rezkSimplex.{u} =
    coprod.inr ≫ coprod.map _ _ ≫ pushout.inr _ _ := coprod.inr ≫= pushout.condition
  rw [coprod.inr_desc_assoc, coprod.inr_map_assoc] at h
  exact (map_mkOfLe_odd _).symm.trans (h.trans (map_const_eq _))

/-- A tetrahedron whose edges `{0, 2}` and `{1, 3}` are degenerate is a map out of Rezk's test
object. -/
theorem exists_rezkDesc (q : Δ[3] ⟶ Y) (v w : Δ[0] ⟶ Y)
    (hv : SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ SSet.stdSimplex.δ 3 ≫ q =
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ v)
    (hw : SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ SSet.stdSimplex.δ 0 ≫ q =
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ w) :
    ∃ f : rezkTestObject.{u} ⟶ Y,
      rezkSimplex ≫ f = q ∧ evenVertex ≫ f = v ∧ oddVertex ≫ f = w := by
  refine ⟨pushout.desc q (coprod.desc v w) (coprod.hom_ext ?_ ?_), pushout.inl_desc _ _ _, ?_, ?_⟩
  · rw [coprod.inl_desc_assoc, coprod.inl_map_assoc, coprod.inl_desc]
    exact (map_mkOfLe_even _).trans (hv.trans (map_const_eq _).symm)
  · rw [coprod.inr_desc_assoc, coprod.inr_map_assoc, coprod.inr_desc]
    exact (map_mkOfLe_odd _).trans (hw.trans (map_const_eq _).symm)
  · rw [Category.assoc, pushout.inr_desc, coprod.inl_desc]
  · rw [Category.assoc, pushout.inr_desc, coprod.inr_desc]

/-- Maps out of Rezk's test object are determined by the tetrahedron. -/
theorem rezk_hom_ext {f g : rezkTestObject.{u} ⟶ Y} (h : rezkSimplex ≫ f = rezkSimplex ≫ g)
    (he : evenVertex ≫ f = evenVertex ≫ g) (ho : oddVertex ≫ f = oddVertex ≫ g) : f = g :=
  pushout.hom_ext h (coprod.hom_ext
    ((Category.assoc _ _ _).symm.trans (he.trans (Category.assoc _ _ _)))
    ((Category.assoc _ _ _).symm.trans (ho.trans (Category.assoc _ _ _))))

/-! ### The walking chain -/

/-- The walking chain of invertible edges maps to Rezk's test object. -/
def toRezk : invertibleChainShape.{u} ⟶ rezkTestObject.{u} :=
  pushout.desc
    (pushout.desc (SSet.stdSimplex.δ 3 ≫ rezkSimplex) evenVertex rezkSimplex_even)
    (pushout.desc (SSet.stdSimplex.δ 0 ≫ rezkSimplex) oddVertex rezkSimplex_odd) (by
      rw [Category.assoc, Category.assoc, pushout.inl_desc, pushout.inl_desc]
      exact δ_comp_δ (i := (0 : Fin 3)) (j := 2) (by decide) _)

/-- The two triangles of the walking chain. -/
abbrev chainTriangle (i : Fin 2) : Δ[2] ⟶ invertibleChainShape.{u} :=
  pushout.inl _ _ ≫ ![pushout.inl _ _, pushout.inr _ _] i

/-- The images of the collapsed edges of the two triangles of the walking chain. -/
abbrev chainVertex (i : Fin 2) : Δ[0] ⟶ invertibleChainShape.{u} :=
  pushout.inr _ _ ≫ ![pushout.inl _ _, pushout.inr _ _] i

/-- The long edges of the triangles are collapsed. -/
theorem chainTriangle_collapsed (i : Fin 2) :
    SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ chainTriangle.{u} i =
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ chainVertex i := by
  rw [← Category.assoc, pushout.condition, Category.assoc]

/-- The triangles are glued along an edge. -/
theorem chainTriangle_glued :
    SSet.stdSimplex.δ 0 ≫ chainTriangle.{u} 0 = SSet.stdSimplex.δ 2 ≫ chainTriangle 1 := by
  have h : retractionShapeEdge.{u} 0 ≫ pushout.inl _ _ = retractionShapeEdge 2 ≫ pushout.inr _ _ :=
    pushout.condition
  rw [Category.assoc, Category.assoc] at h
  exact h

/-- Maps out of the walking chain are determined by the triangles. -/
theorem chain_hom_ext {f g : invertibleChainShape.{u} ⟶ Y}
    (h : ∀ i, chainTriangle i ≫ f = chainTriangle i ≫ g)
    (h' : ∀ i, chainVertex i ≫ f = chainVertex i ≫ g) : f = g :=
  pushout.hom_ext
    (pushout.hom_ext ((Category.assoc _ _ _).symm.trans ((h 0).trans (Category.assoc _ _ _)))
      ((Category.assoc _ _ _).symm.trans ((h' 0).trans (Category.assoc _ _ _))))
    (pushout.hom_ext ((Category.assoc _ _ _).symm.trans ((h 1).trans (Category.assoc _ _ _)))
      ((Category.assoc _ _ _).symm.trans ((h' 1).trans (Category.assoc _ _ _))))

/-- The first triangle is a face of the tetrahedron. -/
theorem chainTriangle_zero_toRezk :
    chainTriangle.{u} 0 ≫ toRezk = SSet.stdSimplex.δ 3 ≫ rezkSimplex := by
  rw [toRezk, Category.assoc]
  exact (congrArg (_ ≫ ·) (pushout.inl_desc _ _ _)).trans (pushout.inl_desc _ _ _)

/-- The second triangle is a face of the tetrahedron. -/
theorem chainTriangle_one_toRezk :
    chainTriangle.{u} 1 ≫ toRezk = SSet.stdSimplex.δ 0 ≫ rezkSimplex := by
  rw [toRezk, Category.assoc]
  exact (congrArg (_ ≫ ·) (pushout.inr_desc _ _ _)).trans (pushout.inl_desc _ _ _)

/-- The first collapsed edge is one of the tetrahedron. -/
theorem chainVertex_zero_toRezk : chainVertex.{u} 0 ≫ toRezk = evenVertex := by
  rw [toRezk, Category.assoc]
  exact (congrArg (_ ≫ ·) (pushout.inl_desc _ _ _)).trans (pushout.inr_desc _ _ _)

/-- The second collapsed edge is one of the tetrahedron. -/
theorem chainVertex_one_toRezk : chainVertex.{u} 1 ≫ toRezk = oddVertex := by
  rw [toRezk, Category.assoc]
  exact (congrArg (_ ≫ ·) (pushout.inr_desc _ _ _)).trans (pushout.inr_desc _ _ _)

/-- Rezk's test object is obtained from the walking chain by filling inner horns. -/
theorem innerAnodyneExtensions_toRezk : innerAnodyneExtensions toRezk.{u} := by
  intro Y B p hp
  refine ⟨fun {f g} sq => ?_⟩
  have w : ∀ {Z : SSet.{u}} (c : Z ⟶ invertibleChainShape) (d : Z ⟶ rezkTestObject),
      c ≫ toRezk = d → (c ≫ f) ≫ p = d ≫ g := fun c d e => by
    rw [Category.assoc, sq.w, ← Category.assoc, e]
  obtain ⟨Q, hQ₃, hQ₀, hQ⟩ := exists_tetrahedron hp (t₃ := chainTriangle 0 ≫ f)
    (t₀ := chainTriangle 1 ≫ f) (q := rezkSimplex ≫ g)
    (by rw [← Category.assoc, chainTriangle_glued, Category.assoc])
    ((w _ _ chainTriangle_zero_toRezk).trans (Category.assoc _ _ _))
    ((w _ _ chainTriangle_one_toRezk).trans (Category.assoc _ _ _))
  obtain ⟨l, hl, he, ho⟩ := exists_rezkDesc Q (chainVertex 0 ≫ f) (chainVertex 1 ≫ f)
    (by rw [hQ₃, ← Category.assoc, chainTriangle_collapsed, Category.assoc])
    (by rw [hQ₀, ← Category.assoc, chainTriangle_collapsed, Category.assoc])
  refine CommSq.HasLift.mk' ⟨l, chain_hom_ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩), rezk_hom_ext ?_ ?_ ?_⟩
  · rw [← Category.assoc, chainTriangle_zero_toRezk, Category.assoc, hl, hQ₃]
  · rw [← Category.assoc, chainTriangle_one_toRezk, Category.assoc, hl, hQ₀]
  · rw [← Category.assoc, chainVertex_zero_toRezk, he]
  · rw [← Category.assoc, chainVertex_one_toRezk, ho]
  · rw [← Category.assoc, hl, hQ]
  · rw [← Category.assoc, he, w _ _ chainVertex_zero_toRezk]
  · rw [← Category.assoc, ho, w _ _ chainVertex_one_toRezk]

/-! ### Segal spaces -/

section Segal

variable {X : Canon.SimplicialSpace.{u}} (hF : X.IsDiscretelyFibrant) (hX : X.IsSegalSpace)

include hF hX

/-- Maps of Rezk's test object and of the walking chain into a Segal space agree up to homotopy. -/
theorem restrictionEquivalences_toRezk : X.restrictionEquivalences toRezk :=
  restrictionEquivalences_of_innerAnodyne hF hX innerAnodyneExtensions_toRezk

/-- Completeness may be tested on Rezk's test object as well as on the walking chain. -/
theorem restrictionEquivalences_vertex_iff :
    X.restrictionEquivalences invertibleChainVertex ↔ X.restrictionEquivalences evenVertex := by
  have h := restrictionEquivalences_toRezk hF hX
  have e : invertibleChainVertex ≫ toRezk = evenVertex := chainVertex_zero_toRezk
  rw [← e]
  refine ⟨fun h' => restrictionEquivalences_comp h' h, fun h' =>
    (hF.restrictionEquivalences_iff _).2 ?_⟩
  have h2 : Canon.IsWeakEquivalence (Canon.mapSpace.precomp
      (Canon.discreteSpaceMap invertibleChainVertex.{u} ≫ Canon.discreteSpaceMap toRezk) X) :=
    Canon.IsWeakEquivalence.of_rlp h'
  rw [Canon.mapSpace.precomp_comp] at h2
  exact (Canon.IsWeakEquivalence.comp_iff_right (.of_rlp h)).1 h2

/-- A Segal space is complete exactly when its maps of Rezk's test object are its objects. -/
theorem isCompleteSegalSpace_iff :
    X.IsCompleteSegalSpace ↔ X.restrictionEquivalences evenVertex :=
  (hF.isCompleteSegalSpace_iff hX).trans (restrictionEquivalences_vertex_iff hF hX)

end Segal

/-! ### The two objects are different -/

/-- A pushout of simplicial sets of small dimension has small dimension. -/
theorem hasDimensionLT_pushout {A B C : SSet.{u}} (f : A ⟶ B) (g : A ⟶ C) (d : ℕ)
    [B.HasDimensionLT d] [C.HasDimensionLT d] : (pushout f g).HasDimensionLT d where
  degenerate_eq_top n hn := by
    let i : B ⟶ pushout f g := pushout.inl f g
    let j : C ⟶ pushout f g := pushout.inr f g
    let S : (pushout f g).Subcomplex := Subcomplex.range i ⊔ Subcomplex.range j
    let i' : B ⟶ S := Subcomplex.toRange i ≫ Subcomplex.homOfLE le_sup_left
    let j' : C ⟶ S := Subcomplex.toRange j ≫ Subcomplex.homOfLE le_sup_right
    let r : pushout f g ⟶ S := pushout.desc i' j' (by
      rw [← cancel_mono S.ι]
      exact (pushout.condition : f ≫ i = g ≫ j))
    have hr : r ≫ S.ι = 𝟙 _ := pushout.hom_ext
      (by rw [pushout.inl_desc_assoc, Category.comp_id]; rfl)
      (by rw [pushout.inr_desc_assoc, Category.comp_id]; rfl)
    refine Set.eq_univ_of_forall fun x => ?_
    have hx : S.ι.app _ (r.app _ x) = x := ConcreteCategory.congr_hom (NatTrans.congr_app hr _) x
    rcases (r.app _ x).2 with ⟨y, hy⟩ | ⟨y, hy⟩
    · rw [← hy.trans hx]
      exact degenerate_app_apply (by simp [B.degenerate_eq_univ_of_hasDimensionLT d n hn]) i
    · rw [← hy.trans hx]
      exact degenerate_app_apply (by simp [C.degenerate_eq_univ_of_hasDimensionLT d n hn]) j

/-- The walking chain has dimension two. -/
theorem hasDimensionLT_chain : invertibleChainShape.{u}.HasDimensionLT 3 := by
  have h0 : (Δ[0] : SSet.{u}).HasDimensionLT 3 := hasDimensionLT_of_le _ 1 3
  have h1 : retractionShape.{u}.HasDimensionLT 3 := hasDimensionLT_pushout _ _ 3
  exact hasDimensionLT_pushout _ _ 3

/-- The simplex of the walking isomorphism with the given vertices. -/
def isoSimplex {n : ℕ} (v : Fin (n + 1) → Bool) : Δ[n] ⟶ coherentIso.{u} :=
  SSet.yonedaEquiv.symm (Codiscrete.equivFun.symm fun k => .up (v k))

/-- The vertices of a face or a degeneracy. -/
theorem map_isoSimplex {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (v : Fin (n + 1) → Bool) :
    SSet.stdSimplex.map f ≫ isoSimplex.{u} v = isoSimplex fun k => v (f.toOrderHom k) := by
  apply SSet.yonedaEquiv.injective
  apply Codiscrete.equivFun.injective
  rfl

/-- Rezk's test object has a nondegenerate tetrahedron. -/
theorem not_hasDimensionLT_rezk : ¬ rezkTestObject.{u}.HasDimensionLT 3 := fun h => by
  have key : ∀ (i : Fin 4) (v : Fin 4 → Bool) (b : Bool)
      (_ : ∀ k, v ((SimplexCategory.δ i).toOrderHom ((SimplexCategory.δ 1).toOrderHom k)) = b),
      SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ SSet.stdSimplex.δ i ≫ isoSimplex.{u} v =
        SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ isoSimplex fun _ => b :=
    fun i v b hb => (congrArg (_ ≫ ·) (map_isoSimplex (SimplexCategory.δ i) v)).trans
      ((map_isoSimplex _ _).trans ((congrArg isoSimplex (funext hb)).trans
        (map_isoSimplex (SimplexCategory.σ (0 : Fin 1)) fun _ => b).symm))
  let v : Fin 4 → Bool := ![false, true, false, true]
  obtain ⟨f, hf, -, -⟩ := exists_rezkDesc (isoSimplex.{u} v) (isoSimplex fun _ => false)
    (isoSimplex fun _ => true) (key 3 v false (by decide)) (key 0 v true (by decide))
  have hx : SSet.yonedaEquiv rezkSimplex.{u} ∈ rezkTestObject.{u}.degenerate 3 := by
    simp [rezkTestObject.{u}.degenerate_eq_univ_of_hasDimensionLT 3 3]
  have hy := degenerate_app_apply hx f
  rw [← SSet.yonedaEquiv_comp, hf, degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hy
  obtain ⟨i, z, hz⟩ := hy
  have hv : ∀ k : Fin 4, (ULift.up (v k) : ULift.{u} Bool) =
      (z.obj ((SimplexCategory.σ i).toOrderHom k)).as := fun k =>
    congrFun (congrArg Codiscrete.equivFun hz.symm) k
  have hσ : (SimplexCategory.σ i).toOrderHom i.castSucc =
      (SimplexCategory.σ i).toOrderHom i.succ :=
    (Fin.predAbove_castSucc_self i).trans (Fin.predAbove_succ_self i).symm
  have hne : ∀ i : Fin 3, v i.castSucc ≠ v i.succ := by decide
  exact hne i (congrArg ULift.down ((hv i.castSucc).trans
    ((congrArg (fun k => (z.obj k).as) hσ).trans (hv i.succ).symm)))

/-- The walking chain and Rezk's test object are not isomorphic. -/
theorem isEmpty_iso : IsEmpty (invertibleChainShape.{u} ≅ rezkTestObject.{u}) :=
  ⟨fun e => not_hasDimensionLT_rezk ((hasDimensionLT_iff_of_iso e 3).1 hasDimensionLT_chain)⟩

end Published3.Links.WalkingChain
