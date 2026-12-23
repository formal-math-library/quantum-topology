import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.Quasicategory.StrictSegal
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
import Mathlib.CategoryTheory.SingleObj

/-!
# Weighted limits of discrete bisimplicial sets

The discrete bisimplicial set of a simplicial set `K` has the constant simplicial set at the set
`K_m` as its `m`-th column. Its limit weighted by a simplicial set `W` is the constant simplicial
set at the set of maps `W ⟶ K`, and a map of weights `i : A ⟶ B` induces on these limits the map
of constant simplicial sets given by precomposition with `i`. So a lifting condition on the
induced map is a condition on the function `(B ⟶ K) → (A ⟶ K)`:

* `SSet.DiscreteBisimplicial.rlp_J_weightedLimFlipObjMap`: the induced map is always a Kan
  fibration.
* `SSet.DiscreteBisimplicial.rlp_monomorphisms_weightedLimFlipObjMap_iff`: it lifts against all
  monomorphisms exactly when precomposition with `i` is bijective.

For any simplicial object `X` the limit weighted by the standard `n`-simplex is `X_n`, and the
map of weighted limits induced by `i : A ⟶ Δ[n]` becomes the map
`SSet.DiscreteBisimplicial.stdSimplexRestriction X i : X_n ⟶ {A, X}` given by the simplicial
operators of `X` (`SSet.DiscreteBisimplicial.weightedLimFlipObjMap_stdSimplex_iff`); the map
induced by the classifying map `Δ[n] ⟶ A` of a simplex `x` becomes the projection of `{A, X}`
at `x` (`SSet.DiscreteBisimplicial.weightedLimFlipObjMap_yonedaEquiv_symm_iff`).

The file then records the filling properties used with these:

* `SSet.DiscreteBisimplicial.bijective_innerHorn_comp_nerve`: inner horns in the nerve of a
  category have exactly one filler.
* `SSet.DiscreteBisimplicial.not_surjective_horn_two_one_comp`: the inner horn `Λ[2, 1]` has an
  inner horn without a filler, its own identity.
* `SSet.DiscreteBisimplicial.not_surjective_boundary_two_comp_nerve`: the nerve of the
  multiplicative monoid `ℕ` has a triangle without a filler.
* `SSet.DiscreteBisimplicial.not_injective_coherentIso_vertex_comp`: two endomorphisms of the
  coherent isomorphism agree at its source vertex.
* `SSet.DiscreteBisimplicial.bijective_coherentIso_vertex_comp_nerve`: in the nerve of a partial
  order every vertex is the source vertex of exactly one map from the coherent isomorphism.
-/

open CategoryTheory Limits Opposite Simplicial

namespace SSet

namespace DiscreteBisimplicial

/-- The discrete bisimplicial set of `K`. -/
abbrev discreteSimplicial (K : SSet.{0}) : SimplicialObject SSet.{0} :=
  K ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The map of constant simplicial sets given by a function. -/
abbrev constMap {S S' : Type} (g : S → S') :
    (Functor.const SimplexCategoryᵒᵖ).obj S ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S' :=
  (Functor.const SimplexCategoryᵒᵖ).map (TypeCat.ofHom g)

section Cone

variable (W K : SSet.{0})

/-- The weighted cone over the discrete bisimplicial set of `K` with weight `W` whose point is
the constant simplicial set at the set of maps `W ⟶ K`. -/
def discreteCone : WeightedCone W (discreteSimplicial K) :=
  WeightedCone.mk ((Functor.const SimplexCategoryᵒᵖ).obj (W ⟶ K))
    (fun j x ↦ constMap fun φ : W ⟶ K ↦ φ.app j x)
    (fun j₁ j₂ x f ↦ by
      ext p φ
      exact (NatTrans.naturality_apply φ f x).symm)

/-- The weighted cone `discreteCone W K` is a limit. -/
def isLimitDiscreteCone : (discreteCone W K).IsLimit where
  lift s :=
    { app p := TypeCat.ofHom fun z ↦
        { app j := TypeCat.ofHom fun x ↦ (WeightedCone.π s x).app p z
          naturality j₁ j₂ f := by
            ext x
            exact (congrArg (fun ψ ↦ ψ.app p z) (WeightedCone.w s x f)).symm }
      naturality p q g := by
        ext z
        apply NatTrans.ext
        ext j x
        exact NatTrans.naturality_apply (WeightedCone.π s x) g z }
  fac s x := by
    ext p z
    rfl
  uniq s m hm := by
    ext p z
    apply NatTrans.ext
    ext j x
    exact congrArg (fun ψ ↦ ψ.app p z) (hm ⟨j, x⟩)

/-- The weighted limit of the discrete bisimplicial set of `K` is the constant simplicial set
at the set of maps from the weight to `K`. -/
noncomputable def weightedLimDiscreteIso :
    W.weightedLimObjObj (discreteSimplicial K) ≅ (Functor.const SimplexCategoryᵒᵖ).obj (W ⟶ K) :=
  IsLimit.conePointUniqueUpToIso (W.isLimitWeightedLimCone _) (isLimitDiscreteCone W K)

theorem weightedLimDiscreteIso_hom_π {j : SimplexCategoryᵒᵖ} (x : W.obj j) :
    (weightedLimDiscreteIso W K).hom ≫ (constMap fun φ : W ⟶ K ↦ φ.app j x) =
      W.weightedLimObjObjπ (discreteSimplicial K) x :=
  IsLimit.conePointUniqueUpToIso_hom_comp (W.isLimitWeightedLimCone _)
    (isLimitDiscreteCone W K) ⟨j, x⟩

variable {W} in
/-- Under the comparison isomorphisms, the map of weighted limits of the discrete bisimplicial
set of `K` induced by a map of weights `i : A ⟶ B` is precomposition with `i`. -/
theorem weightedLimFlipObjMap_discrete {A B : SSet.{0}} (i : A ⟶ B) :
    Functor.weightedLimFlipObjMap i (discreteSimplicial K) ≫ (weightedLimDiscreteIso A K).hom =
      (weightedLimDiscreteIso B K).hom ≫ constMap fun φ : B ⟶ K ↦ i ≫ φ := by
  refine WeightedCone.IsLimit.hom_ext (isLimitDiscreteCone A K) fun {j} x ↦ ?_
  have h1 := weightedLimDiscreteIso_hom_π A K x
  have h2 := weightedLimDiscreteIso_hom_π B K (i.app j x)
  change (Functor.weightedLimFlipObjMap i (discreteSimplicial K) ≫
      (weightedLimDiscreteIso A K).hom) ≫ (constMap fun φ : A ⟶ K ↦ φ.app j x) =
    ((weightedLimDiscreteIso B K).hom ≫ constMap fun φ : B ⟶ K ↦ i ≫ φ) ≫
      (constMap fun φ : A ⟶ K ↦ φ.app j x)
  rw [Category.assoc, h1, Functor.weightedLimObjObjMap_π, ← h2, Category.assoc]
  rfl

/-- A class of maps of simplicial sets closed under isomorphisms contains the map of weighted
limits of the discrete bisimplicial set of `K` induced by `i : A ⟶ B` exactly when it contains
the map of constant simplicial sets given by precomposition with `i`. -/
theorem weightedLimFlipObjMap_discrete_iff (T : MorphismProperty SSet.{0}) [T.RespectsIso]
    {A B : SSet.{0}} (i : A ⟶ B) :
    T (Functor.weightedLimFlipObjMap i (discreteSimplicial K)) ↔
      T (constMap fun φ : B ⟶ K ↦ i ≫ φ) := by
  rw [← T.cancel_right_of_respectsIso _ (weightedLimDiscreteIso A K).hom,
    weightedLimFlipObjMap_discrete, T.cancel_left_of_respectsIso]

end Cone

section Const

variable {S S' : Type}

/-- A map to a constant simplicial set takes the same value on a simplex and on each of its
faces and degeneracies. -/
theorem app_const_eq {X : SSet.{0}} (φ : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S)
    {p q : SimplexCategoryᵒᵖ} (f : p ⟶ q) (y : X.obj p) :
    φ.app q (X.map f y) = φ.app p y :=
  NatTrans.naturality_apply φ f y

/-- A map from a standard simplex to a constant simplicial set takes at each vertex the value
it takes at the generating simplex. -/
theorem app_vertex_eq_yonedaEquiv {n : ℕ}
    (b : (Δ[n] : SSet.{0}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S) (k : Fin (n + 1)) :
    b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) = yonedaEquiv b := by
  refine Eq.trans (congrArg (b.app _) ?_)
    (app_const_eq b (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op (stdSimplex.objEquiv.symm (𝟙 _)))
  exact stdSimplex.ext _ _ fun a ↦ by fin_cases a; rfl

/-- The map of constant simplicial sets given by a bijection is an isomorphism. -/
theorem isIso_constMap {g : S → S'} (hg : Function.Bijective g) : IsIso (constMap g) := by
  have : IsIso (TypeCat.ofHom g) := (isIso_iff_bijective _).2 hg
  exact Functor.map_isIso _ _

open modelCategoryQuillen in
/-- Every map of constant simplicial sets is a Kan fibration. -/
theorem rlp_J_constMap (g : S → S') : J.rlp (constMap g) := by
  intro _ _ j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  refine ⟨fun {t b} sq ↦ ?_⟩
  have hne : (if k = 0 then 1 else 0 : Fin (n + 2)) ≠ k := by
    split_ifs with h0
    · subst h0
      exact Fin.zero_lt_one.ne'
    · exact Ne.symm h0
  have hv : stdSimplex.obj₀Equiv.symm k ∈ (Λ[n + 1, k]).obj (op ⦋0⦌) := by
    rw [mem_horn_iff_notMem_range]
    refine ⟨_, hne, ?_⟩
    rintro ⟨a, ha⟩
    exact hne ha.symm
  let v : (Λ[n + 1, k] : SSet.{0}) _⦋0⦌ := ⟨_, hv⟩
  have hface : ∀ (j : Fin (n + 2)) (hj : j ≠ k), ∃ α : ⦋0⦌ ⟶ ⦋n⦌,
      (Λ[n + 1, k] : SSet.{0}).map α.op (horn.face k j hj) = v := by
    intro j hj
    obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hj.symm
    refine ⟨SimplexCategory.const _ _ i', Subtype.ext (stdSimplex.ext _ _ fun a ↦ ?_)⟩
    fin_cases a
    exact hi'
  refine ⟨⟨⟨SSet.const (t.app _ v), ?_, ?_⟩⟩⟩
  · rw [SSet.comp_const]
    apply horn.hom_ext
    intro j hj
    obtain ⟨α, hα⟩ := hface j hj
    rw [← app_const_eq t α.op, hα]
    rfl
  · rw [SSet.const_comp]
    apply yonedaEquiv.injective
    have hsq := congrArg (fun φ ↦ φ.app _ v) sq.w
    exact hsq.trans (app_vertex_eq_yonedaEquiv b k)

/-- A simplex of the boundary of the standard `1`-simplex is constant. -/
theorem boundary_one_apply_eq {p : SimplexCategoryᵒᵖ} (x : (∂Δ[1] : SSet.{0}).obj p)
    (a b : Fin (p.unop.len + 1)) :
    stdSimplex.asOrderHom x.1 a = stdSimplex.asOrderHom x.1 b := by
  by_contra hab
  refine x.2 fun y ↦ ?_
  have h1 : (stdSimplex.asOrderHom x.1 a).val ≠ (stdSimplex.asOrderHom x.1 b).val :=
    fun h ↦ hab (Fin.ext h)
  have ha := (stdSimplex.asOrderHom x.1 a).isLt
  have hb := (stdSimplex.asOrderHom x.1 b).isLt
  have hy := y.isLt
  have : y.val = (stdSimplex.asOrderHom x.1 a).val ∨
      y.val = (stdSimplex.asOrderHom x.1 b).val := by omega
  rcases this with e | e
  · exact ⟨a, Fin.ext e.symm⟩
  · exact ⟨b, Fin.ext e.symm⟩

/-- The boundary of the standard `0`-simplex has no simplices. -/
theorem isEmpty_boundary_zero (p : SimplexCategoryᵒᵖ) :
    IsEmpty ((∂Δ[0] : SSet.{0}).obj p) :=
  ⟨fun x ↦ x.2 fun y ↦ ⟨0, Fin.ext (by
    have h1 := y.isLt
    have h2 := (stdSimplex.asOrderHom x.1 0).isLt
    omega)⟩⟩

/-- A map of constant simplicial sets has the right lifting property against all monomorphisms
exactly when the underlying function is bijective. -/
theorem rlp_monomorphisms_constMap_iff (g : S → S') :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (constMap g) ↔ Function.Bijective g := by
  constructor
  · intro h
    constructor
    · intro s₀ s₁ hs
      have := h _ (MorphismProperty.monomorphisms.infer_property (boundary.{0} 1).ι)
      let t : ((∂Δ[1] : SSet.{0}) : SSet.{0}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S :=
        { app p := TypeCat.ofHom fun x ↦ if stdSimplex.asOrderHom x.1 0 = 0 then s₀ else s₁
          naturality p q f := by
            ext x
            have := boundary_one_apply_eq x (f.unop.toOrderHom 0) 0
            change (if stdSimplex.asOrderHom x.1 (f.unop.toOrderHom 0) = 0 then s₀ else s₁) =
              if stdSimplex.asOrderHom x.1 0 = 0 then s₀ else s₁
            rw [this] }
      have sq : CommSq t (boundary.{0} 1).ι (constMap g) (SSet.const (g s₀)) := ⟨by
        ext p x
        change g (if stdSimplex.asOrderHom x.1 0 = 0 then s₀ else s₁) = g s₀
        split_ifs
        · rfl
        · exact hs.symm⟩
      have hmem : ∀ i : Fin 2,
          stdSimplex.obj₀Equiv.symm i ∈ (boundary.{0} 1).obj (op ⦋0⦌) := fun i ↦ by
        rw [boundary_obj_eq_univ 0 1]
        trivial
      have h0 : sq.lift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = s₀ :=
        congrArg (fun φ ↦ φ.app (op ⦋0⦌) ⟨_, hmem 0⟩) sq.fac_left
      have h1 : sq.lift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = s₁ :=
        congrArg (fun φ ↦ φ.app (op ⦋0⦌) ⟨_, hmem 1⟩) sq.fac_left
      rw [← h0, ← h1, app_vertex_eq_yonedaEquiv, app_vertex_eq_yonedaEquiv]
    · intro s'
      have := h _ (MorphismProperty.monomorphisms.infer_property (boundary.{0} 0).ι)
      let t : ((∂Δ[0] : SSet.{0}) : SSet.{0}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S :=
        { app p := TypeCat.ofHom fun x ↦ (isEmpty_boundary_zero p).elim x
          naturality p q f := by
            ext x
            exact (isEmpty_boundary_zero p).elim x }
      have sq : CommSq t (boundary.{0} 0).ι (constMap g) (yonedaEquiv.symm s') :=
        ⟨boundary.hom_ext₀⟩
      refine ⟨yonedaEquiv sq.lift, ?_⟩
      have := congrArg yonedaEquiv sq.fac_right
      rw [Equiv.apply_symm_apply] at this
      exact this
  · intro hg
    have := isIso_constMap hg
    exact MorphismProperty.of_isIso _ _

end Const


/-- The map of weighted limits of the discrete bisimplicial set of `K` induced by any map of
weights is a Kan fibration. -/
theorem rlp_J_weightedLimFlipObjMap (K : SSet.{0}) {A B : SSet.{0}} (i : A ⟶ B) :
    modelCategoryQuillen.J.rlp
      (Functor.weightedLimFlipObjMap i (discreteSimplicial K)) :=
  (weightedLimFlipObjMap_discrete_iff K _ i).2 (rlp_J_constMap _)

/-- The map of weighted limits of the discrete bisimplicial set of `K` induced by a map of
weights `i : A ⟶ B` lifts against all monomorphisms exactly when every map `A ⟶ K` extends
along `i` to exactly one map `B ⟶ K`. -/
theorem rlp_monomorphisms_weightedLimFlipObjMap_iff (K : SSet.{0}) {A B : SSet.{0}}
    (i : A ⟶ B) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
        (Functor.weightedLimFlipObjMap i (discreteSimplicial K)) ↔
      Function.Bijective fun φ : B ⟶ K ↦ i ≫ φ :=
  (weightedLimFlipObjMap_discrete_iff K _ i).trans (rlp_monomorphisms_constMap_iff _)

section Nerve

/-- Each edge of the spine of the standard simplex lies in every inner horn. -/
theorem mkOfSucc_mem_innerHorn {n : ℕ} {k : Fin (n + 3)} (h0 : 0 < k)
    (hn : k < Fin.last (n + 2)) (a : Fin (n + 2)) :
    stdSimplex.objEquiv.symm (SimplexCategory.mkOfSucc a) ∈
      (horn.{0} (n + 2) k).obj (op ⦋1⦌) := by
  have hab : ∀ b : Fin 2, (SimplexCategory.mkOfSucc a).toOrderHom b = a.castSucc ∨
      (SimplexCategory.mkOfSucc a).toOrderHom b = a.succ := by
    rw [Fin.forall_fin_two]
    exact ⟨Or.inl (SimplexCategory.mkOfSucc_homToOrderHom_zero a),
      Or.inr (SimplexCategory.mkOfSucc_homToOrderHom_one a)⟩
  rw [mem_horn_iff_notMem_range]
  by_cases ha : a = 0
  · refine ⟨Fin.last _, hn.ne', ?_⟩
    rintro ⟨b, hb⟩
    rw [stdSimplex.objEquiv_symm_apply] at hb
    subst ha
    rcases hab b with h | h <;> rw [h] at hb <;>
      exact absurd (congrArg Fin.val hb) (by simp)
  · refine ⟨0, h0.ne, ?_⟩
    rintro ⟨b, hb⟩
    rw [stdSimplex.objEquiv_symm_apply] at hb
    rcases hab b with h | h <;> rw [h] at hb
    · exact ha (Fin.ext (by simpa using congrArg Fin.val hb))
    · exact absurd (congrArg Fin.val hb) (by simp)

/-- Every inner horn in the nerve of a category has exactly one filler. -/
theorem bijective_innerHorn_comp_nerve (C : Type) [SmallCategory C] {n : ℕ} {k : Fin (n + 3)}
    (h0 : 0 < k) (hn : k < Fin.last (n + 2)) :
    Function.Bijective fun φ : (Δ[n + 2] : SSet.{0}) ⟶ nerve C ↦ Λ[n + 2, k].ι ≫ φ := by
  constructor
  · intro φ φ' h
    apply yonedaEquiv.injective
    apply (IsStrictSegal.segal (X := nerve C) (n + 2)).injective
    apply Path.ext'
    intro a
    have h1 := congrArg (fun ψ ↦ ψ.app (op ⦋1⦌) ⟨_, mkOfSucc_mem_innerHorn h0 hn a⟩) h
    have h2 : ∀ ψ : (Δ[n + 2] : SSet.{0}) ⟶ nerve C,
        ψ.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (SimplexCategory.mkOfSucc a)) =
          (nerve C).map (SimplexCategory.mkOfSucc a).op (yonedaEquiv ψ) := fun ψ ↦ by
      rw [← yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
    rw [spine_arrow, spine_arrow, ← h2, ← h2]
    exact h1
  · intro σ₀
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h0 hn σ₀
    exact ⟨σ, hσ.symm⟩

end Nerve

section Horn

/-- The identity of the inner horn `Λ[2, 1]` does not extend to the standard `2`-simplex: the
two composable edges of the horn have no composite in it. -/
theorem not_surjective_horn_two_one_comp :
    ¬ Function.Surjective fun φ : (Δ[2] : SSet.{0}) ⟶ Λ[2, 1] ↦ Λ[2, 1].ι ≫ φ := by
  intro hs
  obtain ⟨σ, hσ⟩ := hs (𝟙 _)
  obtain ⟨g, hg⟩ := stdSimplex.map_surjective (σ ≫ Λ[2, 1].ι)
  have hface (j : Fin 3) (hj : j ≠ 1) :
      stdSimplex.δ j = stdSimplex.δ j ≫ σ ≫ Λ[2, 1].ι := by
    have := congrArg (fun f ↦ horn.ι (n := 1) 1 j hj ≫ f ≫ Λ[2, 1].ι) hσ
    simpa only [Category.id_comp, Category.assoc, horn.ι_ι_assoc, horn.ι_ι] using this.symm
  have e (j : Fin 3) (hj : j ≠ 1) : SimplexCategory.δ j ≫ g = SimplexCategory.δ j :=
    stdSimplex.map_injective ((stdSimplex.map_comp _ _).trans
      ((congrArg (stdSimplex.δ j ≫ ·) hg).trans (hface j hj).symm))
  have g0 : g.toOrderHom 0 = 0 := congrArg (fun h ↦ h.toOrderHom 0) (e 2 (by decide))
  have g1 : g.toOrderHom 1 = 1 := congrArg (fun h ↦ h.toOrderHom 0) (e 0 (by decide))
  have g2 : g.toOrderHom 2 = 2 := congrArg (fun h ↦ h.toOrderHom 1) (e 0 (by decide))
  have hg' : g = 𝟙 _ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
    fin_cases i
    · exact g0
    · exact g1
    · exact g2))
  have hid : σ ≫ Λ[2, 1].ι = 𝟙 _ := by
    rw [← hg, hg']
    exact stdSimplex.map_id _
  let x : (Δ[2] : SSet.{0}) _⦋2⦌ := yonedaEquiv (𝟙 _)
  have hx : (σ ≫ Λ[2, 1].ι).app _ x = x := by rw [hid]; rfl
  have hm : x ∈ (horn.{0} 2 1).obj _ := hx ▸ (σ.app _ x).2
  obtain ⟨j, -, hj⟩ := (mem_horn_iff_notMem_range x 1).1 hm
  exact hj ⟨j, rfl⟩

end Horn

section Triangle

/-- The label of the edge from `a` to `b` of the standard `2`-simplex: `0` on the long edge
from `0` to `2` and `1` on all other edges. -/
def triangleLabel (a b : Fin 3) : ℕ := if a = 0 ∧ b = 2 then 0 else 1

theorem triangleLabel_self (a : Fin 3) : triangleLabel a a = 1 := by
  revert a; decide

theorem triangleLabel_mul : ∀ a b c : Fin 3, a ≤ b → b ≤ c → ¬ (a = 0 ∧ b = 1 ∧ c = 2) →
    triangleLabel a c = triangleLabel b c * triangleLabel a b := by
  decide

/-- The triangle in the nerve of the multiplicative monoid `ℕ` whose long edge is `0` and whose
two short edges are `1`, as a map from the boundary of the standard `2`-simplex. -/
def triangle : ((∂Δ[2] : SSet.{0}) : SSet.{0}) ⟶ nerve (SingleObj ℕ) where
  app p := TypeCat.ofHom fun x ↦
    ({ obj := fun _ ↦ SingleObj.star ℕ
       map := fun {i j} _ ↦
        triangleLabel (stdSimplex.asOrderHom x.1 i) (stdSimplex.asOrderHom x.1 j)
       map_id := fun i ↦ triangleLabel_self _
       map_comp := fun {i j k} f g ↦ by
        refine triangleLabel_mul _ _ _ ((stdSimplex.asOrderHom x.1).monotone (leOfHom f))
          ((stdSimplex.asOrderHom x.1).monotone (leOfHom g)) fun h ↦ x.2 fun y ↦ ?_
        fin_cases y
        · exact ⟨i, h.1⟩
        · exact ⟨j, h.2.1⟩
        · exact ⟨k, h.2.2⟩ } : ComposableArrows (SingleObj ℕ) p.unop.len)
  naturality p q f := by
    ext x
    rfl

/-- The triangle with long edge `0` and short edges `1` has no filler in the nerve of the
multiplicative monoid `ℕ`, as `1 * 1 ≠ 0`. -/
theorem not_surjective_boundary_two_comp_nerve :
    ¬ Function.Surjective
      fun φ : (Δ[2] : SSet.{0}) ⟶ nerve (SingleObj ℕ) ↦ (boundary.{0} 2).ι ≫ φ := by
  intro hs
  obtain ⟨σ, hσ⟩ := hs triangle
  let s : ComposableArrows (SingleObj ℕ) 2 := yonedaEquiv σ
  have key : ∀ (a b : Fin 3) (hab : a ≤ b),
      s.map (homOfLE hab) = triangleLabel a b := by
    intro a b hab
    have hmem : stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe a b hab) ∈
        (boundary.{0} 2).obj (op ⦋1⦌) := by
      rw [boundary_obj_eq_univ 1 2]
      trivial
    have h1 := congrArg (fun φ ↦ φ.app (op ⦋1⦌) ⟨_, hmem⟩) hσ
    have h2 : σ.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe a b hab)) =
        (nerve (SingleObj ℕ)).map (SimplexCategory.mkOfLe a b hab).op s := by
      rw [← yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
    exact congrArg (fun F : ComposableArrows (SingleObj ℕ) 1 ↦
      (F.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) : ℕ)) (h2.symm.trans h1)
  have hcomp : s.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide)) =
      s.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ≫
        s.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)) := by
    rw [← s.map_comp]
    rfl
  rw [key, key, key] at hcomp
  have h' : triangleLabel 0 2 = triangleLabel 1 2 * triangleLabel 0 1 := hcomp
  revert h'
  decide

end Triangle

section CoherentIso

/-- The two vertices of the coherent isomorphism are distinct. -/
theorem coherentIso_x₀_ne_x₁ : coherentIso.x₀.{0} ≠ coherentIso.x₁.{0} := by
  intro h
  have h1 : WalkingIso.equivBool.{0} WalkingIso.zero.{0} =
      WalkingIso.equivBool.{0} WalkingIso.one.{0} :=
    congrArg (fun v : ComposableArrows WalkingIso.{0} 0 ↦ WalkingIso.equivBool (v.obj 0)) h
  exact absurd h1 (by decide)

/-- The constant map at a vertex takes the value of that vertex on vertices. -/
theorem const_app_zero {X Y : SSet.{0}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
  exact congrFun (congrArg (fun f ↦ (ConcreteCategory.hom f : Y _⦋0⦌ → Y _⦋0⦌))
    (Y.map_id (op ⦋0⦌))) y

/-- Restriction to the source vertex is not injective on endomorphisms of the coherent
isomorphism: the identity and the constant map at the source vertex agree there. -/
theorem not_injective_coherentIso_vertex_comp :
    ¬ Function.Injective fun φ : coherentIso.{0} ⟶ coherentIso.{0} ↦
      yonedaEquiv.symm coherentIso.x₀ ≫ φ := by
  intro hi
  have h : 𝟙 coherentIso.{0} = SSet.const coherentIso.x₀ := hi (by
    change yonedaEquiv.symm coherentIso.x₀ ≫ 𝟙 _ = yonedaEquiv.symm coherentIso.x₀ ≫ SSet.const _
    rw [Category.comp_id, SSet.comp_const]
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact (const_app_zero (X := Δ[0]) _ (stdSimplex.objEquiv.symm (𝟙 _))).symm)
  have h1 := congrArg (fun φ ↦ φ.app (op ⦋0⦌) coherentIso.x₁) h
  exact coherentIso_x₀_ne_x₁ ((const_app_zero _ _).symm.trans h1.symm)

end CoherentIso

section Poset

variable {P : Type} [PartialOrder P]

/-- Each vertex of the coherent isomorphism is its source or its target. -/
theorem coherentIso_vertex (v : coherentIso.{0} _⦋0⦌) :
    v = coherentIso.x₀ ∨ v = coherentIso.x₁ := by
  rcases h : v.obj' 0 with ⟨⟨b⟩⟩
  cases b
  · exact Or.inl (ComposableArrows.ext₀ h)
  · exact Or.inr (ComposableArrows.ext₀ h)

/-- A map from the coherent isomorphism to the nerve of a partial order takes the same value on
the two vertices: their images are joined by an edge in each direction. -/
theorem app_x₁_eq_app_x₀ (φ : coherentIso.{0} ⟶ nerve P) :
    φ.app (op ⦋0⦌) coherentIso.x₁ = φ.app (op ⦋0⦌) coherentIso.x₀ := by
  have key : ∀ {a b : coherentIso.{0} _⦋0⦌} (e : Edge a b),
      (φ.app (op ⦋0⦌) a).obj 0 ≤ (φ.app (op ⦋0⦌) b).obj 0 := by
    intro a b e
    have h := leOfHom ((φ.app (op ⦋1⦌) e.edge).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
    have ha : (φ.app (op ⦋1⦌) e.edge).obj 0 = (φ.app (op ⦋0⦌) a).obj 0 :=
      (congrArg (fun F : ComposableArrows P 0 ↦ F.obj 0)
        (NatTrans.naturality_apply φ (SimplexCategory.δ (1 : Fin 2)).op e.edge)).symm.trans
        (congrArg (fun v ↦ (φ.app (op ⦋0⦌) v).obj 0) e.src_eq)
    have hb : (φ.app (op ⦋1⦌) e.edge).obj 1 = (φ.app (op ⦋0⦌) b).obj 0 :=
      (congrArg (fun F : ComposableArrows P 0 ↦ F.obj 0)
        (NatTrans.naturality_apply φ (SimplexCategory.δ (0 : Fin 2)).op e.edge)).symm.trans
        (congrArg (fun v ↦ (φ.app (op ⦋0⦌) v).obj 0) e.tgt_eq)
    rw [← ha, ← hb]
    exact h
  exact ComposableArrows.ext₀ (le_antisymm (key coherentIso.inv) (key coherentIso.hom))

/-- In the nerve of a partial order every vertex is the source vertex of exactly one map from
the coherent isomorphism, the constant map: a partial order has no isomorphisms but its
identities. -/
theorem bijective_coherentIso_vertex_comp_nerve (P : Type) [PartialOrder P] :
    Function.Bijective fun φ : coherentIso.{0} ⟶ nerve P ↦
      yonedaEquiv.symm coherentIso.x₀ ≫ φ := by
  constructor
  · intro φ φ' h
    have h0 : φ.app (op ⦋0⦌) coherentIso.x₀ = φ'.app (op ⦋0⦌) coherentIso.x₀ := by
      have := congrArg yonedaEquiv h
      rwa [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at this
    have hv : ∀ v : coherentIso.{0} _⦋0⦌, φ.app (op ⦋0⦌) v = φ'.app (op ⦋0⦌) v := by
      intro v
      rcases coherentIso_vertex v with rfl | rfl
      · exact h0
      · rw [app_x₁_eq_app_x₀, app_x₁_eq_app_x₀, h0]
    ext p σ i
    have h1 := hv (coherentIso.{0}.map (SimplexCategory.const ⦋0⦌ p.unop i).op σ)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at h1
    exact congrArg (fun F : ComposableArrows P 0 ↦ F.obj 0) h1
  · intro ψ
    refine ⟨SSet.const (yonedaEquiv ψ), ?_⟩
    apply yonedaEquiv.injective
    change yonedaEquiv (yonedaEquiv.symm coherentIso.x₀ ≫ SSet.const (yonedaEquiv ψ)) = _
    rw [SSet.comp_const]
    exact const_app_zero (X := Δ[0]) (Y := nerve P) (yonedaEquiv ψ)
      (stdSimplex.objEquiv.symm (𝟙 _))

end Poset

section StdSimplex

universe v u

variable {ℳ : Type u} [Category.{v} ℳ] (X : SimplicialObject ℳ) (n : ℕ)

/-- The weighted cone over a simplicial object `X` with weight the standard `n`-simplex whose
point is the object `X_n` of `n`-simplices. -/
def stdSimplexCone : WeightedCone (Δ[n] : SSet.{0}) X :=
  WeightedCone.mk (X.obj (op ⦋n⦌)) (fun _ x ↦ X.map (stdSimplex.objEquiv x).op)
    (fun j₁ j₂ x f ↦ by
      rw [← X.map_comp]
      rfl)

/-- The object `X_n` is the limit of `X` weighted by the standard `n`-simplex. -/
def isLimitStdSimplexCone : (stdSimplexCone X n).IsLimit where
  lift s := WeightedCone.π s (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
  fac s x := by
    have h := WeightedCone.w s (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) (stdSimplex.objEquiv x.snd).op
    have e : (Δ[n] : SSet.{0}).map (stdSimplex.objEquiv x.snd).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = x.snd := by
      rw [stdSimplex.map_apply, Equiv.apply_symm_apply]
      exact stdSimplex.objEquiv.injective
        ((Equiv.apply_symm_apply _ _).trans (Category.comp_id _))
    rw [e] at h
    exact h
  uniq s m hm := by
    have h := hm ⟨op ⦋n⦌, stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)⟩
    have e : (Cone.π (stdSimplexCone X n)).app
        ⟨op ⦋n⦌, stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)⟩ = 𝟙 _ :=
      X.map_id _
    rw [e] at h
    exact (Category.comp_id m).symm.trans h

/-- The limit of `X` weighted by the standard `n`-simplex is `X_n`. -/
theorem hasWeightedLimit_stdSimplex : HasWeightedLimit (Δ[n] : SSet.{0}) X :=
  (isLimitStdSimplexCone X n).hasWeightedLimit

/-- The comparison of a chosen limit of `X` weighted by the standard `n`-simplex with `X_n`. -/
noncomputable def weightedLimStdSimplexIso [HasWeightedLimit (Δ[n] : SSet.{0}) X] :
    (Δ[n] : SSet.{0}).weightedLimObjObj X ≅ X.obj (op ⦋n⦌) :=
  IsLimit.conePointUniqueUpToIso ((Δ[n] : SSet.{0}).isLimitWeightedLimCone X)
    (isLimitStdSimplexCone X n)

variable {n} in
/-- The map `X_n ⟶ {A, X}` induced by a map of weights `i : A ⟶ Δ[n]`: its component at a
simplex `a` of `A` is the simplicial operator of `X` given by the simplex `i a` of `Δ[n]`. -/
noncomputable def stdSimplexRestriction {A : SSet.{0}} (i : A ⟶ Δ[n]) [HasWeightedLimit A X] :
    X.obj (op ⦋n⦌) ⟶ A.weightedLimObjObj X :=
  (A.isLimitWeightedLimCone X).lift (fun j a ↦ X.map (stdSimplex.objEquiv (i.app j a)).op)
    (fun j₁ j₂ a f ↦ by
      rw [← X.map_comp, NatTrans.naturality_apply, stdSimplex.map_apply]
      exact congrArg X.map (congrArg Quiver.Hom.op (Equiv.apply_symm_apply _ _).symm))

variable {n} in
/-- Under the comparison of `{Δ[n], X}` with `X_n`, the map of weighted limits induced by a map
of weights `i : A ⟶ Δ[n]` is the map `X_n ⟶ {A, X}` given by the simplicial operators of `X`. -/
theorem weightedLimStdSimplexIso_hom_comp_stdSimplexRestriction {A : SSet.{0}} (i : A ⟶ Δ[n])
    [HasWeightedLimit A X] [HasWeightedLimit (Δ[n] : SSet.{0}) X] :
    (weightedLimStdSimplexIso X n).hom ≫ stdSimplexRestriction X i =
      Functor.weightedLimFlipObjMap i X := by
  apply Functor.weightedLimObjObj.hom_ext
  intro j a
  have h1 : stdSimplexRestriction X i ≫ A.weightedLimObjObjπ X a =
      X.map (stdSimplex.objEquiv (i.app j a)).op :=
    Functor.isLimitWeightedLimCone_fac A X _ _ a
  rw [Category.assoc, h1, Functor.weightedLimObjObjMap_π]
  exact IsLimit.conePointUniqueUpToIso_hom_comp ((Δ[n] : SSet.{0}).isLimitWeightedLimCone X)
    (isLimitStdSimplexCone X n) ⟨j, i.app j a⟩

variable {n} in
/-- A class of maps closed under isomorphisms contains the map of weighted limits induced by a
map of weights `i : A ⟶ Δ[n]` exactly when it contains the map `X_n ⟶ {A, X}` given by the
simplicial operators of `X`. -/
theorem weightedLimFlipObjMap_stdSimplex_iff (T : MorphismProperty ℳ) [T.RespectsIso]
    {A : SSet.{0}} (i : A ⟶ Δ[n]) [HasWeightedLimit A X]
    [HasWeightedLimit (Δ[n] : SSet.{0}) X] :
    T (Functor.weightedLimFlipObjMap i X) ↔ T (stdSimplexRestriction X i) := by
  rw [← weightedLimStdSimplexIso_hom_comp_stdSimplexRestriction, T.cancel_left_of_respectsIso]

end StdSimplex

section StdSimplexVertex

universe v u

variable {ℳ : Type u} [Category.{v} ℳ] (X : SimplicialObject ℳ) {n : ℕ}

/-- Under the comparison of `{Δ[n], X}` with `X_n`, the map of weighted limits induced by the
map `Δ[n] ⟶ A` classifying an `n`-simplex `x` of the weight `A` is the projection of `{A, X}`
at `x`. -/
theorem weightedLimFlipObjMap_yonedaEquiv_symm_comp {A : SSet.{0}} (x : A _⦋n⦌)
    [HasWeightedLimit A X] [HasWeightedLimit (Δ[n] : SSet.{0}) X] :
    Functor.weightedLimFlipObjMap (yonedaEquiv.symm x) X ≫ (weightedLimStdSimplexIso X n).hom =
      A.weightedLimObjObjπ X x := by
  have h1 : (weightedLimStdSimplexIso X n).hom =
      (Δ[n] : SSet.{0}).weightedLimObjObjπ X (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) := by
    have h := IsLimit.conePointUniqueUpToIso_hom_comp
      ((Δ[n] : SSet.{0}).isLimitWeightedLimCone X) (isLimitStdSimplexCone X n)
      ⟨op ⦋n⦌, stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)⟩
    have e : (Cone.π (stdSimplexCone X n)).app
        ⟨op ⦋n⦌, stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)⟩ = 𝟙 _ :=
      X.map_id _
    rw [e] at h
    exact (Category.comp_id _).symm.trans h
  rw [h1, Functor.weightedLimObjObjMap_π]
  exact congrArg (fun y : A _⦋n⦌ ↦ A.weightedLimObjObjπ X y) (yonedaEquiv.apply_symm_apply x)

/-- A class of maps closed under isomorphisms contains the map of weighted limits induced by
the map `Δ[n] ⟶ A` classifying an `n`-simplex `x` of `A` exactly when it contains the
projection `{A, X} ⟶ X_n` at `x`. -/
theorem weightedLimFlipObjMap_yonedaEquiv_symm_iff (T : MorphismProperty ℳ) [T.RespectsIso]
    {A : SSet.{0}} (x : A _⦋n⦌) [HasWeightedLimit A X]
    [HasWeightedLimit (Δ[n] : SSet.{0}) X] :
    T (Functor.weightedLimFlipObjMap (yonedaEquiv.symm x) X) ↔ T (A.weightedLimObjObjπ X x) := by
  rw [← weightedLimFlipObjMap_yonedaEquiv_symm_comp, T.cancel_right_of_respectsIso]

end StdSimplexVertex

end DiscreteBisimplicial

end SSet
