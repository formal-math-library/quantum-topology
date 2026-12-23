/-
Chains of maps of algebras in pullbacks of the truth values.
-/
import Canon.Lemmas.InfinityCat.NerveAssociated
import Canon.Lemmas.InfinityCat.TruthValuesRestriction

/-!
# Chains of maps of algebras over `Δⁿ_{/I}` in the truth values

In a pullback of the symmetric monoidal infinity-category of truth values along the nerve of the
cut functor, the algebras over `Δⁿ_{/I}` are the monotone predicates on boxes, and the chains of
`m` maps of algebras are the chains `P 0 ≤ … ≤ P m` of such predicates: the maps from the
product of the nerve of the opposite of `Δⁿ_{/I}` and the `m`-simplex that lie over the
projection to the base and are algebras over every vertex of the simplex.  A map over one
vertex of the base sends the two ends of an edge with an edge back to the same vertex.

## Main definitions and results

* `InfinityCat.nerveChain`: the map from the product of a nerve and a simplex given by a
  functor on the product category.
* `InfinityCat.PropFam.app_eq_of_comp_eq_const`: the fibres of a pullback of the truth values
  are partial orders.
* `InfinityCat.PropFam.boxAlg_injective`: a predicate on boxes is determined by its algebra.
* `InfinityCat.PropFam.chainMap`: the map of a chain of monotone predicates on boxes, with
  `InfinityCat.PropFam.chainMap_comp` and `InfinityCat.PropFam.lift_const_comp_chainMap`.
* `InfinityCat.PropFam.exists_eq_chainMap`: every chain of maps of algebras is the map of a
  chain of predicates.
* `InfinityCat.PropFam.tensorHom_comp_chainMap`: the restriction of the map of a chain along a
  morphism of `Δⁿ` and a map of simplices.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-! ### Maps from the product of a nerve and a simplex -/

section NerveChain

variable {J D : Type u} [Category.{v} J] [Category.{v} D] {m : ℕ}

/-- The map `nerve J ⊗ Δ[m] ⟶ nerve D` determined by a functor `X : Fin (m + 1) × J ⥤ D`.  A
`k`-simplex of the source is a chain `σ : Fin (k + 1) ⥤ J` together with a monotone map
`t : Fin (k + 1) → Fin (m + 1)`; it is sent to the chain `i ↦ X (t i, σ i)`. -/
def nerveChain (X : Fin (m + 1) × J ⥤ D) : nerve J ⊗ (Δ[m] : SSet.{max u v}) ⟶ nerve D where
  app k := ↾fun σt ↦
    ((SimplexCategory.toCat.map (stdSimplex.objEquiv σt.2)).toFunctor.prod' σt.1) ⋙ X
  naturality k l φ := by
    refine ConcreteCategory.hom_ext _ _ fun σt ↦ ?_
    rfl

/-- The map of a functor that does not depend on the first variable is the projection to the
nerve followed by the nerve of the functor. -/
theorem nerveChain_snd_comp (G : J ⥤ D) :
    nerveChain (m := m) (CategoryTheory.Prod.snd (Fin (m + 1)) J ⋙ G) =
      fst (nerve J) (Δ[m] : SSet.{max u v}) ≫ nerveMap G :=
  rfl

/-- Over the vertex `r` of `Δ[m]`, the map of a functor `X` is the nerve of `X (r, -)`. -/
theorem lift_const_comp_nerveChain (X : Fin (m + 1) × J ⥤ D) (r : Fin (m + 1)) :
    lift (𝟙 (nerve J)) (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫ nerveChain X =
      nerveMap (CategoryTheory.Prod.sectR r J ⋙ X) := by
  ext k σ
  have key : ∀ {A : Type} [Category.{0} A] (t : A ⥤ Fin (m + 1)) (_ : ∀ a, t.obj a = r)
      (σ : A ⥤ J), t.prod' σ ⋙ X = σ ⋙ CategoryTheory.Prod.sectR r J ⋙ X := by
    intro A _ t ht σ
    obtain rfl : t = (Functor.const A).obj r :=
      CategoryTheory.Functor.ext ht (fun _ _ _ ↦ Subsingleton.elim _ _)
    rfl
  exact key _ (fun _ ↦ rfl) σ

end NerveChain

namespace PropFam

/-! ### Edges over an identity -/

section Vertical

variable {B : Type u} [Category.{0} B] {Φ : B ⥤ FinPtd.{u}} {C : SSet.{u}}
  {t : C ⟶ nerve PropFam.{u}} {r : C ⟶ nerve B} (sq : IsPullback t r proj.{u} (baseMap Φ))

/-- An edge of `C` over the identity of `b`, from the vertex of a family `q` to the vertex of
a family `q'`, exhibits each member of `q` as implying the corresponding member of `q'`. -/
theorem imp_of_edge_over_id (E : C _⦋1⦌) {b : B}
    (hE : r.app _ E = ComposableArrows.mk₁ (𝟙 b)) {q q' : Fin (Φ.obj b).card → Prop}
    (h1 : C.δ 1 E = pullVertex sq b q) (h0 : C.δ 0 E = pullVertex sq b q')
    (a : Fin (Φ.obj b).card) : q a → q' a := by
  obtain ⟨b₁, b₁', f, q₁, q₁', h, rfl⟩ := exists_eq_pullEdge sq E
  rw [snd_pullEdge] at hE
  obtain ⟨e₁, e₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 hE
  subst e₁ e₂
  simp only [eqToHom_refl, Category.comp_id] at hf
  subst hf
  rw [δ_one_pullEdge] at h1
  rw [δ_zero_pullEdge] at h0
  obtain rfl := pullVertex_injective sq _ h1
  obtain rfl := pullVertex_injective sq _ h0
  exact h a a (by rw [Φ.map_id]; rfl)

include sq in
/-- A map to `C` over one vertex of the base sends the two ends of an edge that has an edge
back to the same vertex: the fibres of `C` are partial orders. -/
theorem app_eq_of_comp_eq_const {Z : SSet.{u}} (F : Z ⟶ C) (b : (nerve B) _⦋0⦌)
    (hF : F ≫ r = SSet.const b) {x y : Z _⦋0⦌} (e : Edge x y) (e' : Edge y x) :
    F.app _ x = F.app _ y := by
  obtain ⟨b₀, rfl⟩ := nerveEquiv.symm.surjective b
  have hv : ∀ z : Z _⦋0⦌, ∃ q : Fin (Φ.obj b₀).card → Prop, F.app _ z = pullVertex sq b₀ q := by
    intro z
    obtain ⟨b', q, hq⟩ := exists_eq_pullVertex sq (F.app _ z)
    have h : r.app _ (F.app _ z) = nerveEquiv.symm b₀ :=
      (congrArg (fun φ : Z ⟶ nerve B => φ.app _ z) hF).trans (const_app_vertex _ z)
    rw [hq, snd_pullVertex] at h
    obtain rfl : b' = b₀ := congrArg (fun s : ComposableArrows B 0 => s.obj 0) h
    exact ⟨q, hq⟩
  have hedge : ∀ {x y : Z _⦋0⦌} (e : Edge x y) {q q' : Fin (Φ.obj b₀).card → Prop},
      F.app _ x = pullVertex sq b₀ q → F.app _ y = pullVertex sq b₀ q' → ∀ a, q a → q' a := by
    intro x y e q q' hx hy a
    refine imp_of_edge_over_id sq (F.app _ e.edge) ?_ ?_ ?_ a
    · exact (congrArg (fun φ : Z ⟶ nerve B => φ.app _ e.edge) hF).trans
        (const_app_one_eq_mk₁_id b₀ e.edge)
    · rw [← δ_naturality_apply, e.src_eq]
      exact hx
    · rw [← δ_naturality_apply, e.tgt_eq]
      exact hy
  obtain ⟨q, hq⟩ := hv x
  obtain ⟨q', hq'⟩ := hv y
  have : q = q' := funext fun a => propext ⟨hedge e hq hq' a, hedge e' hq' hq a⟩
  rw [hq, hq', this]

end Vertical

/-! ### Chains of predicates on boxes -/

section Chain

variable {n : ℕ} {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  (sq : IsPullback t p proj.{u} (NDelta.cut.{u} n)) (I : Fin n → SimplexCategory) {m : ℕ}

/-- Different monotone predicates on boxes have different algebras. -/
theorem boxAlg_injective {P P' : (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop}
    {hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → P ξ → P ξ'}
    {hmono' : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → P' ξ → P' ξ'}
    (h : boxAlg sq I P hmono = boxAlg sq I P' hmono') : P = P' := by
  funext ξ
  have h1 := congrArg (fun A : NDelta.over.{u} I ⟶ C =>
    A.app (op ⦋0⦌) (ComposableArrows.mk₀ (op (Over.mk ξ)))) h
  have h2 := pullVertex_injective (Φ := DeltaN.cut n) sq _
    ((pullMap_app_mk₀ (Φ := DeltaN.cut n) sq _ _ _ _).symm.trans
      (h1.trans (pullMap_app_mk₀ (Φ := DeltaN.cut n) sq _ _ _ _)))
  have h₀ : 0 < DeltaN.numCells (DeltaN.corolla.{u} n).shape := by
    rw [DeltaN.numCells_corolla.{u} n]
    exact Nat.one_pos
  exact propext ((boxFam_mk_iff ξ ⟨0, h₀⟩).symm.trans
    ((iff_of_eq (congrFun h2 ⟨0, h₀⟩)).trans (boxFam_mk_iff ξ ⟨0, h₀⟩)))

variable (P : Fin (m + 1) → (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop)
  (hmono : ∀ r ξ ξ', DeltaN.BoxLE ξ ξ' → P r ξ → P r ξ')
  (hle : ∀ r r', r ≤ r' → ∀ ξ, P r ξ → P r' ξ)

/-- The functor from the product of `Fin (m + 1)` and the opposite of `Δⁿ_{/I}` to the pairs of
an object of `Δⁿ` and a family of propositions given by a chain `P 0 ≤ … ≤ P m` of monotone
predicates on boxes: it sends `(r, x)` to the family of the values of `P r` at the cells of
`x`. -/
def chainPair : Fin (m + 1) × (Over (DeltaN.of.{u} I))ᵒᵖ ⥤ Pair (DeltaN.cut.{u} n) where
  obj rx := ⟨(Over.forget (DeltaN.of.{u} I)).op.obj rx.2, boxFam I (P rx.1) rx.2⟩
  map {rx _} f := ⟨(Over.forget (DeltaN.of.{u} I)).op.map f.2, fun a a' h ha =>
    hle _ _ (leOfHom f.1) _ (boxFam_mono (hmono rx.1) f.2 a a' h ha)⟩
  map_id _ := Subtype.ext ((Over.forget (DeltaN.of.{u} I)).op.map_id _)
  map_comp _ _ := Subtype.ext ((Over.forget (DeltaN.of.{u} I)).op.map_comp _ _)

/-- The map from the product of the nerve of the opposite of `Δⁿ_{/I}` and the `m`-simplex to a
pullback of the truth values along the nerve of the cut functor given by a chain
`P 0 ≤ … ≤ P m` of monotone predicates on boxes: a chain of `m` maps of algebras over
`Δⁿ_{/I}`. -/
noncomputable def chainMap : NDelta.over.{u} I ⊗ (Δ[m] : SSet.{u}) ⟶ C :=
  nerveChain (chainPair I P hmono hle) ≫ pairMap (Φ := DeltaN.cut n) sq

/-- The map of a chain of predicates lies over the projection that forgets the morphism to
`I`. -/
theorem chainMap_comp :
    chainMap sq I P hmono hle ≫ p = fst _ _ ≫ NDelta.overProj I :=
  (Category.assoc _ _ _).trans ((congrArg (nerveChain (chainPair I P hmono hle) ≫ ·)
    (pairMap_comp_snd (Φ := DeltaN.cut n) sq)).trans
    (nerveChain_snd_comp (m := m) (Over.forget (DeltaN.of.{u} I)).op))

/-- Over the vertex `r` of the `m`-simplex, the map of a chain of predicates is the algebra of
the predicate `P r`. -/
theorem lift_const_comp_chainMap (r : Fin (m + 1)) :
    CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫
        chainMap sq I P hmono hle = boxAlg sq I (P r) (hmono r) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pairMap (Φ := DeltaN.cut n) sq)
    (lift_const_comp_nerveChain (chainPair I P hmono hle) r)).trans
    (nerveMap_lift_comp_pairMap (Φ := DeltaN.cut n) sq (Over.forget (DeltaN.of.{u} I)).op
      (boxFam I (P r)) fun f a a' h => boxFam_mono (hmono r) f a a' h))

/-- Every map from the product of the nerve of the opposite of `Δⁿ_{/I}` and the `m`-simplex
to a pullback of the truth values along the nerve of the cut functor that lies over the
projection forgetting the morphism to `I`, and that is an algebra over every vertex of the
`m`-simplex, is the map of a chain `P 0 ≤ … ≤ P m` of monotone predicates on boxes. -/
theorem exists_eq_chainMap (G : NDelta.over.{u} I ⊗ (Δ[m] : SSet.{u}) ⟶ C)
    (hG : G ≫ p = fst _ _ ≫ NDelta.overProj I)
    (halg : ∀ r : Fin (m + 1), IsDeltaAlg (NDelta.overProj I) p
      (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫ G)) :
    ∃ (P : Fin (m + 1) → (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop)
      (hmono : ∀ r ξ ξ', DeltaN.BoxLE ξ ξ' → P r ξ → P r ξ')
      (hle : ∀ r r', r ≤ r' → ∀ ξ, P r ξ → P r' ξ), G = chainMap sq I P hmono hle := by
  choose P hmono hP using fun r => exists_eq_boxAlg sq _ (halg r)
  have h₀ : 0 < DeltaN.numCells (DeltaN.corolla.{u} n).shape := by
    rw [DeltaN.numCells_corolla.{u} n]
    exact Nat.one_pos
  have hle : ∀ r r', r ≤ r' → ∀ ξ, P r ξ → P r' ξ := by
    intro r r' hrr' ξ hξ
    let x : (NDelta.over.{u} I) _⦋0⦌ := ComposableArrows.mk₀ (op (Over.mk ξ))
    let φ : (Δ[1] : SSet.{u}) ⟶ Δ[m] := stdSimplex.map (SimplexCategory.mkOfLe r r' hrr')
    let H : NDelta.over.{u} I ⊗ (Δ[1] : SSet.{u}) ⟶ C := (NDelta.over.{u} I ◁ φ) ≫ G
    have hι : ∀ (i : Fin 2) (s : Fin (m + 1)),
        φ.app _ (stdSimplex.obj₀Equiv.symm i) = stdSimplex.obj₀Equiv.symm s →
        CartesianMonoidalCategory.lift (𝟙 (NDelta.over.{u} I))
            (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H =
          boxAlg sq I (P s) (hmono s) := by
      intro i s hs
      refine Eq.trans ?_ (hP s)
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ G) ?_)
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, whiskerLeft_snd, lift_snd, lift_snd_assoc]
        rw [const_comp, hs]
    have hv : ∀ (i : Fin 2) (s : Fin (m + 1)),
        φ.app _ (stdSimplex.obj₀Equiv.symm i) = stdSimplex.obj₀Equiv.symm s →
        (CartesianMonoidalCategory.lift (𝟙 (NDelta.over.{u} I))
            (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H).app _ x =
          pullVertex (Φ := DeltaN.cut n) sq (op (DeltaN.corolla n))
            (boxFam I (P s) (op (Over.mk ξ))) := fun i s hs =>
      (congrArg (fun A : NDelta.over.{u} I ⟶ C => A.app (op ⦋0⦌) x) (hι i s hs)).trans
        (pullMap_app_mk₀ (Φ := DeltaN.cut n) sq _ _ _ _)
    have hE : p.app _ (yonedaEquiv (CartesianMonoidalCategory.lift (const x) (𝟙 Δ[1]) ≫ H)) =
        ComposableArrows.mk₁ (𝟙 (op (DeltaN.corolla.{u} n))) := by
      have hc : CartesianMonoidalCategory.lift (const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H ≫ p =
          const (nerveEquiv.symm (op (DeltaN.corolla.{u} n))) := by
        have e1 : H ≫ p = fst _ _ ≫ NDelta.overProj I := by
          rw [Category.assoc, hG, whiskerLeft_fst_assoc]
        rw [e1, lift_fst_assoc, const_comp]
        rfl
      exact (congrArg (fun ψ : (Δ[1] : SSet.{u}) ⟶ NDelta.{u} n =>
        ψ.app _ (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) hc).trans
        (const_app_one_eq_mk₁_id _ _)
    have key := imp_of_edge_over_id (Φ := DeltaN.cut n) sq _ hE
      ((δ_one_component H x).trans (hv 0 r rfl)) ((δ_zero_component H x).trans (hv 1 r' rfl))
      ⟨0, h₀⟩
    exact (boxFam_mk_iff ξ ⟨0, h₀⟩).1 (key ((boxFam_mk_iff ξ ⟨0, h₀⟩).2 hξ))
  refine ⟨P, hmono, hle, pull_hom_ext (Φ := DeltaN.cut n) sq
    (hG.trans (chainMap_comp sq I P hmono hle).symm) ?_⟩
  rintro ⟨x, v⟩
  obtain ⟨r, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  have e : ((x, stdSimplex.obj₀Equiv.symm r) : (NDelta.over.{u} I ⊗ (Δ[m] : SSet.{u})) _⦋0⦌) =
      (CartesianMonoidalCategory.lift (𝟙 (NDelta.over.{u} I))
        (SSet.const (stdSimplex.obj₀Equiv.symm r))).app _ x :=
    Prod.ext rfl (const_app_vertex _ x).symm
  rw [e]
  exact congrArg (fun A : NDelta.over.{u} I ⟶ C => A.app (op ⦋0⦌) x)
    ((hP r).trans (lift_const_comp_chainMap sq I P hmono hle r).symm)

end Chain

/-! ### Restriction of chains -/

section ChainNat

variable {n : ℕ} {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  (sq : IsPullback t p proj.{u} (NDelta.cut.{u} n))

include sq in
/-- Two maps from the product of a simplicial set and the `m`-simplex to a pullback of the
truth values that lie over the same map to the base and agree over every vertex of the
`m`-simplex are equal. -/
theorem hom_ext_of_lift_const {X : SSet.{u}} {m : ℕ} {G G' : X ⊗ (Δ[m] : SSet.{u}) ⟶ C}
    (h : G ≫ p = G' ≫ p)
    (hr : ∀ r : Fin (m + 1),
      CartesianMonoidalCategory.lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫ G =
        CartesianMonoidalCategory.lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫ G') :
    G = G' := by
  refine pull_hom_ext (Φ := DeltaN.cut n) sq h ?_
  rintro ⟨x, v⟩
  obtain ⟨r, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  have e : ((x, stdSimplex.obj₀Equiv.symm r) : (X ⊗ (Δ[m] : SSet.{u})) _⦋0⦌) =
      (CartesianMonoidalCategory.lift (𝟙 X)
        (SSet.const (stdSimplex.obj₀Equiv.symm r))).app _ x :=
    Prod.ext rfl (const_app_vertex _ x).symm
  rw [e]
  exact congrArg (fun A : X ⟶ C => A.app (op ⦋0⦌) x) (hr r)

/-- The map of a chain of predicates on the boxes of `I'`, restricted along a morphism `g`
from `I` to `I'` and along a map `φ` of simplices, is the map of the chain of predicates on
the boxes of `I` that takes the value of the `φ r`-th predicate at the image of a box under
`g`. -/
theorem tensorHom_comp_chainMap {I I' : Fin n → SimplexCategory}
    (g : DeltaN.of.{u} I ⟶ DeltaN.of I') {m m' : ℕ} (φ : ⦋m⦌ ⟶ ⦋m'⦌)
    (P : Fin (m' + 1) → (DeltaN.corolla.{u} n ⟶ DeltaN.of I') → Prop)
    (hmono : ∀ r ξ ξ', DeltaN.BoxLE ξ ξ' → P r ξ → P r ξ')
    (hle : ∀ r r', r ≤ r' → ∀ ξ, P r ξ → P r' ξ) :
    (nerveMap (Over.map g).op ⊗ₘ stdSimplex.{u}.map φ) ≫ chainMap sq I' P hmono hle =
      chainMap sq I (fun r ξ => P (φ.toOrderHom r) (ξ ≫ g))
        (fun _ _ _ h => hmono _ _ _ (DeltaN.boxLE_comp h g))
        (fun _ _ h _ => hle _ _ (φ.toOrderHom.monotone h) _) := by
  refine hom_ext_of_lift_const sq ?_ fun r => ?_
  · have h0 : nerveMap (Over.map g).op ≫ NDelta.overProj.{u} I' = NDelta.overProj.{u} I := rfl
    rw [Category.assoc, chainMap_comp, chainMap_comp, tensorHom_fst_assoc, h0]
  · have e : CartesianMonoidalCategory.lift (𝟙 (NDelta.over.{u} I))
        (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫
          (nerveMap (Over.map g).op ⊗ₘ stdSimplex.{u}.map φ) =
        nerveMap (Over.map g).op ≫ CartesianMonoidalCategory.lift (𝟙 (NDelta.over.{u} I'))
          (SSet.const (stdSimplex.obj₀Equiv.symm (φ.toOrderHom r))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, tensorHom_snd, lift_snd, lift_snd_assoc]
        rw [const_comp, comp_const]
        rfl
    rw [← Category.assoc, e, Category.assoc, lift_const_comp_chainMap, lift_const_comp_chainMap]
    exact nerveMap_over_map_comp_boxAlg sq g _ _

/-- The map of a chain of predicates, restricted along a map `φ` of simplices, is the map of
the chain whose `r`-th predicate is the `φ r`-th predicate. -/
theorem whiskerLeft_comp_chainMap (I : Fin n → SimplexCategory) {m m' : ℕ} (φ : ⦋m⦌ ⟶ ⦋m'⦌)
    (P : Fin (m' + 1) → (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop)
    (hmono : ∀ r ξ ξ', DeltaN.BoxLE ξ ξ' → P r ξ → P r ξ')
    (hle : ∀ r r', r ≤ r' → ∀ ξ, P r ξ → P r' ξ) :
    (NDelta.over.{u} I ◁ stdSimplex.{u}.map φ) ≫ chainMap sq I P hmono hle =
      chainMap sq I (fun r => P (φ.toOrderHom r)) (fun _ => hmono _)
        (fun _ _ h => hle _ _ (φ.toOrderHom.monotone h)) := by
  refine hom_ext_of_lift_const sq ?_ fun r => ?_
  · rw [Category.assoc, chainMap_comp, chainMap_comp, whiskerLeft_fst_assoc]
  · have e : CartesianMonoidalCategory.lift (𝟙 (NDelta.over.{u} I))
        (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫
          (NDelta.over.{u} I ◁ stdSimplex.{u}.map φ) =
        CartesianMonoidalCategory.lift (𝟙 (NDelta.over.{u} I))
          (SSet.const (stdSimplex.obj₀Equiv.symm (φ.toOrderHom r))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, whiskerLeft_snd, lift_snd, lift_snd_assoc]
        rw [const_comp]
        rfl
    rw [← Category.assoc, e, lift_const_comp_chainMap, lift_const_comp_chainMap]

/-- The map of a chain of predicates on the boxes of `I'`, restricted along a morphism `g` from
`I` to `I'`, is the map of the chain of predicates on the boxes of `I` that take the values at
the images of the boxes under `g`. -/
theorem whiskerRight_comp_chainMap {I I' : Fin n → SimplexCategory}
    (g : DeltaN.of.{u} I ⟶ DeltaN.of I') {m : ℕ}
    (P : Fin (m + 1) → (DeltaN.corolla.{u} n ⟶ DeltaN.of I') → Prop)
    (hmono : ∀ r ξ ξ', DeltaN.BoxLE ξ ξ' → P r ξ → P r ξ')
    (hle : ∀ r r', r ≤ r' → ∀ ξ, P r ξ → P r' ξ) :
    (nerveMap (Over.map g).op ▷ (Δ[m] : SSet.{u})) ≫ chainMap sq I' P hmono hle =
      chainMap sq I (fun r ξ => P r (ξ ≫ g))
        (fun _ _ _ h => hmono _ _ _ (DeltaN.boxLE_comp h g)) (fun _ _ h _ => hle _ _ h _) := by
  refine hom_ext_of_lift_const sq ?_ fun r => ?_
  · have h0 : nerveMap (Over.map g).op ≫ NDelta.overProj.{u} I' = NDelta.overProj.{u} I := rfl
    rw [Category.assoc, chainMap_comp, chainMap_comp, whiskerRight_fst_assoc, h0]
  · have e : CartesianMonoidalCategory.lift (𝟙 (NDelta.over.{u} I))
        (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫
          (nerveMap (Over.map g).op ▷ (Δ[m] : SSet.{u})) =
        nerveMap (Over.map g).op ≫ CartesianMonoidalCategory.lift (𝟙 (NDelta.over.{u} I'))
          (SSet.const (stdSimplex.obj₀Equiv.symm r)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, whiskerRight_snd, lift_snd]
        rw [comp_const]
    rw [← Category.assoc, e, Category.assoc, lift_const_comp_chainMap, lift_const_comp_chainMap]
    exact nerveMap_over_map_comp_boxAlg sq g _ _

end ChainNat

end PropFam

end InfinityCat
