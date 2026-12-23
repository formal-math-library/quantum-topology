import Canon.InfinityCat.CardinalFiltered
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Cones in the nerve of a preorder

A diagram `p : K ⟶ N(P)` in the nerve of a preorder `P` extends over the cone `K^▷` as soon as
the images of the vertices of `K` have an upper bound `a` in `P`: the extension sends the cone
point to `a`.

## Main results

* `InfinityCat.coneExtension`: the extension of `p` over the cone with value `a` at the cone
  point.
* `InfinityCat.ι_coneExtension`: it restricts to `p` on `K`.
* `InfinityCat.exists_extension_iff_exists_cone`: a diagram in a simplicial set `C` extends over
  the cone exactly when it has a cone in `C`, a vertex with a natural family of simplices of
  `C` over the simplices of the diagram that end at it.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace InfinityCat

open ConeSimplex

variable {P : Type u} [Preorder P] {K : SSet.{u}}

/-- If `a` bounds the images of the vertices of `K`, it bounds every vertex of the image of
every simplex of `K`. -/
theorem app_obj_le (p : K ⟶ nerve P) {a : P} (ha : ∀ v : K _⦋0⦌, (p.app _ v).obj 0 ≤ a)
    {X : SimplexCategory} (τ : K.obj (op X)) (k : Fin (X.len + 1)) :
    (p.app (op X) τ).obj k ≤ a := by
  have h := ha (K.map (SimplexCategory.const ⦋0⦌ X k).op τ)
  rwa [show p.app _ (K.map (SimplexCategory.const ⦋0⦌ X k).op τ) =
    (nerve P).map (SimplexCategory.const ⦋0⦌ X k).op (p.app _ τ) from
      congrArg (fun φ => φ τ) (p.naturality (SimplexCategory.const ⦋0⦌ X k).op)] at h

/-- The vertices of the image of a simplex of the cone under the extension of `p` with value `a`
at the cone point: the vertices in `K` go where `p` sends them, the others to `a`. -/
def coneChain (p : K ⟶ nerve P) (a : P) {X : SimplexCategory} :
    ConeSimplex K X → Fin (X.len + 1) → P
  | none, _ => a
  | some s, k => if k ≤ s.1.1 then (p.app (op X) s.1.2).obj k else a

/-- If `a` bounds the images of the vertices of `K`, then the function `coneChain p a s` is monotone
for every simplex `s` of the cone. -/
theorem monotone_coneChain (p : K ⟶ nerve P) {a : P}
    (ha : ∀ v : K _⦋0⦌, (p.app _ v).obj 0 ≤ a) {X : SimplexCategory} (s : ConeSimplex K X) :
    Monotone (coneChain p a s) := by
  rcases s with _ | s
  · exact monotone_const
  · intro k l hkl
    change (if k ≤ s.1.1 then (p.app (op X) s.1.2).obj k else a) ≤
      if l ≤ s.1.1 then (p.app (op X) s.1.2).obj l else a
    by_cases hl : l ≤ s.1.1
    · rw [if_pos hl, if_pos (hkl.trans hl)]
      exact (p.app (op X) s.1.2).monotone hkl
    · rw [if_neg hl]
      by_cases hk : k ≤ s.1.1
      · rw [if_pos hk]
        exact app_obj_le p ha _ _
      · rw [if_neg hk]

/-- The function `coneChain p a` is compatible with the action of a map of simplices `θ` on the
simplices of the cone: `coneChain p a (ConeSimplex.map K θ s)` is `coneChain p a s` composed with
`θ`. -/
theorem coneChain_map (p : K ⟶ nerve P) (a : P) {X Y : SimplexCategory} (θ : Y ⟶ X)
    (s : ConeSimplex K X) (b : Fin (Y.len + 1)) :
    coneChain p a (ConeSimplex.map K θ s) b = coneChain p a s (θ.toOrderHom b) := by
  rcases s with _ | s
  · rfl
  · by_cases h0 : θ.toOrderHom 0 ≤ s.1.1
    · rw [ConeSimplex.map_some_of_le K θ s h0]
      change (if b ≤ cut θ s.1.1 then
        (p.app (op Y) (K.map (clamp (cut θ s.1.1) ≫ θ).op s.1.2)).obj b else a) =
          if θ.toOrderHom b ≤ s.1.1 then (p.app (op X) s.1.2).obj (θ.toOrderHom b) else a
      by_cases hb : b ≤ cut θ s.1.1
      · rw [if_pos hb, if_pos ((le_cut_iff h0).1 hb),
          show p.app (op Y) (K.map (clamp (cut θ s.1.1) ≫ θ).op s.1.2) =
            (nerve P).map (clamp (cut θ s.1.1) ≫ θ).op (p.app (op X) s.1.2) from
              congrArg (fun φ => φ s.1.2) (p.naturality (clamp (cut θ s.1.1) ≫ θ).op)]
        change (p.app (op X) s.1.2).obj (θ.toOrderHom (min b (cut θ s.1.1))) = _
        rw [min_eq_left hb]
      · rw [if_neg hb, if_neg fun h => hb ((le_cut_iff h0).2 h)]
    · rw [ConeSimplex.map_some_of_not_le K θ s h0]
      exact (if_neg fun h => h0 ((θ.toOrderHom.monotone (Fin.zero_le b)).trans h)).symm

/-- The extension over the cone `K^▷` of a diagram `p` in the nerve of a preorder, with value at
the cone point an upper bound `a` of the images of the vertices of `K`. -/
def coneExtension (p : K ⟶ nerve P) (a : P) (ha : ∀ v : K _⦋0⦌, (p.app _ v).obj 0 ≤ a) :
    rightCone K ⟶ nerve P where
  app n := ↾fun s => (monotone_coneChain p ha s).functor
  naturality m n f := by
    ext s b
    exact coneChain_map p a f.unop s b

/-- The extension over the cone restricts to the given diagram. -/
theorem ι_coneExtension (p : K ⟶ nerve P) (a : P) (ha : ∀ v : K _⦋0⦌, (p.app _ v).obj 0 ≤ a) :
    rightCone.ι K ≫ coneExtension p a ha = p := by
  ext n τ k
  exact if_pos (Fin.le_last k)

section ConeFamily

variable {X Y : SimplexCategory} {C : SSet.{u}}

/-- The map that sends the last element to the last element and every other element `a` to the image
of `a` under `θ` is monotone. -/
theorem monotone_snoc (θ : Y ⟶ X) :
    Monotone (Fin.lastCases (Fin.last (X.len + 1)) fun a => (θ.toOrderHom a).castSucc :
      Fin (Y.len + 1 + 1) → Fin (X.len + 1 + 1)) := by
  intro a b hab
  induction b using Fin.lastCases with
  | last =>
    beta_reduce
    rw [Fin.lastCases_last]
    exact Fin.le_last _
  | cast b =>
    induction a using Fin.lastCases with
    | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
    | cast a =>
      beta_reduce
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact Fin.castSucc_le_castSucc_iff.2
        (θ.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.1 hab))

/-- The order-preserving map that extends `θ` by one further vertex, sent to the further
vertex. -/
def snoc (θ : Y ⟶ X) : SimplexCategory.mk (Y.len + 1) ⟶ SimplexCategory.mk (X.len + 1) :=
  SimplexCategory.Hom.mk (show Fin (Y.len + 1 + 1) →o Fin (X.len + 1 + 1) from
    ⟨Fin.lastCases (Fin.last (X.len + 1)) fun a => (θ.toOrderHom a).castSucc, monotone_snoc θ⟩)

/-- The map `snoc θ` agrees with `θ` on the vertices other than the further vertex. -/
theorem snoc_castSucc (θ : Y ⟶ X) (a : Fin (Y.len + 1)) :
    (snoc θ).toOrderHom a.castSucc = (θ.toOrderHom a).castSucc :=
  Fin.lastCases_castSucc (motive := fun _ => Fin (X.len + 1 + 1)) a

/-- The map `snoc θ` sends the further vertex to the further vertex. -/
theorem snoc_last (θ : Y ⟶ X) :
    (snoc θ).toOrderHom (Fin.last (Y.len + 1)) = Fin.last (X.len + 1) :=
  Fin.lastCases_last (motive := fun _ => Fin (X.len + 1 + 1))

/-- The map that keeps the elements `a ≤ i` and sends every other element to the last element is
monotone. -/
theorem monotone_attach (i : Fin (X.len + 1)) :
    Monotone fun a : Fin (X.len + 1) => if a ≤ i then a.castSucc else Fin.last (X.len + 1) := by
  intro a b hab
  change (if a ≤ i then a.castSucc else Fin.last (X.len + 1)) ≤
    if b ≤ i then b.castSucc else Fin.last (X.len + 1)
  by_cases hb : b ≤ i
  · rw [if_pos hb, if_pos (hab.trans hb)]
    exact Fin.castSucc_le_castSucc_iff.2 hab
  · rw [if_neg hb]
    exact Fin.le_last _

/-- The order-preserving map to the simplex with one further vertex that keeps the vertices
`0, …, i` and sends the later vertices to the further vertex. -/
def attach (i : Fin (X.len + 1)) : X ⟶ SimplexCategory.mk (X.len + 1) :=
  SimplexCategory.Hom.mk (show Fin (X.len + 1) →o Fin (X.len + 1 + 1) from
    ⟨fun a => if a ≤ i then a.castSucc else Fin.last (X.len + 1), monotone_attach i⟩)

/-- If `θ` sends the vertex `0` to a vertex `≤ i`, then `θ ≫ attach i` is `attach (cut θ i)`
followed by `snoc (clamp (cut θ i) ≫ θ)`. -/
theorem attach_comp_snoc (θ : Y ⟶ X) {i : Fin (X.len + 1)} (h0 : θ.toOrderHom 0 ≤ i) :
    attach (cut θ i) ≫ snoc (clamp (cut θ i) ≫ θ) = θ ≫ attach i := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
  change (snoc (clamp (cut θ i) ≫ θ)).toOrderHom
      (if a ≤ cut θ i then a.castSucc else Fin.last (Y.len + 1)) =
    if θ.toOrderHom a ≤ i then (θ.toOrderHom a).castSucc else Fin.last (X.len + 1)
  by_cases ha : a ≤ cut θ i
  · rw [if_pos ha, if_pos ((le_cut_iff h0).1 ha), snoc_castSucc]
    exact congrArg (fun b => (θ.toOrderHom b).castSucc) (min_eq_left ha)
  · rw [if_neg ha, if_neg fun h => ha ((le_cut_iff h0).2 h), snoc_last]

/-- If `θ` does not send the vertex `0` to a vertex `≤ i`, then `θ ≫ attach i` is the constant map
to the further vertex. -/
theorem comp_attach_of_not_le (θ : Y ⟶ X) {i : Fin (X.len + 1)} (h0 : ¬ θ.toOrderHom 0 ≤ i) :
    θ ≫ attach i = Y.const ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋X.len + 1⦌ (Fin.last (X.len + 1)) :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a =>
    if_neg fun h => h0 ((θ.toOrderHom.monotone (Fin.zero_le a)).trans h)))

/-- At the last vertex of `⦋n⦌` the map `attach` is the face map `δ (Fin.last (n + 1))`, which omits
the further vertex. -/
theorem attach_last (n : ℕ) :
    attach (X := ⦋n⦌) (Fin.last n) = SimplexCategory.δ (Fin.last (n + 1)) :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a =>
    (if_pos (Fin.le_last a)).trans (Fin.succAbove_last_apply a).symm))

/-- A diagram `p : K ⟶ C` extends over the cone `K^▷` exactly when it has a cone in `C`: a vertex
`z` and, over every simplex `σ` of `K`, a simplex `l σ` of one dimension more with `p σ` as its
face opposite the last vertex and `z` as its last vertex, such that the simplex over the
restriction of `σ` along `θ` is the restriction of `l σ` along the map that extends `θ` by
sending the last vertex to the last vertex. -/
theorem exists_extension_iff_exists_cone (p : K ⟶ C) :
    (∃ q : rightCone K ⟶ C, rightCone.ι K ≫ q = p) ↔
      ∃ (z : C _⦋0⦌) (l : ∀ n : ℕ, K _⦋n⦌ → C _⦋n + 1⦌),
        (∀ (n : ℕ) (σ : K _⦋n⦌), C.δ (Fin.last (n + 1)) (l n σ) = p.app _ σ) ∧
        (∀ (n : ℕ) (σ : K _⦋n⦌),
          C.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op (l n σ) = z) ∧
        ∀ (m n : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (θ' : ⦋m + 1⦌ ⟶ ⦋n + 1⦌),
          (∀ a, θ'.toOrderHom a.castSucc = (θ.toOrderHom a).castSucc) →
          θ'.toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1) →
          ∀ σ : K _⦋n⦌, l m (K.map θ.op σ) = C.map θ'.op (l n σ) := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨c, h1, h2, h3⟩ := rightCone.exists_cone K
    refine ⟨q.app _ (rightCone.apex K), fun n σ => q.app _ (c n σ), fun n σ => ?_, fun n σ => ?_,
      fun m n θ θ' hθ hl σ => ?_⟩
    · exact (congrArg (fun φ => φ (c n σ)) (q.naturality
        (SimplexCategory.δ (Fin.last (n + 1))).op)).symm.trans (congrArg (q.app _) (h1 n σ))
    · exact (congrArg (fun φ => φ (c n σ)) (q.naturality
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op)).symm.trans
          (congrArg (q.app _) (h2 n σ))
    · exact (congrArg (q.app _) (h3 m n θ θ' hθ hl σ)).trans
        (congrArg (fun φ => φ (c n σ)) (q.naturality θ'.op))
  · rintro ⟨z, l, h1, h2, h3⟩
    refine ⟨{ app := fun n => ↾fun s : ConeSimplex K n.unop =>
                s.elim (C.map (n.unop.const ⦋0⦌ 0).op z) fun t =>
                  C.map (attach t.1.1).op (l n.unop.len t.1.2)
              naturality := fun m n f => ?_ }, ?_⟩
    · ext s
      rcases s with _ | s
      · change C.map (n.unop.const ⦋0⦌ 0).op z = C.map f (C.map (m.unop.const ⦋0⦌ 0).op z)
        rw [← Functor.map_comp_apply]
        rfl
      · by_cases h0 : f.unop.toOrderHom 0 ≤ s.1.1
        · change (ConeSimplex.map K f.unop (some s)).elim _ _ =
            C.map f.unop.op (C.map (attach s.1.1).op (l m.unop.len s.1.2))
          rw [ConeSimplex.map_some_of_le K f.unop s h0]
          change C.map (attach (cut f.unop s.1.1)).op (l n.unop.len
            (K.map (clamp (cut f.unop s.1.1) ≫ f.unop).op s.1.2)) = _
          rw [h3 n.unop.len m.unop.len (clamp (cut f.unop s.1.1) ≫ f.unop)
            (snoc (clamp (cut f.unop s.1.1) ≫ f.unop)) (snoc_castSucc _) (snoc_last _),
            ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
            attach_comp_snoc f.unop h0]
        · change (ConeSimplex.map K f.unop (some s)).elim _ _ =
            C.map f.unop.op (C.map (attach s.1.1).op (l m.unop.len s.1.2))
          rw [ConeSimplex.map_some_of_not_le K f.unop s h0, ← Functor.map_comp_apply, ← op_comp,
            comp_attach_of_not_le f.unop h0, op_comp, Functor.map_comp_apply, h2]
          rfl
    · ext n τ
      change C.map (attach (Fin.last n.unop.len)).op (l n.unop.len τ) = p.app n τ
      rw [attach_last]
      exact h1 n.unop.len τ

end ConeFamily

end InfinityCat
