import Canon.Lemmas.InfinityCat.CoherentBox
import Canon.Lemmas.InfinityCat.CoherentCoCartesian
import Canon.Lemmas.InfinityCat.InitialHorn

/-!
# Homotopy coCartesian morphisms give coCartesian edges of the coherent nerve

A morphism `f : X ⟶ Y` of a simplicial category is *homotopy coCartesian* for a functor `G` on
the underlying category when composition with `f`, from the simplices of the mapping objects
out of `Y` over a morphism `β` to those out of `X` over `G f ≫ β`, has the relative lifting
property up to homotopy against every inclusion of simplicial sets
(`CoherentNerve.IsHomotopyCoCartesian`).  A strictly coCartesian morphism followed by a
homotopy equivalence is an example.

The edge of the coherent nerve given by a homotopy coCartesian morphism is coCartesian
(`CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁_of_isHomotopyCoCartesian`): a horn
`Λ[n + 2, 0]` whose first edge is `f` is a partial coherent diagram; the lifting property gives
the two maps on the chains of paths to the last vertex that the diagram lacks.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet MonoidalCategory

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

section Definition

variable {D : Type w} [Category D]

/-- Composition with `f : X ⟶ Y`, from the simplices of the mapping object from `Y` to `Z` over
`β` to those of the one from `X` to `Z` over `G f ≫ β`, lifts up to homotopy against the
inclusions of simplicial subsets of `K`: let `a` be a map from `S ⊆ K` to the mapping object from
`Y` to `Z` with values over `β`, let `b₀` be a map from `K` to the mapping object from `X` to `Z`
with values over `G f ≫ β`, and let `bS` be a homotopy on `S`, with values over `G f ≫ β`, from
the restriction of `b₀` to the composite of `f` and `a`.  Then `a` extends to a map `y` on `K`
with values over `β`, and `bS` extends to a homotopy on `K` from `b₀` to the composite of `f` and
`y`. -/
def LiftsUpToHomotopy (G : C ⥤ D) {X Y : C} (f : X ⟶ Y) {Z : C} (β : G.obj Y ⟶ G.obj Z)
    (K : SSet.{v}) : Prop :=
  ∀ (S : K.Subcomplex)
    (a : (S : SSet.{v}) ⟶ sHom Y Z) (b₀ : K ⟶ sHom X Z)
    (bS : (S : SSet.{v}) ⊗ Δ[1] ⟶ sHom X Z),
    (∀ (d : SimplexCategoryᵒᵖ) (s : (S : SSet.{v}).obj d), Over G β (a.app d s)) →
    (∀ (d : SimplexCategoryᵒᵖ) (k : K.obj d), Over G (G.map f ≫ β) (b₀.app d k)) →
    (∀ (d : SimplexCategoryᵒᵖ) (x : ((S : SSet.{v}) ⊗ Δ[1] : SSet.{v}).obj d),
      Over G (G.map f ≫ β) (bS.app d x)) →
    ι₀ ≫ bS = S.ι ≫ b₀ →
    (∀ (d : SimplexCategoryᵒᵖ) (s : (S : SSet.{v}).obj d),
      (ι₁ ≫ bS).app d s = sComp (constSimplex f d) (a.app d s)) →
    ∃ (y : K ⟶ sHom Y Z) (b : K ⊗ Δ[1] ⟶ sHom X Z),
      (∀ (d : SimplexCategoryᵒᵖ) (k : K.obj d), Over G β (y.app d k)) ∧ S.ι ≫ y = a ∧
      ι₀ ≫ b = b₀ ∧ S.ι ▷ Δ[1] ≫ b = bS ∧
      ∀ (d : SimplexCategoryᵒᵖ) (k : K.obj d),
        (ι₁ ≫ b).app d k = sComp (constSimplex f d) (y.app d k)

/-- The morphism `f : X ⟶ Y` of a simplicial category is *homotopy coCartesian* for a functor
`G` on the underlying category when, over every morphism out of `G Y`, composition with it lifts
up to homotopy against every inclusion of simplicial sets. -/
def IsHomotopyCoCartesian (G : C ⥤ D) {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ (Z : C) (β : G.obj Y ⟶ G.obj Z) (K : SSet.{v}), LiftsUpToHomotopy G f β K

end Definition

section Maps

variable {D : Type w} [Category D] {J : Type v} [LinearOrder J]

/-- A simplex of the product with the interval whose second component is constant at `0` lies
in the bottom of the cylinder. -/
theorem eq_ι₀_app_of_forall_eq_zero {X : SSet.{v}} {d : SimplexCategoryᵒᵖ}
    (x : (X ⊗ (Δ[1] : SSet.{v}) : SSet.{v}).obj d)
    (hx : ∀ l, stdSimplex.asOrderHom x.2 l = 0) : x = ι₀.app d x.1 :=
  Prod.ext rfl (stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hx))))

/-- A simplex of the product with the interval whose second component is constant at `1` lies
in the top of the cylinder. -/
theorem eq_ι₁_app_of_forall_eq_one {X : SSet.{v}} {d : SimplexCategoryᵒᵖ}
    (x : (X ⊗ (Δ[1] : SSet.{v}) : SSet.{v}).obj d)
    (hx : ∀ l, stdSimplex.asOrderHom x.2 l = 1) : x = ι₁.app d x.1 :=
  Prod.ext rfl (stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hx))))

namespace Chains

/-- The part from `c` on of a chain of paths, as a map of simplicial sets from the chains of
paths from `a` to `b` to the chains of paths from `c` to `b`. -/
def cutRightMap {a b : J} (c : J) (hcb : c ≤ b) : Chains a b ⟶ Chains c b where
  app d := ↾fun s => cutRight c hcb s
  naturality d d' θ := by
    ext s
    rfl

/-- For `z < o < t`, the map from the product of the chains of paths from `o` to `t` with the
interval to the chains of paths from `z` to `t` that adds `z` to every path and removes `o`
from the paths over the vertex `0`. -/
noncomputable def insertMap {z o t : J} (hzo : z < o) (hot : o < t) :
    Chains o t ⊗ (Δ[1] : SSet.{v}) ⟶ Chains z t where
  app d := ↾fun x => (toggleMap hzo hot).app d (comp (edge z o hzo.le d) x.1, x.2)
  naturality d d' θ := by
    ext x
    exact ext fun l => rfl

/-- The paths of the image of a chain of paths from `o` to `t` and a simplex of the interval
under the map that adds `z` and removes `o` over the vertex `0`. -/
theorem insertMap_app_obj {z o t : J} (hzo : z < o) (hot : o < t) {d : SimplexCategoryᵒᵖ}
    (x : (Chains o t ⊗ (Δ[1] : SSet.{v}) : SSet.{v}).obj d) (l : Fin (d.unop.len + 1)) :
    (((insertMap hzo hot).app d x).obj l).I =
      {y | y ∈ ({z, o} ∪ (x.1.obj l).I : Set J) ∧ y ≠ o} ∪
        {y | y = o ∧ stdSimplex.asOrderHom x.2 l = 1} :=
  rfl

/-- The map that adds `z` and removes `o` over the vertex `0` sends to the box of the chains
from `z` to `t` every pair whose chain lies in the box of the chains from `o` to `t`, and
every pair whose simplex of the interval is constant at `0`. -/
theorem insertMap_app_mem_box {z o t : J} (hzo : z < o) (hot : o < t) {d : SimplexCategoryᵒᵖ}
    (x : (Chains o t ⊗ (Δ[1] : SSet.{v}) : SSet.{v}).obj d)
    (hx : x.1 ∈ (box o o t).obj d ∨ ∀ l, stdSimplex.asOrderHom x.2 l = 0) :
    (insertMap hzo hot).app d x ∈ (box z o t).obj d := by
  rcases hx with (⟨c, h₁, h₂, hs⟩ | ⟨c, h₁, h₂, hs⟩) | h
  · refine Or.inl ⟨c, hzo.trans h₁, h₂, toggleMap_app_mem_avoid hzo hot h₁.ne' _ ?_⟩
    exact fun i hi => hi.elim (fun hi => hi.elim (hzo.trans h₁).ne' h₁.ne') (hs i)
  · exact Or.inr ⟨c, h₁, h₂, toggleMap_app_mem_through hzo hot h₁.ne' _
      (fun l => Or.inr (hs l))⟩
  · refine Or.inl ⟨o, hzo, hot, fun l hl => ?_⟩
    rw [insertMap_app_obj] at hl
    rcases hl with ⟨-, hl⟩ | ⟨-, hl⟩
    · exact hl rfl
    · rw [h l] at hl
      exact absurd hl (by decide)

/-- Over the vertex `1`, the map that adds `z` and removes `o` over the vertex `0` is the
composition with the path from `z` to `o` without intermediate vertex. -/
theorem insertMap_app_of_one {z o t : J} (hzo : z < o) (hot : o < t) {d : SimplexCategoryᵒᵖ}
    (x : (Chains o t ⊗ (Δ[1] : SSet.{v}) : SSet.{v}).obj d)
    (hx : ∀ l, stdSimplex.asOrderHom x.2 l = 1) :
    (insertMap hzo hot).app d x = comp (edge z o hzo.le d) x.1 := by
  refine ext fun l => ?_
  rw [insertMap_app_obj, comp_obj, edge_obj]
  ext y
  constructor
  · rintro (⟨hy, -⟩ | ⟨rfl, -⟩)
    · exact hy
    · exact Or.inl (Or.inr rfl)
  · intro hy
    by_cases hyo : y = o
    · exact Or.inr ⟨hyo, hx l⟩
    · exact Or.inl ⟨hy, hyo⟩

/-- When no element lies strictly between `z` and `o`, a chain of paths from `z` to `t` is
recovered from its part from `o` on and from the indicator of `o`. -/
theorem insertMap_app_cutRight_indicator {z o t : J} (hzo : z < o)
    (hcov : ∀ x, z < x → o ≤ x) (hot : o < t) {d : SimplexCategoryᵒᵖ}
    (s : (Chains z t).obj d) :
    (insertMap hzo hot).app d (cutRight o hot.le s, (indicator o z t).app d s) = s := by
  classical
  refine ext fun l => ?_
  change {y | y ∈ ({z, o} ∪ ((cutRight o hot.le s).obj l).I : Set J) ∧ y ≠ o} ∪
    {y | y = o ∧ stdSimplex.asOrderHom ((indicator o z t).app d s) l = 1} = (s.obj l).I
  rw [asOrderHom_indicator_app]
  ext y
  constructor
  · rintro (⟨(hy | hy) | hy, hyo⟩ | ⟨rfl, hy⟩)
    · exact hy ▸ (s.obj l).left
    · exact absurd hy hyo
    · rcases hy with ⟨hy, -⟩ | hy
      · exact hy
      · exact absurd hy hyo
    · by_contra h
      rw [if_neg h] at hy
      exact absurd hy (by decide)
  · intro hy
    by_cases hyo : y = o
    · subst hyo
      exact Or.inr ⟨rfl, if_pos hy⟩
    · refine Or.inl ⟨?_, hyo⟩
      rcases eq_or_lt_of_le ((s.obj l).left_le y hy) with h | h
      · exact Or.inl (Or.inl h.symm)
      · exact Or.inr (Or.inl ⟨hy, hcov y h⟩)

end Chains

/-- Let `J` be a linear order with least element `z`, covered by `o`, and greatest element
`t > o`, and let `P` be a partial coherent diagram on the chains of paths that avoid some
element other than `z`, lying over a compatible family of morphisms `T a b` for a functor `G`
that is constant on edges.  If the morphism of `P` from `z` to `o` is homotopy coCartesian,
there are a map `φ₀` on the chains from `z` to `t` and a map `φ₁` on the chains from `o` to
`t`, with values over `T z t` and `T o t`, that have the values of `P` on the chains that avoid
some element, are compatible with composition at the elements strictly between `o` and `t`,
and such that the value of `φ₀` on the composite of the path from `z` to `o` and a chain is the
composite of the morphism from `z` to `o` and the value of `φ₁`. -/
theorem HornDiagram.exists_maps_of_isHomotopyCoCartesian {z o t : J} (hz : ∀ x, z ≤ x)
    (hzo : z < o) (hcov : ∀ x, z < x → o ≤ x) (hot : o < t) (ht : ∀ x, x ≤ t) {obj : J → C}
    (P : HornDiagram z obj) (G : C ⥤ D) (hG : IsConstantOnEdges G)
    (T : ∀ a b : J, a ≤ b → (G.obj (obj a) ⟶ G.obj (obj b)))
    (hT : ∀ (a c b : J) (h₁ : a ≤ c) (h₂ : c ≤ b), T a c h₁ ≫ T c b h₂ = T a b (h₁.trans h₂))
    (hP : ∀ (a b : J) (hab : a ≤ b) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d) (c : J)
      (hc : c ≠ z) (h : s ∈ (Chains.avoid c a b).obj d), Over G (T a b hab) (P.app a b d s c hc h))
    (hf : LiftsUpToHomotopy G ((homEquiv' (obj z) (obj o)).symm
      (P.app z o (op ⦋0⦌) (Chains.edge z o hzo.le _) t (hzo.trans hot).ne'
        (Chains.mem_avoid_of_lt hot _))) (T o t hot.le) (Chains o t)) :
    ∃ (φ₀ : Chains z t ⟶ sHom (obj z) (obj t)) (φ₁ : Chains o t ⟶ sHom (obj o) (obj t)),
      (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (c : J) (hc : c ≠ z)
        (h : s ∈ (Chains.avoid c z t).obj d), φ₀.app d s = P.app z t d s c hc h) ∧
      (∀ (d : SimplexCategoryᵒᵖ) (e : J) (hoe : o < e) (het : e < t)
        (s : (Chains z e).obj d) (u : (Chains e t).obj d), φ₀.app d (Chains.comp s u) =
          sComp (P.app z e d s t (hzo.trans hot).ne' (Chains.mem_avoid_of_lt het _))
            (P.app e t d u o hzo.ne' (Chains.mem_avoid_of_gt hoe _))) ∧
      (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d),
        Over G (T z t (hz t)) (φ₀.app d s)) ∧
      (∀ (d : SimplexCategoryᵒᵖ) (u : (Chains o t).obj d),
        Over G (T o t hot.le) (φ₁.app d u)) ∧
      (∀ (d : SimplexCategoryᵒᵖ) (u : (Chains o t).obj d),
        sComp (P.app z o d (Chains.edge z o hzo.le d) t (hzo.trans hot).ne'
          (Chains.mem_avoid_of_lt hot _)) (φ₁.app d u) =
          φ₀.app d (Chains.comp (Chains.edge z o hzo.le d) u)) ∧
      (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains o t).obj d) (c : J) (hc : c ≠ z)
        (h : s ∈ (Chains.avoid c o t).obj d), φ₁.app d s = P.app o t d s c hc h) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (e : J) (hoe : o < e) (het : e < t)
        (s : (Chains o e).obj d) (u : (Chains e t).obj d), φ₁.app d (Chains.comp s u) =
          sComp (P.app o e d s t (hzo.trans hot).ne' (Chains.mem_avoid_of_lt het _))
            (P.app e t d u o hzo.ne' (Chains.mem_avoid_of_gt hoe _)) := by
  classical
  have htz : t ≠ z := (hzo.trans hot).ne'
  have hoz : o ≠ z := hzo.ne'
  have hE : ∀ d : SimplexCategoryᵒᵖ, constSimplex ((homEquiv' (obj z) (obj o)).symm
      (P.app z o (op ⦋0⦌) (Chains.edge z o hzo.le _) t htz (Chains.mem_avoid_of_lt hot _))) d =
      P.app z o d (Chains.edge z o hzo.le d) t htz (Chains.mem_avoid_of_lt hot _) := by
    intro d
    unfold constSimplex
    rw [Equiv.apply_symm_apply]
    exact (P.app_map z o _ _ t htz _).symm
  have hGe : G.map ((homEquiv' (obj z) (obj o)).symm (P.app z o (op ⦋0⦌)
      (Chains.edge z o hzo.le _) t htz (Chains.mem_avoid_of_lt hot _))) ≫ T o t hot.le =
      T z t (hz t) := by
    rw [(over_zero_iff G _ _).1 (hP z o hzo.le _ _ t htz _), hT]
  -- the values of the partial diagram on the two boxes
  obtain ⟨a, ha₁, ha₂⟩ := P.exists_boxMap hoz htz (le_refl o) (Chains.box o o t)
    (fun d s hs => hs.imp (fun ⟨c, hc, _, h⟩ => ⟨c, (hzo.trans hc).ne', h⟩) id)
  obtain ⟨g, hg₁, hg₂⟩ := P.exists_boxMap hoz htz hzo.le (Chains.box z o t)
    (fun d s hs => hs.imp (fun ⟨c, hc, _, h⟩ => ⟨c, hc.ne', h⟩) id)
  have hao : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains o t).obj d)
      (hs : s ∈ (Chains.box o o t).obj d), Over G (T o t hot.le) (a.app d ⟨s, hs⟩) := by
    intro d s hs
    rcases id hs with ⟨c, hc₁, hc₂, hc⟩ | ⟨e, he₁, he₂, he⟩
    · rw [ha₁ d s hs c (hzo.trans hc₁).ne' hc]
      exact hP o t hot.le d s c _ hc
    · rw [ha₂ d s hs e he₁ he₂ he, ← hT o e t he₁.le he₂.le]
      exact (hP o e he₁.le d _ t htz _).sComp (hP e t he₂.le d _ o hoz _)
  have hgo : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d)
      (hs : s ∈ (Chains.box z o t).obj d), Over G (T z t (hz t)) (g.app d ⟨s, hs⟩) := by
    intro d s hs
    rcases id hs with ⟨c, hc₁, hc₂, hc⟩ | ⟨e, he₁, he₂, he⟩
    · rw [hg₁ d s hs c hc₁.ne' hc]
      exact hP z t (hz t) d s c _ hc
    · rw [hg₂ d s hs e he₁ he₂ he, ← hT z e t (hz e) he₂.le]
      exact (hP z e (hz e) d _ t htz _).sComp (hP e t he₂.le d _ o hoz _)
  have hgc : ∀ (d : SimplexCategoryᵒᵖ) (s s' : (Chains z t).obj d) (_ : s = s')
      (hs : s ∈ (Chains.box z o t).obj d) (hs' : s' ∈ (Chains.box z o t).obj d),
      g.app d ⟨s, hs⟩ = g.app d ⟨s', hs'⟩ := by
    rintro d s _ rfl hs hs'
    rfl
  -- the value on the composite of the path from `z` to `o` and a chain of the box
  have hgj : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains o t).obj d)
      (hs : s ∈ (Chains.box o o t).obj d)
      (hs' : Chains.comp (Chains.edge z o hzo.le d) s ∈ (Chains.box z o t).obj d),
      g.app d ⟨_, hs'⟩ = sComp (P.app z o d (Chains.edge z o hzo.le d) t htz
        (Chains.mem_avoid_of_lt hot _)) (a.app d ⟨s, hs⟩) := by
    intro d s hs hs'
    rcases id hs with ⟨c, hc₁, hc₂, hc⟩ | ⟨e, he₁, he₂, he⟩
    · have hcz : c ≠ z := (hzo.trans hc₁).ne'
      have hedge : Chains.edge z o hzo.le d ∈ (Chains.avoid c z o).obj d :=
        fun i hi => hi.elim hcz hc₁.ne'
      rw [ha₁ d s hs c hcz hc, hg₁ d _ hs' c hcz (Chains.comp_mem_avoid hedge hc)]
      exact P.app_comp' _ _ c t c hcz htz hcz _ _ _
    · have h₃ : Chains.comp (Chains.edge z o hzo.le d) s =
          Chains.comp (Chains.comp (Chains.edge z o hzo.le d) (Chains.cutLeft e he₁.le s))
            (Chains.cutRight e he₂.le s) := by
        rw [Chains.comp_assoc, Chains.comp_cutLeft_cutRight he₁.le he₂.le s he]
      rw [ha₂ d s hs e he₁ he₂ he, hg₂ d _ hs' e he₁ he₂ (fun l => Or.inr (he l)),
        congrArg (P.throughApp hoz htz hzo.le e he₁ he₂ d) h₃, throughApp_comp,
        P.app_comp' (Chains.edge z o hzo.le d) _ t t t htz htz htz _
          (Chains.mem_avoid_of_lt hot _) (Chains.mem_avoid_of_lt he₂ _), sComp_assoc]
      rfl
  -- the homotopy on the chains from `o` to `t`
  have hΘ₀ : ∀ (d : SimplexCategoryᵒᵖ) (u : (Chains o t).obj d),
      (Chains.insertMap hzo hot).app d (ι₀.app d u) ∈ (Chains.box z o t).obj d :=
    fun d u => Chains.insertMap_app_mem_box hzo hot _ (Or.inr fun l => rfl)
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Chains o t ⟶ sHom (obj z) (obj t),
      ∀ (d : SimplexCategoryᵒᵖ) (u : (Chains o t).obj d), b₀.app d u = g.app d ⟨_, hΘ₀ d u⟩ :=
    ⟨Subcomplex.lift (ι₀ ≫ Chains.insertMap hzo hot) (by
      rintro d _ ⟨u, rfl⟩
      exact hΘ₀ d u) ≫ g, fun d u => rfl⟩
  have hΘS : ∀ (d : SimplexCategoryᵒᵖ)
      (x : ((Chains.box o o t : SSet.{v}) ⊗ Δ[1] : SSet.{v}).obj d),
      (Chains.insertMap hzo hot).app d (x.1.1, x.2) ∈ (Chains.box z o t).obj d :=
    fun d x => Chains.insertMap_app_mem_box hzo hot _ (Or.inl x.1.2)
  obtain ⟨bS, hbS⟩ : ∃ bS : (Chains.box o o t : SSet.{v}) ⊗ Δ[1] ⟶ sHom (obj z) (obj t),
      ∀ (d : SimplexCategoryᵒᵖ) (x : ((Chains.box o o t : SSet.{v}) ⊗ Δ[1] : SSet.{v}).obj d),
        bS.app d x = g.app d ⟨_, hΘS d x⟩ :=
    ⟨Subcomplex.lift ((Chains.box o o t).ι ▷ Δ[1] ≫ Chains.insertMap hzo hot) (by
      rintro d _ ⟨x, rfl⟩
      exact hΘS d x) ≫ g, fun d x => rfl⟩
  obtain ⟨y, b, hy, hya, hb0, hbS', hb1⟩ := hf
    (Chains.box o o t) a b₀ bS (fun d s => hao d s.1 s.2)
    (fun d k => by
      rw [hGe, hb₀]
      exact hgo d _ _)
    (fun d x => by
      rw [hGe, hbS]
      exact hgo d _ _)
    (by
      ext d s
      exact (hbS d _).trans (hb₀ d _).symm)
    (fun d s => by
      have hone := Chains.insertMap_app_of_one hzo hot
        ((s.1, (ι₁.app d s).2) : (Chains o t ⊗ (Δ[1] : SSet.{v}) : SSet.{v}).obj d)
        (fun l => rfl)
      have hmem : Chains.comp (Chains.edge z o hzo.le d) s.1 ∈ (Chains.box z o t).obj d :=
        hone ▸ hΘS d (ι₁.app d s)
      rw [hE]
      exact (hbS d _).trans ((hgc d _ _ hone _ hmem).trans (hgj d s.1 s.2 hmem)))
  -- the map on the chains from `z` to `t`
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : Chains z t ⟶ sHom (obj z) (obj t),
      ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d), φ₀.app d s =
        b.app d (Chains.cutRight o hot.le s, (Chains.indicator o z t).app d s) :=
    ⟨CartesianMonoidalCategory.lift (Chains.cutRightMap o hot.le) (Chains.indicator o z t) ≫ b,
      fun d s => rfl⟩
  have hφ₀g : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d),
      (s ∈ (Chains.avoid o z t).obj d ∨
        Chains.cutRight o hot.le s ∈ (Chains.box o o t).obj d) →
      ∀ hs' : s ∈ (Chains.box z o t).obj d, φ₀.app d s = g.app d ⟨s, hs'⟩ := by
    intro d s hs hs'
    have hrec := Chains.insertMap_app_cutRight_indicator hzo hcov hot s
    rw [hφ₀]
    rcases hs with hs | hs
    · have hx := eq_ι₀_app_of_forall_eq_zero (X := Chains o t)
        (Chains.cutRight o hot.le s, (Chains.indicator o z t).app d s) (fun l => by
          rw [Chains.asOrderHom_indicator_app, if_neg (hs l)])
      have h := congrArg (fun φ : Chains o t ⟶ sHom (obj z) (obj t) =>
        φ.app d (Chains.cutRight o hot.le s)) hb0
      rw [hx]
      exact h.trans ((hb₀ d _).trans (hgc d _ _ ((congrArg _ hx.symm).trans hrec) _ _))
    · have h := congrArg (fun φ : (Chains.box o o t : SSet.{v}) ⊗ Δ[1] ⟶
        sHom (obj z) (obj t) => φ.app d (⟨Chains.cutRight o hot.le s, hs⟩,
          (Chains.indicator o z t).app d s)) hbS'
      exact h.trans ((hbS d _).trans (hgc d _ _ hrec _ _))
  have h₁ : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (c : J) (hc : c ≠ z)
      (h : s ∈ (Chains.avoid c z t).obj d), φ₀.app d s = P.app z t d s c hc h := by
    intro d s c hc h
    have hct : c ≠ t := fun hct => h 0 (hct ▸ (s.obj 0).right)
    have hzc : z < c := lt_of_le_of_ne (hz c) hc.symm
    have hct' : c < t := lt_of_le_of_ne (ht c) hct
    have hs' : s ∈ (Chains.box z o t).obj d := Or.inl ⟨c, hzc, hct', h⟩
    refine (hφ₀g d s ?_ hs').trans (hg₁ d s hs' c hc h)
    by_cases hco : c = o
    · exact Or.inl (hco ▸ h)
    · exact Or.inr (Or.inl ⟨c, lt_of_le_of_ne (hcov c hzc) (Ne.symm hco), hct',
        fun l hl => hl.elim (fun hl => h l hl.1) hco⟩)
  have hya' : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains o t).obj d)
      (hs : s ∈ (Chains.box o o t).obj d), y.app d s = a.app d ⟨s, hs⟩ := fun d s hs =>
    congrArg (fun φ : (Chains.box o o t : SSet.{v}) ⟶ sHom (obj o) (obj t) =>
      φ.app d ⟨s, hs⟩) hya
  refine ⟨φ₀, y, h₁, fun d e hoe het s u => ?_, fun d s => ?_, hy, fun d u => ?_,
    fun d s c hc h => ?_, fun d e hoe het s u => ?_⟩
  · have hs' : Chains.comp s u ∈ (Chains.box z o t).obj d :=
      Or.inr ⟨e, hoe, het, Chains.comp_mem_through s u⟩
    rw [hφ₀g d _ (Or.inr (Or.inr ⟨e, hoe, het, Chains.cutRight_mem_through hot.le hoe.le
      (Chains.comp_mem_through s u)⟩)) hs', hg₂ d _ hs' e hoe het
      (Chains.comp_mem_through s u), throughApp_comp]
  · have hedge : Chains.edge z t (hz t) (op ⦋0⦌) ∈ (Chains.avoid o z t).obj (op ⦋0⦌) :=
      fun i hi => hi.elim hzo.ne' hot.ne
    refine over_of_over_edge (hz t) G hG _ φ₀ ?_ d s
    rw [h₁ _ _ o hoz hedge]
    exact hP z t (hz t) _ _ o hoz hedge
  · have hx : (Chains.cutRight o hot.le (Chains.comp (Chains.edge z o hzo.le d) u),
        (Chains.indicator o z t).app d (Chains.comp (Chains.edge z o hzo.le d) u)) =
        (ι₁ : Chains o t ⟶ _).app d u :=
      (eq_ι₁_app_of_forall_eq_one (X := Chains o t) _ (fun l => by
        rw [Chains.asOrderHom_indicator_app]
        exact if_pos (Or.inl (Or.inr rfl)))).trans
        (congrArg (fun w => (ι₁ : Chains o t ⟶ _).app d w) (Chains.cutRight_comp _ u hot.le))
    rw [hφ₀, hx, ← hE]
    exact (hb1 d u).symm
  · have hco : c ≠ o := fun hco => h 0 (hco ▸ (s.obj 0).left)
    have hct : c ≠ t := fun hct => h 0 (hct ▸ (s.obj 0).right)
    have hs : s ∈ (Chains.box o o t).obj d := Or.inl ⟨c, lt_of_le_of_ne
      (hcov c (lt_of_le_of_ne (hz c) hc.symm)) hco.symm, lt_of_le_of_ne (ht c) hct, h⟩
    exact (hya' d s hs).trans (ha₁ d s hs c hc h)
  · have hs : Chains.comp s u ∈ (Chains.box o o t).obj d :=
      Or.inr ⟨e, hoe, het, Chains.comp_mem_through s u⟩
    rw [hya' d _ hs, ha₂ d _ hs e hoe het (Chains.comp_mem_through s u), throughApp_comp]

/-- Let `J` be a linear order with least element `z`, covered by `o`, and greatest element
`t > o`.  A partial coherent diagram on the chains of paths that avoid some element other than
`z`, lying over a compatible family of morphisms `T a b` for a functor `G` that is constant on
edges, extends to a coherent diagram lying over the same family, provided that its morphism
from `z` to `o` is homotopy coCartesian. -/
theorem HornDiagram.exists_diagram_of_isHomotopyCoCartesian {z o t : J} (hz : ∀ x, z ≤ x)
    (hzo : z < o) (hcov : ∀ x, z < x → o ≤ x) (hot : o < t) (ht : ∀ x, x ≤ t) {obj : J → C}
    (P : HornDiagram z obj) (G : C ⥤ D) (hG : IsConstantOnEdges G)
    (T : ∀ a b : J, a ≤ b → (G.obj (obj a) ⟶ G.obj (obj b)))
    (hT : ∀ (a c b : J) (h₁ : a ≤ c) (h₂ : c ≤ b), T a c h₁ ≫ T c b h₂ = T a b (h₁.trans h₂))
    (hP : ∀ (a b : J) (hab : a ≤ b) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d) (c : J)
      (hc : c ≠ z) (h : s ∈ (Chains.avoid c a b).obj d), Over G (T a b hab) (P.app a b d s c hc h))
    (hf : LiftsUpToHomotopy G ((homEquiv' (obj z) (obj o)).symm
      (P.app z o (op ⦋0⦌) (Chains.edge z o hzo.le _) t (hzo.trans hot).ne'
        (Chains.mem_avoid_of_lt hot _))) (T o t hot.le) (Chains o t)) :
    ∃ F : Diagram obj, F.Extends P ∧
      ∀ (a b : J) (hab : a ≤ b) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d),
        Over G (T a b hab) (F.app a b d s) := by
  obtain ⟨φ₀, φ₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    P.exists_maps_of_isHomotopyCoCartesian hz hzo hcov hot ht G hG T hT hP hf
  exact HornDiagram.exists_diagram_of_maps hz hzo hcov hot ht P G T hP φ₀ φ₁ h₁ h₂ h₃ h₄ h₅ h₆ h₇

end Maps

section Nerve

universe w'

variable {C : Type (max u w')} [Category.{v} C] [SimplicialCategory C]
  {D : Type (max u v w')} [Category.{w'} D]

/-- Horns `Λ[n + 2, 0]` of the coherent nerve with first edge given by `e` lift over the map `pG`
to the nerve of `D` defined by a functor `G` that is constant on edges, when composition with `e`
lifts up to homotopy against the subsets of the chains between their second and last vertices:
such a horn is a partial diagram, which extends to a coherent diagram over the given simplex of
the nerve of `D`. -/
theorem liftsInitialHorn_ofNerve_app_mk₁ (G : C ⥤ D)
    (hG : IsConstantOnEdges G) (pG : SimplicialNerve C ⟶ nerve D)
    (hpG : ∀ (d : SimplexCategoryᵒᵖ) (S : (SimplicialNerve C).obj d),
      pG.app d S = toNerveApp hG d.unop.len S)
    {X Y : C} (e : X ⟶ Y) (n : ℕ)
    (he : ∀ (Z : C) (β : G.obj Y ⟶ G.obj Z), LiftsUpToHomotopy G e β
      (Chains (ULift.up.{v} (1 : Fin (n + 3))) (ULift.up (Fin.last (n + 2))))) :
    InfinityCat.LiftsInitialHorn pG n ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ e)) := by
  intro σ₀ τ hτ hedge
  obtain ⟨obj, P, hP⟩ := exists_hornDiagram 0 σ₀
  obtain ⟨T, hT, hPT, hF⟩ := exists_over_of_comp_eq σ₀ P hP G hG pG hpG τ hτ
  have hzo : (ULift.up (0 : Fin (n + 3)) : ULift.{v} (Fin (n + 3))) < ULift.up 1 :=
    (Fin.zero_lt_one : (0 : Fin (n + 3)) < 1)
  have hot : (ULift.up (1 : Fin (n + 3)) : ULift.{v} (Fin (n + 3))) < ULift.up (Fin.last _) := by
    change (1 : Fin (n + 3)) < Fin.last _
    rw [Fin.lt_def]
    simp
  have hmem : Chains.edge (ULift.up (0 : Fin (n + 3))) (ULift.up 1) hzo.le (op ⦋0⦌) ∈
      (Chains.avoid (ULift.up (Fin.last _)) (ULift.up 0) (ULift.up 1)).obj (op ⦋0⦌) := by
    intro _ h
    rcases h with h | h
    · exact (hzo.trans hot).ne' h
    · exact hot.ne' h
  have key := hornDiagram_app_edge σ₀ P hP hzo.le (ULift.up (Fin.last _))
    (hzo.trans hot).ne' hmem
  rw [hedge] at key
  have hmap : (underlying ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ e))).map
      (edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)) = e :=
    underlying_ofOrderFunctor_map_edgePath _ _ _ _
  have key' : (⟨obj (ULift.up 0), obj (ULift.up 1),
      (homEquiv' (obj (ULift.up 0)) (obj (ULift.up 1))).symm
        (P.app (ULift.up 0) (ULift.up 1) (op ⦋0⦌)
          (Chains.edge (ULift.up (0 : Fin (n + 3))) (ULift.up 1) hzo.le (op ⦋0⦌))
          (ULift.up (Fin.last _)) (hzo.trans hot).ne' hmem)⟩ : Σ X Y : C, X ⟶ Y) = ⟨X, Y, e⟩ :=
    key.trans (congrArg (fun f : X ⟶ Y => (⟨X, Y, f⟩ : Σ X Y : C, X ⟶ Y)) hmap)
  have hhom : ∀ t : Σ X Y : C, X ⟶ Y, t = ⟨X, Y, e⟩ →
      ∀ (Z : C) (β : G.obj t.2.1 ⟶ G.obj Z), LiftsUpToHomotopy G t.2.2 β
        (Chains (ULift.up.{v} (1 : Fin (n + 3))) (ULift.up (Fin.last (n + 2)))) := by
    rintro t rfl
    exact he
  obtain ⟨F, hFP, hFT⟩ := P.exists_diagram_of_isHomotopyCoCartesian (z := ULift.up 0)
    (o := ULift.up 1) (t := ULift.up (Fin.last _)) (fun x => Fin.zero_le x.down) hzo
    (fun x hx => Fin.one_le_of_ne_zero (Fin.pos_iff_ne_zero.1 hx)) hot
    (fun x => Fin.le_last x.down) G hG T hT hPT (hhom _ key' _ _)
  exact ⟨yonedaEquiv.symm (F.toFunctor : (SimplicialNerve C) _⦋n + 2⦌),
    ι_comp_yonedaEquiv_symm_toFunctor 0 σ₀ P hP F hFP, hF F hFT⟩

/-- The edge of the coherent nerve given by a homotopy coCartesian morphism `e` is coCartesian
for the map `pG` to the nerve of `D` defined by a functor `G` that is constant on edges. -/
theorem isCoCartesianEdge_ofNerve_app_mk₁_of_isHomotopyCoCartesian (G : C ⥤ D)
    (hG : IsConstantOnEdges G) (pG : SimplicialNerve C ⟶ nerve D)
    (hpG : ∀ (d : SimplexCategoryᵒᵖ) (S : (SimplicialNerve C).obj d),
      pG.app d S = toNerveApp hG d.unop.len S)
    {X Y : C} (e : X ⟶ Y) (he : IsHomotopyCoCartesian G e) :
    InfinityCat.IsCoCartesianEdge pG ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ e)) :=
  fun n => liftsInitialHorn_ofNerve_app_mk₁ G hG pG hpG e n fun Z β => he Z β _

end Nerve

end CoherentNerve
