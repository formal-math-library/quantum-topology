import Canon.Lemmas.InfinityCat.CoherentBox

/-!
# Extending a diagram from a horn along a strictly coCartesian morphism

A partial coherent diagram indexed by a linear order with least element `z`, defined on the
chains of paths that avoid some element other than `z`, extends to a coherent diagram when its
first morphism is strictly coCartesian and the mapping objects are Kan complexes.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable {J : Type v} [LinearOrder J] {D : Type w} [Category D]

namespace Chains

/-- A chain of paths from `a` to `b` avoids every element greater than `b`. -/
theorem mem_avoid_of_lt {a b c : J} (h : b < c) {d : SimplexCategoryᵒᵖ}
    (s : (Chains a b).obj d) : s ∈ (avoid c a b).obj d :=
  fun i hi => (not_lt_of_ge ((s.obj i).le_right c hi)) h

/-- A chain of paths from `a` to `b` avoids every element smaller than `a`. -/
theorem mem_avoid_of_gt {a b c : J} (h : c < a) {d : SimplexCategoryᵒᵖ}
    (s : (Chains a b).obj d) : s ∈ (avoid c a b).obj d :=
  fun i hi => (not_lt_of_ge ((s.obj i).left_le c hi)) h

/-- There is a chain of paths from `a` to `b` only if `a ≤ b`. -/
theorem le_of_chain {a b : J} {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) : a ≤ b :=
  (s.obj 0).left_le b (s.obj 0).right

/-- The composition of chains of paths is associative. -/
theorem comp_assoc {a b c e : J} {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d)
    (u : (Chains b c).obj d) (w : (Chains c e).obj d) :
    comp (comp s u) w = comp s (comp u w) :=
  ext fun i => by
    rw [comp_obj, comp_obj, comp_obj, comp_obj, Set.union_assoc]

/-- The only chain of paths from `a` to `a` is the identity chain. -/
theorem eq_id {a : J} {d : SimplexCategoryᵒᵖ} (s : (Chains a a).obj d) : s = id a d :=
  ext fun i => by
    rw [id_obj]
    refine Set.Subset.antisymm (fun x hx => ?_) (Set.singleton_subset_iff.2 (s.obj i).left)
    exact le_antisymm ((s.obj i).le_right x hx) ((s.obj i).left_le x hx)

/-- If no element lies strictly between `a` and `b`, the only chain of paths from `a` to `b`
is the constant chain at the path without intermediate vertex. -/
theorem eq_edge {a b : J} (hab : a ≤ b) (hcov : ∀ x, a < x → b ≤ x) {d : SimplexCategoryᵒᵖ}
    (s : (Chains a b).obj d) : s = edge a b hab d :=
  ext fun i => by
    rw [edge_obj]
    refine Set.Subset.antisymm (fun x hx => ?_) ?_
    · rcases eq_or_lt_of_le ((s.obj i).left_le x hx) with h | h
      · exact Or.inl h.symm
      · exact Or.inr (le_antisymm ((s.obj i).le_right x hx) (hcov x h))
    · rintro x (rfl | rfl)
      · exact (s.obj i).left
      · exact (s.obj i).right

/-- The two halves of a composite chain avoid what the composite avoids. -/
theorem mem_avoid_of_comp_left {a b c e : J} {d : SimplexCategoryᵒᵖ} {s : (Chains a b).obj d}
    {u : (Chains b c).obj d} (h : comp s u ∈ (avoid e a c).obj d) : s ∈ (avoid e a b).obj d :=
  fun i hi => h i (Or.inl hi)

/-- The two halves of a composite chain avoid what the composite avoids. -/
theorem mem_avoid_of_comp_right {a b c e : J} {d : SimplexCategoryᵒᵖ} {s : (Chains a b).obj d}
    {u : (Chains b c).obj d} (h : comp s u ∈ (avoid e a c).obj d) : u ∈ (avoid e b c).obj d :=
  fun i hi => h i (Or.inr hi)

/-- The composite of two chains that avoid `e` avoids `e`. -/
theorem comp_mem_avoid {a b c e : J} {d : SimplexCategoryᵒᵖ} {s : (Chains a b).obj d}
    {u : (Chains b c).obj d} (hs : s ∈ (avoid e a b).obj d) (hu : u ∈ (avoid e b c).obj d) :
    comp s u ∈ (avoid e a c).obj d :=
  fun i hi => hi.elim (hs i) (hu i)

/-- The second half of a chain that passes through `e'`, cut at `e ≤ e'`, passes through
`e'`. -/
theorem cutRight_mem_through {a b e e' : J} (heb : e ≤ b) (hee' : e ≤ e')
    {d : SimplexCategoryᵒᵖ} {s : (Chains a b).obj d} (hs : s ∈ (through e' a b).obj d) :
    cutRight e heb s ∈ (through e' e b).obj d :=
  fun i => Or.inl ⟨hs i, hee'⟩

end Chains

/-- A simplex of dimension `0` lies over `γ` exactly when it is a morphism over `γ`. -/
theorem over_zero_iff (G : C ⥤ D) {X Y : C} (γ : G.obj X ⟶ G.obj Y)
    (x : (sHom X Y).obj (op ⦋0⦌)) : Over G γ x ↔ G.map ((homEquiv' X Y).symm x) = γ := by
  have h : ∀ i : Fin 1, SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ := fun i => Subsingleton.elim _ _
  constructor
  · intro hx
    have := hx 0
    rwa [h, op_id, Functor.map_id_apply] at this
  · intro hx i
    change G.map ((homEquiv' X Y).symm ((sHom X Y).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ i).op x)) = γ
    rwa [h, op_id, Functor.map_id_apply]

/-- A simplex lies over `γ` exactly when all its vertices do. -/
theorem over_iff_vertices (G : C ⥤ D) {X Y : C} (γ : G.obj X ⟶ G.obj Y) {d : SimplexCategoryᵒᵖ}
    (x : (sHom X Y).obj d) :
    Over G γ x ↔ ∀ i : Fin (d.unop.len + 1),
      Over G γ ((sHom X Y).map (SimplexCategory.const ⦋0⦌ d.unop i).op x) :=
  forall_congr' fun _ => (over_zero_iff G γ _).symm

/-- The faces and degeneracies of a simplex over `γ` lie over `γ`. -/
theorem Over.map {G : C ⥤ D} {X Y : C} {γ : G.obj X ⟶ G.obj Y} {d d' : SimplexCategoryᵒᵖ}
    {x : (sHom X Y).obj d} (hx : Over G γ x) (θ : d ⟶ d') : Over G γ ((sHom X Y).map θ x) := by
  intro i
  have h : θ ≫ (SimplexCategory.const ⦋0⦌ d'.unop i).op =
      (SimplexCategory.const ⦋0⦌ d.unop (θ.unop.toOrderHom i)).op :=
    Quiver.Hom.unop_inj (SimplexCategory.const_comp _ _ _)
  rw [← Functor.map_comp_apply, h]
  exact hx _

/-- The composite of a simplex over `γ` and a simplex over `δ` lies over `γ ≫ δ`. -/
theorem Over.sComp {G : C ⥤ D} {X Y Z : C} {γ : G.obj X ⟶ G.obj Y} {δ : G.obj Y ⟶ G.obj Z}
    {d : SimplexCategoryᵒᵖ} {x : (sHom X Y).obj d} {y : (sHom Y Z).obj d} (hx : Over G γ x)
    (hy : Over G δ y) : Over G (γ ≫ δ) (sComp x y) := by
  intro i
  rw [sComp_map, ← hx i, ← hy i, ← G.map_comp]
  congr 1
  apply (homEquiv' X Z).injective
  rw [Equiv.apply_symm_apply, homEquiv'_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- The constant simplex at `f` lies over the image of `f`. -/
theorem over_constSimplex (G : C ⥤ D) {X Y : C} (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ) :
    Over G (G.map f) (constSimplex f d) := by
  intro i
  rw [map_constSimplex, constSimplex_zero, Equiv.symm_apply_apply]

/-- Composition with a strictly coCartesian morphism is injective on the simplices over a
given morphism. -/
theorem IsStrictlyCoCartesian.eq_of_sComp_eq {G : C ⥤ D} {X Y : C} {e : X ⟶ Y}
    (he : IsStrictlyCoCartesian G e) {Z : C} {β : G.obj Y ⟶ G.obj Z} {d : SimplexCategoryᵒᵖ}
    {y y' : (sHom Y Z).obj d} (hy : Over G β y) (hy' : Over G β y')
    (h : sComp (constSimplex e d) y = sComp (constSimplex e d) y') : y = y' :=
  (he Z β d _ ((over_constSimplex G e d).sComp hy')).unique ⟨hy, h⟩ ⟨hy', rfl⟩

/-- A map of simplicial sets to a mapping object out of the source of a strictly coCartesian
morphism `e`, all of whose values lie over `G e ≫ β`, is the composite of `e` and a map to the
mapping object out of the target of `e`, all of whose values lie over `β`. -/
theorem IsStrictlyCoCartesian.exists_lift {G : C ⥤ D} {X Y : C} {e : X ⟶ Y}
    (he : IsStrictlyCoCartesian G e) {Z : C} (β : G.obj Y ⟶ G.obj Z) {K : SSet.{v}}
    (ψ : K ⟶ sHom X Z) (hψ : ∀ (d : SimplexCategoryᵒᵖ) (k : K.obj d),
      Over G (G.map e ≫ β) (ψ.app d k)) :
    ∃ χ : K ⟶ sHom Y Z, (∀ (d : SimplexCategoryᵒᵖ) (k : K.obj d), Over G β (χ.app d k)) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (k : K.obj d),
        sComp (constSimplex e d) (χ.app d k) = ψ.app d k := by
  choose f hf huniq using fun (d : SimplexCategoryᵒᵖ) (k : K.obj d) => he Z β d _ (hψ d k)
  refine ⟨{ app := fun d => ↾(f d), naturality := ?_ }, fun d k => (hf d k).1,
    fun d k => (hf d k).2⟩
  intro d d' θ
  ext k
  have key : (sHom Y Z).map θ (f d k) = f d' (K.map θ k) := by
    refine huniq d' _ _ ⟨(hf d k).1.map θ, ?_⟩
    rw [← map_constSimplex e θ, ← sComp_map, (hf d k).2]
    exact (NatTrans.naturality_apply ψ θ k).symm
  exact key.symm

/-- For a strictly coCartesian morphism `e` from `obj z` to `obj o`, a map on the chains of
paths from `z` to `t` all of whose values lie over `G e ≫ β` determines a map on the chains of
paths from `o` to `t` all of whose values lie over `β`: the value of the former on the
composite of the path from `z` to `o` and a chain is the composite of `e` and the value of
the latter on the chain. -/
theorem IsStrictlyCoCartesian.exists_lift_edge_comp {G : C ⥤ D} {obj : J → C} {z o t : J}
    (hzo : z ≤ o) {e : obj z ⟶ obj o} (he : IsStrictlyCoCartesian G e)
    (β : G.obj (obj o) ⟶ G.obj (obj t)) (φ : Chains z t ⟶ sHom (obj z) (obj t))
    (hφ : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d),
      Over G (G.map e ≫ β) (φ.app d s)) :
    ∃ χ : Chains o t ⟶ sHom (obj o) (obj t),
      (∀ (d : SimplexCategoryᵒᵖ) (u : (Chains o t).obj d), Over G β (χ.app d u)) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (u : (Chains o t).obj d),
        sComp (constSimplex e d) (χ.app d u) = φ.app d (Chains.comp (Chains.edge z o hzo d) u) :=
  he.exists_lift β
    { app := fun d => ↾(fun u => φ.app d (Chains.comp (Chains.edge z o hzo d) u))
      naturality := fun d d' θ => by
        ext u
        exact NatTrans.naturality_apply φ θ (Chains.comp (Chains.edge z o hzo d) u) }
    (fun d u => hφ d _)

namespace HornDiagram

variable {w : J} {obj : J → C} (P : HornDiagram w obj)

/-- The value of a partial diagram on a chain depends only on the chain. -/
theorem app_congr' {a b : J} {d : SimplexCategoryᵒᵖ} {s s' : (Chains a b).obj d} (hs : s = s')
    (c c' : J) (hc : c ≠ w) (hc' : c' ≠ w) (h : s ∈ (Chains.avoid c a b).obj d)
    (h' : s' ∈ (Chains.avoid c' a b).obj d) :
    P.app a b d s c hc h = P.app a b d s' c' hc' h' := by
  subst hs
  exact P.app_congr a b d s c c' hc hc' h h'

/-- The value of a partial diagram on a composite chain, with arbitrary avoided elements. -/
theorem app_comp' {a e b : J} {d : SimplexCategoryᵒᵖ} (s : (Chains a e).obj d)
    (u : (Chains e b).obj d) (c c₁ c₂ : J) (hc : c ≠ w) (hc₁ : c₁ ≠ w) (hc₂ : c₂ ≠ w)
    (h : Chains.comp s u ∈ (Chains.avoid c a b).obj d) (h₁ : s ∈ (Chains.avoid c₁ a e).obj d)
    (h₂ : u ∈ (Chains.avoid c₂ e b).obj d) :
    P.app a b d (Chains.comp s u) c hc h =
      sComp (P.app a e d s c₁ hc₁ h₁) (P.app e b d u c₂ hc₂ h₂) := by
  rw [P.app_comp a e b d s u c hc (Chains.mem_avoid_of_comp_left h)
    (Chains.mem_avoid_of_comp_right h) h,
    P.app_congr a e d s c c₁ hc hc₁ _ h₁, P.app_congr e b d u c c₂ hc hc₂ _ h₂]

variable {z o t : J} (how : o ≠ w) (htw : t ≠ w) (hzo : z ≤ o)

/-- The composite of the values of a partial diagram on the two halves of a chain of paths
from `z` to `t` cut at an element `e` strictly between `o` and `t`, where `z ≤ o`: the first
half avoids `t` and the second half avoids `o`. -/
noncomputable def throughApp (e : J) (hoe : o < e) (het : e < t) (d : SimplexCategoryᵒᵖ)
    (s : (Chains z t).obj d) : (sHom (obj z) (obj t)).obj d :=
  sComp (P.app z e d (Chains.cutLeft e (hzo.trans hoe.le) s) t htw
      (Chains.mem_avoid_of_lt het _))
    (P.app e t d (Chains.cutRight e het.le s) o how (Chains.mem_avoid_of_gt hoe _))

/-- The composite of the values on the two halves of a chain is compatible with the
simplicial operators. -/
theorem throughApp_map (e : J) (hoe : o < e) (het : e < t) {d d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') (s : (Chains z t).obj d) :
    P.throughApp how htw hzo e hoe het d' ((Chains z t).map θ s) =
      (sHom (obj z) (obj t)).map θ (P.throughApp how htw hzo e hoe het d s) := by
  unfold throughApp
  rw [sComp_map, ← P.app_map, ← P.app_map]
  rfl

/-- On a composite of a chain from `z` to `e` and a chain from `e` to `t`, the composite of
the values on the two halves is the composite of the values on the two chains. -/
theorem throughApp_comp (e : J) (hoe : o < e) (het : e < t) {d : SimplexCategoryᵒᵖ}
    (s : (Chains z e).obj d) (u : (Chains e t).obj d) :
    P.throughApp how htw hzo e hoe het d (Chains.comp s u) =
      sComp (P.app z e d s t htw (Chains.mem_avoid_of_lt het _))
        (P.app e t d u o how (Chains.mem_avoid_of_gt hoe _)) := by
  unfold throughApp
  rw [P.app_congr' (Chains.cutLeft_comp s u (hzo.trans hoe.le)) t t htw htw _
    (Chains.mem_avoid_of_lt het _),
    P.app_congr' (Chains.cutRight_comp s u het.le) o o how how _
      (Chains.mem_avoid_of_gt hoe _)]

/-- On a chain through `e` that avoids `c`, the composite of the values on the two halves is
the value on the chain. -/
theorem throughApp_eq_app (e : J) (hoe : o < e) (het : e < t) {d : SimplexCategoryᵒᵖ}
    (s : (Chains z t).obj d) (hs : s ∈ (Chains.through e z t).obj d) (c : J) (hc : c ≠ w)
    (h : s ∈ (Chains.avoid c z t).obj d) :
    P.throughApp how htw hzo e hoe het d s = P.app z t d s c hc h := by
  have hs' := (Chains.comp_cutLeft_cutRight (hzo.trans hoe.le) het.le s hs).symm
  rw [P.app_congr' hs' c c hc hc h (hs' ▸ h)]
  exact (P.app_comp' _ _ c t o hc _ _ _ _ _).symm

/-- On a chain through `e ≤ e'`, cutting at `e` or at `e'` gives the same composite. -/
theorem throughApp_eq_of_le (e e' : J) (hoe : o < e) (hee' : e ≤ e') (het' : e' < t)
    {d : SimplexCategoryᵒᵖ} (s : (Chains z t).obj d) (hs : s ∈ (Chains.through e z t).obj d)
    (hs' : s ∈ (Chains.through e' z t).obj d) :
    P.throughApp how htw hzo e hoe (hee'.trans_lt het') d s =
      P.throughApp how htw hzo e' (hoe.trans_le hee') het' d s := by
  have het := hee'.trans_lt het'
  have hze := hzo.trans hoe.le
  have h₁ := (Chains.comp_cutLeft_cutRight hze het.le s hs).symm
  have h₂ := (Chains.comp_cutLeft_cutRight hee' het'.le (Chains.cutRight e het.le s)
    (Chains.cutRight_mem_through het.le hee' hs')).symm
  have h₃ : s = Chains.comp (Chains.comp (Chains.cutLeft e hze s)
      (Chains.cutLeft e' hee' (Chains.cutRight e het.le s)))
      (Chains.cutRight e' het'.le (Chains.cutRight e het.le s)) := by
    rw [Chains.comp_assoc, ← h₂, ← h₁]
  have h₄ : P.throughApp how htw hzo e hoe het d s = P.throughApp how htw hzo e hoe het d
      (Chains.comp (Chains.cutLeft e hze s) (Chains.comp
        (Chains.cutLeft e' hee' (Chains.cutRight e het.le s))
        (Chains.cutRight e' het'.le (Chains.cutRight e het.le s)))) := by
    rw [← h₂, ← h₁]
  have h₅ : P.throughApp how htw hzo e' (hoe.trans_le hee') het' d s =
      P.throughApp how htw hzo e' (hoe.trans_le hee') het' d
        (Chains.comp (Chains.comp (Chains.cutLeft e hze s)
          (Chains.cutLeft e' hee' (Chains.cutRight e het.le s)))
          (Chains.cutRight e' het'.le (Chains.cutRight e het.le s))) := by
    rw [← h₃]
  rw [h₄, h₅, throughApp_comp, throughApp_comp,
    P.app_comp' _ _ o t o how htw how _ (Chains.mem_avoid_of_lt het' _)
      (Chains.mem_avoid_of_gt (hoe.trans_le hee') _),
    P.app_comp' _ _ t t t htw htw htw _ (Chains.mem_avoid_of_lt het _)
      (Chains.mem_avoid_of_lt het' _), sComp_assoc]

/-- On a chain through `e` and `e'`, cutting at `e` or at `e'` gives the same composite. -/
theorem throughApp_eq (e e' : J) (hoe : o < e) (het : e < t) (hoe' : o < e') (het' : e' < t)
    {d : SimplexCategoryᵒᵖ} (s : (Chains z t).obj d) (hs : s ∈ (Chains.through e z t).obj d)
    (hs' : s ∈ (Chains.through e' z t).obj d) :
    P.throughApp how htw hzo e hoe het d s = P.throughApp how htw hzo e' hoe' het' d s := by
  rcases le_total e e' with h | h
  · exact P.throughApp_eq_of_le how htw hzo e e' hoe h het' s hs hs'
  · exact (P.throughApp_eq_of_le how htw hzo e' e hoe' h het s hs' hs).symm

/-- Let `B` be a set of chains of paths from `z` to `t` each of which avoids some element
other than `w` or passes through some element strictly between `o` and `t`.  There is a
function on `B` whose values are the values of the partial diagram on the chains that avoid
some element, and the composites of the values on the two halves on the chains through an
element strictly between `o` and `t`. -/
theorem exists_boxApp (B : (Chains z t).Subcomplex)
    (hB : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d), s ∈ B.obj d →
      (∃ c, c ≠ w ∧ s ∈ (Chains.avoid c z t).obj d) ∨
        ∃ e, o < e ∧ e < t ∧ s ∈ (Chains.through e z t).obj d) :
    ∃ val : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d),
        s ∈ B.obj d → (sHom (obj z) (obj t)).obj d,
      (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (hs : s ∈ B.obj d)
        (c : J) (hc : c ≠ w) (h : s ∈ (Chains.avoid c z t).obj d),
        val d s hs = P.app z t d s c hc h) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (hs : s ∈ B.obj d)
        (e : J) (hoe : o < e) (het : e < t), s ∈ (Chains.through e z t).obj d →
        val d s hs = P.throughApp how htw hzo e hoe het d s := by
  classical
  have W : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d), s ∈ B.obj d →
      (¬ ∃ c, c ≠ w ∧ s ∈ (Chains.avoid c z t).obj d) →
      ∃ e, o < e ∧ e < t ∧ s ∈ (Chains.through e z t).obj d :=
    fun d s hs h => (hB d s hs).resolve_left h
  refine ⟨fun d s hs => if h : ∃ c, c ≠ w ∧ s ∈ (Chains.avoid c z t).obj d then
      P.app z t d s h.choose h.choose_spec.1 h.choose_spec.2
    else P.throughApp how htw hzo (W d s hs h).choose (W d s hs h).choose_spec.1
      (W d s hs h).choose_spec.2.1 d s, ?_, ?_⟩
  · intro d s hs c hc h
    have hex : ∃ c, c ≠ w ∧ s ∈ (Chains.avoid c z t).obj d := ⟨c, hc, h⟩
    change dite _ _ _ = _
    rw [dif_pos hex]
    exact P.app_congr z t d s _ c _ hc _ h
  · intro d s hs e hoe het hthr
    change dite _ _ _ = _
    by_cases hex : ∃ c, c ≠ w ∧ s ∈ (Chains.avoid c z t).obj d
    · rw [dif_pos hex]
      exact (P.throughApp_eq_app how htw hzo e hoe het s hthr _ _ _).symm
    · rw [dif_neg hex]
      exact P.throughApp_eq how htw hzo _ e _ _ hoe het s (W d s hs hex).choose_spec.2.2 hthr

/-- Let `B` be a simplicial set of chains of paths from `z` to `t` each of which avoids some
element other than `w` or passes through some element strictly between `o` and `t`.  There
is a map from `B` to the mapping object whose values are the values of the partial diagram on
the chains that avoid some element, and the composites of the values on the two halves on the
chains through an element strictly between `o` and `t`. -/
theorem exists_boxMap (B : (Chains z t).Subcomplex)
    (hB : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d), s ∈ B.obj d →
      (∃ c, c ≠ w ∧ s ∈ (Chains.avoid c z t).obj d) ∨
        ∃ e, o < e ∧ e < t ∧ s ∈ (Chains.through e z t).obj d) :
    ∃ g : (B : SSet.{v}) ⟶ sHom (obj z) (obj t),
      (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (hs : s ∈ B.obj d)
        (c : J) (hc : c ≠ w) (h : s ∈ (Chains.avoid c z t).obj d),
        g.app d ⟨s, hs⟩ = P.app z t d s c hc h) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (hs : s ∈ B.obj d)
        (e : J) (hoe : o < e) (het : e < t), s ∈ (Chains.through e z t).obj d →
        g.app d ⟨s, hs⟩ = P.throughApp how htw hzo e hoe het d s := by
  obtain ⟨val, h₁, h₂⟩ := P.exists_boxApp how htw hzo B hB
  refine ⟨{ app := fun d => ↾(fun s => val d s.1 s.2), naturality := ?_ },
    fun d s hs => h₁ d s hs, fun d s hs => h₂ d s hs⟩
  intro d d' θ
  ext ⟨s, hs⟩
  have key : val d' ((Chains z t).map θ s) (B.map θ hs) =
      (sHom (obj z) (obj t)).map θ (val d s hs) := by
    rcases hB d s hs with ⟨c, hc₁, hc⟩ | ⟨e, he₁, he₂, he⟩
    · exact (h₁ d' _ _ c hc₁ ((Chains.avoid c z t).map θ hc)).trans
        ((P.app_map z t θ s c _ hc).trans (congrArg _ (h₁ d s _ c hc₁ hc).symm))
    · exact (h₂ d' _ _ e he₁ he₂ ((Chains.through e z t).map θ he)).trans
        ((P.throughApp_map how htw hzo e he₁ he₂ θ s).trans
          (congrArg _ (h₂ d s _ e he₁ he₂ he).symm))
  exact key

include hzo in
/-- Let `B` be a simplicial set of chains of paths from `z` to `t`, each of which avoids some
element other than `w` or passes through some element strictly between `o` and `t`, such that
every map from `B` to the mapping object from `obj z` to `obj t` extends to all chains.  Then
there is a map on all chains that has the values of the partial diagram on the chains of `B`
that avoid some element other than `w`, and that is compatible with composition on the
composite chains in `B` at the elements strictly between `o` and `t`. -/
theorem exists_map_of_box (B : (Chains z t).Subcomplex)
    (hB : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d), s ∈ B.obj d →
      (∃ c, c ≠ w ∧ s ∈ (Chains.avoid c z t).obj d) ∨
        ∃ e, o < e ∧ e < t ∧ s ∈ (Chains.through e z t).obj d)
    (hext : ∀ g : (B : SSet.{v}) ⟶ sHom (obj z) (obj t),
      ∃ φ : Chains z t ⟶ sHom (obj z) (obj t), B.ι ≫ φ = g) :
    ∃ φ : Chains z t ⟶ sHom (obj z) (obj t),
      (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (c : J) (hc : c ≠ w)
        (h : s ∈ (Chains.avoid c z t).obj d), s ∈ B.obj d →
        φ.app d s = P.app z t d s c hc h) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (e : J) (hoe : o < e) (het : e < t) (s : (Chains z e).obj d)
        (u : (Chains e t).obj d), Chains.comp s u ∈ B.obj d → φ.app d (Chains.comp s u) =
          sComp (P.app z e d s t htw (Chains.mem_avoid_of_lt het _))
            (P.app e t d u o how (Chains.mem_avoid_of_gt hoe _)) := by
  obtain ⟨g, hg₁, hg₂⟩ := P.exists_boxMap how htw hzo B hB
  obtain ⟨φ, hφ⟩ := hext g
  have hφ' : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (hs : s ∈ B.obj d),
      φ.app d s = g.app d ⟨s, hs⟩ := by
    intro d s hs
    rw [← hφ]
    rfl
  refine ⟨φ, fun d s c hc h hs => ?_, fun d e hoe het s u hs => ?_⟩
  · rw [hφ' d s hs, hg₁ d s hs c hc h]
  · rw [hφ' d _ hs, hg₂ d _ hs e hoe het (Chains.comp_mem_through s u), throughApp_comp]

end HornDiagram

/-- For a functor `G` that is constant on edges, a map from the chains of paths from `z` to `t`
to a mapping object has all its values over `γ` as soon as its value on the path without
intermediate vertex lies over `γ`: every path contains this one. -/
theorem over_of_over_edge {z t : J} (hzt : z ≤ t) {obj : J → C} (G : C ⥤ D)
    (hG : IsConstantOnEdges G) (γ : G.obj (obj z) ⟶ G.obj (obj t))
    (φ : Chains z t ⟶ sHom (obj z) (obj t))
    (hφ : Over G γ (φ.app _ (Chains.edge z t hzt (op ⦋0⦌)))) (d : SimplexCategoryᵒᵖ)
    (s : (Chains z t).obj d) : Over G γ (φ.app d s) := by
  have h₀ : ∀ p : (Chains z t).obj (op ⦋0⦌), Over G γ (φ.app _ p) := by
    intro p
    have hsub : edgePath z t hzt ⟶ p.obj 0 :=
      ⟨⟨⟨Set.insert_subset_iff.2 ⟨(p.obj 0).left,
        Set.singleton_subset_iff.2 (p.obj 0).right⟩⟩⟩⟩
    have key := hG (φ.app _ (ComposableArrows.mk₁ hsub))
    have h1 : (sHom (obj z) (obj t)).δ 1 (φ.app _ (ComposableArrows.mk₁ hsub)) =
        φ.app _ (Chains.edge z t hzt (op ⦋0⦌)) :=
      (SSet.δ_naturality_apply φ (n := 0) 1 (ComposableArrows.mk₁ hsub)).symm.trans
        (congrArg _ (ComposableArrows.ext₀ rfl))
    have h0 : (sHom (obj z) (obj t)).δ 0 (φ.app _ (ComposableArrows.mk₁ hsub)) =
        φ.app _ p :=
      (SSet.δ_naturality_apply φ (n := 0) 0 (ComposableArrows.mk₁ hsub)).symm.trans
        (congrArg _ (ComposableArrows.ext₀ rfl))
    rw [h1, h0] at key
    rw [over_zero_iff, ← key]
    exact (over_zero_iff G γ _).1 hφ
  rw [over_iff_vertices]
  intro i
  rw [← NatTrans.naturality_apply φ]
  exact h₀ _

namespace HornDiagram

variable {z : J} {obj : J → C} (P : HornDiagram z obj)

/-- The partial diagram extends to a map on all chains of paths from `z` to `t`, when the
mapping object is a Kan complex: the map has the values of the partial diagram on the chains
that avoid some element, it is compatible with composition at the elements strictly between
`o` and `t`, and all its values lie over `γ` when all values of the partial diagram do. -/
theorem exists_longMap {o t : J} (hz : ∀ x, z ≤ x) (hzo : z < o) (hot : o < t)
    (ht : ∀ x, x ≤ t) (G : C ⥤ D) (hG : IsConstantOnEdges G)
    (γ : G.obj (obj z) ⟶ G.obj (obj t))
    (hγ : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (c : J) (hc : c ≠ z)
      (h : s ∈ (Chains.avoid c z t).obj d), Over G γ (P.app z t d s c hc h))
    [SSet.KanComplex (sHom (obj z) (obj t))] :
    ∃ φ : Chains z t ⟶ sHom (obj z) (obj t),
      (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (c : J) (hc : c ≠ z)
        (h : s ∈ (Chains.avoid c z t).obj d), φ.app d s = P.app z t d s c hc h) ∧
      (∀ (d : SimplexCategoryᵒᵖ) (e : J) (hoe : o < e) (het : e < t) (s : (Chains z e).obj d)
        (u : (Chains e t).obj d), φ.app d (Chains.comp s u) =
          sComp (P.app z e d s t (hzo.trans hot).ne' (Chains.mem_avoid_of_lt het _))
            (P.app e t d u o hzo.ne' (Chains.mem_avoid_of_gt hoe _))) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d), Over G γ (φ.app d s) := by
  obtain ⟨φ, hφ₁, hφ₂⟩ := P.exists_map_of_box hzo.ne' (hzo.trans hot).ne' hzo.le
    (Chains.box z o t)
    (fun d s hs => hs.imp (fun ⟨c, hc, _, h⟩ => ⟨c, hc.ne', h⟩) id)
    (fun g => Chains.exists_extension_of_box hzo hot g)
  have h₁ : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (c : J) (hc : c ≠ z)
      (h : s ∈ (Chains.avoid c z t).obj d), φ.app d s = P.app z t d s c hc h := by
    intro d s c hc h
    have hct : c ≠ t := fun hct => h 0 (hct ▸ (s.obj 0).right)
    exact hφ₁ d s c hc h
      (Or.inl ⟨c, lt_of_le_of_ne (hz c) hc.symm, lt_of_le_of_ne (ht c) hct, h⟩)
  refine ⟨φ, h₁, fun d e hoe het s u => hφ₂ d e hoe het s u
    (Or.inr ⟨e, hoe, het, Chains.comp_mem_through s u⟩), ?_⟩
  have hedge : Chains.edge z t (hz t) (op ⦋0⦌) ∈ (Chains.avoid o z t).obj (op ⦋0⦌) :=
    fun i hi => hi.elim hzo.ne' hot.ne
  refine over_of_over_edge (hz t) G hG γ φ ?_
  rw [h₁ _ _ o hzo.ne' hedge]
  exact hγ _ _ o hzo.ne' hedge

/-- A family of maps on all chains of paths, given by the partial diagram on the chains from
`a` to `b` for `b ≠ t` or `o < a`, and by two given maps on the chains from `z` to `t` and
from `o` to `t`. -/
theorem exists_app {o t : J} (hz : ∀ x, z ≤ x) (hzo : z < o) (hcov : ∀ x, z < x → o ≤ x)
    (hot : o < t) (ht : ∀ x, x ≤ t)
    (φ₀ : ∀ d : SimplexCategoryᵒᵖ, (Chains z t).obj d → (sHom (obj z) (obj t)).obj d)
    (φ₁ : ∀ d : SimplexCategoryᵒᵖ, (Chains o t).obj d → (sHom (obj o) (obj t)).obj d) :
    ∃ A : ∀ (a b : J) (d : SimplexCategoryᵒᵖ),
        (Chains a b).obj d → (sHom (obj a) (obj b)).obj d,
      (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d), A z t d s = φ₀ d s) ∧
      (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains o t).obj d), A o t d s = φ₁ d s) ∧
      (∀ (a b : J) (hb : b ≠ t) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d),
        A a b d s = P.app a b d s t (hzo.trans hot).ne'
          (Chains.mem_avoid_of_lt (lt_of_le_of_ne (ht b) hb) s)) ∧
      ∀ (a : J) (ha : o < a) (d : SimplexCategoryᵒᵖ) (s : (Chains a t).obj d),
        A a t d s = P.app a t d s o hzo.ne' (Chains.mem_avoid_of_gt ha s) := by
  classical
  refine ⟨fun a b d s => if hb : b = t then
      (if ha : a = z then by subst ha hb; exact φ₀ d s
      else if ha' : a = o then by subst ha' hb; exact φ₁ d s
      else P.app a b d s o hzo.ne' (Chains.mem_avoid_of_gt
        (lt_of_le_of_ne (hcov a (lt_of_le_of_ne (hz a) (Ne.symm ha))) (Ne.symm ha')) s))
    else P.app a b d s t (hzo.trans hot).ne'
      (Chains.mem_avoid_of_lt (lt_of_le_of_ne (ht b) hb) s), ?_, ?_, ?_, ?_⟩
  · intro d s
    change dite _ _ _ = _
    rw [dif_pos rfl, dif_pos rfl]
  · intro d s
    change dite _ _ _ = _
    rw [dif_pos rfl, dif_neg hzo.ne', dif_pos rfl]
  · intro a b hb d s
    change dite _ _ _ = _
    rw [dif_neg hb]
  · intro a ha d s
    change dite _ _ _ = _
    rw [dif_pos rfl, dif_neg (hzo.trans ha).ne', dif_neg ha.ne']

end HornDiagram

/-- Let `J` be a linear order with least element `z`, covered by `o`, and greatest element
`t > o`.  A partial coherent diagram on the chains of paths that avoid some element other than
`z` extends to a coherent diagram with the values `φ₀` on the chains from `z` to `t` and `φ₁` on
the chains from `o` to `t`, if these maps have the values of the partial diagram on the chains
that avoid some element, are compatible with composition at the elements strictly between `o`
and `t`, and the value of `φ₀` on the composite of the path from `z` to `o` and a chain is the
composite of the morphism from `z` to `o` and the value of `φ₁`. -/
theorem HornDiagram.exists_diagram_with_maps {z o t : J} (hz : ∀ x, z ≤ x) (hzo : z < o)
    (hcov : ∀ x, z < x → o ≤ x) (hot : o < t) (ht : ∀ x, x ≤ t) {obj : J → C}
    (P : HornDiagram z obj)
    (φ₀ : Chains z t ⟶ sHom (obj z) (obj t)) (φ₁ : Chains o t ⟶ sHom (obj o) (obj t))
    (hφ₀a : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (c : J) (hc : c ≠ z)
      (h : s ∈ (Chains.avoid c z t).obj d), φ₀.app d s = P.app z t d s c hc h)
    (hφ₀c : ∀ (d : SimplexCategoryᵒᵖ) (e : J) (hoe : o < e) (het : e < t)
      (s : (Chains z e).obj d) (u : (Chains e t).obj d), φ₀.app d (Chains.comp s u) =
        sComp (P.app z e d s t (hzo.trans hot).ne' (Chains.mem_avoid_of_lt het _))
          (P.app e t d u o hzo.ne' (Chains.mem_avoid_of_gt hoe _)))
    (hφ₁e : ∀ (d : SimplexCategoryᵒᵖ) (u : (Chains o t).obj d),
      sComp (P.app z o d (Chains.edge z o hzo.le d) t (hzo.trans hot).ne'
        (Chains.mem_avoid_of_lt hot _)) (φ₁.app d u) =
        φ₀.app d (Chains.comp (Chains.edge z o hzo.le d) u))
    (hφ₁a : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains o t).obj d) (c : J) (hc : c ≠ z)
      (h : s ∈ (Chains.avoid c o t).obj d), φ₁.app d s = P.app o t d s c hc h)
    (hφ₁c : ∀ (d : SimplexCategoryᵒᵖ) (e : J) (hoe : o < e) (het : e < t)
      (s : (Chains o e).obj d) (u : (Chains e t).obj d), φ₁.app d (Chains.comp s u) =
        sComp (P.app o e d s t (hzo.trans hot).ne' (Chains.mem_avoid_of_lt het _))
          (P.app e t d u o hzo.ne' (Chains.mem_avoid_of_gt hoe _))) :
    ∃ F : Diagram obj, F.Extends P ∧
      (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d), F.app z t d s = φ₀.app d s) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (u : (Chains o t).obj d), F.app o t d u = φ₁.app d u := by
  have htz : t ≠ z := (hzo.trans hot).ne'
  have hoz : o ≠ z := hzo.ne'
  obtain ⟨A, hA₁, hA₂, hA₃, hA₄⟩ := P.exists_app hz hzo hcov hot ht (fun d => φ₀.app d)
    (fun d => φ₁.app d)
  have hcase' : ∀ a : J, z = a ∨ o = a ∨ o < a := by
    intro a
    rcases eq_or_lt_of_le (hz a) with h | h
    · exact Or.inl h
    · exact Or.inr (eq_or_lt_of_le (hcov a h))
  have hcase : ∀ a b : J, b ≠ t ∨ (t = b ∧ (z = a ∨ o = a ∨ o < a)) := by
    intro a b
    by_cases hb : b = t
    · exact Or.inr ⟨hb.symm, hcase' a⟩
    · exact Or.inl hb
  have hmap : ∀ (a b : J) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (s : (Chains a b).obj d),
      A a b d' ((Chains a b).map θ s) = (sHom (obj a) (obj b)).map θ (A a b d s) := by
    intro a b d d' θ s
    rcases hcase a b with hb | ⟨rfl, rfl | rfl | ha⟩
    · rw [hA₃ a b hb, hA₃ a b hb]
      exact P.app_map a b θ s t htz _
    · rw [hA₁, hA₁]
      exact NatTrans.naturality_apply φ₀ θ s
    · rw [hA₂, hA₂]
      exact NatTrans.naturality_apply φ₁ θ s
    · rw [hA₄ a ha, hA₄ a ha]
      exact P.app_map a _ θ s o hoz _
  have hid : ∀ (a : J) (d : SimplexCategoryᵒᵖ), A a a d (Chains.id a d) = sId (obj a) d := by
    intro a d
    by_cases ha : a = t
    · obtain rfl : t = a := ha.symm
      rw [hA₄ t hot]
      exact P.app_id t d o hoz _
    · rw [hA₃ a a ha]
      exact P.app_id a d t htz _
  have hcomp : ∀ (a e b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a e).obj d)
      (u : (Chains e b).obj d),
      A a b d (Chains.comp s u) = sComp (A a e d s) (A e b d u) := by
    intro a e b d s u
    have hae : a ≤ e := Chains.le_of_chain s
    have heb : e ≤ b := Chains.le_of_chain u
    by_cases hb : b = t
    swap
    · have he : e ≠ t := fun h => hb (le_antisymm (ht b) (h ▸ heb))
      rw [hA₃ a b hb, hA₃ a e he, hA₃ e b hb]
      exact P.app_comp a e b d s u t htz _ _ _
    obtain rfl : t = b := hb.symm
    by_cases he : e = t
    · obtain rfl : t = e := he.symm
      obtain rfl := Chains.eq_id u
      rw [Chains.comp_id, hid, sComp_id]
    have het : e < t := lt_of_le_of_ne (ht e) he
    rcases hcase' a with rfl | rfl | ha
    · rcases hcase' e with rfl | rfl | hoe
      · obtain rfl := Chains.eq_id s
        rw [Chains.id_comp, hid, sId_comp]
      · obtain rfl := Chains.eq_edge hzo.le hcov s
        rw [hA₁, hA₃ z o he, hA₂]
        exact (hφ₁e d u).symm
      · rw [hA₁, hA₃ z e he, hA₄ e hoe]
        exact hφ₀c d e hoe het s u
    · rcases hcase' e with rfl | rfl | hoe
      · exact absurd hae (not_le_of_gt hzo)
      · obtain rfl := Chains.eq_id s
        rw [Chains.id_comp, hid, sId_comp]
      · rw [hA₂, hA₃ o e he, hA₄ e hoe]
        exact hφ₁c d e hoe het s u
    · have hoe : o < e := ha.trans_le hae
      rw [hA₄ a ha, hA₃ a e he, hA₄ e hoe]
      exact P.app_comp' s u o t o hoz htz hoz _ _ _
  have hext : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d) (c : J)
      (hc : c ≠ z) (h : s ∈ (Chains.avoid c a b).obj d), A a b d s = P.app a b d s c hc h := by
    intro a b d s c hc h
    rcases hcase a b with hb | ⟨rfl, rfl | rfl | ha⟩
    · rw [hA₃ a b hb]
      exact P.app_congr a b d s t c htz hc _ h
    · rw [hA₁]
      exact hφ₀a d s c hc h
    · rw [hA₂]
      exact hφ₁a d s c hc h
    · rw [hA₄ a ha]
      exact P.app_congr a t d s o c hoz hc _ h
  exact ⟨⟨A, hmap, hid, hcomp⟩, hext, hA₁, hA₂⟩

/-- Let `J` be a linear order with least element `z`, covered by `o`, and greatest element
`t > o`.  A partial coherent diagram on the chains of paths that avoid some element other than
`z`, lying over a family of morphisms `T a b`, extends to a coherent diagram lying over the
same family as soon as two maps are given: a map `φ₀` on the chains from `z` to `t` and a map
`φ₁` on the chains from `o` to `t`, both with the values of the partial diagram on the chains
that avoid some element, both compatible with composition at the elements strictly between
`o` and `t`, and such that the value of `φ₀` on the composite of the path from `z` to `o` and a
chain is the composite of the morphism from `z` to `o` and the value of `φ₁`. -/
theorem HornDiagram.exists_diagram_of_maps {z o t : J} (hz : ∀ x, z ≤ x) (hzo : z < o)
    (hcov : ∀ x, z < x → o ≤ x) (hot : o < t) (ht : ∀ x, x ≤ t) {obj : J → C}
    (P : HornDiagram z obj) (G : C ⥤ D)
    (T : ∀ a b : J, a ≤ b → (G.obj (obj a) ⟶ G.obj (obj b)))
    (hP : ∀ (a b : J) (hab : a ≤ b) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d) (c : J)
      (hc : c ≠ z) (h : s ∈ (Chains.avoid c a b).obj d), Over G (T a b hab) (P.app a b d s c hc h))
    (φ₀ : Chains z t ⟶ sHom (obj z) (obj t)) (φ₁ : Chains o t ⟶ sHom (obj o) (obj t))
    (hφ₀a : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (c : J) (hc : c ≠ z)
      (h : s ∈ (Chains.avoid c z t).obj d), φ₀.app d s = P.app z t d s c hc h)
    (hφ₀c : ∀ (d : SimplexCategoryᵒᵖ) (e : J) (hoe : o < e) (het : e < t)
      (s : (Chains z e).obj d) (u : (Chains e t).obj d), φ₀.app d (Chains.comp s u) =
        sComp (P.app z e d s t (hzo.trans hot).ne' (Chains.mem_avoid_of_lt het _))
          (P.app e t d u o hzo.ne' (Chains.mem_avoid_of_gt hoe _)))
    (hφ₀o : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d),
      Over G (T z t (hz t)) (φ₀.app d s))
    (hφ₁o : ∀ (d : SimplexCategoryᵒᵖ) (u : (Chains o t).obj d),
      Over G (T o t hot.le) (φ₁.app d u))
    (hφ₁e : ∀ (d : SimplexCategoryᵒᵖ) (u : (Chains o t).obj d),
      sComp (P.app z o d (Chains.edge z o hzo.le d) t (hzo.trans hot).ne'
        (Chains.mem_avoid_of_lt hot _)) (φ₁.app d u) =
        φ₀.app d (Chains.comp (Chains.edge z o hzo.le d) u))
    (hφ₁a : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains o t).obj d) (c : J) (hc : c ≠ z)
      (h : s ∈ (Chains.avoid c o t).obj d), φ₁.app d s = P.app o t d s c hc h)
    (hφ₁c : ∀ (d : SimplexCategoryᵒᵖ) (e : J) (hoe : o < e) (het : e < t)
      (s : (Chains o e).obj d) (u : (Chains e t).obj d), φ₁.app d (Chains.comp s u) =
        sComp (P.app o e d s t (hzo.trans hot).ne' (Chains.mem_avoid_of_lt het _))
          (P.app e t d u o hzo.ne' (Chains.mem_avoid_of_gt hoe _))) :
    ∃ F : Diagram obj, F.Extends P ∧
      ∀ (a b : J) (hab : a ≤ b) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d),
        Over G (T a b hab) (F.app a b d s) := by
  obtain ⟨F, hF, hF₀, hF₁⟩ := P.exists_diagram_with_maps hz hzo hcov hot ht φ₀ φ₁ hφ₀a hφ₀c
    hφ₁e hφ₁a hφ₁c
  refine ⟨F, hF, fun a b hab d s => ?_⟩
  rcases eq_or_ne b t with hb | hb
  swap
  · rw [hF a b d s t (hzo.trans hot).ne' (Chains.mem_avoid_of_lt (lt_of_le_of_ne (ht b) hb) s)]
    exact hP a b hab d s t _ _
  subst b
  rcases eq_or_lt_of_le (hz a) with rfl | ha
  · rw [hF₀]
    exact hφ₀o d s
  rcases eq_or_lt_of_le (hcov a ha) with rfl | ha
  · rw [hF₁]
    exact hφ₁o d s
  · rw [hF a t d s o hzo.ne' (Chains.mem_avoid_of_gt ha s)]
    exact hP a t hab d s o _ _

/-- Let `J` be a linear order with least element `z`, covered by `o`, and greatest element
`t > o`.  A partial coherent diagram on the chains of paths that avoid some element other than
`z`, lying over a compatible family of morphisms `T a b` for a functor `G` that is constant on
edges, extends to a coherent diagram lying over the same family, provided that its morphism
from `z` to `o` is strictly coCartesian and the mapping object from `obj z` to `obj t` is a Kan
complex. -/
theorem HornDiagram.exists_diagram {z o t : J} (hz : ∀ x, z ≤ x) (hzo : z < o)
    (hcov : ∀ x, z < x → o ≤ x) (hot : o < t) (ht : ∀ x, x ≤ t) {obj : J → C}
    (P : HornDiagram z obj) (G : C ⥤ D) (hG : IsConstantOnEdges G)
    (T : ∀ a b : J, a ≤ b → (G.obj (obj a) ⟶ G.obj (obj b)))
    (hT : ∀ (a c b : J) (h₁ : a ≤ c) (h₂ : c ≤ b), T a c h₁ ≫ T c b h₂ = T a b (h₁.trans h₂))
    (hP : ∀ (a b : J) (hab : a ≤ b) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d) (c : J)
      (hc : c ≠ z) (h : s ∈ (Chains.avoid c a b).obj d), Over G (T a b hab) (P.app a b d s c hc h))
    [SSet.KanComplex (sHom (obj z) (obj t))]
    (hstrict : IsStrictlyCoCartesian G ((homEquiv' (obj z) (obj o)).symm
      (P.app z o (op ⦋0⦌) (Chains.edge z o hzo.le _) t (hzo.trans hot).ne'
        (fun _ h => by
          rcases h with h | h
          · exact (hzo.trans hot).ne' h
          · exact hot.ne' h)))) :
    ∃ F : Diagram obj, F.Extends P ∧
      ∀ (a b : J) (hab : a ≤ b) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d),
        Over G (T a b hab) (F.app a b d s) := by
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
      (Chains.edge z o hzo.le _) t htz (Chains.mem_avoid_of_lt hot _))) = T z o hzo.le :=
    (over_zero_iff G _ _).1 (hP z o hzo.le _ _ t htz _)
  obtain ⟨φ₀, hφ₀a, hφ₀c, hφ₀o⟩ := P.exists_longMap hz hzo hot ht G hG (T z t (hz t))
    (fun d s c hc h => hP z t (hz t) d s c hc h)
  obtain ⟨φ₁, hφ₁o, hφ₁c⟩ := hstrict.exists_lift_edge_comp hzo.le (T o t hot.le) φ₀
    (fun d s => by
      rw [hGe, hT]
      exact hφ₀o d s)
  refine HornDiagram.exists_diagram_of_maps hz hzo hcov hot ht P G T hP φ₀ φ₁ hφ₀a hφ₀c hφ₀o
    hφ₁o (fun d u => by rw [← hE, hφ₁c]) (fun d s c hc h => ?_) (fun d e hoe het s u => ?_)
  · have hco : c ≠ o := fun hco => h 0 (hco ▸ (s.obj 0).left)
    have hedge : Chains.edge z o hzo.le d ∈ (Chains.avoid c z o).obj d :=
      fun i hi => hi.elim hc hco
    refine hstrict.eq_of_sComp_eq (hφ₁o d s) (hP o t hot.le d s c hc h) ?_
    rw [hφ₁c, hE, hφ₀a d _ c hc (Chains.comp_mem_avoid hedge h)]
    exact P.app_comp' _ _ c t c hc htz hc _ _ _
  · have hae : o ≤ e := hoe.le
    have hov : Over G (T o t hot.le) (sComp (P.app o e d s t htz
        (Chains.mem_avoid_of_lt het s)) (P.app e t d u o hoz
        (Chains.mem_avoid_of_gt hoe u))) := by
      rw [← hT o e t hae (ht e)]
      exact (hP o e hae d s t htz _).sComp (hP e t (ht e) d u o hoz _)
    refine hstrict.eq_of_sComp_eq (hφ₁o d _) hov ?_
    rw [hφ₁c, hE, ← sComp_assoc, ← P.app_comp' (Chains.edge z o hzo.le d) s t t t htz htz
      htz (Chains.mem_avoid_of_lt het _) _ _, ← Chains.comp_assoc]
    exact hφ₀c d e hoe het _ u

end CoherentNerve
