/-
The homotopy groups of the classifying space of a categorical group.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.HomotopyGroups
import Canon.Lemmas.FurtherNotions.CategoricalGroupNerve.Boundary
import Canon.Lemmas.FurtherNotions.CategoricalGroupNerve.Kan

/-!
# The homotopy groups of the classifying space of a categorical group

The realisation `|BK|` of the nerve of a categorical group `K` is connected, and at every vertex

* `FurtherNotions.CategoricalGroupNerve.nonempty_pi_one_mulEquiv`: `π₁` is the group of
  isomorphism classes of objects of `K`;
* `FurtherNotions.CategoricalGroupNerve.nonempty_pi_two_mulEquiv`: `π₂` is the group of
  automorphisms of the unit object;
* `FurtherNotions.CategoricalGroupNerve.subsingleton_pi`: the higher groups are trivial.
-/

noncomputable section

universe v u

namespace FurtherNotions.CategoricalGroupNerve

open CategoryTheory MonoidalCategory IsCategoricalGroup Simplicial SSet
open FurtherTheory.FourthInvariant
open scoped Topology

attribute [local instance] kanComplex_classifyingSSet

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K]

variable (K) in
/-- **The classifying space of a categorical group is connected.** -/
theorem pathConnectedSpace : PathConnectedSpace (toTop.obj (classifyingSSet K)) := by
  let c : SimplexCone K (Fin 1) := { vertex _ := 𝟙_ K, edge _ _ _ := ⟨𝟙_ K, (λ_ _).hom⟩ }
  exact pathConnectedSpace_toTop (v := c.base) fun w =>
    let ⟨x, hv, hw, _⟩ := exists_edge c.base w (𝟙_ K)
    ⟨x, hv, hw⟩

variable (v : (classifyingSSet K) _⦋0⦌)

/-- The degenerate simplex of dimension zero at a vertex is the vertex. -/
theorem constSimplex_zero : constSimplex v 0 = v := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by ext i; fin_cases i; rfl
  rw [constSimplex, h, op_id]
  exact ConcreteCategory.congr_hom ((classifyingSSet K).map_id _) v

/-- **The fundamental group is the group of isomorphism classes of objects.** -/
theorem nonempty_pi_one_mulEquiv :
    Nonempty (π_ 1 (toTop.obj (classifyingSSet K)) (realizationPoint v) ≃* Skeleton K) := by
  let : Group (Skeleton K) := groupOfIsUnit IsCategoricalGroup.isUnit_skeleton
  refine SSet.nonempty_pi_mulEquiv (n := 0) (v := v)
    (fun s => toSkeleton (Simplex.edge s.1 0 1 (by decide))) (fun g => ?_)
    (fun y _ ⟨a, _⟩ ⟨b, _⟩ ⟨c, _⟩ ha hb hc => ?_) fun s hs => ?_
  · obtain ⟨E, rfl⟩ := Quotient.exists_rep g
    obtain ⟨x, h₁, h₀, rfl⟩ := exists_edge v v E
    refine ⟨⟨x, fun i => ?_⟩, rfl⟩
    rw [constSimplex_zero]
    fin_cases i
    exacts [h₀, h₁]
  · subst ha hb hc
    let e := asIso (Simplex.triangle (K := K) (ι := Fin 3) y (i := 0) (j := 1) (l := 2) (by decide)
      (by decide))
    exact (Skeleton.toSkeleton_tensorObj _ _).symm.trans (Quotient.sound ⟨e⟩)
  · obtain ⟨e⟩ : Nonempty (Simplex.edge s.1 0 1 (by decide) ≅ 𝟙_ K) := Quotient.exact hs
    obtain ⟨y, h₂, h₀, h₁, -⟩ := exists_triangle (a := s.1) (b := constSimplex v 1)
      (c := constSimplex v 1) ((s.2 1).trans (δ_constSimplex v _).symm)
      ((s.2 0).trans (δ_constSimplex v _).symm) rfl (e.hom ▷ _ ≫ (λ_ _).hom)
    refine ⟨y, h₂, fun i hi => ?_⟩
    fin_cases i
    exacts [h₀, h₁, (hi rfl).elim]

/-- **The homotopy groups above the second are trivial.** -/
theorem subsingleton_pi {n : ℕ} (hn : 3 ≤ n) :
    Subsingleton (π_ n (toTop.obj (classifyingSSet K)) (realizationPoint v)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  refine subsingleton_pi_of_forall_sphere (v := v) (n := m + 2) fun s hs =>
    eq_of_pullback fun f => ?_
  refine (hs.map_eq (SimplexCategory.mkHom f) fun h => ?_).trans
    (map_constSimplex v (SimplexCategory.mkHom f)).symm
  have := Fintype.card_le_of_surjective _ h
  simp at this
  omega

section Second

variable {v}

/-- In a tetrahedron all of whose edges are one object the triangles are associative. -/
theorem assoc_of_edge_eq (y : Simplex K (Fin 4)) {E : K} (hE : ∀ i j p, y.edge i j p = E)
    {a b c d : E ⊗ E ⟶ E}
    (ha : HEq (y.triangle (i := 0) (j := 1) (l := 2) (by decide) (by decide)) a)
    (hb : HEq (y.triangle (i := 0) (j := 2) (l := 3) (by decide) (by decide)) b)
    (hc : HEq (y.triangle (i := 0) (j := 1) (l := 3) (by decide) (by decide)) c)
    (hd : HEq (y.triangle (i := 1) (j := 2) (l := 3) (by decide) (by decide)) d) :
    a ▷ E ≫ b = (α_ E E E).hom ≫ E ◁ d ≫ c := by
  have h := y.triangle_assoc (i := 0) (j := 1) (l := 2) (m := 3) (by decide) (by decide) (by decide)
  obtain ⟨e, t, _, _⟩ := y
  obtain rfl : e = fun _ _ _ => E := funext fun i => funext fun j => funext fun p => hE i j p
  rw [← eq_of_heq ha, ← eq_of_heq hb, ← eq_of_heq hc, ← eq_of_heq hd]
  exact h

/-- The edges of a sphere of dimension two are the degenerate edge at its vertex. -/
theorem edge_eq_of_isSphere {s : (classifyingSSet K) _⦋2⦌} (hs : IsSphere v s) (i j : Fin 3)
    (p : i ≤ j) : Simplex.edge s i j p = Simplex.edge v 0 0 le_rfl := by
  refine congrArg (fun z : (classifyingSSet K) _⦋1⦌ => Simplex.edge z 0 1 (by decide))
    (hs.map_eq (SimplexCategory.mkHom ⟨![i, j], Fin.monotone_iff_le_succ.2 fun s => ?_⟩)
      fun h => ?_)
  · fin_cases s
    exact p
  · simpa using Fintype.card_le_of_surjective _ h

/-- The triangle of a sphere is the degenerate one followed by an automorphism of the edge. -/
theorem exists_twist {s : (classifyingSSet K) _⦋2⦌} (hs : IsSphere v s) :
    ∃ a : Aut (Simplex.edge v 0 0 le_rfl),
      HEq (Simplex.triangle s (i := 0) (j := 1) (l := 2) (by decide) (by decide))
        (Simplex.triangle v (le_refl 0) (le_refl 0) ≫ a.inv) := by
  have key {X Y Z W : K} (hX : X = W) (hY : Y = W) (hZ : Z = W) (f : X ⊗ Y ⟶ Z) (g : W ⊗ W ⟶ W) :
      ∃ a : Aut W, HEq f (g ≫ a.inv) := by
    subst hX hY hZ
    exact ⟨(asIso (inv g ≫ f)).symm, by simp⟩
  exact key (edge_eq_of_isSphere hs 0 1 (by decide)) (edge_eq_of_isSphere hs 1 2 (by decide))
    (edge_eq_of_isSphere hs 0 2 (by decide)) _ _

/-- The automorphism of the degenerate edge that a sphere of dimension two gives. -/
def twist (s : {s : (classifyingSSet K) _⦋2⦌ // IsSphere v s}) : Aut (Simplex.edge v 0 0 le_rfl) :=
  (exists_twist s.2).choose

/-- It is the only one that gives the triangle of the sphere. -/
theorem twist_eq {s : {s : (classifyingSSet K) _⦋2⦌ // IsSphere v s}}
    {a : Aut (Simplex.edge v 0 0 le_rfl)}
    (h : HEq (Simplex.triangle s.1 (i := 0) (j := 1) (l := 2) (by decide) (by decide))
      (Simplex.triangle v (le_refl 0) (le_refl 0) ≫ a.inv)) : twist s = a := by
  have := eq_of_heq ((exists_twist s.2).choose_spec.symm.trans h)
  rw [cancel_epi] at this
  exact Iso.ext_inv this

/-- Over a tetrahedron with a degenerate face the automorphisms multiply. -/
theorem twist_mul {y : (classifyingSSet K) _⦋3⦌} (h₀ : (classifyingSSet K).δ 0 y = constSimplex v 2)
    (h₁ : IsSphere v ((classifyingSSet K).δ 1 y)) (h₂ : IsSphere v ((classifyingSSet K).δ 2 y))
    (h₃ : IsSphere v ((classifyingSSet K).δ 3 y)) :
    twist ⟨_, h₃⟩ * twist ⟨_, h₁⟩ = twist ⟨_, h₂⟩ := by
  have hf (k : Fin 4) : IsSphere v ((classifyingSSet K).δ k y) := by
    fin_cases k
    exacts [h₀ ▸ isSphere_constSimplex v 1, h₁, h₂, h₃]
  have he (i j : Fin 4) (p : i ≤ j) : Simplex.edge y i j p = Simplex.edge v 0 0 le_rfl := by
    obtain ⟨k, hi, hj⟩ := (by decide : ∀ i j : Fin 4, ∃ k, i ≠ k ∧ j ≠ k) i j
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
    exact edge_eq_of_isSphere (hf k) i j (Fin.succAbove_le_succAbove_iff.1 p)
  have h : (Simplex.triangle v (le_refl 0) (le_refl 0) ≫ (twist ⟨_, h₃⟩).inv) ▷ _ ≫
      Simplex.triangle v (le_refl 0) (le_refl 0) ≫ (twist ⟨_, h₁⟩).inv = (α_ _ _ _).hom ≫
        _ ◁ Simplex.triangle v (le_refl 0) (le_refl 0) ≫
          Simplex.triangle v (le_refl 0) (le_refl 0) ≫ (twist ⟨_, h₂⟩).inv :=
    assoc_of_edge_eq y he (exists_twist h₃).choose_spec (exists_twist h₁).choose_spec
      (exists_twist h₂).choose_spec (congr_arg_heq (fun z : (classifyingSSet K) _⦋2⦌ =>
        Simplex.triangle z (i := 0) (j := 1) (l := 2) (by decide) (by decide)) h₀)
  obtain ⟨ε, hε⟩ := exists_unitEdge v 0
  have hn (f : Simplex.edge v 0 0 le_rfl ⟶ Simplex.edge v 0 0 le_rfl) :
      f ▷ _ ≫ Simplex.triangle v (le_refl 0) (le_refl 0) =
        Simplex.triangle v (le_refl 0) (le_refl 0) ≫ f := by
    rw [hε, unitEdgeLeft_self, whiskerRight_comp_unitEdgeRight]
  rw [comp_whiskerRight, Category.assoc, reassoc_of% hn,
    reassoc_of% Simplex.triangle_assoc v (le_refl 0) (le_refl 0) (le_refl 0), cancel_epi,
    cancel_epi, cancel_epi] at h
  exact Iso.ext_inv h

/-- A sphere of dimension two with the trivial automorphism is degenerate. -/
theorem eq_constSimplex_of_twist_eq_one {s : {s : (classifyingSSet K) _⦋2⦌ // IsSphere v s}}
    (h : twist s = 1) : s.1 = constSimplex v 2 := by
  refine Simplex.ext_triangle
    (funext fun i => funext fun j => funext fun p => edge_eq_of_isSphere s.2 i j p)
    fun {i j l} p q => ?_
  obtain ⟨rfl, rfl, rfl⟩ | hf := (by decide : ∀ i j l : Fin 3, i ≤ j → j ≤ l →
    (i = 0 ∧ j = 1 ∧ l = 2) ∨ ¬ Function.Surjective ![i, j, l]) i j l p q
  · refine (exists_twist s.2).choose_spec.trans (heq_of_eq ?_)
    change _ ≫ (twist s).inv = _
    rw [h]
    exact Category.comp_id _
  · exact congr_arg_heq (fun z : (classifyingSSet K) _⦋2⦌ =>
      Simplex.triangle z (i := 0) (j := 1) (l := 2) (by decide) (by decide))
      (s.2.map_eq (SimplexCategory.mkHom ⟨![i, j, l], Fin.monotone_iff_le_succ.2 fun s => by
        fin_cases s; exacts [p, q]⟩) hf)

end Second

/-- **The second homotopy group is the group of automorphisms of the unit object.** -/
theorem nonempty_pi_two_mulEquiv :
    Nonempty (π_ 2 (toTop.obj (classifyingSSet K)) (realizationPoint v) ≃* Aut (𝟙_ K)) := by
  obtain ⟨ε, -⟩ := exists_unitEdge v 0
  refine (SSet.nonempty_pi_mulEquiv (n := 1) (v := v) twist (fun a => ?_)
    (fun y hy ⟨a, ha'⟩ ⟨b, hb'⟩ ⟨c, hc'⟩ ha hb hc => ?_) fun s hs => ?_).map
      fun e => e.trans ε.conjAut
  · obtain ⟨y, h₂, h₀, h₁, h⟩ := exists_triangle (a := constSimplex v 1) (b := constSimplex v 1)
      (c := constSimplex v 1) rfl ((δ_constSimplex v _).trans (δ_constSimplex v _).symm) rfl
      (Simplex.triangle v (le_refl 0) (le_refl 0) ≫ a.inv)
    exact ⟨⟨y, fun i => by fin_cases i; exacts [h₀, h₁, h₂]⟩, twist_eq h⟩
  · subst ha hb hc
    exact twist_mul (hy 0 (by decide)) hb' hc' ha'
  · exact ⟨constSimplex v 3, (δ_constSimplex v _).trans (eq_constSimplex_of_twist_eq_one hs).symm,
      fun i _ => δ_constSimplex v i⟩

end FurtherNotions.CategoricalGroupNerve

end
