import Canon.Lemmas.InfinityCat.DualWords.CellReading

/-!
# The cells of an adjunction, read over `Δᵒᵖ`

A 4-simplex of a bisimplicial space that presents an adjunction is read as objects and arrows over
the objects of `Δᵒᵖ`: the unit, the counit, their whiskerings and the two triangle identities.

## Main definitions and results

* `Supplements.CellReading.DualCells`: the arrows and the equations between them.
* `Supplements.CellReading.nonempty_dualCells`: a 4-simplex that presents an adjunction has them.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat InfinityCat InfinityCat.DualWords
open InfinityCat.HomotopyAction (ordinal)
open SimplexCategory (δ σ)

noncomputable section

namespace Supplements.CellReading

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {𝒜 : Type w} [Category.{v} 𝒜]
  {hY : ∀ k, IsSegalSpace (Y.obj k)} {q : 𝒜 ⥤ (DeltaN.{u} 1)ᵒᵖ} (R : CellReading hY q)

/-- A vertex of the 4-simplex. -/
abbrev vertex (a : Fin 5) : (⦋0⦌ : SimplexCategory) ⟶ ⦋4⦌ :=
  SimplexCategory.const _ _ a

/-- An edge of the 4-simplex. -/
abbrev edge (a b : Fin 5) : (⦋1⦌ : SimplexCategory) ⟶ ⦋4⦌ :=
  SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left

/-- A triangle of the 4-simplex. -/
abbrev triangle (a b c : Fin 5) : (⦋2⦌ : SimplexCategory) ⟶ ⦋4⦌ :=
  SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left le_sup_left

section Over

variable {N : ℕ} (ω : ((Y _⦋N⦌) _⦋0⦌) _⦋0⦌)

/-- An arrow over an identity between two parts of a simplex. -/
abbrev Over {m : ℕ} (θ θ' : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌) : Type v :=
  {f : R.part ω θ ⟶ R.part ω θ' // q.IsHomLift (𝟙 (ordinal m)) f}

variable {R ω}

instance {m : ℕ} {θ θ' : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌} (f : R.Over ω θ θ') :
    q.IsHomLift (𝟙 (ordinal m)) f.1 :=
  f.2

variable (R)

/-- The arrow of an arrow between two parts, over an identity. -/
def over {m : ℕ} {θ θ' : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌} (u : HoArrow (Y _⦋m⦌))
    (hs : u.src = (sub hY ω θ).point) (ht : u.tgt = (sub hY ω θ').point) : R.Over ω θ θ' :=
  ⟨R.cell u hs ht, inferInstance⟩

/-- An arrow with an identity as face. -/
theorem cell_face_id {m n : ℕ} {θ θ₁ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌}
    {θ' : (⦋n⦌ : SimplexCategory) ⟶ ⦋N⦌} {g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌}
    {u : HoArrow (Y _⦋m⦌)} (hu : u.map (Y.map g.op) = HoArrow.id (sub hY ω θ').point)
    (hs : u.src = (sub hY ω θ).point) (ht : u.tgt = (sub hY ω θ₁).point) (h₁ : g ≫ θ₁ = θ')
    (h : g ≫ θ = θ') : R.cell u hs ht ≫ R.face g h₁ = R.face g h :=
  (R.cell_face hu hs ht h₁ h rfl rfl).trans
    ((congrArg (_ ≫ ·) (R.cell_id rfl _ _)).trans (Category.comp_id _))

/-- The faces of inverse arrows are inverse. -/
theorem cell_map_comp {m n : ℕ} {θ θ₁ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌}
    {θ' θ₁' : (⦋n⦌ : SimplexCategory) ⟶ ⦋N⦌} {g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌}
    {u u' : HoArrow (Y _⦋m⦌)} {x : ((Y _⦋m⦌) _⦋0⦌) _⦋0⦌}
    (hu : HoArrow.IsComposite u u' (HoArrow.id x)) (hs : u.src = (sub hY ω θ).point)
    (ht : u.tgt = (sub hY ω θ₁).point) (hs' : u'.src = (sub hY ω θ₁).point)
    (ht' : u'.tgt = (sub hY ω θ).point) (h : g ≫ θ = θ') (h₁ : g ≫ θ₁ = θ₁') :
    R.cell (u.map (Y.map g.op)) (src_map hs h) (tgt_map ht h₁) ≫
      R.cell (u'.map (Y.map g.op)) (src_map hs' h₁) (tgt_map ht' h) = 𝟙 _ := by
  have e : (HoArrow.id x).map (Y.map g.op) = HoArrow.id (sub hY ω θ').point := by
    rw [HoArrow.map_id_arrow, ← map_sub (hY := hY) h, show x = (sub hY ω θ).point from
      hu.endpoints.2.1.trans hs]
    rfl
  have := hu.map (Y.map g.op)
  rw [e] at this
  exact (R.cell_comp this _ _ _ _ rfl rfl).trans (R.cell_id rfl _ _)

/-- Three arrows with an identity as composite, the last two composed first. -/
theorem cell_comp_comp {m : ℕ} {θ θ₁ θ₂ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌}
    {a b c z : HoArrow (Y _⦋m⦌)} (h : HoArrow.IsComposite a b z)
    (h' : HoArrow.IsComposite c z (HoArrow.id (sub hY ω θ).point))
    (sc : c.src = (sub hY ω θ).point) (tc : c.tgt = (sub hY ω θ₁).point)
    (sa : a.src = (sub hY ω θ₁).point) (ta : a.tgt = (sub hY ω θ₂).point)
    (sb : b.src = (sub hY ω θ₂).point) (tb : b.tgt = (sub hY ω θ).point) :
    R.cell c sc tc ≫ R.cell a sa ta ≫ R.cell b sb tb = 𝟙 _ := by
  rw [R.cell_comp h sa ta sb tb (h.endpoints.2.1.trans sa) (h.endpoints.2.2.trans tb)]
  exact (R.cell_comp h' _ _ _ _ rfl rfl).trans (R.cell_id rfl _ _)

/-- Three arrows with an identity as composite, the first two composed first. -/
theorem cell_comp_comp' {m : ℕ} {θ θ₁ θ₂ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌}
    {a b c z : HoArrow (Y _⦋m⦌)} (h : HoArrow.IsComposite a b z)
    (h' : HoArrow.IsComposite z c (HoArrow.id (sub hY ω θ).point))
    (sa : a.src = (sub hY ω θ).point) (ta : a.tgt = (sub hY ω θ₁).point)
    (sb : b.src = (sub hY ω θ₁).point) (tb : b.tgt = (sub hY ω θ₂).point)
    (sc : c.src = (sub hY ω θ₂).point) (tc : c.tgt = (sub hY ω θ).point) :
    R.cell a sa ta ≫ R.cell b sb tb ≫ R.cell c sc tc = 𝟙 _ := by
  rw [← Category.assoc,
    R.cell_comp h sa ta sb tb (h.endpoints.2.1.trans sa) (h.endpoints.2.2.trans tb)]
  exact (R.cell_comp h' _ _ _ _ rfl rfl).trans (R.cell_id rfl _ _)

end Over

/-- The arrows of an adjunction, read over the objects of `Δᵒᵖ`: the copies `s` and `k` of the two
edges, the unit, the counit, their copies and whiskerings and the triangle identities. -/
structure DualCells (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌) where
  /-- The identification of two triangles. -/
  τ : R.Over ω (triangle 2 3 4) (triangle 0 1 2)
  /-- Its inverse. -/
  τ' : R.Over ω (triangle 0 1 2) (triangle 2 3 4)
  /-- The identification of the copies of the right adjoint. -/
  s : R.Over ω (edge 0 1) (edge 2 3)
  /-- Its inverse. -/
  s' : R.Over ω (edge 2 3) (edge 0 1)
  /-- The identification of the copies of the left adjoint. -/
  k : R.Over ω (edge 1 2) (edge 3 4)
  /-- Its inverse. -/
  k' : R.Over ω (edge 3 4) (edge 1 2)
  /-- The unit. -/
  unit : R.Over ω (edge 1 1) (edge 1 3)
  /-- The counit. -/
  counit : R.Over ω (edge 0 2) (edge 2 2)
  /-- The copy of the unit. -/
  unit' : R.Over ω (edge 3 3) (edge 1 3)
  /-- The copy of the counit. -/
  counit' : R.Over ω (edge 2 4) (edge 2 2)
  /-- The end of the identification of the copies of the left adjoint. -/
  j : R.Over ω (vertex 3) (vertex 1)
  /-- The unit after the right adjoint. -/
  unitAfter : R.Over ω (triangle 0 1 1) (triangle 0 1 3)
  /-- The counit before the right adjoint. -/
  counitBefore : R.Over ω (triangle 0 2 3) (triangle 2 2 3)
  /-- The unit before the left adjoint. -/
  unitBefore : R.Over ω (triangle 3 3 4) (triangle 1 3 4)
  /-- The counit after the left adjoint. -/
  counitAfter : R.Over ω (triangle 1 2 4) (triangle 1 2 2)
  /-- The long edge of `unitAfter`. -/
  ru : R.Over ω (edge 0 1) (edge 0 3)
  /-- The long edge of `counitBefore`. -/
  cr : R.Over ω (edge 0 3) (edge 2 3)
  /-- The long edge of `unitBefore`. -/
  ul : R.Over ω (edge 3 4) (edge 1 4)
  /-- The long edge of `counitAfter`. -/
  cl : R.Over ω (edge 1 4) (edge 1 2)
  /-- The two identifications of triangles are inverse. -/
  τ_τ' : τ.1 ≫ τ'.1 = 𝟙 _
  /-- They are inverse on the other side. -/
  τ'_τ : τ'.1 ≫ τ.1 = 𝟙 _
  /-- The identifications of the right adjoint are inverse. -/
  s_s' : s.1 ≫ s'.1 = 𝟙 _
  /-- They are inverse on the other side. -/
  s'_s : s'.1 ≫ s.1 = 𝟙 _
  /-- The identifications of the left adjoint are inverse. -/
  k_k' : k.1 ≫ k'.1 = 𝟙 _
  /-- They are inverse on the other side. -/
  k'_k : k'.1 ≫ k.1 = 𝟙 _
  /-- The first edge of the identification of triangles. -/
  τ_two : τ.1 ≫ R.face (δ 2) = R.face (δ 2) ≫ s'.1
  /-- The last edge of the identification of triangles. -/
  τ_zero : τ.1 ≫ R.face (δ 0) = R.face (δ 0) ≫ k'.1
  /-- The long edge, which carries the counit to its copy. -/
  τ_one : τ.1 ≫ R.face (δ 1) ≫ counit.1 = R.face (δ 1) ≫ counit'.1
  /-- The copy of the unit, from the unit. -/
  face_unit' : R.face (σ 0) ≫ unit'.1 = j.1 ≫ R.face (σ 0) ≫ unit.1
  /-- The right adjoint stays fixed. -/
  unitAfter_two : unitAfter.1 ≫ R.face (θ' := edge 0 1) (δ 2) = R.face (δ 2)
  /-- The other edge is the unit. -/
  unitAfter_zero : unitAfter.1 ≫ R.face (δ 0) = R.face (δ 0) ≫ unit.1
  /-- The long edge is `ru`. -/
  unitAfter_one : unitAfter.1 ≫ R.face (δ 1) = R.face (δ 1) ≫ ru.1
  /-- The first edge is the counit. -/
  counitBefore_two : counitBefore.1 ≫ R.face (δ 2) = R.face (δ 2) ≫ counit.1
  /-- The right adjoint stays fixed. -/
  counitBefore_zero : counitBefore.1 ≫ R.face (θ' := edge 2 3) (δ 0) = R.face (δ 0)
  /-- The long edge is `cr`. -/
  counitBefore_one : counitBefore.1 ≫ R.face (δ 1) = R.face (δ 1) ≫ cr.1
  /-- The first edge is the copy of the unit. -/
  unitBefore_two : unitBefore.1 ≫ R.face (δ 2) = R.face (δ 2) ≫ unit'.1
  /-- The left adjoint stays fixed. -/
  unitBefore_zero : unitBefore.1 ≫ R.face (θ' := edge 3 4) (δ 0) = R.face (δ 0)
  /-- The long edge is `ul`. -/
  unitBefore_one : unitBefore.1 ≫ R.face (δ 1) = R.face (δ 1) ≫ ul.1
  /-- The left adjoint stays fixed. -/
  counitAfter_two : counitAfter.1 ≫ R.face (θ' := edge 1 2) (δ 2) = R.face (δ 2)
  /-- The other edge is the copy of the counit. -/
  counitAfter_zero : counitAfter.1 ≫ R.face (δ 0) = R.face (δ 0) ≫ counit'.1
  /-- The long edge is `cl`. -/
  counitAfter_one : counitAfter.1 ≫ R.face (δ 1) = R.face (δ 1) ≫ cl.1
  /-- The triangle identity for the left adjoint. -/
  triangle_left : k.1 ≫ ul.1 ≫ cl.1 = 𝟙 _
  /-- The triangle identity for the right adjoint. -/
  triangle_right : ru.1 ≫ cr.1 ≫ s'.1 = 𝟙 _

/-- **A 4-simplex that presents an adjunction gives its arrows.** -/
theorem nonempty_dualCells {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌} {η ε : HoArrow (Y _⦋1⦌)}
    (h : UnitCounitCellOf Y ω η ε) : Nonempty (R.DualCells ω) := by
  obtain ⟨T, T', η', ε', lη, εl, ηr, rε, hTs, hTt, h₁, h₂, hηs, hηt, hεs, hεt, hη, hε,
    ⟨W₁, W₁s, W₁t, W₁two, W₁zero, rfl⟩, ⟨W₂, W₂s, W₂t, W₂two, W₂zero, rfl⟩,
    ⟨W₃, W₃s, W₃t, W₃two, W₃zero, rfl⟩, ⟨W₄, W₄s, W₄t, W₄two, W₄zero, rfl⟩,
    ⟨z, hz, hz'⟩, ⟨w, hw, hw'⟩⟩ := h
  have sT : T.src = (sub hY ω (triangle 0 1 2)).point := hTs
  have tT : T.tgt = (sub hY ω (triangle 2 3 4)).point := hTt
  have sT' : T'.src = (sub hY ω (triangle 2 3 4)).point := h₁.endpoints.1.symm.trans hTt
  have tT' : T'.tgt = (sub hY ω (triangle 0 1 2)).point := h₁.endpoints.2.2.symm.trans hTs
  have h₁' : HoArrow.IsComposite T T' (HoArrow.id (sub hY ω (triangle 0 1 2)).point) := by
    rwa [sT] at h₁
  have h₂' : HoArrow.IsComposite T' T (HoArrow.id (sub hY ω (triangle 2 3 4)).point) := by
    rwa [tT] at h₂
  have s₀ : ((T'.map (Y.δ 0)).map (Y.δ 1)).src = (sub hY ω (vertex 3)).point :=
    src_map (g := δ 1) (src_map (g := δ 0) (θ' := edge 3 4) sT' (by decide)) (by decide)
  have t₀ : ((T'.map (Y.δ 0)).map (Y.δ 1)).tgt = (sub hY ω (vertex 1)).point :=
    tgt_map (g := δ 1) (tgt_map (g := δ 0) (θ' := edge 1 2) tT' (by decide)) (by decide)
  have s₁ : (((T'.map (Y.δ 0)).map (Y.δ 1)).map (Y.σ 0)).src = (sub hY ω (edge 3 3)).point :=
    src_map (g := σ 0) s₀ (by decide)
  have t₁ : (((T'.map (Y.δ 0)).map (Y.δ 1)).map (Y.σ 0)).tgt = (sub hY ω (edge 1 1)).point :=
    tgt_map (g := σ 0) t₀ (by decide)
  have sη' : η'.src = (sub hY ω (edge 3 3)).point := hη.endpoints.2.1.trans s₁
  have tη' : η'.tgt = (sub hY ω (edge 1 3)).point := hη.endpoints.2.2.trans hηt
  have s₂ : (T'.map (Y.δ 1)).src = (sub hY ω (edge 2 4)).point :=
    src_map (g := δ 1) sT' (by decide)
  have t₂ : (T'.map (Y.δ 1)).tgt = (sub hY ω (edge 0 2)).point :=
    tgt_map (g := δ 1) tT' (by decide)
  have sε' : ε'.src = (sub hY ω (edge 2 4)).point := hε.endpoints.2.1.trans s₂
  have tε' : ε'.tgt = (sub hY ω (edge 2 2)).point := hε.endpoints.2.2.trans hεt
  exact ⟨{
    τ := R.over T' sT' tT'
    τ' := R.over T sT tT
    τ_τ' := (R.cell_comp h₂' sT' tT' sT tT rfl rfl).trans (R.cell_id rfl _ _)
    τ'_τ := (R.cell_comp h₁' sT tT sT' tT' rfl rfl).trans (R.cell_id rfl _ _)
    s := R.over (T.map (Y.δ 2)) (src_map (g := δ 2) sT (by decide))
      (tgt_map (g := δ 2) tT (by decide))
    s' := R.over (T'.map (Y.δ 2)) (src_map (g := δ 2) sT' (by decide))
      (tgt_map (g := δ 2) tT' (by decide))
    k := R.over (T.map (Y.δ 0)) (src_map (g := δ 0) sT (by decide))
      (tgt_map (g := δ 0) tT (by decide))
    k' := R.over (T'.map (Y.δ 0)) (src_map (g := δ 0) sT' (by decide))
      (tgt_map (g := δ 0) tT' (by decide))
    unit := R.over η hηs hηt
    counit := R.over ε hεs hεt
    unit' := R.over η' sη' tη'
    counit' := R.over ε' sε' tε'
    j := R.over ((T'.map (Y.δ 0)).map (Y.δ 1)) s₀ t₀
    unitAfter := R.over W₁ W₁s W₁t
    counitBefore := R.over W₂ W₂s W₂t
    unitBefore := R.over W₃ W₃s W₃t
    counitAfter := R.over W₄ W₄s W₄t
    ru := R.over (W₁.map (Y.δ 1)) (src_map (g := δ 1) W₁s (by decide))
      (tgt_map (g := δ 1) W₁t (by decide))
    cr := R.over (W₂.map (Y.δ 1)) (src_map (g := δ 1) W₂s (by decide))
      (tgt_map (g := δ 1) W₂t (by decide))
    ul := R.over (W₃.map (Y.δ 1)) (src_map (g := δ 1) W₃s (by decide))
      (tgt_map (g := δ 1) W₃t (by decide))
    cl := R.over (W₄.map (Y.δ 1)) (src_map (g := δ 1) W₄s (by decide))
      (tgt_map (g := δ 1) W₄t (by decide))
    s_s' := R.cell_map_comp (g := δ 2) h₁ sT tT sT' tT' (by decide) (by decide)
    s'_s := R.cell_map_comp (g := δ 2) h₂ sT' tT' sT tT (by decide) (by decide)
    k_k' := R.cell_map_comp (g := δ 0) h₁ sT tT sT' tT' (by decide) (by decide)
    k'_k := R.cell_map_comp (g := δ 0) h₂ sT' tT' sT tT (by decide) (by decide)
    τ_two := R.cell_face (g := δ 2) rfl sT' tT' (by decide) (by decide)
      (src_map (g := δ 2) sT' (by decide)) (tgt_map (g := δ 2) tT' (by decide))
    τ_zero := R.cell_face (g := δ 0) rfl sT' tT' (by decide) (by decide)
      (src_map (g := δ 0) sT' (by decide)) (tgt_map (g := δ 0) tT' (by decide))
    τ_one := by
      have e := R.cell_face (g := δ 1) rfl sT' tT' (by decide) (by decide) s₂ t₂
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
      exact R.cell_comp hε s₂ t₂ hεs hεt sε' tε'
    face_unit' := by
      have e := R.cell_face (g := σ 0) rfl s₀ t₀ (by decide) (by decide) s₁ t₁
      refine Eq.trans (congrArg (_ ≫ ·) (R.cell_comp hη s₁ t₁ hηs hηt sη' tη').symm) ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e.symm).trans
        (Category.assoc _ _ _))
    unitAfter_two := R.cell_face_id (g := δ 2) W₁two W₁s W₁t (by decide) (by decide)
    unitAfter_zero := R.cell_face (g := δ 0) W₁zero W₁s W₁t (by decide) (by decide) hηs hηt
    unitAfter_one := R.cell_face (g := δ 1) rfl W₁s W₁t (by decide) (by decide)
      (src_map (g := δ 1) W₁s (by decide)) (tgt_map (g := δ 1) W₁t (by decide))
    counitBefore_two := R.cell_face (g := δ 2) W₂two W₂s W₂t (by decide) (by decide) hεs hεt
    counitBefore_zero := R.cell_face_id (g := δ 0) W₂zero W₂s W₂t (by decide) (by decide)
    counitBefore_one := R.cell_face (g := δ 1) rfl W₂s W₂t (by decide) (by decide)
      (src_map (g := δ 1) W₂s (by decide)) (tgt_map (g := δ 1) W₂t (by decide))
    unitBefore_two := R.cell_face (g := δ 2) W₃two W₃s W₃t (by decide) (by decide) sη' tη'
    unitBefore_zero := R.cell_face_id (g := δ 0) W₃zero W₃s W₃t (by decide) (by decide)
    unitBefore_one := R.cell_face (g := δ 1) rfl W₃s W₃t (by decide) (by decide)
      (src_map (g := δ 1) W₃s (by decide)) (tgt_map (g := δ 1) W₃t (by decide))
    counitAfter_two := R.cell_face_id (g := δ 2) W₄two W₄s W₄t (by decide) (by decide)
    counitAfter_zero := R.cell_face (g := δ 0) W₄zero W₄s W₄t (by decide) (by decide) sε' tε'
    counitAfter_one := R.cell_face (g := δ 1) rfl W₄s W₄t (by decide) (by decide)
      (src_map (g := δ 1) W₄s (by decide)) (tgt_map (g := δ 1) W₄t (by decide))
    triangle_left := R.cell_comp_comp (θ := edge 1 2) (θ₁ := edge 3 4) (θ₂ := edge 1 4) hz hz'
      (src_map (g := δ 0) sT (by decide)) (tgt_map (g := δ 0) tT (by decide))
      (src_map (g := δ 1) W₃s (by decide)) (tgt_map (g := δ 1) W₃t (by decide))
      (src_map (g := δ 1) W₄s (by decide)) (tgt_map (g := δ 1) W₄t (by decide))
    triangle_right := R.cell_comp_comp' (θ := edge 0 1) (θ₁ := edge 0 3) (θ₂ := edge 2 3) hw hw'
      (src_map (g := δ 1) W₁s (by decide)) (tgt_map (g := δ 1) W₁t (by decide))
      (src_map (g := δ 1) W₂s (by decide)) (tgt_map (g := δ 1) W₂t (by decide))
      (src_map (g := δ 2) sT' (by decide)) (tgt_map (g := δ 2) tT' (by decide)) }⟩

end Supplements.CellReading

end
