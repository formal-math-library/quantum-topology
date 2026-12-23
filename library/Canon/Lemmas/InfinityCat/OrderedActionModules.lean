import Canon.InfinityCat.LeftModules
import Canon.Lemmas.InfinityCat.OrderedMonoidSections

/-!
# Algebras and modules of an ordered monoid acting on a partial order

The algebras in the monoidal category `G` are the elements `a` with `1 ≤ a` and `a * a ≤ a`, and
the left modules over `a` in the action on `X` are the `x` with `a • x ≤ x`.

## Main results

* `InfinityCat.OrderedAction.exists_algebraForget_iff`: the underlying objects of algebras.
* `InfinityCat.OrderedAction.exists_leftModulesForget_iff`: the underlying objects of modules.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace OrderedAction

open MonoidBar

variable {G X : Type u} [Monoid G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]
  [PartialOrder X] [MulAction G X] [IsOrderedSMul G X]

/-- The algebra of `a`, as a vertex. -/
noncomputable def algebraVertex (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) :
    (algebraObjects (orderedBarProj G)) _⦋0⦌ :=
  ⟨homVertexEquiv _ _ (algebraSection a h₁ h₂), by
    refine ⟨?_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    · rw [vertex_mem_fibre_iff]
      exact congrArg (homVertexEquiv _ _) (isDeltaAlg_algebraFunctor G a h₁ h₂).1
    · change IsDeltaAlg _ _ ((homVertexEquiv _ _).symm (homVertexEquiv _ _ _))
      rw [Equiv.symm_apply_apply]
      exact isDeltaAlg_algebraFunctor G a h₁ h₂⟩

/-- The underlying object of the algebra of `a` is `a`. -/
theorem algebraForget_algebraVertex (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) :
    (algebraForget (orderedBarProj G)).app _ (algebraVertex a h₁ h₂) = scalar G a := by
  refine Subtype.ext ?_
  refine (evalVertex_homVertexEquiv (algebraSection a h₁ h₂) (NDelta.corolla 1)).trans ?_
  exact Eq.trans (ComposableArrows.ext₀ rfl)
    (fibrePt_val (F := orderedBarFunctor G) (b := level.{u} 1) (fun _ => a)).symm

omit [MulLeftMono G] in
/-- Products of a constant family move a fixed element below itself. -/
theorem segProd_const_smul_le {a : G} (h₁ : 1 ≤ a)
    (h₂ : a * a ≤ a) {x : X} (hx : a • x ≤ x) {k : ℕ} (i : ℕ) (hi : i ≤ k) :
    segProd (fun _ : Fin k => a) i k • x ≤ x :=
  (monotone_smul_left G X x (segProd_const_le h₁ h₂ i k hi le_rfl)).trans hx

/-- The functor of the constant families with a marked element. -/
def moduleFunctor (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (x : X) (hx : a • x ≤ x) :
    (DeltaN.{u} 1)ᵒᵖ ⥤ OrderedElements (actFunctor G X) where
  obj b := ⟨b, (fun _ => a, x)⟩
  map f := ⟨f, ⟨barMap_const_le h₁ h₂ _, segProd_const_smul_le h₁ h₂ hx _ (Fin.is_le _)⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The section of the constant families with a marked element. -/
def moduleSection (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (x : X) (hx : a • x ≤ x) :
    NDelta.{u} 1 ⟶ nerve (OrderedElements (actFunctor G X)) :=
  nerveMap (moduleFunctor a h₁ h₂ x hx)

theorem moduleSection_comp (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (x : X) (hx : a • x ≤ x) :
    moduleSection a h₁ h₂ x hx ≫ proj G X = algebraSection a h₁ h₂ :=
  rfl

/-- The module of `x`. -/
theorem isLeftModule_moduleFunctor (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (x : X)
    (hx : a • x ≤ x) :
    IsLeftModule (orderedBarProj G) (proj G X) (moduleSection a h₁ h₂ x hx) where
  isAlgebra := isDeltaAlg_algebraFunctor G a h₁ h₂
  isCoCartesianEdge e he := by
    obtain ⟨y, z, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    refine (congrArg (IsCoCartesianEdge _)
      (nerveMap_app_mk₁ (moduleFunctor a h₁ h₂ x hx) f)).mpr ?_
    refine (OrderedElements.isCoCartesianEdge_iff _ _).2
      (Prod.ext (barMap_const_of_isInertMap a (f.unop 0) (he.1 0)) ?_)
    change segProd (fun _ : Fin (y.unop.shape 0).len => a)
      ((f.unop 0).toOrderHom (Fin.last _)) _ • x = x
    rw [show (f.unop 0).toOrderHom (Fin.last _) = Fin.last _ from he.2]
    exact (congrArg (· • x) (segProd_self _ _)).trans (one_smul G x)

/-- The module of `x` as a vertex of the modules. -/
noncomputable def moduleVertex (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (x : X) (hx : a • x ≤ x) :
    (leftModules (orderedBarProj G) (proj G X) : SSet.{u}) _⦋0⦌ :=
  ⟨homVertexEquiv _ _ (moduleSection a h₁ h₂ x hx), by
    refine ⟨?_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    · rw [vertex_mem_fibre_iff]
      exact congrArg (homVertexEquiv _ _) (isDeltaAlg_algebraFunctor G a h₁ h₂).1
    · change IsLeftModule _ _ ((homVertexEquiv _ _).symm (homVertexEquiv _ _ _))
      rw [Equiv.symm_apply_apply]
      exact isLeftModule_moduleFunctor a h₁ h₂ x hx⟩

theorem leftModulesToAlgebras_moduleVertex (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (x : X)
    (hx : a • x ≤ x) :
    (leftModulesToAlgebras (orderedBarProj G) (proj G X)).app _ (moduleVertex a h₁ h₂ x hx) =
      algebraVertex a h₁ h₂ := by
  refine Subtype.ext ((homVertexEquiv _ _).symm.injective ?_)
  refine (homVertexEquiv_symm_map (proj G X) _).trans ?_
  change (homVertexEquiv _ _).symm (homVertexEquiv _ _ _) ≫ _ =
    (homVertexEquiv _ _).symm (homVertexEquiv _ _ _)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-! ### Classification of algebras and modules -/

/-- The vertices of the algebras are the algebras of the elements `a` with `1 ≤ a` and
`a * a ≤ a`. -/
theorem exists_eq_algebraVertex (α : (algebraObjects (orderedBarProj G)) _⦋0⦌) :
    ∃ (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a), α = algebraVertex a h₁ h₂ := by
  obtain ⟨a, h₁, h₂, h⟩ := exists_eq_algebraSection ((vertex_mem_fullSubcomplex_iff _).1 α.2.2)
  exact ⟨a, h₁, h₂, Subtype.ext ((homVertexEquiv _ _).symm_apply_eq.1 h)⟩

variable (G X) in
/-- The values of a left module are constant families with a fixed marked element `x` with
`a • x ≤ x`. -/
theorem exists_value_of_isLeftModule
    {F : NDelta.{u} 1 ⟶ nerve (OrderedElements (actFunctor G X))}
    (hF : IsLeftModule (orderedBarProj G) (proj G X) F) :
    ∃ (a : G) (x : X), 1 ≤ a ∧ a * a ≤ a ∧ a • x ≤ x ∧ ∀ b : (DeltaN.{u} 1)ᵒᵖ,
      F.app (op ⦋0⦌) (ComposableArrows.mk₀ b) =
        ComposableArrows.mk₀ (⟨b, (fun _ => a, x)⟩ : OrderedElements (actFunctor G X)) := by
  obtain ⟨a, h₁, h₂, ha⟩ := exists_value_of_isDeltaAlg G hF.isAlgebra
  obtain ⟨t, ht, hmap⟩ := section_values (F := actFunctor G X) (A := F) hF.isAlgebra.1
  have hfam : ∀ b, (t b).1 = fun _ => a := fun b => by
    have h : ComposableArrows.mk₀ (⟨b, (t b).1⟩ : OrderedElements (orderedBarFunctor G)) =
        ComposableArrows.mk₀ ⟨b, fun _ => a⟩ :=
      ((congrArg ((proj G X).app (op ⦋0⦌)) (ht b)).trans (ComposableArrows.ext₀ rfl)).symm.trans
        (ha b)
    injection congrArg (fun s : ComposableArrows (OrderedElements (orderedBarFunctor G)) 0 =>
      s.obj 0) h
  let x : X := (t (level.{u} 0)).2
  have hlast : ∀ n : ℕ, (t (level.{u} n)).2 = x := fun n => by
    have h := congrArg Prod.snd ((hmap (lastHom.{u} n)).2
      (hF.isCoCartesianEdge (ComposableArrows.mk₁ (lastHom.{u} n))
        ⟨fun _ => isInertMap_lastVertex n, rfl⟩))
    exact (map_lastVertex G X n (t (level.{u} n))).symm.trans h
  have hval : ∀ b, t b = (fun _ => a, x) := fun b => by
    obtain ⟨I, rfl⟩ : ∃ I, b = op (DeltaN.of.{u} I) := ⟨b.unop.shape, rfl⟩
    obtain ⟨n, rfl⟩ : ∃ n, I = fun _ : Fin 1 => ⦋n⦌ :=
      ⟨(I 0).len, funext fun j => by obtain rfl : j = 0 := Subsingleton.elim _ _; rfl⟩
    exact Prod.ext (hfam _) (hlast n)
  refine ⟨a, x, h₁, h₂, ?_, fun b => (ht b).trans (by rw [hval b])⟩
  have h := (hmap (endHom.{u} 1)).1.2
  rw [hval (level.{u} 1), hval (level.{u} 0)] at h
  refine le_trans (le_of_eq ?_) h
  change a • x = segProd (fun _ : Fin 1 => a) 0 1 • x
  rw [segProd_succ _ 0 Nat.one_pos]

/-- The vertices of the left modules are the modules of the `x` with `a • x ≤ x`. -/
theorem exists_eq_moduleVertex
    (μ : (leftModules (orderedBarProj G) (proj G X) : SSet.{u}) _⦋0⦌) :
    ∃ (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (x : X) (hx : a • x ≤ x),
      μ = moduleVertex a h₁ h₂ x hx := by
  have hF : IsLeftModule (orderedBarProj G) (proj G X) ((homVertexEquiv _ _).symm μ.1) :=
    (vertex_mem_fullSubcomplex_iff _).1 μ.2.2
  obtain ⟨a, x, h₁, h₂, hx, hv⟩ := exists_value_of_isLeftModule G X hF
  refine ⟨a, h₁, h₂, x, hx, Subtype.ext ((homVertexEquiv _ _).eq_symm_apply.1 ?_).symm⟩
  exact (section_ext (F := actFunctor G X) hF.isAlgebra.1
    (isLeftModule_moduleFunctor a h₁ h₂ x hx).isAlgebra.1
    fun b => (hv b).trans (ComposableArrows.ext₀ rfl)).symm

/-- The underlying object of the module of `x` is `x`. -/
theorem leftModulesUnderlyingMap_moduleVertex (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (x : X)
    (hx : a • x ≤ x) :
    (leftModulesUnderlyingMap (orderedBarProj G) (proj G X)).app _ (moduleVertex a h₁ h₂ x hx) =
      elementPt G X x := by
  refine Subtype.ext ?_
  refine (evalVertex_homVertexEquiv (moduleSection a h₁ h₂ x hx)
    (NDelta.pt fun _ => ⦋0⦌)).trans ?_
  refine Eq.trans ?_ (fibrePt_val (F := actFunctor G X) (b := level.{u} 0) _).symm
  exact ComposableArrows.ext₀ (congrArg (OrderedElements.mk _)
    (Prod.ext (funext fun i => i.elim0) rfl))

/-- The module of `x` over `a`, as an object of the modules over the algebra of `a`. -/
noncomputable def moduleOverVertex (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (x : X)
    (hx : a • x ≤ x) :
    (leftModulesOver (orderedBarProj G) (proj G X) (algebraVertex a h₁ h₂)) _⦋0⦌ :=
  ⟨moduleVertex a h₁ h₂ x hx,
    (vertex_mem_fibre_iff _ _ _).2 (leftModulesToAlgebras_moduleVertex a h₁ h₂ x hx)⟩

/-- The underlying objects of the modules over `a` are the `x` with `a • x ≤ x`. -/
theorem exists_leftModulesForget_iff (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (x : X) :
    (∃ μ, (leftModulesForget (orderedBarProj G) (proj G X) (algebraVertex a h₁ h₂)).app _ μ =
      elementPt G X x) ↔ a • x ≤ x := by
  constructor
  · rintro ⟨⟨μ, hμ⟩, h⟩
    obtain ⟨a', h₁', h₂', x', hx', rfl⟩ := exists_eq_moduleVertex μ
    have ha : a' = a := scalar_injective G (by
      rw [← algebraForget_algebraVertex a' h₁' h₂', ← algebraForget_algebraVertex a h₁ h₂]
      exact congrArg ((algebraForget (orderedBarProj G)).app (op ⦋0⦌))
        ((leftModulesToAlgebras_moduleVertex a' h₁' h₂' x' hx').symm.trans
          ((vertex_mem_fibre_iff _ _ _).1 hμ)))
    subst ha
    have hx'' : x' = x := elementPt_injective G X
      ((leftModulesUnderlyingMap_moduleVertex a' h₁' h₂' x' hx').symm.trans h)
    exact hx'' ▸ hx'
  · intro hx
    exact ⟨moduleOverVertex a h₁ h₂ x hx, leftModulesUnderlyingMap_moduleVertex a h₁ h₂ x hx⟩

/-- The underlying objects of the algebras are the `a` with `1 ≤ a` and `a * a ≤ a`. -/
theorem exists_algebraForget_iff (a : G) :
    (∃ α, (algebraForget (orderedBarProj G)).app _ α = scalar G a) ↔ 1 ≤ a ∧ a * a ≤ a := by
  constructor
  · rintro ⟨α, h⟩
    obtain ⟨a', h₁, h₂, rfl⟩ := exists_eq_algebraVertex α
    rw [algebraForget_algebraVertex] at h
    exact scalar_injective G h ▸ ⟨h₁, h₂⟩
  · exact fun h => ⟨algebraVertex a h.1 h.2, algebraForget_algebraVertex a h.1 h.2⟩

end OrderedAction

end InfinityCat
