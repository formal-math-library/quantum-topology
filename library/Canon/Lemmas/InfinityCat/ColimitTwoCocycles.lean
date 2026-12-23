import Canon.Lemmas.HigherCat.TwoCocyclesKan
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.ColimitHigher

/-!
# Colimits in two ∞-categories that are not nerves

The simplicial set `HigherCat.twoCochains` of normalised `2`-cochains with values in `Bool` is
a contractible Kan complex with two different triangles on one boundary, so it is the nerve of
no category.  Its subcomplex `HigherCat.twoCocycles` is a Kan complex, a model of `K(ℤ/2, 2)`:
its only vertex fills all boundaries of edges and of triangles, but not those of tetrahedra, so
it is neither an initial object nor the coproduct of two copies of itself.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace HigherCat

/-- The simplicial set of normalised `2`-cochains is contractible. -/
theorem trivialFibrations_toUnit_twoCochains : trivialFibrations (toUnit twoCochains) := by
  rw [trivialFibrations_toUnit_iff_boundary]
  intro n s
  obtain ⟨F, hF, -⟩ := exists_comp_eq_of_mono ∂Δ[n].ι s
  exact ⟨F, hF⟩

/-- The simplicial set of `2`-cocycles is a Kan complex: it fills the outer horns as well as the
inner ones. -/
theorem kanComplex_twoCocycles : KanComplex (twoCocycles : SSet.{0}) := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain _ | n := n
  · obtain ⟨v⟩ := nonempty_unique_twoCocycles_vertex
    have hdim : (Δ[0] : SSet.{0}).HasDimensionLT 2 := SSet.hasDimensionLT_of_le _ 1 2
    exact ⟨const v.default, fun j hj ↦ twoCocycles_hom_ext_of_hasDimensionLT _ _⟩
  · obtain ⟨σ, hσ⟩ : ∃ σ : (twoCocycles : SSet.{0}) _⦋n + 2⦌, ∀ (j) (h : j ≠ i),
        (twoCocycles : SSet.{0}).δ j σ = hf.desc.app _ (horn.face i j h) := by
      match n, i, hf.desc with
      | 0, i, σ₀ =>
        exact exists_filler_hornVal σ₀ fun _ hinj _ =>
          absurd (Fintype.card_le_of_injective _ hinj) (by simp)
      | 1, i, σ₀ => exact exists_filler_three σ₀
      | n + 2, i, σ₀ => exact exists_filler_ge_four σ₀
    refine ⟨SSet.yonedaEquiv.symm σ, fun j hj ↦ SSet.yonedaEquiv.injective ?_⟩
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hσ j hj,
      ← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, horn.IsCompatible.ι_desc]

/-- The nonzero triangle of the simplicial set of cocycles. -/
def twoCocyclesTop : (twoCocycles : SSet.{0}) _⦋2⦌ :=
  ⟨twoCochains.top, top_mem_twoCocycles⟩

/-- The two triangles of the simplicial set of cocycles have the same edges and differ: it is
not the nerve of a category. -/
theorem exists_ne_triangle_twoCocycles :
    ∃ s t : (twoCocycles : SSet.{0}) _⦋2⦌, s ≠ t ∧
      ∀ i, (twoCocycles : SSet.{0}).δ i s = (twoCocycles : SSet.{0}).δ i t :=
  ⟨⟨twoCochains.zero _, fun _ ↦ rfl⟩, twoCocyclesTop,
    fun h ↦ twoCochains.zero_ne_top (congrArg Subtype.val h),
    fun _ ↦ Subtype.ext ((subsingleton_twoCochains 1 (by decide)).elim _ _)⟩

/-- The boundary of every edge and of every triangle extends in the simplicial set of cocycles,
but that of some tetrahedron does not. -/
theorem twoCocycles_boundary :
    (∀ n ≤ 1, ∀ σ : (∂Δ[n + 1] : SSet.{0}) ⟶ (twoCocycles : SSet.{0}),
      ∃ τ : Δ[n + 1] ⟶ (twoCocycles : SSet.{0}), ∂Δ[n + 1].ι ≫ τ = σ) ∧
    ∃ σ : (∂Δ[3] : SSet.{0}) ⟶ (twoCocycles : SSet.{0}),
      ∀ τ : Δ[3] ⟶ (twoCocycles : SSet.{0}), ∂Δ[3].ι ≫ τ ≠ σ := by
  constructor
  · intro n hn σ
    obtain ⟨v⟩ := nonempty_unique_twoCocycles_vertex
    have hdim : ((∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex) : SSet.{0}).HasDimensionLT 2 :=
      SSet.hasDimensionLT_of_le _ (n + 1) 2 (by omega)
    exact ⟨const v.default, twoCocycles_hom_ext_of_hasDimensionLT _ _⟩
  · have hdim : (Δ[1] : SSet.{0}).HasDimensionLT 2 :=
      (inferInstance : (Δ[1] : SSet.{0}).HasDimensionLE 1)
    obtain ⟨σ, hσ⟩ := boundary.exists_desc (n := 1)
      (fun j : Fin 4 ↦ SSet.yonedaEquiv.symm
        (if j = 0 then twoCocyclesTop
          else (⟨twoCochains.zero _, fun _ ↦ rfl⟩ : (twoCocycles : SSet.{0}) _⦋2⦌)))
      (fun j k _ ↦ twoCocycles_hom_ext_of_hasDimensionLT _ _)
    refine ⟨σ, fun τ hτ ↦ ?_⟩
    have h := cochainOf_δ_xor τ (stdSimplex.objEquiv.symm (𝟙 ⦋3⦌))
    have hd : ∀ j : Fin 4, cochainOf (τ ≫ twoCocycles.ι)
        ((Δ[3] : SSet.{0}).δ j (stdSimplex.objEquiv.symm (𝟙 ⦋3⦌))) = decide (j = 0) := by
      intro j
      have e := congrArg SSet.yonedaEquiv (hσ j)
      rw [← hτ, ← Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at e
      have e' : (Δ[3] : SSet.{0}).δ j (stdSimplex.objEquiv.symm (𝟙 ⦋3⦌)) =
          SSet.yonedaEquiv (boundary.ι j ≫ ∂Δ[3].ι) := by
        rw [boundary.ι_ι]
        rfl
      rw [e']
      by_cases hj : j = 0
      · refine (congrArg (fun s : (twoCocycles : SSet.{0}) _⦋2⦌ ↦ (s.1).1 OrderHom.id)
          (e.trans (if_pos hj))).trans ?_
        rw [decide_eq_true hj]
        exact decide_eq_true (show Function.Injective (OrderHom.id : Fin 3 →o Fin 3) from
          fun _ _ h ↦ h)
      · refine (congrArg (fun s : (twoCocycles : SSet.{0}) _⦋2⦌ ↦ (s.1).1 OrderHom.id)
          (e.trans (if_neg hj))).trans ?_
        rw [decide_eq_false hj]
        rfl
    rw [hd 0, hd 1, hd 2, hd 3] at h
    exact absurd h (by decide)

end HigherCat

namespace InfinityCat

open HigherCat

/-- The vertex of the simplicial set of cocycles is not strongly initial. -/
theorem not_isStronglyInitial_twoCocycles (x : (twoCocycles : SSet.{0}) _⦋0⦌) :
    ¬ IsStronglyInitial x := fun hx ↦ by
  obtain ⟨v⟩ := nonempty_unique_twoCocycles_vertex
  obtain ⟨σ, hσ⟩ := twoCocycles_boundary.2
  obtain ⟨τ, hτ⟩ := hx 2 σ ((v.uniq _).trans (v.uniq _).symm)
  exact hσ τ hτ

/-- A map from a simplicial set all of whose triangles are degenerate to the simplicial set of
cocycles is unique. -/
theorem twoCocycles_hom_ext_of_degenerate {Y : SSet.{0}}
    (hY : ∀ y : Y _⦋2⦌, ∃ (i : Fin 2) (z : Y _⦋1⦌), Y.σ i z = y)
    (f g : Y ⟶ (twoCocycles : SSet.{0})) : f = g := by
  rw [← cancel_mono twoCocycles.ι]
  refine hom_ext_cochainOf fun y ↦ ?_
  obtain ⟨i, z, rfl⟩ := hY y
  exact (cochainOf_σ _ i z).trans (cochainOf_σ _ i z).symm

/-- Every triangle of the boundary of the `2`-simplex is degenerate. -/
theorem exists_σ_eq_boundary_two (y : (∂Δ[2] : SSet.{0}) _⦋2⦌) :
    ∃ (i : Fin 2) (z : (∂Δ[2] : SSet.{0}) _⦋1⦌), (∂Δ[2] : SSet.{0}).σ i z = y := by
  have hy : y ∈ (∂Δ[2] : SSet.{0}).degenerate 2 := by
    have : ((∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex) : SSet.{0}).HasDimensionLT 2 := inferInstance
    rw [SSet.degenerate_eq_univ_of_hasDimensionLT _ 2 2 le_rfl]
    exact Set.mem_univ _
  rw [SSet.degenerate_eq_iUnion_range_σ] at hy
  obtain ⟨i, z, hz⟩ := Set.mem_iUnion.1 hy
  exact ⟨i, z, hz⟩

/-- The map `Δ[1] ⊗ Δ[2] ⟶ (K ⊗ Δ[2]) ⊗ Δ[1]` at the point `k` of a discrete `K`. -/
def prismAt (T : Type) (k : T) :
    (Δ[1] ⊗ Δ[2] : SSet.{0}) ⟶ ((Functor.const SimplexCategoryᵒᵖ).obj T ⊗ Δ[2]) ⊗ Δ[1] where
  app m := ↾fun y ↦ ((k, y.2), y.1)
  naturality m m' θ := by
    ext y
    rfl

/-- The map out of two copies of `X` with the two given components. -/
def twoPointMap {X W : SSet.{0}} (f g : X ⟶ W) :
    (Functor.const SimplexCategoryᵒᵖ).obj Bool ⊗ X ⟶ W where
  app m := ↾fun y ↦ cond y.1 (f.app m y.2) (g.app m y.2)
  naturality m m' θ := by
    ext ⟨b, y⟩
    cases b
    · exact NatTrans.naturality_apply g θ y
    · exact NatTrans.naturality_apply f θ y

/-- On two copies of the prism, the nonzero prism cocycle on one and zero on the other. -/
noncomputable def twoPointPrism (v : (twoCocycles : SSet.{0}) _⦋0⦌) :
    ((Functor.const SimplexCategoryᵒᵖ).obj Bool ⊗ Δ[2]) ⊗ Δ[1] ⟶ (twoCocycles : SSet.{0}) :=
  CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _)
      (CartesianMonoidalCategory.lift (snd _ _) (fst _ _ ≫ snd _ _)) ≫
    twoPointMap prismCocycle (const v)

/-- At the first point the map is the prism cocycle. -/
theorem prismAt_twoPointPrism_true (v : (twoCocycles : SSet.{0}) _⦋0⦌) :
    prismAt Bool true ≫ twoPointPrism v = prismCocycle := by
  ext m y
  rfl

/-- At the second point the map is constant. -/
theorem prismAt_twoPointPrism_false (v : (twoCocycles : SSet.{0}) _⦋0⦌) :
    prismAt Bool false ≫ twoPointPrism v = const v := by
  ext m y
  rfl

/-- The vertex of the simplicial set of cocycles is not the coproduct of two copies of itself:
no cocone on the diagram indexed by two points is a colimit cocone. -/
theorem not_isColimitCocone_twoCocycles_bool
    (h : (Functor.const SimplexCategoryᵒᵖ).obj Bool ⊗ Δ[1] ⟶ (twoCocycles : SSet.{0}))
    (x : (twoCocycles : SSet.{0}) _⦋0⦌) : ¬ IsColimitCocone h x := by
  rintro ⟨hx, hi⟩
  obtain ⟨u⟩ := nonempty_unique_twoCocycles_vertex
  let T : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Bool
  have hp : ∀ (Y : SSet.{0}) (g : Y ⟶ T), g ≫ ι₀ ≫ h = const x := by
    intro Y g
    have : ι₀ ≫ h = (const x : T ⟶ _) := twoCocycles_hom_ext_of_degenerate
      (fun y ↦ ⟨0, y, rfl⟩) _ _
    rw [this, comp_const]
  have hdeg : ∀ y : (T ⊗ (∂Δ[2] : SSet.{0}) : SSet.{0}) _⦋2⦌, ∃ (i : Fin 2)
      (z : (T ⊗ (∂Δ[2] : SSet.{0}) : SSet.{0}) _⦋1⦌), (T ⊗ (∂Δ[2] : SSet.{0})).σ i z = y := by
    rintro ⟨k, s⟩
    obtain ⟨i, z, rfl⟩ := exists_σ_eq_boundary_two s
    exact ⟨i, (k, z), rfl⟩
  let G : (T ⊗ (∂Δ[2] : SSet.{0})) ⊗ Δ[1] ⟶ (twoCocycles : SSet.{0}) :=
    ((T ◁ ∂Δ[2].ι) ▷ Δ[1]) ≫ twoPointPrism x
  let σ : (∂Δ[2] : SSet.{0}) ⟶ altSlice (ι₀ ≫ h) :=
    altSlice.lift G (const x) (twoCocycles_hom_ext_of_degenerate hdeg _ _)
      (twoCocycles_hom_ext_of_degenerate hdeg _ _)
  have hσ : σ.app _ (boundaryVertex 1 0) = altSlice.coconeVertex h x hx := by
    refine altSlice.obj_ext ?_ ?_
    · refine twoCocycles_hom_ext_of_degenerate ?_ _ _
      rintro ⟨⟨k, s⟩, t⟩
      have : (Δ[1] : SSet.{0}).HasDimensionLT 2 :=
        (inferInstance : (Δ[1] : SSet.{0}).HasDimensionLE 1)
      have ht : t ∈ (Δ[1] : SSet.{0}).degenerate 2 := by
        rw [SSet.degenerate_eq_univ_of_hasDimensionLT _ 2 2 le_rfl]
        exact Set.mem_univ _
      rw [SSet.degenerate_eq_iUnion_range_σ] at ht
      obtain ⟨i, z, rfl⟩ := Set.mem_iUnion.1 ht
      refine ⟨i, ((k, (Δ[0] : SSet.{0}).δ i.castSucc s), z), Prod.ext (Prod.ext rfl ?_) rfl⟩
      exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    · exact SSet.yonedaEquiv.injective ((u.uniq _).trans (u.uniq _).symm)
  obtain ⟨τ, hτ⟩ := hi 1 σ hσ
  obtain ⟨H, w, k₀, k₁, rfl⟩ := altSlice.exists_lift_eq τ
  rw [altSlice.comp_lift] at hτ
  obtain ⟨hH, -⟩ := altSlice.eq_of_lift_eq hτ
  have hside : ∀ k : Bool,
      (Δ[1] ◁ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).ι) ≫ prismAt Bool k ≫ H =
        (Δ[1] ◁ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).ι) ≫ prismAt Bool k ≫ twoPointPrism x := by
    intro k
    ext m ⟨t, s⟩
    exact congrArg (fun φ ↦ φ.app m ((k, s), t)) hH
  let P : Bool → ((Δ[1] ⊗ Δ[2] : SSet.{0}) ⟶ (twoCocycles : SSet.{0})) :=
    fun k ↦ prismAt Bool k ≫ H
  have htop : cochainOf (P true ≫ twoCocycles.ι) ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 0)) =
      cochainOf (P false ≫ twoCocycles.ι) ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 0)) := by
    have e : (Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 0) =
        (CartesianMonoidalCategory.lift (const (stdSimplex.obj₀Equiv.symm 1))
          (𝟙 (Δ[2] : SSet.{0}))).app (op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) :=
      Prod.ext (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
        (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
    have hw : ∀ k : Bool, CartesianMonoidalCategory.lift (const (stdSimplex.obj₀Equiv.symm 1))
        (𝟙 (Δ[2] : SSet.{0})) ≫ P k = w := fun k ↦ by
      ext m s
      exact congrArg (fun φ : T ⊗ Δ[2] ⟶ (twoCocycles : SSet.{0}) ↦ φ.app m (k, s)) k₁
    rw [e]
    change cochainOf ((_ ≫ P true) ≫ twoCocycles.ι) _ = cochainOf ((_ ≫ P false) ≫ twoCocycles.ι) _
    rw [hw, hw]
  have hbot : ∀ k : Bool, CartesianMonoidalCategory.lift (const (stdSimplex.obj₀Equiv.symm 0))
      (𝟙 (Δ[2] : SSet.{0})) ≫ P k = const x := fun k ↦ by
    refine Eq.trans ?_ (hp _ { app := fun _ ↦ ↾fun _ ↦ k })
    ext m s
    exact congrArg (fun φ : T ⊗ Δ[2] ⟶ (twoCocycles : SSet.{0}) ↦ φ.app m (k, s)) k₀
  have p₁ := cochainOf_prism (P true)
  have p₂ := cochainOf_prism (P false)
  have q₁ := cochainOf_prism prismCocycle
  have q₂ := cochainOf_prism (const x : (Δ[1] ⊗ Δ[2] : SSet.{0}) ⟶ (twoCocycles : SSet.{0}))
  rw [cochainOf_prism_bottom _ x (hbot true), List.map_congr_left fun y hy ↦
    cochainOf_eq_of_whiskerLeft_comp_eq (G' := prismCocycle)
      ((hside true).trans (congrArg (_ ≫ ·) (prismAt_twoPointPrism_true x)))
      (snd_mem_boundary_of_mem_prismSides hy), ← q₁] at p₁
  rw [cochainOf_prism_bottom _ x (hbot false), List.map_congr_left fun y hy ↦
    cochainOf_eq_of_whiskerLeft_comp_eq
      (G' := (const x : (Δ[1] ⊗ Δ[2] : SSet.{0}) ⟶ (twoCocycles : SSet.{0}))) ((hside false).trans (congrArg (_ ≫ ·) (prismAt_twoPointPrism_false x)))
      (snd_mem_boundary_of_mem_prismSides hy), ← q₂] at p₂
  rw [htop, p₂, cochainOf_prism_bottom _ x (comp_const _ _),
    cochainOf_prism_top _ x (comp_const _ _)] at p₁
  have hb : cochainOf (prismCocycle ≫ twoCocycles.ι)
      ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 3 (prismSimplex 2)) = false :=
    (cochainOf_prismCocycle _).trans
      (decide_eq_false fun h => absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide))
  have ht : cochainOf (prismCocycle ≫ twoCocycles.ι)
      ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 0)) = true :=
    (cochainOf_prismCocycle _).trans (decide_eq_true fun a b h => by
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide))
  rw [hb, ht] at p₁
  exact absurd p₁ (by decide)

end InfinityCat
