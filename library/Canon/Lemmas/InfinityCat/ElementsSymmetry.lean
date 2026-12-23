import Canon.Lemmas.InfinityCat.BaseChange

/-!
# Symmetries of the base of a coCartesian fibration pulled back to a category of elements

Let `q : V ⟶ N(D)` be a coCartesian fibration over the nerve of a category and suppose that
its pullback along the nerve of a functor `Φ : B ⥤ D` is the nerve of the category of elements
of a functor `F : B ⥤ Type`.  Then the endomorphisms of the objects `Φ b` of `D` act on the
elements of `F`, compatibly with the maps of `F`, whether or not they come from `B`.

## Main results

* `InfinityCat.exists_two_simplex_of_innerFibration`: composable edges have a composite over a
  prescribed `2`-simplex of the base of an inner fibration.
* `InfinityCat.IsCoCartesianEdge.exists_edge_of_comp`: the comparison edge between the targets
  of a coCartesian edge and of a composite lying over the same edge.
* `InfinityCat.exists_map_eq_of_isPullback_elements`: the action of an endomorphism of `Φ b`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

section Generic

variable {X S : SSet.{u}}

/-- Two composable edges of a simplicial set form a horn `Λ[2, 1]`. -/
theorem exists_horn_two_one (e e' : X _⦋1⦌) (hs : X.δ 0 e = X.δ 1 e') :
    ∃ σ₀ : (Λ[2, 1] : SSet.{u}) ⟶ X, horn₂₁.ι₀₁ ≫ σ₀ = SSet.yonedaEquiv.symm e ∧
      horn₂₁.ι₁₂ ≫ σ₀ = SSet.yonedaEquiv.symm e' := by
  have w : stdSimplex.{u}.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e =
      stdSimplex.{u}.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e' := by
    change stdSimplex.map _ ≫ _ = stdSimplex.map _ ≫ _
    rw [SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_naturality_left]
    exact congr_arg _ hs
  exact ⟨horn₂₁.isPushout.desc _ _ w, horn₂₁.isPushout.inl_desc _ _ w,
    horn₂₁.isPushout.inr_desc _ _ w⟩

/-- Two composable edges of the source of an inner fibration have a composite over any
prescribed `2`-simplex of the base whose faces opposite to the vertices `2` and `0` are their
images. -/
theorem exists_two_simplex_of_innerFibration {p : X ⟶ S} (hp : InnerFibration p)
    (e e' : X _⦋1⦌) (hs : X.δ 0 e = X.δ 1 e') (τ : S _⦋2⦌) (h₂ : S.δ 2 τ = p.app _ e)
    (h₀ : S.δ 0 τ = p.app _ e') :
    ∃ σ : X _⦋2⦌, X.δ 2 σ = e ∧ X.δ 0 σ = e' ∧ p.app _ σ = τ := by
  obtain ⟨σ₀, h01, h12⟩ := exists_horn_two_one e e' hs
  have hcomm : σ₀ ≫ p = Λ[2, 1].ι ≫ SSet.yonedaEquiv.symm τ := by
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, h01, horn.ι_ι_assoc, SSet.yonedaEquiv_symm_comp]
      change _ = stdSimplex.map _ ≫ _
      rw [SSet.yonedaEquiv_symm_naturality_left]
      exact congr_arg _ h₂.symm
    · rw [← Category.assoc, h12, horn.ι_ι_assoc, SSet.yonedaEquiv_symm_comp]
      change _ = stdSimplex.map _ ≫ _
      rw [SSet.yonedaEquiv_symm_naturality_left]
      exact congr_arg _ h₀.symm
  have := hp.mem _ (innerHornInclusions.intro (1 : Fin 3) (by decide) (by decide))
  have sq : CommSq σ₀ Λ[2, 1].ι p (SSet.yonedaEquiv.symm τ) := ⟨hcomm⟩
  obtain ⟨σ, hσ, hσp⟩ : ∃ σ : Δ[2] ⟶ X, Λ[2, 1].ι ≫ σ = σ₀ ∧ σ ≫ p = SSet.yonedaEquiv.symm τ :=
    ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  refine ⟨SSet.yonedaEquiv σ, ?_, ?_, ?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    rw [← h01, ← hσ, horn.ι_ι_assoc]
    change SSet.yonedaEquiv.symm (X.map _ _) = stdSimplex.map _ ≫ _
    rw [← SSet.yonedaEquiv_symm_naturality_left, Equiv.symm_apply_apply]
  · apply SSet.yonedaEquiv.symm.injective
    rw [← h12, ← hσ, horn.ι_ι_assoc]
    change SSet.yonedaEquiv.symm (X.map _ _) = stdSimplex.map _ ≫ _
    rw [← SSet.yonedaEquiv_symm_naturality_left, Equiv.symm_apply_apply]
  · rw [← SSet.yonedaEquiv_comp, hσp, Equiv.apply_symm_apply]

/-- Let `h` be a coCartesian edge of the source of an inner fibration `p`, and let `e` and `f`
be composable edges, `e` with the same source as `h`, such that the image of `h` is a composite
of the images of `e` and `f`, witnessed by a `2`-simplex `τ` of the base.  Then there is an
edge from the target of `h` to the target of `f` lying over the degenerate edge at the image
of the target of `h`. -/
theorem IsCoCartesianEdge.exists_edge_of_comp {p : X ⟶ S} (hp : InnerFibration p)
    {h : X _⦋1⦌} (hh : IsCoCartesianEdge p h) (e f : X _⦋1⦌) (hs : X.δ 1 e = X.δ 1 h)
    (hc : X.δ 0 e = X.δ 1 f) (τ : S _⦋2⦌) (h₂ : S.δ 2 τ = p.app _ e)
    (h₀ : S.δ 0 τ = p.app _ f) (h₁ : S.δ 1 τ = p.app _ h) :
    ∃ u : X _⦋1⦌, X.δ 1 u = X.δ 0 h ∧ X.δ 0 u = X.δ 0 f ∧
      p.app _ u = S.σ 0 (S.δ 0 (p.app _ h)) := by
  obtain ⟨σ₁, d2, d0, hσ₁⟩ := exists_two_simplex_of_innerFibration hp e f hc τ h₂ h₀
  have hg : p.app _ (X.δ 1 σ₁) = p.app _ h := by
    rw [δ_naturality_apply, hσ₁, h₁]
  have hgs : X.δ 1 (X.δ 1 σ₁) = X.δ 1 h := by
    have := δ_comp_δ_apply (S := X) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl σ₁
    rw [← hs, ← d2]
    exact this.symm
  obtain ⟨σ₂, e2, e1, hσ₂⟩ := hh.exists_two_simplex (X.δ 1 σ₁) hgs (S.σ 1 (p.app _ h))
    (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_self_apply 1 _).trans hg.symm)
  refine ⟨X.δ 0 σ₂, ?_, ?_, ?_⟩
  · have := δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) σ₂
    rw [← e2]
    exact this.symm
  · have h1 := δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl σ₂
    have h2 := δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl σ₁
    rw [← d0]
    exact h1.symm.trans ((congrArg (X.δ 0) e1).trans h2)
  · rw [δ_naturality_apply, hσ₂]
    exact δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _

end Generic

section Elements

variable {B D : Type u} [Category.{0} B] [Category.{0} D] (F : B ⥤ Type u) (Φ : B ⥤ D)
  {V : SSet.{u}} {q : V ⟶ nerve D} {t : nerve F.Elements ⟶ V}

/-- The source of the edge of a morphism of a category, in its nerve. -/
theorem nerve_δ_one_mk₁ {C : Type u} [Category.{0} C] {x y : C} (f : x ⟶ y) :
    (nerve C).δ 1 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ x :=
  ComposableArrows.ext₀ rfl

/-- The target of the edge of a morphism of a category, in its nerve. -/
theorem nerve_δ_zero_mk₁ {C : Type u} [Category.{0} C] {x y : C} (f : x ⟶ y) :
    (nerve C).δ 0 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ y :=
  ComposableArrows.ext₀ rfl

/-- An edge of the nerve of the category of elements that lies over a degenerate edge of the
nerve of the base has the same source and target. -/
theorem δ_zero_eq_δ_one_of_nerveMap_π_eq (e : (nerve F.Elements) _⦋1⦌) (s : (nerve B) _⦋0⦌)
    (h : (nerveMap (CategoryOfElements.π F)).app _ e = (nerve B).σ 0 s) :
    (nerve F.Elements).δ 0 e = (nerve F.Elements).δ 1 e := by
  have key : e = (nerve F.Elements).σ 0 ((nerve F.Elements).δ 1 e) := by
    refine elements_simplex_ext F _ _ ?_ rfl
    change (nerveMap (CategoryOfElements.π F)).app _ e =
      (nerveMap (CategoryOfElements.π F)).app _
        ((nerve F.Elements).σ 0 ((nerve F.Elements).δ 1 e))
    rw [σ_naturality_apply, δ_naturality_apply, h]
    exact congrArg _ (δ_comp_σ_succ_apply 0 s).symm
  have h0 := δ_comp_σ_self_apply (S := nerve F.Elements) 0 ((nerve F.Elements).δ 1 e)
  rw [← key] at h0
  exact h0

variable {F Φ}

/-- If the nerve of the category of elements of `F` is the pullback of a coCartesian fibration
`q`, the top map of the square sends every edge to a `q`-coCartesian edge: an edge of the
nerve of the category of elements is the only edge with its source over its image. -/
theorem isCoCartesianEdge_app_of_isPullback_elements (hq : IsCoCartesianFibration q)
    (sq : IsPullback t (nerveMap (CategoryOfElements.π F)) q (nerveMap Φ))
    (e : (nerve F.Elements) _⦋1⦌) : IsCoCartesianEdge q (t.app _ e) := by
  have hw : ∀ (Δ : SimplexCategoryᵒᵖ) (a : (nerve F.Elements).obj Δ),
      q.app Δ (t.app Δ a) =
        (nerveMap Φ).app Δ ((nerveMap (CategoryOfElements.π F)).app Δ a) :=
    fun Δ a => congrArg (fun φ => φ.app Δ a) sq.w
  obtain ⟨e', he1, hep, hco⟩ := hq.2 (t.app _ ((nerve F.Elements).δ 1 e))
    ((nerveMap Φ).app _ ((nerveMap (CategoryOfElements.π F)).app _ e))
    (by rw [hw, δ_naturality_apply, δ_naturality_apply])
  obtain ⟨e'', he''t, he''p⟩ := exists_app_of_isPullback sq e' _ hep
  have hs : (nerve F.Elements).δ 1 e'' = (nerve F.Elements).δ 1 e := by
    apply app_ext_of_isPullback sq
    · rw [δ_naturality_apply, he''t, he1]
    · rw [δ_naturality_apply, δ_naturality_apply, he''p]
  have : e'' = e :=
    elements_simplex_ext F _ _ he''p
      (congrArg (fun s : ComposableArrows F.Elements 0 => s.obj 0) hs)
  rw [← this, he''t]
  exact hco

/-- Let the nerve of the category of elements of `F : B ⥤ Type` be the pullback, along the
nerve of `Φ : B ⥤ D`, of a coCartesian fibration `q` over the nerve of `D`.  Then every
endomorphism `σ` of an object `Φ b` of `D` acts on the elements of `F` over `b`: for every
`a` there is `a'` such that `F g a = F g' a'` whenever `σ ≫ Φ g' = Φ g`.  The element `a'` is
the target of a `q`-coCartesian edge over `σ` with source `a`. -/
theorem exists_map_eq_of_isPullback_elements (hq : IsCoCartesianFibration q)
    (sq : IsPullback t (nerveMap (CategoryOfElements.π F)) q (nerveMap Φ))
    {b : B} (σ : Φ.obj b ⟶ Φ.obj b) (a : F.obj b) :
    ∃ a' : F.obj b, ∀ {c : B} (g g' : b ⟶ c), σ ≫ Φ.map g' = Φ.map g →
      F.map g a = F.map g' a' := by
  have hw : ∀ (Δ : SimplexCategoryᵒᵖ) (z : (nerve F.Elements).obj Δ),
      q.app Δ (t.app Δ z) =
        (nerveMap Φ).app Δ ((nerveMap (CategoryOfElements.π F)).app Δ z) :=
    fun Δ z => congrArg (fun φ => φ.app Δ z) sq.w
  have hq0 : ∀ z : F.Elements, q.app (op ⦋0⦌) (t.app (op ⦋0⦌) (ComposableArrows.mk₀ z)) =
      ComposableArrows.mk₀ (Φ.obj z.1) := fun z =>
    (hw _ _).trans ((congrArg _ (nerveMap_app_mk₀ (CategoryOfElements.π F) z)).trans
      (nerveMap_app_mk₀ Φ z.1))
  have hq1 : ∀ {z z' : F.Elements} (φ : z ⟶ z'),
      q.app (op ⦋1⦌) (t.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) =
        ComposableArrows.mk₁ (Φ.map φ.val) := fun φ =>
    (hw _ _).trans ((congrArg _ (nerveMap_app_mk₁ (CategoryOfElements.π F) φ)).trans
      (nerveMap_app_mk₁ Φ φ.val))
  -- a coCartesian edge over `σ` with source `a`
  obtain ⟨e, he1, hep, -⟩ := hq.2
    (t.app _ (ComposableArrows.mk₀ (F.elementsMk b a))) (ComposableArrows.mk₁ σ)
    ((nerve_δ_one_mk₁ σ).trans (hq0 (F.elementsMk b a)).symm)
  obtain ⟨x', hx't, hx'p⟩ := exists_app_of_isPullback sq (V.δ 0 e) (ComposableArrows.mk₀ b)
    ((δ_naturality_apply q 0 e).trans ((congrArg _ hep).trans
      ((nerve_δ_zero_mk₁ σ).trans (nerveMap_app_mk₀ Φ b).symm)))
  obtain ⟨⟨b', a'⟩, rfl⟩ := ComposableArrows.mk₀_surjective x'
  obtain rfl : b' = b := congrArg (fun s : ComposableArrows B 0 => s.obj 0) hx'p
  refine ⟨a', fun {c} g g' hgg' => ?_⟩
  let h : (nerve F.Elements) _⦋1⦌ :=
    ComposableArrows.mk₁ (⟨g, rfl⟩ : F.elementsMk b' a ⟶ F.elementsMk c (F.map g a))
  let f : (nerve F.Elements) _⦋1⦌ :=
    ComposableArrows.mk₁ (⟨g', rfl⟩ : F.elementsMk b' a' ⟶ F.elementsMk c (F.map g' a'))
  have hqh : q.app _ (t.app _ h) = ComposableArrows.mk₁ (Φ.map g) := hq1 _
  have hqf : q.app _ (t.app _ f) = ComposableArrows.mk₁ (Φ.map g') := hq1 _
  have hh1 : (nerve F.Elements).δ 1 h = ComposableArrows.mk₀ (F.elementsMk b' a) :=
    nerve_δ_one_mk₁ _
  have hh0 : (nerve F.Elements).δ 0 h = ComposableArrows.mk₀ (F.elementsMk c (F.map g a)) :=
    nerve_δ_zero_mk₁ _
  have hf1 : (nerve F.Elements).δ 1 f = ComposableArrows.mk₀ (F.elementsMk b' a') :=
    nerve_δ_one_mk₁ _
  have hf0 : (nerve F.Elements).δ 0 f = ComposableArrows.mk₀ (F.elementsMk c (F.map g' a')) :=
    nerve_δ_zero_mk₁ _
  obtain ⟨u, hu1, hu0, hup⟩ :=
    (isCoCartesianEdge_app_of_isPullback_elements hq sq h).exists_edge_of_comp hq.1 e
      (t.app _ f)
      (he1.trans ((congrArg _ hh1.symm).trans (δ_naturality_apply t 1 h)))
      (hx't.symm.trans ((congrArg _ hf1.symm).trans (δ_naturality_apply t 1 f)))
      (ComposableArrows.mk₂ σ (Φ.map g'))
      ((nerve.δ₂_mk₂_eq _ _).trans hep.symm)
      ((nerve.δ₀_mk₂_eq _ _).trans hqf.symm)
      ((nerve.δ₁_mk₂_eq _ _).trans ((congrArg ComposableArrows.mk₁ hgg').trans hqh.symm))
  obtain ⟨u', hu't, hu'p⟩ := exists_app_of_isPullback sq u
    ((nerve B).σ 0 (ComposableArrows.mk₀ c))
    (hup.trans ((congrArg (fun z => (nerve D).σ 0 ((nerve D).δ 0 z)) hqh).trans
      ((congrArg ((nerve D).σ 0) ((nerve_δ_zero_mk₁ _).trans (nerveMap_app_mk₀ Φ c).symm)).trans
        (σ_naturality_apply (nerveMap Φ) 0 _).symm)))
  have hend := δ_zero_eq_δ_one_of_nerveMap_π_eq F u' _ hu'p
  have hP0 : ∀ z : F.Elements, (nerveMap (CategoryOfElements.π F)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ z) = ComposableArrows.mk₀ z.1 := fun z => nerveMap_app_mk₀ _ z
  have e1 : (nerve F.Elements).δ 1 u' = (nerve F.Elements).δ 0 h := by
    apply app_ext_of_isPullback sq
    · exact (δ_naturality_apply t 1 u').trans ((congrArg _ hu't).trans
        (hu1.trans (δ_naturality_apply t 0 h).symm))
    · exact (δ_naturality_apply _ 1 u').trans ((congrArg _ hu'p).trans
        ((δ_comp_σ_succ_apply 0 _).trans ((hP0 _).symm.trans (congrArg _ hh0.symm))))
  have e0 : (nerve F.Elements).δ 0 u' = (nerve F.Elements).δ 0 f := by
    apply app_ext_of_isPullback sq
    · exact (δ_naturality_apply t 0 u').trans ((congrArg _ hu't).trans
        (hu0.trans (δ_naturality_apply t 0 f).symm))
    · exact (δ_naturality_apply _ 0 u').trans ((congrArg _ hu'p).trans
        ((δ_comp_σ_self_apply 0 _).trans ((hP0 _).symm.trans (congrArg _ hf0.symm))))
  have key : ComposableArrows.mk₀ (F.elementsMk c (F.map g a)) =
      ComposableArrows.mk₀ (F.elementsMk c (F.map g' a')) :=
    hh0.symm.trans (e1.symm.trans (hend.symm.trans (e0.trans hf0)))
  have key' := congrArg (fun s : ComposableArrows F.Elements 0 => s.obj 0) key
  exact eq_of_heq (Sigma.mk.inj key').2

end Elements

end InfinityCat
