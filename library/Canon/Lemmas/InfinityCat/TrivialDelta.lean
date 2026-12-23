import Canon.InfinityCat.DeltaAlgebra
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.SymmetricMonoidal

/-!
# The trivial infinity-category with `n` compatible tensor products

The identity of the base `N((Δⁿ)ᵒᵖ)`, and more generally any isomorphism onto the base, is the
infinity-category with `n` compatible tensor products whose underlying infinity-category is a
point.  Its algebras over any map to the base are the maps lying over it.

The file also records that the base is the nerve of the opposite of `Δⁿ_{/([0], …, [0])}`, so
that algebras over the base and algebras of the shape `([0], …, [0])` are the same; that an
isomorphism onto the base is a `Δⁿ`-monoidal infinity-category; and that a simplicial set
without vertices is a `Δ⁰`-monoidal infinity-category.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {n : ℕ}

/-- For the identity of the base, the only algebra over a map `π` to the base is `π`. -/
theorem isDeltaAlg_id_iff {O : SSet.{u}} (π A : O ⟶ NDelta.{u} n) :
    IsDeltaAlg π (𝟙 (NDelta.{u} n)) A ↔ A = π :=
  ⟨fun h => (Category.comp_id A).symm.trans h.1,
    fun h => ⟨(Category.comp_id A).trans h, fun _ _ _ => isCoCartesianEdge_id _⟩⟩

/-- Every edge is coCartesian for an isomorphism. -/
theorem isCoCartesianEdge_of_isIso {X S : SSet.{u}} (π : X ⟶ S) [IsIso π] (e : X _⦋1⦌) :
    IsCoCartesianEdge π e := by
  intro m σ₀ τ h _
  refine ⟨τ ≫ inv π, ?_, by simp⟩
  rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- Applying an isomorphism after its inverse gives back a simplex. -/
theorem app_app_inv {X S : SSet.{u}} (π : X ⟶ S) [IsIso π] {Δ : SimplexCategoryᵒᵖ}
    (z : S.obj Δ) : π.app Δ ((inv π).app Δ z) = z := by
  rw [← CategoryTheory.comp_apply, ← NatTrans.comp_app, IsIso.inv_hom_id]
  rfl

/-- Two maps into a fibre of an isomorphism are equal. -/
theorem fibre_iso_hom_ext {X S : SSet.{u}} (π : X ⟶ S) [IsIso π] (s : S _⦋0⦌) (K : SSet.{u})
    (f g : K ⟶ (fibre π s : SSet.{u})) : f = g := by
  ext Δ k
  apply Subtype.ext
  have h := eq_of_mem_ofSimplex_vertex s (f.app Δ k).2 (g.app Δ k).2
  have h2 := congrArg ((inv π).app Δ) h
  simp only [← CategoryTheory.comp_apply, ← NatTrans.comp_app, IsIso.hom_inv_id] at h2
  exact h2

/-- For an isomorphism onto the base, the algebras over a map `π` to the base are the maps
lying over `π`: every edge is coCartesian. -/
theorem isDeltaAlg_iso_iff {S O : SSet.{u}} (q : S ⟶ NDelta.{u} n) [IsIso q]
    (π : O ⟶ NDelta.{u} n) (A : O ⟶ S) : IsDeltaAlg π q A ↔ A ≫ q = π :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ => isCoCartesianEdge_of_isIso q _⟩⟩

/-! ### The slice over the terminal object -/

/-- Any two morphisms of `Δⁿ` to the object `([0], …, [0])` are equal. -/
theorem DeltaN.hom_zero_ext {X : DeltaN.{u} n}
    (f g : X ⟶ DeltaN.of.{u} (fun _ : Fin n => ⦋0⦌)) : f = g :=
  funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _

/-- The functor from `Δⁿ` to the category of objects of `Δⁿ` over `([0], …, [0])` that equips
an object with its unique map to `([0], …, [0])`. -/
def DeltaN.toOverZero (n : ℕ) :
    DeltaN.{u} n ⥤ Over (DeltaN.of.{u} (fun _ : Fin n => ⦋0⦌)) where
  obj X := Over.mk (Y := X) (fun k => SimplexCategory.isTerminalZero.from (X.shape k))
  map f := Over.homMk f (DeltaN.hom_zero_ext _ _)

/-- Forgetting the map to `([0], …, [0])` and then equipping with the unique such map gives
back an object over `([0], …, [0])`. -/
theorem DeltaN.forget_toOverZero (n : ℕ) :
    Over.forget _ ⋙ DeltaN.toOverZero.{u} n = 𝟭 _ := by
  have key : ∀ Y : Over (DeltaN.of.{u} (fun _ : Fin n => ⦋0⦌)),
      (Over.forget _ ⋙ DeltaN.toOverZero.{u} n).obj Y = (𝟭 _).obj Y := by
    rintro ⟨Yl, ⟨⟨⟩⟩, g⟩
    obtain rfl : g = fun k => SimplexCategory.isTerminalZero.from (Yl.shape k) :=
      DeltaN.hom_zero_ext _ _
    rfl
  refine CategoryTheory.Functor.ext key (fun Y Y' f => ?_)
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.comp_left, Over.eqToHom_left, Over.eqToHom_left]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The projection from the nerve of the opposite of `Δⁿ_{/([0], …, [0])}` to the base is an
isomorphism: `([0], …, [0])` is a terminal object of `Δⁿ`. -/
theorem NDelta.isIso_overProj_zero (n : ℕ) :
    IsIso (NDelta.overProj.{u} (fun _ : Fin n => ⦋0⦌)) := by
  refine ⟨nerveMap (DeltaN.toOverZero.{u} n).op, ?_, rfl⟩
  change nerveMap ((Over.forget _ ⋙ DeltaN.toOverZero.{u} n).op) = 𝟙 _
  rw [DeltaN.forget_toOverZero]
  rfl

/-- The algebras over the base are the algebras over `Δⁿ_{/([0], …, [0])}`: a map `A` from
the base is an algebra exactly when its composite with the projection from the nerve of the
opposite of `Δⁿ_{/([0], …, [0])}` is one. -/
theorem isDeltaAlg_overProj_zero_comp_iff {C : SSet.{u}} (p : C ⟶ NDelta.{u} n)
    (A : NDelta.{u} n ⟶ C) :
    IsDeltaAlg (NDelta.overProj.{u} (fun _ : Fin n => ⦋0⦌)) p
        (NDelta.overProj.{u} (fun _ : Fin n => ⦋0⦌) ≫ A) ↔
      IsDeltaAlg (𝟙 (NDelta.{u} n)) p A := by
  have hiso := NDelta.isIso_overProj_zero.{u} n
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun e _ he => ?_⟩
    · rw [← cancel_epi (NDelta.overProj.{u} (fun _ : Fin n => ⦋0⦌))]
      exact (Category.assoc _ _ _).symm.trans (h1.trans (Category.comp_id _).symm)
    · have hee : (NDelta.overProj.{u} (fun _ : Fin n => ⦋0⦌)).app _
          ((inv (NDelta.overProj.{u} (fun _ : Fin n => ⦋0⦌))).app _ e) = e := by
        rw [← CategoryTheory.comp_apply, ← NatTrans.comp_app, IsIso.inv_hom_id]
        rfl
      have h3 := h2 ((inv (NDelta.overProj.{u} (fun _ : Fin n => ⦋0⦌))).app _ e)
        (isCoCartesianEdge_of_isIso _ _) (by rw [hee]; exact he)
      rw [NatTrans.comp_app, CategoryTheory.comp_apply, hee] at h3
      exact h3
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [Category.assoc, h1, Category.comp_id], fun e _ he => ?_⟩
    exact h2 _ (isCoCartesianEdge_id _) he

/-! ### Isomorphisms onto the base are monoidal -/

/-- An isomorphism onto the base is a `Δⁿ`-monoidal infinity-category: every edge is
coCartesian, each fibre is a point, and so is each product of fibres. -/
theorem isDeltaMonoidal_of_isIso {S : SSet.{u}} (q : S ⟶ NDelta.{u} n) [IsIso q] :
    IsDeltaMonoidal n q where
  isCoCartesianFibration :=
    ⟨⟨fun _ _ _ _ => inferInstance⟩, fun x f hf => ⟨(inv q).app _ f, by
      have h2 := congrArg ((inv q).app _) hf
      rw [← δ_naturality_apply, h2, ← CategoryTheory.comp_apply, ← NatTrans.comp_app,
        IsIso.hom_inv_id]
      rfl, app_app_inv q f, isCoCartesianEdge_of_isIso q _⟩⟩
  segal I := by
    have hmem : ∀ x : (NDelta.{u} n) _⦋0⦌, (inv q).app _ x ∈ (fibre q x).obj (op ⦋0⦌) :=
      fun x => (vertex_mem_fibre_iff q _ _).2 (app_app_inv q x)
    refine ⟨fun _ => const ⟨_, hmem (NDelta.corolla n)⟩, fun c => ?_, ?_⟩
    · refine ⟨snd _ _ ≫ yonedaEquiv.symm (NDelta.cellEdge I c).edge ≫ inv q,
        ⟨by simp, fun k => isCoCartesianEdge_of_isIso q _⟩, ?_, ?_⟩
      · rw [← Category.assoc, ← Category.assoc, Category.assoc _ (snd _ _),
          ι₀_snd_yonedaEquiv_symm, (NDelta.cellEdge I c).src_eq, ← fibre_ι_comp q (NDelta.pt I),
          Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      · rw [← Category.assoc, ← Category.assoc, Category.assoc _ (snd _ _),
          ι₁_snd_yonedaEquiv_symm, (NDelta.cellEdge I c).tgt_eq]
        exact (const_comp _ _).trans (const_comp (⟨_, hmem (NDelta.corolla n)⟩ :
          (fibre q (NDelta.corolla n) : SSet.{u}) _⦋0⦌) (fibre q (NDelta.corolla n)).ι).symm
    · have : IsIso (Pi.lift fun _ : DeltaN.Cell I =>
          (const ⟨_, hmem (NDelta.corolla n)⟩ :
            (fibre q (NDelta.pt I) : SSet.{u}) ⟶ fibre q (NDelta.corolla n))) :=
        ⟨⟨const ⟨_, hmem (NDelta.pt I)⟩, fibre_iso_hom_ext q _ _ _ _,
          Limits.Pi.hom_ext _ _ fun _ => fibre_iso_hom_ext q _ _ _ _⟩⟩
      exact isEquivalence_of_isIso _

/-! ### The empty infinity-category with no tensor products -/

/-- A map out of a simplicial set without vertices is an inner fibration. -/
theorem innerFibration_of_isEmpty {C S : SSet.{u}} (p : C ⟶ S) [IsEmpty (C _⦋0⦌)] :
    InnerFibration p := by
  refine ⟨fun A B i hi => ?_⟩
  obtain @⟨m, j, h0, hm⟩ := hi
  exact ⟨fun {f g} sq => isEmptyElim (f.app _ (horn.const m j 0 (op ⦋0⦌)))⟩

/-- A map to the base with no tensor products from a simplicial set without vertices is a
`Δ⁰`-monoidal infinity-category, the empty infinity-category. -/
theorem isDeltaMonoidal_zero_of_isEmpty {C : SSet.{u}} (p : C ⟶ NDelta.{u} 0)
    [IsEmpty (C _⦋0⦌)] : IsDeltaMonoidal 0 p where
  isCoCartesianFibration := ⟨innerFibration_of_isEmpty p, fun x => isEmptyElim x⟩
  segal I := by
    have : InnerFibration p := innerFibration_of_isEmpty p
    have hC : ∀ Δ, IsEmpty (C.obj Δ) := fun Δ =>
      ⟨fun x => isEmptyElim (C.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x)⟩
    have hF : ∀ (s : (NDelta.{u} 0) _⦋0⦌) Δ, IsEmpty ((fibre p s : SSet.{u}).obj Δ) :=
      fun s Δ => ⟨fun x => (hC Δ).elim x.1⟩
    have hT : ∀ (s : (NDelta.{u} 0) _⦋0⦌) Δ,
        IsEmpty (((fibre p s : SSet.{u}) ⊗ Δ[1]).obj Δ) :=
      fun s Δ => ⟨fun x => (hF s Δ).elim x.1⟩
    have e : ∀ s t : (NDelta.{u} 0) _⦋0⦌, (fibre p s : SSet.{u}) ⟶ fibre p t := fun s t =>
      Subcomplex.homOfLE fun Δ x _ => (hC Δ).elim x
    refine ⟨fun _ => e _ _, fun c => ⟨fst _ _ ≫ (fibre p _).ι,
      ⟨hom_ext_of_forall_isEmpty (hT _) _ _, fun k => (hF _ _).elim k⟩,
      hom_ext_of_forall_isEmpty (hF _) _ _, hom_ext_of_forall_isEmpty (hF _) _ _⟩, ?_⟩
    let c₀ : DeltaN.Cell I := fun k => k.elim0
    have hP : ∀ Δ, IsEmpty ((∏ᶜ fun _ : DeltaN.Cell I =>
        (fibre p (NDelta.corolla 0) : SSet.{u})).obj Δ) :=
      fun Δ => ⟨fun x => (hF _ Δ).elim
        ((Pi.π (fun _ : DeltaN.Cell I => (fibre p (NDelta.corolla 0) : SSet.{u})) c₀).app Δ x)⟩
    have : IsIso (Pi.lift fun _ : DeltaN.Cell I => e (NDelta.pt I) (NDelta.corolla 0)) :=
      ⟨⟨Pi.π (fun _ : DeltaN.Cell I => (fibre p (NDelta.corolla 0) : SSet.{u})) c₀ ≫ e _ _,
        hom_ext_of_forall_isEmpty (hF _) _ _, hom_ext_of_forall_isEmpty hP _ _⟩⟩
    exact isEquivalence_of_isIso _

end InfinityCat
