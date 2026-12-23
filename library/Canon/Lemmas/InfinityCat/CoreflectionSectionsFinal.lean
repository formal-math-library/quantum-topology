import Canon.Lemmas.InfinityCat.CoreflectionFibre
import Canon.Lemmas.InfinityCat.RelativelyInitial

/-!
# Coreflections of sections are computed fibrewise

Let `p : X ⟶ S` be a coCartesian fibration over a quasicategory whose coCartesian edges preserve
a set `P` of vertices.  An arrow of sections of `p` over `u : K ⟶ S`, from a section with values
in `P` to a section `x`, is strongly final among such arrows as soon as at every vertex of `K` it
is a coreflection in the fibre (compare Lurie, *Higher topos theory*, Proposition 5.1.2.2).

## Main definitions and results

* `InfinityCat.sectionMembers`: the sections with values in `P`.
* `InfinityCat.sectionArrow`: an arrow of sections, as a homotopy of diagrams.
* `InfinityCat.IsCoCartesianFibration.isStronglyFinal_sections_coreflection`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S K : SSet.{u}} (p : X ⟶ S) (P : Set (X _⦋0⦌)) (u : K ⟶ S)

/-- The sections with values in `P`. -/
abbrev sectionMembers : Set ((sections p u : SSet.{u}) _⦋0⦌) :=
  {z | ∀ k : K _⦋0⦌, ((homVertexEquiv K X).symm z.1).app _ k ∈ P}

variable {p P u} {x : (sections p u : SSet.{u}) _⦋0⦌}

/-- An arrow of sections from one with values in `P`, as a homotopy of diagrams. -/
noncomputable def sectionArrow
    (e : (overObjects (fullSubcomplex (sections p u : SSet.{u}) (sectionMembers p P u)).ι x) _⦋0⦌) :
    K ⊗ Δ[1] ⟶ X :=
  K ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
    MonoidalClosed.uncurry (overObjects.homotopy (SSet.yonedaEquiv.symm e) ≫ (sections p u).ι)

/-- A constant family of sections, as a map of two variables. -/
theorem uncurry_const_sections (T : SSet.{u}) (z : (sections p u : SSet.{u}) _⦋0⦌) :
    MonoidalClosed.uncurry (SSet.const (X := T) z ≫ (sections p u).ι) =
      fst K T ≫ (homVertexEquiv K X).symm z.1 := by
  refine MonoidalClosed.curry_injective ?_
  rw [MonoidalClosed.curry_uncurry, const_comp]
  conv_lhs => rw [show (sections p u).ι.app _ z = homVertexEquiv K X
    ((homVertexEquiv K X).symm z.1) from (Equiv.apply_symm_apply _ _).symm]
  ext m t
  apply Functor.functorHom_ext
  intro Y f
  rfl

/-- A section lies over the map to the base. -/
theorem sections_vertex_comp (z : (sections p u : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv K X).symm z.1 ≫ p = u := by
  let l : K ⟶ K ⊗ Δ[0] := lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  have h := congrArg (l ≫ ·) (uncurry_sections_comp (SSet.const (X := (Δ[0] : SSet.{u})) z))

  rw [uncurry_const_sections, Category.assoc, lift_fst_assoc, lift_fst_assoc,
    Category.id_comp, Category.id_comp] at h
  exact h

/-- **Coreflections of sections are computed fibrewise.** -/
theorem IsCoCartesianFibration.isStronglyFinal_sections_coreflection [Quasicategory X]
    [Quasicategory S] (hp : IsCoCartesianFibration p)
    (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → X.δ 1 e ∈ P → X.δ 0 e ∈ P)
    (e : (overObjects (fullSubcomplex (sections p u : SSet.{u}) (sectionMembers p P u)).ι x) _⦋0⦌)
    (he : ∀ k : K _⦋0⦌,
      IsFibreCoreflection p P (lift (SSet.const k) (𝟙 Δ[1]) ≫ sectionArrow e)) :
    IsStronglyFinal e := by
  intro n σ hσ
  let A : (K ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : Subcomplex.{u} _).preimage (snd K Δ[n + 1])
  let sh : (A : SSet.{u}) ⊗ Δ[1] ⟶ K ⊗ ((∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1]) :=
    lift (fst _ _ ≫ A.ι ≫ fst _ _) (lift (fst _ _ ≫ Subcomplex.lift (A.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2)) (snd _ _))
  let R : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ (sections p u : SSet.{u}) := overObjects.homotopy σ
  let G := MonoidalClosed.uncurry (R ≫ (sections p u).ι)
  let xB : (K ⊗ Δ[n + 1] : SSet.{u}) ⟶ X := fst _ _ ≫ (homVertexEquiv K X).symm x.1
  have hA : ∀ b : (K ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    change b.2 ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌)
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  have hsh : ∀ (d : SimplexCategoryᵒᵖ) (b : (A : SSet.{u}).obj d) t,
      (sh ≫ G).app d (b, t) = G.app d (b.1.1, (⟨b.1.2, b.2⟩, t)) := fun _ _ _ => rfl
  have hG₁ : K ◁ ι₁ ≫ G = fst _ _ ≫ (homVertexEquiv K X).symm x.1 := by
    rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc, overObjects.ι₁_homotopy,
      uncurry_const_sections]
  have hG₀ : ∀ (k : K _⦋0⦌) (a : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌),
      G.app _ (k, (a, endSimplex (op ⦋0⦌) 0)) ∈ P := fun k a => by
    have hmem : ((σ ≫ overObjects.base _ _).app _ a).1 ∈ sectionMembers p P u :=
      (vertex_mem_fullSubcomplex_iff _).1 ((σ ≫ overObjects.base _ _).app _ a).2
    have h := hmem k
    have e₀ : ((σ ≫ overObjects.base _ _).app _ a).1.1 = ((ι₀ ≫ R) ≫ (sections p u).ι).app _ a :=
      (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ (sections p u : SSet.{u}) => (φ.app _ a).1)
        (overObjects.ι₀_homotopy σ)).symm
    rw [e₀, homVertexEquiv_symm_app_eq_lift_comp_uncurry, Category.assoc,
      MonoidalClosed.uncurry_natural_left] at h
    refine (congrArg (· ∈ P) ?_).mpr h
    exact congrArg (fun b => G.app (op ⦋0⦌) (k, (b, endSimplex (op ⦋0⦌) 0)))
      ((congrArg (fun ψ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ => (∂Δ[n + 1] : SSet.{u}).map ψ.op a)
        (Subsingleton.elim _ (𝟙 _))).trans ((∂Δ[n + 1] : SSet.{u}).map_id_apply _ _)).symm
  have hhp : (sh ≫ G) ≫ p = fst _ _ ≫ A.ι ≫ xB ≫ p := by
    rw [Category.assoc, uncurry_sections_comp, Category.assoc, sections_vertex_comp]
    rfl
  obtain ⟨H, hHh, hH₁, hHp, hH₀⟩ := hp.exists_coreflection_extension hP A hA xB (sh ≫ G) hhp
    (by
      ext d ⟨⟨k, z⟩, hz⟩
      exact congrArg (fun φ : K ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ X => φ.app d (k, ⟨z, hz⟩)) hG₁)
    (fun b => hG₀ _ _)
    fun m b _ hb => by
      let L : Fin (n + 2) := Fin.last (n + 1)
      let w := (K ⊗ Δ[n + 1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b
      have h₀ : w.2 = (boundaryVertex.{u} n L).1 := by
        have hs : Function.Surjective (stdSimplex.asOrderHom b.2) := by
          by_contra h
          exact hb h
        obtain ⟨l, hl⟩ := hs L
        refine stdSimplex.ext _ _ fun i => ?_
        exact le_antisymm (Fin.le_last _)
          (hl.ge.trans ((stdSimplex.asOrderHom b.2).monotone (Fin.le_last l)))
      have hσe : SSet.yonedaEquiv.symm e = SSet.yonedaEquiv.symm (boundaryVertex n L) ≫ σ :=
        SSet.yonedaEquiv.injective (by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact hσ.symm)
      refine (congrArg (IsFibreCoreflection p P) ?_).mpr (he w.1)
      rw [sectionArrow, hσe, overObjects.homotopy_comp, Category.assoc,
        MonoidalClosed.uncurry_natural_left]
      ext d t
      refine congrArg (fun z => G.app d (K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op w.1, (z, t))) ?_
      exact (Subtype.ext (congrArg ((Δ[n + 1] : SSet.{u}).map
        (SimplexCategory.const d.unop ⦋0⦌ 0).op) h₀)).trans
        (congrArg (fun φ : d.unop ⟶ ⦋0⦌ => (∂Δ[n + 1] : SSet.{u}).map φ.op (boundaryVertex n L))
          (Subsingleton.elim _ _))
  -- back to sections
  let sh' : K ⊗ ((Δ[n + 1] : SSet.{u}) ⊗ Δ[1]) ⟶ (K ⊗ Δ[n + 1]) ⊗ Δ[1] :=
    lift (lift (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)
  obtain ⟨R', hR'⟩ := exists_hom_sections (π := p) (u := u) (sh' ≫ H) (by
    rw [Category.assoc, hHp, Category.assoc, sections_vertex_comp]
    rfl)
  have hmem : ∀ y : (Δ[n + 1] : SSet.{u}) _⦋0⦌, (ι₀ ≫ R').app _ y ∈ sectionMembers p P u :=
    fun y k => by
      rw [show ((ι₀ ≫ R').app _ y).1 = ((ι₀ ≫ R') ≫ (sections p u).ι).app _ y from rfl,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry, Category.assoc,
        MonoidalClosed.uncurry_natural_left, hR']
      refine (congrArg (· ∈ P) ?_).mpr (hH₀ (k, y))
      exact congrArg (fun z => H.app (op ⦋0⦌) ((k, z), endSimplex (op ⦋0⦌) 0))
        ((congrArg (fun ψ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ => (Δ[n + 1] : SSet.{u}).map ψ.op y)
          (Subsingleton.elim _ (𝟙 _))).trans ((Δ[n + 1] : SSet.{u}).map_id_apply _ _))
  have hA' : (∂Δ[n + 1].ι ▷ Δ[1]) ≫ R' = R := by
    refine sections_hom_ext ?_
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hR']
    ext d ⟨k, ⟨z, t⟩⟩
    exact congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ X => φ.app d (⟨(k, z.1), z.2⟩, t)) hHh
  refine ⟨overObjects.mk (Subcomplex.lift (ι₀ ≫ R') (range_le_fullSubcomplex _ hmem)) R'
    (Subcomplex.lift_ι _ _).symm ?_, overObjects.hom_ext ?_ ?_⟩
  · refine sections_hom_ext ?_
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hR', uncurry_const_sections]
    ext d ⟨k, y⟩
    exact congrArg (fun φ : (K ⊗ Δ[n + 1] : SSet.{u}) ⟶ X => φ.app d (k, y)) hH₁
  · rw [Category.assoc, overObjects.mk_base,
      ← cancel_mono (fullSubcomplex (sections p u : SSet.{u}) (sectionMembers p P u)).ι,
      Category.assoc, Subcomplex.lift_ι, ← ι₀_comp_assoc, hA']
    exact overObjects.ι₀_homotopy σ
  · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, hA']

end InfinityCat
