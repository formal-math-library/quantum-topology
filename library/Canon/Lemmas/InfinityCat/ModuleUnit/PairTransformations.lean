import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.ModuleUnit.CylinderEnds
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.EquivalenceLifting

/-!
# Transformations into a base change of a map equivalent to a projection

Let `r : M ⟶ A` be an inner fibration with `(r, F) : M ⟶ A × N` an equivalence.  An invertible
transformation in `A` between the images of two maps into `M`, with a natural equivalence of
their second components, lifts to an invertible transformation in `M`.  So maps into a base
change of `r` are naturally equivalent when their two components are, and a map into it is an
equivalence when its pair of components is one.

## Main results

* `InfinityCat.IsEquivalence.exists_transformation_over`
* `InfinityCat.IsEquivalence.areNaturallyEquivalent_of_isPullback`
* `InfinityCat.IsEquivalence.of_comp_pair`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {M A N K : SSet.{u}} {r : M ⟶ A} {F : M ⟶ N} [InnerFibration r] [Quasicategory A]

/-- An invertible transformation in the base between the images of two maps with naturally
equivalent second components lifts to one between the maps. -/
theorem IsEquivalence.exists_transformation_over (h : IsEquivalence (lift r F)) {f₀ f₁ : K ⟶ M}
    (α : K ⊗ Δ[1] ⟶ A) (hα₀ : ι₀ ≫ α = f₀ ≫ r) (hα₁ : ι₁ ≫ α = f₁ ≫ r)
    (hα : IsInvertibleTransformation α) (hF : AreNaturallyEquivalent (f₀ ≫ F) (f₁ ≫ F)) :
    ∃ l : K ⊗ Δ[1] ⟶ M, ι₀ ≫ l = f₀ ∧ ι₁ ≫ l = f₁ ∧ l ≫ r = α ∧
      IsInvertibleTransformation l := by
  obtain ⟨G, u, c, u₀, u₁, c₀, c₁, hu, hur⟩ := h.exists_inverse_over
  obtain ⟨b, hb₀, hb₁, hb⟩ := hF
  have := h.1
  let U := cylinderEnds K
  have hU : ∀ v : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌, v ∈ U.obj (op ⦋0⦌) := fun v i => by
    rw [Subsingleton.elim (α := Fin 1) i 0]
  let f : (U : SSet.{u}) ⟶ M := (ρ_ _).inv ≫ cylinderEnds.desc ![fst _ _ ≫ f₀, fst _ _ ≫ f₁]
  have hf : ∀ (j : Fin 2), cylinderEnds.incl K j ≫ f = ![f₀, f₁] j := fun j => by
    rw [show f = (ρ_ _).inv ≫ _ from rfl, rightUnitor_inv_naturality_assoc, cylinderEnds.incl_desc]
    fin_cases j <;> simp
  have hfE : f ≫ lift r F = U.ι ≫ lift α b := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
    rw [cylinderEnds.eq_incl z]
    generalize stdSimplex.asOrderHom z.1.2 0 = j
    refine Eq.trans (congrArg (fun ψ : K ⟶ A ⊗ N => ψ.app d z.1.1)
      (show cylinderEnds.incl K j ≫ f ≫ lift r F = cylinderEnds.incl K j ≫ U.ι ≫ lift α b
        from ?_)) rfl
    rw [reassoc_of% hf j, cylinderEnds.incl_ι_assoc, comp_lift, comp_lift]
    fin_cases j
    · exact congrArg₂ lift hα₀.symm hb₀.symm
    · exact congrArg₂ lift hα₁.symm hb₁.symm
  let T : SSet.{u} := K ⊗ Δ[1]
  have hend : ∀ (ε : Fin 2) {X : SSet.{u}},
      endIncl ε X ≫ (β_ Δ[1] X).hom =
        lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) := fun ε X => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  obtain ⟨L, hL, hL₁, hLr⟩ := exists_lift_homotopy_one (p := r) U hU
    ((β_ Δ[1] (U : SSet.{u})).hom ≫ (f ▷ Δ[1]) ≫ u) (lift α b ≫ G)
    ((β_ Δ[1] T).hom ≫ (lift α b ▷ Δ[1]) ≫ c ≫ fst A N)
    (by
      rw [reassoc_of% hend 1]
      change ι₁ ≫ (f ▷ Δ[1]) ≫ u = _
      rw [← Category.assoc, ι₁_comp, Category.assoc, u₁, reassoc_of% hfE])
    (by
      simp only [Category.assoc, hur]
      rw [← comp_whiskerRight_assoc, hfE, comp_whiskerRight_assoc,
        BraidedCategory.braiding_naturality_right_assoc])
    (by
      rw [reassoc_of% hend 1]
      change _ = ι₁ ≫ (lift α b ▷ Δ[1]) ≫ c ≫ fst A N
      rw [← Category.assoc ι₁, ι₁_comp, Category.assoc]
      exact ((Category.assoc _ _ _).trans (congrArg (lift α b ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ fst A N) c₁).trans (by rw [Category.assoc, lift_fst]))))).symm)
    (fun n v _ _ => by
      have hk := hu (f.app _
        ⟨T.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op v, hU _⟩)
      obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct hk
      refine ⟨I.ofEq (congrArg SSet.yonedaEquiv ?_)⟩
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ u) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst, whiskerRight_fst, braiding_hom_fst_assoc,
          lift_snd_assoc]
        exact (SSet.const_comp (Y := (U : SSet.{u})) _ _).symm
      · simp)
  let l : T ⟶ M := endIncl 0 T ≫ L
  have hl : U.ι ≫ l = f := by
    rw [endIncl_naturality_assoc, hL, reassoc_of% hend 0]
    change ι₀ ≫ (f ▷ Δ[1]) ≫ u = f
    rw [← Category.assoc, ι₀_comp, Category.assoc, u₀, Category.comp_id]
  have hle : ∀ j : Fin 2, lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ l =
      ![f₀, f₁] j := fun j => by
    rw [← cylinderEnds.incl_ι_assoc, hl, hf]
  -- the lift is naturally equivalent to the image of the pair
  have hne : AreNaturallyEquivalent l (lift α b ≫ G) := by
    have hswap : ∀ ε : Fin 2, lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) ≫
        (β_ T Δ[1]).hom = endIncl ε T := fun ε => by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
    refine ⟨(β_ T Δ[1]).hom ≫ L, ?_, ?_, fun t => ?_⟩
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ L) (hswap 0))
    · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ L) (hswap 1))).trans hL₁
    · let t' : (U : SSet.{u}) _⦋0⦌ := ⟨t, hU t⟩
      have e : lift (SSet.const t) (𝟙 Δ[1]) ≫ (β_ T Δ[1]).hom ≫ L =
          lift (SSet.const (f.app _ t')) (𝟙 Δ[1]) ≫ u := by
        have e₀ : lift (SSet.const t) (𝟙 Δ[1]) ≫ (β_ T Δ[1]).hom =
            lift (SSet.const t') (𝟙 Δ[1]) ≫ (β_ (U : SSet.{u}) Δ[1]).hom ≫ Δ[1] ◁ U.ι := by
          refine CartesianMonoidalCategory.hom_ext _ _ (by simp; exact (lift_fst _ _).symm) ?_
          simp only [Category.assoc, braiding_hom_snd, whiskerLeft_snd, lift_fst,
            braiding_hom_snd_assoc, lift_fst_assoc]
          exact (SSet.const_comp (Y := (U : SSet.{u})) t' U.ι).symm
        rw [reassoc_of% e₀, hL, ← Category.assoc (β_ _ _).hom, SymmetricCategory.symmetry,
          Category.id_comp, lift_whiskerRight_assoc, const_comp]
      exact isInvertibleEdge_of_edge_eq
        (f := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const (f.app _ t')) (𝟙 Δ[1]) ≫ u)))
        (congrArg SSet.yonedaEquiv e).symm (hu (f.app _ t'))
  refine ⟨l, hle 0, hle 1, ?_, fun k => ?_⟩
  · rw [Category.assoc, hLr, reassoc_of% hend 0]
    change ι₀ ≫ (lift α b ▷ Δ[1]) ≫ c ≫ fst A N = α
    rw [← Category.assoc ι₀, ι₀_comp, Category.assoc, reassoc_of% c₀, lift_fst]
  · have : Quasicategory (Δ[1] : SSet.{u}) := SSet.ChainColimit.quasicategory_stdSimplex 1
    let κ : Δ[1] ⟶ T := lift (SSet.const k) (𝟙 _)
    let e : Edge (X := (Δ[1] : SSet.{u})) _ _ := Edge.mk' (SSet.yonedaEquiv (𝟙 Δ[1]))
    have he : ∀ φ : Δ[1] ⟶ M, (e.map φ).edge = SSet.yonedaEquiv φ := fun φ =>
      ((SSet.yonedaEquiv_comp (𝟙 _) φ).symm.trans (by rw [Category.id_comp]))
    have hG : IsInvertibleEdge (e.map (κ ≫ lift α b ≫ G)) := by
      refine isInvertibleEdge_of_edge_eq ?_
        (IsInvertibleEdge.map (isInvertibleEdge_tensor (hα k) (hb k)) G)
      rw [he]
      refine Eq.trans ?_ (SSet.yonedaEquiv_comp (κ ≫ lift α b) G).symm
      refine congrArg (G.app _) ?_
      rw [comp_lift]
      rfl
    exact isInvertibleEdge_of_edge_eq (he (κ ≫ l))
      ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent (hne.comp_left κ) e).2 hG)

variable {X S : SSet.{u}} {t : X ⟶ M} {p : X ⟶ S} {g : S ⟶ A} [Quasicategory S]

/-- Maps into a base change are naturally equivalent when both of their components are. -/
theorem IsEquivalence.areNaturallyEquivalent_of_isPullback (h : IsEquivalence (lift r F))
    (sq : IsPullback t p r g) {f₀ f₁ : K ⟶ X}
    (hp : AreNaturallyEquivalent (f₀ ≫ p) (f₁ ≫ p))
    (hF : AreNaturallyEquivalent (f₀ ≫ t ≫ F) (f₁ ≫ t ≫ F)) :
    AreNaturallyEquivalent f₀ f₁ := by
  have : InnerFibration p := ⟨MorphismProperty.of_isPullback sq InnerFibration.mem⟩
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨a, ha₀, ha₁, ha⟩ := hp
  obtain ⟨l, hl₀, hl₁, hlr, hl⟩ := h.exists_transformation_over (f₀ := f₀ ≫ t) (f₁ := f₁ ≫ t)
    (a ≫ g) (by rw [reassoc_of% ha₀, Category.assoc, sq.w])
    (by rw [reassoc_of% ha₁, Category.assoc, sq.w])
    (fun k => isInvertibleEdge_of_edge_eq (by
        rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl) ((ha k).map g))
    (by simpa only [Category.assoc] using hF)
  refine ⟨sq.lift l a hlr, sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_, fun k => ?_⟩
  · rw [Category.assoc, sq.lift_fst, hl₀]
  · rw [Category.assoc, sq.lift_snd, ha₀]
  · rw [Category.assoc, sq.lift_fst, hl₁]
  · rw [Category.assoc, sq.lift_snd, ha₁]
  let e : Edge (X := X) _ _ :=
    Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ sq.lift l a hlr))
  have := h.1
  refine (isInvertibleEdge_iff_edge e).2 ?_
  refine IsCoCartesianEdge.isInvertibleEdge_of_base (p := p) inferInstance e
    (IsCoCartesianEdge.of_isPullback sq
      (isCoCartesianEdge_of_isInvertibleEdge inferInstance (e.map t) ?_)) ?_
  · refine (isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_of_edge_eq ?_ (hl k))
    change SSet.yonedaEquiv _ = t.app _ (SSet.yonedaEquiv _)
    rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_fst]
  · refine (isInvertibleEdge_iff_edge (e.map p)).1 (isInvertibleEdge_of_edge_eq ?_ (ha k))
    change SSet.yonedaEquiv _ = p.app _ (SSet.yonedaEquiv _)
    rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_snd]

/-- A map into a base change is an equivalence when its pair of components is one. -/
theorem IsEquivalence.of_comp_pair (h : IsEquivalence (lift r F)) (sq : IsPullback t p r g)
    {S' P : SSet.{u}} {e : S ⟶ S'} (he : IsEquivalence e) {E : P ⟶ X}
    (hE : IsEquivalence (E ≫ lift (p ≫ e) (t ≫ F))) : IsEquivalence E := by
  have : InnerFibration p := ⟨MorphismProperty.of_isPullback sq InnerFibration.mem⟩
  obtain ⟨hP, hS', G, hG₁, hG₂⟩ := id hE
  let ψ := lift (p ≫ e) (t ≫ F)
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨-, -, e', he₁, -⟩ := id he
  refine ⟨hP, inferInstance, ψ ≫ G, by simpa only [ψ, Category.assoc] using hG₁, ?_⟩
  have key : AreNaturallyEquivalent ((ψ ≫ G ≫ E) ≫ ψ) ψ := by
    simpa only [ψ, Category.assoc, Category.comp_id] using hG₂.comp_left ψ
  rw [Category.assoc]
  refine h.areNaturallyEquivalent_of_isPullback sq ?_ ?_
  · have h₁ := (key.comp_right (fst _ _)).comp_right e'
    simp only [ψ, Category.assoc, lift_fst] at h₁
    have h₂ : ∀ f : X ⟶ S, AreNaturallyEquivalent f (f ≫ e ≫ e') := fun f => by
      simpa only [Category.comp_id] using he₁.comp_left f
    exact ((h₂ _).trans (by simpa only [ψ, Category.assoc] using h₁)).trans
      (by simpa only [Category.id_comp] using (h₂ p).symm)
  · have h₁ := key.comp_right (snd _ _)
    simp only [ψ, Category.assoc, lift_snd] at h₁
    simpa only [ψ, Category.assoc, Category.id_comp] using h₁

end InfinityCat
