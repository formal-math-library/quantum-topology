import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalTransport

/-!
# Vertical arrows over a finer base

Let `r : N ⟶ A` and `ρ : A ⟶ S`.  An arrow that is vertical over `A` is vertical over `S`, and
if it is final (initial) among the arrows vertical over `S`, over their targets (sources), it is
so among those vertical over `A`: a filler that is vertical over `S` traces in `A` a cylinder
that is constant on the boundary, and lifting this cylinder makes the filler vertical over `A`.
So adjoints relative to `S` of maps over `A` can be chosen relative to `A` (compare Lurie,
*Higher algebra*, Proposition 7.3.2.5).

## Main definitions and results

* `InfinityCat.vertArrows.toBase`: the comparison of the two simplicial sets of vertical arrows.
* `InfinityCat.vertArrows.isFinalOver_of_toBase`, `InfinityCat.vertArrows.isInitialOver_of_toBase`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {X₀ X₁ N A S T : SSet.{u}}

/-- The larger of two points of the interval. -/
abbrev intervalMax : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  mapOfPair ⟨fun x => max x.1 x.2, fun _ _ h => max_le_max h.1 h.2⟩

/-- The smaller of two points of the interval. -/
abbrev intervalMin : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  mapOfPair ⟨fun x => min x.1 x.2, fun _ _ h => min_le_min h.1 h.2⟩

/-- The map of squares of cylinders to cylinders given by a map of the square to the interval. -/
abbrev squareToCylinder (m : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1]) (T : SSet.{u}) :
    Δ[1] ⊗ Δ[1] ⊗ T ⟶ (Δ[1] ⊗ T : SSet.{u}) :=
  lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ m) (snd _ _ ≫ snd _ _)

/-- The map of squares of cylinders is natural in the base. -/
theorem squareToCylinder_naturality (m : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1]) {T' : SSet.{u}}
    (f : T' ⟶ T) : (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ f) ≫ squareToCylinder m T =
      squareToCylinder m T' ≫ (Δ[1] : SSet.{u}) ◁ f := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [lift_fst, whiskerLeft_fst, ← Category.assoc, comp_lift]
    simp
  · simp

/-- The square over a constant cylinder is constant. -/
theorem squareToCylinder_snd (m : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1]) (T : SSet.{u}) :
    squareToCylinder m T ≫ snd _ _ = snd _ _ ≫ snd _ _ :=
  lift_snd _ _

/-- The larger of `s` and `0` is `s`. -/
theorem endIncl_zero_squareToCylinder_max (T : SSet.{u}) :
    endIncl 0 (Δ[1] ⊗ T) ≫ squareToCylinder intervalMax T = 𝟙 _ := by
  ext ⟨⟨d⟩⟩ z
  · exact congrArg Fin.val (max_eq_right (Fin.zero_le _))
  · rfl

/-- The larger of `s` and `1` is `1`. -/
theorem endIncl_one_squareToCylinder_max (T : SSet.{u}) :
    endIncl 1 (Δ[1] ⊗ T) ≫ squareToCylinder intervalMax T = snd _ _ ≫ endIncl 1 T := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · ext ⟨⟨d⟩⟩ z
    exact congrArg Fin.val (max_eq_left (Fin.le_last _))
  · simp

/-- The larger of `0` and `t` is `t`. -/
theorem whiskerLeft_endIncl_zero_squareToCylinder_max (T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ◁ endIncl 0 T ≫ squareToCylinder intervalMax T = 𝟙 _ := by
  ext ⟨⟨d⟩⟩ z
  · exact congrArg Fin.val (max_eq_left (Fin.zero_le _))
  · rfl

/-- The larger of `1` and `t` is `1`. -/
theorem whiskerLeft_endIncl_one_squareToCylinder_max (T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ◁ endIncl 1 T ≫ squareToCylinder intervalMax T =
      snd _ _ ≫ endIncl 1 T := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · ext ⟨⟨d⟩⟩ z
    exact congrArg Fin.val (max_eq_right (Fin.le_last _))
  · simp

/-- The smaller of `s` and `1` is `s`. -/
theorem endIncl_one_squareToCylinder_min (T : SSet.{u}) :
    endIncl 1 (Δ[1] ⊗ T) ≫ squareToCylinder intervalMin T = 𝟙 _ := by
  ext ⟨⟨d⟩⟩ z
  · exact congrArg Fin.val (min_eq_right (Fin.le_last _))
  · rfl

/-- The smaller of `s` and `0` is `0`. -/
theorem endIncl_zero_squareToCylinder_min (T : SSet.{u}) :
    endIncl 0 (Δ[1] ⊗ T) ≫ squareToCylinder intervalMin T = snd _ _ ≫ endIncl 0 T := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · ext ⟨⟨d⟩⟩ z
    exact congrArg Fin.val (min_eq_left (Fin.zero_le _))
  · simp

/-- The smaller of `1` and `t` is `t`. -/
theorem whiskerLeft_endIncl_one_squareToCylinder_min (T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ◁ endIncl 1 T ≫ squareToCylinder intervalMin T = 𝟙 _ := by
  ext ⟨⟨d⟩⟩ z
  · exact congrArg Fin.val (min_eq_left (Fin.le_last _))
  · rfl

/-- The smaller of `0` and `t` is `0`. -/
theorem whiskerLeft_endIncl_zero_squareToCylinder_min (T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ◁ endIncl 0 T ≫ squareToCylinder intervalMin T =
      snd _ _ ≫ endIncl 0 T := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · ext ⟨⟨d⟩⟩ z
    exact congrArg Fin.val (min_eq_right (Fin.zero_le _))
  · simp

namespace vertArrows

variable {r : N ⟶ A} {f₀ : X₀ ⟶ N} {f₁ : X₁ ⟶ N} (ρ : A ⟶ S)

/-- An arrow vertical over `A` is one vertical over `S`. -/
theorem exists_toBase :
    ∃ c : vertArrows r f₀ f₁ ⟶ vertArrows (r ≫ ρ) f₀ f₁,
      c ≫ π₀ _ f₀ f₁ = π₀ r f₀ f₁ ∧ c ≫ π₁ _ f₀ f₁ = π₁ r f₀ f₁ ∧
        arrow c = arrow (𝟙 (vertArrows r f₀ f₁)) :=
  exists_lift _ _ _
    ((endIncl_zero_arrow (𝟙 _)).trans (Category.id_comp _))
    ((endIncl_one_arrow (𝟙 _)).trans (Category.id_comp _))
    (by
      rw [← Category.assoc, arrow_comp_proj]
      simp only [Category.assoc, Category.id_comp])

/-- The comparison of vertical arrows. -/
noncomputable def toBase : vertArrows r f₀ f₁ ⟶ vertArrows (r ≫ ρ) f₀ f₁ :=
  (exists_toBase ρ).choose

/-- The comparison keeps the source object. -/
theorem toBase_π₀ : toBase ρ ≫ π₀ _ f₀ f₁ = π₀ r f₀ f₁ :=
  (exists_toBase ρ).choose_spec.1

/-- The comparison keeps the target object. -/
theorem toBase_π₁ : toBase ρ ≫ π₁ _ f₀ f₁ = π₁ r f₀ f₁ :=
  (exists_toBase ρ).choose_spec.2.1

/-- The comparison keeps the cylinder. -/
theorem arrow_toBase (m : T ⟶ vertArrows r f₀ f₁) : arrow (m ≫ toBase ρ) = arrow m := by
  rw [arrow_comp, toBase, (exists_toBase ρ).choose_spec.2.2, ← arrow_comp, Category.comp_id]

/-- Finality among the arrows vertical over `S` implies finality among those over `A`. -/
theorem isFinalOver_of_toBase [Quasicategory A] [InnerFibration r] [InnerFibration (f₀ ≫ r)]
    {z : (vertArrows r f₀ f₁) _⦋0⦌}
    (hz : IsFinalOver (π₁ (r ≫ ρ) f₀ f₁) ((toBase ρ).app _ z)) :
    IsFinalOver (π₁ r f₀ f₁) z := by
  intro n σ τ hστ hσz
  obtain ⟨l, hlσ, hlτ⟩ := hz n (σ ≫ toBase ρ) τ (by rw [Category.assoc, toBase_π₁, hστ])
    (congrArg ((toBase ρ).app _) hσz)
  let B : SSet.{u} := Δ[n + 1]
  let ι : (∂Δ[n + 1] : SSet.{u}) ⟶ B := ∂Δ[n + 1].ι
  let H : Δ[1] ⊗ B ⟶ N := arrow l
  have hH : (Δ[1] : SSet.{u}) ◁ ι ≫ H = arrow σ := by
    rw [← arrow_comp, hlσ, arrow_toBase]
  have hvert : ∀ b : B _⦋0⦌, b ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := fun b => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  -- the source object, moved along the cylinder that the filler traces
  obtain ⟨x, hxσ, hx₀, hxr⟩ := exists_lift_homotopy_zero (p := f₀ ≫ r) ∂Δ[n + 1] hvert
    (snd _ _ ≫ σ ≫ π₀ r f₀ f₁) (l ≫ π₀ _ f₀ f₁) (H ≫ r)
    (by
      rw [lift_snd_assoc, Category.id_comp, ← toBase_π₀ ρ, ← Category.assoc, ← hlσ,
        Category.assoc])
    (by rw [← Category.assoc _ H r, hH, arrow_comp_proj]; simp only [Category.assoc])
    (by rw [← Category.assoc _ H r, endIncl_zero_arrow]; simp only [Category.assoc])
    (fun m b _ _ => by
      refine (congrArg (IsCoCartesianEdge (f₀ ≫ r)) (cylinderEdge_snd _ _)).mpr ?_
      exact isCoCartesianEdge_σ_zero' inferInstance _)
  -- the arrow, moved along the same cylinder
  let E := endsUnion ι
  let u : Fin 2 → (Δ[1] ⊗ B ⟶ N) := ![x ≫ f₀, snd _ _ ≫ τ ≫ f₁]
  obtain ⟨g', hg'u, hg'c⟩ := endsUnion.exists_desc (Z := (ihom (Δ[1] : SSet.{u})).obj N) ι
    (fun ε => curry (u ε)) (curry (snd _ _ ≫ arrow σ)) (fun ε => by
      rw [← curry_natural_left, ← curry_natural_left, whiskerLeft_snd_assoc]
      refine congrArg _ ?_
      match ε with
      | 0 =>
        change _ = _ ≫ x ≫ f₀
        rw [endIncl_zero_arrow, reassoc_of% hxσ]
      | 1 =>
        change _ = _ ≫ snd _ _ ≫ τ ≫ f₁
        rw [endIncl_one_arrow, whiskerLeft_snd_assoc, reassoc_of% hστ])
  let g : Δ[1] ⊗ (E : SSet.{u}) ⟶ N := uncurry g'
  have hgu : ∀ ε, (Δ[1] : SSet.{u}) ◁ endsUnion.ofEnd ι ε ≫ g = u ε := fun ε => by
    rw [← uncurry_natural_left, hg'u, uncurry_curry]
  have hgc : (Δ[1] : SSet.{u}) ◁ endsUnion.ofCylinder ι ≫ g = snd _ _ ≫ arrow σ := by
    rw [← uncurry_natural_left, hg'c, uncurry_curry]
  have hEvert : ∀ b : (Δ[1] ⊗ B : SSet.{u}) _⦋0⦌, b ∈ E.obj (op ⦋0⦌) := fun b =>
    Or.inr ⟨(b.1, ⟨b.2, hvert _⟩), rfl⟩
  let w : Δ[1] ⊗ (Δ[1] ⊗ B) ⟶ A := squareToCylinder intervalMax B ≫ H ≫ r
  have hτ' : endIncl 1 B ≫ H = τ ≫ f₁ := by
    rw [endIncl_one_arrow, ← Category.assoc, hlτ]
  have hgw : g ≫ r = (Δ[1] : SSet.{u}) ◁ E.ι ≫ w := by
    refine curry_injective (endsUnion.hom_ext ι (fun ε => ?_) ?_)
    · rw [← curry_natural_left, ← curry_natural_left, ← Category.assoc _ g r, hgu,
        ← whiskerLeft_comp_assoc, endsUnion.ofEnd_ι, ← Category.assoc]
      refine congrArg _ ?_
      match ε with
      | 0 =>
        rw [whiskerLeft_endIncl_zero_squareToCylinder_max, Category.id_comp, ← hxr]
        exact Category.assoc _ _ _
      | 1 =>
        rw [whiskerLeft_endIncl_one_squareToCylinder_max, Category.assoc,
          ← Category.assoc (endIncl 1 B) H r, hτ']
        change (snd _ _ ≫ τ ≫ f₁) ≫ r = _
        rw [Category.assoc]
    · rw [← curry_natural_left, ← curry_natural_left, ← Category.assoc _ g r, hgc,
        ← whiskerLeft_comp_assoc, endsUnion.ofCylinder_ι, ← Category.assoc,
        squareToCylinder_naturality]
      refine congrArg _ ?_
      simp only [Category.assoc]
      rw [← Category.assoc ((Δ[1] : SSet.{u}) ◁ ι) H r, hH]
      rw [arrow_comp_proj, ← Category.assoc (squareToCylinder _ _),
        squareToCylinder_snd, Category.assoc]
  obtain ⟨L, hLE, -, hLr⟩ := exists_lift_homotopy_zero (p := r) E hEvert g H w
    (endsUnion.hom_ext ι (fun ε => by
      rw [endIncl_naturality_assoc, hgu, ← Category.assoc _ E.ι, endsUnion.ofEnd_ι]
      match ε with
      | 0 =>
        change endIncl 0 _ ≫ x ≫ f₀ = _
        rw [endIncl_zero_arrow, reassoc_of% hx₀]
      | 1 =>
        change endIncl 0 _ ≫ snd _ _ ≫ τ ≫ f₁ = _
        rw [lift_snd_assoc, Category.id_comp, hτ']) (by
      rw [endIncl_naturality_assoc, hgc, lift_snd_assoc, Category.id_comp, ← Category.assoc _ E.ι,
        endsUnion.ofCylinder_ι, hH]))
    hgw
    (by rw [← Category.assoc, endIncl_zero_squareToCylinder_max, Category.id_comp])
    (fun m b _ _ => by
      obtain ⟨y, hy⟩ : ∃ y, (endsUnion.ofCylinder ι).app _ y =
          (⟨(Δ[1] ⊗ B : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b, hEvert _⟩ :
            (E : SSet.{u}) _⦋0⦌) := ⟨(_, ⟨_, hvert _⟩), rfl⟩
      refine (congrArg (fun z => IsCoCartesianEdge r (cylinderEdge g z)) hy).mp ?_
      rw [← cylinderEdge_whiskerLeft, hgc, cylinderEdge_snd]
      exact isCoCartesianEdge_σ_zero' inferInstance _)
  have hLu : ∀ ε, (Δ[1] : SSet.{u}) ◁ endIncl ε B ≫ L = u ε := fun ε => by
    rw [← endsUnion.ofEnd_ι ι ε, whiskerLeft_comp_assoc, hLE, hgu]
  have hLc : (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ ι) ≫ L = snd _ _ ≫ arrow σ := by
    rw [← endsUnion.ofCylinder_ι ι, whiskerLeft_comp_assoc, hLE, hgc]
  obtain ⟨l', hl'₀, hl'₁, hl'a⟩ := exists_lift (q := r) (f₀ := f₀) (f₁ := f₁)
    (endIncl 1 B ≫ x) τ (endIncl 1 _ ≫ L)
    (by rw [endIncl_naturality_assoc, hLu 0, Category.assoc]; rfl)
    (by
      rw [endIncl_naturality_assoc, hLu 1]
      change endIncl 1 _ ≫ snd _ _ ≫ τ ≫ f₁ = _
      rw [lift_snd_assoc, Category.id_comp])
    (by
      rw [Category.assoc, hLr, ← Category.assoc, endIncl_one_squareToCylinder_max, Category.assoc,
        Category.assoc, hxr])
  refine ⟨l', hom_ext ?_ ?_ ?_, hl'₁⟩
  · rw [Category.assoc, hl'₀, endIncl_naturality_assoc, hxσ, lift_snd_assoc, Category.id_comp]
  · rw [Category.assoc, hl'₁, hστ]
  · rw [arrow_comp, hl'a, endIncl_naturality_assoc, hLc, lift_snd_assoc, Category.id_comp]

/-- Initiality among the arrows vertical over `S` implies initiality among those over `A`. -/
theorem isInitialOver_of_toBase [Quasicategory A] [InnerFibration r] [InnerFibration (f₁ ≫ r)]
    {z : (vertArrows r f₀ f₁) _⦋0⦌}
    (hz : IsInitialOver (π₀ (r ≫ ρ) f₀ f₁) ((toBase ρ).app _ z)) :
    IsInitialOver (π₀ r f₀ f₁) z := by
  intro n σ τ hστ hσz
  obtain ⟨l, hlσ, hlτ⟩ := hz n (σ ≫ toBase ρ) τ (by rw [Category.assoc, toBase_π₀, hστ])
    (congrArg ((toBase ρ).app _) hσz)
  let B : SSet.{u} := Δ[n + 1]
  let ι : (∂Δ[n + 1] : SSet.{u}) ⟶ B := ∂Δ[n + 1].ι
  let H : Δ[1] ⊗ B ⟶ N := arrow l
  have hH : (Δ[1] : SSet.{u}) ◁ ι ≫ H = arrow σ := by
    rw [← arrow_comp, hlσ, arrow_toBase]
  have hvert : ∀ b : B _⦋0⦌, b ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := fun b => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  have hστ₁ : (σ ≫ π₁ r f₀ f₁) ≫ f₁ ≫ r = ι ≫ τ ≫ f₀ ≫ r := by
    rw [Category.assoc, π₁_comp_proj, reassoc_of% hστ]
  -- the target object, moved back along the cylinder that the filler traces
  obtain ⟨x, hxσ, hx₁, hxr⟩ := exists_lift_homotopy_one (p := f₁ ≫ r) ∂Δ[n + 1] hvert
    (snd _ _ ≫ σ ≫ π₁ r f₀ f₁) (l ≫ π₁ _ f₀ f₁) (H ≫ r)
    (by
      rw [lift_snd_assoc, Category.id_comp, ← toBase_π₁ ρ, ← Category.assoc, ← hlσ,
        Category.assoc])
    (by
      rw [← Category.assoc _ H r, hH, arrow_comp_proj, Category.assoc, Category.assoc,
        π₁_comp_proj])
    (by rw [← Category.assoc _ H r, endIncl_one_arrow]; simp only [Category.assoc])
    (fun m b _ _ => by
      refine (congrArg (fun e => Nonempty (Edge.mk' e).InvStruct) (cylinderEdge_snd _ _)).mpr ?_
      exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩)
  -- the arrow, moved back along the same cylinder
  let E := endsUnion ι
  let u : Fin 2 → (Δ[1] ⊗ B ⟶ N) := ![snd _ _ ≫ τ ≫ f₀, x ≫ f₁]
  obtain ⟨g', hg'u, hg'c⟩ := endsUnion.exists_desc (Z := (ihom (Δ[1] : SSet.{u})).obj N) ι
    (fun ε => curry (u ε)) (curry (snd _ _ ≫ arrow σ)) (fun ε => by
      rw [← curry_natural_left, ← curry_natural_left, whiskerLeft_snd_assoc]
      refine congrArg _ ?_
      match ε with
      | 0 =>
        change _ = _ ≫ snd _ _ ≫ τ ≫ f₀
        rw [endIncl_zero_arrow, whiskerLeft_snd_assoc, reassoc_of% hστ]
      | 1 =>
        change _ = _ ≫ x ≫ f₁
        rw [endIncl_one_arrow, reassoc_of% hxσ])
  let g : Δ[1] ⊗ (E : SSet.{u}) ⟶ N := uncurry g'
  have hgu : ∀ ε, (Δ[1] : SSet.{u}) ◁ endsUnion.ofEnd ι ε ≫ g = u ε := fun ε => by
    rw [← uncurry_natural_left, hg'u, uncurry_curry]
  have hgc : (Δ[1] : SSet.{u}) ◁ endsUnion.ofCylinder ι ≫ g = snd _ _ ≫ arrow σ := by
    rw [← uncurry_natural_left, hg'c, uncurry_curry]
  have hEvert : ∀ b : (Δ[1] ⊗ B : SSet.{u}) _⦋0⦌, b ∈ E.obj (op ⦋0⦌) := fun b =>
    Or.inr ⟨(b.1, ⟨b.2, hvert _⟩), rfl⟩
  let w : Δ[1] ⊗ (Δ[1] ⊗ B) ⟶ A := squareToCylinder intervalMin B ≫ H ≫ r
  have hτ' : endIncl 0 B ≫ H = τ ≫ f₀ := by
    rw [endIncl_zero_arrow, ← Category.assoc, hlτ]
  have hgw : g ≫ r = (Δ[1] : SSet.{u}) ◁ E.ι ≫ w := by
    refine curry_injective (endsUnion.hom_ext ι (fun ε => ?_) ?_)
    · rw [← curry_natural_left, ← curry_natural_left, ← Category.assoc _ g r, hgu,
        ← whiskerLeft_comp_assoc, endsUnion.ofEnd_ι, ← Category.assoc]
      refine congrArg _ ?_
      match ε with
      | 0 =>
        rw [whiskerLeft_endIncl_zero_squareToCylinder_min, Category.assoc,
          ← Category.assoc (endIncl 0 B) H r, hτ']
        change (snd _ _ ≫ τ ≫ f₀) ≫ r = _
        rw [Category.assoc]
      | 1 =>
        rw [whiskerLeft_endIncl_one_squareToCylinder_min, Category.id_comp, ← hxr]
        exact Category.assoc _ _ _
    · rw [← curry_natural_left, ← curry_natural_left, ← Category.assoc _ g r, hgc,
        ← whiskerLeft_comp_assoc, endsUnion.ofCylinder_ι, ← Category.assoc,
        squareToCylinder_naturality]
      refine congrArg _ ?_
      simp only [Category.assoc]
      rw [← Category.assoc ((Δ[1] : SSet.{u}) ◁ ι) H r, hH]
      rw [arrow_comp_proj, ← Category.assoc (squareToCylinder _ _),
        squareToCylinder_snd, Category.assoc]
  obtain ⟨L, hLE, -, hLr⟩ := exists_lift_homotopy_one (p := r) E hEvert g H w
    (endsUnion.hom_ext ι (fun ε => by
      rw [endIncl_naturality_assoc, hgu, ← Category.assoc _ E.ι, endsUnion.ofEnd_ι]
      match ε with
      | 0 =>
        change endIncl 1 _ ≫ snd _ _ ≫ τ ≫ f₀ = _
        rw [lift_snd_assoc, Category.id_comp, hτ']
      | 1 =>
        change endIncl 1 _ ≫ x ≫ f₁ = _
        rw [endIncl_one_arrow, reassoc_of% hx₁]) (by
      rw [endIncl_naturality_assoc, hgc, lift_snd_assoc, Category.id_comp, ← Category.assoc _ E.ι,
        endsUnion.ofCylinder_ι, hH]))
    hgw
    (by rw [← Category.assoc, endIncl_one_squareToCylinder_min, Category.id_comp])
    (fun m b _ _ => by
      obtain ⟨y, hy⟩ : ∃ y, (endsUnion.ofCylinder ι).app _ y =
          (⟨(Δ[1] ⊗ B : SSet.{u}).map
            (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b, hEvert _⟩ :
            (E : SSet.{u}) _⦋0⦌) := ⟨(_, ⟨_, hvert _⟩), rfl⟩
      refine (congrArg (fun z => Nonempty (Edge.mk' (cylinderEdge g z)).InvStruct) hy).mp ?_
      rw [← cylinderEdge_whiskerLeft, hgc, cylinderEdge_snd]
      exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩)
  have hLu : ∀ ε, (Δ[1] : SSet.{u}) ◁ endIncl ε B ≫ L = u ε := fun ε => by
    rw [← endsUnion.ofEnd_ι ι ε, whiskerLeft_comp_assoc, hLE, hgu]
  have hLc : (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ ι) ≫ L = snd _ _ ≫ arrow σ := by
    rw [← endsUnion.ofCylinder_ι ι, whiskerLeft_comp_assoc, hLE, hgc]
  obtain ⟨l', hl'₀, hl'₁, hl'a⟩ := exists_lift (q := r) (f₀ := f₀) (f₁ := f₁)
    τ (endIncl 0 B ≫ x) (endIncl 0 _ ≫ L)
    (by
      rw [endIncl_naturality_assoc, hLu 0]
      change endIncl 0 _ ≫ snd _ _ ≫ τ ≫ f₀ = _
      rw [lift_snd_assoc, Category.id_comp])
    (by rw [endIncl_naturality_assoc, hLu 1, Category.assoc]; rfl)
    (by
      rw [Category.assoc, hLr, ← Category.assoc, endIncl_zero_squareToCylinder_min, Category.assoc,
        ← Category.assoc (endIncl 0 B) H r, hτ', Category.assoc])
  refine ⟨l', hom_ext ?_ ?_ ?_, hl'₀⟩
  · rw [Category.assoc, hl'₀, hστ]
  · rw [Category.assoc, hl'₁, endIncl_naturality_assoc, hxσ, lift_snd_assoc, Category.id_comp]
  · rw [arrow_comp, hl'a, endIncl_naturality_assoc, hLc, lift_snd_assoc, Category.id_comp]

end vertArrows

end InfinityCat
