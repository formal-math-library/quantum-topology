import Canon.InfinityCat.MappingFibration
import Canon.Lemmas.InfinityCat.MarkedCylinderExtension
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Right Kan extension of coCartesian sections from a simplicial subset

In a quasicategory `B` the arrows whose target lies in a simplicial subset `A` are deformed, over
every simplex of `B`, onto those out of its first vertex, by composition. So coCartesian sections
extend from `A` to `B` as soon as, at every vertex `b`, they extend from the end `1` over the
cylinder of the arrows from `b` into `A`: the condition that they be right Kan extended.

## Main results

* `InfinityCat.arrowsInto`, `InfinityCat.arrowsInto.evaluation`.
* `InfinityCat.arrowsInto.exists_deformation`.
* `InfinityCat.isStablyExtendable_of_arrowsInto`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The value at a point of the interval of a family of arrows, in terms of the uncurried map. -/
theorem comp_evalAt_uncurry {Z B : SSet.{u}} (g : Z ⟶ (ihom (Δ[1] : SSet.{u})).obj B)
    (i : (Δ[1] : SSet.{u}) _⦋0⦌) :
    g ≫ SSet.evalAt B i = lift (SSet.const i) (𝟙 Z) ≫ MonoidalClosed.uncurry g := by
  rw [SSet.evalAt, comp_lift_assoc, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc,
    SSet.comp_const, Category.comp_id, Category.id_comp]

variable {B : SSet.{u}}

/-- The arrows with target in a simplicial subset. -/
noncomputable abbrev arrowsInto (A : B.Subcomplex) :
    ((ihom (Δ[1] : SSet.{u})).obj B).Subcomplex :=
  A.preimage (arrowTarget B)

namespace MappingFamily

variable {W K : SSet.{u}} (r : W ⟶ B) (y : K ⟶ B)

/-- The two projections of the pullback of a family agree in the base. -/
theorem toFamily_comp : toFamily r y ≫ r = toBase r y ≫ y := by
  ext Δ w
  exact w.2

/-- A pair of compatible maps factors through the pullback of a family. -/
theorem range_lift_le_family {Z : SSet.{u}} {f : Z ⟶ W} {g : Z ⟶ K} (h : f ≫ r = g ≫ y) :
    Subcomplex.range (lift f g) ≤ family r y := by
  rintro Δ _ ⟨z, rfl⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) z

end MappingFamily

namespace arrowsInto

variable (A : B.Subcomplex)

/-- The evaluation of the arrows into `A`. -/
noncomputable def evaluation : (arrowsInto A : SSet.{u}) ⊗ Δ[1] ⟶ B :=
  lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry (arrowsInto A).ι

/-- The source of an arrow into `A`. -/
noncomputable abbrev source : (arrowsInto A : SSet.{u}) ⟶ B := ι₀ ≫ evaluation A

/-- Evaluation of a family of arrows into `A`. -/
theorem whiskerRight_evaluation {Z : SSet.{u}} (g : Z ⟶ (arrowsInto A : SSet.{u})) :
    g ▷ Δ[1] ≫ evaluation A =
      lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry (g ≫ (arrowsInto A).ι) := by
  rw [evaluation, MonoidalClosed.uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The targets of the arrows into `A` lie in `A`. -/
theorem range_ι₁_evaluation : Subcomplex.range (ι₁ ≫ evaluation A) ≤ A := by
  rintro Δ _ ⟨w, rfl⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (comp_evalAt_uncurry (arrowsInto A).ι (stdSimplex.obj₀Equiv.symm 1)) Δ) w
  exact (congrArg (· ∈ A.obj Δ) h).mp w.2

/-- The constant arrows at the simplices of `A`. -/
noncomputable def ofMem : (A : SSet.{u}) ⟶ (arrowsInto A : SSet.{u}) :=
  Subcomplex.lift (A.ι ≫ constantArrows B) (by
    rintro Δ _ ⟨a, rfl⟩
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (constantArrows_evalAt B (stdSimplex.obj₀Equiv.symm 1)) Δ) a.1
    exact (congrArg (· ∈ A.obj Δ) h).mpr a.2)

theorem ofMem_ι : ofMem A ≫ (arrowsInto A).ι = A.ι ≫ constantArrows B := rfl

theorem ofMem_evaluation : ofMem A ▷ Δ[1] ≫ evaluation A = fst _ _ ≫ A.ι := by
  rw [whiskerRight_evaluation, ofMem_ι, MonoidalClosed.uncurry_natural_left,
    constantArrows, MonoidalClosed.uncurry_curry, whiskerLeft_snd, lift_snd_assoc]

theorem ofMem_source : ofMem A ≫ source A = A.ι := by
  rw [← ι₀_comp_assoc, ofMem_evaluation]
  rfl

/-- The map of the square to the triangle that collapses the side `{*} × {1}` to the last
vertex. -/
noncomputable def squareToTriangle : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  mapOfPair
    { toFun := fun w => if w.2 = 1 then 2 else w.1.castSucc
      monotone' := by decide }

variable [Quasicategory B]

/-- Two composable homotopies span a square: one is the bottom, the other is a side and the top is
constant. -/
theorem exists_square {F : SSet.{u}} (a b : F ⊗ Δ[1] ⟶ B) (hab : ι₁ ≫ a = ι₀ ≫ b) :
    ∃ G : Δ[1] ⊗ (Δ[1] ⊗ F) ⟶ B,
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] ⊗ F)) ≫ G =
        lift (snd _ _) (fst _ _) ≫ a ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] ⊗ F)) ≫ G =
        snd _ _ ≫ ι₁ ≫ b ∧
      Δ[1] ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 F) ≫ G =
        lift (snd _ _) (fst _ _) ≫ b := by
  let P₀₁ : (F ⊗ Δ[2]).Subcomplex :=
    (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).preimage (snd F Δ[2])
  let P₁₂ : (F ⊗ Δ[2]).Subcomplex :=
    (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).preimage (snd F Δ[2])
  obtain ⟨g, hg₀₁, hg₁₂⟩ := exists_glue P₀₁ P₁₂ ((⊥ : F.Subcomplex).unionProd Λ[2, 1])
    (by
      intro d q hq
      have h := ((Subcomplex.mem_unionProd_iff _ _ _).1 hq).resolve_right fun h => h.elim
      rw [← horn₂₁.sq.sup_eq] at h
      exact h.imp id id)
    (P₀₁.ι ≫ F ◁ stdSimplex.map (SimplexCategory.σ 1) ≫ a)
    (P₁₂.ι ≫ F ◁ stdSimplex.map (SimplexCategory.σ 0) ≫ b) (by
      rintro ⟨⟨m⟩⟩ ⟨f, w⟩ h₁ h₂
      have hw : ∀ j, w j = 1 := fun j => by
        have key : ∀ i : Fin 3, i ∈ ({0, 1} : Finset (Fin 3)) → i ∈ ({1, 2} : Finset (Fin 3)) →
            i = 1 := by decide
        exact key _ ((stdSimplex.mem_face_iff _ w).1 h₁ j) ((stdSimplex.mem_face_iff _ w).1 h₂ j)
      have e₁ : (stdSimplex.map (SimplexCategory.σ (1 : Fin 2))).app _ w =
          endSimplex (op ⦋m⦌) 1 := stdSimplex.ext _ _ fun j => by
        change Fin.predAbove 1 (w j) = 1
        rw [hw j]
        rfl
      have e₀ : (stdSimplex.map (SimplexCategory.σ (0 : Fin 2))).app _ w =
          endSimplex (op ⦋m⦌) 0 := stdSimplex.ext _ _ fun j => by
        change Fin.predAbove 0 (w j) = 0
        rw [hw j]
        rfl
      change a.app _ (f, (stdSimplex.map (SimplexCategory.σ 1)).app _ w) =
        b.app _ (f, (stdSimplex.map (SimplexCategory.σ 0)).app _ w)
      rw [e₁, e₀]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hab _) f)
  obtain ⟨h, hh⟩ := exists_inner_extension (innerAnodyneExtensions_unionProd_ι
    (⊥ : F.Subcomplex) (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex)
    (innerAnodyneExtensions.horn_ι (by decide) (by decide))) g
  have h₀₁ : ∀ d f (w : (Δ[2] : SSet.{u}).obj d),
      w ∈ (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).obj d →
        h.app d (f, w) = a.app d (f, (stdSimplex.map (SimplexCategory.σ 1)).app d w) :=
    fun d f w hw => by
      have hq : (f, w) ∈ ((⊥ : F.Subcomplex).unionProd Λ[2, 1]).obj d :=
        (Subcomplex.mem_unionProd_iff (⊥ : F.Subcomplex) Λ[2, 1] _).2
          (Or.inl (horn₂₁.sq.le₂₄ _ hw))
      exact (congrArg (fun ψ => ψ.app d ⟨(f, w), hq⟩) hh).trans (hg₀₁ d _ hq hw)
  have h₁₂ : ∀ d f (w : (Δ[2] : SSet.{u}).obj d),
      w ∈ (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj d →
        h.app d (f, w) = b.app d (f, (stdSimplex.map (SimplexCategory.σ 0)).app d w) :=
    fun d f w hw => by
      have hq : (f, w) ∈ ((⊥ : F.Subcomplex).unionProd Λ[2, 1]).obj d :=
        (Subcomplex.mem_unionProd_iff (⊥ : F.Subcomplex) Λ[2, 1] _).2
          (Or.inl (horn₂₁.sq.le₃₄ _ hw))
      exact (congrArg (fun ψ => ψ.app d ⟨(f, w), hq⟩) hh).trans (hg₁₂ d _ hq hw)
  refine ⟨lift (snd _ _ ≫ snd _ _) (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ squareToTriangle) ≫ h,
    ?_, ?_, ?_⟩
  · ext ⟨⟨m⟩⟩ ⟨i, f⟩
    change h.app _ (f, squareToTriangle.app _ (i, endSimplex (op ⦋m⦌) 0)) = a.app _ (f, i)
    have hq : ∀ z : Fin 2, (if (0 : Fin 2) = 1 then (2 : Fin 3) else z.castSucc) ∈
        ({0, 1} : Finset (Fin 3)) := by decide
    rw [h₀₁ _ _ _ ((stdSimplex.mem_face_iff _ _).2 fun j => hq (i j))]
    refine congrArg (fun z => a.app (op ⦋m⦌) (f, z)) (stdSimplex.ext _ i fun j => ?_)
    have : ∀ z : Fin 2,
        Fin.predAbove 1 (if (0 : Fin 2) = 1 then (2 : Fin 3) else z.castSucc) = z := by decide
    exact this (i j)
  · ext ⟨⟨m⟩⟩ ⟨i, f⟩
    change h.app _ (f, squareToTriangle.app _ (i, endSimplex (op ⦋m⦌) 1)) =
      b.app _ (f, endSimplex (op ⦋m⦌) 1)
    have hq : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by decide
    rw [h₁₂ _ _ _ ((stdSimplex.mem_face_iff _ _).2 fun j => hq)]
    exact congrArg (fun z => b.app (op ⦋m⦌) (f, z)) (stdSimplex.ext _ _ fun j => rfl)
  · ext ⟨⟨m⟩⟩ ⟨j, f⟩
    change h.app _ (f, squareToTriangle.app _ (endSimplex (op ⦋m⦌) 1, j)) = b.app _ (f, j)
    have hq : ∀ z : Fin 2, (if z = 1 then (2 : Fin 3) else (1 : Fin 2).castSucc) ∈
        ({1, 2} : Finset (Fin 3)) := by decide
    rw [h₁₂ _ _ _ ((stdSimplex.mem_face_iff _ _).2 fun l => hq (j l))]
    refine congrArg (fun z => b.app (op ⦋m⦌) (f, z)) (stdSimplex.ext _ j fun l => ?_)
    have : ∀ z : Fin 2,
        Fin.predAbove 0 (if z = 1 then (2 : Fin 3) else (1 : Fin 2).castSucc) = z := by decide
    exact this (j l)

omit [Quasicategory B] in
/-- A square on a family of simplices of `B` with a constant top in `A` is a homotopy of the arrows
into `A`. -/
theorem exists_lift_square {F : SSet.{u}} (G : Δ[1] ⊗ (Δ[1] ⊗ F) ⟶ B) (φ : F ⟶ (arrowsInto A : SSet.{u}))
    (hG₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] ⊗ F)) ≫ G =
      snd _ _ ≫ ι₁ ≫ φ ▷ Δ[1] ≫ evaluation A)
    (hG : Δ[1] ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 F) ≫ G =
      lift (snd _ _) (fst _ _) ≫ φ ▷ Δ[1] ≫ evaluation A) :
    ∃ H : Δ[1] ⊗ F ⟶ (arrowsInto A : SSet.{u}),
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 F) ≫ H = φ ∧
      H ≫ source A = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] ⊗ F)) ≫ G := by
  have htgt : MonoidalClosed.curry G ≫ arrowTarget B = snd _ _ ≫ φ ≫ ι₁ ≫ evaluation A := by
    rw [arrowTarget_eq, comp_evalAt_uncurry, MonoidalClosed.uncurry_curry, hG₁, ι₁_comp_assoc]
  let H : Δ[1] ⊗ F ⟶ (arrowsInto A : SSet.{u}) :=
    Subcomplex.lift (MonoidalClosed.curry G) (by
      rw [← Subcomplex.image_le_iff, ← Subcomplex.range_comp, htgt, ← Category.assoc]
      rw [Subcomplex.range_comp]
      exact ((Subcomplex.image_monotone _ le_top).trans_eq (Subcomplex.image_top _)).trans
        (range_ι₁_evaluation A))
  have hH : H ≫ (arrowsInto A).ι = MonoidalClosed.curry G := rfl
  refine ⟨H, ?_, ?_⟩
  · rw [← cancel_mono (arrowsInto A).ι, Category.assoc, hH]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, hG,
      whiskerRight_evaluation, ← Category.assoc, comp_lift, lift_snd, lift_fst, lift_fst_snd,
      Category.id_comp]
  · rw [← ι₀_comp_assoc, whiskerRight_evaluation, hH, MonoidalClosed.uncurry_curry,
      ← Category.assoc, comp_lift]
    congr 1

/-- Over every simplex, the arrows into `A` are deformed onto those out of its first vertex. -/
theorem exists_deformation {n : ℕ} (y : Δ[n] ⟶ B) :
    ∃ H : Δ[1] ⊗ (MappingFamily.family (source A) y : SSet.{u}) ⟶
        (MappingFamily.family (source A) y : SSet.{u}),
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H = 𝟙 _ ∧
      Subcomplex.range (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H) ≤
        (Subcomplex.ofSimplex (MappingFamily.firstVertex n)).preimage
          (MappingFamily.toBase (source A) y) ∧
      Subcomplex.range (Δ[1] ◁ ((Subcomplex.ofSimplex (MappingFamily.firstVertex n)).preimage
        (MappingFamily.toBase (source A) y)).ι ≫ H) ≤
        (Subcomplex.ofSimplex (MappingFamily.firstVertex n)).preimage
          (MappingFamily.toBase (source A) y) := by
  let F : SSet.{u} := MappingFamily.family (source A) y
  let π : F ⟶ Δ[n] := MappingFamily.toBase (source A) y
  let φ : F ⟶ (arrowsInto A : SSet.{u}) := MappingFamily.toFamily (source A) y
  obtain ⟨G, hG₀, hG₁, hG⟩ := exists_square (lift (snd _ _) (fst _ _ ≫ π) ≫ pullToZero n ≫ y)
    (φ ▷ Δ[1] ≫ evaluation A) (by
      rw [ι₀_comp_assoc φ]
      change _ = φ ≫ source A
      rw [MappingFamily.toFamily_comp, ι₁, comp_lift_assoc, lift_snd, lift_fst_assoc,
        Category.id_comp]
      have : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)) π =
          π ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[n] : SSet.{u})) := by
        rw [comp_lift, SSet.comp_const, Category.comp_id]
      rw [this, Category.assoc, ← Category.assoc (lift _ (𝟙 (Δ[n] : SSet.{u}))),
        lift_one_pullToZero, Category.id_comp])
  obtain ⟨Hw, hHw₁, hHw⟩ := exists_lift_square A G φ hG₁ hG
  have hbase : Hw ≫ source A = (Δ[1] ◁ π ≫ pullToZero n) ≫ y := by
    rw [hHw, hG₀]
    simp only [comp_lift_assoc, lift_snd, lift_fst_assoc, Category.assoc]
    congr 1
  let H : Δ[1] ⊗ F ⟶ (MappingFamily.family (source A) y : SSet.{u}) :=
    Subcomplex.lift (lift Hw (Δ[1] ◁ π ≫ pullToZero n))
      (MappingFamily.range_lift_le_family _ _ hbase)
  refine ⟨H, ?_, ?_, ?_⟩
  · rw [← cancel_mono (MappingFamily.family (source A) y).ι, Category.assoc, Category.id_comp]
    change lift (SSet.const _) (𝟙 F) ≫ lift Hw (Δ[1] ◁ π ≫ pullToZero n) = _
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, hHw₁]
    · rw [Category.assoc, lift_snd, lift_whiskerLeft_assoc, Category.id_comp]
      have : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)) π =
          π ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[n] : SSet.{u})) := by
        rw [comp_lift, SSet.comp_const, Category.comp_id]
      rw [this, Category.assoc, lift_one_pullToZero, Category.comp_id]
  · rintro Δ _ ⟨f, rfl⟩
    refine (MappingFamily.mem_ofSimplex_firstVertex _).2 fun l => ?_
    exact (asOrderHom_pullToZero n _ l).trans (if_pos rfl)
  · rintro Δ _ ⟨⟨i, f⟩, rfl⟩
    refine (MappingFamily.mem_ofSimplex_firstVertex _).2 fun l => ?_
    refine (asOrderHom_pullToZero n _ l).trans ?_
    split_ifs
    · rfl
    · exact (MappingFamily.mem_ofSimplex_firstVertex _).1 f.2 l

end arrowsInto

/-- CoCartesian sections extend from a simplicial subset `A` of a quasicategory to all of it when,
at every vertex, they extend over the cylinder of the arrows from it into `A`. -/
theorem isStablyExtendable_of_arrowsInto {X S : SSet.{u}} {p : X ⟶ S} [Quasicategory B]
    [Quasicategory S] (hp : IsCoCartesianFibration p) (A : B.Subcomplex) (v : B ⟶ S)
    (hvertex : ∀ b : Δ[0] ⟶ B, MarkedPair.Extends p
      (MappingFamily.desc (arrowsInto.source A) b (arrowsInto.evaluation A ≫ v) v
        (Category.assoc _ _ _).symm)
      (MappingFamily.top (arrowsInto.source A) b) ⊤) :
    IsStablyExtendable p A (Set.univ : Set (B _⦋1⦌)) v :=
  MappingFamily.isStablyExtendable_of_cylinder hp A (arrowsInto.ofMem A)
    (arrowsInto.ofMem_source A) (arrowsInto.evaluation A) rfl (arrowsInto.range_ι₁_evaluation A)
    (arrowsInto.ofMem_evaluation A) v hvertex fun _ y => arrowsInto.exists_deformation A y

end InfinityCat
