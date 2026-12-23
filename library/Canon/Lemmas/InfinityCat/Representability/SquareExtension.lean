import Canon.Lemmas.DerivedGeometry.MappingPrestack.LeftLifting
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.StronglyFinal
import Canon.Lemmas.InfinityCat.StronglyInitialExtension

/-!
# Extensions to cylinders and squares relative to their ends

A map on `S ⊗ Δ[1]` and on the two ends of `B ⊗ Δ[1]` extends to `B ⊗ Δ[1]` when the values at
the end `0` on the first vertices outside `S` are strongly initial, or those at the end `1` on
the last vertices are strongly final: every new simplex starts at the end `0` and ends at the
end `1`.  Applied twice this gives extensions to squares `(Y ⊗ Δ[1]) ⊗ Δ[1]` relative to their
four edges, and, from one edge, lifts of squares along left fibrations.

## Main results

* `InfinityCat.IsStronglyInitial.exists_extension_ends`,
  `InfinityCat.IsStronglyFinal.exists_extension_ends`: extensions to cylinders.
* `InfinityCat.IsStronglyInitial.exists_extension_square`: extensions to squares.
* `SSet.leftFibrations.exists_lift_square`: lifts of squares.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {B W X : SSet.{u}} (S : B.Subcomplex)

/-- The union of `S ⊗ Δ[1]` with the two ends of `B ⊗ Δ[1]`. -/
abbrev sideAndEnds : (B ⊗ Δ[1]).Subcomplex :=
  S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)

/-- The end `i` inside the union of the side and the ends. -/
noncomputable def toEnd (i : Fin 2) : B ⟶ (sideAndEnds S : SSet.{u}) :=
  Subcomplex.lift (CartesianMonoidalCategory.lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm i)))
    (by
      rintro d _ ⟨b, rfl⟩
      refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_)
      exact (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ]))

/-- The side inside the union of the side and the ends. -/
noncomputable def toSide : (S : SSet.{u}) ⊗ Δ[1] ⟶ (sideAndEnds S : SSet.{u}) :=
  Subcomplex.lift (S.ι ▷ Δ[1]) (by
    rintro d _ ⟨⟨b, t⟩, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr b.2))

/-- The end `0` of the union is the end `0` of the cylinder. -/
@[reassoc (attr := simp)]
theorem toEnd_zero_ι : toEnd S 0 ≫ (sideAndEnds S).ι = ι₀ :=
  Subcomplex.lift_ι _ _

/-- The end `1` of the union is the end `1` of the cylinder. -/
@[reassoc (attr := simp)]
theorem toEnd_one_ι : toEnd S 1 ≫ (sideAndEnds S).ι = ι₁ :=
  Subcomplex.lift_ι _ _

/-- The side of the union is the side of the cylinder. -/
@[reassoc (attr := simp)]
theorem toSide_ι : toSide S ≫ (sideAndEnds S).ι = S.ι ▷ Δ[1] :=
  Subcomplex.lift_ι _ _

variable {S}

/-- Two maps out of the union of the side and the ends are equal when they agree on the three
parts. -/
theorem sideAndEnds_hom_ext {f g : (sideAndEnds S : SSet.{u}) ⟶ W}
    (hS : toSide S ≫ f = toSide S ≫ g) (h₀ : toEnd S 0 ≫ f = toEnd S 0 ≫ g)
    (h₁ : toEnd S 1 ≫ f = toEnd S 1 ≫ g) : f = g := by
  ext d ⟨⟨b, t⟩, hy⟩
  rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with h | h
  · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) b
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) b
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hS d)
      ((⟨b, h⟩, t) : ((S : SSet.{u}) ⊗ Δ[1]).obj d)

/-- Maps on the side and on the two ends that agree glue. -/
theorem exists_sideAndEnds_desc (G : (S : SSet.{u}) ⊗ Δ[1] ⟶ W) (g₀ g₁ : B ⟶ W)
    (h₀ : ι₀ ≫ G = S.ι ≫ g₀) (h₁ : ι₁ ≫ G = S.ι ≫ g₁) :
    ∃ f : (sideAndEnds S : SSet.{u}) ⟶ W,
      toSide S ≫ f = G ∧ toEnd S 0 ≫ f = g₀ ∧ toEnd S 1 ≫ f = g₁ := by
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds S G g₀ g₁ h₀ h₁
  refine ⟨f, ?_, ?_, ?_⟩
  · ext d ⟨b, t⟩
    exact hfG d ⟨(b.1, t), _⟩ b.2
  · ext d b
    exact hf₀ d _ rfl
  · ext d b
    exact hf₁ d _ rfl

/-- A cylinder, read as a family of paths. -/
noncomputable def pathsOf {Z : SSet.{u}} (H : Z ⊗ Δ[1] ⟶ W) : Z ⟶ (ihom Δ[1]).obj W :=
  curry (CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫ H)

/-- A family of paths, read as a cylinder. -/
noncomputable def cylinderOf {Z : SSet.{u}} (f : Z ⟶ (ihom Δ[1]).obj W) : Z ⊗ Δ[1] ⟶ W :=
  CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫ uncurry f

/-- Restriction of families of paths restricts cylinders. -/
theorem whiskerRight_comp_cylinderOf {Z Z' : SSet.{u}} (i : Z' ⟶ Z)
    (f : Z ⟶ (ihom Δ[1]).obj W) : i ▷ Δ[1] ≫ cylinderOf f = cylinderOf (i ≫ f) := by
  rw [cylinderOf, cylinderOf, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Restriction of cylinders restricts families of paths. -/
theorem comp_pathsOf {Z Z' : SSet.{u}} (i : Z' ⟶ Z) (H : Z ⊗ Δ[1] ⟶ W) :
    i ≫ pathsOf H = pathsOf (i ▷ Δ[1] ≫ H) := by
  rw [pathsOf, pathsOf, ← curry_natural_left, ← Category.assoc, ← Category.assoc]
  congr 2

/-- The cylinder of the paths of a cylinder. -/
theorem cylinderOf_pathsOf {Z : SSet.{u}} (H : Z ⊗ Δ[1] ⟶ W) : cylinderOf (pathsOf H) = H := by
  rw [cylinderOf, pathsOf, uncurry_curry, ← Category.assoc, lift_snd_fst_comp_lift_snd_fst_eq_id,
    Category.id_comp]

/-- The paths of the cylinder of a family of paths. -/
theorem pathsOf_cylinderOf {Z : SSet.{u}} (f : Z ⟶ (ihom Δ[1]).obj W) :
    pathsOf (cylinderOf f) = f := by
  rw [cylinderOf, pathsOf, ← Category.assoc, lift_snd_fst_comp_lift_snd_fst_eq_id, Category.id_comp,
    curry_uncurry]

/-- Two cylinders on the union of the side and the ends are equal when they agree on the three
parts. -/
theorem sideAndEnds_cylinder_ext {f g : (sideAndEnds S : SSet.{u}) ⊗ Δ[1] ⟶ W}
    (hS : toSide S ▷ Δ[1] ≫ f = toSide S ▷ Δ[1] ≫ g)
    (h₀ : toEnd S 0 ▷ Δ[1] ≫ f = toEnd S 0 ▷ Δ[1] ≫ g)
    (h₁ : toEnd S 1 ▷ Δ[1] ≫ f = toEnd S 1 ▷ Δ[1] ≫ g) : f = g := by
  rw [← cylinderOf_pathsOf f, ← cylinderOf_pathsOf g]
  refine congrArg cylinderOf (sideAndEnds_hom_ext ?_ ?_ ?_)
  · rw [comp_pathsOf, comp_pathsOf, hS]
  · rw [comp_pathsOf, comp_pathsOf, h₀]
  · rw [comp_pathsOf, comp_pathsOf, h₁]

/-- Squares on the side and cylinders on the two ends that agree glue. -/
theorem exists_sideAndEnds_cylinder (H : ((S : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ W)
    (f₀ f₁ : B ⊗ Δ[1] ⟶ W) (h₀ : ι₀ ▷ Δ[1] ≫ H = S.ι ▷ Δ[1] ≫ f₀)
    (h₁ : ι₁ ▷ Δ[1] ≫ H = S.ι ▷ Δ[1] ≫ f₁) :
    ∃ G : (sideAndEnds S : SSet.{u}) ⊗ Δ[1] ⟶ W, toSide S ▷ Δ[1] ≫ G = H ∧
      toEnd S 0 ▷ Δ[1] ≫ G = f₀ ∧ toEnd S 1 ▷ Δ[1] ≫ G = f₁ := by
  obtain ⟨f, hS, hf₀, hf₁⟩ := exists_sideAndEnds_desc (pathsOf H) (pathsOf f₀) (pathsOf f₁)
    (by rw [comp_pathsOf, comp_pathsOf, h₀]) (by rw [comp_pathsOf, comp_pathsOf, h₁])
  exact ⟨cylinderOf f, by rw [whiskerRight_comp_cylinderOf, hS, cylinderOf_pathsOf],
    by rw [whiskerRight_comp_cylinderOf, hf₀, cylinderOf_pathsOf],
    by rw [whiskerRight_comp_cylinderOf, hf₁, cylinderOf_pathsOf]⟩

/-- The simplices of `Δ[1]` that are not constant run from `0` to `1`. -/
theorem apply_eq_of_notMem_boundary {m : ℕ} {t : (Δ[1] : SSet.{u}) _⦋m⦌}
    (ht : t ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋m⦌)) :
    t 0 = 0 ∧ t (Fin.last m) = 1 := by
  have h : ∀ i : Fin 2, ∃ j, t j = i := by
    intro i
    by_contra hi
    exact ht fun hs => hi (hs i)
  obtain ⟨j₀, hj₀⟩ := h 0
  obtain ⟨j₁, hj₁⟩ := h 1
  exact ⟨le_antisymm (hj₀ ▸ (stdSimplex.asOrderHom t).monotone (Fin.zero_le j₀)) (Fin.zero_le _),
    le_antisymm (Fin.le_last _) (hj₁ ▸ (stdSimplex.asOrderHom t).monotone (Fin.le_last j₁))⟩

/-- Strongly initial values at the end `0` allow extension to the cylinder. -/
theorem IsStronglyInitial.exists_extension_ends {x : X _⦋0⦌} (hx : IsStronglyInitial x)
    (G : (S : SSet.{u}) ⊗ Δ[1] ⟶ X) (g₀ g₁ : B ⟶ X)
    (h₀ : ι₀ ≫ G = S.ι ≫ g₀) (h₁ : ι₁ ≫ G = S.ι ≫ g₁)
    (hfirst : ∀ (n : ℕ) (b : B _⦋n⦌), b ∉ S.obj (op ⦋n⦌) →
      g₀.app _ (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op b) = x) :
    ∃ F : B ⊗ Δ[1] ⟶ X, ι₀ ≫ F = g₀ ∧ ι₁ ≫ F = g₁ ∧ S.ι ▷ Δ[1] ≫ F = G := by
  obtain ⟨f, hS, hf₀, hf₁⟩ := exists_sideAndEnds_desc G g₀ g₁ h₀ h₁
  obtain ⟨F, hF⟩ := hx.exists_extension (sideAndEnds S)
    (fun b => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))) f
    fun n b _ hbA => by
      obtain ⟨b, t⟩ := b
      have hb' : b ∉ S.obj _ ∧ t ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ :=
        ⟨fun h => hbA ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h)),
          fun h => hbA ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))⟩
      refine Eq.trans ?_ (hfirst _ b hb'.1)
      refine Eq.trans (congrArg (a₂ := (toEnd S 0).app _
          (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b)) (f.app _)
            (Subtype.ext (Prod.ext rfl ?_)))
        (ConcreteCategory.congr_hom (NatTrans.congr_app hf₀ (op ⦋0⦌))
          (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b))
      refine stdSimplex.ext _ _ fun i => ?_
      exact (apply_eq_of_notMem_boundary hb'.2).1
  exact ⟨F, by rw [← toEnd_zero_ι_assoc S F, hF, hf₀],
    by rw [← toEnd_one_ι_assoc S F, hF, hf₁], by rw [← toSide_ι_assoc S F, hF, hS]⟩

/-- Strongly final values at the end `1` allow extension to the cylinder. -/
theorem IsStronglyFinal.exists_extension_ends {x : X _⦋0⦌} (hx : IsStronglyFinal x)
    (G : (S : SSet.{u}) ⊗ Δ[1] ⟶ X) (g₀ g₁ : B ⟶ X)
    (h₀ : ι₀ ≫ G = S.ι ≫ g₀) (h₁ : ι₁ ≫ G = S.ι ≫ g₁)
    (hlast : ∀ (n : ℕ) (b : B _⦋n⦌), b ∉ S.obj (op ⦋n⦌) →
      g₁.app _ (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op b) = x) :
    ∃ F : B ⊗ Δ[1] ⟶ X, ι₀ ≫ F = g₀ ∧ ι₁ ≫ F = g₁ ∧ S.ι ▷ Δ[1] ≫ F = G := by
  obtain ⟨f, hS, hf₀, hf₁⟩ := exists_sideAndEnds_desc G g₀ g₁ h₀ h₁
  have hfin : IsFinalOver (stdSimplex.isTerminalObj₀.from X) x := fun n σ _ _ h => by
    obtain ⟨l, hl⟩ := hx n σ h
    exact ⟨l, hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨F, hF, -⟩ := IsFinalOver.exists_extension (sideAndEnds S)
    (fun b => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))) f
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun n b _ hbA => by
      obtain ⟨b, t⟩ := b
      have hb' : b ∉ S.obj _ ∧ t ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ :=
        ⟨fun h => hbA ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h)),
          fun h => hbA ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))⟩
      refine Eq.mpr (congrArg _ ?_) hfin
      refine Eq.trans ?_ (hlast _ b hb'.1)
      refine Eq.trans (congrArg (a₂ := (toEnd S 1).app _
          (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b)) (f.app _)
            (Subtype.ext (Prod.ext rfl ?_)))
        (ConcreteCategory.congr_hom (NatTrans.congr_app hf₁ (op ⦋0⦌))
          (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b))
      refine stdSimplex.ext _ _ fun i => ?_
      exact (apply_eq_of_notMem_boundary hb'.2).2
  exact ⟨F, by rw [← toEnd_zero_ι_assoc S F, hF, hf₀],
    by rw [← toEnd_one_ι_assoc S F, hF, hf₁], by rw [← toSide_ι_assoc S F, hF, hS]⟩

/-- Strongly initial values at the first corner allow extension to the square: given are the
square over `S`, the edges `f₀`, `f₁` over the two ends of the first interval and `g₀`, `g₁` over
those of the second. -/
theorem IsStronglyInitial.exists_extension_square {x : X _⦋0⦌} (hx : IsStronglyInitial x)
    (H : ((S : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X) (f₀ f₁ g₀ g₁ : B ⊗ Δ[1] ⟶ X)
    (hf₀ : ι₀ ▷ Δ[1] ≫ H = S.ι ▷ Δ[1] ≫ f₀) (hf₁ : ι₁ ▷ Δ[1] ≫ H = S.ι ▷ Δ[1] ≫ f₁)
    (hg₀ : ι₀ ≫ H = S.ι ▷ Δ[1] ≫ g₀) (hg₁ : ι₁ ≫ H = S.ι ▷ Δ[1] ≫ g₁)
    (h00 : ι₀ ≫ f₀ = ι₀ ≫ g₀) (h10 : ι₀ ≫ f₁ = ι₁ ≫ g₀)
    (h01 : ι₁ ≫ f₀ = ι₀ ≫ g₁) (h11 : ι₁ ≫ f₁ = ι₁ ≫ g₁)
    (hfirst : ∀ (n : ℕ) (b : B _⦋n⦌), b ∉ S.obj (op ⦋n⦌) →
      (ι₀ ≫ g₀).app _ (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op b) = x) :
    ∃ F : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ X, ι₀ ▷ Δ[1] ≫ F = f₀ ∧ ι₁ ▷ Δ[1] ≫ F = f₁ ∧
      ι₀ ≫ F = g₀ ∧ ι₁ ≫ F = g₁ ∧ (S.ι ▷ Δ[1]) ▷ Δ[1] ≫ F = H := by
  obtain ⟨G, hGS, hG₀, hG₁⟩ := exists_sideAndEnds_cylinder H f₀ f₁ hf₀ hf₁
  have hι₀ : ι₀ ≫ G = (sideAndEnds S).ι ≫ g₀ := by
    refine sideAndEnds_hom_ext ?_ ?_ ?_
    · rw [← ι₀_comp_assoc, hGS, hg₀, toSide_ι_assoc]
    · rw [← ι₀_comp_assoc, hG₀, h00, toEnd_zero_ι_assoc]
    · rw [← ι₀_comp_assoc, hG₁, h10, toEnd_one_ι_assoc]
  have hι₁ : ι₁ ≫ G = (sideAndEnds S).ι ≫ g₁ := by
    refine sideAndEnds_hom_ext ?_ ?_ ?_
    · rw [← ι₁_comp_assoc, hGS, hg₁, toSide_ι_assoc]
    · rw [← ι₁_comp_assoc, hG₀, h01, toEnd_zero_ι_assoc]
    · rw [← ι₁_comp_assoc, hG₁, h11, toEnd_one_ι_assoc]
  obtain ⟨F, hF₀, hF₁, hFG⟩ := hx.exists_extension_ends (S := sideAndEnds S) G g₀ g₁ hι₀ hι₁
    fun n b hb => by
      obtain ⟨b, t⟩ := b
      have hb' : b ∉ S.obj _ ∧ t ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ :=
        ⟨fun h => hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h)),
          fun h => hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))⟩
      refine Eq.trans (congrArg (a₂ := (ι₀ : B ⟶ B ⊗ Δ[1]).app _
        (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op b)) (g₀.app _) (Prod.ext rfl ?_))
        (hfirst n b hb'.1)
      refine stdSimplex.ext _ _ fun i => ?_
      exact (apply_eq_of_notMem_boundary hb'.2).1
  refine ⟨F, ?_, ?_, hF₀, hF₁, ?_⟩
  · rw [← toEnd_zero_ι S, comp_whiskerRight_assoc, hFG, hG₀]
  · rw [← toEnd_one_ι S, comp_whiskerRight_assoc, hFG, hG₁]
  · rw [← toSide_ι S, comp_whiskerRight_assoc, hFG, hGS]

end InfinityCat

namespace SSet.leftFibrations

open InfinityCat

variable {B X T : SSet.{u}} {q : X ⟶ T}

/-- A square over a square of the base of a left fibration is lifted from its side over `S`, its
edges over the two ends of the first interval and its edge over the end `0` of the second. -/
theorem exists_lift_square (hq : leftFibrations q) (S : B.Subcomplex)
    (base : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ T) (H : ((S : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X)
    (f₀ f₁ g₀ : B ⊗ Δ[1] ⟶ X)
    (hH : H ≫ q = (S.ι ▷ Δ[1]) ▷ Δ[1] ≫ base) (hf₀q : f₀ ≫ q = ι₀ ▷ Δ[1] ≫ base)
    (hf₁q : f₁ ≫ q = ι₁ ▷ Δ[1] ≫ base) (hg₀q : g₀ ≫ q = ι₀ ≫ base)
    (hf₀ : ι₀ ▷ Δ[1] ≫ H = S.ι ▷ Δ[1] ≫ f₀) (hf₁ : ι₁ ▷ Δ[1] ≫ H = S.ι ▷ Δ[1] ≫ f₁)
    (hg₀ : ι₀ ≫ H = S.ι ▷ Δ[1] ≫ g₀) (h00 : ι₀ ≫ f₀ = ι₀ ≫ g₀) (h10 : ι₀ ≫ f₁ = ι₁ ≫ g₀) :
    ∃ F : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ X, F ≫ q = base ∧ ι₀ ▷ Δ[1] ≫ F = f₀ ∧ ι₁ ▷ Δ[1] ≫ F = f₁ ∧
      ι₀ ≫ F = g₀ ∧ (S.ι ▷ Δ[1]) ▷ Δ[1] ≫ F = H := by
  obtain ⟨G, hGS, hG₀, hG₁⟩ := exists_sideAndEnds_cylinder H f₀ f₁ hf₀ hf₁
  have hι₀ : (sideAndEnds S).ι ≫ g₀ = ι₀ ≫ G := by
    refine sideAndEnds_hom_ext ?_ ?_ ?_
    · rw [← ι₀_comp_assoc, hGS, hg₀, toSide_ι_assoc]
    · rw [← ι₀_comp_assoc, hG₀, h00, toEnd_zero_ι_assoc]
    · rw [← ι₀_comp_assoc, hG₁, h10, toEnd_one_ι_assoc]
  have hGq : G ≫ q = (sideAndEnds S).ι ▷ Δ[1] ≫ base := by
    refine sideAndEnds_cylinder_ext ?_ ?_ ?_
    · rw [reassoc_of% hGS, hH, ← comp_whiskerRight_assoc, toSide_ι]
    · rw [reassoc_of% hG₀, hf₀q, ← comp_whiskerRight_assoc, toEnd_zero_ι]
    · rw [reassoc_of% hG₁, hf₁q, ← comp_whiskerRight_assoc, toEnd_one_ι]
  obtain ⟨F, hFq, hFG, hF₀⟩ :=
    hq.exists_homotopy_lift (sideAndEnds S).ι base G g₀ hGq hg₀q hι₀
  refine ⟨F, hFq, ?_, ?_, hF₀, ?_⟩
  · rw [← toEnd_zero_ι S, comp_whiskerRight_assoc, hFG, hG₀]
  · rw [← toEnd_one_ι S, comp_whiskerRight_assoc, hFG, hG₁]
  · rw [← toSide_ι S, comp_whiskerRight_assoc, hFG, hGS]

end SSet.leftFibrations
