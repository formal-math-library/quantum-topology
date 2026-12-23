import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.InitialExtension
import Canon.Lemmas.InfinityCat.KanExtension.TerminalCone

/-!
# Cones on categories with an initial object

A cone on a category with an initial object is a colimit cone over `p` if all its arrows go to
coCartesian edges: a map on a rim extends over the initial object, and from there along the
contraction to it (compare Lurie, *Higher topos theory*, Proposition 4.3.1.12).

## Main results

* `InfinityCat.NerveCone.isColimitOver_of_isInitial`
-/

universe u

open CategoryTheory Simplicial SSet Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.NerveCone

variable {K L : Type u} [Category.{0} K] [Category.{0} L]

/-- A functor on the left sides keeps the chains that miss a vertex. -/
theorem nerveMap_mapPair_mem_rim (G : K ⥤ L) {r : ℕ} {m : SimplexCategoryᵒᵖ}
    {x : (nerve (Join K (Fin (r + 1)))).obj m} (h : x ∈ (rim K r).obj m) :
    (nerveMap (Join.mapPair G (𝟭 (Fin (r + 1))))).app m x ∈ (rim L r).obj m := by
  obtain ⟨l, hl⟩ := h
  have key : ∀ y : Join K (Fin (r + 1)),
      (Join.mapPair G (𝟭 _)).obj y = .right l → y = .right l := by
    rintro (y | y) hy
    · cases hy
    · cases hy
      rfl
  exact ⟨l, fun i hi => hl i (key _ hi)⟩

variable {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S} [InnerFibration p]
  {F : nerve (Join K (Fin 1)) ⟶ X}

/-- **A cone of coCartesian edges on a category with an initial object is a colimit cone.** -/
theorem isColimitOver_of_isInitial {v : K} (hv : IsInitial v)
    (h : ∀ e, IsCoCartesianEdge p (F.app (op ⦋1⦌) e)) : IsColimitOver p F := by
  intro r f w hw hF
  let K₀ := ObjectProperty.FullSubcategory fun k : K => k = v
  let D (m : ℕ) : Join K₀ (Fin (m + 1)) ⥤ Join K (Fin (m + 1)) :=
    Join.mapPair (ObjectProperty.ι _) (𝟭 _)
  let E : Join K (Fin (r + 2)) ⥤ Join K₀ (Fin (r + 2)) :=
    Join.mapPair ((Functor.const _).obj ⟨v, rfl⟩) (𝟭 _)
  have hleft : ∀ x : Join K (Fin (r + 2)), Subsingleton (Join.left v ⟶ x) := by
    rintro (x | x)
    · exact ⟨fun g g' => ULift.ext _ _ (hv.hom_ext _ _)⟩
    · exact ⟨fun g g' => Subsingleton.elim (α := PUnit) _ _⟩
  have hright : ∀ (i : Fin (r + 2)) (x : Join K (Fin (r + 2))),
      Subsingleton (Join.right i ⟶ x) := by
    rintro i (x | x)
    · exact ⟨fun g => (Join.false_of_right_to_left g).elim⟩
    · exact ⟨fun g g' => ULift.down_injective (Subsingleton.elim _ _)⟩
  -- the contraction to the initial object
  let θ : E ⋙ D (r + 1) ⟶ 𝟭 _ :=
    { app := fun x => match x with
        | .left k => (Join.inclLeft _ _).map (hv.to k)
        | .right _ => 𝟙 _
      naturality := by
        rintro (x | x) y g
        · exact (hleft y).elim _ _
        · exact (hright x y).elim _ _ }
  have hzero : inclZero K₀ (r + 1) ⋙ D (r + 1) = D 0 ⋙ inclZero K (r + 1) := by
    refine CategoryTheory.Functor.hext (fun x => ?_) fun x y g => ?_
    · cases x <;> rfl
    · cases g <;> rfl
  let A := rim K (r + 1)
  let d : (rim K₀ (r + 1) : SSet.{u}) ⟶ (A : SSet.{u}) :=
    Subcomplex.lift ((rim K₀ (r + 1)).ι ≫ nerveMap (D (r + 1)))
      (by rintro m _ ⟨x, rfl⟩; exact nerveMap_mapPair_mem_rim _ x.2)
  let e : (A : SSet.{u}) ⟶ (rim K₀ (r + 1) : SSet.{u}) := Subcomplex.lift (A.ι ≫ nerveMap E)
    (by rintro m _ ⟨x, rfl⟩; exact nerveMap_mapPair_mem_rim _ x.2)
  -- the extension over the initial object
  obtain ⟨G₀, hG₀, hG₀p⟩ := isColimitOver_of_subsingleton (F := nerveMap (D 0) ≫ F) (p := p)
    (⟨v, rfl⟩ : K₀) (fun k => ObjectProperty.FullSubcategory.ext k.2) (fun k k' => ⟨fun g g' => by
      obtain ⟨k, rfl⟩ := k
      exact ObjectProperty.hom_ext _ (hv.hom_ext _ _)⟩) (by exact h _) r (d ≫ f)
      (nerveMap (D (r + 1)) ≫ w) (by
        rw [Category.assoc, hw]
        rfl) (by
        rw [← hF]
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) ?_).trans
          (Category.assoc _ _ _))
        exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
          (congrArg (fun Φ => (x : ComposableArrows (Join K₀ (Fin 1)) _) ⋙ Φ) hzero))
  -- the extension along the contraction
  let H : (A : SSet.{u}) ⊗ Δ[1] ⟶ A := Subcomplex.lift (A.ι ▷ Δ[1] ≫ nerveHomotopy θ) (by
    rintro m _ ⟨⟨⟨x, l, hl⟩, t⟩, rfl⟩
    have key : ∀ (j : Fin 2) (y : Join K (Fin (r + 2))),
        (transformationFunctor θ).obj (j, y) = .right l → y = .right l := by
      rintro j (y | y) hy <;> fin_cases j <;> cases hy <;> rfl
    exact ⟨l, fun i hi => hl i (key _ _ hi)⟩)
  have h₀ : ι₀ ≫ H = e ≫ d := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_nerveHomotopy θ) m) x.1)
  have h₁ : ι₁ ≫ H = 𝟙 _ := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_nerveHomotopy θ) m) x.1)
  have hedge : ∀ k : (A : SSet.{u}) _⦋0⦌, IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H ≫ f)) := by
    intro k
    obtain ⟨x, hx⟩ := nerveEquiv.symm.surjective k.1
    have hk : (H.app _ (A.toSSet.σ 0 k, SSet.yonedaEquiv (𝟙 Δ[1]))).1 =
        ComposableArrows.mk₁ (θ.app x) :=
      (component_eq_app_σ (nerveHomotopy θ) k.1).symm.trans (hx ▸ component_nerveHomotopy θ x)
    rw [component_eq_app_σ]
    change IsCoCartesianEdge p (f.app _ (H.app _ (A.toSSet.σ 0 k, SSet.yonedaEquiv (𝟙 Δ[1]))))
    rcases x with x | x
    · refine (congrArg (IsCoCartesianEdge p) ?_).mp
        (h (ComposableArrows.mk₁ ((Join.inclLeft K (Fin 1)).map (hv.to x))))
      rw [← hF]
      refine congrArg (f.app _) (Subtype.ext (Eq.trans ?_ hk.symm))
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine (congrArg (IsCoCartesianEdge p) ?_).mp (isCoCartesianEdge_σ ‹_› (f.app _ k))
      refine (NatTrans.naturality_apply f (SimplexCategory.σ 0).op k).symm.trans
        (congrArg (f.app _) (Subtype.ext (Eq.trans ?_ hk.symm)))
      refine (congrArg ((nerve (Join K (Fin (r + 2)))).σ 0) hx.symm).trans ?_
      exact nerve.σ₀_mk₀_eq _
  have hA : ∀ b : (nerve (Join K (Fin (r + 2)))) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := by
    intro b
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective b
    obtain ⟨l, hl⟩ : ∃ l, x ≠ Join.right l := by
      rcases x with x | x
      · exact ⟨0, nofun⟩
      · obtain ⟨l, hl⟩ := exists_ne x
        exact ⟨l, fun e => hl (by cases e; rfl)⟩
    exact ⟨l, fun _ => hl⟩
  obtain ⟨G, hGA, -, hGp, -⟩ := exists_coCartesian_homotopy_extension (p := p) A (H ≫ f)
    (nerveMap E ≫ G₀) (nerveHomotopy θ ≫ w) (by
      rw [← Category.assoc, h₀, Category.assoc, ← hG₀]
      rfl) (by
      rw [Category.assoc, hw]
      rfl) (by
      rw [Category.assoc, hG₀p, ← Category.assoc, ← Category.assoc, ι₀_nerveHomotopy]
      rfl) hedge fun b hb => (hb (hA b)).elim
  refine ⟨ι₁ ≫ G, ?_, ?_⟩
  · rw [← ι₁_comp_assoc, hGA, ← Category.assoc, h₁, Category.id_comp]
  · rw [Category.assoc, hGp, ι₁_nerveHomotopy_assoc]
    rfl

end InfinityCat.NerveCone
