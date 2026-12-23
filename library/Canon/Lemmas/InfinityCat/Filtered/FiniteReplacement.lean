import Canon.Lemmas.SSet.FilteredContractible
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Kan fibrations glued from finite simplicial subsets

For `p : X ⟶ B` factor the restriction of `p` to each finite `D ⊆ X` functorially into an anodyne
extension and a Kan fibration and take the colimit `R`.  As horns are finite, `R ⟶ B` is a Kan
fibration; every map of `X` over `B` to a Kan fibration factors through `R`, and every finite
diagram in `R` comes from one of the stages.

## Main results

* `SSet.exists_finite_replacement`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace SSet

open FilteredContractible in
/-- The colimit of the factorisations of the restrictions of `p` to finite simplicial subsets: a
Kan fibration over `B` through which maps to Kan fibrations factor, and whose finite diagrams,
with a part lifted to `X`, come from anodyne extensions of finite simplicial subsets of `X`. -/
theorem exists_finite_replacement {X B : SSet.{u}} (p : X ⟶ B) :
    ∃ (R : SSet.{u}) (pR : R ⟶ B) (toR : X ⟶ R), Fibration pR ∧ toR ≫ pR = p ∧
      (∀ (P : SSet.{u}) (π : P ⟶ B) [Fibration π] (f : X ⟶ P), f ≫ π = p →
        ∃ g : R ⟶ P, toR ≫ g = f ∧ g ≫ π = pR) ∧
      ∀ (M N : SSet.{u}) [M.Finite] [N.Finite] (i : M ⟶ N) (u : M ⟶ X) (t : N ⟶ R),
        i ≫ t = u ≫ toR →
        ∃ (D : FiniteSub X) (uD : M ⟶ D.1) (T : SSet.{u}) (η : (D.1 : SSet.{u}) ⟶ T) (ι : T ⟶ R)
          (t' : N ⟶ T), uD ≫ D.1.ι = u ∧ anodyneExtensions η ∧ η ≫ ι = D.1.ι ≫ toR ∧
            t' ≫ ι = t ∧ i ≫ t' = uD ≫ η := by
  let data := MorphismProperty.functorialFactorizationData J.{u}.rlp.llp J.{u}.rlp
  let F : FiniteSub X ⥤ Arrow SSet.{u} :=
    { obj := fun D => Arrow.mk (D.1.ι ≫ p)
      map := fun f => Arrow.homMk (Subcomplex.homOfLE (leOfHom f)) (𝟙 B) (by simp)
      map_id := fun _ => by ext : 1 <;> simp
      map_comp := fun _ _ => by ext : 1 <;> simp <;> rfl }
  let R := colimit (F ⋙ data.Z)
  let π : ∀ D : FiniteSub X, data.Z.obj (F.obj D) ⟶ B := fun D => data.p.app (F.obj D)
  let η : ∀ D : FiniteSub X, (D.1 : SSet.{u}) ⟶ data.Z.obj (F.obj D) :=
    fun D => data.i.app (F.obj D)
  have hπ : ∀ {D E : FiniteSub X} (f : D ⟶ E), data.Z.map (F.map f) ≫ π E = π D := fun f => by
    exact (data.p.naturality (F.map f)).trans (Category.comp_id _)
  have hη : ∀ {D E : FiniteSub X} (f : D ⟶ E),
      η D ≫ data.Z.map (F.map f) = Subcomplex.homOfLE (leOfHom f) ≫ η E := fun f =>
    (data.i.naturality (F.map f)).symm
  let pR : R ⟶ B := colimit.desc (F ⋙ data.Z)
    { pt := B
      ι := { app := π, naturality := fun _ _ f => (hπ f).trans (Category.comp_id _).symm } }
  have hpR : ∀ D, colimit.ι (F ⋙ data.Z) D ≫ pR = π D := fun D => colimit.ι_desc _ _
  -- the horns are finite, so `pR` is a Kan fibration
  have : Fibration pR := by
    rw [HomotopicalAlgebra.fibration_iff]
    intro A C j hj
    refine ⟨fun {f g} sq => ⟨⟨?_⟩⟩⟩
    refine Classical.choice ?_
    have : A.Finite := by
      simp only [J, MorphismProperty.iSup_iff] at hj
      obtain ⟨n, ⟨a⟩⟩ := hj
      infer_instance
    obtain ⟨D, t, ht⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
      (colimit.isColimit (F ⋙ data.Z)) f
    have : HasLiftingProperty j (π D) := data.hp (F.obj D) _ hj
    have sqD : CommSq t j (π D) g := ⟨by
      rw [← hpR, ← sq.w, ← ht, Category.assoc]; rfl⟩
    exact ⟨⟨sqD.lift ≫ colimit.ι _ D, by rw [sqD.fac_left_assoc]; exact ht,
      by rw [Category.assoc, hpR, sqD.fac_right]⟩⟩
  -- the map of `X` to `R`
  have leg : ∀ (D E : FiniteSub X) {m : SimplexCategoryᵒᵖ} (y : X.obj m) (hD : y ∈ D.1.obj m)
      (hE : y ∈ E.1.obj m), (η D ≫ colimit.ι (F ⋙ data.Z) D).app m ⟨y, hD⟩ =
        (η E ≫ colimit.ι (F ⋙ data.Z) E).app m ⟨y, hE⟩ := fun D E m y hD hE => by
    obtain ⟨C, hDC, hEC⟩ := exists_le_le D E
    have e : ∀ {D : FiniteSub X} (h : D ≤ C), η D ≫ colimit.ι (F ⋙ data.Z) D =
        Subcomplex.homOfLE h ≫ η C ≫ colimit.ι (F ⋙ data.Z) C := fun h => by
      rw [← colimit.w (F ⋙ data.Z) (homOfLE h), Functor.comp_map, ← Category.assoc, hη,
        Category.assoc]
    rw [e hDC, e hEC]
    rfl
  let toR : X ⟶ R :=
    { app := fun m => ↾fun x => (η (exists_mem x).choose ≫
        colimit.ι (F ⋙ data.Z) (exists_mem x).choose).app m ⟨x, (exists_mem x).choose_spec⟩
      naturality := fun m m' φ => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        exact (leg _ (exists_mem x).choose _ (exists_mem (X.map φ x)).choose_spec
          ((exists_mem x).choose.1.map φ (exists_mem x).choose_spec)).trans
          (NatTrans.naturality_apply (η _ ≫ colimit.ι (F ⋙ data.Z) _) φ
            ⟨x, (exists_mem x).choose_spec⟩) }
  have htoR : ∀ D : FiniteSub X, D.1.ι ≫ toR = η D ≫ colimit.ι (F ⋙ data.Z) D := fun D =>
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ =>
      leg _ D x (exists_mem x).choose_spec hx
  have htoRp : toR ≫ pR = p := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨D, hD⟩ := exists_mem x
    have h : D.1.ι ≫ toR ≫ pR = D.1.ι ≫ p := by
      rw [← Category.assoc, htoR, Category.assoc, hpR]
      exact data.fac_app
    exact congrArg (fun φ : (D.1 : SSet.{u}) ⟶ B => φ.app m ⟨x, hD⟩) h
  let ηX : X ⟶ data.Z.obj (Arrow.mk p) := data.i.app (Arrow.mk p)
  let πX : data.Z.obj (Arrow.mk p) ⟶ B := data.p.app (Arrow.mk p)
  let β : ∀ D : FiniteSub X, F.obj D ⟶ Arrow.mk p := fun D => Arrow.homMk D.1.ι (𝟙 B) (Category.comp_id _).symm
  let ρ : R ⟶ data.Z.obj (Arrow.mk p) := colimit.desc (F ⋙ data.Z)
    { pt := data.Z.obj (Arrow.mk p)
      ι :=
        { app := fun D => data.Z.map (β D)
          naturality := fun D E f => by
            refine Eq.trans ?_ (Category.comp_id _).symm
            refine (data.Z.map_comp (F.map f) (β E)).symm.trans (congrArg data.Z.map ?_)
            ext : 1 <;> simp [F, β] } }
  have hρ : ∀ D, colimit.ι (F ⋙ data.Z) D ≫ ρ = data.Z.map (β D) := fun D => colimit.ι_desc _ _
  refine ⟨R, pR, toR, ‹_›, htoRp, fun P π _ f hf => ?_, fun M N _ _ i u t hit => ?_⟩
  · have hπP : J.{u}.rlp π := by
      rwa [HomotopicalAlgebra.fibration_iff] at ‹Fibration π›
    have : HasLiftingProperty ηX π := (data.hi (Arrow.mk p)) _ hπP
    have sq : CommSq f ηX π πX := ⟨hf.trans (data.fac_app (f := Arrow.mk p)).symm⟩
    refine ⟨ρ ≫ sq.lift, ?_, ?_⟩
    · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
      obtain ⟨D, hD⟩ := exists_mem x
      have h : D.1.ι ≫ toR ≫ ρ ≫ sq.lift = D.1.ι ≫ f := by
        rw [← Category.assoc, htoR, Category.assoc, reassoc_of% (hρ D)]
        refine (congrArg (· ≫ sq.lift) (data.i.naturality (β D)).symm).trans ?_
        exact (Category.assoc _ _ _).trans (congrArg (D.1.ι ≫ ·) sq.fac_left)
      exact congrArg (fun φ : (D.1 : SSet.{u}) ⟶ P => φ.app m ⟨x, hD⟩) h
    · refine colimit.hom_ext fun D => ?_
      rw [Category.assoc, sq.fac_right, reassoc_of% (hρ D), hpR]
      exact (data.p.naturality (β D)).trans (Category.comp_id _)
  · let D₀ : FiniteSub X := ⟨Subcomplex.range u, inferInstance⟩
    obtain ⟨D₁, t₁, ht₁⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
      (colimit.isColimit (F ⋙ data.Z)) t
    obtain ⟨D, a, b, hab⟩ := IsFinitelyPresentable.exists_eq_of_isColimit
      (colimit.isColimit (F ⋙ data.Z)) (i ≫ t₁) (Subcomplex.toRange u ≫ η D₀) (by
        rw [Category.assoc, Category.assoc]
        refine ((congrArg (i ≫ ·) ht₁).trans hit).trans ?_
        refine Eq.trans ?_ (congrArg (Subcomplex.toRange u ≫ ·) (htoR D₀))
        rw [← Category.assoc, Subfunctor.toRange_ι])
    refine ⟨D, Subcomplex.toRange u ≫ Subcomplex.homOfLE (leOfHom b), data.Z.obj (F.obj D), η D,
      colimit.ι (F ⋙ data.Z) D, t₁ ≫ data.Z.map (F.map a), ?_, data.hi (F.obj D), (htoR D).symm,
      ?_, ?_⟩
    · rw [Category.assoc, Subcomplex.homOfLE_ι, Subfunctor.toRange_ι]
    · rw [Category.assoc]
      exact (congrArg (t₁ ≫ ·) (colimit.w (F ⋙ data.Z) a)).trans ht₁
    · rw [← Category.assoc]
      refine hab.trans ?_
      rw [Functor.comp_map, Category.assoc, hη, Category.assoc]

end SSet
