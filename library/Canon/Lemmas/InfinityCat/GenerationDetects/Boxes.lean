import Canon.Lemmas.DerivedGeometry.MappingPrestack.LeftLifting
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Sections of a left fibration over an edge

Over an edge `e : x ⟶ y` of the base a left fibration `π` has a transport from the fibre over `x`
to the fibre over `y`.  It is an equivalence exactly when partial sections over `e` with given end
over `y` extend, and this is the form in which it is used here.  For the slice under a point `d`
the transport is composition `Map(d, x) ⟶ Map(d, y)` with `e`.

## Main results

* `InfinityCat.SolvesBoxes`: the extension property.
* `InfinityCat.solvesBoxes_of_isInvertibleEdge`: it holds over invertible edges.
* `InfinityCat.SolvesBoxes.of_retract`: it passes to retracts up to homotopy over the base.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open HomInitial (endMap)

variable {S M D : SSet.{u}}

/-- Sections of `π` over the edge `e`, given on a simplicial subset and at the end `1`, extend.
For a left fibration this says that transport along `e` is an equivalence of fibres. -/
def SolvesBoxes (π : S ⟶ D) (e : Δ[1] ⟶ D) : Prop :=
  ∀ ⦃B : SSet.{u}⦄ (A : B.Subcomplex) (a : Δ[1] ⊗ (A : SSet.{u}) ⟶ S) (b : B ⟶ S),
    a ≫ π = fst _ _ ≫ e → b ≫ π = endMap 1 B ≫ fst _ _ ≫ e →
    endMap 1 (A : SSet.{u}) ≫ a = A.ι ≫ b →
      ∃ l : Δ[1] ⊗ B ⟶ S, Δ[1] ◁ A.ι ≫ l = a ∧ endMap 1 B ≫ l = b ∧ l ≫ π = fst _ _ ≫ e

/-- Over an invertible edge sections of a left fibration extend. -/
theorem solvesBoxes_of_isInvertibleEdge [Quasicategory D] {π : S ⟶ D}
    (hπ : SSet.leftFibrations π) {e : Δ[1] ⟶ D} (he : D.IsInvertibleEdge (SSet.yonedaEquiv e)) :
    SolvesBoxes π e := fun B A a b ha hb hab => by
  refine hπ.exists_homotopy_lift_one A (fst _ _ ≫ e) a b ?_ hab hb fun k => ?_
  · rw [ha, whiskerLeft_fst_assoc]
  · rwa [lift_fst_assoc, Category.id_comp]

/-- The extension property passes to retracts up to homotopy over the base. -/
theorem SolvesBoxes.of_retract {π : S ⟶ D} {π' : M ⟶ D} {e : Δ[1] ⟶ D}
    (hπ : SSet.leftFibrations π) (Φ : S ⟶ M) (Ψ : M ⟶ S) (H : S ⊗ Δ[1] ⟶ S)
    (hΦ : Φ ≫ π' = π) (hΨ : Ψ ≫ π = π') (H₀ : ι₀ ≫ H = Φ ≫ Ψ) (H₁ : ι₁ ≫ H = 𝟙 S)
    (hH : H ≫ π = fst _ _ ≫ π) (h : SolvesBoxes π' e) : SolvesBoxes π e := by
  intro B A a b ha hb hab
  obtain ⟨l', hl'a, hl'b, hl'⟩ := h A (a ≫ Φ) (b ≫ Φ) (by rw [Category.assoc, hΦ, ha])
    (by rw [Category.assoc, hΦ, hb]) (by rw [← Category.assoc, hab, Category.assoc])
  let W₀ : (Δ[1] ⊗ B : SSet.{u}).Subcomplex := A.preimage (snd _ _)
  let W₁ : (Δ[1] ⊗ B : SSet.{u}).Subcomplex := Subcomplex.range (endMap 1 B)
  let p₀ : (W₀ : SSet.{u}) ⟶ Δ[1] ⊗ (A : SSet.{u}) :=
    CartesianMonoidalCategory.lift (W₀.ι ≫ fst _ _) (Subcomplex.lift (W₀.ι ≫ snd _ _) (by
      rintro d _ ⟨z, rfl⟩
      exact z.2))
  obtain ⟨g, hg₀, hg₁⟩ := exists_glue W₀ W₁ (W₀ ⊔ W₁) le_rfl (p₀ ≫ a) (W₁.ι ≫ snd _ _ ≫ b)
    fun d z h₀ h₁ => by
      obtain ⟨y, rfl⟩ := h₁
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hab d) ⟨y, h₀⟩
  have ext : ∀ {Z : SSet.{u}} (f f' : ((W₀ ⊔ W₁ : (Δ[1] ⊗ B : SSet.{u}).Subcomplex) :
      SSet.{u}) ⟶ Z),
      (∀ d z (hz : z ∈ W₀.obj d), f.app d ⟨z, Or.inl hz⟩ = f'.app d ⟨z, Or.inl hz⟩) →
      (∀ d z (hz : z ∈ W₁.obj d), f.app d ⟨z, Or.inr hz⟩ = f'.app d ⟨z, Or.inr hz⟩) → f = f' := by
    intro Z f f' h₀ h₁
    ext d ⟨z, hz | hz⟩
    exacts [h₀ d z hz, h₁ d z hz]
  have hgπ : g ≫ π = (W₀ ⊔ W₁).ι ≫ fst _ _ ≫ e := by
    refine ext _ _ (fun d z hz => ?_) (fun d z hz => ?_)
    · exact (congrArg (π.app d) (hg₀ d z _ hz)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app ha d) (p₀.app d ⟨z, hz⟩))
    · refine (congrArg (π.app d) (hg₁ d z _ hz)).trans ?_
      obtain ⟨y, rfl⟩ := hz
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hb d) y
  have hgΦ : (W₀ ⊔ W₁).ι ≫ l' = g ≫ Φ := by
    refine ext _ _ (fun d z hz => ?_) (fun d z hz => ?_)
    · refine Eq.trans ?_ (congrArg (Φ.app d) (hg₀ d z _ hz)).symm
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hl'a d) (p₀.app d ⟨z, hz⟩)
    · refine Eq.trans ?_ (congrArg (Φ.app d) (hg₁ d z _ hz)).symm
      obtain ⟨y, rfl⟩ := hz
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hl'b d) y
  obtain ⟨L, hLπ, hLg, -⟩ := hπ.exists_homotopy_lift (W₀ ⊔ W₁).ι
    (fst (Δ[1] ⊗ B) Δ[1] ≫ fst _ _ ≫ e) ((g ▷ Δ[1]) ≫ H) (l' ≫ Ψ)
    (by rw [Category.assoc, hH, whiskerRight_fst_assoc, whiskerRight_fst_assoc, hgπ])
    (by rw [Category.assoc, hΨ, hl', ι₀_fst_assoc])
    (by rw [reassoc_of% hgΦ, ι₀_comp_assoc, H₀])
  have hres : (W₀ ⊔ W₁).ι ≫ ι₁ ≫ L = g := by
    rw [← Category.assoc, ← ι₁_comp, Category.assoc, hLg, ι₁_comp_assoc, H₁, Category.comp_id]
  refine ⟨ι₁ ≫ L, ?_, ?_, by rw [Category.assoc, hLπ, ι₁_fst_assoc]⟩
  · ext d ⟨s, y⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hres d) ⟨(s, y.1), Or.inl y.2⟩).trans
      (hg₀ d _ _ y.2)
  · ext d y
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hres d)
      ⟨(endMap 1 B).app d y, Or.inr ⟨y, rfl⟩⟩).trans (hg₁ d _ _ ⟨y, rfl⟩)

end InfinityCat
