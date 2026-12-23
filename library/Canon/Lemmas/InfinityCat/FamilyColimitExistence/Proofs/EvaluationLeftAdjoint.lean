import Canon.Bridge.Proofs.InfinityCat.NerveCone.FibreColimit
import Canon.Bridge.Proofs.InfinityCat.SectionKan.Restrict
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.SmallSections
import Canon.Lemmas.InfinityCat.SectionKan.Extension
import Canon.Lemmas.InfinityCat.SectionKan.PointSections
import Canon.Lemmas.InfinityCat.SectionKan.Steps

/-!
# Evaluation of all sections has a left adjoint

Let `p` be a coCartesian fibration over the nerve of a locally small category whose fibres have
small colimits, which the associated functors preserve.  Evaluation of all sections of `p` at an
object `o` has a left adjoint: the relative left Kan extension from `o`, whose value at `b` is the
sum over the arrows `o ⟶ b` of the transports (Lurie, *Higher topos theory*, Proposition
4.3.2.17).

## Main results

* `InfinityCat.exists_adjunction_fullSectionsValue`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

open SectionKan
open KanExtension (Below cone)

variable {B : Type u} [Category.{0} B] {X : SSet.{u}} {p : X ⟶ nerve B} (o : B)

/-- The objects at time `0` over `o` form a point. -/
theorem eq_bottom_identities (a : Stage.Bottom (fun b : B ↦ b = o) (identities B)) :
    a = ⟨⟨o, 0, fun _ ↦ rfl⟩, rfl⟩ := by
  obtain ⟨⟨x, t, hx⟩, ht⟩ := a
  obtain rfl : t = 0 := ht
  obtain rfl : x = o := hx rfl
  rfl

/-- Arrows at time `0` over `o` are identities. -/
theorem subsingleton_hom_bottom_identities
    (a a' : Stage.Bottom (fun b : B ↦ b = o) (identities B)) : Subsingleton (a ⟶ a') := by
  obtain rfl := eq_bottom_identities o a
  obtain rfl := eq_bottom_identities o a'
  refine ⟨fun f g ↦ ObjectProperty.hom_ext _ (Stage.hom_ext ?_)⟩
  obtain ⟨_, hf⟩ := f.hom.2.2 rfl
  obtain ⟨_, hg⟩ := g.hom.2.2 rfl
  exact hf.trans hg.symm

/-- The diagrams below an object of time `1` of the relative Kan extension from `o` are small. -/
theorem small_below_identities (b : SectionKan.Stage (fun b : B ↦ b = o) (identities B)) :
    Small.{w} (Below (Stage.IsBottom (fun b : B ↦ b = o) (identities B)) b) :=
  small_of_injective (β := o ⟶ b.obj)
    (f := fun A ↦ eqToHom (congrArg (fun a : Stage.Bottom _ _ ↦ a.obj.obj)
      (eq_bottom_identities o A.left)).symm ≫ A.hom.1)
    fun A A' h ↦ by
      obtain ⟨a, ⟨⟨⟩⟩, f⟩ := A
      obtain ⟨a', ⟨⟨⟩⟩, f'⟩ := A'
      obtain rfl := eq_bottom_identities o a
      obtain rfl := eq_bottom_identities o a'
      obtain rfl : f = f' := Stage.hom_ext (by simpa using h)
      rfl

variable (hp : IsCoCartesianFibration p)
  (hcol : ∀ s (L : SSet.{u}) (_ : ∀ n, Small.{w} (L.obj n)),
    HasColimitsOfShape L (fibre p s : SSet.{u}))
  (hF : ∀ {s t : (nerve B) _⦋0⦌} (f : Edge s t)
    (T : (fibre p s : SSet.{u}) ⟶ fibre p t), IsAssociatedFunctor p f T →
      ∀ L : SSet.{u}, (∀ n, Small.{w} (L.obj n)) → PreservesColimitsOfShape L T)

include hp hcol hF in
/-- **Evaluation of all sections at an object has a left adjoint.** -/
theorem exists_adjunction_fullSectionsValue {P : Set (((ihom (nerve B)).obj X) _⦋0⦌)}
    (hP : ∀ x, x ∈ P) :
    ∃ (hA : Quasicategory (fibre p (nerveEquiv.symm o) : SSet.{u}))
      (hB : Quasicategory (fullSections p (𝟙 (nerve B)) P : SSet.{u}))
      (F : (⟨_, hA⟩ : QCat.{u}) ⟶ ⟨_, hB⟩),
      Nonempty (InfinityCat.Adjunction F (ObjectProperty.homMk
        (fullSectionsValue p (𝟙 (nerve B)) P (nerveEquiv.symm o)))) := by
  have := hp.1
  let O : B → Prop := fun b ↦ b = o
  let J := Stage.bottom O (identities B) ⋙ Stage.proj O (identities B)
  obtain ⟨hA, hB, F, ⟨adj⟩⟩ := exists_adjunction_restrict (O := O) (W := identities B)
    p (𝟭 B) Set.univ P (fun _ _ _ ↦ trivial)
    (exists_isInitialOver_restrictBottom (fun s hs _ b _ ↦ by
      have := small_below_identities.{w} o b
      let K := Below (Stage.IsBottom O (identities B)) b
      let γ : Join K (Fin 1) ⥤ B :=
        cone (Stage.IsBottom O (identities B)) (ComposableArrows.mk₀ b) ⋙
          Stage.proj O (identities B)
      have hK : ∀ n, Small.{w} ((nerve K).obj n) := fun n ↦ small_nerve_obj_of_small.{w, u} K n
      obtain ⟨G, hG₁, hG₂, hG₃⟩ := NerveCone.exists_isColimitOver.{0, u} hp γ
        (nerveMap (CostructuredArrow.proj _ b) ≫ s)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs).trans
          (congrArg nerveMap (CategoryTheory.Functor.hext
            (F := CostructuredArrow.proj _ b ⋙
              (Stage.bottom O (identities B) ⋙ Stage.proj O (identities B) ⋙ 𝟭 B))
            (G := Join.inclLeft K (Fin 1) ⋙ γ) (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl))))
        fun d hd ↦ NerveCone.exists_isColimitOver_fibre.{u} hp
          (fun φ _ hG ↦ hF _ _ hG _ hK) (hcol _ _ hK) d hd
      exact ⟨G, hG₂, hG₃, hG₁⟩) fun _ _ _ _ ↦ hP _)
  let a₀ : Stage.Bottom O (identities B) := ⟨⟨o, 0, fun _ ↦ rfl⟩, rfl⟩
  let b₀ : (nerve (Stage.Bottom O (identities B))) _⦋0⦌ := nerveEquiv.symm a₀
  have hb₀ : 𝟙 (nerve (Stage.Bottom O (identities B))) = SSet.const b₀ := by
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    obtain ⟨⟨m⟩⟩ := d
    have hs := subsingleton_hom_bottom_identities o
    exact (CategoryTheory.Functor.ext (fun i ↦ eq_bottom_identities o _)
      (fun _ _ _ ↦ (hs _ _).elim _ _) :
        (y : ComposableArrows _ m) = ((SSet.const b₀ :
          nerve (Stage.Bottom O (identities B)) ⟶ _).app _ y : ComposableArrows _ m))
  have := isIso_evalSection p (nerveMap (J ⋙ 𝟭 B)) hb₀
  have e₀ : ((nerveMap (J ⋙ 𝟭 B)).app _ b₀ : (nerve B) _⦋0⦌) = nerveEquiv.symm o :=
    ComposableArrows.ext₀ rfl
  let e : (fullSections p (nerveMap (J ⋙ 𝟭 B)) Set.univ : SSet.{u}) ≅
      (fibre p (nerveEquiv.symm o) : SSet.{u}) :=
    asIso (evalSection p (nerveMap (J ⋙ 𝟭 B)) Set.univ b₀) ≪≫
      eqToIso (congrArg (fun s : (nerve B) _⦋0⦌ ↦ (fibre p s : SSet.{u})) e₀)
  have hC : Quasicategory (fibre p (nerveEquiv.symm o) : SSet.{u}) := quasicategory_fibre _ _
  let eF : (⟨_, hC⟩ : QCat.{u}) ⟶ ⟨_, hA⟩ := ObjectProperty.homMk e.inv
  let eG : (⟨_, hA⟩ : QCat.{u}) ⟶ ⟨_, hC⟩ := ObjectProperty.homMk e.hom
  obtain ⟨adj'⟩ := Adjunction.nonempty_comp
    (Adjunction.ofIso eF eG e.inv_hom_id e.hom_inv_id) adj
  refine ⟨hC, hB, eF ≫ F, ⟨?_⟩⟩
  refine cast (congrArg (InfinityCat.Adjunction (eF ≫ F)) (ObjectProperty.hom_ext _ ?_)) adj'
  refine (cancel_mono (fibre p (nerveEquiv.symm o)).ι).1 ?_
  ext d x
  rfl

end InfinityCat
