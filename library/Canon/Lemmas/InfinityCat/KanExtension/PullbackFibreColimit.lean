import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Colimit cones in a fibre, over a pullback to an end object

Let `p : X ⟶ S` be a coCartesian fibration, `w` a map of the nerve of a category `Q` to `S` and
`s` an object of `Q` with no arrows out but its identity.  A colimit cone in the fibre of `p`
over `w s` is a colimit cone over the pullback of `p` along `w`: the only transport out of `s`
is trivial (Lurie, *Higher topos theory*, Proposition 4.3.1.10).

## Main results

* `InfinityCat.NerveCone.isColimitOver_pullback_snd`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.NerveCone

variable {K Q : Type u} [Category.{0} K] [Category.{0} Q] {X S : SSet.{u}} {p : X ⟶ S}
  (w : nerve Q ⟶ S)

/-- The fibre of a pullback, in the fibre. -/
def fibreFromPullback (x : (nerve Q) _⦋0⦌) :
    (fibre (pullback.snd p w) x : SSet.{u}) ⟶ (fibre p (w.app _ x) : SSet.{u}) :=
  Subcomplex.lift ((fibre _ x).ι ≫ pullback.fst p w) (range_le_fibre _ _ _ (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, fibre_ι_comp]
    exact const_comp _ _))

/-- The fibre, in the fibre of a pullback. -/
def fibreToPullback (x : (nerve Q) _⦋0⦌) :
    (fibre p (w.app _ x) : SSet.{u}) ⟶ (fibre (pullback.snd p w) x : SSet.{u}) :=
  Subcomplex.lift (pullback.lift (fibre p _).ι (const x)
    (by rw [fibre_ι_comp]; exact (const_comp _ _).symm)) (range_le_fibre _ _ _ (pullback.lift_snd _ _ _))

/-- The fibre of a pullback is the fibre. -/
theorem fibreFromPullback_toPullback (x : (nerve Q) _⦋0⦌) :
    fibreFromPullback (p := p) w x ≫ fibreToPullback w x = 𝟙 _ := by
  rw [← cancel_mono (fibre (pullback.snd p w) x).ι, Category.assoc, fibreToPullback,
    Subcomplex.lift_ι, Category.id_comp]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, fibreFromPullback, Subcomplex.lift_ι]
  · rw [Category.assoc, pullback.lift_snd, fibre_ι_comp, comp_const]

/-- **A colimit cone in the fibre over an end object is a colimit cone over the pullback.** -/
theorem isColimitOver_pullback_snd (hp : IsCoCartesianFibration p) {s : Q}
    (hs : ∀ (t : Q) (φ : s ⟶ t), Arrow.mk φ = Arrow.mk (𝟙 s))
    {F : nerve (Join K (Fin 1)) ⟶ (fibre p (w.app _ (nerveEquiv.symm s)) : SSet.{u})}
    (hF : IsColimitOver (terminal.from _) F) :
    IsColimitOver (pullback.snd p w)
      (pullback.lift (F ≫ (fibre p _).ι) (SSet.const (nerveEquiv.symm s))
        (by rw [Category.assoc, fibre_ι_comp, comp_const]; exact (const_comp _ _).symm)) := by
  have sq := IsPullback.of_hasPullback p w
  have hq : IsCoCartesianFibration (pullback.snd p w) :=
    IsCoCartesianFibration.of_isPullback sq hp
  have := hp.1
  have : InnerFibration (pullback.snd p w) := ⟨MorphismProperty.of_isPullback sq hp.1.mem⟩
  refine isColimitOver_of_fibre.{0, u} hq (s := s) (pullback.lift_snd _ _ _) ?_
  intro t φ H hH hH₀ hHq F₁ hF₁
  obtain rfl : s = t := congrArg Comma.right (hs t φ).symm
  obtain rfl : φ = 𝟙 s := ((Arrow.mk_eq_mk_iff _ _).1 (hs s φ)).2.2.trans (by simp)
  let x : (nerve Q) _⦋0⦌ := nerveEquiv.symm s
  have hHc : H ≫ pullback.snd p w = SSet.const x := by
    rw [hHq]
    ext ⟨⟨d⟩⟩ ⟨e, z⟩
    refine CategoryTheory.Functor.hext (fun i ↦ ?_) fun i i' f ↦ ?_
    · have he : ∀ a : Fin 2 × Join K (Fin 1), ((transformationFunctor
          ((Functor.const (Join K (Fin 1))).map (𝟙 s))).obj a) = s := by
        rintro ⟨a, b⟩
        fin_cases a <;> rfl
      exact he _
    · have hm : ∀ {a b : Fin 2 × Join K (Fin 1)} (g : a ⟶ b), HEq ((transformationFunctor
          ((Functor.const (Join K (Fin 1))).map (𝟙 s))).map g) (𝟙 s) := by
        rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨g, g'⟩
        fin_cases a <;> fin_cases b
        · exact heq_of_eq (Category.id_comp _)
        · exact heq_of_eq (Category.id_comp _)
        · exact absurd (leOfHom g) (show ¬ ((1 : Fin 2) ≤ 0) by decide)
        · exact heq_of_eq (Category.id_comp _)
      exact hm _
  let H' : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ (fibre (pullback.snd p w) x : SSet.{u}) :=
    Subcomplex.lift H (range_le_fibre _ _ _ hHc)
  let Φ := fibreFromPullback (p := p) w x
  let H₁ := H' ≫ Φ
  have hend₀ : atEnd 0 H₁ = F := by
    rw [← cancel_mono (fibre p _).ι]
    change (lift _ _ ≫ H' ≫ Φ) ≫ _ = _
    simp only [Category.assoc, Φ, fibreFromPullback, Subcomplex.lift_ι]
    simp only [H', Subcomplex.lift_ι_assoc]
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ pullback.fst p w) hH₀).trans (pullback.lift_fst _ _ _)
  have hend₁ : atEnd 1 H₁ = F₁ ≫ Φ := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Φ) ?_)
    rw [← cancel_mono (fibre (pullback.snd p w) x).ι, Category.assoc, hF₁]
    exact congrArg (lift _ _ ≫ ·) (Subcomplex.lift_ι _ _)
  have : Quasicategory (⊤_ SSet.{u}) := by
    rw [quasicategory_iff_innerFibration, innerFibration_iff,
      Subsingleton.elim (terminal.from (⊤_ SSet.{u})) (𝟙 _)]
    exact innerFibrations.id_mem _
  have : Quasicategory (fibre p (w.app _ x) : SSet.{u}) := quasicategory_fibre _ _
  have : InnerFibration (terminal.from (fibre p (w.app _ x) : SSet.{u})) :=
    (quasicategory_iff_innerFibration _).1 this
  have hT : ∀ {d : SimplexCategoryᵒᵖ} (a b : (⊤_ SSet.{u}).obj d), a = b := fun {d} a b ↦
    (SSet.yonedaEquiv (n := d.unop)).symm.injective (terminal.hom_ext _ _)
  have hcol := IsColimitOver.atEnd_one.{0, u} (p := terminal.from _) (H := H₁)
    ((congrArg (IsColimitOver _) hend₀).mpr hF)
    (fun v ↦ isCoCartesianEdge_of_invStruct _ (by
      have hv : (component H' v).1 = component H v :=
        ((SSet.yonedaEquiv_comp (lift (𝟙 Δ[1]) (SSet.const v) ≫ H')
          (fibre (pullback.snd p w) x).ι).symm.trans (congrArg SSet.yonedaEquiv
            ((Category.assoc _ _ _).trans (congrArg (lift _ _ ≫ ·) (Subcomplex.lift_ι _ _)))))
      obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (p := pullback.snd p w)
        (Edge.mk' (component H' v))
        ((congrArg (IsCoCartesianEdge (pullback.snd p w)) hv).mpr (hH v))
      refine ⟨(I.map Φ).ofEq ?_⟩
      exact (SSet.yonedaEquiv_comp (lift (𝟙 Δ[1]) (SSet.const v) ≫ H') Φ).symm.trans
        (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))))
    (fun r w' _ ↦ ⟨terminal.from _, terminal.hom_ext _ _, terminal.hom_ext _ _,
      fun _ ↦ hT _ _⟩)
  rw [hend₁] at hcol
  intro r f w' _ hf
  obtain ⟨G, hG, -⟩ := hcol r (f ≫ Φ) (terminal.from _) (terminal.hom_ext _ _)
    (by rw [← Category.assoc, hf])
  refine ⟨G ≫ fibreToPullback w x, ?_, terminal.hom_ext _ _⟩
  rw [reassoc_of% hG, fibreFromPullback_toPullback, Category.comp_id]

end InfinityCat.NerveCone
