import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductHomotopyCategory
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.TwoPoints

/-!
# The suspension spectrum of two points is not that of one point

The infinite loop space of the Eilenberg–MacLane spectrum of a group with two elements has finitely
many classes of points, and more than one. A left adjoint of `Ω^∞` sends two points to a spectrum
whose maps to this one are pairs of those classes, so that spectrum is not isomorphic to the image
of one point.

## Main results

* `FoundationalLemmas.SigmaInfinity.finite_classes_stage_zero`.
* `FoundationalLemmas.SigmaInfinity.not_vertexIso_app_twoPoints`.
* `FoundationalLemmas.SigmaInfinity.exists_arrow_app_twoPoints_factors`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
  InfinityCat.EilenbergMacLaneSquares

open InfinityCat.SpacesProduct (homotopyHom_edgeOfHom_comp homotopyHom_eq_id_of_edgeOfHom pointKan)
open InfinityFoundations (spectra omegaInfinity)

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

/-- A homotopy from `c` to the identity of `C` gives one from `A ◁ c` to the identity of
`A ⊗ C`. -/
theorem nonempty_homotopy_whiskerLeft {A C : SSet.{u}} {c : C ⟶ C} {H : C ⊗ Δ[1] ⟶ C}
    (h₀ : ι₀ ≫ H = c) (h₁ : ι₁ ≫ H = 𝟙 C) :
    Nonempty (SSet.Homotopy (A ◁ c) (𝟙 (A ⊗ C))) := by
  refine ⟨{ h := lift (fst _ _ ≫ fst _ _) ((snd _ _ ▷ _) ≫ H), h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · change ι₀ ≫ _ = A ◁ c
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, whiskerLeft_fst, SSet.ι₀_fst_assoc]
    · simp only [Category.assoc, lift_snd, whiskerLeft_snd, ← h₀, SSet.ι₀_comp_assoc]
  · change ι₁ ≫ _ = 𝟙 _
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, SSet.ι₁_fst_assoc, Category.id_comp]
    · simp only [Category.assoc, lift_snd, Category.id_comp, SSet.ι₁_comp_assoc, h₁,
        Category.comp_id]
  · ext n ⟨⟨x, hx⟩, t⟩ <;> exact hx.elim

/-- The classes of points of the stage `0` of a group with two elements are finitely many. -/
theorem finite_classes_stage_zero :
    Finite (homotopyObj kanComplexNerve.point.{u} ⟶
      homotopyObj (CoherentNerve.vertexOf (stage (ULift.{u} (ZMod 2)) 0))) := by
  rw [show kanComplexNerve.point.{u} = CoherentNerve.vertexOf pointKan from
    SpacesPoint.vertex_ext _ _ rfl]
  let B := ULift.{u} (ZMod 2)
  let K : InfinityCat.SpacesProduct.Kan.{u} := DerivedGeometry.discreteKanComplex.obj B
  let s : K ⟶ stage B 0 := ObjectProperty.homMk
    (lift (SSet.cocycleSpace.ofConst B) (SSet.cofreeCochains.lift fun _ => 0))
  let r : stage B 0 ⟶ K := ObjectProperty.homMk (fst _ _ ≫ SSet.cocycleSpace.toConst B)
  have hrs : homotopyHom (SpacesProduct.edgeOfHom (r ≫ s)) = 𝟙 _ := by
    refine Eq.trans ?_ (homotopyHom_eq_id_of_edgeOfHom _ rfl)
    refine (DerivedGeometry.homotopyHom_edgeOfHom_eq_iff _ _).2 ?_
    obtain ⟨H, h₀, h₁⟩ := SSet.cofreeCochains.exists_homotopy_toUnit (A := B)
      (deg := (Prod.fst : ℕ × ℕ → ℕ))
    obtain ⟨G⟩ := nonempty_homotopy_whiskerLeft (A := SSet.cocycleSpace B 0) h₀ h₁
    refine ⟨SSet.RelativeMorphism.Homotopy.mk G.h (G.h₀.trans ?_) G.h₁ G.rel⟩
    change SSet.cocycleSpace B 0 ◁ (toUnit _ ≫ _) = (fst _ _ ≫ SSet.cocycleSpace.toConst B) ≫
      lift (SSet.cocycleSpace.ofConst B) (SSet.cofreeCochains.lift fun _ => 0)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.assoc]
      exact ((congrArg (fst _ _ ≫ ·) (SSet.cocycleSpace.zeroIso B).hom_inv_id).trans
        (Category.comp_id _)).symm
    · rw [whiskerLeft_snd, Category.assoc, lift_snd, ← Category.assoc,
        toUnit_unique (snd _ _ ≫ toUnit _) (toUnit _)]
      rfl
  have hfin : Finite (pointKan.{u} ⟶ K) := by
    refine Finite.of_injective (β := B)
      (fun f => f.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) fun f g h => ?_
    refine ObjectProperty.hom_ext _ ?_
    ext d a
    obtain rfl : a = (Δ[0] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm 0) :=
      stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact (NatTrans.naturality_apply f.hom _ _).trans
      ((congrArg _ h).trans (NatTrans.naturality_apply g.hom _ _).symm)
  have hsurj : ∀ c : homotopyObj (CoherentNerve.vertexOf pointKan.{u}) ⟶
      homotopyObj (CoherentNerve.vertexOf (stage B 0)),
        ∃ f, homotopyHom (SpacesProduct.edgeOfHom f) = c := by
    intro c
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq c
    obtain ⟨f, rfl⟩ := SpacesProduct.exists_edgeOfHom_eq e
    exact ⟨f, rfl⟩
  choose rep hrep using hsurj
  refine Finite.of_injective (fun c => rep c ≫ r) fun c c' h => ?_
  have key : ∀ d, homotopyHom (SpacesProduct.edgeOfHom ((rep d ≫ r) ≫ s)) = d := fun d => by
    rw [Category.assoc, ← homotopyHom_edgeOfHom_comp, hrs, Category.comp_id, hrep]
  exact (key c).symm.trans
    ((congrArg (fun f => homotopyHom (SpacesProduct.edgeOfHom (f ≫ s))) h).trans (key c'))

/-- A left adjoint of `Ω^∞` takes two points and one point to spectra that are not isomorphic. -/
theorem not_vertexIso_app_twoPoints
    {L : infinityCategoryOfSpaces.{u} ⟶ spectra.{u}} (hL : IsLeftAdjoint L omegaInfinity.{u}) :
    ¬ VertexIso spectra.{u} (L.app _ SpacesPoint.twoPoints.{u})
      (L.app _ kanComplexNerve.point.{u}) := by
  rintro ⟨φ⟩
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have := InfinityFoundations.quasicategory_spectra.{u}
  obtain ⟨E, hE'⟩ := exists_eilenbergMacLane_spectrum.{u}
  have hE : omegaInfinity.{u}.app _ E =
      CoherentNerve.vertexOf (EilenbergMacLaneSquares.stage (ULift.{u} (ZMod 2)) 0) := hE' 0
  obtain ⟨i, -, hi⟩ := exists_twoPoints_pairs_of_isLeftAdjoint hL
  obtain ⟨_, -, -, hu⟩ := hL
  obtain ⟨e, -, he⟩ := hu kanComplexNerve.point.{u}
  let b : (homotopyObj (L.app _ kanComplexNerve.point.{u}) ⟶ homotopyObj E) ≃
      (homotopyObj kanComplexNerve.point.{u} ⟶ homotopyObj (omegaInfinity.{u}.app _ E)) :=
    Equiv.ofBijective _ (he.bijective_homMk E)
  have : Finite (homotopyObj kanComplexNerve.point.{u} ⟶
      homotopyObj (omegaInfinity.{u}.app _ E)) := by
    rw [hE]
    exact finite_classes_stage_zero
  have : Finite (homotopyObj (L.app _ kanComplexNerve.point.{u}) ⟶ homotopyObj E) :=
    Finite.of_equiv _ b.symm
  have : Nontrivial (homotopyObj (L.app _ kanComplexNerve.point.{u}) ⟶ homotopyObj E) := by
    obtain ⟨x, y, hxy⟩ := exists_two_classes_stage_zero.{u}
    have h : Nontrivial (homotopyObj kanComplexNerve.point.{u} ⟶
        homotopyObj (omegaInfinity.{u}.app _ E)) := by
      rw [hE]
      exact ⟨_, _, hxy⟩
    exact b.nontrivial
  let T := homotopyObj (L.app _ kanComplexNerve.point.{u}) ⟶ homotopyObj E
  let pairs : (homotopyObj (L.app _ SpacesPoint.twoPoints.{u}) ⟶ homotopyObj E) ≃ (Fin 2 → T) :=
    Equiv.ofBijective (fun m j => homotopyHom ((i j).map L) ≫ m)
      ⟨fun m m' h => (hi E _).unique (congrFun h) fun _ => rfl,
        fun g => (hi E g).exists.imp fun _ hm => funext hm⟩
  have hcard : Nat.card (Fin 2 → T) = Nat.card T :=
    Nat.card_congr (pairs.symm.trans (φ.homFromEquiv (Z := homotopyObj E)))
  rw [Nat.card_fun, Nat.card_fin] at hcard
  have h2 : 2 ≤ Nat.card T := Finite.one_lt_card
  nlinarith

/-- Some arrow from the point to `Ω^∞` of the image of two points lets every other such arrow
factor through it. -/
theorem exists_arrow_app_twoPoints_factors
    {L : infinityCategoryOfSpaces.{u} ⟶ spectra.{u}} (hL : IsLeftAdjoint L omegaInfinity.{u}) :
    ∃ e : Edge kanComplexNerve.point.{u}
        (omegaInfinity.{u}.app _ (L.app _ SpacesPoint.twoPoints.{u})),
      ∀ (E : spectra.{u} _⦋0⦌)
        (f : Edge kanComplexNerve.point.{u} (omegaInfinity.{u}.app _ E)),
        ∃ g : Edge (L.app _ SpacesPoint.twoPoints.{u}) E,
          Nonempty (Edge.CompStruct e (g.map omegaInfinity.{u}) f) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have := InfinityFoundations.quasicategory_spectra.{u}
  obtain ⟨i, -, hi⟩ := exists_twoPoints_pairs_of_isLeftAdjoint hL
  obtain ⟨_, -, -, hu⟩ := hL
  obtain ⟨e, -, he⟩ := hu kanComplexNerve.point.{u}
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq (E := infinityCategoryOfSpaces.{u})
    (homotopyHom e ≫ homotopyHom (((i 0).map L).map omegaInfinity.{u}))
  refine ⟨e', fun E f => ?_⟩
  obtain ⟨g₀, hg₀⟩ := he.exists_compStruct f
  obtain ⟨m, hm⟩ := (hi E fun _ => homotopyHom g₀).exists
  obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq m
  refine ⟨g, (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
  let F := Truncated.mapHomotopyCategory ((truncation 2).map omegaInfinity.{u})
  have h := (F.map_comp _ _).symm.trans (congrArg F.map (hm 0))
  exact (congrArg (· ≫ F.map (homotopyHom g)) he').trans
    ((Category.assoc _ _ _).trans ((congrArg (homotopyHom e ≫ ·) h).trans
      ((TwoCells.nonempty_compStruct_iff _ _ _).1 hg₀)))

end FoundationalLemmas.SigmaInfinity

end
