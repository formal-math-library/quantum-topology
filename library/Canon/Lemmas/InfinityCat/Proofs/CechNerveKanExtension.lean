import Canon.Lemmas.FurtherTheory.AugmentedCechNerve.PowerFunctorExistence
import Canon.Lemmas.InfinityCat.KanExtension.RightFibration
import Canon.Lemmas.InfinityCat.LocalObjects.OverContraction
import Canon.Lemmas.InfinityCat.Proofs.AugmentedIndex
import Canon.Lemmas.InfinityCat.Proofs.RightKanEquivalence
import Canon.Lemmas.InfinityCat.Stable.Additive.IsoSquare

/-!
# Čech nerves are right Kan extensions

An augmented simplicial object of an ∞-category is a Čech nerve of its augmentation exactly when it
is a right Kan extension from the objects `[-1]` and `[0]` (Lurie, *Higher topos theory*,
Proposition 6.1.2.11): its value at `[n]` is the limit of its values at these objects under `[n]`.
Here Čech nerves are defined by power functors in the slice.  There the value at `[-1]` is final, so
the limits over the objects `[-1]` and `[0]` are the products over the vertices, and the projection
of the slice preserves and detects them, since `[-1]` is terminal among the indices.

## Main results

* `InfinityCat.isAugmentedCechNerve_iff_isRightKanExtension`: Čech nerves of a given morphism.
* `InfinityCat.isAugmentedCechNerve_augmentation_iff`: Čech nerves of their augmentation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.KanExtension InfinityCat.NerveCone InfinityCat.AugmentedIndex

noncomputable section

namespace InfinityCat

section Power

variable {E : SSet.{u}} {F : nerve FintypeCat.Skeleton.{u}ᵒᵖ ⟶ E}

/-- For the augmented simplicial object of `F` the cone of the vertices of `[n]` is that of the
points of the set with `n + 1` elements. -/
theorem vertexCone_augmentedSimplicialPower (n : ℕ) :
    cylinder _ ≫ nerveMap (vertexCone n) ≫ dual (𝟭 _) (augmentedSimplicialPower F) =
      pointsCocone F (n + 1) := by
  rw [augmentedSimplicialPower, dual, Functor.map_comp]
  refine DiscreteShape.hom_ext fun i ↦ SSet.yonedaEquiv.injective ?_
  refine congrArg (fun z ↦ (opFunctor.map F).app _ z) (opObjEquiv.injective ?_)
  refine ComposableArrows.ext₁ ?_ ?_ ?_
  all_goals rfl

/-- **The augmented simplicial object of a power functor is a right Kan extension** from the
objects `[-1]` and `[0]`. -/
theorem isRightKanExtension_augmentedSimplicialPower [Quasicategory E] {c : E _⦋0⦌}
    (hF : IsPowerFunctor c F) :
    IsRightKanExtension.{u, u} (terminal.from E) IsLow (augmentedSimplicialPower F) := by
  rintro ⟨⟨⟨a⟩⟩⟩ hb
  have : IsEmpty ((nerve (Discrete (ULift.{u} (Fin 0)))) _⦋0⦌) :=
    ⟨fun x ↦ (nerveEquiv x).as.down.elim0⟩
  rcases a with n | _
  · refine (isColimitOver_iff_isColimitCocone_vertexCone n.len ?_).2 ?_
    · have h := (isStronglyFinal_iff_isStronglyInitial_op _).2
        ((isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).1 (hF.2 0))
      convert h using 1
      exact congrArg (F.app (op ⦋0⦌)) (nerveEquiv.injective rfl)
    · rw [vertexCone_augmentedSimplicialPower]
      convert hF.2 (n.len + 1) using 1
      exact congrArg (fun z ↦ opObjEquiv.symm (F.app (op ⦋0⦌) z)) (nerveEquiv.injective rfl)
  · exact absurd (Or.inl rfl) hb

end Power

section Slice

variable {D : SSet.{u}} {c d : D _⦋0⦌} {f : SSet.Edge c d}

/-- An augmented simplicial object with augmentation `f` lies over the target of `f`. -/
theorem exists_lift_altSliceOver {X : nerve Index.{u} ⟶ D}
    (hX : lowEdge ≫ X = SSet.yonedaEquiv.symm f.edge) :
    ∃ Y : nerve Index.{u} ⟶ altSliceOver (SSet.yonedaEquiv.symm d),
      Y ≫ altSliceOver.forget _ = X ∧
        Y.app (op ⦋0⦌) (nerveEquiv.symm zero) = altSliceOver.coneVertex d f.edge f.tgt_eq ∧
        Y.app (op ⦋0⦌) (nerveEquiv.symm star) =
          altSliceOver.coneVertex d (SSet.Edge.id d).edge (SSet.Edge.id d).tgt_eq := by
  have hf : X.app (op ⦋1⦌) augmentationOpEdge.edge = f.edge := by
    rw [SSet.yonedaEquiv_symm_comp] at hX
    exact SSet.yonedaEquiv.symm.injective hX
  have hd : X.app (op ⦋0⦌) (nerveEquiv.symm star) = d := by
    rw [← f.tgt_eq, ← hf]
    exact (augmentationOpEdge.map X).tgt_eq.symm
  let H := nerveHomotopy toStar ≫ X
  have H₁ : ι₁ ≫ H = SSet.const d := by
    rw [ι₁_nerveHomotopy_assoc, nerveMap_const]
    exact (const_comp (nerveEquiv.symm star : (nerve Index.{u}) _⦋0⦌) X).trans
      (congrArg SSet.const hd)
  let Y := altSliceOver.ofCocone H H₁
  have hY : (Y ▷ Δ[1]) ≫ altSliceOver.cocone d = H := altSliceOver.ofCocone_cocone _ _
  have hv : ∀ a : Index.{u}, ∃ h, Y.app (op ⦋0⦌) (nerveEquiv.symm a) = altSliceOver.coneVertex d
      (X.app (op ⦋1⦌) (ComposableArrows.mk₁ (isTerminalStar.from a))) h := by
    intro a
    obtain ⟨h, hs⟩ := altSliceOver.exists_eq_coneVertex d (Y.app (op ⦋0⦌) (nerveEquiv.symm a))
    have e : (altSliceOver.cocone d).app (op ⦋1⦌)
        ((altSliceOver (SSet.yonedaEquiv.symm d)).σ 0 (Y.app (op ⦋0⦌) (nerveEquiv.symm a)),
          SSet.yonedaEquiv (𝟙 Δ[1])) =
        X.app (op ⦋1⦌) (ComposableArrows.mk₁ (isTerminalStar.from a)) := by
      refine Eq.trans ?_ ((congrArg (fun φ ↦ φ.app (op ⦋1⦌)
        ((nerve Index.{u}).σ 0 (nerveEquiv.symm a), SSet.yonedaEquiv (𝟙 Δ[1]))) hY).trans ?_)
      · exact congrArg (fun z ↦ (altSliceOver.cocone d).app (op ⦋1⦌)
          (z, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))
            (NatTrans.naturality_apply Y (SimplexCategory.σ 0).op _).symm
      · exact congrArg (X.app (op ⦋1⦌)) ((component_eq_app_σ (nerveHomotopy toStar) _).symm.trans
          (component_nerveHomotopy toStar a))
    exact ⟨e ▸ h, hs.trans (altSliceOver.coneVertex_congr e _ _)⟩
  refine ⟨Y, ?_, ?_, ?_⟩
  · have h := congrArg (ι₀ ≫ ·) hY
    simp only [ι₀_comp_assoc, altSliceOver.ι₀_cocone] at h
    rw [h, ι₀_nerveHomotopy_assoc]
    rfl
  · obtain ⟨h, e⟩ := hv zero
    exact e.trans (altSliceOver.coneVertex_congr hf _ _)
  · obtain ⟨h, e⟩ := hv star
    refine e.trans (altSliceOver.coneVertex_congr ?_ _ _)
    rw [isTerminalStar.hom_ext (isTerminalStar.from star) (𝟙 _)]
    refine (congrArg (X.app (op ⦋1⦌)) (nerve.σ₀_mk₀_eq star).symm).trans ?_
    exact (NatTrans.naturality_apply X (SimplexCategory.σ 0).op _).trans (congrArg (D.σ 0) hd)

end Slice

section Edge

open SSet.Truncated.HomotopyCategory (homMk)

variable {D : SSet.{u}} [Quasicategory D] {a b a' b' : D _⦋0⦌}

/-- Edges isomorphic in the homotopy category are naturally equivalent. -/
theorem areNaturallyEquivalent_of_homMk (f : SSet.Edge a b) (g : SSet.Edge a' b')
    (P : hoObj a ≅ hoObj a') (R : hoObj b ≅ hoObj b')
    (h : homMk f.toTruncated ≫ R.hom = P.hom ≫ homMk g.toTruncated) :
    AreNaturallyEquivalent (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm g.edge) := by
  obtain ⟨p, hp⟩ := TwoCells.exists_homMk_eq P.hom
  obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq R.hom
  obtain ⟨z, h₀, hr', hp', h₁⟩ := exists_square_of_homMk_eq f r p g
    ((congrArg (_ ≫ ·) hr).trans (h.trans (congrArg (· ≫ _) hp.symm)))
  have hpi : IsInvertibleEdge p := (isInvertibleEdge_iff_isIso_class p).2 (hp ▸ P.isIso_hom)
  have hri : IsInvertibleEdge r := (isInvertibleEdge_iff_isIso_class r).2 (hr ▸ R.isIso_hom)
  have key : ∀ {x y : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋1⦌},
      (∀ i, stdSimplex.asOrderHom x.1 i = stdSimplex.asOrderHom y.1 i) →
        (∀ i, stdSimplex.asOrderHom x.2 i = stdSimplex.asOrderHom y.2 i) →
          z.app (op ⦋1⦌) x = z.app (op ⦋1⦌) y := fun hx hy ↦
    congrArg (z.app (op ⦋1⦌)) (Prod.ext (SSet.stdSimplex.ext _ _ hx) (SSet.stdSimplex.ext _ _ hy))
  refine ⟨z, ?_, ?_, fun k ↦ ?_⟩
  · refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, ← h₀]
    exact key (fun i ↦ by fin_cases i <;> rfl) fun i ↦ by fin_cases i <;> rfl
  · refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, ← h₁]
    exact key (fun i ↦ by fin_cases i <;> rfl) fun i ↦ by fin_cases i <;> rfl
  · obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    match j with
    | 0 => exact isInvertibleEdge_of_edge_eq (f := p) (hp'.symm.trans
        (key (fun i ↦ by fin_cases i <;> rfl) fun i ↦ by fin_cases i <;> rfl)) hpi
    | 1 => exact isInvertibleEdge_of_edge_eq (f := r) (hr'.symm.trans
        (key (fun i ↦ by fin_cases i <;> rfl) fun i ↦ by fin_cases i <;> rfl)) hri

end Edge

variable {D : SSet.{u}} [Quasicategory D] {c d : D _⦋0⦌} {f : SSet.Edge c d}
  {X : nerve Index.{u} ⟶ D}

/-- An augmented Čech nerve is a right Kan extension from the objects `[-1]` and `[0]`. -/
theorem IsAugmentedCechNerve.isRightKanExtension (h : IsAugmentedCechNerve f X) :
    IsRightKanExtension.{u, u} (terminal.from D) IsLow X := by
  obtain ⟨F, hF, hX⟩ := h
  have := quasicategory_altSliceOver d
  refine IsRightKanExtension.of_areNaturallyEquivalent.{u, u} ?_ hX
  refine (isRightKanExtension_comp_iff.{u, u} isTerminalStar (Or.inl rfl)
    (LiftsHomotopiesFromOne.altSliceOver_forget d).leftFibrations_op _ _).1 ?_
  rw [terminal.comp_from]
  exact isRightKanExtension_augmentedSimplicialPower hF

/-- An object has finite powers if it is the value at `[0]` of a right Kan extension from the
objects `[-1]` and `[0]` whose value at `[-1]` is final. -/
theorem AugmentedIndex.exists_powers {E : SSet.{u}} [Quasicategory E] {Y : nerve Index.{u} ⟶ E}
    (hY : IsRightKanExtension.{u, u} (terminal.from E) IsLow Y)
    (hs : IsStronglyFinal (Y.app (op ⦋0⦌) (nerveEquiv.symm star))) (n : ℕ) :
    ∃ (h : nerve (Discrete (ULift.{u} (Fin n))) ⊗ Δ[1] ⟶ E.op) (x : E.op _⦋0⦌),
      ι₀ ≫ h = SSet.const (opObjEquiv.symm (Y.app (op ⦋0⦌) (nerveEquiv.symm zero))) ∧
        IsColimitCocone h x := by
  match n with
  | 0 =>
    have : IsEmpty ((nerve (Discrete (ULift.{u} (Fin 0)))) _⦋0⦌) :=
      ⟨fun x ↦ (nerveEquiv x).as.down.elim0⟩
    exact ⟨SSet.const (opObjEquiv.symm (Y.app (op ⦋0⦌) (nerveEquiv.symm star))), _,
      hom_ext_of_isEmpty_vertex _ _, (isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).2
        ((isStronglyFinal_iff_isStronglyInitial_op _).1 hs)⟩
  | 1 =>
    have : Quasicategory E.op := SSet.JoyalHorn.quasicategory_op
    let x : E.op _⦋0⦌ := opObjEquiv.symm (Y.app (op ⦋0⦌) (nerveEquiv.symm zero))
    have h := (isColimitCocone_whiskerRight_iff FurtherTheory.AugmentedCechNerve.onePointIso
      (SSet.const x) x (comp_const _ _)).2 (isColimitCocone_const_stdSimplex_zero x)
    rw [comp_const] at h
    exact ⟨_, x, comp_const _ _, h⟩
  | n + 2 =>
    refine ⟨_, _, ?_, (isColimitOver_iff_isColimitCocone_vertexCone (n + 1) hs).1
      (hY (op (top (n + 1))) ?_)⟩
    · refine Eq.trans (by simp only [Category.assoc])
        ((congrArg (· ≫ dual (𝟭 _) Y) (ι₀_vertexCone (n + 1))).trans ?_)
      refine (const_comp _ (dual (𝟭 _) Y)).trans (congrArg SSet.const ?_)
      exact congrArg (fun z ↦ opObjEquiv.symm (Y.app (op ⦋0⦌) z)) (ComposableArrows.ext₀ rfl)
    · rintro (h | h)
      · exact nomatch h
      · have e : n + 1 = 0 := congrArg (fun a : Index.{u} ↦ match unop (ULift.down a) with
          | WithInitial.of m => m.len
          | WithInitial.star => 0) h
        exact absurd e (by omega)

/-- **Čech nerves are right Kan extensions.**  In an ∞-category `D` an augmented simplicial object
is an augmented Čech nerve of `f` exactly when it is a right Kan extension from the objects `[-1]`
and `[0]` whose augmentation is equivalent to `f`. -/
theorem isAugmentedCechNerve_iff_isRightKanExtension :
    IsAugmentedCechNerve f X ↔ IsRightKanExtension.{u, u} (terminal.from D) IsLow X ∧
      AreNaturallyEquivalent (SSet.yonedaEquiv.symm (augmentationOpEdge.map X).edge)
        (SSet.yonedaEquiv.symm f.edge) := by
  have haug : ∀ {g : SSet.Edge c d} {Z : nerve Index.{u} ⟶ D}, IsAugmentedCechNerve g Z →
      AreNaturallyEquivalent (lowEdge ≫ Z) (SSet.yonedaEquiv.symm g.edge) := fun {g Z} h ↦ by
    obtain ⟨P, R, hPR⟩ := h.exists_iso_augmentation
    rw [SSet.yonedaEquiv_symm_comp]
    exact areNaturallyEquivalent_of_homMk (augmentationOpEdge.map Z) g R P hPR
  refine ⟨fun h ↦ ⟨h.isRightKanExtension, by
    have := haug h
    rwa [SSet.yonedaEquiv_symm_comp] at this⟩, fun ⟨hX, hf⟩ ↦ ?_⟩
  replace hf : AreNaturallyEquivalent (lowEdge ≫ X) (SSet.yonedaEquiv.symm f.edge) := by
    rwa [SSet.yonedaEquiv_symm_comp]
  have := quasicategory_altSliceOver d
  obtain ⟨X', hX', e⟩ := hf.symm.exists_comp_eq
  obtain ⟨Y, rfl, hY₀, hY₁⟩ := exists_lift_altSliceOver hX'
  have hY : IsRightKanExtension.{u, u} (terminal.from _) IsLow Y := by
    have := (isRightKanExtension_comp_iff.{u, u} isTerminalStar (Or.inl rfl)
      (LiftsHomotopiesFromOne.altSliceOver_forget d).leftFibrations_op (terminal.from D) Y).2
        (hX.of_areNaturallyEquivalent e.symm)
    rwa [terminal.comp_from] at this
  obtain ⟨F, hF⟩ := FurtherTheory.AugmentedCechNerve.exists_isPowerFunctor_of_powers
    (altSliceOver.coneVertex d f.edge f.tgt_eq)
    (hY₀ ▸ exists_powers hY (hY₁ ▸ isStronglyFinal_coneVertex_id d _))
  have hN : IsAugmentedCechNerve f (augmentedSimplicialPower F ≫ altSliceOver.forget _) :=
    ⟨F, hF, areNaturallyEquivalent_refl _⟩
  exact ⟨F, hF, hN.isRightKanExtension.areNaturallyEquivalent hX lowEdge exists_lowEdge_app_eq
    ((haug hN).trans hf.symm)⟩

/-- **An augmented simplicial object is a Čech nerve of its augmentation exactly when it is a right
Kan extension** from the objects `[-1]` and `[0]`. -/
theorem isAugmentedCechNerve_augmentation_iff :
    IsAugmentedCechNerve (augmentationOpEdge.map X) X ↔
      IsRightKanExtension.{u, u} (terminal.from D) IsLow X :=
  isAugmentedCechNerve_iff_isRightKanExtension.trans
    (and_iff_left (areNaturallyEquivalent_refl _))

end InfinityCat
