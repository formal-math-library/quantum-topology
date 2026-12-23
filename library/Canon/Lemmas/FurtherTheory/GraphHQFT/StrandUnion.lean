/-
A cylinder with an arc and the empty manifold.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Closed
import Canon.Lemmas.FurtherTheory.GraphHQFT.BeadedComposite
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmptyColoured
import Canon.Lemmas.FurtherTheory.GraphHQFT.UnionWithEmpty

/-!
# A cylinder with an arc and the empty manifold

## Main results

* `FurtherTheory.GraphHQFT.nonempty_union_strand_iff`: the disjoint union of a cylinder with an arc
  and the empty manifold is this cylinder, with the same isomorphism of the surface onto its end.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {M : HQFT.XManifold.{0} PUnit.{1} PUnit.unit 2} {i : ℝ × ℝ → M.M}
  (hi : IsThick M.cylinderCobordism.toCobordism univ (upright M i))
  (h : ∀ e, upright M i (1 / 2, level e, 0) ∉ boundaryPoints M.cylinderCobordism.toCobordism)
  {A : Type} [CommGroup A] (a : A) (f : C(M.M, PUnit.{1}))
  (hf : ∀ m ∈ M.basepoints, f m = PUnit.unit)

/-- The cylinder with an arc is a part of itself. -/
def strandPart : (strandLine pointEquiv a hi h f hf).Part (strandLine pointEquiv a hi h f hf)
    ⟨_, rfl⟩ id where
  isClosedEmbedding := .id
  contMDiff := contMDiff_id
  isPreserving := ManifoldOrientation.isPreserving_id _
  keepsBoundary := .of_mapsTo (mapsTo_id _) fun _ => .rfl
  mapsTo_points := mapsTo_id _
  map := ⟨_, rfl⟩
  arc := id
  coupon := id
  isPart := GGraph.isPart_id _
  colourIso _ _ _ _ _ _ _ := PointedSkel.scalarIso rfl 1
  colourIso_detour := by
    intros
    ext
    exact PointedSkel.hom_ext (show (1 : ℚ) = 1 * (1 * 1) by norm_num)
  colourIso_detour' := by
    intros
    ext
    exact PointedSkel.hom_ext (show (1 : ℚ) = 1 * (1 * 1) by norm_num)
  hom_eq := fun {_ _ c} => c.elim0

/-- The cylinder with an arc is the union of itself and the empty manifold. -/
def strandUnion (s : ℚˣ) : ColouredCobordism.DisjointUnion
    (.ofIsEmpty (pin hi h pointEquiv a f hf) (.empty _ _))
    (.ofIsEmpty (pin hi h pointEquiv a f hf) (.empty _ _)) (strand hi h pointEquiv a f hf s)
    (emptyColoured _ _) (strand hi h pointEquiv a f hf s) :=
  let P := strand hi h pointEquiv a f hf s
  let E := emptyColoured (lines (1 : A →* PUnit.{1})) pointEquiv
  have hE : IsEmpty E.bare.W := ⟨fun w : Icc (0 : ℝ) 1 × PEmpty => isEmptyElim w.2⟩
  have hE' : IsEmpty E.space.W := hE
  have h₀ : IsEmpty E.bare.xBase₀.M := ⟨fun m => isEmptyElim (E.bare.incl₀ m)⟩
  have h₁ : IsEmpty E.bare.xBase₁.M := ⟨fun m => isEmptyElim (E.bare.incl₁ m)⟩
  { i := id
    j := isEmptyElim
    isLocalDiffeomorph_i := (Diffeomorph.refl (𝓡∂ (2 + 1)) P.space.W ∞).isLocalDiffeomorph
    isLocalDiffeomorph_j := fun w => isEmptyElim w
    injective_i := Function.injective_id
    injective_j := fun w => isEmptyElim w
    isPreserving_i := P.space.orientation.isPreserving_id
    isPreserving_j := fun w => isEmptyElim w
    isCompl_range := by
      rw [range_id, range_eq_empty]
      exact isCompl_top_bot
    charMap_i := fun _ => rfl
    charMap_j := fun _ => rfl
    base₀ := (XManifold.DisjointUnion.ofIsEmpty E.bare.xBase₀ P.bare.xBase₀).symm
    base₁ := (XManifold.DisjointUnion.ofIsEmpty E.bare.xBase₁ P.bare.xBase₁).symm
    incl₀_i := fun _ => rfl
    incl₀_j := fun m => isEmptyElim (E.bare.incl₀ m)
    incl₁_i := fun _ => rfl
    incl₁_j := fun m => isEmptyElim (E.bare.incl₁ m)
    unionMap := ⟨_, rfl⟩
    part₀ := strandPart hi h a f hf
    part₁ := .ofIsEmpty _ _ _ _
    bijective_arc := by
      refine ⟨?_, fun r => ⟨.inl (0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩⟩
      rintro (r | r) (r' | r') _
      · exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) r r')
      all_goals first | exact r.elim0 | exact r'.elim0
    bijective_coupon := ⟨fun c => (c.elim (fun c => c.elim0) fun c => c.elim0 :), fun c => c.elim0⟩
    points_eq := ext fun _ => ⟨fun hw => hw.elim, fun hw =>
      hw.elim (fun ⟨_, hw, _⟩ => hw.elim) fun ⟨_, hw, _⟩ => hw.elim⟩
    source_i := ⟨fun _ => rfl, by
      rintro _ _ _ _ _ _ _ _ _ g ⟨_, _, hg⟩
      ext
      have hg := mul_hom_eq_one hg
      replace hg : (1 : ℚ) * g.hom.1 = 1 := hg
      refine PointedSkel.hom_ext (show (eqToHom (rfl : (⟨a⟩ : PointedSkel ℚ A) = ⟨a⟩)).1 * (s : ℚ) =
        s * g.hom.1 from ?_)
      rw [PointedSkel.eqToHom_val, one_mul, ← one_mul g.hom.1, hg, mul_one]⟩
    source_j := ⟨fun m => isEmptyElim m, fun {m} => isEmptyElim m.1.1⟩
    target_i := ⟨fun _ => rfl, by
      rintro _ _ _ _ _ _ _ _ _ g ⟨_, _, hg⟩
      ext
      have hg := mul_hom_eq_one hg
      replace hg : (1 : ℚ) * g.hom.1 = 1 := hg
      refine PointedSkel.hom_ext (show (eqToHom (rfl : (⟨a⟩ : PointedSkel ℚ A) = ⟨a⟩)).1 * (1 : ℚ) =
        1 * g.hom.1 from ?_)
      rw [PointedSkel.eqToHom_val, one_mul, hg]⟩
    target_j := ⟨fun m => isEmptyElim m, fun {m} => isEmptyElim m.1.1⟩ }

theorem nonempty_union_strand_iff {s u : ℚˣ} :
    Nonempty (ColouredCobordism.DisjointUnion
      (.ofIsEmpty (pin hi h pointEquiv a f hf) (.empty _ _))
      (.ofIsEmpty (pin hi h pointEquiv a f hf) (.empty _ _)) (strand hi h pointEquiv a f hf s)
      (emptyColoured _ _) (strand hi h pointEquiv a f hf u)) ↔ s = u := by
  constructor
  · rintro ⟨D⟩
    let P := strand hi h pointEquiv a f hf s
    let Q := strand hi h pointEquiv a f hf u
    let b : (pin hi h pointEquiv a f hf).marks := ⟨i (1 / 2, 0), rfl⟩
    have a₀ : (0 : Fin 1) = D.part₀.arc (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨m, ⟨γ⟩⟩ := (pin hi h pointEquiv a f hf).exists_track b
    have he := PointedSkel.eqToHom_val (k := ℚ) (rfl : (⟨a⟩ : PointedSkel ℚ A) = ⟨a⟩)
    have hu := lines_unitIso_inv_val (1 : A →* PUnit.{1}) ⟨a⟩
    obtain ⟨-, h₀⟩ := D.source_i
    obtain ⟨-, h₁⟩ := D.target_i
    have e₀ := h₀ γ _ (P.source.mapsTrack_iff.2 rfl) _ (Q.source.mapsTrack_iff.2 rfl)
      (D.part₀.colourIso _ _ a₀ 1 (differsBy_point _ _ _) ≪≫
        (lines (1 : A →* PUnit.{1})).action.unitIso.app _).symm ⟨a₀, differsBy_point _ _ _, rfl⟩
    have e₁ := h₁ γ _ (P.target.mapsTrack_iff.2 rfl) _ (Q.target.mapsTrack_iff.2 rfl)
      (D.part₀.colourIso _ _ a₀ 1 (differsBy_point _ _ _) ≪≫
        (lines (1 : A →* PUnit.{1})).action.unitIso.app _).symm ⟨a₀, differsBy_point _ _ _, rfl⟩
    let x₀ := D.part₀.colourIso (Q.source.track ((ColouredSurface.IsoOnto.refl
      (pin hi h pointEquiv a f hf) rfl).track γ)) (P.source.track γ) a₀ 1 (differsBy_point _ _ _)
    let x₁ := D.part₀.colourIso (Q.target.track ((ColouredSurface.IsoOnto.refl
      (pin hi h pointEquiv a f hf) rfl).track γ)) (P.target.track γ) a₀ 1 (differsBy_point _ _ _)
    have e₀' : (eqToHom (rfl : (⟨a⟩ : PointedSkel ℚ A) = ⟨a⟩)).1 * (u : ℚ) = s *
        (((lines (1 : A →* PUnit.{1})).action.unitIso.inv.app ⟨a⟩).1 * x₀.inv.1) :=
      congrArg (fun e => e.hom.1) e₀
    have e₁' : (eqToHom (rfl : (⟨a⟩ : PointedSkel ℚ A) = ⟨a⟩)).1 * (1 : ℚ) = 1 *
        (((lines (1 : A →* PUnit.{1})).action.unitIso.inv.app ⟨a⟩).1 * x₁.inv.1) :=
      congrArg (fun e => e.hom.1) e₁
    have h₂ : x₀.hom.1 = x₁.hom.1 := val_colourIso_eq (fun _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ => rfl) D.part₀ _ _ _ _ a₀
    have h₃ : x₀.hom.1 * x₀.inv.1 = 1 := congrArg Subtype.val x₀.hom_inv_id
    have h₄ : x₁.hom.1 * x₁.inv.1 = 1 := congrArg Subtype.val x₁.hom_inv_id
    rw [he, hu, one_mul, one_mul] at e₀' e₁'
    rw [one_mul] at e₁'
    rw [← e₁', mul_one] at h₄
    rw [h₂, h₄, one_mul] at h₃
    rw [h₃, mul_one] at e₀'
    exact Units.ext e₀'.symm
  · rintro rfl
    exact ⟨strandUnion hi h a f hf s⟩

end FurtherTheory.GraphHQFT

end
