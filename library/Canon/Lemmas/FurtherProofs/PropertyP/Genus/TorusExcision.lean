/-
Neighbourhoods of tori are cut out of twisted spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusPoint
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Excision
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TorusFrame

/-!
# Excision of tori

Neighbourhoods of disjoint tori with trivial normal bundles are copies of the product of a torus and
the plane.  If they are a part of a twisted space, then the rest of the space is a half.

## Main definitions

* `FurtherProofs.PropertyP.PuncturedPlane.whole`: the plane without zeros.
* `FurtherProofs.PropertyP.torusCoordinates`: coordinates of products of a torus and surfaces.
* `FurtherProofs.PropertyP.sheetCoordinates`: coordinates of the half `torusHalf (.whole k) n`.

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.exists_isComplement_torusHalf`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

/-- The plane without zeros. -/
@[simps toFun card]
def PuncturedPlane.whole (k : ℕ) : PuncturedPlane k where
  toFun := .const ℂ 1
  outerRoot := .const ℂ 1
  card := 0
  zero := Fin.elim0
  scale := Fin.elim0
  branch := Fin.elim0
  radius := 1 / 2
  contDiff_toFun := contDiff_const
  outerRoot_pow _ _ := one_pow k
  one_le_norm_outerRoot _ _ := norm_one.ge
  radius_pos := by norm_num
  radius_lt_one := by norm_num
  norm_scale l := l.elim0
  branch_eq l := l.elim0
  norm_le l := l.elim0
  apply_eq l := l.elim0
  exists_eq z h := by
    rw [ContinuousMap.const_apply, norm_one] at h
    norm_num at h
  eq_of_eq l := l.elim0

/-! ### Coordinates -/

section Atlas

variable {P : Type} [TopologicalSpace P] [ChartedSpace ℂ P] [IsManifold 𝓘(ℝ, ℂ) ∞ P] [T2Space P]
  [SigmaCompactSpace P] {v : Fin 2 → (p : P) → TangentSpace 𝓘(ℝ, ℂ) p}

/-- The points of a piece over a torus and planes. -/
def torusCoordinates {κ : Type*} (n : Fin 2 → ℤ) (hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ)
    (φ : κ → ℂ → P) (j : κ) (p : (Fin 2 → ℝ) × ℂ) : torusPiece n hv :=
  torusPiece.mk n hv (φ j p.2, WithLp.toLp 2 p.1)

/-- **Coordinates of the product** of a torus and planes. -/
theorem isTorusAtlas_torusCoordinates {κ : Type*} (n : Fin 2 → ℤ)
    (hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ) {φ : κ → ℂ → P}
    (hφ : ∀ j, IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (φ j)) (hφ' : ∀ p, ∃ j z, φ j z = p)
    (hφi : ∀ j j' z z', φ j z = φ j' z' → j = j' ∧ z = z') :
    IsTorusAtlas (torusCoordinates n hv φ) where
  isLocalDiffeomorph j p := by
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞
        (fun p : (Fin 2 → ℝ) × ℂ => (φ j p.2, WithLp.toLp 2 p.1)) p :=
      ((Diffeomorph.prodComm 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℂ) (Fin 2 → ℝ) ℂ ∞).isLocalDiffeomorph p).comp
        (𝓘(ℝ, ℂ).prod (𝓡 2)) (P × EuclideanSpace ℝ (Fin 2)) ((hφ j p.2).prodMap
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toDiffeomorph.isLocalDiffeomorph p.1))
    have h2 := h1.comp (𝓡 4) _ (torusPiece.isLocalDiffeomorph_mk n hv _)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
  exists_eq x := by
    obtain ⟨p, hp⟩ := torusPiece.exists_mk_eq n hv x
    obtain ⟨j, z, hz⟩ := hφ' p.1
    exact ⟨j, (p.2, z), (congrArg (torusPiece.mk n hv) (Prod.ext hz rfl :
      (φ j z, p.2) = p)).trans hp⟩
  smul_eq_iff j j' p p' := by
    have h1 : (∃ g : Fin 2 → ℤˣ, g • torusCoordinates n hv φ j p = torusCoordinates n hv φ j' p') ↔
        torusBase n hv (torusCoordinates n hv φ j p) =
          torusBase n hv (torusCoordinates n hv φ j' p') := RootData.base_eq_iff.symm
    rw [h1, torusCoordinates, torusCoordinates, torusPiece.base_mk, torusPiece.base_mk,
      Prod.ext_iff, Manifold.FlatTorus.proj_eq_proj_iff]
    refine ⟨fun ⟨h2, h3⟩ => ?_, fun ⟨h2, m, hm⟩ => ?_⟩
    · obtain ⟨rfl, h4⟩ := hφi _ _ _ _ h2
      choose m hm using h3
      exact ⟨rfl, m, Prod.ext (funext fun i => eq_add_of_sub_eq' (hm i)) (by simpa using h4.symm)⟩
    · subst h2 hm
      exact ⟨by simp, fun i => ⟨m i, by simp⟩⟩

end Atlas

/-! ### The excision -/

variable {k : ℕ} [NeZero k]

/-- The sheets of the covering of the whole plane. -/
def sheetPoint (ζ : rootsOfUnity k ℂ) (z : ℂ) : RootSpace k (PuncturedPlane.whole k).toFun :=
  RootSpace.mk z (ζ : ℂˣ) (Units.ne_zero _) ((mem_rootsOfUnity' k _).1 ζ.2).symm

theorem isLocalDiffeomorph_sheetPoint (ζ : rootsOfUnity k ℂ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (sheetPoint ζ) := fun z => by
  have h : Continuous (sheetPoint ζ) := RootSpace.continuous_iff.2 ⟨continuous_id, continuous_const⟩
  exact IsLocalDiffeomorphAt.of_comp_left (q := RootSpace.proj) h.continuousAt
    (RootSpace.isLocalDiffeomorph_proj _ _ _)
    ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph z)

/-- The coordinates of the product of a torus and copies of the plane. -/
abbrev sheetCoordinates (n : Fin 2 → ℤ) (ζ : rootsOfUnity k ℂ) (p : (Fin 2 → ℝ) × ℂ) :
    (torusHalf (.whole k) n).toPiece :=
  torusCoordinates n (PuncturedPlane.whole k).isLocalFrameOn_frame sheetPoint ζ p

theorem isTorusAtlas_sheetCoordinates (n : Fin 2 → ℤ) :
    IsTorusAtlas (sheetCoordinates (k := k) n) :=
  isTorusAtlas_torusCoordinates n _ isLocalDiffeomorph_sheetPoint (fun p =>
    ⟨⟨Units.mk0 p.root p.root_ne_zero, (mem_rootsOfUnity' k _).2 p.root_pow⟩, p.proj,
      RootSpace.ext rfl rfl⟩)
    fun _ _ _ _ h => ⟨Subtype.ext (Units.ext (congrArg RootSpace.root h)),
      congrArg RootSpace.proj h⟩

/-- The neck of the product of a torus and planes in coordinates. -/
theorem neck_torusHalf_whole (n : Fin 2 → ℤ) (ξ : rootsOfUnity k ℂ) {t : ℝ} (ht : 0 < t)
    (x : Fin 3 → ℝ) : (torusHalf (.whole k) n).neck (t, slicePoint ξ x) =
      sheetCoordinates n ξ (fun i => 2 * x i.castSucc, PuncturedPlane.outerPoint ⟨t, x 2⟩) := by
  refine (torusHalf_neck _ n ξ ht x).trans (congrArg (torusPiece.mk n _) (Prod.ext ?_ ?_) :
    torusPiece.mk n _ ((PuncturedPlane.outerEnd _ ξ).toFun (endPlane (t, x)), endTorus (t, x)) = _)
  · refine RootSpace.ext (PuncturedPlane.proj_outerEnd _ ht ξ) ?_
    exact (PuncturedPlane.root_outerEnd _ ht ξ).trans (mul_one _)
  · exact PiLp.ext fun i => endTorus_apply _ _

/-- The time of the neck of the product of a torus and a plane with holes. -/
theorem neckTime_torusHalf (Z : PuncturedPlane k) (n : Fin 2 → ℤ) (x : (torusHalf Z n).toPiece) :
    (torusHalf Z n).neckTime x =
      PuncturedPlane.outerTime (torusBase n Z.isLocalFrameOn_frame x).1.proj := rfl

theorem neckTime_sheetCoordinates (n : Fin 2 → ℤ) (ξ : rootsOfUnity k ℂ) (p : (Fin 2 → ℝ) × ℂ) :
    (torusHalf (.whole k) n).neckTime (sheetCoordinates n ξ p) = PuncturedPlane.outerTime p.2 := by
  rw [neckTime_torusHalf, sheetCoordinates, torusCoordinates, torusPiece.base_mk]
  rfl

/-- **Excision of tori.**  If neighbourhoods of tori are a part of a twisted space, the rest is a
half. -/
theorem TwistedSpace.exists_isComplement_torusHalf (X : TwistedSpace) {n : Fin 2 → ℤ}
    {φ : (torusHalf (.whole k) n).toPiece → X.toPiece} (hφ : Piece.IsPart φ)
    (hc : Piece.CarriesField φ (fun _ => unitI) X.complexField) :
    ∃ (L : TwistedHalf (slicesFrame k) (slicesTurn n) fun _ => unitI) (l : L.toPiece → X.toPiece),
      L.IsComplement l φ := by
  obtain ⟨U, hU, hc⟩ := hc
  have h := isTorusAtlas_sheetCoordinates (k := k) n
  obtain ⟨H, hH⟩ := h.exists_isUnitHomotopy U.contMDiff_left U.norm_left U.left_smul
  obtain ⟨K, hK⟩ := h.exists_isUnitHomotopy U.contMDiff_right U.norm_right U.right_smul
  exact X.exists_isComplement _ rfl hφ hU hH hK hc

end FurtherProofs.PropertyP
