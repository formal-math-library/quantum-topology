/-
Functors to sectors changed by signs.
-/
import Canon.Lemmas.ConformalNet.LineTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityValues
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TrivialOperations

/-!
# Functors to sectors changed by signs

A functor to sectors stays a functor if its values are multiplied by signs attached to the two ends
of a morphism, and the defects at the boundary do not see the signs. So a functor to sectors whose
operators are prescribed up to a phase is not determined: Hilbert spaces are sectors over the trivial
net, and those of different dimension may have different signs.

## Main definitions

* `FurtherNotions.ConformalNets.signed`: the functor with signs.
* `FurtherNotions.ConformalNets.spaceObj`, `FurtherNotions.ConformalNets.spaceHom`: Hilbert spaces and their
  bounded maps as sectors and morphisms.

## Main results

* `FurtherNotions.ConformalNets.exists_signed_ne`: signs change a functor.
-/

open CategoryTheory ConformalNet FieldTheoryResults.ConformalNets VonNeumannAlgebra.ScalarBimodule
open FieldTheoryResults.ConformalNets.TrivialOperations (smulHom)

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- A multiple followed by an identification of objects is the multiple of the composite. -/
theorem smulHom_comp_eqToHom {H K L H' : SectorObj} {c : ℂ} {f : H ⟶ K} {hK : K = L} {hH : H = H'}
    {f' : H' ⟶ L} (h : f ≫ eqToHom hK = eqToHom hH ≫ f') :
    smulHom c f ≫ eqToHom hK = eqToHom hH ≫ smulHom c f' := by
  subst hK hH
  obtain rfl : f = f' := by simpa using h
  simp

section Signed

variable {J : Type*} [Category J] (F : J ⥤ SectorObj) (s : J → ℂ) (hs : ∀ x, s x * s x = 1)

/-- The functor `F` with its value on `x ⟶ y` multiplied by the signs of `x` and `y`. -/
def signed : J ⥤ SectorObj where
  obj := F.obj
  map {x y} p := smulHom (s x * s y) (F.map p)
  map_id x := by
    rw [hs, F.map_id]
    exact SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (one_smul ℂ _)
  map_comp {x y z} p q := by
    rw [F.map_comp]
    refine SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) ?_
    show (s x * s z) • (SectorHom.toCLM (F.map q) ∘L SectorHom.toCLM (F.map p)) =
      ((s y * s z) • SectorHom.toCLM (F.map q)) ∘L ((s x * s y) • SectorHom.toCLM (F.map p))
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
    congr 1
    linear_combination (-(s x * s z)) * hs y

/-- **Signs change a functor** whose value on one of two different objects is not zero, if that is a
retract of the other. -/
theorem exists_signed_ne {x y : J} (p : x ⟶ y) (q : y ⟶ x) (h : p ≫ q = 𝟙 x) (hxy : y ≠ x)
    [Nontrivial (F.obj x).sector.sector.space] : ∃ s hs, signed F s hs ≠ F := by
  classical
  let t : J → ℂ := fun z => if z = x then -1 else 1
  have ht : ∀ z, t z * t z = 1 := fun z => by by_cases hz : z = x <;> simp [t, hz]
  refine ⟨t, ht, fun e => ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : (F.obj x).sector.sector.space)
  have h₁ : smulHom (t x * t y) (F.map p) = F.map p :=
    (Functor.congr_hom e p).trans ((Category.id_comp _).trans (Category.comp_id _))
  have h₂ : -SectorHom.toCLM (F.map p) v = SectorHom.toCLM (F.map p) v := by
    have h₃ := congrArg (fun f => SectorHom.toCLM f v) h₁
    rw [show t x * t y = -1 by simp [t, hxy]] at h₃
    exact (neg_one_smul ℂ _).symm.trans h₃
  have h₀ : SectorHom.toCLM (F.map p) v = 0 := eq_zero_of_eq_neg h₂.symm
  have h₄ : SectorHom.toCLM (F.map q) (SectorHom.toCLM (F.map p) v) = v :=
    congrArg (fun f => SectorHom.toCLM f v)
      ((F.map_comp p q).symm.trans ((congrArg F.map h).trans (F.map_id x)))
  rw [h₀, map_zero] at h₄
  exact hv h₄.symm

end Signed

section Spaces

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A finite-dimensional Hilbert space as a sector of the identity defect of the trivial net. -/
def spaceSector :
    DefectSector (Defect.identity FiniteNet.trivial) (Defect.identity FiniteNet.trivial) where
  sector :=
    { space := E
      white := fun _ _ => act E
      black := fun _ _ => act E
      upper := fun _ _ => act E
      lower := fun _ _ => act E
      white_normal := fun _ _ => isNormalMap_act E
      black_normal := fun _ _ => isNormalMap_act E
      upper_normal := fun _ _ => isNormalMap_act E
      lower_normal := fun _ _ => isNormalMap_act E
      white_incl := fun _ _ _ _ _ => rfl
      black_incl := fun _ _ _ _ _ => rfl
      upper_incl := fun _ _ _ _ _ => rfl
      lower_incl := fun _ _ _ _ _ => rfl
      upper_white := fun _ _ _ _ => rfl
      upper_black := fun _ _ _ _ => rfl
      lower_white := fun _ _ _ _ => rfl
      lower_black := fun _ _ _ _ => rfl
      white_white_comm := fun _ _ _ x _ => LineTensor.act_comm_all x _
      black_black_comm := fun _ _ _ x _ => LineTensor.act_comm_all x _
      white_black_comm := fun _ _ x _ => LineTensor.act_comm_all x _
      white_upper_comm := fun _ _ _ x _ => LineTensor.act_comm_all x _
      black_upper_comm := fun _ _ _ x _ => LineTensor.act_comm_all x _
      white_lower_comm := fun _ _ _ x _ => LineTensor.act_comm_all x _
      black_lower_comm := fun _ _ _ x _ => LineTensor.act_comm_all x _
      upper_lower_comm := fun _ _ _ _ x _ => LineTensor.act_comm_all x _ }
  separable := inferInstanceAs (TopologicalSpace.SeparableSpace E)

/-- The same as an object. -/
abbrev spaceObj : SectorObj := ⟨_, _, _, _, spaceSector E⟩

variable {E} {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
  [FiniteDimensional ℂ E']

/-- A linear map as a morphism of sectors. -/
def spaceHom (T : E →L[ℂ] E') : spaceObj E ⟶ spaceObj E' where
  src := NetIso.id _
  tgt := NetIso.id _
  upper := DefectIsoOver.id _
  lower := DefectIsoOver.id _
  toCLM := T
  comm_white _ _ x := by
    ext v
    exact map_smul T _ v
  comm_black _ _ x := by
    ext v
    exact map_smul T _ v
  comm_upper _ _ x := by
    ext v
    exact map_smul T _ v
  comm_lower _ _ x := by
    ext v
    exact map_smul T _ v

/-- The line in the plane. -/
def lineToPlane : spaceObj ℂ ⟶ spaceObj (EuclideanSpace ℂ (Fin 2)) :=
  spaceHom (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single 0 1))

/-- The projection of the plane to the line. -/
def planeToLine : spaceObj (EuclideanSpace ℂ (Fin 2)) ⟶ spaceObj ℂ :=
  spaceHom (EuclideanSpace.proj 0)

/-- The line is a retract of the plane. -/
theorem lineToPlane_comp_planeToLine : lineToPlane ≫ planeToLine = 𝟙 (spaceObj ℂ) := by
  refine SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (ContinuousLinearMap.ext_ring ?_)
  show (EuclideanSpace.proj 0 : (EuclideanSpace ℂ (Fin 2)) →L[ℂ] ℂ)
    ((1 : ℂ) • (EuclideanSpace.single 0 1 : (EuclideanSpace ℂ (Fin 2)))) = 1
  simp

/-- The plane is not the line. -/
theorem plane_ne_line : spaceObj (EuclideanSpace ℂ (Fin 2)) ≠ spaceObj ℂ := fun e => by
  have h : (2 : ℕ) = 1 := (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := 2)).symm.trans
    ((congrArg (fun z : SectorObj => Module.finrank ℂ z.sector.sector.space) e).trans
      (Module.finrank_self ℂ))
  omega

end Spaces

end FurtherNotions.ConformalNets

end
