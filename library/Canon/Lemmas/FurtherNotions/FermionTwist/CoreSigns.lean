import Canon.Lemmas.FurtherNotions.FermionTwist.ChartSigns
import Canon.Lemmas.FurtherNotions.FermionTwist.Signs
import Canon.Lemmas.Supergeometry.GermMaps
import Canon.Supergeometry.EuclideanLine.Bordism

/-!
# The spin structure of a bordism

The signs by which the odd coordinates of the charts of a family of super Euclidean lines differ
describe a double covering of its space, the spin structure.

## Main definitions

* `FurtherNotions.signs Y A`: the signs on a set of points of the family `Y`.
* `FurtherNotions.germSign φ`: the signs by which the germ of an isometry multiplies the odd coordinate.
-/

open TopologicalSpace Set Filter Topology Supermanifold
open SuperCommAlgebra (LinePoint LineIsometry)

noncomputable section

namespace FurtherNotions

variable {S S' S'' : Supermanifold.{0}} {f : Supermanifold.Hom S' S}
  {g : Supermanifold.Hom S'' S'}

theorem units_swap {a b c d : ℤˣ} (h : a * b = c * d) : b * d = a * c := by
  revert a b c d
  decide

/-- A chart around a point. -/
def nearChart (Y : LineFamily S) (y : Y.total.space) : LineChart Y.total :=
  (Y.exists_chart y).choose

theorem nearChart_mem (Y : LineFamily S) (y : Y.total.space) : nearChart Y y ∈ Y.atlas :=
  (Y.exists_chart y).choose_spec.1

theorem mem_nearChart (Y : LineFamily S) (y : Y.total.space) : y ∈ (nearChart Y y).domain :=
  (Y.exists_chart y).choose_spec.2

open Classical in
/-- The sign between the charts around two points, at the second one. -/
def chartSign (Y : LineFamily S) (x y : Y.total.space) : ℤˣ :=
  if HasSign Y.proj (nearChart Y x) (nearChart Y y) y 1 then 1 else -1

theorem hasSign_chartSign {Y : LineFamily S} {x y : Y.total.space}
    (h : y ∈ (nearChart Y x).domain) :
    HasSign Y.proj (nearChart Y x) (nearChart Y y) y (chartSign Y x y) := by
  obtain ⟨ε, hε⟩ := exists_hasSign (Y.isometricAt _ (nearChart_mem Y x) _ (nearChart_mem Y y) _ h
    (mem_nearChart Y y))
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rwa [chartSign, if_pos hε]
  · rwa [chartSign, if_neg fun h => absurd (h.unique (Y.isOpenEmbedding _ (nearChart_mem Y x)) hε)
      (by decide)]

/-- The signs on a set of points of a family. -/
def signs (Y : LineFamily S) (A : Set Y.total.space) : SignSystem A where
  sign x y := chartSign Y x y
  sign_self x := (hasSign_chartSign (mem_nearChart Y x)).unique
    (Y.isOpenEmbedding _ (nearChart_mem Y x)) (hasSign_self _ (mem_nearChart Y x))
  sign_mul x := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((nearChart Y x).domain.2.mem_nhds (mem_nearChart Y x))] with y hy
    have hy' : y.1 ∈ (nearChart Y x).domain := hy
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((nearChart Y x).domain.2.mem_nhds hy'), continuous_subtype_val.continuousAt.preimage_mem_nhds
        ((nearChart Y y).domain.2.mem_nhds (mem_nearChart Y y)),
      continuous_subtype_val.continuousAt.eventually (hasSign_chartSign hy').eventually]
      with z hz hz' h
    exact (hasSign_chartSign hz).unique (Y.isOpenEmbedding _ (nearChart_mem Y x))
      (h.mul (hasSign_chartSign hz'))

variable {Y'' : LineFamily S''} {Y' : LineFamily S'} {Y : LineFamily S} {A'' : Set Y''.total.space}
  {A' : Set Y'.total.space} {A : Set Y.total.space}

open Classical in
/-- The sign by which the germ of an isometry multiplies the odd coordinate near a point. -/
def germSign (φ : Germ A' A) (x : A') : ℤˣ :=
  if ∃ κ, φ = Quot.mk _ κ ∧ HasSign (Y'.proj.comp (Y'.total.incl κ.1.domain))
    ((nearChart Y' x).pullback (Y'.total.incl κ.1.domain))
    ((nearChart Y (φ.toFun x)).pullback κ.1.map) ⟨x.1, κ.2.1 x.2⟩ 1 then 1 else -1

/-- The sign of a germ between charts, read in a representative. -/
theorem hasSign_germSign {κ : {κ : LocalHom Y'.total Y.total // A' ⊆ κ.domain ∧ κ.image A' ⊆ A}}
    (hκ : LineFamily.IsIsometry f Y' Y κ.1) (x : A') :
    HasSign (Y'.proj.comp (Y'.total.incl κ.1.domain))
      ((nearChart Y' x).pullback (Y'.total.incl κ.1.domain))
      ((nearChart Y (κ.1.map ⟨x.1, κ.2.1 x.2⟩)).pullback κ.1.map) ⟨x.1, κ.2.1 x.2⟩
      (germSign (Quot.mk _ κ : Germ A' A) x) := by
  obtain ⟨ε, hε⟩ := exists_hasSign (hκ.2 _ (nearChart_mem Y' x) _ (nearChart_mem Y _)
    ⟨x.1, κ.2.1 x.2⟩ (mem_nearChart Y' x) (mem_nearChart Y _))
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have h : germSign (Quot.mk _ κ : Germ A' A) x = 1 := if_pos ⟨κ, rfl, hε⟩
    rwa [h]
  · have h : germSign (Quot.mk _ κ : Germ A' A) x = -1 := if_neg ?_
    · rwa [h]
    rintro ⟨κ', e, h'⟩
    obtain ⟨U, h₁, h₂, hU, e⟩ := Germ.mk_eq_mk_iff.1 e
    have e₁ := hε.pullback (p' := Y'.proj.comp (Y'.total.incl U)) (f := .id S')
      (φ := Y'.total.inclusion h₁) (x := ⟨x.1, hU x.2⟩)
        (congrArg Y'.proj.comp (incl_comp_inclusion h₁))
    have e₂ := h'.pullback (p' := Y'.proj.comp (Y'.total.incl U)) (f := .id S')
      (φ := Y'.total.inclusion h₂) (x := ⟨x.1, hU x.2⟩)
        (congrArg Y'.proj.comp (incl_comp_inclusion h₂))
    have k {D : Opens Y'.total.space} (h : U ≤ D) (c : LineChart Y'.total) :
        (c.pullback (Y'.total.incl D)).pullback (Y'.total.inclusion h) =
          c.pullback (Y'.total.incl U) := congrArg c.pullback (incl_comp_inclusion h)
    have k' (c : LineChart Y.total) : (c.pullback κ.1.map).pullback (Y'.total.inclusion h₁) =
        (c.pullback κ'.1.map).pullback (Y'.total.inclusion h₂) := congrArg c.pullback e
    rw [k, k'] at e₁
    rw [k] at e₂
    exact absurd (e₁.unique ((Y'.isOpenEmbedding _ (nearChart_mem Y' x)).sub U) e₂) (by decide)

theorem isMap_germSign {φ : Germ A' A} (hφ : LineFamily.IsIsometricGerm f Y' Y φ) :
    (signs Y' A').IsMap (signs Y A) φ.toFun (germSign φ) := by
  obtain ⟨κ, rfl, hκ⟩ := hφ
  refine ⟨Germ.continuous_toFun _, fun x => ?_⟩
  have hj : Continuous fun x : A' => (⟨x.1, κ.2.1 x.2⟩ : κ.1.domain) :=
    continuous_subtype_val.subtype_mk _
  have hκj : ContinuousAt (fun x : A' => κ.1.map ⟨x.1, κ.2.1 x.2⟩) x :=
    (κ.1.map.toContinuousMap.continuous.comp hj).continuousAt
  filter_upwards [hj.continuousAt.eventually (hasSign_germSign hκ x).eventually,
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((nearChart Y' x).domain.2.mem_nhds (mem_nearChart Y' x)),
    hκj.preimage_mem_nhds ((nearChart Y _).domain.2.mem_nhds (mem_nearChart Y _))] with y h₁ h₂ h₃
  have e₂ := (hasSign_chartSign h₂).pullback (p' := Y'.proj.comp (Y'.total.incl κ.1.domain))
    (f := .id S') (φ := Y'.total.incl κ.1.domain) (x := ⟨y.1, κ.2.1 y.2⟩) rfl
  have e₃ := (hasSign_chartSign h₃).pullback hκ.1 (x := ⟨y.1, κ.2.1 y.2⟩)
  have e := (e₂.mul (hasSign_germSign hκ y)).unique
    ((Y'.isOpenEmbedding _ (nearChart_mem Y' x)).sub _) (h₁.mul e₃)
  exact units_swap e

theorem germSign_comp {φ : Germ A' A} {ψ : Germ A'' A'} (hφ : LineFamily.IsIsometricGerm f Y' Y φ)
    (hψ : LineFamily.IsIsometricGerm g Y'' Y' ψ) (x : A'') :
    germSign (φ.comp ψ) x = germSign ψ x * germSign φ (ψ.toFun x) := by
  obtain ⟨κ, rfl, hκ⟩ := hφ
  obtain ⟨l, rfl, hl⟩ := hψ
  have hd : (κ.1.comp l.1).domain ≤ l.1.domain := fun x hx => (LocalHom.mem_domain_comp.1 hx).1
  let j := Y''.total.inclusion hd
  have hj : ∀ x, l.1.map.comp j x ∈ κ.1.domain := fun x => (LocalHom.mem_domain_comp.1 x.2).2
  let k := (l.1.map.comp j).lift hj
  have hjk : (Y'.total.incl κ.1.domain).comp k = l.1.map.comp j := incl_comp_lift _ _
  have hi : (Y''.total.incl l.1.domain).comp j = Y''.total.incl (κ.1.comp l.1).domain :=
    incl_comp_inclusion hd
  have hk : (Y'.proj.comp (Y'.total.incl κ.1.domain)).comp k =
      g.comp (Y''.proj.comp (Y''.total.incl (κ.1.comp l.1).domain)) := by
    rw [Hom.comp_assoc, hjk, ← Hom.comp_assoc, hl.1, Hom.comp_assoc, Hom.comp_assoc, hi]
  have hx : x.1 ∈ (κ.1.comp l.1).domain := LocalHom.mem_domain_comp.2
    ⟨l.2.1 x.2, κ.2.1 (l.2.2 ⟨⟨x.1, l.2.1 x.2⟩, x.2, rfl⟩)⟩
  have e₁ := (hasSign_germSign hl x).pullback
    (p' := Y''.proj.comp (Y''.total.incl (κ.1.comp l.1).domain)) (f := .id S'') (φ := j)
    (x := ⟨x.1, hx⟩) (congrArg Y''.proj.comp hi)
  have e₂ := (hasSign_germSign hκ (Germ.toFun (Quot.mk _ l) x)).pullback hk (x := ⟨x.1, hx⟩)
  have k₁ (c : LineChart Y''.total) : (c.pullback (Y''.total.incl l.1.domain)).pullback j =
      c.pullback (Y''.total.incl (κ.1.comp l.1).domain) := congrArg c.pullback hi
  have k₂ (c : LineChart Y'.total) : (c.pullback (Y'.total.incl κ.1.domain)).pullback k =
      (c.pullback l.1.map).pullback j := congrArg c.pullback hjk
  rw [k₁] at e₁
  rw [k₂] at e₂
  exact (hasSign_germSign (κ := ⟨κ.1.comp l.1, _⟩) (hκ.comp hl) x).unique
    ((Y''.isOpenEmbedding _ (nearChart_mem Y'' x)).sub _) (e₁.mul e₂)

theorem germSign_ofSubset {A' : Set Y.total.space} (h : A ⊆ A') (x : A) :
    germSign (Germ.ofSubset h) x = 1 :=
  (hasSign_germSign (κ := ⟨.ofHom (.id _), _⟩) Y.isIsometry_id x).unique
    ((Y.isOpenEmbedding _ (nearChart_mem Y x)).sub ⊤) (hasSign_self _ (mem_nearChart Y x))

theorem germSign_flip (x : A) : germSign (Germ.flip A) x = -1 :=
  (hasSign_germSign (κ := ⟨.ofHom (parityHom _), _⟩) Y.flip.isIsometry x).unique
    ((Y.isOpenEmbedding _ (nearChart_mem Y x)).sub ⊤) <|
      (hasSign_flip Y.proj (mem_nearChart Y x)).pullback (f := .id S) (φ := Y.total.incl ⊤)
        (x := ⟨x.1, trivial⟩) rfl

end FurtherNotions

end
