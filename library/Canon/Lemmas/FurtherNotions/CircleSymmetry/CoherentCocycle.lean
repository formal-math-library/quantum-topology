import Canon.Lemmas.FurtherTheory.StolzTeichner.CocycleClasses
import Canon.Lemmas.FurtherNotions.CharacterDual.CochainSpectrum
import Canon.Lemmas.FurtherNotions.CharacterDual.EilenbergMacLane

/-!
# Maps to the spectrum of cocycles from cocycles of the levels

Cocycles of the levels of a spectrum `E` whose degrees grow with the level, each of which is the
suspension of the one before up to a coboundary, are a map from `E` to the spectrum of cocycles in
the stable homotopy category. If this map vanishes, the cocycle of the first level is a coboundary.

## Main definitions

* `FurtherNotions.CircleSymmetry.CocycleFamily`: the cocycles and the coboundaries.

## Main results

* `FurtherNotions.CircleSymmetry.CocycleFamily.exists_coboundary_of_classMap_comp_eq_zero`: the cocycle
  is a coboundary if the map vanishes, after a change of the coefficients.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open CobordismProgram CobordismProgram.coherentMapsSpace SSet FurtherNotions.CharacterDual

namespace FurtherNotions.CircleSymmetry

/-- A map of spectra up to coherent homotopy, without parameters. -/
def coherentOfHomotopies {E F : SSet.Spectrum.{0}} (app : ∀ n, E.X n ⟶ F.X n)
    (homotopy : ∀ n, (E.X n ⊗ Δ[1]) ⊗ Δ[1] ⟶ F.X (n + 1))
    (app_base : ∀ n, E.base n ≫ app n = F.base n)
    (homotopy_zero : ∀ n, ι₀ ≫ homotopy n = E.σ n ≫ app (n + 1))
    (homotopy_one : ∀ n, ι₁ ≫ homotopy n = (app n ▷ Δ[1]) ≫ F.σ n)
    (homotopy_base : ∀ n, (E.base n ▷ Δ[1] ▷ Δ[1]) ≫ homotopy n = toUnit _ ≫ F.base (n + 1))
    (homotopy_boundary : ∀ n,
      ((E.X n ◁ (∂Δ[1]).ι) ▷ Δ[1]) ≫ homotopy n = toUnit _ ≫ F.base (n + 1)) :
    CoherentSpectrumMap E F Δ[0] where
  app n := fst _ _ ≫ app n
  app_base n := by
    rw [whiskerRight_fst_assoc, app_base, toUnit_unique (fst _ _) (toUnit _)]
  homotopy n := ((fst _ _ ▷ Δ[1]) ▷ Δ[1]) ≫ homotopy n
  homotopy_zero n := by
    rw [← Category.assoc, ι₀_comp, Category.assoc, homotopy_zero, lift_fst_assoc, Category.assoc]
    rfl
  homotopy_one n := by
    rw [← Category.assoc, ι₁_comp, Category.assoc, homotopy_one, comp_whiskerRight, Category.assoc]
  homotopy_base n := by
    rw [← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight, whiskerRight_fst,
      comp_whiskerRight, comp_whiskerRight, Category.assoc, homotopy_base, ← Category.assoc,
      comp_toUnit]
  homotopy_boundary n := by
    rw [← Category.assoc, ← comp_whiskerRight, whisker_exchange, comp_whiskerRight, Category.assoc,
      homotopy_boundary, ← Category.assoc, comp_toUnit]

section Lifts

variable {A : Type} [AddCommGroup A]

/-- The cocycle of the constant map is zero. -/
theorem pullCochain_toUnit_base {X : SSet.{0}} {d : ℕ} :
    pullCochain (toUnit X ≫ cocycleSpace.base A d) cocycleSpace.gen = 0 := by
  rw [cocycleSpace.toUnit_base, cocycleSpace.pullCochain_lift]

/-- The cocycle of a map followed by the map of a cocycle. -/
theorem pullCochain_comp_lift {X Y : SSet.{0}} {d : ℕ} (g : X ⟶ Y) {z : Y _⦋d⦌ → A}
    (hz : coboundary z = 0) :
    pullCochain (g ≫ cocycleSpace.lift z hz) cocycleSpace.gen = pullCochain g z := by
  rw [pullCochain_comp, cocycleSpace.pullCochain_lift]

end Lifts

/-- Cocycles of the levels of a spectrum, each of which pulls back along the structure map to the
coboundary of a cochain of the cylinder that is zero at the beginning and the cocycle of the level
before at the end. -/
structure CocycleFamily (A : Type) [AddCommGroup A] (m : ℕ) (E : SSet.Spectrum.{0}) where
  /-- The cocycles. -/
  cocycle (n : ℕ) : (E.X n) _⦋m + n + 2⦌ → A
  /-- They are cocycles. -/
  coboundary_cocycle (n : ℕ) : coboundary (cocycle n) = 0
  /-- They vanish at the base points. -/
  cocycle_base (n : ℕ) : pullCochain (E.base n) (cocycle n) = 0
  /-- The cochains of the cylinders. -/
  cylinder (n : ℕ) : (E.X n ⊗ Δ[1] : SSet.{0}) _⦋m + n + 2⦌ → A
  /-- Their coboundaries are the pullbacks along the structure maps. -/
  coboundary_cylinder (n : ℕ) :
    coboundary (cylinder n) = pullCochain (E.σ n) (cocycle (n + 1))
  /-- They vanish at the beginning. -/
  cylinder_zero (n : ℕ) : pullCochain ι₀ (cylinder n) = 0
  /-- At the end they are the cocycles. -/
  cylinder_one (n : ℕ) : pullCochain ι₁ (cylinder n) = cocycle n
  /-- They vanish over the base points. -/
  cylinder_base (n : ℕ) : pullCochain (E.base n ▷ Δ[1]) (cylinder n) = 0

namespace CocycleFamily

variable {A : Type} [AddCommGroup A] {m : ℕ} {E : SSet.Spectrum.{0}} (c : CocycleFamily A m E)

/-- The primitive of the homotopy from the pullback of a cocycle along the structure map to the
suspension of the cocycle of the level before. -/
def primitive (n : ℕ) : ((E.X n ⊗ Δ[1]) ⊗ Δ[1] : SSet.{0}) _⦋m + n + 2⦌ → A :=
  pullCochain (fst _ _) (c.cylinder n) + coneCochain (coneCochain (c.cocycle n) - c.cylinder n)

theorem pullCochain_ι₀_primitive (n : ℕ) : pullCochain ι₀ (c.primitive n) = c.cylinder n :=
  (congrArg (pullCochain ι₀ (pullCochain (fst _ _) (c.cylinder n)) + ·)
    (pullCochain_ι₀_coneCochain _)).trans (add_zero _)

theorem pullCochain_ι₁_primitive (n : ℕ) :
    pullCochain ι₁ (c.primitive n) = coneCochain (c.cocycle n) :=
  (congrArg (pullCochain ι₁ (pullCochain (fst _ _) (c.cylinder n)) + ·)
    (pullCochain_ι₁_coneCochain _)).trans (add_sub_cancel _ _)

/-- The pullback of the primitive along a map of the bases of the cylinders. -/
theorem pullCochain_whiskerRight_primitive {X : SSet.{0}} (n : ℕ) (g : X ⟶ E.X n ⊗ Δ[1])
    {d : X _⦋m + n + 2⦌ → A} (h : pullCochain g (c.cylinder n) = d)
    (h' : pullCochain g (coneCochain (c.cocycle n)) = d) :
    pullCochain (g ▷ Δ[1]) (c.primitive n) = pullCochain (fst _ _) d := by
  change pullCochain (fst _ _) (pullCochain g (c.cylinder n)) +
    coneCochain (pullCochain g (coneCochain (c.cocycle n)) - pullCochain g (c.cylinder n)) = _
  rw [h, h', sub_self, coneCochain_zero, add_zero]

/-- Over the ends of the interval the cochain of the cylinder is the cone of the cocycle. -/
theorem pullCochain_boundary_cylinder (n : ℕ) :
    pullCochain (E.X n ◁ (∂Δ[1]).ι) (c.cylinder n) =
      pullCochain (E.X n ◁ (∂Δ[1]).ι) (coneCochain (c.cocycle n)) :=
  sub_eq_zero.1 ((pullCochain_whiskerLeft_boundary_eq_zero_iff
    (c.cylinder n - coneCochain (c.cocycle n))).2
      ⟨(congrArg₂ (· - ·) (c.cylinder_zero n) (pullCochain_ι₀_coneCochain _)).trans (sub_self _),
        (congrArg₂ (· - ·) (c.cylinder_one n) (pullCochain_ι₁_coneCochain _)).trans (sub_self _)⟩)

/-- Over the ends of the interval the cone of the cocycle is a cocycle. -/
theorem coboundary_pullCochain_boundary_coneCochain (n : ℕ) :
    coboundary (pullCochain (E.X n ◁ (∂Δ[1]).ι) (coneCochain (c.cocycle n))) = 0 :=
  (coboundary_pullCochain _ _).trans ((pullCochain_whiskerLeft_boundary_eq_zero_iff _).2
    ⟨(coboundary_pullCochain ι₀ _).symm.trans
        ((congrArg coboundary (pullCochain_ι₀_coneCochain _)).trans coboundary_zero),
      (coboundary_pullCochain ι₁ _).symm.trans
        ((congrArg coboundary (pullCochain_ι₁_coneCochain _)).trans (c.coboundary_cocycle n))⟩)

/-- The map of spectra up to coherent homotopy that the cocycles give. -/
def toCoherent : CoherentSpectrumMap E (cocyclesFrom A m) Δ[0] :=
  coherentOfHomotopies (F := cocyclesFrom A m)
    (fun n => cocycleSpace.lift (c.cocycle n) (c.coboundary_cocycle n))
    (fun n => cocycleSpace.lift (coboundary (c.primitive n)) (coboundary_coboundary _))
    (fun n => cocycleSpace.hom_ext ((pullCochain_comp_lift _ _).trans
      ((c.cocycle_base n).trans (cocycleSpace.pullCochain_lift 0 coboundary_zero).symm)))
    (fun n => cocycleSpace.hom_ext ((pullCochain_comp_lift _ _).trans
      ((coboundary_pullCochain ι₀ _).symm.trans
        ((congrArg coboundary (c.pullCochain_ι₀_primitive n)).trans
          ((c.coboundary_cylinder n).trans (pullCochain_comp_lift _ _).symm)))))
    (fun n => cocycleSpace.hom_ext ((pullCochain_comp_lift _ _).trans
      ((coboundary_pullCochain ι₁ _).symm.trans
        ((congrArg coboundary (c.pullCochain_ι₁_primitive n)).trans
          ((congrArg (coboundary ∘ coneCochain) (cocycleSpace.pullCochain_lift _ _)).symm.trans
            (pullCochain_whiskerRight_σ _).symm)))))
    (fun n => cocycleSpace.hom_ext ((pullCochain_comp_lift _ _).trans
      ((coboundary_pullCochain _ _).symm.trans
        ((congrArg coboundary (c.pullCochain_whiskerRight_primitive n _ (c.cylinder_base n)
          ((congrArg coneCochain (c.cocycle_base n)).trans coneCochain_zero))).trans
            (coboundary_zero.trans pullCochain_toUnit_base.symm)))))
    (fun n => cocycleSpace.hom_ext ((pullCochain_comp_lift _ _).trans
      ((coboundary_pullCochain _ _).symm.trans
        ((congrArg coboundary (c.pullCochain_whiskerRight_primitive n _
          (c.pullCochain_boundary_cylinder n) rfl)).trans
            ((coboundary_pullCochain _ _).trans ((congrArg (pullCochain (fst _ _))
              (c.coboundary_pullCochain_boundary_coneCochain n)).trans
                pullCochain_toUnit_base.symm))))))

end CocycleFamily

section LevelZero

variable {A : Type} [AddCommGroup A] {m : ℕ} {E : SSet.Spectrum.{0}}

/-- The cocycle of the first level of a map to the spectrum of cocycles. -/
def levelZero (f : CoherentSpectrumMap E (cocyclesFrom A m) Δ[0]) : (E.X 0) _⦋m + 2⦌ → A :=
  pullCochain (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
    (pullCochain (X := E.X 0 ⊗ Δ[0]) (Y := cocycleSpace A (m + 2)) (f.app 0) cocycleSpace.gen)

/-- The cocycles of the first level of the ends of an edge differ by a coboundary. -/
theorem exists_coboundary_of_edge {f g : (coherentMapsSpace E (cocyclesFrom A m)) _⦋0⦌}
    (e : Edge f g) : ∃ b : (E.X 0) _⦋m + 1⦌ → A, coboundary b = levelZero g - levelZero f := by
  obtain ⟨h, rfl, rfl⟩ := e
  let ω : (E.X 0 ⊗ Δ[1] : SSet.{0}) _⦋m + 2⦌ → A :=
    pullCochain (Y := cocycleSpace A (m + 2)) (CoherentSpectrumMap.app h 0) cocycleSpace.gen
  have hω : coboundary ω = 0 := cocycleSpace.coboundary_pullCochain_gen _
  refine ⟨prismCochain ω, ?_⟩
  rw [coboundary_prismCochain, hω, prismCochain_zero, sub_zero]
  rfl

/-- The cocycles of the first level of two maps in one component differ by a coboundary. -/
theorem exists_coboundary_of_mk_eq {f g : (coherentMapsSpace E (cocyclesFrom A m)) _⦋0⦌}
    (h : π₀.mk f = π₀.mk g) :
    ∃ b : (E.X 0) _⦋m + 1⦌ → A, coboundary b = levelZero g - levelZero f := by
  induction (π₀.mk_eq_mk_iff f g).1 h with
  | rel f g e => exact exists_coboundary_of_edge e.some
  | refl f => exact ⟨0, coboundary_zero.trans (sub_self _).symm⟩
  | symm f g _ ih =>
    obtain ⟨b, hb⟩ := ih ((π₀.mk_eq_mk_iff _ _).2 ‹_›)
    exact ⟨-b, (map_neg (coboundaryHom _ _) b).trans ((congrArg Neg.neg hb).trans (neg_sub _ _))⟩
  | trans f g k _ _ ih ih' =>
    obtain ⟨b, hb⟩ := ih ((π₀.mk_eq_mk_iff _ _).2 ‹_›)
    obtain ⟨b', hb'⟩ := ih' ((π₀.mk_eq_mk_iff _ _).2 ‹_›)
    exact ⟨b' + b, (coboundary_add b' b).trans ((congrArg₂ (· + ·) hb' hb).trans
      (sub_add_sub_cancel _ _ _))⟩

/-- The map of the spectra of cocycles of a homomorphism of the coefficients. -/
def cocyclesMap {B : Type} [AddCommGroup B] (φ : A →+ B) (m : ℕ) :
    cocyclesFrom A m ⟶ cocyclesFrom B m :=
  SSet.Spectrum.Hom.mk (fun n => cocycleMap φ (m + n + 2))
    (fun _ => cocycleSpace.hom_ext ((pullCochain_comp_lift _ _).trans
      ((congrArg (φ ∘ ·) (cocycleSpace.pullCochain_lift 0 coboundary_zero)).trans
        ((funext fun _ => map_zero φ).trans
          (cocycleSpace.pullCochain_lift 0 coboundary_zero).symm))))
    (fun _ => cocycleSpace.hom_ext ((pullCochain_comp_lift _ _).trans
      ((congrArg (φ ∘ ·) cocycleSpace.pullCochain_σ).trans
        ((coboundary_comp φ _).symm.trans ((congrArg coboundary (coneCochain_comp φ _).symm).trans
          ((congrArg (coboundary ∘ coneCochain) (pullCochain_cocycleMap φ _)).symm.trans
            (pullCochain_whiskerRight_σ _).symm))))))

namespace CocycleFamily

variable (c : CocycleFamily A m E)

/-- The map in the stable homotopy category that the cocycles give. -/
def classMap : realisationHo.obj E ⟶ realisationHo.obj (cocyclesFrom A m) :=
  omegaHomotopyMap (π₀.mk c.toCoherent)

/-- If the map vanishes after a change of the coefficients, then so does the class of the cocycle of
the first level. -/
theorem exists_coboundary_of_classMap_comp_eq_zero {B : Type} [AddCommGroup B] (φ : A →+ B)
    (h : c.classMap ≫ realisationHo.map (cocyclesMap φ m) = 0) :
    ∃ b : (E.X 0) _⦋m + 1⦌ → B, coboundary b = φ ∘ c.cocycle 0 := by
  have h0 : omegaHomotopyMap (π₀.mk (ofHom (wedge.zero E (cocyclesFrom B m)))) =
      omegaHomotopyMap (mapπ₀ (map E (cocyclesMap φ m)) (π₀.mk c.toCoherent)) :=
    (omegaHomotopyMap_ofHom _).trans ((realisationHo_map_zero _ _).trans
      (h.symm.trans (omegaHomotopyMap_map _ _).symm))
  obtain ⟨b, hb⟩ := exists_coboundary_of_mk_eq
    ((bijective_omegaHomotopyMap (isOmegaSpectrum_cocyclesFrom B m)).1 h0)
  refine ⟨b, hb.trans ?_⟩
  have h₁ : levelZero (c.toCoherent.postcomp (cocyclesMap φ m)) = φ ∘ c.cocycle 0 :=
    congrArg (pullCochain (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))))
      (((pullCochain_comp (c.toCoherent.app 0) (cocycleMap φ _) _).trans
        (congrArg (pullCochain (c.toCoherent.app 0)) (pullCochain_cocycleMap φ _))).trans
          (congrArg (φ ∘ ·) (pullCochain_comp_lift (fst _ _) (c.coboundary_cocycle 0))))
  have h₂ : levelZero (ofHom (wedge.zero E (cocyclesFrom B m))) = 0 :=
    congrArg (pullCochain (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ fst _ _))
      (pullCochain_toUnit_base (A := B) (X := E.X 0) (d := m + 2))
  exact (congrArg₂ (· - ·) h₁ h₂).trans (sub_zero _)

end CocycleFamily

end LevelZero

end FurtherNotions.CircleSymmetry
