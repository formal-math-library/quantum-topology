/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.PeriodicityRestrict
import Canon.Lemmas.KTheory.FHT.CellShifts
import Canon.Lemmas.KTheory.FHT.LineSection
import Canon.Lemmas.KTheory.FHT.ScalarClass

/-!
# The classes of the origin of the coordinates

Over a part with one point the sections of a twisting with Hilbert space `ℂ` are the numbers, so
the groups in even degree are the representation ring.  This identification commutes with changes
of group and with multiplication by characters.  The map of a field of projections that is the
line of an eigenvector at a splitting multiplies the characters by the weight of the vector.

## Main definitions

* `KTheory.CompactOperatorBundle.originHom`: the section of a number over one point.
* `KTheory.CompactOperatorBundle.originClass`: the class of the point of a virtual representation.

## Main results

* `KTheory.CompactOperatorBundle.bijective_originClass`: all classes of the point are of this form.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.pullK_originClass`: the change of group.
* `KTheory.CompactOperatorBundle.character_lineK_originClass`: the characters after a field.
-/

open InnerProductSpace LieStrata Topology Function
open scoped ZeroAtInfty Matrix.Norms.Operator
open ZeroAtInftyContinuousMap (mapValues constHom)

noncomputable section

namespace KTheory.CompactOperatorBundle

section Sections

variable {G X Q : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Q] [MulAction G Q]
  (σ : CompactOperatorBundle G X ℂ Q) [Subsingleton X]

/-- The section of a number over one point. -/
def originHom : Matrix (Fin 1) (Fin 1) ℂ →ₙₐ[ℂ] σ.Sections :=
  σ.scalarSection.comp ((constHom X).comp AlgAction.entryHom)

/-- The values of the section of a number. -/
@[simp]
theorem originHom_apply (M : Matrix (Fin 1) (Fin 1) ℂ) (q : Q) :
    σ.originHom M q = M 0 0 • (1 : ℂ →L[ℂ] ℂ) := rfl

/-- The number of the section of a number. -/
theorem lineValue_originHom (M : Matrix (Fin 1) (Fin 1) ℂ) (x : X) :
    σ.lineValue (σ.originHom M) x = M 0 0 := by
  simp [lineValue]

/-- The section of a number depends continuously on it. -/
theorem continuous_originHom : Continuous σ.originHom :=
  LinearMap.continuous_of_finiteDimensional
    (σ.originHom : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] σ.Sections)

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The section of a number is fixed. -/
theorem isEquivariant_originHom :
    (AlgAction.scalarMatrixAction G).IsEquivariant σ.sectionsAction σ.originHom :=
  fun _ _ => Sections.ext fun _ => rfl

/-- **Over one point the sections of numbers give all classes of rank zero.** -/
theorem bijective_k0Map_originHom (x : X) :
    Bijective (AlgAction.k0Map σ.originHom σ.isEquivariant_originHom) := by
  let g : σ.Sections →ₙₐ[ℂ] Matrix (Fin 1) (Fin 1) ℂ :=
    (Algebra.ofId ℂ (Matrix (Fin 1) (Fin 1) ℂ)).toNonUnitalAlgHom.comp (σ.pointValue x)
  have h₁ : ∀ M, g (σ.originHom M) = M := fun M => Matrix.ext fun i j => by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    show algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) (σ.lineValue (σ.originHom M) x) 0 0 = M 0 0
    simp [lineValue_originHom, Matrix.algebraMap_matrix_apply]
  have hb : Bijective σ.originHom := ⟨LeftInverse.injective h₁, fun s =>
    ⟨g s, (σ.bijective_pointValue x).1 <| by
      show σ.lineValue (σ.originHom (algebraMap ℂ _ (σ.lineValue s x))) x = σ.lineValue s x
      simp [lineValue_originHom, Matrix.algebraMap_matrix_apply]⟩⟩
  have h₂ : ∀ s, σ.originHom (g s) = s := fun s => by
    obtain ⟨M, rfl⟩ := hb.2 s
    rw [h₁]
  exact (AlgAction.k0Equiv σ.originHom g σ.isEquivariant_originHom (fun k s => by
    conv_lhs => rw [← h₂ s, ← σ.isEquivariant_originHom k, h₁]) h₁ h₂).bijective

end Sections

variable {G X Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Q] [MulAction G Q]
  (σ : CompactOperatorBundle G X ℂ Q) (S : SubMulAction G X) [Subsingleton S]

/-- **The class of a point of a virtual representation in even degree.** -/
def originClass (m : ℕ) : (AlgAction.scalarMatrixAction G).k0 →+ σ.PartK S (2 * m) :=
  ((σ.restrict S).sectionsAction.k0EquivEuclideanEven m).toAddMonoidHom.comp
    (AlgAction.k0Map (σ.restrict S).originHom (σ.restrict S).isEquivariant_originHom)

/-- **All classes of the point in even degree come from the representation ring.** -/
theorem bijective_originClass (x : S) (m : ℕ) : Bijective (σ.originClass S m) :=
  ((σ.restrict S).sectionsAction.k0EquivEuclideanEven m).bijective.comp
    ((σ.restrict S).bijective_k0Map_originHom x)

/-- The classes of the point commute with multiplication by a character. -/
theorem twistPart_originClass {ν : G →* ℂ} (hν : Continuous ν) (m : ℕ)
    (z : (AlgAction.scalarMatrixAction G).k0) :
    twistPart hν σ S (2 * m) (σ.originClass S m z) =
      σ.originClass S m (AlgAction.twistK0 hν z) :=
  (AlgAction.k0EquivEuclideanEven_twistK0 hν m _).symm.trans
    (congrArg ((σ.restrict S).sectionsAction.k0EquivEuclideanEven m)
      (AlgAction.k0Map_twistK0 hν _ _ z).symm)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The class in the representation ring of a class times a character. -/
theorem scalarClass_twistK0 {ν : G →* ℂ} (hν : Continuous ν)
    (z : (AlgAction.scalarMatrixAction G).k0) :
    AlgAction.scalarClass G (AlgAction.twistK0 hν z :
        equivariantK0 (AlgAction.scalarMatrixAction G).unitAction) =
      twistClass hν (AlgAction.scalarClass G
        (z : equivariantK0 (AlgAction.scalarMatrixAction G).unitAction)) :=
  map_twistClass hν _ _ _

section Along

variable {K X' Q' : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X'] [TopologicalSpace Q']
  [MulAction K Q'] {σ' : CompactOperatorBundle K X' ℂ Q'} {φ : K →* G} {f : X' → X} {F : Q' → Q}
  (S' : SubMulAction K X') [Subsingleton S']

variable {σ S} in
/-- **The classes of the point commute with changes of group.** -/
theorem IsBundleMapAlong.pullK_originClass (hb : IsBundleMapAlong φ σ' σ f F) (hφ : Continuous φ)
    (h : Set.MapsTo f S' S) (hp : IsProperMap (h.restrict f S' S)) (m : ℕ)
    (z : (AlgAction.scalarMatrixAction G).k0) :
    hb.pullK hφ h hp (2 * m) (σ.originClass S m z) =
      σ'.originClass S' m ((AlgAction.scalarMatrixAction G).k0Restrict φ hφ z) := by
  refine (AlgAction.suspendedRestrict_k0EquivEuclideanEven hφ
    ((hb.restrictParts h).isEquivariant_pullback hφ hp)
    ((hb.restrictParts h).continuous_pullback hp) m _).trans
      (congrArg ((σ'.restrict S').sectionsAction.k0EquivEuclideanEven m) ?_)
  refine (congrArg (AlgAction.k0Map _ _) (AlgAction.k0Restrict_k0Map φ hφ
    (σ.restrict S).isEquivariant_originHom z)).trans ?_
  exact (AlgAction.k0Map_k0Map _ _ _).trans (AlgAction.k0Map_congr _ _ (fun _ => rfl) _)

end Along

section Line

variable {H P ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
  {E : P → H →L[ℂ] H}

/-- The map of a field takes a class of the point to the class of the field over the point. -/
theorem IsInvariantProjection.lineK_originClass (hE : τ.IsInvariantProjection E)
    {φ : Matrix (Fin 1) (Fin 1) ℂ →ₙₐ[ℂ] (τ.restrict S).Sections}
    (hφ : (AlgAction.scalarMatrixAction G).IsEquivariant (τ.restrict S).sectionsAction φ)
    (hφc : Continuous φ) (hval : ∀ M p, φ M p = M 0 0 • E p.1) (m : ℕ)
    (z : (AlgAction.scalarMatrixAction G).k0) :
    hE.lineK σ S (2 * m) (σ.originClass S m z) =
      AlgAction.k0Map (mapValues (EuclideanSpace ℝ (Fin (2 * m))) φ hφc) (hφ.mapValues hφc)
        ((AlgAction.scalarMatrixAction G).k0EquivEuclideanEven m z) := by
  delta IsInvariantProjection.lineK
  refine (AlgAction.k0EquivEuclideanEven_natural G
    ((hE.restrict S).isEquivariant_lineHom) (hE.restrict S).continuous_lineHom m _).trans
      (Eq.trans ?_ (AlgAction.k0EquivEuclideanEven_natural G hφ hφc m z).symm)
  refine congrArg ((τ.restrict S).sectionsAction.k0EquivEuclideanEven m)
    ((AlgAction.k0Map_k0Map _ _ _).trans (AlgAction.k0Map_congr _ _ (fun M => ?_) _))
  refine Sections.ext fun p => ?_
  show (σ.restrict S).lineValue ((σ.restrict S).originHom M) _ • E p.1 = _
  rw [lineValue_originHom, hval]

variable [T2Space G] [Fintype ι] {a : (ι → ℝ) → G}

/-- **The characters after a field.**  At a splitting where the field is the line of an
eigenvector the classes of the point get the weight of the vector. -/
theorem character_lineK_originClass (hE : τ.IsInvariantProjection E) (hsurj : Surjective a)
    (T : (τ.restrict S).TorusSplitting a) {v : H} (hv : ‖v‖ = 1) {μ : ι → ℤ}
    (heig : ∀ y, (T.rep y : H →L[ℂ] H) v = (weightExp μ y : ℂ) • v)
    (hEv : E T.frame.1 = rankOne ℂ v v) (m : ℕ) (z : (AlgAction.scalarMatrixAction G).k0)
    (y : ι → ℝ) :
    equivariantK0.character (T.lift y) ((τ.restrict S).pointEquiv T.frame (rfl : 2 * m = 2 * m)
        (hE.lineK σ S (2 * m) (σ.originClass S m z)) :
      equivariantK0 (1 : (τ.restrict S).FrameExtension T.frame →* (ℂ →ₐ[ℂ] ℂ))) =
    (weightExp μ y : ℂ) * equivariantK0.character (a y) (AlgAction.scalarClass G
      (z : equivariantK0 (AlgAction.scalarMatrixAction G).unitAction)) := by
  have hφc : Continuous (((hE.restrict S).lineHom (σ.restrict S)).comp
      (σ.restrict S).originHom) :=
    (hE.restrict S).continuous_lineHom.comp (σ.restrict S).continuous_originHom
  have hφ := (hE.restrict S).isEquivariant_lineHom.comp (σ.restrict S).isEquivariant_originHom
  have hval : ∀ (M : Matrix (Fin 1) (Fin 1) ℂ) p,
      ((hE.restrict S).lineHom (σ.restrict S)).comp (σ.restrict S).originHom M p =
        M 0 0 • E p.1 := fun M p => by
    show (σ.restrict S).lineValue ((σ.restrict S).originHom M) _ • E p.1 = _
    rw [lineValue_originHom]
  rw [hE.lineK_originClass σ S hφ hφc hval]
  exact character_lift_pointEquiv hφ hφc hsurj T hv heig (fun M => by rw [hval, hEv]) m z y

end Line

end KTheory.CompactOperatorBundle

namespace KTheory.CompactOperatorBundle

/-- A box all whose sides are the origin has one point. -/
theorem subsingleton_coordBox_axisBox {G ι : Type*} [Group G] [Finite ι] [DecidableEq ι]
    {Z : Finset ι} (hZ : ∀ i, i ∈ Z) :
    Subsingleton (coordBox (G := G) (axisBox Z Set.univ)) :=
  ⟨fun x y => Subtype.ext (congrArg WithTrivialAction.mk (funext fun i => by
    have hx := x.2 i
    have hy := y.2 i
    simp only [axisBox, hZ i, if_true, Set.mem_singleton_iff] at hx hy
    show x.1.out i = y.1.out i
    rw [hx, hy]))⟩

end KTheory.CompactOperatorBundle
