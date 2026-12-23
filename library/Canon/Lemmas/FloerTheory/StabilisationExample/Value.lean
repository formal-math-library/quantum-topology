/-
The value of the stabilisation maps from the diagram of genus zero of the three-sphere.
-/
import Canon.FloerAnalysis.Naturality.Stabilisation
import Canon.Lemmas.FloerAnalysis.Naturality.StabilisedVertex
import Canon.Lemmas.HeegaardFloer.GenusZeroVertex
import Canon.Lemmas.HeegaardFloer.VanishingDifferential

/-!
# The stabilisation maps of the three-sphere

The diagram of genus zero and its stabilisation of genus one have no differential, and the second
has one generator.  So a map induced by a matching of generators is computed on the classes
`[x, j]`, which are all different from zero: whatever the datum, the neck and the path, a
stabilisation map between these diagrams sends the class of `[x, j]` to that of `[x × {c}, j]`, and
to the class at no other level.

## Main results

* `FloerTheory.StabilisationValue.apply_single`: the value of a map induced by a matching.
* `FloerTheory.StabilisationValue.isStabilisationMap_apply_single`,
  `FloerTheory.StabilisationValue.isStabilisationMap_ne_zero_of_generators`: the value on the sphere.
-/

open scoped Manifold ContDiff Polynomial Real
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.StabilisationValue

open StabilisationExample (base basePath baseSphere stabilisedBase)

/-! ### Maps induced by matchings between complexes without differential -/

section Matching

variable {G G' : Type*} {r : G → G' → Prop} {L : Set ℤ}

/-- A matching that relates `x` to `y` alone sends `[x, j]` to `[y, j]`. -/
theorem levelMap_single_of_unique {x : G} {y : G'} (hxy : r x y)
    (huniq : ∀ y', r x y' → y' = y) (j : L) :
    levelMap (pointCoefficient r) L (Finsupp.single (x, j) 1) = Finsupp.single (y, j) 1 := by
  rw [levelMap, Finsupp.linearCombination_single, one_smul]
  refine (finsum_eq_single _ (y, j) fun p hp => ?_).trans ?_
  · refine Finsupp.single_eq_zero.2 (if_neg fun h => hp ?_)
    exact Prod.ext (huniq _ h.2) (Subtype.ext (sub_eq_zero.1 h.1).symm)
  · simp [pointCoefficient, hxy]

variable {c : G → G → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2}

/-- Without differential every chain is a cycle. -/
theorem mem_stableCycles (hc : ∀ x y n, c x y n = 0) (v : G × L →₀ ZMod 2) :
    Module.AEval'.of (lowerLevel (ZMod 2) G L) v ∈
      stableCycles (lowerLevel (ZMod 2) G L) (levelDifferential c L) := fun P => by
  have h : levelDifferential c L = 0 := Finsupp.lhom_ext fun p t => by
    simp [levelDifferential, hc]
  rw [h]
  rfl

/-- The class of `[x, j]` in the homology of a complex without differential. -/
def singleClass (hc : ∀ x y n, c x y n = 0) (x : G) (j : L) : levelHomology c L :=
  Submodule.Quotient.mk ⟨_, mem_stableCycles hc (Finsupp.single (x, j) 1)⟩

/-- Without differential the class of a chain determines the chain. -/
theorem eq_of_class_eq (hc : ∀ x y n, c x y n = 0) {v w : G × L →₀ ZMod 2}
    {hv : Module.AEval'.of (lowerLevel (ZMod 2) G L) v ∈
      stableCycles (lowerLevel (ZMod 2) G L) (levelDifferential c L)}
    {hw : Module.AEval'.of (lowerLevel (ZMod 2) G L) w ∈
      stableCycles (lowerLevel (ZMod 2) G L) (levelDifferential c L)}
    (h : (Submodule.Quotient.mk ⟨_, hv⟩ : levelHomology c L) = Submodule.Quotient.mk ⟨_, hw⟩) :
    v = w := by
  have hd : levelDifferential c L = 0 := Finsupp.lhom_ext fun p t => by
    simp [levelDifferential, hc]
  have h' := (Submodule.Quotient.eq _).1 h
  simpa [Submodule.submoduleOf, hd, sub_eq_zero] using h'

/-- The classes `[x, j]` are different from zero. -/
theorem singleClass_ne_zero (hc : ∀ x y n, c x y n = 0) (x : G) (j : L) :
    singleClass hc x j ≠ 0 := fun h => by
  have h0 := eq_of_class_eq hc (w := (0 : G × L →₀ ZMod 2)) (hw := mem_stableCycles hc 0)
    (h.trans ((congrArg Submodule.Quotient.mk (Subtype.ext (map_zero _))).trans
      (Submodule.Quotient.mk_zero _)).symm)
  exact one_ne_zero (Finsupp.single_eq_zero.1 h0)

/-- The classes of different pairs of a generator and a level are different. -/
theorem singleClass_inj (hc : ∀ x y n, c x y n = 0) {x x' : G} {j j' : L} :
    singleClass hc x j = singleClass hc x' j' ↔ x = x' ∧ j = j' :=
  ⟨fun h => Prod.ext_iff.1 (Finsupp.single_left_injective one_ne_zero (eq_of_class_eq hc h)),
    fun h => by rw [h.1, h.2]⟩

/-- **The value of a map induced by a matching.**  Without differentials it sends the class of
`[x, j]` to the class of `[y, j]`, when `y` is the one generator matched with `x`. -/
theorem apply_single (hc : ∀ x y n, c x y n = 0) (hc' : ∀ x y n, c' x y n = 0)
    {m : levelHomology c L →ₗ[(ZMod 2)[X]] levelHomology c' L}
    (hm : InducesOnHomology (levelMap (pointCoefficient r) L) m) {x : G} {y : G'} (hxy : r x y)
    (huniq : ∀ y', r x y' → y' = y) (j : L) :
    m (singleClass hc x j) = singleClass hc' y j := by
  obtain ⟨hfv, e⟩ := hm.2.2 _ (mem_stableCycles hc (Finsupp.single (x, j) 1))
  exact e.trans (congrArg Submodule.Quotient.mk
    (Subtype.ext (congrArg (Module.AEval'.of (lowerLevel (ZMod 2) G' L))
      (levelMap_single_of_unique hxy huniq j))))

end Matching

/-! ### The two diagrams of the sphere -/

/-- The count of discs of the diagram of genus zero is zero. -/
theorem levelCount_base (J : base.StructurePath) (x y : base.Generator) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ base.lower) (range ∘ base.upper) base.basepoint J
      (x.1 : base.SymProduct) y.1 n = 0 := by
  unfold levelCount
  split_ifs
  · rfl
  · have key : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
        (a b : Fin 0 → Set S) (u v : SymmetricProductSpace S 0)
        (φ : WhitneyClass (torus a) (torus b) u v),
        ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 := fun S _ _ _ _ a b u v φ h => by
      have := SphereDiagram.subsingleton_symmetricProduct S
      exact one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).mp h)
    exact VanishingDifferential.diskCount_eq_zero (J := J) (key base.Surface _ _ _ _) _

/-- The count of discs of the stabilised diagram is zero, whatever the path. -/
theorem levelCount_stabilisedBase (J' : stabilisedBase.StructurePath)
    (x y : stabilisedBase.Generator) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ stabilisedBase.lower)
      (range ∘ stabilisedBase.upper) stabilisedBase.basepoint J'
      (x.1 : stabilisedBase.SymProduct) y.1 n = 0 := by
  unfold levelCount
  split_ifs
  · rfl
  · refine VanishingDifferential.diskCount_eq_zero (J := J') ?_ _
    suffices h : ∀ (a b : Fin 1 → Set AngleTorus) (u v : SymmetricProductSpace AngleTorus 1),
        a = TorusModel.meridian (Circle.exp π) → b = TorusModel.longitude (Circle.exp π) →
        u ∈ torus a ∩ torus b → v ∈ torus a ∩ torus b → ∀ φ : WhitneyClass (torus a) (torus b) u v,
        ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 from
      h _ _ _ _ TorusSphereMaps.range_lowerCircle TorusSphereMaps.range_upperCircle x.2 y.2
    rintro _ _ u v rfl rfl hu hv φ hφ
    exact one_ne_zero ((TorusModel.isMaslovIndex_iff hu hv φ 1).1 hφ)

/-- A placing of a connected sum as the stabilised diagram sends the tuple of no point, with the
crossing appended, to the generator of that diagram. -/
theorem appendsCrossing_generator {K : StabilisationDatum base basePath}
    {η : Ioo (0 : ℝ) (1 / 4)} {J' : stabilisedBase.StructurePath}
    {h : K.ConnectedSum η ≃ₜ stabilisedBase.Surface}
    (hp : K.IsPlacedBy η stabilisedBase J' h) (x : base.Generator) (y : stabilisedBase.Generator) :
    K.AppendsCrossing η h x.1 y.1 := by
  obtain ⟨-, -, -, hlow, hupp, -⟩ := hp
  let q : AngleTorus := AngleTorus.mk (Circle.exp π) (Circle.exp π)
  have key : ∀ (γ : Fin 1 → Circle → AngleTorus) (δ : Circle → K.Torus),
      range (range ∘ γ) = insert (h ∘ K.newPart η '' range δ)
        (range fun i => h ∘ K.oldPart η '' range (base.lower i)) ∨
      range (range ∘ γ) = insert (h ∘ K.newPart η '' range δ)
        (range fun i => h ∘ K.oldPart η '' range (base.upper i)) →
      range (γ 0) = h ∘ K.newPart η '' range δ := by
    intro γ δ e
    have hm : h ∘ K.newPart η '' range δ ∈ range (range ∘ γ) :=
      e.elim (fun e => e.symm ▸ mem_insert _ _) fun e => e.symm ▸ mem_insert _ _
    obtain ⟨i, hi⟩ := hm
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hi
  have hl := key TorusSphereMaps.lowerCircle K.lowerCircle (Or.inl hlow)
  have hu := key TorusSphereMaps.upperCircle K.upperCircle (Or.inr hupp)
  obtain ⟨hcl, hcu⟩ := K.inter_eq.ge (mem_singleton K.crossing)
  obtain ⟨u, hu₁⟩ := hl.ge ⟨K.crossing, hcl, rfl⟩
  obtain ⟨v, hv₁⟩ := hu.ge ⟨K.crossing, hcu, rfl⟩
  have hq : h (K.newPart η K.crossing) = q := by
    have e : AngleTorus.mk u (Circle.exp π) = AngleTorus.mk (Circle.exp π) v :=
      hu₁.trans hv₁.symm
    obtain ⟨rfl, -⟩ := Prod.ext_iff.1 e
    exact hu₁.symm
  obtain ⟨p, hpx⟩ := SymmetricProductSpace.mk_surjective
    (x.1 : SymmetricProductSpace base.Surface (base.genus + 1 - 1))
  refine ⟨p, (finSuccEquiv 0 : Fin 1 ≃ Option (Fin 0)), hpx, ?_⟩
  refine (congrArg SymmetricProductSpace.mk (funext fun i => ?_)).trans
    (StabilisedVertex.coe_generator y).symm
  rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]
  exact hq

/-! ### The value of the stabilisation maps -/

variable {K : StabilisationDatum base basePath} {ε : ℝ} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier} {J' : stabilisedBase.StructurePath}
  {m : base.homology basePath f (base.spinGenerators s) →ₗ[(ZMod 2)[X]]
    stabilisedBase.homology J' f (stabilisedBase.spinGenerators s)}

/-- **The stabilisation map of the sphere.**  It sends the class of `[x, j]` to that of
`[x × {c}, j]`, the class of the generator of the torus at the same level. -/
theorem isStabilisationMap_apply_single (hm : IsStabilisationMap K ε f s stabilisedBase J' m)
    (x : base.spinGenerators s) (y : stabilisedBase.spinGenerators s) (j : f.levels) :
    m (singleClass (fun a b => levelCount_base basePath a.1 b.1) x j) =
      singleClass (fun a b => levelCount_stabilisedBase J' a.1 b.1) y j := by
  obtain ⟨-, hε, h, hp, hind⟩ := hm
  have := StabilisedVertex.subsingleton_spinGenerators s
  exact apply_single _ _ hind (appendsCrossing_generator hp x.1 y.1)
    (fun _ _ => Subsingleton.elim _ _) j

/-- The class goes to the class at the same level and at no other, so a map that shifts the levels
is no stabilisation map. -/
theorem isStabilisationMap_apply_eq_iff (hm : IsStabilisationMap K ε f s stabilisedBase J' m)
    (x : base.spinGenerators s) (y : stabilisedBase.spinGenerators s) (j j' : f.levels) :
    m (singleClass (fun a b => levelCount_base basePath a.1 b.1) x j) =
      singleClass (fun a b => levelCount_stabilisedBase J' a.1 b.1) y j' ↔ j' = j :=
  ⟨fun h => ((singleClass_inj _).1
    ((isStabilisationMap_apply_single hm x y j).symm.trans h)).2.symm,
    fun h => h ▸ isStabilisationMap_apply_single hm x y j⟩

/-- A stabilisation map on a structure that has generators on both diagrams is not zero. -/
theorem isStabilisationMap_ne_zero_of_generators
    (hm : IsStabilisationMap K ε f s stabilisedBase J' m) (x : base.spinGenerators s)
    (y : stabilisedBase.spinGenerators s) : m ≠ 0 := fun h0 => by
  obtain ⟨j, hj⟩ : f.levels.Nonempty := by
    rcases f.levels_eq with h | h | h | h <;> rw [h]
    exacts [singleton_nonempty 0, nonempty_Ici, nonempty_Iio, univ_nonempty]
  have h := isStabilisationMap_apply_single hm x y ⟨j, hj⟩
  exact singleClass_ne_zero _ y ⟨j, hj⟩ (h.symm.trans (LinearMap.congr_fun h0 _))

end FloerTheory.StabilisationValue
