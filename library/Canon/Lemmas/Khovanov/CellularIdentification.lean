/-
The cells of a Khovanov spectrum identify its cohomology modulo 2 with Khovanov homology.
-/
import Canon.Khovanov.CellularIdentification
import Canon.Lemmas.Burnside.RealizationSkeleton
import Canon.Lemmas.Khovanov.SpectrumCohomologyVertex

/-!
# The identification induced by the cells of a Khovanov spectrum

Let `R` be a spatial refinement of a Khovanov functor of an oriented diagram in one quantum
grading, with a matching `e` of the sets of the functor with the Khovanov generators.  Over
`𝔽₂` every cell has one nonzero class, so the classes of the quotients of the filtration by
cells are the cochains of the functor, and through `e` the chains of the Khovanov bracket.
Restriction to the stage `m + 1` of the filtration embeds the cohomology of degree `k + m` of
the realisation into the cohomology of that stage, with the image of the cocycles as its image.
So every cycle of the bracket represents one class, every class is represented, and two cycles
represent the same class exactly when they are homologous.

## Main results

* `KhovanovB.existsUnique_isCellularIdentification`: the cells induce exactly one
  identification.
-/

open CategoryTheory HomotopyCoherentDiagram AlgebraicTopology Burnside

namespace KhovanovB

variable {D : Diagram.PD} {o : D.Orientation} {j : ℤ} {k : ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}
  (R : SpatialRefinement F k)
  {e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
    {l : D.Circle s → Bool //
      (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ ({j} : Set ℤ)}}

section Chains

variable {q : ℤ} (e' : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
    {l : D.Circle s → Bool // (EnhancedState.mk s l).qDegree = q})
  (hedge : ∀ (s : D.State) (c : D.Crossing), s c = false →
    ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
      (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
      Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
        if differentialCoeff D ⟨Function.update s c true, (e' _ x).1⟩ ⟨s, (e' s y).1⟩ = 0 then 0
        else 1)
  (τ : ∀ (m : ℕ) (v : Cube D.numCrossings), v.weight = m →
    (CubePlus.restrictCohomology (ZMod 2) (ZMod 2) R.diagram {v} (Cube.isConvex_singleton v)
      (k + m) ≃ₗ[ZMod 2] ((F.obj ⟨v⟩).carrier → ZMod 2)))
  (hd : ∀ m x, R.cellCoordinates τ (m + 1)
      (CubePlus.cellularDifferential (ZMod 2) (ZMod 2) R.hasCofibreSequences_diagram m (k + m) x) =
    CubeCochain.differential F (ZMod 2) (ZMod 2) (fun s c => edgeSign (D := D) s c) m
      (R.cellCoordinates τ m x))

include hedge hd in
/-- The classes of the cells of the cycles are those that the cellular differential kills. -/
theorem differential_toChain_eq_zero_iff (m : ℕ) (c : CubeCochain.Cochain F (ZMod 2) m) :
    differential (ZMod 2) D (BurnsideCochain.toChain (ZMod 2) e' m c) = 0 ↔
      CubePlus.cellularDifferential (ZMod 2) (ZMod 2) R.hasCofibreSequences_diagram m (k + m)
        ((R.cellCoordinates τ m).symm c) = 0 := by
  refine Iff.trans ?_ (R.cellCoordinates τ (m + 1)).map_eq_zero_iff
  rw [hd, LinearEquiv.apply_symm_apply, BurnsideCochain.differential_toChain (ZMod 2) e' hedge m]
  exact map_eq_zero_iff _ (BurnsideCochain.toChain_injective (ZMod 2) e' (m + 1))

include hedge hd in
/-- The classes of the cells of the boundaries are the cellular coboundaries. -/
theorem toChain_mem_boundaries_iff (m : ℕ) (c : CubeCochain.Cochain F (ZMod 2) m) :
    BurnsideCochain.toChain (ZMod 2) e' m c ∈
        (bracketPiece (ZMod 2) D ((m : ℤ) - 1) q).map (differential (ZMod 2) D) ↔
      (R.cellCoordinates τ m).symm c ∈ FilteredCohomology.coboundaries
        (C := fun m => CubePlus.restrictCohomology (ZMod 2) (ZMod 2) R.diagram
          (Cube.level D.numCrossings m)
          (Cube.isCofibreTriple_below D.numCrossings m).isConvex_right (k + m))
        (fun m => CubePlus.cellularDifferential (ZMod 2) (ZMod 2) R.hasCofibreSequences_diagram m
          (k + m)) m := by
  cases m with
  | zero =>
    rw [show ((0 : ℕ) : ℤ) - 1 = -1 from rfl, BurnsideCochain.bracketPiece_neg_one,
      Submodule.map_bot, FilteredCohomology.coboundaries_zero, Submodule.mem_bot,
      Submodule.mem_bot, LinearEquiv.map_eq_zero_iff,
      map_eq_zero_iff _ (BurnsideCochain.toChain_injective (ZMod 2) e' 0)]
  | succ n =>
    rw [FilteredCohomology.coboundaries_succ, LinearMap.mem_range,
      show ((n + 1 : ℕ) : ℤ) - 1 = n by omega, Submodule.mem_map]
    constructor
    · rintro ⟨f, hf, hfc⟩
      refine ⟨(R.cellCoordinates τ n).symm (BurnsideCochain.ofChain (ZMod 2) e' n f),
        (R.cellCoordinates τ (n + 1)).injective ?_⟩
      refine (hd n _).trans (BurnsideCochain.toChain_injective (ZMod 2) e' (n + 1) ?_)
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        ← BurnsideCochain.differential_toChain (ZMod 2) e' hedge,
        BurnsideCochain.toChain_ofChain (ZMod 2) e' n hf, hfc]
    · rintro ⟨w, hw⟩
      refine ⟨BurnsideCochain.toChain (ZMod 2) e' n (R.cellCoordinates τ n w),
        BurnsideCochain.toChain_mem (ZMod 2) e' n _, ?_⟩
      rw [BurnsideCochain.differential_toChain (ZMod 2) e' hedge n]
      congr 1
      exact (hd n w).symm.trans ((congrArg (R.cellCoordinates τ (n + 1)) hw).trans
        (LinearEquiv.apply_symm_apply _ _))

include hedge hd in
/-- For coordinates of the cells, the cycles of height `m` map onto the cohomology of the space
in the degree `k + m`, with the boundaries as kernel. -/
theorem exists_cycleClass_of_coordinates (m : ℕ) :
    ∃ ψ : ↥(LinearMap.ker (differential (ZMod 2) D) ⊓ bracketPiece (ZMod 2) D (m : ℤ) q)
        →ₗ[ZMod 2] relativeCohomology (ZMod 2) R.realization.space.right (ZMod 2)
          {R.realization.space.pt} (k + m),
      Function.Surjective ψ ∧
      LinearMap.ker ψ =
        ((bracketPiece (ZMod 2) D ((m : ℤ) - 1) q).map (differential (ZMod 2) D)).comap
          (LinearMap.ker (differential (ZMod 2) D) ⊓ bracketPiece (ZMod 2) D (m : ℤ) q).subtype ∧
      ∀ a, R.skeletonRestriction (ZMod 2) (ZMod 2) (m + 1) (k + m) (ψ a) =
        CubePlus.restrictCohomologyMap (ZMod 2) (ZMod 2) R.diagram
          (Cube.isCofibreTriple_below _ m).isConvex (Cube.isCofibreTriple_below _ m).isConvex_right
          (Cube.isCofibreTriple_below _ m).isRestrictable_right (k + m)
          ((R.cellCoordinates τ m).symm (BurnsideCochain.ofChain (ZMod 2) e' m a.1)) := by
  let j₀ := (CubePlus.restrictCohomologyMap (ZMod 2) (ZMod 2) R.diagram
    (Cube.isCofibreTriple_below D.numCrossings m).isConvex
    (Cube.isCofibreTriple_below D.numCrossings m).isConvex_right
    (Cube.isCofibreTriple_below D.numCrossings m).isRestrictable_right (k + m)).comp
    ((R.cellCoordinates τ m).symm.toLinearMap.comp
      ((BurnsideCochain.ofChain (ZMod 2) e' m).comp
        (LinearMap.ker (differential (ZMod 2) D) ⊓ bracketPiece (ZMod 2) D (m : ℤ) q).subtype))
  let ι := R.skeletonRestriction (ZMod 2) (ZMod 2) (m + 1) (k + m)
  have hι : Function.Injective ι := R.injective_skeletonRestriction (ZMod 2) (ZMod 2) m
  have hmem : ∀ a, j₀ a ∈ LinearMap.range ι := fun a =>
    (R.exists_skeletonRestriction_eq_iff (ZMod 2) (ZMod 2) m _).2
      ((differential_toChain_eq_zero_iff R e' hedge τ hd m _).1 (by
        rw [LinearMap.comp_apply, Submodule.subtype_apply,
          BurnsideCochain.toChain_ofChain (ZMod 2) e' m a.2.2]
        exact a.2.1))
  let ψ := (LinearEquiv.ofInjective ι hι).symm.toLinearMap.comp (j₀.codRestrict _ hmem)
  have hψ : ∀ a, ι (ψ a) = j₀ a := fun a =>
    congrArg Subtype.val ((LinearEquiv.ofInjective ι hι).apply_symm_apply ⟨_, hmem a⟩)
  refine ⟨ψ, fun z => ?_, ?_, hψ⟩
  · obtain ⟨w, hw⟩ := R.surjective_levelMap (ZMod 2) (ZMod 2) m (ι z)
    refine ⟨⟨BurnsideCochain.toChain (ZMod 2) e' m (R.cellCoordinates τ m w),
      (differential_toChain_eq_zero_iff R e' hedge τ hd m _).2 ?_,
      BurnsideCochain.toChain_mem (ZMod 2) e' m _⟩, hι ((hψ _).trans ?_)⟩
    · rw [LinearEquiv.symm_apply_apply]
      exact (congrArg _ hw).trans
        ((R.exists_skeletonRestriction_eq_iff (ZMod 2) (ZMod 2) m _).1 ⟨z, rfl⟩)
    · refine Eq.trans (congrArg (CubePlus.restrictCohomologyMap (ZMod 2) (ZMod 2) R.diagram
        (Cube.isCofibreTriple_below D.numCrossings m).isConvex
        (Cube.isCofibreTriple_below D.numCrossings m).isConvex_right
        (Cube.isCofibreTriple_below D.numCrossings m).isRestrictable_right (k + m)) ?_) hw
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearEquiv.coe_coe, BurnsideCochain.ofChain_toChain, LinearEquiv.symm_apply_apply]
  · ext a
    rw [LinearMap.mem_ker, ← map_eq_zero_iff ι hι, hψ, Submodule.mem_comap,
      Submodule.subtype_apply, ← BurnsideCochain.toChain_ofChain (ZMod 2) e' m a.2.2,
      toChain_mem_boundaries_iff R e' hedge τ hd m, ← R.ker_levelMap (ZMod 2) (ZMod 2) m]
    rfl

end Chains

/-- For a height `m` of the bracket, the cycles of degree `q` map onto the cohomology of the
space of the realisation in the degree `k + m`, with the boundaries as kernel: the class of a
cycle is the one that its cochain represents. -/
theorem exists_cycleClass (he : IsGeneratorMatching D o {j} F e) (m : ℕ) {i' q : ℤ}
    (hi : i' = m)
    (hq : q = j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
      2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) :
    ∃ ψ : ↥(LinearMap.ker (differential (ZMod 2) D) ⊓ bracketPiece (ZMod 2) D i' q) →ₗ[ZMod 2]
        relativeCohomology (ZMod 2) R.realization.space.right (ZMod 2)
          {R.realization.space.pt} (k + m),
      Function.Surjective ψ ∧
      LinearMap.ker ψ = ((bracketPiece (ZMod 2) D (i' - 1) q).map (differential (ZMod 2) D)).comap
        (LinearMap.ker (differential (ZMod 2) D) ⊓ bracketPiece (ZMod 2) D i' q).subtype ∧
      ∀ a z, R.RepresentsCellular m (fun v x => a.1 ⟨v.1.vertex, (e v.1.vertex x).1⟩) z ↔
        ψ a = z := by
  subst hi
  have hiff : ∀ (s : D.State) (l : D.Circle s → Bool),
      (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ ({j} : Set ℤ) ↔
        (EnhancedState.mk s l).qDegree = q := by
    intro s l
    rw [Set.mem_singleton_iff]
    subst hq
    constructor <;> intro h <;> linarith
  obtain ⟨τ, hτ0, hτ⟩ := R.exists_vertexEquiv_sphere (ZMod 2) (ZMod 2)
    (fun s c => edgeSign (D := D) s c)
    (fun s c => by
      change (-1 : ℤ) ^ _ * (-1) ^ _ = 1
      rw [← mul_pow]; simp)
    fun s c c' hcc hc hc' => CubeCommutes.edgeSign_antisymm s hcc hc hc'
  obtain ⟨ψ, hs, hk, hψ⟩ := exists_cycleClass_of_coordinates R
    (fun s => (e s).trans (Equiv.subtypeEquivRight (hiff s))) he.1 τ
    (fun m x => R.vertexEquiv_cellularDifferential (ZMod 2) (ZMod 2) _ τ hτ m x) m
  refine ⟨ψ, hs, hk, fun a z => ?_⟩
  rw [R.representsCellular_iff τ (fun m v hv x z => hτ0 m v hv x _
      (fun a => by simp [SpatialRefinement.cellInclusion, SpatialRefinement.cellFamily_self]) z),
    ← (R.injective_skeletonRestriction (ZMod 2) (ZMod 2) m).eq_iff, hψ, eq_comm]
  rfl

/-- The degree of the cells over the vertices of weight `m` in the spectrum. -/
theorem degree_cellSpectrum_add (m : ℕ) {i : ℤ}
    (h : (m : ℤ) = i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) :
    ((k + m : ℕ) : ℤ) + (cellSpectrum o R).degree = i := by
  change ((k + m : ℕ) : ℤ) + (-(k : ℤ) + _) = i
  push_cast
  omega

/-- In one degree the cells induce one isomorphism, and every isomorphism with the property of
the cells is this one. -/
theorem exists_cellular_linearEquiv (he : IsGeneratorMatching D o {j} F e) (i : ℤ) :
    ∃ φ : (cellSpectrum o R).reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
        homology (ZMod 2) D o i j,
      ∀ (y : (cellSpectrum o R).reducedCohomology (ZMod 2) (ZMod 2) i) (b : homology (ZMod 2) D o i j),
        φ y = b ↔ ∃ a : ↥(LinearMap.ker (differential (ZMod 2) D) ⊓ bracketPiece (ZMod 2) D
            (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
            (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
              2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)),
          b = Submodule.Quotient.mk a ∧
            ∀ (m : ℕ) (hm : ((k + m : ℕ) : ℤ) + (cellSpectrum o R).degree = i),
              R.RepresentsCellular m (fun v x => a.1 ⟨v.1.vertex, (e v.1.vertex x).1⟩)
                (Topology.FormalSuspension.reducedCohomologyEquiv (ZMod 2) (ZMod 2)
                  (cellSpectrum o R) hm y) := by
  have hdeg : (cellSpectrum o R).degree =
      -(k : ℤ) + -((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ) :=
    rfl
  obtain hneg | ⟨m, hm⟩ :
      i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card < 0 ∨
        ∃ m : ℕ, (m : ℤ) =
          i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card := by
    by_cases h : i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card < 0
    · exact .inl h
    · exact .inr ⟨_, Int.toNat_of_nonneg (not_lt.1 h)⟩
  · have := BurnsideCochain.subsingleton_homology_of_add_neg (ZMod 2) D o j hneg
    obtain ⟨φ⟩ := IsSpectrum.nonempty_reducedCohomology_linearEquiv_homology (ZMod 2)
      (X := cellSpectrum o R) ⟨F, ⟨e, he⟩, k, R, rfl⟩ i (j := j)
    exact ⟨φ, fun y b => ⟨fun _ => ⟨0, Subsingleton.elim _ _, fun m hm => by omega⟩,
      fun _ => Subsingleton.elim _ _⟩⟩
  · obtain ⟨ψ, hs, hk, hψ⟩ := exists_cycleClass R he m hm.symm rfl
    let Θ := Topology.FormalSuspension.reducedCohomologyEquiv (ZMod 2) (ZMod 2) (cellSpectrum o R)
      (degree_cellSpectrum_add R m hm)
    let χ : homology (ZMod 2) D o i j ≃ₗ[ZMod 2] _ :=
      (Submodule.quotEquivOfEq _ _ hk.symm).trans (ψ.quotKerEquivOfSurjective hs)
    have hχ : ∀ a, χ (Submodule.Quotient.mk a) = ψ a := fun _ => rfl
    refine ⟨Θ.trans χ.symm, fun y b => ?_⟩
    refine Iff.trans (χ.symm_apply_eq (x := Θ y) (y := b)) ?_
    constructor
    · intro h
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      refine ⟨a, rfl, fun m' hm' => ?_⟩
      obtain rfl : m' = m := by omega
      exact (hψ a _).2 ((hχ a).symm.trans h.symm)
    · rintro ⟨a, rfl, ha⟩
      exact ((hψ a _).1 (ha m _)).symm.trans (hχ a).symm

/-- **The cells of a Khovanov spectrum induce exactly one identification** of its reduced
cohomology modulo 2 with Khovanov homology over `𝔽₂`. -/
theorem existsUnique_isCellularIdentification (he : IsGeneratorMatching D o {j} F e) :
    ∃! Φ : ∀ i : ℤ, (cellSpectrum o R).reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
        homology (ZMod 2) D o i j, IsCellularIdentification o R e Φ := by
  choose φ hφ using exists_cellular_linearEquiv R he
  refine ⟨φ, ⟨he, fun i y => (hφ i y _).1 rfl⟩, fun Φ hΦ => funext fun i => ?_⟩
  exact LinearEquiv.ext fun y => ((hφ i y _).2 (hΦ.2 i y)).symm

end KhovanovB
