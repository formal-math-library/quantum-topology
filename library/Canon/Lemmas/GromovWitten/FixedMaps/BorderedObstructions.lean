/-
The obstructions of the fixed maps with boundary as natural representations of the circle.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CentredObstructions
import Canon.Lemmas.GromovWitten.FixedMaps.CoverMaps
import Canon.Lemmas.GromovWitten.FixedMaps.JoinAction
import Canon.Lemmas.GromovWitten.FixedMaps.JoinDuality

/-!
# The circle on the obstructions of a map with discs

Let `u : (Σ, ∂Σ) → (X, L)` be a map to the resolved conifold and the brane of a torus knot that
consists of a closed stable map `f`, whose domain is put together along a numbered graph, and of
invariant discs.  The circle fixes `u` and acts on its obstructions, the cohomology group `H¹(Σ)`.

## Main definitions

* `GromovWitten.FixedMaps.JoinForm`: the differentials on `Σ`.
* `GromovWitten.FixedMaps.NaturalRealRepresentation.joinObstructions`
-/

open Complex Filter Matrix Metric RiemannSurface Set Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane FurtherNotions.TorusKnotBrane

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

section

variable {A : AssembledMap Γ m} {P Q : ℕ} {μ : Fin h → ℕ} (hP : 0 < P) (hQ : 0 < Q)
  (hμ : ∀ j, 0 < μ j) (ε : ℝ) {C C' : NodeCover A.map}

/-- The generator of the circle respects the restriction if only one of the open sets changes. -/
theorem joinObstructionGenerator_restrict_of (hC : C ≤ C')
    (h1 : C.fst = C'.fst ∨ C.snd = C'.snd) (x : JoinObstructions C P Q ε μ) :
    joinObstructionGenerator hP hQ hμ ε C' (JoinObstructions.restrict P Q ε μ hC x) =
      JoinObstructions.restrict P Q ε μ hC (joinObstructionGenerator hP hQ hμ ε C x) := by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h2 : (C.fst ∪ C.snd : Set A.map.curve.carrier) ⊆ C'.fst ∪ C'.snd :=
    union_subset_union (Finset.coe_subset.2 hC.1) (Finset.coe_subset.2 hC.2)
  have h3 := polarGenerator_sub_mem (P := P) (Q := Q) C'.finite_union C'.disjoint_union
    C.finite_union C.disjoint_union h2 p.1
  refine (Submodule.Quotient.eq _).2 ?_
  obtain h1 | h1 := h1
  · refine Submodule.mem_sup_right
      ⟨fun i => polarSections_mono (fun x hx => ?_) (h3 i), fun j => ?_⟩
    · exact hx.1.resolve_left fun h => hx.2 (.inl (h1 ▸ h))
    · exact Set.mem_of_eq_of_mem (sub_self _) (Submodule.zero_mem _)
  · refine Submodule.mem_sup_left ⟨fun i => polarSections_mono (fun x hx => ?_) (h3 i), fun j =>
      ⟨0, differentiableOn_const 0, fun z _ => ?_, fun i => ?_⟩⟩
    · exact hx.1.resolve_right fun h => hx.2 (.inr (h1 ▸ h))
    · exact sub_self _
    · exact (congrArg₂ (· - ·) (polarGenerator_apply_of_mem P Q _ _ _ i _ (.inr (C'.mark_mem j)))
        (polarGenerator_apply_of_mem P Q _ _ p.1 i _ (.inr (C.mark_mem j)))).trans (sub_zero 0)

/-- **The generator of the circle respects the restriction** to a finer cover. -/
theorem joinObstructionGenerator_restrict (hC : C ≤ C') (x : JoinObstructions C P Q ε μ) :
    joinObstructionGenerator hP hQ hμ ε C' (JoinObstructions.restrict P Q ε μ hC x) =
      JoinObstructions.restrict P Q ε μ hC (joinObstructionGenerator hP hQ hμ ε C x) := by
  let D : NodeCover A.map :=
    { C with
      fst := C'.fst
      disjoint := C'.disjoint.mono_right hC.2
      disjoint_fst := C'.disjoint_fst
      exists_mem_fst := C'.exists_mem_fst }
  have h1 : C ≤ D := ⟨hC.1, Finset.Subset.refl _⟩
  have h2 : D ≤ C' := ⟨Finset.Subset.refl _, hC.2⟩
  have h3 (y : JoinObstructions C P Q ε μ) : JoinObstructions.restrict P Q ε μ hC y =
      JoinObstructions.restrict P Q ε μ h2 (JoinObstructions.restrict P Q ε μ h1 y) := by
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rfl
  rw [h3, h3, joinObstructionGenerator_restrict_of hP hQ hμ ε h2 (.inl rfl),
    joinObstructionGenerator_restrict_of hP hQ hμ ε h1 (.inr rfl)]

/-- **The generator of the circle respects isomorphisms.** -/
theorem joinObstructionGenerator_pull {A' : AssembledMap Γ m} (J : A.Iso A')
    (x : JoinObstructions (J.isIso.mapCover C) P Q ε μ) :
    joinObstructionGenerator hP hQ hμ ε C (J.isIso.pullObstructions P Q ε μ C x) =
      J.isIso.pullObstructions P Q ε μ C (joinObstructionGenerator hP hQ hμ ε _ x) := by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine congrArg Submodule.Quotient.mk (Prod.ext (funext fun i => Subtype.ext (funext₂ fun b y =>
    congrArg (I * ·) ?_)) rfl)
  have h1 : y ∈ (C.fst ∪ C.snd : Set A.map.curve.carrier) ↔ J.domain.toEquiv y ∈
      ((J.isIso.mapCover C).fst ∪ (J.isIso.mapCover C).snd : Set A'.map.curve.carrier) := by
    rw [← mem_preimage, preimage_union, J.isIso.preimage_fst_mapCover,
      J.isIso.preimage_snd_mapCover]
  have hd := A.map.mdifferentiable
  have hd' := A'.map.mdifferentiable
  have hξ := A.isTorusField (-(P + Q))
  have hξ' := A'.isTorusField (-(P + Q))
  have hJ : A'.map.toFun (J.domain.toEquiv y) = A.map.toFun y := J.isIso.2.2 y
  by_cases hb : A.map.toFun y = framePole b
  · exact (((Subtype.prop (polarAction hd C.finite_union C.disjoint_union hξ _ _ _)).1 b y).2
      hb).trans (((Subtype.prop (polarAction hd' _ _ hξ' _ _ (p.1 i))).1 b _).2
        (hJ.trans hb)).symm
  by_cases hy : y ∈ (C.fst ∪ C.snd : Set A.map.curve.carrier)
  · exact (polarAction_apply_of_mem hd _ _ hξ _ _ b hy).trans
      (polarAction_apply_of_mem hd' _ _ hξ' _ (p.1 i) b (h1.1 hy)).symm
  · have hY : Nonempty A.map.curve.carrier := ⟨y⟩
    have hb' := hJ.trans_ne hb
    refine (polarAction_apply hd _ _ hξ _ _ hy hb).trans (Eq.trans ?_
      (polarAction_apply hd' _ _ hξ' _ (p.1 i) (mt h1.2 hy) hb').symm)
    rw [← J.tensorMap_torusField]
    exact congrArg (frameWeight _ _ _ b * _ - ·) (fieldDerivative_tensorMap
      J.domain.mdifferentiable_toFun J.isOpenEmbedding (A'.isRotation _).mem.1
      ((((p.1 i).2.1 b _).1 hb').2 (mt h1.2 hy)))

end

/-! ### The pairing with differentials -/

/-- A **differential on `Σ`** with values in `u^*T^*X`.  On the closed part it may have simple poles
at the discs.  On a disc we describe it by the sums of its residues, as a functional on the sections
over the punctured disc: it vanishes on the sections with boundary values tangent to the brane, and
its residue at the centre is opposite to that of the differential on the closed part. -/
structure JoinForm (F : StableMap g (h + n) d) (P Q : ℕ) (ε : ℝ) (μ : Fin h → ℕ) where
  /-- The differential on the closed part. -/
  closed : F.centredForms (centreLine P Q)
  /-- The functionals of the discs. -/
  disc : Fin h → puncturedSections →ₗ[ℝ] ℂ
  disc_boundary : ∀ j, ∀ s ∈ (boundarySections P Q ε (μ j)).toSubmodule, disc j s = 0
  disc_interior : ∀ j, ∀ s : (interiorSections P Q (μ j)).toSubmodule,
    disc j s = -(F.discResidue j closed.1 ⬝ᵥ centreValue P Q (μ j) s)

section

variable {A : AssembledMap Γ m} {P Q : ℕ} {μ : Fin h → ℕ} {ε : ℝ}

/-- The **pairing of the obstructions with a differential**: the sum of the residues of the
products. -/
def JoinForm.pairing (θ : JoinForm A.map P Q ε μ) (C : NodeCover A.map) :
    JoinObstructions C P Q ε μ →ₗ[ℝ] ℂ :=
  Submodule.liftQ _ (((LinearMap.applyₗ θ.closed ∘ₗ closedPairing C _).restrictScalars ℝ).coprod
    (LinearMap.lsum ℝ _ ℝ θ.disc)) <| by
      have h0 (p : OverlapSections C) : LinearMap.lsum ℝ _ ℝ θ.disc p.2 =
          ∑ j, θ.disc j (p.2 j) := by
        simp [LinearMap.lsum_apply]
      refine sup_le (fun p hp => LinearMap.mem_ker.2 ?_) fun p hp => LinearMap.mem_ker.2 ?_
      · have h1 := (LinearMap.congr_fun (closedPairing_of_mem_fst (V := centreLine P Q) C
          (fun j => A.toFun_discMarks ⟨j, rfl⟩) hp.1) θ.closed).trans
            (A.map.discResidues_apply θ.closed.1 _)
        refine (congrArg₂ (· + ·) h1 (h0 p)).trans (Finset.sum_add_distrib.symm.trans
          (Finset.sum_eq_zero fun j _ => ?_))
        obtain ⟨G, hG, hs, h2⟩ := hp.2 j
        rw [θ.disc_interior j ⟨p.2 j, G, hG, hs⟩, centreValue_eq hG hs, add_neg_eq_zero]
        exact congrArg _ (funext fun i => (h2 i.rev).trans (congrArg (G 0) i.rev_rev))
      · exact (congrArg₂ (· + ·) (LinearMap.congr_fun (closedPairing_of_mem_snd C hp.1) θ.closed)
          ((h0 p).trans (Finset.sum_eq_zero fun j _ => θ.disc_boundary j _ (hp.2 j)))).trans
            (add_zero 0)

end

variable {P Q : ℕ} {μ : Fin h → ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j) (ε : ℝ)

local instance (F : StableMap g (h + n) d) (C : NodeCover F) :
    AddCommGroup (JoinObstructions C P Q ε μ) :=
  Submodule.Quotient.addCommGroup _

/-- The generator of the circle on the cohomology group `H¹(Σ)`. -/
def joinClassesGenerator (A : AssembledMap Γ m) : Module.End ℝ (joinClasses A.map P Q ε μ) :=
  LinearMap.restrict (LinearMap.pi fun C : NodeCover A.map =>
    joinObstructionGenerator hP hQ hμ ε C ∘ₗ LinearMap.proj C) fun x hx C C' hC =>
      (joinObstructionGenerator_restrict hP hQ hμ ε hC (x C)).symm.trans
        (congrArg (joinObstructionGenerator hP hQ hμ ε C') (hx C C' hC))

/-- **The obstructions of a map with discs** as a natural representation of the circle: the
cohomology groups `H¹(Σ)` of the sections of `u^*TX` with boundary values tangent to the brane.
Classes converge when their pairings with converging differentials on `Σ` do so. -/
def NaturalRealRepresentation.joinObstructions : NaturalRealRepresentation Γ m where
  space A := joinClasses A.map P Q ε μ
  generator A := joinClassesGenerator hP hQ hμ ε A
  map I := I.symm.isIso.pullClasses P Q ε μ
  map_generator I x := Subtype.ext <| funext fun C => by
    exact (joinObstructionGenerator_pull hP hQ hμ ε I.symm (x.1 _)).symm
  TendsTo {A D} φ x x₀ := ∀ ψ : ℕ → ℕ, StrictMono ψ →
    ∀ (θ : ∀ k, JoinForm (D (ψ k)).map P Q ε μ) (θ₀ : JoinForm A.map P Q ε μ),
      TendsToDiscForm (fun v k => φ v (ψ k)) (fun k => (θ k).closed.1) θ₀.closed.1 →
        (∀ j s, Tendsto (fun k => (θ k).disc j s) atTop (𝓝 (θ₀.disc j s))) →
          ∀ (C : ∀ k, NodeCover (D (ψ k)).map) (C₀ : NodeCover A.map),
            Tendsto (fun k => (θ k).pairing (C k) ((x (ψ k)).1 (C k))) atTop
              (𝓝 (θ₀.pairing C₀ (x₀.1 C₀)))

end GromovWitten.FixedMaps
