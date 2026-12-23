/-
The foam homology of a drawn link over a field, by cycles of labelled states.
-/
import Canon.Bridge.Proofs.KhRTwo.Clauses.FoamReading
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CastStates
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.StateClasses

/-!
# Classes of foams over a field
-/

noncomputable section

open CategoryTheory FoamCat GlFoam
open scoped TensorProduct
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkCobordism (drawnBracket)
open Canon.LinkHomology
open FurtherProofs.LasagnaAlgebra (mirrorCobordism)

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable (k : Type) [Field k] {X : DrawnLink}
  {φ : ∀ i, X.diagram.Chain 2 ℤ i →+ MirrorChains X} (hφ : IsComparison X φ)

/-- The comparison at `x₁ = x₂ = 0`, with integral scalars. -/
def reducedLinear (i : ℤ) : X.diagram.ReducedChain 2 ℤ i →ₗ[ℤ] MirrorChains X :=
  { reducedStates hφ i with
    map_smul' := fun n x => by simp }

/-- The comparison at `x₁ = x₂ = 0` over the field `k`. -/
def specialStates (i : ℤ) :
    X.diagram.SpecialChain 2 ℤ k i →ₗ[k] Chains k (mirrorDrawn X).diagram :=
  (castStates k _ ∘ₗ reducedLinear hφ i).liftBaseChange k

theorem specialStates_tmul (i : ℤ) (c : k) (q : X.diagram.ReducedChain 2 ℤ i) :
    specialStates k hφ i (c ⊗ₜ q) = c • castStates k _ (reducedStates hφ i q) :=
  rfl

/-- It is injective. -/
theorem specialStates_injective [CharZero k] (i : ℤ) :
    Function.Injective (specialStates k hφ i) := by
  have h : specialStates k hφ i = (TensorProduct.piScalarRight ℤ k k
      (KhovanovGenerator (mirrorDrawn X).diagram.toUnorientedDiagram)).toLinearMap ∘ₗ
        (reducedLinear hφ i).baseChange k := by
    refine TensorProduct.AlgebraTensorModule.ext fun c q => funext fun g => ?_
    refine (mul_comm _ _).trans ?_
    simp [reducedLinear]
  rw [h, LinearMap.coe_comp]
  exact (LinearEquiv.injective _).comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := k) _ (reducedStates_injective hφ))

/-- It respects the differentials. -/
theorem khovanovDifferential_specialStates {i i' : ℤ} (h : i + 1 = i')
    (x : X.diagram.SpecialChain 2 ℤ k i) :
    khovanovDifferential k (mirrorDrawn X).diagram (specialStates k hφ i x) =
      specialStates k hφ i' (X.diagram.specialDifferential 2 ℤ k i i' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c q =>
    rw [specialStates_tmul, map_smul, khovanovDifferential_castStates,
      khovanovDifferential_reducedStates hφ h]
    rfl

/-- The chains of one degree correspond. -/
theorem map_specialStates (i j : ℤ) :
    (X.diagram.specialPart 2 ℤ k i j).map (specialStates k hφ i) =
      khovanovChains k (mirrorDrawn X).diagram i (-j) := by
  have hspan : X.diagram.specialPart 2 ℤ k i j = Submodule.span k
      ((fun q => (1 : k) ⊗ₜ[ℤ] q) '' (reducedPart X i j : Set (X.diagram.ReducedChain 2 ℤ i))) :=
    Submodule.baseChange_eq_span _ _
  rw [hspan, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
  · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ g hg
    rw [specialStates_tmul, one_smul, castStates_apply, (mem_reducedPart_iff hφ).1 hq g hg,
      Int.cast_zero]
  · classical
    have hsum : v = ∑ g, v g • (Pi.single g 1 : Chains k (mirrorDrawn X).diagram) := by
      funext g
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun g _ => ?_
    by_cases hg : g.homologicalDegree = i ∧ g.quantumDegree = -j
    swap
    · rw [hv g hg, zero_smul]
      exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hs : (Pi.single g 1 : MirrorChains X) ∈
        khovanovChains ℤ (mirrorDrawn X).diagram i (-j) := fun g' hg' =>
      Pi.single_eq_of_ne (fun e : g' = g => hg' (by rw [e]; exact hg)) _
    obtain ⟨q, hq⟩ := exists_reducedStates_eq hφ fun g hg => hs g fun h => hg h.1
    refine ⟨1 ⊗ₜ q, ⟨q, (mem_reducedPart_iff hφ).2 (hq ▸ hs), rfl⟩, ?_⟩
    rw [specialStates_tmul, one_smul, hq]
    funext g'
    rw [castStates_apply]
    by_cases h : g' = g
    · subst h
      simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Int.cast_zero]

/-- The classes of foams of one bidegree as classes of labelled states. -/
def partClass (i j : ℤ) : (X.diagram.specialHomology 2 ℤ k i j : Type) →ₗ[k]
    StateClasses k (mirrorDrawn X).diagram :=
  Submodule.liftQ _ (Submodule.mkQ _ ∘ₗ specialStates k hφ i ∘ₗ Submodule.subtype _) <| by
    rintro x ⟨y, -, e⟩
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨specialStates k hφ (i - 1) y, ?_⟩
    rw [khovanovDifferential_specialStates k hφ (sub_add_cancel i 1), e]
    rfl

theorem partClass_mk {i j : ℤ} (x) : partClass k hφ i j (Submodule.Quotient.mk x) =
    Submodule.Quotient.mk (specialStates k hφ i x.1) :=
  rfl

variable [CharZero k]

/-- It is injective. -/
theorem partClass_injective (i j : ℤ) : Function.Injective (partClass k hφ i j) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  rw [partClass_mk, Submodule.Quotient.mk_eq_zero] at hξ
  obtain ⟨u, hu, e⟩ := exists_mem_khovanovChains_of_mem_range
    (Canon.LinkHomology.isPlanar_diagram (mirrorDrawn X))
    (map_specialStates k hφ i j ▸ Submodule.mem_map_of_mem x.2.1) hξ
  obtain ⟨y, hy, rfl⟩ : u ∈ (X.diagram.specialPart 2 ℤ k (i - 1) j).map
      (specialStates k hφ (i - 1)) := map_specialStates k hφ (i - 1) j ▸ hu
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨y, hy, specialStates_injective k hφ i ?_⟩
  rw [← khovanovDifferential_specialStates k hφ (sub_add_cancel i 1), e]
  rfl

/-- Its image are the classes of one bidegree. -/
theorem range_partClass (i j : ℤ) : LinearMap.range (partClass k hφ i j) =
    cycleClasses k (mirrorDrawn X).diagram i (-j) := by
  ext v
  constructor
  · rintro ⟨ξ, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
    refine ⟨specialStates k hφ i x.1,
      ⟨map_specialStates k hφ i j ▸ Submodule.mem_map_of_mem x.2.1, ?_⟩, rfl⟩
    show khovanovDifferential k _ (specialStates k hφ i x.1) = 0
    rw [khovanovDifferential_specialStates k hφ rfl, LinearMap.mem_ker.1 x.2.2, map_zero]
  · rintro ⟨z, ⟨hz, hd⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ : z ∈ (X.diagram.specialPart 2 ℤ k i j).map (specialStates k hφ i) :=
      map_specialStates k hφ i j ▸ hz
    refine ⟨Submodule.Quotient.mk ⟨x, hx, specialStates_injective k hφ (i + 1) ?_⟩, rfl⟩
    rw [map_zero, ← khovanovDifferential_specialStates k hφ rfl]
    exact hd

/-! ### Formal maps -/

variable {Y : DrawnLink} {φ' : ∀ i, Y.diagram.Chain 2 ℤ i →+ MirrorChains Y} {d : ℤ}
  {S : Knot.LinkCobordism X.link Y.link} {F : GradedChainMap 2 X.diagram Y.diagram d}

/-- The map of classes of a formal map. -/
abbrev formalClassMap {Z W : Canon.DrawnDiagram} (ψ : drawnBracket Z ⟶ drawnBracket W) :
    StateClasses k Z.diagram →ₗ[k] StateClasses k W.diagram :=
  stateClassMap (formalChains k ψ) (formalChains_comm ψ (isPlanar_diagram Z) (isPlanar_diagram W))

variable {hφ}

/-- On the class of a reduced cycle foam maps that agree with a formal map act as it does. -/
theorem partClass_bidegreeMap_mk {hφ' : IsComparison Y φ'}
    {ψ : drawnBracket (mirrorDrawn X) ⟶ drawnBracket (mirrorDrawn Y)} {ε : ℤˣ} {m : ℤ} (hm : m ≠ 0)
    {i j : ℤ} (q : reducedCycles X i j) (q' : reducedCycles Y i (j + d)) (x : X.diagram.Chain 2 ℤ i)
    (hx : q.1 = Submodule.Quotient.mk x) (hx' : q'.1 = Submodule.Quotient.mk (F.toFun i x))
    (h : khovanovDifferential ℤ (mirrorDrawn X).diagram (φ i x) = 0 →
      m • (φ' i (F.toFun i x) - (ε : ℤ) • formalChains ℤ ψ (φ i x)) ∈
        LinearMap.range (khovanovDifferential ℤ (mirrorDrawn Y).diagram)) :
    partClass k hφ' i (j + d) (F.bidegreeMap k i j
        (Submodule.Quotient.mk ⟨1 ⊗ₜ q.1, FlatClasses.tmul_mem q.2 1⟩)) =
      (ε : ℤ) • formalClassMap k ψ (partClass k hφ i j
        (Submodule.Quotient.mk ⟨1 ⊗ₜ q.1, FlatClasses.tmul_mem q.2 1⟩)) := by
  have hd : khovanovDifferential ℤ (mirrorDrawn X).diagram (reducedStates hφ i q.1) = 0 :=
    (khovanovDifferential_reducedStates hφ rfl q.1).trans
      ((congrArg (reducedStates hφ (i + 1)) q.2.2).trans (map_zero _))
  have hx₁ : reducedStates hφ i q.1 = φ i x := congrArg (reducedStates hφ i) hx
  have hx₂ : reducedStates hφ' i q'.1 = φ' i (F.toFun i x) := congrArg (reducedStates hφ' i) hx'
  obtain ⟨w, hw⟩ := h (hx₁ ▸ hd)
  rw [← hx₁, ← hx₂] at hw
  have hm' : (m : k) ≠ 0 := Int.cast_ne_zero.2 hm
  have key : (m : k) • (castStates k _ (reducedStates hφ' i q'.1) -
      (ε : ℤ) • formalChains k ψ (castStates k _ (reducedStates hφ i q.1))) =
        khovanovDifferential k _ (castStates k _ w) := by
    rw [khovanovDifferential_castStates, hw, formalChains_castStates, map_smul, map_sub, map_smul,
      Int.cast_smul_eq_zsmul]
  have hmk : ∀ {Z : DrawnLink} {χ : ∀ i, Z.diagram.Chain 2 ℤ i →+ MirrorChains Z}
      (hχ : IsComparison Z χ) {j : ℤ} (q : reducedCycles Z i j), partClass k hχ i j
        (Submodule.Quotient.mk ⟨1 ⊗ₜ q.1, FlatClasses.tmul_mem q.2 1⟩) =
          Submodule.Quotient.mk (castStates k _ (reducedStates hχ i q.1)) := fun hχ _ q =>
    congrArg Submodule.Quotient.mk (one_smul k _)
  refine (congrArg (partClass k hφ' i (j + d)) (bidegreeMap_mk k q q' x hx hx')).trans
    ((hmk hφ' q').trans (Eq.trans ?_ (congrArg
      (fun u => (ε : ℤ) • formalClassMap k ψ u) (hmk hφ q)).symm))
  refine (Submodule.Quotient.eq _).2 (?_ : castStates k _ (reducedStates hφ' i q'.1) -
    (ε : ℤ) • formalChains k ψ (castStates k _ (reducedStates hφ i q.1)) ∈ _)
  rw [← inv_smul_smul₀ hm' (_ - _), key]
  exact Submodule.smul_mem _ _ ⟨_, rfl⟩

omit [CharZero k] in
/-- Linear maps that agree on the classes of integral cycles of foams are equal. -/
theorem specialHomology_ext [Module.Flat ℤ k] {W : Type*} [AddCommGroup W] [Module k W] {i j : ℤ}
    {f g : (X.diagram.specialHomology 2 ℤ k i j : Type) →ₗ[k] W}
    (h : ∀ q : reducedCycles X i j,
      f (Submodule.Quotient.mk ⟨1 ⊗ₜ q.1, FlatClasses.tmul_mem q.2 1⟩) =
        g (Submodule.Quotient.mk ⟨1 ⊗ₜ q.1, FlatClasses.tmul_mem q.2 1⟩)) : f = g :=
  FlatClasses.hom_ext (g := reducedMap X i (i + 1)) (P := reducedPart X i j) h

/-- **Foam maps that agree with a cobordism** act on classes by every formal value of its mirror
image, up to one sign. -/
theorem exists_sign_partClass (hF : Agrees S F) (hφ' : IsComparison Y φ')
    {ψ : drawnBracket (mirrorDrawn X) ⟶ drawnBracket (mirrorDrawn Y)}
    (hψ : (mirrorCobordism S).toSlab.IsFormalValue (mirrorRecord X).frame.toDrawing
      (mirrorRecord Y).frame.toDrawing ((toKobUpToSign ℤ).map ψ)) :
    ∃ ε : ℤˣ, ∀ i j, partClass k hφ' i (j + d) ∘ₗ F.bidegreeMap k i j =
      (ε : ℤ) • (formalClassMap k ψ ∘ₗ partClass k hφ i j) := by
  obtain ⟨ε, m, hm, h⟩ := hF.agreesUnder hφ hφ' hψ
  refine ⟨ε, fun i j => ?_⟩
  choose q' x hx hx' using exists_reducedCycles_map (i := i) (j := j) F
  have e := fun q => partClass_bidegreeMap_mk (hφ := hφ) (hφ' := hφ') (F := F) (ψ := ψ)
    (ε := ε) k hm q (q' q) (x q) (hx q) (hx' q) (h i (x q))
  exact specialHomology_ext k fun q => e q

end KhRTwo

end
