/-
The exact triangle of the involutive homologies of the three flavours.
-/
import Canon.Lemmas.FloerTheory.LevelMap.Restriction
import Canon.Lemmas.HeegaardFloer.Involutive.CoefficientMap
import Canon.Lemmas.HeegaardFloer.Involutive.Invariance
import Canon.Lemmas.HeegaardFloer.Involutive.Levels
import Canon.Lemmas.HeegaardFloer.Involutive.TowerEnds
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionFlavours.MinusMaps
import Mathlib.Algebra.FiveLemma

/-!
# The involutive homologies of the three flavours

An endomorphism `ι` of the minus complex of counts on finitely many generators induces one of each
flavour, and the involutive homologies of the flavours form an exact triangle
`HFI⁻ → HFI^∞ → HFI⁺ → HFI⁻`.  On `HFI^∞` the variable `U` is invertible, and each class of `HFI⁺`
is killed by a power of it, so that `HFI^∞` is the localisation of `HFI⁻` at `U`.

## Main results

* `HeegaardFloer.InvolutiveCone.exists_exact_levels`: the exact triangle.
* `HeegaardFloer.InvolutiveCone.exists_localized_equiv_infinity`: **the localisation of `HFI⁻` at
  `U` is `HFI^∞`**, and its submodule `Q L` is the image of `Q` on `HFI^∞`.
-/

open scoped Polynomial
open Polynomial

namespace HeegaardFloer.InvolutiveCone

open Involutive PolynomialHomology FloerAnalysis.PolynomialHomology LocalMap
open KnotFloer (IsHomogeneous)

section ShortExact

variable {B B' B'' : Type*} {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)}
  {U' δ' ι' : Module.End (ZMod 2) (B' →₀ ZMod 2)}
  {U'' δ'' ι'' : Module.End (ZMod 2) (B'' →₀ ZMod 2)}
  {gr : B → ℤ} {gr' : B' → ℤ} {gr'' : B'' → ℤ}

/-- The map of cones of a map that commutes with the maps `ι`. -/
theorem coneMap_differential_zero {f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    (hδ : ∀ v, f (δ v) = δ' (f v)) (hι : ∀ v, f (ι v) = ι' (f v)) (z : B ⊕ B →₀ ZMod 2) :
    coneMap f 0 (differential δ ι z) = differential δ' ι' (coneMap f 0 z) :=
  coneMap_differential hδ (fun v => by simp [hι, ZModModule.add_self]) z

/-- The cones of a split short exact sequence of complexes with maps `ι`. -/
theorem exists_exact_cone (h : Commute U δ) (hι : Commute U ι) (h' : Commute U' δ')
    (hι' : Commute U' ι') (h'' : Commute U'' δ'') (hι'' : Commute U'' ι'')
    (hd : δ' * δ' = 0) (hc : ι' * δ' = δ' * ι')
    {j : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)} {π : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B'' →₀ ZMod 2)}
    {s : (B'' →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)} {r : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)}
    (hjδ : ∀ v, j (δ v) = δ' (j v)) (hπδ : ∀ v, π (δ' v) = δ'' (π v))
    (hjU : ∀ v, j (U v) = U' (j v)) (hπU : ∀ v, π (U' v) = U'' (π v))
    (hjι : ∀ v, j (ι v) = ι' (j v)) (hπι : ∀ v, π (ι' v) = ι'' (π v))
    (hrj : ∀ v, r (j v) = v) (hπj : ∀ v, π (j v) = 0) (hπs : ∀ v, π (s v) = v)
    (hsplit : ∀ v, j (r v) + s (π v) = v)
    (hj : IsHomogeneous gr gr' 0 j) (hπ : IsHomogeneous gr' gr'' 0 π) :
    ∃ (i : homology U δ ι →ₗ[(ZMod 2)[X]] homology U' δ' ι')
      (p : homology U' δ' ι' →ₗ[(ZMod 2)[X]] homology U'' δ'' ι'')
      (k : homology U'' δ'' ι'' →ₗ[(ZMod 2)[X]] homology U δ ι),
      Function.Exact i p ∧ Function.Exact p k ∧ Function.Exact k i ∧
      (∀ v, i (qMap U δ ι v) = qMap U' δ' ι' (i v)) ∧
      (∀ v, p (qMap U' δ' ι' v) = qMap U'' δ'' ι'' (p v)) ∧
      (∀ l, ∀ v ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) l,
        i v ∈ homologyPiece (coneU U') (differential δ' ι') (grading gr') l) ∧
      (∀ l, ∀ v ∈ homologyPiece (coneU U') (differential δ' ι') (grading gr') l,
        p v ∈ homologyPiece (coneU U'') (differential δ'' ι'') (grading gr'') l) ∧
      ∀ z hz, ∃ hz', i (cycleClass (Cone.commute h hι) z hz) =
        cycleClass (Cone.commute h' hι') (coneMap j 0 z) hz' := by
  have hC := Cone.commute h hι
  have hC' := Cone.commute h' hι'
  have hC'' := Cone.commute h'' hι''
  obtain ⟨i, p, k, h₁, h₂, h₃, hi, hp⟩ := exists_exact hC hC' hC'' (coneMap j 0) (coneMap π 0)
    (coneMap s 0) (coneMap r 0) (LinearMap.congr_fun (Cone.differential_mul_self hd hc))
    (coneMap_differential_zero hjδ hjι) (coneMap_differential_zero hπδ hπι)
    (coneMap_coneU hjU (by simp)) (coneMap_coneU hπU (by simp))
    (fun v => by obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add v; simp [coneMap_apply, hrj])
    (fun v => by obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add v; simp [coneMap_apply, hπj])
    (fun v => by obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add v; simp [coneMap_apply, hπs])
    (fun v => by
      obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add v
      simp only [coneMap_apply, LinearMap.zero_apply, add_zero]
      rw [add_add_add_comm, ← map_add, ← map_add, hsplit, hsplit])
  refine ⟨i, p, k, h₁, h₂, h₃, fun v => ?_, fun v => ?_, fun l v hv => ?_, fun l v hv => ?_,
    fun z hz => ⟨_, hi z hz⟩⟩
  · obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq hC v
    rw [Cone.qMap_cycleClass, hi, hi, Cone.qMap_cycleClass]
    exact cycleClass_eq hC' (by rw [coneMap_coneQ, sub_self]; exact zero_mem _)
  · obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq hC' v
    rw [Cone.qMap_cycleClass, hp, hp, Cone.qMap_cycleClass]
    exact cycleClass_eq hC'' (by rw [coneMap_coneQ, sub_self]; exact zero_mem _)
  · obtain ⟨z, hz, hs, rfl⟩ := exists_of_mem_piece hC hv
    rw [hi]
    exact cycleClass_mem_piece hC' (by
      simpa using Cone.map_mem_supported
        (isHomogeneous_coneMap hj fun _ _ h => absurd h (by simp)) hs)
  · obtain ⟨z, hz, hs, rfl⟩ := exists_of_mem_piece hC' hv
    rw [hp]
    exact cycleClass_mem_piece hC'' (by
      simpa using Cone.map_mem_supported
        (isHomogeneous_coneMap hπ fun _ _ h => absurd h (by simp)) hs)

end ShortExact

section Levels

open FloerAnalysis FloerAnalysis.FlavourLevels
open FurtherProofs.FloerNaturality
open FloerTheory.LevelMap

variable {G : Type*}

/-- On the levels of a flavour `U` commutes with the differential. -/
private theorem commute_lowerLevel_flavour [Finite G] {c : G → G → ℤ → ZMod 2} (f : Flavour)
    (hc : HasFiniteSupport c) :
    Commute (lowerLevel (ZMod 2) G f.levels) (levelDifferential c f.levels) := by
  refine LinearMap.ext fun v => ?_
  change lowerLevel (ZMod 2) G f.levels (levelMap c f.levels v) =
    levelMap c f.levels (lowerLevel (ZMod 2) G f.levels v)
  exact lowerLevel_levelMap f (hc.isSummable _) hc.neg v

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_coordinate {G : Type*} {L L' : Set ℤ} (e : ℤ)
    (v : G × L →₀ ZMod 2) (x : G) (k : L') :
    levelShift (ZMod 2) G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  first
  | exact levelShift_apply ..
  | induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
    | single p r =>
      obtain ⟨u, i⟩ := p
      simp only [levelShift, Finsupp.linearCombination_single]
      by_cases hi : (i : ℤ) + e ∈ L'
      · rw [dif_pos hi, Finsupp.smul_single, smul_eq_mul, mul_one]
        by_cases hk : (k : ℤ) - e ∈ L
        · rw [dif_pos hk, Finsupp.single_apply, Finsupp.single_apply]
          refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
          · have h₁ : u = x := congrArg Prod.fst h
            have h₂ : (i : ℤ) + e = k := congrArg (fun q : G × L' => (q.2 : ℤ)) h
            exact Prod.ext h₁ (Subtype.ext (show (i : ℤ) = k - e by omega))
          · have h₁ : u = x := congrArg Prod.fst h
            have h₂ : (i : ℤ) = k - e := congrArg (fun q : G × L => (q.2 : ℤ)) h
            exact Prod.ext h₁ (Subtype.ext (show (i : ℤ) + e = k by omega))
        · rw [dif_neg hk, Finsupp.single_apply, if_neg]
          intro h
          have h₂ : (i : ℤ) + e = k := congrArg (fun q : G × L' => (q.2 : ℤ)) h
          have h₃ : (k : ℤ) - e = i := by omega
          exact hk (by rw [h₃]; exact i.2)
      · rw [dif_neg hi, smul_zero]
        by_cases hk : (k : ℤ) - e ∈ L
        · rw [dif_pos hk, Finsupp.single_apply, if_neg]
          · rfl
          · intro h
            have h₂ : (i : ℤ) = k - e := congrArg (fun q : G × L => (q.2 : ℤ)) h
            have h₃ : (i : ℤ) + e = k := by omega
            exact hi (by rw [h₃]; exact k.2)
        · rw [dif_neg hk]
          rfl

/-- A coordinate of a shifted chain that comes from a level of the source. -/
private theorem levelShift_of_mem {G : Type*} {L L' : Set ℤ} {e i k : ℤ}
    {v : G × L →₀ ZMod 2} {x : G} {hk : k ∈ L'} (hi : i ∈ L) (h : i + e = k) :
    levelShift (ZMod 2) G e L L' v (x, ⟨k, hk⟩) = v (x, ⟨i, hi⟩) := by
  obtain rfl : i = k - e := by omega
  exact (levelShift_coordinate e v x ⟨k, hk⟩).trans (dif_pos hi)

/-- A coordinate of a shifted chain that comes from no level of the source. -/
private theorem levelShift_of_notMem {G : Type*} {L L' : Set ℤ} {e i k : ℤ}
    {v : G × L →₀ ZMod 2} {x : G} {hk : k ∈ L'} (hi : i ∉ L) (h : i + e = k) :
    levelShift (ZMod 2) G e L L' v (x, ⟨k, hk⟩) = 0 := by
  obtain rfl : i = k - e := by omega
  exact (levelShift_coordinate e v x ⟨k, hk⟩).trans (dif_neg hi)

/-- The variable `U` lowers the level by one. -/
private theorem lowerLevel_eq_levelShift {G : Type*} (L : Set ℤ) :
    lowerLevel (ZMod 2) G L = levelShift (ZMod 2) G (-1) L L := by
  first
  | rfl
  | exact Finsupp.lhom_ext fun p r => by
      simp only [lowerLevel, levelShift, Finsupp.linearCombination_single, sub_eq_add_neg]

/-- A map between levels that keeps the level keeps the degree. -/
theorem isHomogeneous_levelShift (M : G → ℤ) (L L' : Set ℤ) :
    IsHomogeneous (levelDegree M) (levelDegree M) 0 (levelShift (ZMod 2) G 0 L L') := by
  classical
  rintro ⟨x, i⟩ ⟨y, k⟩ hq
  rw [Finsupp.mem_support_iff] at hq
  simp only [levelShift, Finsupp.linearCombination_single, one_smul] at hq
  split_ifs at hq with h
  · rw [Finsupp.single_apply, ne_eq, ite_eq_right_iff, not_forall] at hq
    obtain ⟨e, -⟩ := hq
    obtain rfl : x = y := congrArg Prod.fst e
    have e₂ : (i : ℤ) + 0 = k := congrArg (fun p : G × L' => (p.2 : ℤ)) e
    simp only [levelDegree]
    omega
  · exact absurd rfl hq

variable [Finite G] {c : G → G → ℤ → ZMod 2} (hc : HasFiniteSupport c)
  {ι : Module.End (ZMod 2) (G × Flavour.minus.levels →₀ ZMod 2)}
  (hι : IsEquivariantChainMap (lowerLevel (ZMod 2) G Flavour.minus.levels)
    (levelDifferential c Flavour.minus.levels) (lowerLevel (ZMod 2) G Flavour.minus.levels)
    (levelDifferential c Flavour.minus.levels) ι)
include hc hι

/-- The variable is invertible on `HFI^∞`. -/
theorem bijective_X_smul_infinity :
    Function.Bijective fun v : homology (lowerLevel (ZMod 2) G Flavour.infinity.levels)
        (levelDifferential c Flavour.infinity.levels) (inFlavour Flavour.infinity ι) =>
      (X : (ZMod 2)[X]) • v := by
  have hιf := isEquivariantChainMap_inFlavour (f := Flavour.infinity) hc hc hι
  obtain ⟨T, t, s, h₁, h₂, h₃, -⟩ := exists_sequence
    (commute_lowerLevel_flavour Flavour.infinity hc) (Commute.symm hιf.1) hιf.2
  have hX := X_smul_bijective_infinity hc.finite hc.neg
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (LinearMap.id + T) t s (LinearMap.id + T) (LinearMap.id + T) t s (LinearMap.id + T)
    (LinearMap.lsmul _ _ X) (LinearMap.lsmul _ _ X) (LinearMap.lsmul _ _ X) (LinearMap.lsmul _ _ X)
    (LinearMap.lsmul _ _ X) (by ext; simp) (by ext; simp) (by ext; simp) (by ext; simp)
    h₁ h₂ h₃ h₁ h₂ h₃ hX.2 hX hX hX.1

/-- A power of the variable kills a class of `HFI⁺`. -/
theorem exists_pow_smul_plus_eq_zero
    (v : homology (lowerLevel (ZMod 2) G Flavour.plus.levels)
      (levelDifferential c Flavour.plus.levels) (inFlavour Flavour.plus ι)) :
    ∃ n : ℕ, (X ^ n : (ZMod 2)[X]) • v = 0 := by
  have hιf := isEquivariantChainMap_inFlavour (f := Flavour.plus) hc hc hι
  obtain ⟨-, t, s, -, hts, -⟩ := exists_sequence
    (commute_lowerLevel_flavour Flavour.plus hc) (Commute.symm hιf.1) hιf.2
  have hb : BddBelow Flavour.plus.levels := ⟨0, fun _ h => h⟩
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero (c := c) hb (s v)
  obtain ⟨u, hu⟩ := (hts ((X ^ n : (ZMod 2)[X]) • v)).1 (by rw [map_smul]; exact hn)
  obtain ⟨m, hm⟩ := exists_pow_smul_eq_zero (c := c) hb u
  refine ⟨m + n, ?_⟩
  rw [pow_add, mul_smul, ← hu, ← map_smul]
  exact (congrArg t hm).trans (map_zero t)

/-- **The involutive homologies of the three flavours** form an exact triangle. -/
theorem exists_exact_levels (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0) (M : G → ℤ) :
    ∃ (i : homology (lowerLevel (ZMod 2) G Flavour.minus.levels)
          (levelDifferential c Flavour.minus.levels) ι →ₗ[(ZMod 2)[X]]
        homology (lowerLevel (ZMod 2) G Flavour.infinity.levels)
          (levelDifferential c Flavour.infinity.levels) (inFlavour Flavour.infinity ι))
      (p : homology (lowerLevel (ZMod 2) G Flavour.infinity.levels)
          (levelDifferential c Flavour.infinity.levels) (inFlavour Flavour.infinity ι)
            →ₗ[(ZMod 2)[X]]
        homology (lowerLevel (ZMod 2) G Flavour.plus.levels)
          (levelDifferential c Flavour.plus.levels) (inFlavour Flavour.plus ι))
      (k : homology (lowerLevel (ZMod 2) G Flavour.plus.levels)
          (levelDifferential c Flavour.plus.levels) (inFlavour Flavour.plus ι) →ₗ[(ZMod 2)[X]]
        homology (lowerLevel (ZMod 2) G Flavour.minus.levels)
          (levelDifferential c Flavour.minus.levels) ι),
      Function.Exact i p ∧ Function.Exact p k ∧ Function.Exact k i ∧
      (∀ v, i (qMap _ _ _ v) = qMap _ _ _ (i v)) ∧ (∀ v, p (qMap _ _ _ v) = qMap _ _ _ (p v)) ∧
      (∀ l, ∀ v ∈ homologyPiece (coneU _) (differential _ _) (grading (levelDegree M)) l,
        i v ∈ homologyPiece (coneU _) (differential _ _) (grading (levelDegree M)) l) ∧
      (∀ l, ∀ v ∈ homologyPiece (coneU _) (differential _ _) (grading (levelDegree M)) l,
        p v ∈ homologyPiece (coneU _) (differential _ _) (grading (levelDegree M)) l) ∧
      ∀ hA hB z hz, ∃ hz', i (cycleClass hA z hz) = cycleClass hB (coneMap
        (levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels) 0 z) hz' := by
  have ha := hasFiniteSupport_topCoefficient ι
  have hι' : ι = levelMap (topCoefficient ι) Flavour.minus.levels := eq_levelMap_topCoefficient hι.1
  have hιf := fun f : Flavour => isEquivariantChainMap_inFlavour (f := f) hc hc hι
  have hU := fun f : Flavour => commute_lowerLevel_flavour f hc
  have mM : ∀ i : ℤ, i ∈ Flavour.minus.levels ↔ i < 0 := fun i => Iff.rfl
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  have mI : ∀ i : ℤ, i ∈ Flavour.infinity.levels ↔ True := fun i => Iff.rfl
  refine Exists.imp (fun i => Exists.imp fun p => Exists.imp fun k =>
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun _ _ => h₈⟩)
    (exists_exact_cone (hU Flavour.minus) (Commute.symm hι.1) (hU Flavour.infinity)
    (Commute.symm (hιf _).1) (hU Flavour.plus) (Commute.symm (hιf _).1) (LinearMap.ext hsq)
    (hιf _).2
    (j := levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels)
    (π := levelShift (ZMod 2) G 0 Flavour.infinity.levels Flavour.plus.levels)
    (s := levelShift (ZMod 2) G 0 Flavour.plus.levels Flavour.infinity.levels)
    (r := levelShift (ZMod 2) G 0 Flavour.infinity.levels Flavour.minus.levels)
    (LinearMap.congr_fun (levelMap_minus hc.neg hc.finite))
    (LinearMap.congr_fun (levelMap_plus hc.neg hc.finite)) ?_ ?_
    (fun v => by
      conv_lhs => rw [hι']
      exact LinearMap.congr_fun (levelMap_minus ha.neg ha.finite) v)
    (LinearMap.congr_fun (levelMap_plus ha.neg ha.finite)) ?_ ?_ ?_ ?_
    (isHomogeneous_levelShift M _ _) (isHomogeneous_levelShift M _ _))
  all_goals
    intro v
    refine Finsupp.ext ?_
    rintro ⟨x, j, hj⟩
    have hI : ∀ i : ℤ, i ∈ Flavour.infinity.levels := fun i => (mI i).2 trivial
    have e₀ : j + 0 = j := by omega
    have e₁ : j + 1 + -1 = j := by omega
    have e₂ : j + 1 + 0 = j + 1 := by omega
  · rw [lowerLevel_eq_levelShift, lowerLevel_eq_levelShift]
    rcases lt_or_ge (j + 1) 0 with h | h
    · have h₀ : j ∈ Flavour.minus.levels := (mM j).2 (by omega)
      have h₁ : j + 1 ∈ Flavour.minus.levels := (mM (j + 1)).2 h
      rw [levelShift_of_mem h₀ e₀, levelShift_of_mem h₁ e₁, levelShift_of_mem (hI (j + 1)) e₁,
        levelShift_of_mem h₁ e₂]
    · have h₁ : j + 1 ∉ Flavour.minus.levels := fun h' => absurd ((mM (j + 1)).1 h') (by omega)
      rw [levelShift_of_mem (hI (j + 1)) e₁, levelShift_of_notMem h₁ e₂]
      by_cases h₀ : j ∈ Flavour.minus.levels
      · rw [levelShift_of_mem h₀ e₀, levelShift_of_notMem h₁ e₁]
      · rw [levelShift_of_notMem h₀ e₀]
  · rw [lowerLevel_eq_levelShift, lowerLevel_eq_levelShift]
    have h₀ : 0 ≤ j := (mP j).1 hj
    have h₁ : j + 1 ∈ Flavour.plus.levels := (mP (j + 1)).2 (by omega)
    rw [levelShift_of_mem (hI j) e₀, levelShift_of_mem (hI (j + 1)) e₁, levelShift_of_mem h₁ e₁,
      levelShift_of_mem (hI (j + 1)) e₂]
  · rw [levelShift_of_mem (hI j) e₀, levelShift_of_mem hj e₀]
  · have h₀ : 0 ≤ j := (mP j).1 hj
    have h₁ : j ∉ Flavour.minus.levels := fun h' => absurd ((mM j).1 h') (by omega)
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    rw [levelShift_of_mem (hI j) e₀, levelShift_of_notMem h₁ e₀]
  · rw [levelShift_of_mem (hI j) e₀, levelShift_of_mem hj e₀]
  · simp only [Finsupp.add_apply]
    rcases lt_or_ge j 0 with h | h
    · have h₀ : j ∈ Flavour.minus.levels := (mM j).2 h
      have h₁ : j ∉ Flavour.plus.levels := fun h' => absurd ((mP j).1 h') (by omega)
      rw [levelShift_of_mem h₀ e₀, levelShift_of_notMem h₁ e₀, levelShift_of_mem (hI j) e₀,
        add_zero]
    · have h₀ : j ∈ Flavour.plus.levels := (mP j).2 h
      have h₁ : j ∉ Flavour.minus.levels := fun h' => absurd ((mM j).1 h') (by omega)
      rw [levelShift_of_notMem h₁ e₀, levelShift_of_mem h₀ e₀, levelShift_of_mem (hI j) e₀,
        zero_add]

/-- **The localisation of `HFI⁻` at `U` is `HFI^∞`.**  The class of a cycle in the localisation goes
to the class of the same chain in `HFI^∞`, and the submodule `Q L` to the image of `Q`. -/
theorem exists_localized_equiv_infinity (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0) :
    ∃ e : Localized (lowerLevel (ZMod 2) G Flavour.minus.levels)
          (levelDifferential c Flavour.minus.levels) ι ≃ₗ[(ZMod 2)[X]]
        homology (lowerLevel (ZMod 2) G Flavour.infinity.levels)
          (levelDifferential c Flavour.infinity.levels) (inFlavour Flavour.infinity ι),
      (∀ hA hB z hz, ∃ hz', e (toLocalized _ _ _ (cycleClass hA z hz)) = cycleClass hB (coneMap
        (levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels) 0 z) hz') ∧
      ∀ v, v ∈ qLocalized _ _ _ ↔ ∃ w, qMap _ _ _ w = e v := by
  obtain ⟨i, p, k, h₁, h₂, h₃, hi, -, -, -, hz⟩ := exists_exact_levels hc hι hsq fun _ => 0
  have hX := bijective_X_smul_infinity hc hι
  have : IsLocalizedModule (Submonoid.powers (X : (ZMod 2)[X])) i := by
    refine ⟨?_, fun b => ?_, fun {a b} h => ?_⟩
    · rintro ⟨_, n, rfl⟩
      exact (Module.End.isUnit_iff _).2 (bijective_pow_smul hX n)
    · obtain ⟨n, hn⟩ := exists_pow_smul_plus_eq_zero hc hι (p b)
      obtain ⟨a, ha⟩ := (h₁ ((X ^ n : (ZMod 2)[X]) • b)).1 (by rw [map_smul, hn])
      exact ⟨⟨a, ⟨_, n, rfl⟩⟩, ha.symm⟩
    · obtain ⟨n, hn⟩ := (exists_pow_smul_eq_zero_iff h₃ hX (exists_pow_smul_plus_eq_zero hc hι)
        (a - b)).2 (by rw [map_sub, h, sub_self])
      exact ⟨⟨_, n, rfl⟩, sub_eq_zero.1 ((smul_sub _ _ _).symm.trans hn)⟩
  let e := IsLocalizedModule.iso (Submonoid.powers (X : (ZMod 2)[X])) i
  have key : ∀ w, e (LocalizedModule.map _ (qMap _ _ _) w) = qMap _ _ _ (e w) := fun w => by
    induction w using LocalizedModule.induction_on with
    | h m s =>
      have hs : ∀ m, (s : (ZMod 2)[X]) • e (LocalizedModule.mk m s) = i m := fun m => by
        rw [← map_smul, LocalizedModule.smul'_mk]
        exact (congrArg e (LocalizedModule.mk_cancel s m)).trans
          (IsLocalizedModule.iso_mk_one _ i m)
      obtain ⟨n, hn⟩ := s.2
      refine (bijective_pow_smul hX n).1 ?_
      simp only [hn, LocalizedModule.map_mk, ← map_smul (qMap _ _ _), hs, hi]
  refine ⟨e, fun hA hB z hz' => ?_, fun v => ⟨?_, fun ⟨w, hw⟩ => ?_⟩⟩
  · obtain ⟨hz'', h⟩ := hz hA hB z hz'
    exact ⟨hz'', (IsLocalizedModule.iso_mk_one _ i _).trans h⟩
  · rintro ⟨w, rfl⟩
    exact ⟨e w, (key w).symm⟩
  · obtain ⟨w, rfl⟩ := e.surjective w
    exact ⟨w, e.injective ((key w).trans hw)⟩

end Levels

end HeegaardFloer.InvolutiveCone
