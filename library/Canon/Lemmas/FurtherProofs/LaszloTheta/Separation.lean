/-
The vacua separate the classes of flat unitary bundles.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.BasePoints
import Canon.Lemmas.FurtherProofs.LaszloTheta.GeneralisedKernel
import Canon.Lemmas.FurtherProofs.LaszloTheta.Multiplicities
import Canon.Lemmas.FurtherProofs.LaszloTheta.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# The vacua separate bundles

If the values of all vacua of a large level at the orbit vectors of two gluings are proportional,
the two flat unitary bundles have the same irreducible parts with the same multiplicities.

## Main results

* `LaszloTheta.IsGoodDegree.card_eq_card`.
-/

noncomputable section

open Filter Topology
open scoped MatrixGroups
open FlatConnection LaszloLoops Module QuantumRep.SUn UpperHalfPlane

namespace LaszloTheta

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {N n q r : ℕ} {x : Fin q → ℍ}
  {lam lam' : Fin q → Fin r → ℂ}

/-- There are functions with a pole of order at most `n`, the constants. -/
theorem IsGoodDegree.functionCount_pos (hn : IsGoodDegree h N n) (hN : 1 ≤ N)
    (hI : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im ∧ Complex.I + s ∉ markedOrbit h) :
    0 < functionCount h n := by
  have := hn.finiteDimensional hN (R := fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) fun _ => one_mem _
  have h1 : ((fun _ _ => 1, fun _ => HahnSeries.single (n : ℤ) 1) :
      (Unit → ℂ → ℂ) × (Unit → LaurentSeries ℂ)) ∈ regularPairs h n Unit := fun _ =>
    ⟨⟨differentiableOn_const 1, fun _ _ _ => rfl⟩,
      (LaurentSeries.isExpansionAtZero_monomial n 1).of_eventuallyEq (.of_forall fun s => by simp)⟩
  obtain ⟨u, hu, hu1⟩ := exists_polarFunction hI h1 (fun _ k hk => by
    rw [HahnSeries.coeff_single_of_ne (by omega)]) ()
  obtain ⟨y, hy⟩ := exists_inDifferentOrbits h 1
  refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨u, hu⟩, fun h0 => ?_⟩
  have h2 := congrFun (hu1 (y 0) (hy.1 0)) 0
  rw [show u = 0 from congrArg Subtype.val h0] at h2
  exact zero_ne_one h2

variable {M M' : ℕ} {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ}
  {R' : Fin g × Fin 2 → Matrix (Fin M') (Fin M') ℂ}

/-- Two systems of covectors give an operator on the values of the sections, if the first one is
independent. -/
theorem exists_end_sectionEquations (hker : (sectionEquations h R n x lam).ker = ⊥)
    (hsurj : Function.Surjective (sectionEquations h R n x lam)) (lam' : Fin q → Fin r → ℂ) :
    ∃ B : Module.End ℂ (Fin q → Fin M → ℂ),
      B ∘ₗ sectionEquations h R n x lam = sectionEquations h R n x lam' := by
  let e := LinearEquiv.ofBijective _ ⟨LinearMap.ker_eq_bot.1 hker, hsurj⟩
  exact ⟨sectionEquations h R n x lam' ∘ₗ e.symm.toLinearMap, LinearMap.ext fun u =>
    congrArg (sectionEquations h R n x lam') (e.symm_apply_apply u)⟩

/-- The equations on the images of sections, for all points together. -/
theorem compLeft_sectionEquations {A : Matrix (Fin M') (Fin M) ℂ} (hA : ∀ x, R' x * A = A * R x)
    (lam : Fin q → Fin r → ℂ) (u : Fin r → polarSections h R n) :
    A.mulVecLin.compLeft (Fin q) (sectionEquations h R n x lam u) =
      sectionEquations h R' n x lam fun l => sectionMap h n A hA (u l) :=
  funext fun i => (sectionEquations_sectionMap hA x lam u i).symm

/-- The operators commute with maps of bundles. -/
theorem end_compLeft_eq {A : Matrix (Fin M') (Fin M) ℂ} (hA : ∀ x, R' x * A = A * R x)
    (hsurj : Function.Surjective (sectionEquations h R n x lam))
    {B : Module.End ℂ (Fin q → Fin M → ℂ)} {B' : Module.End ℂ (Fin q → Fin M' → ℂ)}
    (hB : B ∘ₗ sectionEquations h R n x lam = sectionEquations h R n x lam')
    (hB' : B' ∘ₗ sectionEquations h R' n x lam = sectionEquations h R' n x lam')
    (y : Fin q → Fin M → ℂ) :
    B' (A.mulVecLin.compLeft (Fin q) y) = A.mulVecLin.compLeft (Fin q) (B y) := by
  obtain ⟨u, rfl⟩ := hsurj y
  rw [compLeft_sectionEquations hA, ← LinearMap.comp_apply, hB', ← compLeft_sectionEquations hA,
    ← hB, LinearMap.comp_apply]

/-- The equations on the sections of the parts take all values if those on the sections of the whole
bundle do. -/
theorem UnitaryDecomposition.surjective_sectionEquations (D : UnitaryDecomposition R)
    (hR : ∀ x, R x ∈ Matrix.unitaryGroup (Fin M) ℂ)
    (hsurj : Function.Surjective (sectionEquations h R n x lam)) (j : D.index) :
    Function.Surjective (sectionEquations h (D.part j) n x lam) := fun y => by
  obtain ⟨u, hu⟩ := hsurj ((D.embed j).mulVecLin.compLeft (Fin q) y)
  refine ⟨fun l => sectionMap h n _ (D.part_mul_conjTranspose hR j) (u l), ?_⟩
  rw [← compLeft_sectionEquations, hu]
  funext i
  simp [Matrix.mulVec_mulVec, D.isometry]

/-- **The generalised kernel of the operator of a bundle** is the sum of those of its parts. -/
theorem UnitaryDecomposition.finrank_eq_sum (D : UnitaryDecomposition R)
    (hR : ∀ x, R x ∈ Matrix.unitaryGroup (Fin M) ℂ)
    (hsurj : Function.Surjective (sectionEquations h R n x lam))
    {B : Module.End ℂ (Fin q → Fin M → ℂ)} {C : ∀ j, Module.End ℂ (Fin q → Fin (D.rank j) → ℂ)}
    (hB : B ∘ₗ sectionEquations h R n x lam = sectionEquations h R n x lam')
    (hC : ∀ j, C j ∘ₗ sectionEquations h (D.part j) n x lam =
      sectionEquations h (D.part j) n x lam') :
    finrank ℂ (B.maxGenEigenspace 0) = ∑ j, finrank ℂ ((C j).maxGenEigenspace 0) := by
  refine finrank_maxGenEigenspace_eq_sum
    (P := fun j => (D.embed j).conjTranspose.mulVecLin.compLeft (Fin q))
    (E := fun j => (D.embed j).mulVecLin.compLeft (Fin q))
    (fun j => end_compLeft_eq (D.part_mul_conjTranspose hR j) hsurj hB (hC j))
    (fun j => end_compLeft_eq (D.mul_embed j) (D.surjective_sectionEquations hR hsurj j) (hC j) hB)
    (fun j z => funext fun i => ?_) (fun i j hij z => funext fun i => ?_)
    fun y => funext fun i => ?_
  · simp [Matrix.mulVec_mulVec, D.isometry]
  · simp [Matrix.mulVec_mulVec, D.orthogonal _ _ hij]
  · have h1 : ∀ j, (D.embed j).mulVecLin.compLeft (Fin q)
        ((D.embed j).conjTranspose.mulVecLin.compLeft (Fin q) y) i =
          (D.embed j * (D.embed j).conjTranspose).mulVec (y i) := fun j =>
      Matrix.mulVec_mulVec (y i) (D.embed j) (D.embed j).conjTranspose
    rw [Finset.sum_apply, Finset.sum_congr rfl fun j _ => h1 j, ← Matrix.sum_mulVec, D.sum_eq,
      Matrix.one_mulVec]

/-- Equivalent bundles have operators with generalised kernels of one dimension. -/
theorem finrank_eq_of_hasMap (hR : ∀ x, R x ∈ Matrix.unitaryGroup (Fin M) ℂ)
    (hR' : ∀ x, R' x ∈ Matrix.unitaryGroup (Fin M') ℂ) (hi : IsIrreducibleSystem R)
    (hi' : IsIrreducibleSystem R') (hm : HasMap R R')
    (hsurj : Function.Surjective (sectionEquations h R n x lam))
    (hsurj' : Function.Surjective (sectionEquations h R' n x lam))
    {B : Module.End ℂ (Fin q → Fin M → ℂ)} {B' : Module.End ℂ (Fin q → Fin M' → ℂ)}
    (hB : B ∘ₗ sectionEquations h R n x lam = sectionEquations h R n x lam')
    (hB' : B' ∘ₗ sectionEquations h R' n x lam = sectionEquations h R' n x lam') :
    finrank ℂ (B.maxGenEigenspace 0) = finrank ℂ (B'.maxGenEigenspace 0) := by
  obtain ⟨U, hU, hU', hRU⟩ := hm.exists_unitary hR hR' hi hi'
  refine (finrank_maxGenEigenspace_eq_sum (J := Unit) (C := fun _ => B')
    (P := fun _ => U.mulVecLin.compLeft (Fin q))
    (E := fun _ => U.conjTranspose.mulVecLin.compLeft (Fin q))
    (fun _ => end_compLeft_eq hRU hsurj hB hB')
    (fun _ => end_compLeft_eq (mul_conjTranspose_eq hR hR' hRU) hsurj' hB' hB)
    (fun _ z => funext fun i => ?_) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    fun y => funext fun i => ?_).trans (by simp)
  · simp [Matrix.mulVec_mulVec, hU']
  · simp [Matrix.mulVec_mulVec, hU]

/-- The operator of a bundle has no generalised kernel if the second system of covectors is
independent too. -/
theorem finrank_eq_zero (hsurj : Function.Surjective (sectionEquations h R n x lam))
    (hker : (sectionEquations h R n x lam').ker = ⊥) {B : Module.End ℂ (Fin q → Fin M → ℂ)}
    (hB : B ∘ₗ sectionEquations h R n x lam = sectionEquations h R n x lam') :
    finrank ℂ (B.maxGenEigenspace 0) = 0 := by
  have h1 : ∀ y, B y = 0 → y = 0 := fun y hy => by
    obtain ⟨u, rfl⟩ := hsurj y
    rw [← LinearMap.comp_apply, hB] at hy
    rw [LinearMap.ker_eq_bot'.1 hker u hy, map_zero]
  refine Submodule.finrank_eq_zero.2 ((Submodule.eq_bot_iff _).2 fun y hy => ?_)
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hy
  rw [zero_smul, sub_zero] at hm
  induction m with
  | zero => exact hm
  | succ m ih => exact ih (h1 _ (by rwa [pow_succ', Module.End.mul_apply] at hm))

/-- The operator of a bundle has a generalised kernel if the second system of covectors is not
independent. -/
theorem finrank_pos (hker : (sectionEquations h R n x lam).ker = ⊥)
    {B : Module.End ℂ (Fin q → Fin M → ℂ)}
    (hB : B ∘ₗ sectionEquations h R n x lam = sectionEquations h R n x lam')
    {v : Fin r → polarSections h R n} (hv : v ≠ 0) (hv0 : sectionEquations h R n x lam' v = 0) :
    0 < finrank ℂ (B.maxGenEigenspace 0) := by
  refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨sectionEquations h R n x lam v,
    (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, ?_⟩⟩, fun h0 => hv ?_⟩
  · rw [zero_smul, sub_zero, pow_one, ← LinearMap.comp_apply, hB, hv0]
  · exact LinearMap.ker_eq_bot'.1 hker v (congrArg Subtype.val h0)

/-- **The multiplicity of an irreducible part** from the generalised kernel of the operator of the
bundle, if the second system of covectors is independent on the other parts. -/
theorem UnitaryDecomposition.finrank_eq_card_mul (D : UnitaryDecomposition R)
    (hR : ∀ x, R x ∈ Matrix.unitaryGroup (Fin M) ℂ)
    (hsurj : Function.Surjective (sectionEquations h R n x lam))
    (hker : ∀ j, (sectionEquations h (D.part j) n x lam).ker = ⊥)
    {B : Module.End ℂ (Fin q → Fin M → ℂ)}
    (hB : B ∘ₗ sectionEquations h R n x lam = sectionEquations h R n x lam')
    (hR' : ∀ x, R' x ∈ Matrix.unitaryGroup (Fin M') ℂ) (hi' : IsIrreducibleSystem R')
    (hsurj' : Function.Surjective (sectionEquations h R' n x lam))
    {B' : Module.End ℂ (Fin q → Fin M' → ℂ)}
    (hB' : B' ∘ₗ sectionEquations h R' n x lam = sectionEquations h R' n x lam')
    (hker' : ∀ j, ¬ HasMap R' (D.part j) → (sectionEquations h (D.part j) n x lam').ker = ⊥) :
    finrank ℂ (B.maxGenEigenspace 0) =
      Nat.card {j // HasMap R' (D.part j)} * finrank ℂ (B'.maxGenEigenspace 0) := by
  classical
  have hsurj_j := D.surjective_sectionEquations hR hsurj
  choose C hC using fun j => exists_end_sectionEquations (hker j) (hsurj_j j) lam'
  have h1 : ∀ j, finrank ℂ ((C j).maxGenEigenspace 0) =
      if HasMap R' (D.part j) then finrank ℂ (B'.maxGenEigenspace 0) else 0 := fun j => by
    split_ifs with hj
    · exact (finrank_eq_of_hasMap hR' (D.unitary j) hi' (D.irreducible j) hj hsurj' (hsurj_j j)
        hB' (hC j)).symm
    · exact finrank_eq_zero (hsurj_j j) (hker' j hj) (hC j)
  rw [D.finrank_eq_sum hR hsurj hB hC, Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Independent equations that take all values give the dimension of the space of sections. -/
theorem finrank_polarSections_eq {e : ℕ} (hr : 0 < r) (hq : q = r * e)
    [FiniteDimensional ℂ (polarSections h R n)] (hker : (sectionEquations h R n x lam).ker = ⊥)
    (hsurj : Function.Surjective (sectionEquations h R n x lam)) :
    finrank ℂ (polarSections h R n) = M * e := by
  have h1 := (LinearEquiv.ofBijective _ ⟨LinearMap.ker_eq_bot.1 hker, hsurj⟩).finrank_eq
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Module.finrank_self, mul_one, hq] at h1
  exact Nat.eq_of_mul_eq_mul_left hr (by rw [h1]; ring)

/-- **Bundles with proportional values of the vacua** have the same irreducible parts with the same
multiplicities. -/
theorem IsGoodDegree.card_eq_card {hN : 2 ≤ N} (hn : IsGoodDegree h N n)
    (hI : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im ∧ Complex.I + s ∉ markedOrbit h)
    (hr : levelBound h N n < r)
    {Φ : Submodule ℂ (Fin r → LaurentSeries ℂ) → Module.Dual ℂ (vacuumModule hN r)}
    (hΦ : IsThetaForm hN r Φ) {R R' : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}
    (hR : ∀ x, R x ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hR' : ∀ x, R' x ∈ Matrix.unitaryGroup (Fin N) ℂ) {w w' : List (RootFactor N)}
    (hw : IsGluingOf h R w) (hw' : IsGluingOf h R' w') (D : UnitaryDecomposition R)
    (D' : UnitaryDecomposition R') {c : ℂ} (hc : ∀ φ ∈ vacuaFibre hN r h,
      φ (loopOrbitVector hN r w') = c * φ (loopOrbitVector hN r w)) (S : IrreducibleSystem g N) :
    Nat.card {j // HasMap S.system (D.part j)} = Nat.card {j // HasMap S.system (D'.part j)} := by
  have hN1 : 1 ≤ N := by omega
  let T : D.index ⊕ D'.index → IrreducibleSystem g N := Sum.elim D.constituent D'.constituent
  obtain ⟨x, hx, hmax, lam, hW, hone, hker⟩ := hn.exists_isCompl hN1 hI hr T
  have hkerR := D.ker_sectionEquations_eq_bot hR fun j => hker (.inl j)
  have hkerR' := D'.ker_sectionEquations_eq_bot hR' fun j => hker (.inr j)
  have hsurj := hn.surjective_sectionEquations hN1 rfl hone
  have hsurjR := hΦ.surjective_sectionEquations hI hw hx.1 hW hsurj hkerR
  have hsurjR' := hΦ.surjective_sectionEquations hI hw' hx.1 hW hsurj hkerR'
  have hsurjT : ∀ j, Function.Surjective (sectionEquations h (T j).system n x lam) :=
    Sum.rec (D.surjective_sectionEquations hR hsurjR) (D'.surjective_sectionEquations hR' hsurjR')
  have hpos : ∀ j, 0 < (T j).rank := Sum.rec D.rank_pos D'.rank_pos
  have hfin := fun j => hn.finiteDimensional (T j).rank_le (T j).unitary
  have hfull := fun j => finrank_polarSections_eq (by omega) rfl (hker j) (hsurjT j)
  by_cases hex : ∃ j, HasMap S.system (T j).system
  · obtain ⟨j₁, hj₁⟩ := hex
    have hiff : ∀ {M : ℕ} {R' : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ},
        HasMap S.system R' ↔ HasMap (T j₁).system R' := fun {M R'} =>
      ⟨(hj₁.symm S.unitary (T j₁).unitary).trans (T j₁).unitary S.unitary (T j₁).irreducible
        S.irreducible, hj₁.trans S.unitary (T j₁).unitary S.irreducible (T j₁).irreducible⟩
    simp only [hiff]
    have := hfin j₁
    have hd : finrank ℂ (polarSections h (T j₁).system n) ≤ N * functionCount h n :=
      (hfull j₁).trans_le (Nat.mul_le_mul_right _ (T j₁).rank_le)
    obtain ⟨lam', ⟨v, hv, hv0⟩, hker'⟩ := hn.exists_covectors rfl hr hx
      (J := {j // ¬ HasMap (T j₁).system (T j).system}) (fun j => (T j.1).rank_le)
      (fun j => (T j.1).unitary) (fun j => (T j.1).irreducible) (fun j => hmax j.1)
      (T j₁).rank_le hd fun j F hF q' y hy hq' => by
        by_contra! h0
        exact j.2 (hn.exists_intertwiner (T j₁).rank_le (T j.1).rank_le (T j₁).unitary
          (T j.1).unitary (T j₁).irreducible (T j.1).irreducible (hfull j₁) (hfull j.1) F hF hy
          hq' h0)
    obtain ⟨B, hB⟩ := exists_end_sectionEquations hkerR hsurjR lam'
    obtain ⟨B', hB'⟩ := exists_end_sectionEquations hkerR' hsurjR' lam'
    obtain ⟨C, hC⟩ := exists_end_sectionEquations (hker j₁) (hsurjT j₁) lam'
    have h1 := D.finrank_eq_card_mul hR hsurjR (fun j => hker (.inl j)) hB (T j₁).unitary
      (T j₁).irreducible (hsurjT j₁) hC fun j hj => hker' ⟨.inl j, hj⟩
    have h2 := D'.finrank_eq_card_mul hR' hsurjR' (fun j => hker (.inr j)) hB' (T j₁).unitary
      (T j₁).irreducible (hsurjT j₁) hC fun j hj => hker' ⟨.inr j, hj⟩
    rw [LinearMap.finrank_maxGenEigenspace_zero_eq] at h1 h2
    rw [hΦ.charpoly_eq hn hI rfl hx.1 hone hw hw' hkerR hkerR' hB hB' hc, h2] at h1
    refine (Nat.eq_of_mul_eq_mul_right (finrank_pos (hker j₁) hC (hv fun h0 => ?_) hv0) h1).symm
    have h3 := hfull j₁
    rw [h0, finrank_bot] at h3
    exact (Nat.mul_pos (hpos j₁) (hn.functionCount_pos hN1 hI)).ne h3
  · push Not at hex
    have h1 : IsEmpty {j // HasMap S.system (D.part j)} := ⟨fun j => hex (.inl j.1) j.2⟩
    have h2 : IsEmpty {j // HasMap S.system (D'.part j)} := ⟨fun j => hex (.inr j.1) j.2⟩
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]

/-- **The vacua separate the classes of flat unitary bundles**: at every level above a bound some
vacuum vanishes at the first of two classes and not at the second. -/
theorem IsGoodDegree.exists_apply_eq_zero {hN : 2 ≤ N} (hn : IsGoodDegree h N n)
    (hI : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im ∧ Complex.I + s ∉ markedOrbit h)
    (hr : levelBound h N n < r)
    {Φ : Submodule ℂ (Fin r → LaurentSeries ℂ) → Module.Dual ℂ (vacuumModule hN r)}
    (hΦ : IsThetaForm hN r Φ) {ρ ρ' : LaszloRoute.Rep g N} (hne : ρ.toModuli ≠ ρ'.toModuli)
    {w w' : List (RootFactor N)} (hw : IsGluingOf h ρ.value w) (hw' : IsGluingOf h ρ'.value w') :
    ∃ φ ∈ vacuaFibre hN r h,
      φ (loopOrbitVector hN r w) = 0 ∧ φ (loopOrbitVector hN r w') ≠ 0 := by
  have hunit : ∀ (ρ : LaszloRoute.Rep g N) x, ρ.value x ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    fun ρ x => (ρ.1 (some x)).2.1
  obtain ⟨φ₀, hφ₀, h0⟩ := hn.exists_apply_ne_zero hI hr hΦ (hunit ρ) hw
  obtain ⟨D⟩ := nonempty_unitaryDecomposition (hunit ρ)
  obtain ⟨D'⟩ := nonempty_unitaryDecomposition (hunit ρ')
  by_contra! hcon
  refine hne (toModuli_eq_of_card_eq D D' (hn.card_eq_card hI hr hΦ (hunit ρ) (hunit ρ') hw hw' D D'
    (c := φ₀ (loopOrbitVector hN r w') / φ₀ (loopOrbitVector hN r w)) fun φ hφ => ?_))
  have h1 := hcon (φ - (φ (loopOrbitVector hN r w) / φ₀ (loopOrbitVector hN r w)) • φ₀)
    (sub_mem hφ (Submodule.smul_mem _ _ hφ₀)) (by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h0, sub_self])
  rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero] at h1
  rw [h1]
  ring

end LaszloTheta
