/-
Sums of characters of the Borel algebra of sl(2) and chains of submodules with simple steps.
-/
import Canon.Lemmas.GarsideBaxter.Baxter.OneDimensional
import Canon.Lemmas.GarsideBaxter.QChar.Subquotient
import Canon.Lemmas.QuantumGroup.QuantumAffine.BorelModules
import Canon.QuantumGroup.QuantumAffineBorelClasses

/-!
# Sums of one-dimensional modules, and multiplicities

* `GarsideBaxter.SlTwoModels.diagHom μ`: the sum of the one-dimensional modules `[μ p]`.
* Bounds on a multiplicity from a witness vector of the steps with quotient `L(Φ)`.
-/

namespace GarsideBaxter

namespace Multiplicity

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel
open scoped ModuleCat

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- Isomorphic modules have the same simple highest ℓ-weights. -/
theorem isSimpleOfLWeight_congr {V W : Type} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
    [IsScalarTower ℂ (borel C q) V] [AddCommGroup W] [Module ℂ W] [Module (borel C q) W]
    [IsScalarTower ℂ (borel C q) W] (e : V ≃ₗ[borel C q] W) {Ψ : I → PowerSeries ℂ}
    (h : IsSimpleOfLWeight C q V Ψ) : IsSimpleOfLWeight C q W Ψ := by
  have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight h
  obtain ⟨hs, hh⟩ := h
  obtain ⟨v, hv, hspan, he, hphi⟩ := GarsideBaxter.Borel.exists_generator hh
  refine ⟨IsSimpleModule.congr e.symm, GarsideBaxter.Borel.isHighestLWeight_of_generator
    (e.map_eq_zero_iff.not.2 hv) ?_ (fun i => by rw [← map_smul, he, map_zero]) fun i m => ?_⟩
  · have := congrArg (Submodule.map (e : V →ₗ[borel C q] W)) hspan
    rwa [Submodule.map_span, Set.image_singleton, Submodule.map_top,
      LinearMap.range_eq_top.2 e.surjective] at this
  · obtain ⟨hm, hmv⟩ := hphi i m
    refine ⟨hm, ?_⟩
    rw [← map_smul, hmv, ← algebraMap_smul (borel C q) (PowerSeries.coeff m (Ψ i)) v, map_smul,
      algebraMap_smul]

variable (V : ModuleCat.{0} (borel C q)) (Φ : I → PowerSeries ℂ)

/-- A step with quotient `L(Φ)` gives a multiplicity of at least one. -/
theorem one_le_of_step {N P : Submodule (borel C q) V} (hNP : N < P)
    (h : IsSimpleOfLWeight C q (↥P ⧸ N.submoduleOf P) Φ) :
    1 ≤ compositionMultiplicity C q V Φ := by
  refine le_iSup_of_le ((RelSeries.singleton _ N).snoc P hNP) ?_
  rw [Nat.one_le_cast, Nat.one_le_iff_ne_zero, Ne, Set.ncard_eq_zero, ← Ne,
    ← Set.nonempty_iff_ne_empty]
  exact ⟨⟨0, Nat.succ_pos _⟩, h⟩

/-- Two successive steps with quotient `L(Φ)` give a multiplicity of at least two. -/
theorem two_le_of_steps {N M P : Submodule (borel C q) V} (h01 : N < M) (h12 : M < P)
    (q1 : IsSimpleOfLWeight C q (↥M ⧸ N.submoduleOf M) Φ)
    (q2 : IsSimpleOfLWeight C q (↥P ⧸ M.submoduleOf P) Φ) :
    2 ≤ compositionMultiplicity C q V Φ := by
  refine le_iSup_of_le (((RelSeries.singleton _ N).snoc M h01).snoc P
    (lt_of_eq_of_lt (RelSeries.last_snoc _ _ h01) h12)) ?_
  refine le_trans (le_of_eq (by norm_num : (2 : ℕ∞) = ((2 : ℕ) : ℕ∞))) (Nat.cast_le.2 ?_)
  rw [show (2 : ℕ) = (Set.univ : Set (Fin 2)).ncard by simp [Set.ncard_univ]]
  refine Set.ncard_le_ncard (fun r _ => ?_) (Set.toFinite _)
  fin_cases r
  · exact q1
  · exact q2

/-- When all steps with quotient `L(Φ)` contain one vector at the top and not at the bottom,
there is at most one in a chain. -/
theorem le_one_of_witness (δ : V)
    (h : ∀ N P : Submodule (borel C q) V, N < P →
      IsSimpleOfLWeight C q (↥P ⧸ N.submoduleOf P) Φ → δ ∈ P ∧ δ ∉ N) :
    compositionMultiplicity C q V Φ ≤ 1 := by
  refine iSup_le fun s => ?_
  rw [Nat.cast_le_one, Set.ncard_le_one_iff]
  intro r r' hr hr'
  rcases lt_trichotomy r r' with hlt | heq | hlt
  · exact absurd (s.strictMono.monotone (show r.succ ≤ r'.castSucc from hlt)
      (h _ _ (s.step r) hr).1) (h _ _ (s.step r') hr').2
  · exact heq
  · exact absurd (s.strictMono.monotone (show r'.succ ≤ r.castSucc from hlt)
      (h _ _ (s.step r') hr').1) (h _ _ (s.step r) hr).2

/-- Without steps with quotient `L(Φ)` the multiplicity is zero. -/
theorem eq_zero_of_no_step
    (h : ∀ N P : Submodule (borel C q) V, N < P →
      ¬ IsSimpleOfLWeight C q (↥P ⧸ N.submoduleOf P) Φ) :
    compositionMultiplicity C q V Φ = 0 := by
  refine nonpos_iff_eq_zero.1 (iSup_le fun s => ?_)
  rw [nonpos_iff_eq_zero, Nat.cast_eq_zero, Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
  exact fun r hr => h _ _ (s.step r) hr

/-- A step from `⊥` has the upper submodule as quotient. -/
noncomputable def stepEquiv (N P : Submodule (borel C q) V) (hN : N = ⊥) :
    (↥P ⧸ N.submoduleOf P) ≃ₗ[borel C q] P :=
  Submodule.quotEquivOfEqBot _ (by simp [Submodule.submoduleOf, hN])

/-- A simple module contains `L(Φ)` once if it is one, and not otherwise. -/
theorem simple_multiplicity [IsSimpleModule (borel C q) V] :
    (IsSimpleOfLWeight C q V Φ → compositionMultiplicity C q V Φ = 1) ∧
      (¬ IsSimpleOfLWeight C q V Φ → compositionMultiplicity C q V Φ = 0) := by
  have key : ∀ N P : Submodule (borel C q) V, N < P → N = ⊥ ∧ P = ⊤ := fun N P hNP =>
    ⟨(eq_bot_or_eq_top N).resolve_right fun e => (e ▸ hNP).not_ge le_top,
      (eq_bot_or_eq_top P).resolve_left fun e => (e ▸ hNP).not_ge bot_le⟩
  refine ⟨fun h => le_antisymm ?_ ?_, fun h => eq_zero_of_no_step V Φ fun N P hNP hq => h ?_⟩
  · have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight h
    obtain ⟨v, hv, -⟩ := GarsideBaxter.Borel.exists_generator h.2
    refine le_one_of_witness V Φ v fun N P hNP _ => ?_
    obtain ⟨rfl, rfl⟩ := key N P hNP
    exact ⟨Submodule.mem_top, by simpa using hv⟩
  · exact one_le_of_step V Φ (N := ⊥) (P := ⊤) bot_lt_top
      (isSimpleOfLWeight_congr ((stepEquiv V ⊥ ⊤ rfl).trans Submodule.topEquiv).symm h)
  · obtain ⟨rfl, rfl⟩ := key N P hNP
    exact isSimpleOfLWeight_congr ((stepEquiv V ⊥ ⊤ rfl).trans Submodule.topEquiv) hq

/-- An isomorphism does not lower multiplicities. -/
theorem multiplicity_le_of_equiv {W : ModuleCat.{0} (borel C q)} (e : V ≃ₗ[borel C q] W) :
    compositionMultiplicity C q V Φ ≤ compositionMultiplicity C q W Φ := by
  refine iSup_le fun s => le_iSup_of_le (s.map (Submodule.orderIsoMapComap e)
    (Submodule.orderIsoMapComap e).strictMono) (Nat.cast_le.2 ?_)
  refine Set.ncard_le_ncard (fun r hr => ?_) (Set.toFinite _)
  change IsSimpleOfLWeight C q (↥(Submodule.map (e : V →ₗ[borel C q] W) (s r.succ)) ⧸
    (Submodule.map (e : V →ₗ[borel C q] W) (s r.castSucc)).submoduleOf
      (Submodule.map (e : V →ₗ[borel C q] W) (s r.succ))) Φ
  refine isSimpleOfLWeight_congr (Submodule.Quotient.equiv _ _
    (e.submoduleMap (s r.succ)) ?_) hr
  ext ⟨x, hx⟩
  simp only [Submodule.submoduleOf, Submodule.mem_map, Submodule.mem_comap]
  constructor
  · rintro ⟨⟨y, hy⟩, hyN, he⟩
    exact ⟨y, hyN, congrArg Subtype.val he⟩
  · rintro ⟨y, hy, he⟩
    exact ⟨⟨y, (s.strictMono.monotone (Fin.castSucc_le_succ r)) hy⟩, hy, Subtype.ext he⟩

/-- Isomorphic modules have the same multiplicities. -/
theorem multiplicity_congr {V W : ModuleCat.{0} (borel C q)} (e : V ≃ₗ[borel C q] W)
    (Φ : I → PowerSeries ℂ) :
    compositionMultiplicity C q V Φ = compositionMultiplicity C q W Φ :=
  le_antisymm (multiplicity_le_of_equiv V Φ e) (multiplicity_le_of_equiv W Φ e.symm)

/-- A chain has no more steps than the dimension. -/
theorem le_finrank [Module.Finite ℂ V] :
    compositionMultiplicity C q V Φ ≤ Module.finrank ℂ V := by
  refine iSup_le fun s => Nat.cast_le.2 ((Set.ncard_le_card _).trans ?_)
  rw [Nat.card_fin]
  have key : ∀ r : Fin (s.length + 1), (r : ℕ) ≤ Module.finrank ℂ ((s r).restrictScalars ℂ) := by
    intro r
    induction r using Fin.induction with
    | zero => simp
    | succ r ih =>
      have hlt := Submodule.finrank_lt_finrank_of_lt
        (show (s r.castSucc).restrictScalars ℂ < (s r.succ).restrictScalars ℂ from s.step r)
      simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
      omega
  exact le_trans (by simpa using key (Fin.last s.length)) (Submodule.finrank_le _)

end Multiplicity

namespace SlTwoModels

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel
open scoped ModuleCat

variable {q : ℂˣ} (hv : (qPow CartanDatum.slTwo q 0 : ℂ) - ((qPow CartanDatum.slTwo q 0)⁻¹ : ℂˣ) ≠
    0) {ι : Type} (μ : ι → ℂˣ)

/-- The sum of the one-dimensional modules `[μ p]`. -/
noncomputable def diagHom : borel CartanDatum.slTwo q →ₐ[ℂ] Module.End ℂ (ι →₀ ℂ) where
  toFun b := Finsupp.lsum ℂ fun p => borelCharacter hv (μ p) b • Finsupp.lsingle p
  map_one' := Finsupp.lhom_ext fun p c => by simp
  map_mul' b b' := Finsupp.lhom_ext fun p c => by simp [mul_assoc]
  map_zero' := Finsupp.lhom_ext fun p c => by simp
  map_add' b b' := Finsupp.lhom_ext fun p c => by simp [add_mul]
  commutes' r := Finsupp.lhom_ext fun p c => by simp [Algebra.algebraMap_eq_smul_one]

/-- Its values at one coordinate. -/
theorem diagHom_apply (b : borel CartanDatum.slTwo q) (f : ι →₀ ℂ) (p : ι) :
    diagHom hv μ b f p = borelCharacter hv (μ p) b * f p := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, mul_add]
  | single r c => rcases eq_or_ne r p with rfl | h <;> simp [diagHom, *]

/-- Its values on a basis vector. -/
theorem smul_single (b : borel CartanDatum.slTwo q) (p : ι) (c : ℂ) :
    b • RepModule.toCat (diagHom hv μ) (Finsupp.single p c) =
      borelCharacter hv (μ p) b • RepModule.toCat (diagHom hv μ) (Finsupp.single p c) := by
  rw [RepModule.smul_toCat, ← map_smul]
  refine congrArg _ (Finsupp.ext fun r => ?_)
  rw [diagHom_apply, Finsupp.smul_apply, smul_eq_mul]
  rcases eq_or_ne p r with rfl | h <;> simp [*]

/-- A basis vector is a weight vector. -/
theorem single_mem_weightSpace (p : ι) (c : ℂ) :
    RepModule.toCat (diagHom hv μ) (Finsupp.single p c) ∈
      Borel.weightSpace CartanDatum.slTwo q (RepModule.cat (diagHom hv μ)) (fun _ => μ p) := by
  rw [QChar.mem_weightSpace]
  intro i
  rw [smul_single, borelCharacter_k, Units.val_one, zpow_one]

/-- With distinct `μ p`, a submodule contains the coordinates of its vectors. -/
theorem single_mem_of_mem (hμ : Function.Injective μ)
    (W : Submodule (borel CartanDatum.slTwo q) (RepModule.cat (diagHom hv μ))) {f : ι →₀ ℂ}
    (hf : RepModule.toCat (diagHom hv μ) f ∈ W) (p : ι) :
    RepModule.toCat (diagHom hv μ) (Finsupp.single p (f p)) ∈ W := by
  classical
  rcases eq_or_ne (f p) 0 with h | h
  · rw [h, Finsupp.single_zero, map_zero]
    exact W.zero_mem
  have hinj : Function.Injective fun (r : ι) (_ : Fin 1) => μ r := fun a b e => hμ (congrFun e 0)
  set g : ι → RepModule.cat (diagHom hv μ) := fun r =>
    RepModule.toCat (diagHom hv μ) (Finsupp.single r (f r))
  set v : (Fin 1 → ℂˣ) → RepModule.cat (diagHom hv μ) :=
    Function.extend (fun (r : ι) (_ : Fin 1) => μ r) g 0
  have hv' : ∀ r, v (fun _ => μ r) = g r := fun r => hinj.extend_apply g 0 r
  have := QChar.mem_of_sum_mem W (f.support.image fun (r : ι) (_ : Fin 1) => μ r) v
    (fun ω hω => by
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hω
      rw [hv']
      exact single_mem_weightSpace hv μ r _)
    (by
      rw [Finset.sum_image fun a _ b _ e => hinj e]
      simp only [hv', g, ← map_sum]
      convert hf
      exact f.sum_single)
    (fun _ => μ p) (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 h))
  rwa [hv'] at this

end SlTwoModels

end GarsideBaxter
