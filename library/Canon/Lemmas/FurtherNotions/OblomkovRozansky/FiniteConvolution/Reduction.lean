import Canon.Lemmas.FurtherTheory.EquivariantSplitting.ConstantField
import Canon.Lemmas.OblomkovRozansky.FactorisationBridge
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.Exponents
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.Levels
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.Perturbation
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.Unipotent

/-!
# Reduction to a unipotent factorization

Suppose that, where the matrices vanish, the differential of a factorization is constant up to a
filtration that it raises, and that the constant part has finite-dimensional homology.  Then the
factorization is isomorphic to a unipotent one in the homotopy category.

## Main definitions

* `FurtherNotions.OblomkovRozansky.LeadingContraction`: the hypotheses.

## Main results

* `FurtherNotions.OblomkovRozansky.LeadingContraction.exists_isUnipotent`: the isomorphism.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization OblomkovRozansky MatrixFactorization.BorelSpace
open FurtherTheory FurtherTheory.EquivariantSplitting
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherNotions.OblomkovRozansky

section Constant

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ' : W' →ₗ[ℂ] W'} {p : ℤ}

/-- A linear map of representations, homogeneous of degree `p`. -/
structure IsDegreeMap (ρ : Representation ℂ (EquivGroup G n ℓ) W) (σ : W →ₗ[ℂ] W)
    (ρ' : Representation ℂ (EquivGroup G n ℓ) W') (σ' : W' →ₗ[ℂ] W') (p : ℤ) (L : W →ₗ[ℂ] W') :
    Prop where
  parity : ∀ w, σ' (L w) = (-1 : ℂ) ^ p • L (σ w)
  equivariant : ∀ s w, L (ρ (strongIncl G n ℓ s) w) =
    (s.2.2.2 : ℂ) ^ p • ρ' (strongIncl G n ℓ s) (L w)

variable (S p) in
/-- A linear map of degree `p`, on cochains. -/
def constantC (L : W →ₗ[ℂ] W') : S.cochains W →ₗ[ℂ] S.cochains W' where
  toFun m := ⟨fun T z => ((-1 : ℂ) ^ p) ^ T.card • L (m.1 T z), fun T =>
    Submodule.smul_mem _ _ (linearMap_comp_mem_regularMaps L (m.2 T))⟩
  map_add' m m' := Subtype.ext (funext fun T => funext fun z => by simp)
  map_smul' c m := Subtype.ext (funext fun T => funext fun z => by simp [smul_comm c])

theorem constantC_apply (L : W →ₗ[ℂ] W') (m : S.cochains W) (T : Finset (Root n ℓ)) (z : S.Point) :
    (constantC S p L m).1 T z = ((-1 : ℂ) ^ p) ^ T.card • L (m.1 T z) :=
  rfl

theorem constantC_zero_apply (L : W →ₗ[ℂ] W') (m : S.cochains W) (T : Finset (Root n ℓ))
    (z : S.Point) : (constantC S 0 L m).1 T z = L (m.1 T z) := by
  simp [constantC_apply]

theorem constantC_constC (L : W →ₗ[ℂ] W') (w : W) :
    constantC S p L (constC w) = constC (L w) := by
  refine Subtype.ext (funext fun T => funext fun z => ?_)
  rw [constantC_apply, coe_constC, coe_constC]
  obtain rfl | h := eq_or_ne T ∅
  · simp [Forms.single_apply_self]
  · simp [Forms.single_apply_ne h]

theorem IsDegreeMap.isFormMap {L : W →ₗ[ℂ] W'} (hL : IsDegreeMap ρ σ ρ' σ' p L)
    (h : IsParityRep R₀ ρ σ) (h' : IsParityRep R₀ ρ' σ') :
    IsFormMap ⊤ p ρ σ ρ' σ' (constantC S p L) := by
  have hf : IsHomogeneousFor S ⊤ ρ σ ρ' σ' p (Forms.single ∅ fun _ => L) :=
    isHomogeneous_single (fun w => const_mem_regularMaps (L w)) (fun _ => hL.parity)
      fun s _ _ => hL.equivariant s
  have e : constantC S p L = actC σ σ' _ hf.regular := LinearMap.ext fun m =>
    Subtype.ext (funext fun T => funext fun z => (actC_single_apply h.sign_sign hf m T z).symm)
  rw [e]
  exact isFormMap_actC h h' hf

theorem constC_apply_mem {V : Submodule ℂ W} {w : W} (hw : w ∈ V) (T : Finset (Root n ℓ))
    (z : S.Point) : (constC w : S.cochains W).1 T z ∈ V := by
  rw [coe_constC]
  obtain rfl | h := eq_or_ne T ∅
  · rwa [Forms.single_apply_self]
  · rw [Forms.single_apply_ne h]
    exact zero_mem _

theorem isFormMap_one : IsFormMap ⊤ 0 ρ σ ρ σ (1 : Module.End ℂ (S.cochains W)) where
  map_ext a m := by simp
  map_mul g m := rfl
  map_sign m := by simp
  map_weight s _ m := by simp

end Constant

/-! ### Cochains with values in a filtration -/

section Leading

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The cochains whose values lie in a step of a filtration where `X` vanishes, and in the next step
where all matrices vanish and the degree is less than `r`. -/
def leadingSpace (Ψ : ℕ → Submodule ℂ W) (k r : ℕ) :
    Submodule ℂ ((configurationSpace n 2).cochains W) where
  carrier := {m | (∀ T (z : ConfigPoint n 2), z.X = 0 → m.1 T z ∈ Ψ k) ∧
    ∀ T (z : ConfigPoint n 2), T.card < r → m.1 T (scale 0 z) ∈ Ψ (k + 1)}
  add_mem' h h' := ⟨fun T z hz => add_mem (h.1 T z hz) (h'.1 T z hz),
    fun T z hT => add_mem (h.2 T z hT) (h'.2 T z hT)⟩
  zero_mem' := ⟨fun _ _ _ => zero_mem _, fun _ _ _ => zero_mem _⟩
  smul_mem' c _ h := ⟨fun T z hz => Submodule.smul_mem _ c (h.1 T z hz),
    fun T z hT => Submodule.smul_mem _ c (h.2 T z hT)⟩

theorem leadingSpace_antitone {Ψ : ℕ → Submodule ℂ W} {k r r' : ℕ} (h : r ≤ r') :
    leadingSpace (n := n) Ψ k r' ≤ leadingSpace Ψ k r :=
  fun _ hm => ⟨hm.1, fun T z hT => hm.2 T z (hT.trans_le h)⟩

variable {ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) W} {σ : W →ₗ[ℂ] W}

theorem scale_zero_X (z : ConfigPoint n 2) : (scale 0 z).X = 0 := zero_smul _ _

theorem map_mem_leadingSpace (hW : IsParityRep (regularFunctions (Fin n) ℂ) ρ σ)
    {N : Module.End ℂ ((configurationSpace n 2).cochains W)} (hN : IsFormMap ⊤ 0 ρ σ ρ σ N)
    {Ψ : ℕ → Submodule ℂ W}
    (h₁ : ∀ T (z : ConfigPoint n 2), z.X = 0 → ∀ k, ∀ w ∈ Ψ k, (N (constC w)).1 T z ∈ Ψ k)
    (h₂ : ∀ z k, ∀ w ∈ Ψ k, (N (constC w)).1 ∅ (scale 0 z) ∈ Ψ (k + 1)) {k r : ℕ}
    {m : (configurationSpace n 2).cochains W} (hm : m ∈ leadingSpace Ψ k r) :
    N m ∈ leadingSpace Ψ k (r + 1) := by
  obtain ⟨hf, hact⟩ := isHomogeneousFor_operatorField hW hW hN
  refine ⟨fun T z hz => ?_, fun T z hT => ?_⟩
  · rw [← hact m]
    exact act_apply_mem hf.parity hW.sign_sign fun U _ => h₁ U z hz k _ (hm.1 _ z hz)
  · rw [← hact m]
    refine act_apply_mem hf.parity hW.sign_sign fun U hU => ?_
    obtain rfl | hne := eq_or_ne U ∅
    · exact h₂ z k _ (hm.1 _ _ (scale_zero_X z))
    · refine h₁ U _ (scale_zero_X z) (k + 1) _ (hm.2 _ z ?_)
      have h₃ := Finset.card_sdiff_of_subset hU
      have h₄ := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
      have h₅ := Finset.card_le_card hU
      omega

end Leading

/-- The order of a finite family in a linear order, by natural numbers. -/
theorem exists_level {κ α : Type*} [Finite κ] [LinearOrder α] (f : κ → α) :
    ∃ g : κ → ℕ, ∀ i j, f i < f j → g i < g j := by
  have := Fintype.ofFinite κ
  refine ⟨fun i => (Finset.univ.filter fun j => f j < f i).card, fun i j h =>
    Finset.card_lt_card ⟨fun k hk => ?_, fun h' => ?_⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.trans h
  · simpa using h' (by simpa using h : i ∈ Finset.univ.filter fun k => f k < f j)

/-- The leading part of a factorization, where all matrices vanish and up to a filtration, is a
constant operator that a homotopy contracts to a finite sum of characters. -/
structure LeadingContraction {n : ℕ}
    (M : MixedFactorization (configurationSpace n 2) (potential n)) {κ : Type} [DecidableEq κ]
    (ψ : κ → StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ) (q : κ → ℕ) where
  /-- The inclusion of the characters. -/
  incl : (κ → ℂ) →ₗ[ℂ] M.carrier
  /-- The projection to the characters. -/
  proj : M.carrier →ₗ[ℂ] κ → ℂ
  /-- The homotopy. -/
  homotopy : Module.End ℂ M.carrier
  /-- The constant operator. -/
  base : Module.End ℂ M.carrier
  /-- The filtration. -/
  filtration : ℕ → Submodule ℂ M.carrier
  /-- Its length. -/
  length : ℕ
  /-- The steps of the filtration that contain the characters. -/
  level : κ → ℕ
  isDegreeMap_incl : IsDegreeMap (diagRep ψ) (diagSign q) M.rep M.sign 0 incl
  isDegreeMap_proj : IsDegreeMap M.rep M.sign (diagRep ψ) (diagSign q) 0 proj
  isDegreeMap_homotopy : IsDegreeMap M.rep M.sign M.rep M.sign (-1) homotopy
  proj_incl : ∀ v, proj (incl v) = v
  homotopy_incl : ∀ v, homotopy (incl v) = 0
  proj_homotopy : ∀ v, proj (homotopy v) = 0
  homotopy_homotopy : ∀ v, homotopy (homotopy v) = 0
  base_incl : ∀ v, base (incl v) = 0
  base_homotopy : ∀ v, base (homotopy v) + homotopy (base v) + incl (proj v) = v
  filtration_zero : filtration 0 = ⊤
  filtration_length : filtration length = ⊥
  antitone : Antitone filtration
  incl_mem : ∀ i, incl (Pi.single i 1) ∈ filtration (level i)
  le_level : ∀ k, ∀ v ∈ filtration k, ∀ i, proj v i ≠ 0 → k ≤ level i
  homotopy_mem : ∀ k, ∀ v ∈ filtration k, homotopy v ∈ filtration k
  total_mem : ∀ T (z : ConfigPoint n 2), z.X = 0 → ∀ k, ∀ v ∈ filtration k,
    (cochainTotal M (constC v)).1 T z ∈ filtration k
  total_sub_base_mem : ∀ (z : ConfigPoint n 2) k, ∀ v ∈ filtration k,
    (cochainTotal M (constC v)).1 ∅ (scale 0 z) - base v ∈ filtration (k + 1)
  total_sub_total_mem : ∀ a (z z' : ConfigPoint n 2) k, ∀ v ∈ filtration k,
    (cochainTotal M (constC v)).1 {a} (scale 0 z) - (cochainTotal M (constC v)).1 {a} (scale 0 z') ∈
      filtration (k + 1)

namespace LeadingContraction

variable {n : ℕ} {M : MixedFactorization (configurationSpace n 2) (potential n)} {κ : Type}
  [DecidableEq κ] {ψ : κ → StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ} {q : κ → ℕ}
  (C : LeadingContraction M ψ q)
include C

theorem rep_incl (s : StrongGroup (GL (Fin n) ℂ) n 2) (i : κ) :
    M.rep (strongIncl _ n 2 s) (C.incl (Pi.single i 1)) = (ψ i s : ℂ) • C.incl (Pi.single i 1) := by
  have h := C.isDegreeMap_incl.equivariant s (Pi.single i 1)
  rw [zpow_zero, one_smul, diagRep_single, strongProj_strongIncl, map_smul] at h
  exact h.symm

theorem exists_regular (i : κ) : ∃ f ∈ equivGroupRing (regularFunctions (Fin n) ℂ) n 2,
    ∀ s, f (strongIncl _ n 2 s) = ψ i s :=
  ⟨_, regularMaps_complex.1 (linearMap_comp_mem_regularMaps (LinearMap.proj i ∘ₗ C.proj)
    (M.rational (C.incl (Pi.single i 1)))), fun s => by
      simp [C.rep_incl, C.proj_incl]⟩

theorem isParityRep [Fintype κ] :
    IsParityRep (regularFunctions (Fin n) ℂ) (diagRep ψ) (diagSign q) where
  rational := isRationalRep_diagRep fun i => by
    obtain ⟨f, hf, e⟩ := C.exists_regular i
    simpa only [e] using comp_strongProj_mem hf
  sign_sign := diagSign_diagSign
  sign_rep := diagSign_diagRep

theorem incl_mem_of_mem [Fintype κ] {k : ℕ} {v : M.carrier} (hv : v ∈ C.filtration k) :
    C.incl (C.proj v) ∈ C.filtration k := by
  rw [map_eq_sum_apply C.incl]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h : C.proj v i = 0
  · rw [h, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ _ (C.antitone (C.le_level k v hv i h) (C.incl_mem i))

/-- The difference from the identity of the Laplacian of the homotopy. -/
def remainder : Module.End ℂ ((configurationSpace n 2).cochains M.carrier) :=
  1 - (cochainTotal M * constantC _ (-1) C.homotopy + constantC _ (-1) C.homotopy * cochainTotal M +
    constantC _ 0 C.incl ∘ₗ constantC _ 0 C.proj)

theorem isFormMap_remainder [Fintype κ] :
    IsFormMap ⊤ 0 M.rep M.sign M.rep M.sign C.remainder := by
  have hM := isParityRep_rep M
  have h₁ := (C.isDegreeMap_homotopy.isFormMap (S := configurationSpace n 2) hM hM).anticommutator
    hM (isHomogeneousFor_top M.homogeneous)
  have h₂ := (C.isDegreeMap_incl.isFormMap (S := configurationSpace n 2) C.isParityRep hM).comp
    (C.isDegreeMap_proj.isFormMap hM C.isParityRep)
  have e : C.remainder = 1 + (-1 : ℂ) • ((cochainTotal M * constantC _ (-1) C.homotopy +
      constantC _ (-1) C.homotopy * cochainTotal M) +
        constantC _ 0 C.incl ∘ₗ constantC _ 0 C.proj) := by
    rw [remainder]
    module
  rw [e]
  exact isFormMap_one.add ((h₁.add h₂).smul _)

theorem remainder_constC (w : M.carrier) : C.remainder (constC w) =
    constC w - (cochainTotal M (constC (C.homotopy w)) +
      constantC _ (-1) C.homotopy (cochainTotal M (constC w)) + constC (C.incl (C.proj w))) := by
  simp only [remainder, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
    Module.End.one_apply, LinearMap.comp_apply, constantC_constC]

theorem remainder_mem [Fintype κ] (T : Finset (Root n 2)) (z : ConfigPoint n 2) (hz : z.X = 0)
    (k : ℕ) (w : M.carrier) (hw : w ∈ C.filtration k) :
    (C.remainder (constC w)).1 T z ∈ C.filtration k := by
  rw [C.remainder_constC]
  exact sub_mem (constC_apply_mem (S := configurationSpace n 2) hw T z) (add_mem (add_mem
    (C.total_mem T z hz k _ (C.homotopy_mem k w hw)) (Submodule.smul_mem _ _
      (C.homotopy_mem k _ (C.total_mem T z hz k w hw))))
        (constC_apply_mem (S := configurationSpace n 2) (C.incl_mem_of_mem hw) T z))

theorem remainder_mem_succ [Fintype κ] (z : ConfigPoint n 2) (k : ℕ) (w : M.carrier)
    (hw : w ∈ C.filtration k) :
    (C.remainder (constC w)).1 ∅ (scale 0 z) ∈ C.filtration (k + 1) := by
  have e : (C.remainder (constC w)).1 ∅ (scale 0 z) =
      -(((cochainTotal M (constC (C.homotopy w))).1 ∅ (scale 0 z) - C.base (C.homotopy w)) +
        C.homotopy ((cochainTotal M (constC w)).1 ∅ (scale 0 z) - C.base w)) := by
    have h := C.base_homotopy w
    have h₀ : ∀ v : M.carrier, (constC v : (configurationSpace n 2).cochains M.carrier).1 ∅
        (scale 0 z) = v := fun v => by rw [coe_constC, Forms.single_apply_self]
    rw [C.remainder_constC]
    show (constC w : (configurationSpace n 2).cochains M.carrier).1 ∅ (scale 0 z) -
      ((cochainTotal M (constC (C.homotopy w))).1 ∅ (scale 0 z) +
        ((-1 : ℂ) ^ (-1 : ℤ)) ^ (∅ : Finset (Root n 2)).card •
          C.homotopy ((cochainTotal M (constC w)).1 ∅ (scale 0 z)) +
            (constC (C.incl (C.proj w)) : (configurationSpace n 2).cochains M.carrier).1 ∅
              (scale 0 z)) = _
    rw [h₀, h₀, Finset.card_empty, pow_zero, one_smul, map_sub]
    nth_rewrite 1 [← h]
    abel
  rw [e]
  exact neg_mem (add_mem (C.total_sub_base_mem z k _ (C.homotopy_mem k w hw))
    (C.homotopy_mem _ _ (C.total_sub_base_mem z k w hw)))

/-- The contraction of the cochains. -/
def contraction [Fintype κ] {E : ℤ} (hE : lowest M.rep E = ⊥) :
    Contraction M (diagRep ψ) (diagSign q) where
  incl := constantC _ 0 C.incl
  proj := constantC _ 0 C.proj
  homotopy := constantC _ (-1) C.homotopy
  isFormMap_incl := C.isDegreeMap_incl.isFormMap C.isParityRep (isParityRep_rep M)
  isFormMap_proj := C.isDegreeMap_proj.isFormMap (isParityRep_rep M) C.isParityRep
  isFormMap_homotopy := C.isDegreeMap_homotopy.isFormMap (isParityRep_rep M) (isParityRep_rep M)
  proj_incl m := Subtype.ext (funext fun T => funext fun z => by
    simp [constantC_apply, C.proj_incl])
  homotopy_incl m := Subtype.ext (funext fun T => funext fun z => by
    simp [constantC_apply, C.homotopy_incl])
  proj_homotopy m := Subtype.ext (funext fun T => funext fun z => by
    simp [constantC_apply, C.proj_homotopy])
  homotopy_homotopy m := Subtype.ext (funext fun T => funext fun z => by
    simp [constantC_apply, C.homotopy_homotopy])
  nilpotent := exists_pow_eq_zero (isParityRep_rep M) C.isFormMap_remainder C.filtration_zero
    C.filtration_length hE C.remainder_mem_succ

/-! ### The entries of the smaller factorization -/

section Entries

variable [Fintype κ] {E : ℤ} (hE : lowest M.rep E = ⊥)

/-- The differentials on the sum of the characters. -/
def field : (configurationSpace n 2).Field (κ → ℂ) (κ → ℂ) :=
  operatorField ((C.contraction hE).total - ceC C.isParityRep.rational)

variable {hE}

omit C in
theorem isHomogeneous_field (hF : potential n ∈ (configurationSpace n 2).ring)
    (C : LeadingContraction M ψ q) : (configurationSpace n 2).IsHomogeneous (diagRep ψ) (diagSign q)
      (diagRep ψ) (diagSign q) 1 (C.field hE) :=
  isHomogeneous_of_for (isHomogeneousFor_operatorField C.isParityRep C.isParityRep
    ((C.contraction hE).isFormMap_total_sub hF C.isParityRep)).1

theorem entry_field (T : Finset (Root n 2)) (i j : κ) (z : ConfigPoint n 2) :
    entry (C.field hE) T i j z = C.proj (((C.contraction hE).inverse
      (cochainTotal M (constC (C.incl (Pi.single i 1))))).1 T z) j := by
  have h : ceC C.isParityRep.rational
      (constC (Pi.single i 1) : (configurationSpace n 2).cochains (κ → ℂ)) = 0 := by
    rw [ceC_constC]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [diagRep_rootSubgroup]
    rw [curveDeriv_const, map_zero, map_zero]
  have h' : ((C.contraction hE).total - ceC C.isParityRep.rational :
      Module.End ℂ ((configurationSpace n 2).cochains (κ → ℂ))) (constC (Pi.single i 1)) =
        constantC _ 0 C.proj ((C.contraction hE).inverse
          (cochainTotal M (constC (C.incl (Pi.single i 1))))) := by
    rw [LinearMap.sub_apply, h, sub_zero, ← constantC_constC (p := 0)]
    rfl
  show (((C.contraction hE).total - ceC C.isParityRep.rational :
    Module.End ℂ ((configurationSpace n 2).cochains (κ → ℂ))) (constC (Pi.single i 1))).1 T z j = _
  rw [h']
  exact congrFun (constantC_zero_apply (S := configurationSpace n 2) C.proj _ T z) j

theorem inverse_mem {k r : ℕ} {m : (configurationSpace n 2).cochains M.carrier}
    (hm : m ∈ leadingSpace C.filtration k r) :
    (C.contraction hE).inverse m ∈ leadingSpace C.filtration k r :=
  symm_mem_of_nilpotent (C.contraction hE).nilpotent (fun _ hm =>
    leadingSpace_antitone r.le_succ (map_mem_leadingSpace (isParityRep_rep M) C.isFormMap_remainder
      C.remainder_mem C.remainder_mem_succ hm)) hm

theorem inverse_sub_mem {k r : ℕ} {m : (configurationSpace n 2).cochains M.carrier}
    (hm : m ∈ leadingSpace C.filtration k r) :
    (C.contraction hE).inverse m - m ∈ leadingSpace C.filtration k (r + 1) := by
  have e : (C.contraction hE).inverse (m - C.remainder m) = m :=
    (congrArg (C.contraction hE).inverse (LinearMap.congr_fun (sub_sub_cancel 1 _) m)).trans
      ((LinearEquiv.ofBijective _
        (bijective_of_nilpotent (C.contraction hE).nilpotent)).symm_apply_apply m)
  have e' : (C.contraction hE).inverse m - m = (C.contraction hE).inverse (C.remainder m) := by
    nth_rewrite 2 [← e]
    rw [map_sub, sub_sub_cancel]
  rw [e']
  exact C.inverse_mem (map_mem_leadingSpace (isParityRep_rep M) C.isFormMap_remainder
    C.remainder_mem C.remainder_mem_succ hm)

omit [Fintype κ] in
theorem total_mem_leadingSpace (i : κ) : cochainTotal M (constC (C.incl (Pi.single i 1))) ∈
    leadingSpace C.filtration (C.level i) 1 :=
  ⟨fun T z hz => C.total_mem T z hz _ _ (C.incl_mem i), fun T z hT => by
    have h := C.total_sub_base_mem z _ _ (C.incl_mem i)
    rw [C.base_incl, sub_zero] at h
    rwa [Finset.card_eq_zero.1 (Nat.lt_one_iff.1 hT)]⟩

theorem level_le (T : Finset (Root n 2)) {i j : κ} {z : ConfigPoint n 2} (hz : z.X = 0)
    (h : entry (C.field hE) T i j z ≠ 0) : C.level i ≤ C.level j := by
  rw [C.entry_field] at h
  exact C.le_level _ _ ((C.inverse_mem (C.total_mem_leadingSpace i)).1 T z hz) j h

omit [Fintype κ] in
theorem eq_zero_of_mem {k : ℕ} {v : M.carrier} (hv : v ∈ C.filtration (k + 1)) {j : κ}
    (h : C.level j = k) : C.proj v j = 0 := by
  by_contra h'
  have := C.le_level _ v hv j h'
  omega

theorem entry_empty {i j : κ} (h : C.level j = C.level i) (z : ConfigPoint n 2) :
    entry (C.field hE) ∅ i j (scale 0 z) = 0 := by
  rw [C.entry_field]
  exact C.eq_zero_of_mem ((C.inverse_mem (C.total_mem_leadingSpace i)).2 ∅ z (by simp)) h

theorem entry_singleton {i j : κ} (h : C.level j = C.level i) (a : Root n 2)
    (z z' : ConfigPoint n 2) : entry (C.field hE) {a} i j (scale 0 z) =
      entry (C.field hE) {a} i j (scale 0 z') := by
  have key : ∀ z, entry (C.field hE) {a} i j (scale 0 z) =
      C.proj ((cochainTotal M (constC (C.incl (Pi.single i 1)))).1 {a} (scale 0 z)) j := fun z => by
    rw [C.entry_field, ← sub_eq_zero]
    refine Eq.trans ?_ (C.eq_zero_of_mem ((C.inverse_sub_mem (hE := hE)
      (C.total_mem_leadingSpace i)).2 {a} z (by simp)) h)
    exact (congrFun (map_sub C.proj _ _) j).symm
  rw [key, key, ← sub_eq_zero]
  exact (congrFun (map_sub C.proj _ _) j).symm.trans
    (C.eq_zero_of_mem (C.total_sub_total_mem a z z' _ _ (C.incl_mem i)) h)

/-- A one-parameter subgroup that scales the matrices of a configuration bounds the exponents of the
characters between which the differentials have an entry. -/
theorem exponent_le {γ : ℂˣ →* StrongGroup (GL (Fin n) ℂ) n 2} {e : κ → ℤ}
    (he : ∀ i s, (ψ i (γ s) : ℂ) = s ^ e i) {T : Finset (Root n 2)} {w : ℤ}
    (hw : ∀ s, (monomialWeight _ T (γ s) : ℂ) * (γ s).2.2.2 = s ^ w) {z : ConfigPoint n 2}
    (hz : ∀ s : ℂˣ, strongIncl _ n 2 (γ s) • z = scale ((s : ℂ) ^ 2) z) {i j : κ}
    (h : entry (C.field hE) T i j z ≠ 0) :
    e i ≤ e j + w ∧ (e i = e j + w → entry (C.field hE) T i j (scale 0 z) ≠ 0) := by
  have hf := isHomogeneous_field (hE := hE) (potential_mem n) C
  have hp : (fun t : ℂ => entry (C.field hE) T i j (scale (t ^ 2) z)) ∈ polyRing :=
    regularMaps_complex.1 (scale_vec_mem_polyRing (regularMaps_complex.2 (hf.entry_mem T i j)) z)
  obtain ⟨h₁, h₂⟩ := exponent_nonneg hp (m := e j + w - e i) h fun s => by
    have h₀ := hf.entry_smul T i j (γ s) z
    rw [he, he, zpow_one, hw] at h₀
    rw [zpow_sub₀ s.ne_zero, zpow_add₀ s.ne_zero, div_mul_eq_mul_div, eq_div_iff
      (zpow_ne_zero _ s.ne_zero), mul_comm ((s : ℂ) ^ e j), ← h₀]
    exact congrArg (fun y => entry (C.field hE) T i j y * (s : ℂ) ^ e i) (hz s).symm
  refine ⟨by omega, fun h₃ => ?_⟩
  have := h₂ (by omega)
  rw [zero_pow two_ne_zero] at this
  rwa [this]

end Entries

/-- **Reduction.**  The factorization is isomorphic to a unipotent one in the homotopy category. -/
theorem exists_isUnipotent [Finite κ] (hG : ∀ g, M.rep (g, 1, 1) = 1) {E : ℤ}
    (hE : lowest M.rep E = ⊥) :
    ∃ Z : MixedFactorization (configurationSpace n 2) (potential n), IsUnipotent Z ∧
      Nonempty ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj Z ≅
        (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj M) := by
  have := Fintype.ofFinite κ
  have hexp : ∀ (a : Fin 2 → Fin n → ℤ) b c, ∃ e : κ → ℤ, ∀ i s,
      (ψ i (cocharacter _ a b c s) : ℂ) = s ^ e i := fun a b c => by
    have h : ∀ i, ∃ e : ℤ, ∀ s, (ψ i (cocharacter _ a b c s) : ℂ) = s ^ e := fun i => by
      obtain ⟨f, hf, e⟩ := C.exists_regular i
      exact exists_exponent hf e a b c
    choose e he using h
    exact ⟨e, he⟩
  obtain ⟨e, he⟩ := hexp 0 (-1) 2
  obtain ⟨l, hl⟩ := hexp 0 1 0
  obtain ⟨η, hη⟩ := hexp (fun _ i => -(i : ℤ)) 0 0
  have h₁ : ∀ {T : Finset (Root n 2)} {i j : κ} {z : ConfigPoint n 2},
      entry (C.field hE) T i j z ≠ 0 → e i ≤ e j + (2 - 2 * T.card) ∧
        (e i = e j + (2 - 2 * T.card) → entry (C.field hE) T i j (scale 0 z) ≠ 0) := by
    intro T i j z h
    have hs : ∀ s, cocharacter (GL (Fin n) ℂ) 0 (-1) 2 s = scaling n 2 s := fun s =>
      Prod.ext rfl (Prod.ext (funext fun k => funext fun i => zpow_zero s)
        (Prod.ext (zpow_neg_one s) (zpow_ofNat s 2)))
    refine C.exponent_le he (fun s => ?_) (fun s => ?_) h
    · rw [hs, monomialWeight_scaling, sub_eq_add_neg, add_comm, zpow_add₀ s.ne_zero, neg_mul]
      simp [scaling]
    · rw [hs, scaling_smul]
  have h₂ : ∀ {T : Finset (Root n 2)} {i j : κ} {z : ConfigPoint n 2}, z.X = 0 →
      entry (C.field hE) T i j z ≠ 0 → l i ≤ l j ∧
        (l i = l j → entry (C.field hE) T i j (scale 0 z) ≠ 0) := by
    intro T i j z hz h
    have h' := C.exponent_le hl (T := T) (w := 0) (fun s => ?_) (fun s => ?_) h
    · simpa using h'
    · simp [monomialWeight, rootWeight, cocharacter]
    · refine ConfigPoint.ext ?_ ?_ ?_
      · simp [smul_X, scale, hz]
      · funext k
        have hb : (borelDiag fun _ : Fin n => (1 : ℂˣ)) = 1 := map_one borelDiag
        simp [smul_g, cocharacter, scale, strongIncl, hb]
      · funext k
        simp [smul_Y, cocharacter, scale, strongIncl]
  have h₃ : ∀ {a : Root n 2} {i j : κ} {z : ConfigPoint n 2}, C.level j = C.level i →
      entry (C.field hE) {a} i j (scale 0 z) ≠ 0 → η i < η j := by
    intro a i j z hij h
    let s : StrongGroup (GL (Fin n) ℂ) n 2 :=
      cocharacter _ (fun _ i => -(i : ℤ)) 0 0 (Units.mk0 2 two_ne_zero)
    have h₀ := (isHomogeneous_field (hE := hE) (potential_mem n) C).entry_smul {a} i j s (scale 0 z)
    have h₄ : strongIncl _ n 2 s • scale 0 z = scale 0 (strongIncl _ n 2 s • z) :=
      ConfigPoint.ext (by simp [smul_X, scale]) rfl (funext fun k => by simp [smul_Y, scale])
    have h₅ : (monomialWeight _ {a} s : ℂ) * (s.2.2.2 : ℂ) ^ (1 : ℤ) =
        2 ^ ((a.row : ℤ) - a.col) := by
      simp [monomialWeight, rootWeight, s, cocharacter, zpow_sub₀, div_eq_mul_inv, mul_comm]
    have h₆ := (congrArg (fun y => entry (C.field hE) {a} i j y * (ψ i s : ℂ)) h₄).symm.trans h₀
    simp only [C.entry_singleton hij a _ z, h₅, s, hη, Units.val_mk0] at h₆
    have h₇ : (2 : ℂ) ^ η i = 2 ^ ((a.row : ℤ) - a.col + η j) := by
      rw [zpow_add₀ two_ne_zero]
      exact mul_left_cancel₀ h (h₆.trans (mul_comm _ _))
    have h₈ := zpow_right_injective₀ (two_pos (α := ℝ)) (by norm_num)
      (Complex.ofReal_injective (by simpa using h₇))
    have := a.row_lt_col
    omega
  have h₅ : ∀ {T : Finset (Root n 2)} {i j : κ} {z : ConfigPoint n 2}, T ≠ ∅ →
      entry (C.field hE) T i j (scale 0 z) ≠ 0 → e i < e j ∨ e i = e j ∧
        (C.level j = C.level i → η i < η j) := by
    intro T i j z hT h
    have h₆ := (h₁ h).1
    have h₇ := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hT)
    rcases h₆.lt_or_eq with h₈ | h₈
    · exact Or.inl (by omega)
    · by_cases h₉ : T.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h₉
        exact Or.inr ⟨by simpa using h₈, fun hij => h₃ hij h⟩
      · exact Or.inl (by omega)
  obtain ⟨g₁, hg₁⟩ := exists_level fun i => toLex (e i, toLex (C.level i, η i))
  obtain ⟨g₂, hg₂⟩ := exists_level fun i => toLex (C.level i, toLex (l i, toLex (e i, η i)))
  have h₆ : ∀ {T : Finset (Root n 2)} {i j : κ} {z : ConfigPoint n 2}, T ≠ ∅ →
      entry (C.field hE) T i j z ≠ 0 → g₁ i < g₁ j := by
    intro T i j z hT h
    refine hg₁ i j (Prod.Lex.toLex_lt_toLex.2 ?_)
    obtain ⟨h₇, h₈⟩ := h₁ h
    have h₉ := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hT)
    by_cases hij : e i < e j
    · exact Or.inl hij
    · have h₀ := h₈ (by omega)
      obtain h' | ⟨h', h''⟩ := h₅ hT h₀
      · exact absurd h' hij
      · refine Or.inr ⟨h', Prod.Lex.toLex_lt_toLex.2 ?_⟩
        obtain h | h := (C.level_le T (scale_zero_X z) h₀).lt_or_eq
        · exact Or.inl h
        · exact Or.inr ⟨h, h'' h.symm⟩
  have h₇ : ∀ {T : Finset (Root n 2)} {i j : κ} {z : ConfigPoint n 2}, z.X = 0 →
      entry (C.field hE) T i j z ≠ 0 → g₂ i < g₂ j := by
    intro T i j z hz h
    refine hg₂ i j (Prod.Lex.toLex_lt_toLex.2 ?_)
    obtain hij | hij := (C.level_le T hz h).lt_or_eq
    · exact Or.inl hij
    · refine Or.inr ⟨hij, Prod.Lex.toLex_lt_toLex.2 ?_⟩
      obtain ⟨h₈, h₉⟩ := h₂ hz h
      obtain h' | h' := h₈.lt_or_eq
      · exact Or.inl h'
      · have h₀ := h₉ h'
        refine Or.inr ⟨h', Prod.Lex.toLex_lt_toLex.2 ?_⟩
        have hT : T ≠ ∅ := fun hT => h₀ (by rw [hT, C.entry_empty hij.symm])
        exact (h₅ hT h₀).imp_right fun h => ⟨h.1, h.2 hij.symm⟩
  let Φ (k : ℕ) : Submodule ℂ (κ → ℂ) := Submodule.pi {i | g₁ i < k} fun _ => ⊥
  have hmem : ∀ k w, w ∈ Φ k ↔ ∀ i, g₁ i < k → w i = 0 := fun k w => by simp [Φ]
  have hΦ : ∃ (N : ℕ) (Φ : ℕ → Submodule ℂ (κ → ℂ)), Φ 0 = ⊤ ∧ Φ N = ⊥ ∧ Antitone Φ ∧
      (∀ k h, ∀ w ∈ Φ k, diagRep ψ h w ∈ Φ k) ∧ (∀ k, ∀ w ∈ Φ k, diagSign q w ∈ Φ k) ∧
        ∀ T : Finset (Root n 2), T ≠ ∅ → ∀ z k, ∀ w ∈ Φ k, C.field hE T z w ∈ Φ (k + 1) := by
    refine ⟨Finset.univ.sup g₁ + 1, Φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact eq_top_iff.2 fun w _ => (hmem 0 w).2 fun i hi => absurd hi (Nat.not_lt_zero _)
    · exact eq_bot_iff.2 fun w hw => funext fun i => (hmem _ w).1 hw i
        (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))
    · exact fun k k' h w hw => (hmem k w).2 fun i hi => (hmem k' w).1 hw i (hi.trans_le h)
    · exact fun k h w hw => (hmem k _).2 fun i hi => by simp [(hmem k w).1 hw i hi]
    · exact fun k w hw => (hmem k _).2 fun i hi => by simp [(hmem k w).1 hw i hi]
    · refine fun T hT z k w hw => (hmem _ _).2 fun j hj => ?_
      rw [apply_eq_sum_entry]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h : entry (C.field hE) T i j z = 0
      · rw [h, mul_zero]
      · rw [(hmem k w).1 hw i ((h₆ hT h).trans_le (Nat.lt_succ_iff.1 hj)), zero_mul]
  refine ⟨(C.contraction hE).object (potential_mem n) C.isParityRep hΦ, ⟨fun g => ?_,
    fun a t => ?_, κ, ‹_›, Pi.basisFun ℂ κ, g₂, fun h i => ⟨ψ i (strongProj _ n 2 h), ?_⟩,
      fun i => ⟨(-1) ^ q i, ?_⟩, fun T z hz i j h => h₇ hz (T := T) ?_⟩,
    (C.contraction hE).nonempty_iso (potential_mem n) C.isParityRep hΦ⟩
  · refine LinearMap.ext fun w => funext fun i => ?_
    have h := congrArg C.proj (C.rep_incl (g, 1, 1) i)
    rw [map_smul, C.proj_incl, show strongIncl _ n 2 (g, 1, 1) = (g, 1, 1) from
      Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDiag) rfl), hG, Module.End.one_apply,
      C.proj_incl] at h
    have h' := congrFun h i
    simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, mul_one] at h'
    have e : strongProj (GL (Fin n) ℂ) n 2 (g, 1, 1) = (g, 1, 1) :=
      Prod.ext rfl (Prod.ext (funext fun k => funext fun i => map_one (borelEntry i)) rfl)
    show diagRep ψ (g, 1, 1) w i = w i
    rw [diagRep_apply, e, ← h', one_mul]
  · exact LinearMap.ext fun w => diagRep_rootSubgroup a t w
  · show diagRep ψ _ _ = _
    rw [Pi.basisFun_apply, diagRep_single]
  · show diagSign q _ = _
    rw [Pi.basisFun_apply, diagSign_single]
  · rw [Pi.basisFun_repr, Pi.basisFun_apply] at h
    exact h

end LeadingContraction

end FurtherNotions.OblomkovRozansky
