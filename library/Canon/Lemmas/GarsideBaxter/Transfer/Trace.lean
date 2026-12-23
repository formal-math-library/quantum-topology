/-
Traces over weight spaces depend on q-characters only.
-/
import Canon.Lemmas.GarsideBaxter.QChar.Multiplicity
import Canon.Lemmas.GarsideBaxter.Transfer.BlockTrace

/-!
# Traces over weight spaces and q-characters

The trace of an element of the Borel algebra over a weight space is additive on short exact
sequences of category `O`.  As local composition series exist and the q-characters of the simple
objects are unitriangular, a linear relation between q-characters holds between these traces, so
transfer matrices are additive and depend on q-characters only.

## Main statements

* `GarsideBaxter.Transfer.spaceTrace_add_of_exact`.
* `GarsideBaxter.Transfer.sum_spaceTrace_eq_zero`.
* `GarsideBaxter.Transfer.weightTrace_eq_of_qCharacter_eq`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel
open GarsideBaxter.Borel (Below iSupIndep_weightSpace exists_highestVector phi_mem_borel
  IsSimpleOfLWeight.nonempty_equiv below_of_weightSpace_ne_bot)
open GarsideBaxter.QChar
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [Fintype I] [DecidableEq I] in
/-- A weight is determined by its values on the `k_i` when `q` is no root of unity. -/
theorem weightCharacter_injective (hq : ¬ IsOfFinOrder q) :
    Function.Injective (weightCharacter C q) := fun _ _ h => funext fun i =>
  injective_zpow_iff_not_isOfFinOrder.2 (Borel.not_isOfFinOrder_qPow hq i) (congrFun h i)

section space

variable (C q)

/-- The trace of an element over the weight space of weight `ω` of a module. -/
noncomputable def spaceTrace (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
    [IsScalarTower ℂ (borel C q) V] (ω : I → ℂˣ) : borel C q →ₗ[ℂ] ℂ :=
  blockTrace (Borel.weightSpace C q V) ω ∘ₗ (Algebra.lsmul ℂ ℂ V).toLinearMap

/-- The weight traces of the transfer matrices are traces over weight spaces. -/
theorem weightTrace_eq (V : ModuleCat.{0} (borel C q)) (y : I → ℤ) :
    weightTrace C q V y = spaceTrace C q V (weightCharacter C q y) := rfl

variable {C q}
variable {N V P : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V] [AddCommGroup N] [Module ℂ N] [Module (borel C q) N]
  [IsScalarTower ℂ (borel C q) N] [AddCommGroup P] [Module ℂ P] [Module (borel C q) P]
  [IsScalarTower ℂ (borel C q) P]

/-- There is no trace over a weight space that vanishes. -/
theorem spaceTrace_eq_zero {ω : I → ℂˣ} (h : Borel.weightSpace C q V ω = ⊥) :
    spaceTrace C q V ω = 0 := LinearMap.ext fun x => by
  have := Submodule.subsingleton_iff_eq_bot.2 h
  simp [spaceTrace, blockTrace, Subsingleton.elim (componentProjection (Borel.weightSpace C q V) ω
    ∘ₗ Algebra.lsmul ℂ ℂ V x ∘ₗ (Borel.weightSpace C q V ω).subtype) 0]

/-- **Additivity.** The traces over a weight space add up on short exact sequences. -/
theorem spaceTrace_add_of_exact (hV : IsCategoryO C q V) (f : N →ₗ[borel C q] V)
    (g : V →ₗ[borel C q] P) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) (ω : I → ℂˣ) :
    spaceTrace C q V ω = spaceTrace C q N ω + spaceTrace C q P ω := LinearMap.ext fun x => by
  have := hV.2.1 ω
  exact blockTrace_add_of_exact (iSupIndep_weightSpace C q N)
    (iSup_weightSpace_of_injective hV.1 hf)
    (iSupIndep_weightSpace C q V) hV.1 (iSupIndep_weightSpace C q P)
    (isCategoryO_of_surjective hV hg).1
    (f := f.restrictScalars ℂ) (g := g.restrictScalars ℂ) hf
    (fun v => hex v) (fun _ _ h => apply_mem_weightSpace f h) ω
    (map_weightSpace_of_surjective hV.1 hg ω) (fun _ _ h => apply_mem_weightSpace g h)
    (fun v => (f.map_smul x v).symm) fun v => g.map_smul x v

/-- A zero module has no trace. -/
theorem spaceTrace_of_subsingleton [Subsingleton V] (ω : I → ℂˣ) : spaceTrace C q V ω = 0 :=
  spaceTrace_eq_zero (Submodule.eq_bot_of_subsingleton)

/-- Isomorphic modules have the same traces over weight spaces. -/
theorem spaceTrace_congr (hV : IsCategoryO C q V) (e : N ≃ₗ[borel C q] V) (ω : I → ℂˣ) :
    spaceTrace C q N ω = spaceTrace C q V ω := by
  rw [spaceTrace_add_of_exact hV e.toLinearMap (⊤ : Submodule (borel C q) V).mkQ e.injective
    (Submodule.mkQ_surjective _)
    (LinearMap.exact_iff.2 (by rw [Submodule.ker_mkQ, LinearEquiv.range]))]
  have : Subsingleton (V ⧸ (⊤ : Submodule (borel C q) V)) :=
    Submodule.Quotient.subsingleton_iff.2 rfl
  rw [spaceTrace_of_subsingleton (V := V ⧸ (⊤ : Submodule (borel C q) V)), add_zero]

/-- The trace over a weight space is the sum over the steps of a chain from `⊥` to `⊤`. -/
theorem spaceTrace_eq_sum_steps (hV : IsCategoryO C q V)
    (s : LTSeries (Submodule (borel C q) V)) (h0 : s.head = ⊥) (h1 : s.last = ⊤) (ω : I → ℂˣ) :
    spaceTrace C q V ω = ∑ r : Fin s.length,
      spaceTrace C q (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) ω := by
  let c : Fin (s.length + 1) → borel C q →ₗ[ℂ] ℂ := fun r => spaceTrace C q (s r) ω
  have hc : ∀ r : Fin s.length, spaceTrace C q
      (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) ω =
        c r.succ - c r.castSucc := fun r => by
    rw [eq_sub_iff_add_eq, add_comm]
    exact (spaceTrace_add_of_exact (isCategoryO_of_injective hV (s r.succ).injective_subtype)
      (Submodule.inclusion (s.step r).le) ((s r.castSucc).submoduleOf (s r.succ)).mkQ
      (Submodule.inclusion_injective _) (Submodule.mkQ_surjective _)
      (LinearMap.exact_iff.2 (by rw [Submodule.ker_mkQ, Submodule.range_inclusion]; rfl)) ω).symm
  have htel : ∑ r : Fin s.length, (c r.succ - c r.castSucc) = c (Fin.last _) - c 0 := by
    have h := (Fin.sum_univ_succ c).symm.trans (Fin.sum_univ_castSucc c)
    rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, add_comm, h, add_comm]
  rw [Finset.sum_congr rfl fun r _ => hc r, htel]
  have : Subsingleton (s 0) := by
    rw [show s 0 = ⊥ from h0]
    infer_instance
  change _ = spaceTrace C q (s (Fin.last _)) ω - spaceTrace C q (s 0) ω
  rw [spaceTrace_of_subsingleton (V := s 0), sub_zero]
  exact (spaceTrace_congr hV (LinearEquiv.ofTop _ h1) ω).symm

end space

section weight

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

/-- An element of weight `μ` moves the weight spaces by `μ`. -/
theorem smul_mem_weightSpace {μ : I → ℤ} {b : borel C q}
    (hb : (b : QuantumLoop C q) ∈ _root_.QuantumAffine.adWeight C (qPow C q) (Borel.loopK C q) μ)
    {ω : I → ℂˣ} {v : V}
    (hv : v ∈ Borel.weightSpace C q V ω) :
    b • v ∈ Borel.weightSpace C q V (Borel.rootWeight C q μ * ω) :=
  QChar.mem_weightSpace.2 fun i => by
    have h : QuantumAffine.Borel.k C q 1 i * b = ((qPow C q i ^ C.toWeight μ i : ℂˣ) : ℂ) •
        (b * QuantumAffine.Borel.k C q 1 i) :=
      Subtype.ext (_root_.QuantumAffine.mem_adWeight.1 hb i)
    rw [← mul_smul, h, smul_assoc, mul_smul, QChar.mem_weightSpace.1 hv i, smul_comm b, smul_smul]
    rfl

/-- An element of nonzero weight has no trace on a weight space. -/
theorem spaceTrace_eq_zero_of_adWeight (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (htop : (⨆ ω, Borel.weightSpace C q V ω) = ⊤) {μ : I → ℤ} (hμ : μ ≠ 0) {b : borel C q}
    (hb : (b : QuantumLoop C q) ∈ _root_.QuantumAffine.adWeight C (qPow C q) (Borel.loopK C q) μ)
    (ω : I → ℂˣ) :
    spaceTrace C q V ω b = 0 :=
  blockTrace_eq_zero (Borel.iSupIndep_weightSpace C q V) htop
    (fun h => hμ (Borel.rootWeight_injective hC hq
      ((mul_eq_right.1 h).trans (Borel.rootWeight_zero (C := C) (q := q)).symm)))
    fun _ hv => smul_mem_weightSpace hb hv

end weight

open scoped Classical in
variable (C q) in
/-- The trace over a weight space of an `L(Ψ)` of category `O`, zero when there is none. -/
noncomputable def simpleTrace (Ψ : I → PowerSeries ℂ) (ω : I → ℂˣ) : borel C q →ₗ[ℂ] ℂ :=
  if h : ∃ L : ModuleCat.{0} (borel C q), IsCategoryO C q L ∧ IsSimpleOfLWeight C q L Ψ then
    spaceTrace C q h.choose ω
  else 0

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- **Traces and q-characters near a weight.** At a weight `ω` an object of category `O` has the
q-character and the traces of finitely many simple objects of weights `≥ ω`. -/
theorem exists_steps {V : Type} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
    [IsScalarTower ℂ (borel C q) V] (hV : IsCategoryO C q V) (ω : I → ℂˣ) :
    ∃ (n : ℕ) (t : Finset (Fin n)) (Ψ : Fin n → I → PowerSeries ℂ),
      (∀ r ∈ t, AboveAt C q ω (Ψ r) ∧
        ∃ L : ModuleCat.{0} (borel C q), IsCategoryO C q L ∧ IsSimpleOfLWeight C q L (Ψ r)) ∧
      (∀ Φ, AboveAt C q ω Φ →
        GarsideBaxter.Borel.qCharacter C q V Φ = ∑ r ∈ t, simpleCharacter C q (Ψ r) Φ) ∧
      spaceTrace C q V ω = ∑ r ∈ t, simpleTrace C q (Ψ r) ω := by
  classical
  obtain ⟨s, h0, h1, hgood⟩ := exists_localSeries hC hind hq hV ω (bot_le : (⊥ : Submodule
    (borel C q) V) ≤ ⊤)
  set G : Fin s.length → (I → PowerSeries ℂ) → Prop := fun r Ψ => IsSimpleOfLWeight C q
    (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) Ψ
  have hO : ∀ r : Fin s.length, IsCategoryO C q
      (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) :=
    fun r => isCategoryO_subquotient hV _ _
  set P : Fin s.length → Prop := fun r => ∃ Ψ, AboveAt C q ω Ψ ∧ G r Ψ
  set Ψ : Fin s.length → I → PowerSeries ℂ := fun r => if h : P r then h.choose else 1 with hΨdef
  have hΨ : ∀ r, P r → AboveAt C q ω (Ψ r) ∧ G r (Ψ r) := fun r h => by
    simp only [hΨdef, dif_pos h]
    exact h.choose_spec
  have hskip : ∀ r, ¬ P r → ∀ ν, Below C q ω ν →
      Borel.weightSpace C q (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) ν = ⊥ := by
    intro r hr
    rcases hgood r with ⟨Φ, hΦ⟩ | hbot
    · intro ν hν
      by_contra hne
      have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight hΦ
      obtain ⟨μ, v, hv0, -, hμ, hv, -, -, htop⟩ := exists_highestVector hC hind hq hΦ.2
      exact hr ⟨Φ, ⟨μ, hν.trans (below_of_weightSpace_ne_bot hv htop hne),
        fun i => (hμ i).symm⟩, hΦ⟩
    · exact hbot
  refine ⟨s.length, Finset.univ.filter P, Ψ, fun r hr => ?_, fun Φ hΦ => ?_, ?_⟩
  · obtain ⟨ha, hg⟩ := hΨ r (Finset.mem_filter.1 hr).2
    exact ⟨ha, exists_moduleCat (hO r) hg⟩
  · have hzero : ∀ (W : Submodule (borel C q) V), Subsingleton W →
        GarsideBaxter.Borel.qCharacter C q W = 0 := fun W _ => qCharacter_of_subsingleton
    have : Subsingleton (V ⧸ s.last) := Submodule.Quotient.subsingleton_iff.2 h1
    rw [qCharacter_eq_sum_steps hC hind hq hV s, hzero s.head (by rw [h0]; infer_instance),
      qCharacter_of_subsingleton (V := V ⧸ s.last), zero_add, add_zero, Finset.sum_apply,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h
    · rw [simpleCharacter_eq hC hind hq (hO r) (hΨ r h).2 (exists_moduleCat (hO r) (hΨ r h).2)]
    · exact qCharacter_eq_zero_of_weightSpace hC hind hq (hO r) (hskip r h) hΦ
  · rw [spaceTrace_eq_sum_steps hV s h0 h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h
    · have hex := exists_moduleCat (hO r) (hΨ r h).2
      rw [simpleTrace, dif_pos hex]
      obtain ⟨e⟩ := IsSimpleOfLWeight.nonempty_equiv hC hind hq hex.choose_spec.2 (hΨ r h).2
      exact (spaceTrace_congr (hO r) e ω).symm
    · exact spaceTrace_eq_zero (hskip r h ω (Below.refl ω))

/-- **A linear relation between q-characters holds between the traces over weight spaces.** -/
theorem sum_spaceTrace_eq_zero {ι : Type*} (S : Finset ι) (k : ι → ℤ)
    (V : ι → ModuleCat.{0} (borel C q)) (hV : ∀ m ∈ S, IsCategoryO C q (V m))
    (h : ∑ m ∈ S, k m • GarsideBaxter.Borel.qCharacter C q (V m) = 0) (ω : I → ℂˣ) :
    ∑ m ∈ S, k m • spaceTrace C q (V m) ω = 0 := by
  classical
  choose n t Ψ hΨ hchar htr using fun m : S => exists_steps hC hind hq (hV m m.2) ω
  set T := S.attach.sigma t
  set c : (I → PowerSeries ℂ) → ℤ := fun Θ => ∑ p ∈ T, if Ψ p.1 p.2 = Θ then k p.1 else 0
  set F := T.image fun p => Ψ p.1 p.2
  have hmem : ∀ Θ, c Θ ≠ 0 → Θ ∈ F := fun Θ hΘ => by
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hΘ
    refine Finset.mem_image.2 ⟨p, hp, ?_⟩
    by_contra hne'
    exact hne (if_neg hne')
  have hF : ∀ Θ ∈ F, AboveAt C q ω Θ ∧
      ∃ L : ModuleCat.{0} (borel C q), IsCategoryO C q L ∧ IsSimpleOfLWeight C q L Θ := by
    rintro _ hΘ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hΘ
    exact hΨ p.1 p.2 (Finset.mem_sigma.1 hp).2
  have hswap : ∀ {M : Type} [AddCommGroup M] (g : (I → PowerSeries ℂ) → M),
      ∑ Θ ∈ F, c Θ • g Θ = ∑ m ∈ S.attach, k m • ∑ r ∈ t m, g (Ψ m r) := by
    intro M _ g
    simp only [c, Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun p hp => by
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem _ hp)], Finset.sum_sigma]
    exact Finset.sum_congr rfl fun m _ =>
      (Finset.smul_sum (r := k m) (f := fun r => g (Ψ m r))).symm
  have hc : c = 0 := funext fun Θ => by
    by_contra hne
    refine hne (eq_zero_of_expansion_eq_zero hC hind hq
      (mem_admissible_of_finset hmem fun Θ hΘ => (hF Θ hΘ).2) (ω := ω) (fun Φ hΦ => ?_)
      (hF Θ (hmem Θ hne)).1)
    rw [expansion, finsum_eq_sum_of_support_subset (s := F) _ fun Θ' h' => Finset.mem_coe.2
      (hmem Θ' fun h0 => h' (by simp [h0]))]
    simp only [← smul_eq_mul]
    rw [hswap fun Θ' => simpleCharacter C q Θ' Φ, Finset.sum_congr rfl fun m _ => by
      rw [← hchar m Φ hΦ], Finset.sum_attach S fun m => k m • Borel.qCharacter C q (V m) Φ]
    simpa [Finset.sum_apply] using congrFun h Φ
  rw [← Finset.sum_attach S fun m => k m • spaceTrace C q (V m) ω,
    Finset.sum_congr rfl fun m _ => by rw [htr m], ← hswap fun Θ => simpleTrace C q Θ ω]
  simp [hc]

/-- **The weight traces depend on the q-character only.** -/
theorem weightTrace_eq_of_qCharacter_eq {V V' : ModuleCat.{0} (borel C q)}
    (hV : IsCategoryO C q V) (hV' : IsCategoryO C q V')
    (h : GarsideBaxter.Borel.qCharacter C q V = GarsideBaxter.Borel.qCharacter C q V')
    (y : I → ℤ) : weightTrace C q V y = weightTrace C q V' y := by
  have := sum_spaceTrace_eq_zero hC hind hq Finset.univ ![1, -1] ![V, V']
    (Fin.forall_fin_two.2 ⟨fun _ => hV, fun _ => hV'⟩)
    (by funext Φ; simp [Finset.sum_apply, congrFun h Φ])
    (weightCharacter C q y)
  rw [weightTrace_eq, weightTrace_eq, ← sub_eq_zero, sub_eq_add_neg]
  simpa [Fin.sum_univ_two] using this

end GarsideBaxter.Transfer
