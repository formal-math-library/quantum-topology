/-
Quantum semi-invariants of a quiver are morphisms from a character pulled back along Frobenius.
-/
import Canon.Lemmas.FurtherNotions.QuantumQuiver.FrobeniusEmbeddings
import Canon.Lemmas.FurtherNotions.QuantumQuiver.FullEquivariance
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.InvariantRep

/-!
# Quantum semi-invariants and characters

At a root of unity `q` of odd order `ℓ > 1` the semi-invariants of `D_q(Mat(Q, d))°` modulo the
quantum moment ideal `I_q`, for the character `θ ^ m` of `GL_d`, are the elements on whose class
Lusztig's quantum group acts through its quantum Frobenius homomorphism and `θ ^ m`: the morphisms
from `Fr^* (θ ^ m)` to `D_q / I_q`.

## Main results

* `FurtherNotions.QuantumQuiver.exists_character`: the characters of `U(𝔤)` given by weights.
* `FurtherNotions.QuantumQuiver.mem_semiInvariants_iff_exists_character`: the semi-invariants.
-/

noncomputable section

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver ReductiveDatum
open FurtherProofs.QuiverAzumaya hiding act_K_weightPiece act_E_mem_weightPiece
  act_F_mem_weightPiece

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherNotions.QuantumQuiver

/-- A vector that the generators of an algebra scale by a character, modulo a subrepresentation,
is scaled by it. -/
theorem apply_sub_smul_mem_of_adjoin {H V : Type*} [Ring H] [Algebra ℂ H] [AddCommGroup V]
    [Module ℂ V] {S : Set H} (hS : Algebra.adjoin ℂ S = ⊤) {T : H →ₐ[ℂ] Module.End ℂ V}
    {N : Submodule ℂ V} (hN : ∀ h, ∀ v ∈ N, T h v ∈ N) {f : H →ₐ[ℂ] ℂ} {v : V}
    (h : ∀ s ∈ S, T s v - f s • v ∈ N) (x : H) : T x v - f x • v ∈ N := by
  have hx : x ∈ Algebra.adjoin ℂ S := hS ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem s hs => exact h s hs
  | algebraMap r => simp [Module.algebraMap_end_apply]
  | add a b _ _ ha hb =>
    rw [map_add, map_add, add_smul, LinearMap.add_apply, add_sub_add_comm]
    exact add_mem ha hb
  | mul a b _ _ ha hb =>
    have e := add_mem (hN a _ hb) (N.smul_mem (f b) ha)
    rwa [map_sub, map_smul, smul_sub, smul_smul, sub_add_sub_cancel, mul_comm, ← map_mul,
      ← Module.End.mul_apply, ← map_mul] at e

section Character

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {x : Λ}

/-- A weight that the coroots kill gives a character of the enveloping algebra. -/
theorem exists_character (hx : ∀ i, G.coroot i x = 0) :
    ∃ χ : G.envelopingAlgebra ℂ →ₐ[ℂ] ℂ,
      ∀ μ, χ (envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ μ)) = (μ x : ℂ) :=
  ⟨envelopingAlgebra.lift G ℂ (lieAlgebra.lift G ((Int.castAddHom ℂ).comp (AddMonoidHom.eval x))
      (fun _ => 0) (fun _ => 0) (fun _ _ => by rw [Ring.lie_def, mul_comm, sub_self])
      (fun _ _ => by simp) (fun _ _ => by simp) (fun i => by simp [hx i]) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp) fun _ _ _ => by simp),
    fun μ => (envelopingAlgebra.lift_ι G ℂ _ _).trans (lieAlgebra.lift_h _ _ _ _ _ _ _ _ _ _ μ)⟩

/-- A character kills the simple root vectors. -/
theorem character_e (χ : G.envelopingAlgebra ℂ →ₐ[ℂ] ℂ) (i : I) :
    χ (envelopingAlgebra.ι G ℂ (lieAlgebra.e G ℂ i)) = 0 ∧
      χ (envelopingAlgebra.ι G ℂ (lieAlgebra.f G ℂ i)) = 0 := by
  have h (x y : G.lieAlgebra ℂ) : χ (envelopingAlgebra.ιLinear G ℂ ⁅x, y⁆) = 0 := by
    rw [envelopingAlgebra.ιLinear_apply, envelopingAlgebra.ι_lie, map_sub, map_mul, map_mul,
      mul_comm, sub_self]
  have he := h (lieAlgebra.h G ℂ (G.coroot i)) (lieAlgebra.e G ℂ i)
  have hf := h (lieAlgebra.h G ℂ (G.coroot i)) (lieAlgebra.f G ℂ i)
  rw [lieAlgebra.lie_h_e, map_smul, map_smul, G.coroot_root, G.cartan.cartan_diag] at he
  rw [lieAlgebra.lie_h_f, map_neg, map_smul, map_neg, map_smul, G.coroot_root,
    G.cartan.cartan_diag] at hf
  exact ⟨by simpa [envelopingAlgebra.ιLinear_apply] using he,
    by simpa [envelopingAlgebra.ιLinear_apply] using hf⟩

variable {q : ℂˣ} {Fr : LusztigUq G.latticeDatum q →ₐc[ℂ] G.envelopingAlgebra ℂ}
  (hFr : G.IsLusztigFrobenius q Fr)

include hFr in
/-- A character kills the divided powers of the simple root vectors through quantum Frobenius. -/
theorem character_frobenius_E (χ : G.envelopingAlgebra ℂ →ₐ[ℂ] ℂ) (i : I) {n : ℕ} (hn : n ≠ 0) :
    χ (Fr (LusztigUq.E G.latticeDatum q i n)) = 0 ∧
      χ (Fr (LusztigUq.F G.latticeDatum q i n)) = 0 := by
  rw [hFr.map_E, hFr.map_F]
  split_ifs with h
  · have h0 : n / orderOf q ≠ 0 := fun e => hn (by rw [← Nat.div_mul_cancel h, e, zero_mul])
    simp [envelopingAlgebra.E, envelopingAlgebra.F, character_e, h0]
  · simp

include hFr in
/-- The value of a character on the divided powers of the torus through quantum Frobenius. -/
theorem character_frobenius_binom (hodd : Odd (orderOf q)) {χ : G.envelopingAlgebra ℂ →ₐ[ℂ] ℂ}
    (hχ : ∀ μ, χ (envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ μ)) = (μ x : ℂ)) (μ : Λ →+ ℤ) (n : ℕ) :
    χ (Fr (LusztigUq.binom G.latticeDatum q μ n)) = qBinomialInt q (orderOf q * μ x) n := by
  have h : (1 : ℂ) ∈ envelopingAlgebra.weightSpace G ℂ ((Algebra.lmul ℂ ℂ).comp χ) x :=
    envelopingAlgebra.mem_weightSpace.2 fun μ => by simp [hχ]
  simpa using hFr.binom_apply hodd _ h μ n

/-- A vector is scaled, modulo a subrepresentation, by a character pulled back along quantum
Frobenius exactly when the divided powers act on it in this way. -/
theorem forall_sub_smul_mem_iff (hFr : G.IsLusztigFrobenius q Fr) (hodd : Odd (orderOf q))
    {χ : G.envelopingAlgebra ℂ →ₐ[ℂ] ℂ}
    (hχ : ∀ μ, χ (envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ μ)) = (μ x : ℂ)) {V : Type*}
    [AddCommGroup V] [Module ℂ V] {T : LusztigUq G.latticeDatum q →ₐ[ℂ] Module.End ℂ V}
    {N : Submodule ℂ V} (hN : ∀ h, ∀ v ∈ N, T h v ∈ N) {v : V} :
    (∀ h, T h v - χ (Fr h) • v ∈ N) ↔
      ((∀ μ, T (LusztigUq.ofRestricted _ q (RestrictedUq.K G.latticeDatum ℂ q μ)) v - v ∈ N) ∧
        ∀ i n, n ≠ 0 →
          T (LusztigUq.ofRestricted _ q (RestrictedUq.E G.latticeDatum ℂ q i n)) v ∈ N ∧
            T (LusztigUq.ofRestricted _ q (RestrictedUq.F G.latticeDatum ℂ q i n)) v ∈ N) ∧
      ∀ μ n, T (LusztigUq.binom G.latticeDatum q μ n) v -
        qBinomialInt q (orderOf q * μ x) n • v ∈ N := by
  have hK μ : χ (Fr (LusztigUq.ofRestricted _ q (RestrictedUq.K G.latticeDatum ℂ q μ))) = 1 :=
    (congrArg χ (map_K_eq_one (Fr.comp (LusztigUq.ofRestricted G.latticeDatum q)) μ)).trans
      (map_one χ)
  have hE i n (hn : n ≠ 0) := character_frobenius_E hFr χ i hn
  simp only [← LusztigUq.ofRestricted_E, ← LusztigUq.ofRestricted_F] at hE
  have hb := character_frobenius_binom hFr hodd hχ
  constructor
  · refine fun h => ⟨⟨fun μ => ?_, fun i n hn => ⟨?_, ?_⟩⟩, fun μ n => ?_⟩
    · simpa only [hK, one_smul] using h (LusztigUq.ofRestricted _ q (RestrictedUq.K _ ℂ q μ))
    · simpa only [(hE i n hn).1, zero_smul, sub_zero] using
        h (LusztigUq.ofRestricted _ q (RestrictedUq.E _ ℂ q i n))
    · simpa only [(hE i n hn).2, zero_smul, sub_zero] using
        h (LusztigUq.ofRestricted _ q (RestrictedUq.F _ ℂ q i n))
    · simpa only [hb] using h (LusztigUq.binom _ q μ n)
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine apply_sub_smul_mem_of_adjoin (f := χ.comp (Fr : _ →ₐ[ℂ] _))
      (LusztigUq.adjoin_range_ofRestricted_union G.latticeDatum q) hN ?_
    rintro _ (⟨u, rfl⟩ | ⟨μ, n, rfl⟩)
    · let R : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] LusztigUq G.latticeDatum q :=
        LusztigUq.ofRestricted G.latticeDatum q
      refine apply_sub_smul_mem_of_adjoin (T := T.comp R) (f := (χ.comp (Fr : _ →ₐ[ℂ] _)).comp R)
        (RestrictedUq.adjoin_generators G.latticeDatum ℂ q) (fun h => hN _) ?_ u
      have hR {u z} (hu : χ (Fr (R u)) = z) (h : T (R u) v - z • v ∈ N) :
          T (R u) v - χ (Fr (R u)) • v ∈ N := by rwa [hu]
      rintro _ ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩)
      · rcases eq_or_ne n 0 with rfl | hn
        · simp [RestrictedUq.E_zero]
        · exact hR (hE i n hn).1 (by rw [zero_smul, sub_zero]; exact (h2 i n hn).1)
      · rcases eq_or_ne n 0 with rfl | hn
        · simp [RestrictedUq.F_zero]
        · exact hR (hE i n hn).2 (by rw [zero_smul, sub_zero]; exact (h2 i n hn).2)
      · exact hR (hK μ) (by rw [one_smul]; exact h1 μ)
    · simpa [hb] using h3 μ n

end Character

section Weight

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀] {d : Q.I₀ → ℕ} {q : ℂˣ}
  {A : Type} [Ring A] [Algebra ℂ A] {ι : Type} {r c : ι → Q.I₀} {ρ : QuantumGlModuleAlgebra q d A}
  {M : ∀ n, Matrix (Fin (d (r n))) (Fin (d (c n))) A} {J : Submodule A A}

/-- An element on which the tori act through a weight modulo an ideal has this weight. -/
theorem quotientMk_mem_quotientWeight (h : IsWeighted ρ M ⊥)
    (hM : ∀ v n, IsGaugedBy (fullVertexRep d q v (r n)) (fullDualVertexRep d q v (c n))
      (actionHom (ρ.fullAtVertex v)) (M n))
    (hJ : ∀ v h, ∀ a ∈ J, (ρ.fullAtVertex v).act h a ∈ J) {a : A} {y : (Σ v, Fin (d v)) → ℤ}
    (ha : ∀ v (μ : (Fin (d v) → ℤ) →+ ℤ),
      (ρ.fullAtVertex v).act (LusztigUq.K (gl (d v)).latticeDatum q μ) a -
          ((q ^ μ (vertexPart d v y) : ℂˣ) : ℂ) • a ∈ J ∧
        ∀ n, (ρ.fullAtVertex v).act (LusztigUq.binom (gl (d v)).latticeDatum q μ n) a -
          qBinomialInt q (μ (vertexPart d v y)) n • a ∈ J) :
    quotientMk J a ∈ quotientWeight M J y := by
  let T (j : Σ v, ((Fin (d v) → ℤ) →+ ℤ) ⊕ ((Fin (d v) → ℤ) →+ ℤ) × ℕ) : Module.End ℂ (A ⧸ J) :=
    quotientEnd ((ρ.fullAtVertex j.1).act (j.2.elim (LusztigUq.K (gl (d j.1)).latticeDatum q)
      fun p => LusztigUq.binom (gl (d j.1)).latticeDatum q p.1 p.2)) (hJ j.1 _)
  let e (x : (Σ v, Fin (d v)) → ℤ)
      (j : Σ v, ((Fin (d v) → ℤ) →+ ℤ) ⊕ ((Fin (d v) → ℤ) →+ ℤ) × ℕ) : ℂ :=
    j.2.elim (fun μ => ((q ^ μ (vertexPart d j.1 x) : ℂˣ) : ℂ))
      fun p => qBinomialInt q (p.1 (vertexPart d j.1 x)) p.2
  have hW : iSupIndep fun x => ⨅ j, (T j).eigenspace (e x j) := by
    classical
    refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun S w hw h0 =>
      eq_zero_of_sum_eq_zero_of_separated T e (fun x y hxy m hm => ?_) S w (fun x hx j =>
        Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 (hw x hx) j)) h0
    obtain ⟨⟨v, i⟩, hi⟩ := Function.ne_iff.1 hxy
    exact eq_zero_of_zpow_smul_eq_of_qBinomialInt_smul_eq q hi m
      (hm ⟨v, .inl (Pi.evalAddMonoidHom _ i)⟩) fun n => hm ⟨v, .inr (Pi.evalAddMonoidHom _ i, n)⟩
  have htop : ⨆ x, quotientWeight M J x = ⊤ := (Submodule.map_iSup _ _).symm.trans (by
    rw [iSup_weightPiece h.adjoin_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.2 (quotientMk_surjective J)])
  have hle : quotientWeight M J ≤ fun x => ⨅ j, (T j).eigenspace (e x j) := by
    rintro x _ ⟨b, hb, rfl⟩
    refine (Submodule.mem_iInf _).2 fun ⟨v, j⟩ => Module.End.mem_eigenspace_iff.2 ?_
    have hb' := LusztigUq.mem_weightSpace.1 (vertexPiece_le_weightSpace h (hM v) _
      (map_mem_weightPiece (vertexPart d v) hb))
    rw [quotientEnd_mk, ← map_smul]
    rcases j with μ | ⟨μ, n⟩
    · exact congrArg _ (hb' μ).1
    · exact congrArg _ ((hb' μ).2 n)
  refine (congrFun ((hW.le_iff_eq_of_iSup_eq_top htop).1 hle) y).ge
    ((Submodule.mem_iInf _).2 fun ⟨v, j⟩ => Module.End.mem_eigenspace_iff.2 ?_)
  rw [quotientEnd_mk, ← map_smul]
  rcases j with μ | ⟨μ, n⟩
  · exact (quotientMk_eq J).2 (ha v μ).1
  · exact (quotientMk_eq J).2 ((ha v μ).2 n)

end Weight

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ} {ρ : QuantumGlModuleAlgebra q d (DetLocalizedQuantumQuiverAlgebra q Q d)}
  (hρ : IsStandardAction (DetLocalizedQuantumQuiverAlgebra.gen q Q d) ρ)

include hρ

/-- Lusztig's quantum group keeps the moment ideal. -/
theorem fullAct_mem_momentIdeal (w : Q.I₀) (ξ : Q.I₀ → ℂ)
    {z : DetLocalizedQuantumQuiverAlgebra q Q d}
    (hz : z ∈ DetLocalizedQuantumQuiverAlgebra.momentIdeal q Q d ξ)
    (h : LusztigUq (gl (d w)).latticeDatum q) :
    (ρ.fullAtVertex w).act h z ∈ DetLocalizedQuantumQuiverAlgebra.momentIdeal q Q d ξ := by
  induction hz using Submodule.span_induction generalizing h with
  | mem z hz =>
    obtain ⟨v, i, j, rfl⟩ := hz
    have hg : IsGaugedBy (fullVertexRep d q w v) (fullDualVertexRep d q w v)
        (actionHom (ρ.fullAtVertex w))
        (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v - ξ v • 1) :=
      momentShift_map_gauge (isExchangeFamily_extendRep d q w _ (isExchangePair_full (d w) q))
        (actionHom (ρ.fullAtVertex w)) constHom (isGaugedBy_gen hρ w) v (ξ v)
    rw [← actionHom_apply (ρ.fullAtVertex w), hg.apply]
    exact sum_mem fun x _ =>
      Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨v, x.1, x.2, rfl⟩)
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem (hy h) (hz h)
  | smul y z _ hz =>
    rw [smul_eq_mul, act_mul_eq_sum]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (hz _)

variable [Fintype Q.I₀] {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

/-- **Quantum semi-invariants are morphisms from a character.**  The semi-invariants of
`D_q / I_q` for `θ ^ m` are the elements on whose class Lusztig's quantum group acts at every vertex
`v` through its quantum Frobenius homomorphism and the character `det ^ (m θ_v)` of `GL_(d v)`. -/
theorem mem_semiInvariants_iff_exists_character {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ} {m : ℕ}
    {a : DetLocalizedQuantumQuiverAlgebra q Q d} :
    a ∈ QuantumGlModuleAlgebra.semiInvariants hρ hℓ hℓ1 hq ξ θ m ↔
      ∀ v, ∃ χ : (gl (d v)).envelopingAlgebra ℂ →ₐ[ℂ] ℂ,
        (∀ μ, χ (envelopingAlgebra.ι _ ℂ (lieAlgebra.h (gl (d v)) ℂ μ)) =
          (μ fun _ => m * θ v : ℤ)) ∧
        ∀ h, (ρ.fullAtVertex v).act h a - χ ((gl (d v)).lusztigFrobenius q h) • a ∈
          reductionIdeal q ξ := by
  have hFr v := isLusztigFrobenius_gl hℓ hℓ1 hq (d v)
  obtain rfl : ℓ = orderOf q := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf
  have hJ v h z (hz : z ∈ reductionIdeal q ξ) : (ρ.fullAtVertex v).act h z ∈ reductionIdeal q ξ :=
    fullAct_mem_momentIdeal hρ v _ hz h
  have hM v := quiverMatrix_gauge (isExchangeFamily_extendRep d q v _ (isExchangePair_full (d v) q))
    (isGaugedBy_gen hρ v)
  have key v {χ : (gl (d v)).envelopingAlgebra ℂ →ₐ[ℂ] ℂ} (hχ : ∀ μ, χ (envelopingAlgebra.ι _ ℂ
      (lieAlgebra.h (gl (d v)) ℂ μ)) = (μ fun _ => m * θ v : ℤ)) :=
    forall_sub_smul_mem_iff (hFr v) hℓ hχ (T := (ρ.fullAtVertex v).act)
      (N := (reductionIdeal q ξ).restrictScalars ℂ) (v := a) (hJ v)
  have hw v (μ : (Fin (d v) → ℤ) →+ ℤ) : μ (vertexPart d v (orderOf q • fun s => m * θ s.1)) =
      orderOf q * μ fun _ => m * θ v := by
    rw [map_nsmul, map_nsmul, nsmul_eq_mul]
    rfl
  constructor
  · rintro ha v
    obtain ⟨χ, hχ⟩ := exists_character (G := gl (d v)) (x := fun _ => (m : ℤ) * θ v)
      fun _ => sub_self _
    refine ⟨χ, hχ, (key v hχ).2 ⟨ha.2 v, fun μ n => ?_⟩⟩
    have hρ' := DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q
    have ha' : a ∈ QuantumGlModuleAlgebra.semiInvariants hρ' hℓ hℓ1 hq ξ θ m := by
      simpa only [QuantumGlModuleAlgebra.semiInvariants, Set.mem_ofPred_eq,
        ShortProofs.QuiverReduction.act_eq_of_isStandardAction hρ hρ'] using ha
    obtain ⟨⟨b, hb, hab⟩, -⟩ := (mem_semiInvariants_iff hℓ hℓ1 hq hℓ1 hℓ
      ((quotientMk_mem_invariantSpace (isWeighted_reductionIdeal ξ)).2 fun v =>
        ⟨(ha'.2 v).1, fun p => (ha'.2 v).2 p 1 one_ne_zero⟩)).1 ha'
    have e : (ρ.fullAtVertex v).act (LusztigUq.binom _ q μ n) b =
        qBinomialInt q (orderOf q * μ fun _ => m * θ v) n • b :=
      hw v μ ▸ (LusztigUq.mem_weightSpace.1 (vertexPiece_le_weightSpace (isWeighted_quiverMatrix hρ)
        (hM v) _ (map_mem_weightPiece (vertexPart d v) hb)) μ).2 n
    have h := (quotientMk_eq _).1 hab.symm
    have h' := sub_mem (hJ v (LusztigUq.binom _ q μ n) _ h)
      (Submodule.smul_of_tower_mem _ (qBinomialInt q (orderOf q * μ fun _ => m * θ v) n) h)
    rwa [map_sub, e, smul_sub, sub_sub_sub_cancel_right] at h'
  · intro h
    choose χ hχ h using h
    have h' v := (key v (hχ v)).1 (h v)
    obtain ⟨b, hb, hab⟩ := quotientMk_mem_quotientWeight (isWeighted_quiverMatrix hρ) hM hJ
      (a := a) (y := orderOf q • fun s => m * θ s.1) fun v μ => ⟨by
        rw [hw, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, Units.val_one, one_smul]
        exact LusztigUq.ofRestricted_K (gl (d v)).latticeDatum q μ ▸ (h' v).1.1 μ, fun n => by
        rw [hw]
        exact (h' v).2 μ n⟩
    have hdeg : (fun v => ∑ i, (orderOf q • fun s : Σ v, Fin (d v) => m * θ s.1) ⟨v, i⟩) =
        fun v => (orderOf q : ℤ) * m * θ v * d v := funext fun v => by
      simp
      ring
    exact ⟨⟨b, hdeg ▸ mem_degreePart_of_mem_weightPiece hb, (quotientMk_eq _).1 hab.symm⟩,
      fun v => (h' v).1⟩

end FurtherNotions.QuantumQuiver

end
