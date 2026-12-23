/-
Modules of highest ℓ-weight over the Borel algebra.
-/
import Canon.Lemmas.GarsideBaxter.Borel.DrinfeldModes
import Canon.Lemmas.GarsideBaxter.Borel.TriangularProduct
import Canon.Lemmas.GarsideBaxter.Borel.WeightSpaces
import Canon.Lemmas.GarsideBaxter.QChar.LWeight

/-!
# Highest ℓ-weight modules

A module of highest ℓ-weight `Ψ` is the sum of its weight spaces, its weights lie below the
weight `Ψ(0)`, and that weight space is the line of the highest vector.  Hence two simple modules
of the same highest ℓ-weight are isomorphic and the highest ℓ-weight of a simple module is
unique.

## Main statements

* `GarsideBaxter.Borel.exists_highestVector`.
* `GarsideBaxter.Borel.weightSpace_top_eq_span`.
* `GarsideBaxter.Borel.eq_zero_of_forall_xPlus`: in a simple module no vector below the top is
  killed by all raising modes.
* `GarsideBaxter.Borel.IsSimpleOfLWeight.nonempty_equiv`, `IsHighestLWeight.unique`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter

namespace Borel

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

include hC hind hq

/-- A vector killed by the `e_i` and scaled by the `φ^+` is killed by all `x^+_{i,r}`, `r ≥ 0`. -/
theorem xPlus_apply_eq_zero {v : V} (hx : ∀ i, xPlus C q V i 0 v = 0)
    (hv : ∀ i (n : ℕ), ∃ c : ℂ, phiPlus C q V i n v = c • v) (i : I) (r : ℕ) :
    xPlus C q V i r v = 0 := by
  have hq' := not_isOfFinOrder_qPow (C := C) hq
  have hxb : ∀ n : ℕ, toLoop C q (x C q 1 i n) ∈ borel C q :=
    fun n => xPlus_mem_borel hC hind hq i (Int.natCast_nonneg n)
  set r₁ : {r : ℤ // r ≠ 0} := ⟨1, one_ne_zero⟩
  have hh : toLoop C q (QuantumAffine.h C q i r₁) ∈ borel C q :=
    h_mem_borel hC hind hq i r₁ zero_lt_one
  have hmem : cartanPart C q ≤ eigenSubalgebra (C := C) (q := q) v :=
    (cartanPart_le_adjoin_phi hq').trans <| Algebra.adjoin_le <| by
      rintro _ (⟨⟨s, j⟩, rfl⟩ | ⟨⟨j, n⟩, rfl⟩)
      exacts [k_mem_eigenSubalgebra hv s j, ⟨phi_mem_borel hC hind hq j n, hv j n⟩]
  obtain ⟨-, c, hc⟩ := hmem (h_mem_cartanPart (C := C) (q := q) i r₁ zero_lt_one)
  induction r with
  | zero => exact hx i
  | succ n ih =>
    have hrel := congrArg (fun u => act C q V u v)
      (map_h_commutator_x (π := toLoop C q) toLoop_cHalf 1 i i r₁ n)
    simp only [act_sub (mul_mem hh (hxb n)) (mul_mem (hxb n) hh), act_mul hh (hxb n),
      act_mul (hxb n) hh, LinearMap.sub_apply, End.mul_apply, hc, map_smul] at hrel
    rw [show act C q V (toLoop C q (x C q 1 i n)) v = 0 from ih, map_zero, smul_zero,
      sub_zero] at hrel
    have hshift : toLoop C q (x C q 1 i ((r₁ : ℤ) + n)) ∈ borel C q :=
      xPlus_mem_borel hC hind hq i (by change (0 : ℤ) ≤ 1 + n; omega)
    rw [act_smul _ hshift, LinearMap.smul_apply] at hrel
    rcases smul_eq_zero.1 hrel.symm with h | h
    · have h2 : qInt (qPow C q i) (C.cartan i i) = 0 := by simpa [r₁] using h
      rw [C.cartan_diag] at h2
      exact absurd h2 (_root_.QuantumAffine.qInt_ne_zero (hq' i) two_ne_zero)
    · rw [xPlus, show (((n + 1 : ℕ)) : ℤ) = (r₁ : ℤ) + n by change _ = 1 + (n : ℤ); push_cast; ring]
      exact h

/-- **The Borel orbit of a highest weight vector**: its line and weights strictly below. -/
theorem act_apply_mem_sup {ω : I → ℂˣ} {v : V} (hω : v ∈ QuantumAffine.Borel.weightSpace C q V ω)
    (hx : ∀ i, xPlus C q V i 0 v = 0)
    (hv : ∀ i (n : ℕ), ∃ c : ℂ, phiPlus C q V i n v = c • v) {u : QuantumLoop C q}
    (hu : u ∈ borel C q) : act C q V u v ∈ ℂ ∙ v ⊔ strictBelow C q V ω := by
  obtain ⟨g, hg, he⟩ := exists_act_eq_act_loweringPart hC hind hq hx hv hu
  rw [he]
  exact act_loweringPart_mem_sup hC hind hq hω hg

/-- **The data of a nonzero module of highest ℓ-weight.** -/
theorem exists_highestVector [Nontrivial V] {Ψ : I → PowerSeries ℂ}
    (hΨ : QuantumAffine.Borel.IsHighestLWeight C q V Ψ) :
    ∃ (ω : I → ℂˣ) (v : V), v ≠ 0 ∧ Submodule.span (borel C q) {v} = ⊤ ∧
      (∀ i, (ω i : ℂ) = PowerSeries.constantCoeff (Ψ i)) ∧
      v ∈ QuantumAffine.Borel.weightSpace C q V ω ∧
      (∀ i (r : ℕ), xPlus C q V i r v = 0) ∧
      (∀ i n, phiPlus C q V i n v = PowerSeries.coeff n (Ψ i) • v) ∧
      (⊤ : Submodule ℂ V) = ℂ ∙ v ⊔ strictBelow C q V ω := by
  obtain ⟨v, hv0, hspan, hx, hφ⟩ :=
    (isHighestLWeight_iff fun i n => phi_mem_borel hC hind hq i n).1 hΨ
  have hk : ∀ i, QuantumAffine.Borel.k C q 1 i • v = PowerSeries.constantCoeff (Ψ i) • v := by
    intro i
    rw [← phiPlus_zero_apply, hφ, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hne : ∀ i, PowerSeries.constantCoeff (Ψ i) ≠ 0 := by
    intro i h0
    have hinv : QuantumAffine.Borel.k C q (-1) i * QuantumAffine.Borel.k C q 1 i = 1 := by
      refine Subtype.ext ?_
      simp only [QuantumAffine.Borel.k, Subalgebra.coe_mul, Subalgebra.coe_one, ← map_mul]
      rw [show QuantumAffine.k C q (-1) i * QuantumAffine.k C q 1 i = 1 by
        simpa using k_mul_k_neg (C := C) (q := q) (-1) i, map_one]
    apply hv0
    rw [← one_smul (borel C q) v, ← hinv, mul_smul, hk, h0, zero_smul, smul_zero]
  set ω : I → ℂˣ := fun i => Units.mk0 _ (hne i) with hω
  have hvω : v ∈ QuantumAffine.Borel.weightSpace C q V ω := mem_weightSpace_iff.2 hk
  have heig : ∀ i (n : ℕ), ∃ c : ℂ, phiPlus C q V i n v = c • v := fun i n => ⟨_, hφ i n⟩
  refine ⟨ω, v, hv0, hspan, fun i => rfl, hvω, xPlus_apply_eq_zero hC hind hq hx heig, hφ,
    le_antisymm (fun w _ => ?_) le_top⟩
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1
    (hspan.symm ▸ Submodule.mem_top : w ∈ Submodule.span (borel C q) {v})
  have h := act_apply_mem_sup hC hind hq hvω hx heig b.2
  rwa [act_coe] at h

omit hind in
/-- The top weight space is the line of the highest vector. -/
theorem weightSpace_top_eq_span {ω : I → ℂˣ} {v : V}
    (hv : v ∈ QuantumAffine.Borel.weightSpace C q V ω)
    (htop : (⊤ : Submodule ℂ V) = ℂ ∙ v ⊔ strictBelow C q V ω) :
    QuantumAffine.Borel.weightSpace C q V ω = ℂ ∙ v := by
  refine le_antisymm (fun w hw => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hv)
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : w ∈ ℂ ∙ v ⊔ strictBelow C q V ω)
  have haw : a ∈ QuantumAffine.Borel.weightSpace C q V ω :=
    (Submodule.span_singleton_le_iff_mem _ _).2 hv ha
  have hb0 : b = 0 := Submodule.disjoint_def.1 (disjoint_weightSpace_strictBelow hC hq ω) b
    ((Submodule.add_mem_iff_right _ haw).1 hw) hb
  rwa [hb0, add_zero]

omit hC hind hq in
/-- The line of a weight vector and the part strictly below lie in the sum of the weight spaces
of the weights below. -/
theorem span_sup_strictBelow_le {ω : I → ℂˣ} {v : V}
    (hv : v ∈ QuantumAffine.Borel.weightSpace C q V ω) :
    ℂ ∙ v ⊔ strictBelow C q V ω ≤
      ⨆ ν ∈ {ν | Below C q ν ω}, QuantumAffine.Borel.weightSpace C q V ν := by
  refine sup_le ?_ (iSup₂_le fun n _ => le_biSup _ (⟨n, ?_⟩ : Below C q _ ω))
  · exact ((Submodule.span_singleton_le_iff_mem _ _).2 hv).trans
      (le_biSup (QuantumAffine.Borel.weightSpace C q V) (Below.refl ω : Below C q ω ω))
  · rw [rootWeight_neg, inv_mul_cancel_right]

omit hC hind hq in
/-- The weights lie below the top one. -/
theorem below_of_weightSpace_ne_bot {ω : I → ℂˣ} {v : V}
    (hv : v ∈ QuantumAffine.Borel.weightSpace C q V ω)
    (htop : (⊤ : Submodule ℂ V) = ℂ ∙ v ⊔ strictBelow C q V ω) {ν : I → ℂˣ}
    (hν : QuantumAffine.Borel.weightSpace C q V ν ≠ ⊥) : Below C q ν ω := by
  by_contra h
  refine hν ((iSupIndep_weightSpace C q V ν).eq_bot_of_le ?_)
  exact le_top.trans (htop.trans_le ((span_sup_strictBelow_le hv).trans
    (iSup₂_le fun μ hμ => le_biSup (f := QuantumAffine.Borel.weightSpace C q V)
      fun e : μ = ν => h (e ▸ hμ))))

/-- **In a simple module no nonzero vector below the top is killed by all raising modes.** -/
theorem eq_zero_of_forall_xPlus [IsSimpleModule (borel C q) V] {ω μ : I → ℂˣ} {v w : V}
    (hv0 : v ≠ 0) (hv : v ∈ QuantumAffine.Borel.weightSpace C q V ω)
    (htop : (⊤ : Submodule ℂ V) = ℂ ∙ v ⊔ strictBelow C q V ω) (hμ : μ ≠ ω)
    (hw : w ∈ QuantumAffine.Borel.weightSpace C q V μ)
    (hx : ∀ i (r : ℕ), xPlus C q V i r w = 0) : w = 0 := by
  by_contra hw0
  obtain ⟨n, hn⟩ := below_of_weightSpace_ne_bot hv htop
    (fun h => hw0 ((Submodule.eq_bot_iff _).1 h _ hw))
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hμ
    rw [hn, show (fun i => ((0 : I → ℕ) i : ℤ)) = 0 from rfl, rootWeight_zero, mul_one]
  have hμn : μ = ω * rootWeight C q (-fun i => (n i : ℤ)) := by
    rw [hn, rootWeight_neg, mul_inv_cancel_right]
  have hbelow : QuantumAffine.Borel.weightSpace C q V μ ⊔ strictBelow C q V μ ≤
      strictBelow C q V ω :=
    sup_le (hμn ▸ weightSpace_le_strictBelow ω hn0) (hμn ▸ strictBelow_mul_le ω n)
  have hG := loweringPart_le_borel (C := C) (q := q) hC hind hq
  -- `N` scales `w`, `H` keeps its weight and `G` does not raise it
  have hN : ∀ y ∈ raisingPart C q, y ∈ eigenSubalgebra (C := C) (q := q) w :=
    fun y hy => Algebra.adjoin_le (by
      rintro _ ⟨i, r, hr, rfl⟩
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hr
      exact ⟨xPlus_mem_borel hC hind hq i hr, 0, by rw [zero_smul]; exact hx i m⟩) hy
  have hH : ∀ y ∈ torusCartan C q, y ∈ borel C q ∧
      ∀ u ∈ QuantumAffine.Borel.weightSpace C q V μ,
        act C q V y u ∈ QuantumAffine.Borel.weightSpace C q V μ := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      have hb : y ∈ borel C q := by
        rcases hy with ⟨⟨s, i⟩, rfl⟩ | ⟨⟨i, m⟩, rfl⟩
        exacts [toLoop_k_mem_borel s i, phi_mem_borel hC hind hq i m]
      refine ⟨hb, fun u hu => ?_⟩
      rw [← mul_one μ]
      refine act_apply_mem_weightSpace hb (fun a => ?_) hu
      have hc : Commute (loopK C q a : QuantumLoop C q) y := by
        rcases hy with ⟨⟨s, i⟩, rfl⟩ | ⟨⟨i, m⟩, rfl⟩
        · rcases Int.units_eq_one_or s with rfl | rfl
          · exact congrArg Units.val (kImage_comm (toLoop C q) a i).eq
          · exact congrArg Units.val (kImage_comm (toLoop C q) a i).inv_right.eq
        · have h := QChar.commute_toLoop_phi C q a i 0 m
          rw [Nat.cast_zero, phi_zero] at h
          exact h
      rw [Pi.one_apply, Units.val_one, one_smul]
      exact hc.eq
    | algebraMap c =>
      refine ⟨Subalgebra.algebraMap_mem _ c, fun u hu => ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, act_smul c (one_mem _), act_one]
      exact Submodule.smul_mem _ c hu
    | add a b _ _ ha hb =>
      exact ⟨add_mem ha.1 hb.1, fun u hu => by
        rw [act_add ha.1 hb.1]; exact add_mem (ha.2 u hu) (hb.2 u hu)⟩
    | mul a b _ _ ha hb =>
      exact ⟨mul_mem ha.1 hb.1, fun u hu => by
        rw [act_mul ha.1 hb.1]; exact ha.2 _ (hb.2 u hu)⟩
  have hall : ∀ b ∈ borel C q, b ∈ borel C q ∧ act C q V b w ∈ strictBelow C q V ω := by
    intro b hb
    refine Submodule.mul_induction_on (borel_le_mul hq hb) (fun g hg c hc => ?_)
      fun x y hx hy => ⟨add_mem hx.1 hy.1, by rw [act_add hx.1 hy.1]; exact add_mem hx.2 hy.2⟩
    have hc' : c ∈ borel C q ∧ act C q V c w ∈ QuantumAffine.Borel.weightSpace C q V μ := by
      refine Submodule.mul_induction_on hc (fun y hy e he => ?_)
        fun x y hx hy => ⟨add_mem hx.1 hy.1, by rw [act_add hx.1 hy.1]; exact add_mem hx.2 hy.2⟩
      obtain ⟨heb, d, hd⟩ := hN e he
      refine ⟨mul_mem (hH y hy).1 heb, ?_⟩
      rw [act_mul (hH y hy).1 heb, End.mul_apply, hd, map_smul]
      exact Submodule.smul_mem _ d ((hH y hy).2 w hw)
    refine ⟨mul_mem (hG hg) hc'.1, ?_⟩
    rw [act_mul (hG hg) hc'.1, End.mul_apply]
    exact hbelow (sup_le_sup_right ((Submodule.span_singleton_le_iff_mem _ _).2 hc'.2) _
      (act_loweringPart_mem_sup hC hind hq hc'.2 hg))
  have hspan : Submodule.span (borel C q) {w} = ⊤ :=
    (eq_bot_or_eq_top _).resolve_left (by simpa [Submodule.span_singleton_eq_bot] using hw0)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1
    (hspan.symm ▸ Submodule.mem_top : v ∈ Submodule.span (borel C q) {w})
  have h := (hall b b.2).2
  rw [act_coe] at h
  exact hv0 (Submodule.disjoint_def.1 (disjoint_weightSpace_strictBelow hC hq ω) v hv (hb ▸ h))

/-- **Two simple modules of the same highest ℓ-weight are isomorphic.** -/
theorem IsSimpleOfLWeight.nonempty_equiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Module (borel C q) W] [IsScalarTower ℂ (borel C q) W] {Ψ : I → PowerSeries ℂ}
    (hV : QuantumAffine.Borel.IsSimpleOfLWeight C q V Ψ)
    (hW : QuantumAffine.Borel.IsSimpleOfLWeight C q W Ψ) :
    Nonempty (V ≃ₗ[borel C q] W) := by
  obtain ⟨hVs, hVh⟩ := hV
  obtain ⟨hWs, hWh⟩ := hW
  have := IsSimpleModule.nontrivial (borel C q) V
  have := IsSimpleModule.nontrivial (borel C q) W
  obtain ⟨ω, v, hv0, -, hω, hv, hvx, hvφ, -⟩ := exists_highestVector hC hind hq hVh
  obtain ⟨ω', w, hw0, -, hω', hw, hwx, hwφ, -⟩ := exists_highestVector hC hind hq hWh
  obtain rfl : ω' = ω := funext fun i => Units.ext ((hω' i).trans (hω i).symm)
  set N := Submodule.span (borel C q) {((v, w) : V × W)} with hN
  have hact : ∀ {u : QuantumLoop C q}, u ∈ borel C q → ∀ (a : V) (b : W),
      act C q (V × W) u (a, b) = (act C q V u a, act C q W u b) := fun hu a b => by
    rw [act_apply hu, act_apply hu, act_apply hu]
    rfl
  have hp : ((v, w) : V × W) ∈ QuantumAffine.Borel.weightSpace C q (V × W) ω' :=
    mem_weightSpace_iff.2 fun i => by
      rw [Prod.smul_mk, mem_weightSpace_iff.1 hv i, mem_weightSpace_iff.1 hw i]
      rfl
  have hpx : ∀ i, xPlus C q (V × W) i 0 (v, w) = 0 := fun i => by
    rw [xPlus, hact (toLoop_x_zero_mem_borel i)]
    exact Prod.ext (hvx i 0) (hwx i 0)
  have hpφ : ∀ i (n : ℕ), ∃ c : ℂ, phiPlus C q (V × W) i n (v, w) = c • (v, w) := fun i n =>
    ⟨PowerSeries.coeff n (Ψ i), by
      rw [phiPlus, hact (phi_mem_borel hC hind hq i n)]
      exact Prod.ext (hvφ i n) (hwφ i n)⟩
  have hkey : ∀ y ∈ N, y ∈ QuantumAffine.Borel.weightSpace C q (V × W) ω' →
      ∃ c : ℂ, y = c • ((v, w) : V × W) := by
    intro y hy hyω
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have h := act_apply_mem_sup hC hind hq hp hpx hpφ b.2
    rw [act_coe] at h
    obtain ⟨a, ha, d, hd, he⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    change _ = b • ((v, w) : V × W) at he
    refine ⟨c, ?_⟩
    have hd' : d ∈ QuantumAffine.Borel.weightSpace C q (V × W) ω' := by
      refine (Submodule.add_mem_iff_right _ (Submodule.smul_mem _ c hp)).1 ?_
      rwa [he]
    rw [← he, Submodule.disjoint_def.1 (disjoint_weightSpace_strictBelow hC hq ω') d hd' hd,
      add_zero]
  -- both projections of the diagonal submodule are bijective
  have hfst : LinearMap.ker ((LinearMap.snd (borel C q) V W).domRestrict N) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨⟨a, b⟩, hab⟩ (hb : b = 0)
    subst hb
    refine Subtype.ext (Prod.ext ?_ rfl)
    by_contra ha
    have hspan : Submodule.span (borel C q) {a} = ⊤ :=
      (eq_bot_or_eq_top _).resolve_left (by simpa [Submodule.span_singleton_eq_bot] using ha)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (hspan.symm ▸ Submodule.mem_top : v ∈ Submodule.span (borel C q) {a})
    have hv0' : ((v, 0) : V × W) ∈ N := by
      simpa [hc] using N.smul_mem c hab
    obtain ⟨z, hz⟩ := hkey _ hv0' (mem_weightSpace_iff.2 fun i => by
      rw [Prod.smul_mk, mem_weightSpace_iff.1 hv i, smul_zero]
      exact Prod.ext rfl (smul_zero _).symm)
    have h2 := (congrArg Prod.snd hz).symm
    simp only [Prod.smul_snd, smul_eq_zero, hw0, or_false] at h2
    rw [h2, zero_smul] at hz
    exact hv0 (congrArg Prod.fst hz)
  have hsnd : LinearMap.ker ((LinearMap.fst (borel C q) V W).domRestrict N) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨⟨a, b⟩, hab⟩ (ha : a = 0)
    subst ha
    refine Subtype.ext (Prod.ext rfl ?_)
    by_contra hb
    have hspan : Submodule.span (borel C q) {b} = ⊤ :=
      (eq_bot_or_eq_top _).resolve_left (by simpa [Submodule.span_singleton_eq_bot] using hb)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (hspan.symm ▸ Submodule.mem_top : w ∈ Submodule.span (borel C q) {b})
    have hw0' : ((0, w) : V × W) ∈ N := by
      simpa [hc] using N.smul_mem c hab
    obtain ⟨z, hz⟩ := hkey _ hw0' (mem_weightSpace_iff.2 fun i => by
      rw [Prod.smul_mk, mem_weightSpace_iff.1 hw i, smul_zero]
      exact Prod.ext (smul_zero _).symm rfl)
    have h1 := (congrArg Prod.fst hz).symm
    simp only [Prod.smul_fst, smul_eq_zero, hv0, or_false] at h1
    rw [h1, zero_smul] at hz
    exact hw0 (congrArg Prod.snd hz)
  set p : N := ⟨(v, w), Submodule.mem_span_singleton_self _⟩
  have hf : Function.Bijective ((LinearMap.fst (borel C q) V W).domRestrict N) := by
    refine ⟨LinearMap.ker_eq_bot.1 hsnd, LinearMap.range_eq_top.1 ?_⟩
    refine (eq_bot_or_eq_top _).resolve_left fun h => hv0 ?_
    exact (Submodule.mem_bot (R := borel C q)).1 (h ▸ LinearMap.mem_range.2 ⟨p, rfl⟩)
  have hg : Function.Bijective ((LinearMap.snd (borel C q) V W).domRestrict N) := by
    refine ⟨LinearMap.ker_eq_bot.1 hfst, LinearMap.range_eq_top.1 ?_⟩
    refine (eq_bot_or_eq_top _).resolve_left fun h => hw0 ?_
    exact (Submodule.mem_bot (R := borel C q)).1 (h ▸ LinearMap.mem_range.2 ⟨p, rfl⟩)
  exact ⟨(LinearEquiv.ofBijective _ hf).symm.trans (LinearEquiv.ofBijective _ hg)⟩

/-- **The highest ℓ-weight of a nonzero module is unique.** -/
theorem IsHighestLWeight.unique [Nontrivial V] {Ψ Φ : I → PowerSeries ℂ}
    (hΨ : QuantumAffine.Borel.IsHighestLWeight C q V Ψ)
    (hΦ : QuantumAffine.Borel.IsHighestLWeight C q V Φ) : Ψ = Φ := by
  obtain ⟨ω, v, hv0, -, -, hv, -, hvφ, htop⟩ := exists_highestVector hC hind hq hΨ
  obtain ⟨ν, w, hw0, -, -, hw, -, hwφ, htop'⟩ := exists_highestVector hC hind hq hΦ
  obtain rfl : ν = ω := Below.antisymm hC hq
    (below_of_weightSpace_ne_bot hv htop
      (fun h => hw0 ((Submodule.eq_bot_iff _).1 h _ hw)))
    (below_of_weightSpace_ne_bot hw htop'
      (fun h => hv0 ((Submodule.eq_bot_iff _).1 h _ hv)))
  rw [weightSpace_top_eq_span hC hq hv htop] at hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  funext i
  refine PowerSeries.ext fun n => smul_left_injective ℂ hw0 ?_
  simp only []
  rw [← hwφ, map_smul, hvφ, smul_comm]

end Borel

end GarsideBaxter
