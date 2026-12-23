/-
Characters at which given elements are approximable.
-/
import Canon.Lemmas.GroupTheory.VirtualFibring.Representable
import Canon.Lemmas.GroupTheory.RFRS.Chain
import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Topology.Instances.Rat

/-!
# Characters at which given elements are approximable

Finitely many elements of the division closure of the first term of a chain are approximable, at
one level, on an open set of characters that is closed under negation and has the restriction of
every character of the first term in its closure.  Positive multiples of surjective integral
characters are dense in such a set.

## Main results

* `VirtualFibring.IsChain.exists_isOpen_forall_isApproximable`
* `VirtualFibring.exists_ofInt_mem`: integral characters in open sets.
* `VirtualFibring.exists_isChain`: the chain of a group with a rational chain.
-/

open Set

namespace VirtualFibring

variable {Γ : Type*} [Group Γ] {H : Subgroup Γ}

/-- The negative of a character. -/
def RealChars.neg (ψ : RealChars H) : RealChars H :=
  ⟨fun g => -ψ.1 g, fun a b => by dsimp only; rw [ψ.2, neg_add]⟩

theorem RealChars.neg_neg (ψ : RealChars H) : ψ.neg.neg = ψ :=
  Subtype.ext (funext fun g => _root_.neg_neg (ψ.1 g))

theorem RealChars.continuous_neg : Continuous (RealChars.neg (H := H)) :=
  Continuous.subtype_mk
    (continuous_pi fun g : H =>
      (Continuous.comp (continuous_apply (A := fun _ : H => ℝ) g) continuous_subtype_val).neg) _

/-- A multiple of an integral character, as a real character. -/
def RealChars.ofInt (c : ℝ) (χ : H →* Multiplicative ℤ) : RealChars H :=
  ⟨fun g => c * (χ g).toAdd, fun a b => by
    dsimp only
    rw [MonoidHom.map_mul, toAdd_mul, Int.cast_add, mul_add]⟩

variable {G : ℕ → Subgroup Γ} {hG : Antitone G}

/-- Negation preserves richness. -/
theorem Rich.comap_neg {O : Set (RealChars (G 0))} :
    ∀ {n} {U : Set (RealChars (G n))}, Rich hG O n U →
      Rich hG (RealChars.neg ⁻¹' O) n (RealChars.neg ⁻¹' U)
  | 0, U, h => by
    let e : RealChars (G 0) ≃ₜ RealChars (G 0) :=
      ⟨⟨RealChars.neg, RealChars.neg, RealChars.neg_neg, RealChars.neg_neg⟩,
        RealChars.continuous_neg, RealChars.continuous_neg⟩
    refine ⟨h.1.preimage RealChars.continuous_neg, ?_⟩
    show e ⁻¹' O ⊆ closure (e ⁻¹' U)
    rw [← e.preimage_closure]
    exact preimage_mono h.2
  | n + 1, U, ⟨hU, V, hV, hVU⟩ => by
    let e : RealChars (G (n + 1)) ≃ₜ RealChars (G (n + 1)) :=
      ⟨⟨RealChars.neg, RealChars.neg, RealChars.neg_neg, RealChars.neg_neg⟩,
        RealChars.continuous_neg, RealChars.continuous_neg⟩
    refine ⟨hU.preimage RealChars.continuous_neg, _, hV.comap_neg, ?_⟩
    rintro _ ⟨ψ, hψ, rfl⟩
    show RealChars.restrict (hG n.le_succ) ψ ∈ interior (closure (e ⁻¹' U))
    rw [← e.preimage_closure, ← e.preimage_interior]
    exact hVU ⟨_, hψ, rfl⟩

/-- A nonempty open set of characters contains a nonzero one when there is one at all. -/
theorem exists_ne_zero_mem {U : Set (RealChars H)} (hU : IsOpen U) (hne : U.Nonempty)
    (hH : ∃ (χ : RealChars H) (g : H), χ.1 g ≠ 0) : ∃ ψ ∈ U, ∃ g, ψ.1 g ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := hne
  obtain ⟨χ, g, hg⟩ := hH
  by_cases h0 : ψ.1 g = 0
  swap
  · exact ⟨ψ, hψ, g, h0⟩
  let line : ℝ → RealChars H := fun t => ⟨fun k => ψ.1 k + t * χ.1 k, fun a b => by
    dsimp only
    rw [ψ.2, χ.2]; ring⟩
  have hline : Continuous line :=
    (continuous_pi fun k => continuous_const.add (continuous_id.mul continuous_const)).subtype_mk _
  have h₀ : line 0 ∈ U := by
    rwa [show line 0 = ψ from Subtype.ext (funext fun k => by simp [line])]
  obtain ⟨t, ht, ht0⟩ :=
    (dense_compl_singleton (0 : ℝ)).inter_open_nonempty _ (hU.preimage hline) ⟨0, h₀⟩
  exact ⟨line t, ht, g, by simpa [line, h0] using ⟨ht0, hg⟩⟩

/-- **Integral characters in open sets**: an open set containing a nonzero character of a finitely
generated group contains a positive multiple of a surjective integral one. -/
theorem exists_ofInt_mem [Group.FG H] {U : Set (RealChars H)} (hU : IsOpen U) {ψ : RealChars H}
    (hψ : ψ ∈ U) {g₀ : H} (hg₀ : ψ.1 g₀ ≠ 0) :
    ∃ (c : ℝ) (χ : H →* Multiplicative ℤ), 0 < c ∧ Function.Surjective χ ∧
      RealChars.ofInt c χ ∈ U := by
  classical
  obtain ⟨S, hS⟩ := Group.FG.out (G := H)
  let P : Submodule ℤ ℝ := Submodule.span ℤ (ψ.1 '' S)
  have : Module.Finite ℤ P := Module.Finite.span_of_finite ℤ (S.finite_toSet.image _)
  have : Module.Free ℤ P := inferInstance
  have hmem : ∀ k, ψ.1 k ∈ P := by
    intro k
    have hk : k ∈ Subgroup.closure (S : Set H) := hS ▸ Subgroup.mem_top k
    induction hk using Subgroup.closure_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | one => rw [ψ.map_one]; exact zero_mem _
    | mul x y _ _ hx hy => rw [ψ.map_mul]; exact add_mem hx hy
    | inv x _ hx => rw [ψ.map_inv]; exact neg_mem hx
  let b := Module.Free.chooseBasis ℤ P
  let v : Module.Free.ChooseBasisIndex ℤ P → H → ℤ := fun i k => b.repr ⟨ψ.1 k, hmem k⟩ i
  have hv : ∀ i k k', v i (k * k') = v i k + v i k' := fun i k k' => by
    simp only [v]
    rw [← Finsupp.add_apply, ← map_add]
    exact congrArg (fun p => b.repr p i) (Subtype.ext (ψ.map_mul k k'))
  let L : (Module.Free.ChooseBasisIndex ℤ P → ℝ) → RealChars H := fun r =>
    ⟨fun k => ∑ i, r i * v i k, fun k k' => by
      simp [hv, mul_add, Finset.sum_add_distrib]⟩
  have hL : Continuous L :=
    (continuous_pi fun k => continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul continuous_const).subtype_mk _
  have hLψ : L (fun i => ((b i : P) : ℝ)) = ψ := by
    refine Subtype.ext (funext fun k => ?_)
    have h := congrArg (Subtype.val (p := fun x => x ∈ P)) (b.sum_repr ⟨ψ.1 k, hmem k⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul, zsmul_eq_mul] at h
    exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h
  have hdense : DenseRange fun (q : Module.Free.ChooseBasisIndex ℤ P → ℚ) i => (q i : ℝ) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  let U' := L ⁻¹' (U ∩ {φ | φ.1 g₀ ≠ 0})
  have hU' : IsOpen U' :=
    (hU.inter (isOpen_ne_fun ((continuous_apply g₀).comp continuous_subtype_val)
      continuous_const)).preimage hL
  obtain ⟨q, hq⟩ := hdense.exists_mem_open hU' ⟨fun i => ((b i : P) : ℝ), by
    simp only [U', mem_preimage]
    rw [hLψ]
    exact ⟨hψ, hg₀⟩⟩
  let N : ℕ := ∏ i, (q i).den
  have hN : 0 < N := Finset.prod_pos fun i _ => (q i).den_pos
  have hint : ∀ i, ∃ z : ℤ, (z : ℝ) = (q i : ℝ) * N := fun i => by
    refine ⟨(q i).num * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ), ?_⟩
    rw [show N = (q i).den * ∏ j ∈ Finset.univ.erase i, (q j).den from
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm]
    push_cast
    rw [Rat.cast_def, ← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (q i).den_nz)]
  choose z hz using hint
  let χ : H →* Multiplicative ℤ :=
    MonoidHom.mk' (fun k => Multiplicative.ofAdd (∑ i, z i * v i k)) fun k k' => by
      simp [hv, mul_add, Finset.sum_add_distrib]
  have hχ : RealChars.ofInt (N : ℝ)⁻¹ χ = L fun i => (q i : ℝ) := by
    refine Subtype.ext (funext fun k => ?_)
    show (N : ℝ)⁻¹ * ((∑ i, z i * v i k : ℤ) : ℝ) = _
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz]
    field_simp [L]
  obtain ⟨hmemU, hne⟩ : RealChars.ofInt (N : ℝ)⁻¹ χ ∈ U ∩ {φ | φ.1 g₀ ≠ 0} := hχ ▸ hq
  -- divide by the index of the image
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic (MonoidHom.range χ).toAddSubgroup'
  have hdvd : ∀ k, |d| ∣ (χ k).toAdd := fun k => by
    have : (χ k).toAdd ∈ (MonoidHom.range χ).toAddSubgroup' := ⟨k, rfl⟩
    rw [hd, AddSubgroup.mem_closure_singleton] at this
    obtain ⟨n, hn⟩ := this
    exact (abs_dvd _ _).2 ⟨n, by rw [← hn, smul_eq_mul, mul_comm]⟩
  have hd0 : 0 < |d| := abs_pos.2 fun h0 => hne <| by
    show (N : ℝ)⁻¹ * ((χ g₀).toAdd : ℝ) = 0
    obtain ⟨n, hn⟩ := hdvd g₀
    simp [hn, h0]
  let χ' : H →* Multiplicative ℤ :=
    MonoidHom.mk' (fun k => Multiplicative.ofAdd ((χ k).toAdd / |d|)) fun k k' => by
      rw [map_mul, toAdd_mul, Int.add_ediv_of_dvd_left (hdvd k), ofAdd_add]
  refine ⟨(N : ℝ)⁻¹ * |d|, χ', by positivity, fun m => ?_, ?_⟩
  · have : |d| * m.toAdd ∈ (MonoidHom.range χ).toAddSubgroup' := by
      rw [hd, AddSubgroup.mem_closure_singleton]
      obtain ⟨e, he⟩ := (dvd_abs d d).2 dvd_rfl
      exact ⟨e * m.toAdd, by rw [smul_eq_mul, he]; ring⟩
    obtain ⟨k, hk⟩ := this
    refine ⟨k, Multiplicative.toAdd.injective ?_⟩
    show (χ k).toAdd / |d| = _
    rw [show (χ k).toAdd = |d| * m.toAdd from congrArg Multiplicative.toAdd hk,
      Int.mul_ediv_cancel_left _ hd0.ne']
  · convert hmemU using 1
    refine Subtype.ext (funext fun k => ?_)
    show (N : ℝ)⁻¹ * |d| * (((χ k).toAdd / |d| : ℤ) : ℝ) = (N : ℝ)⁻¹ * ((χ k).toAdd : ℝ)
    rw [mul_assoc, ← Int.cast_mul, Int.mul_ediv_cancel' (hdvd k)]

variable {D : Type*} [DivisionRing D] {ι : Γ →* D}

namespace IsChain

variable (h : IsChain G)
include h

/-- **Finitely many elements are approximable on one open symmetric set of characters**, whose
closure contains every restricted class. -/
theorem exists_isOpen_forall_isApproximable (hι : CosetIndependent ι) (S : Finset D)
    (hS : ∀ x ∈ S, x ∈ divClosure ι (G 0)) :
    ∃ (n : ℕ) (A : Set (RealChars (G n))), IsOpen A ∧ (∀ ψ ∈ A, ψ.neg ∈ A) ∧
      (∀ φ : RealChars (G 0), RealChars.restrict (h.antitone n.zero_le) φ ∈ closure A) ∧
      ∀ x ∈ S, ∀ ψ ∈ A, (h.transversal n).IsApproximable ι ψ x := by
  obtain ⟨n, A, -, hr, happ⟩ := h.exists_common isOpen_univ S id
    fun x hx => h.representable hι (hS x hx)
  have hr' := hr.inter isOpen_univ (hr.comap_neg)
  exact ⟨n, A n ∩ RealChars.neg ⁻¹' A n, hr'.isOpen,
    fun ψ hψ => ⟨hψ.2, by rw [mem_preimage, RealChars.neg_neg]; exact hψ.1⟩,
    fun φ => hr'.restrict_mem_closure φ (mem_univ _), fun x hx ψ hψ => happ x hx n le_rfl ψ hψ.1⟩

/-- In an infinite chain every term has a nonzero character. -/
theorem exists_ne_zero [Infinite (G 0)] (n : ℕ) :
    ∃ (χ : RealChars (G n)) (g : G n), χ.1 g ≠ 0 := by
  by_contra! hall
  have heq : ∀ m, n ≤ m → G m = G n := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ k _ ih =>
      refine le_antisymm ((h.antitone k.le_succ).trans ih.le) fun x hx => h.radical_le k ?_
      rw [ih]
      exact mem_charRadical_iff.2 fun ψ => ⟨hx, hall ψ ⟨x, hx⟩⟩
  have hbot : (G n).subgroupOf (G 0) = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun x hx =>
    Subtype.ext (h.separated x fun m => (le_total n m).elim (fun hm => heq m hm ▸ hx)
      fun hm => h.antitone hm hx)
  have := h.finiteIndex n
  rw [hbot] at this
  exact not_finite_iff_infinite.2 ‹_› (Subgroup.finite_iff_finite_and_finiteIndex ⊥ |>.2
    ⟨inferInstance, this⟩)

end IsChain

/-- The image of a group with a rational chain under an injective homomorphism carries a chain. -/
theorem exists_isChain {P : Type*} [Group P] {f : P →* Γ} (hf : Function.Injective f)
    (hP : Group.HasRationalChain P) : ∃ G : ℕ → Subgroup Γ, IsChain G ∧ G 0 = f.range := by
  obtain ⟨N, h₀, hanti, hnormal, hfin, hsep, hstep⟩ := hP
  refine ⟨fun n => (N n).map f, ⟨fun m n hmn => Subgroup.map_mono (hanti hmn), fun n => ⟨?_⟩,
    fun n g hg x hx => ?_, fun x hx => ?_, fun n x hx => ?_⟩, ?_⟩
  · show ((N n).map f).relIndex ((N 0).map f) ≠ 0
    rw [Subgroup.relIndex_map_map_of_injective _ _ hf, h₀, Subgroup.relIndex_top_right]
    exact (hfin n).index_ne_zero
  · obtain ⟨a, -, rfl⟩ := Subgroup.mem_map.1 hg
    obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.1 hx
    exact ⟨a * b * a⁻¹, (hnormal n).conj_mem b hb a, by simp⟩
  · obtain ⟨y, -, rfl⟩ := Subgroup.mem_map.1 (hx 0)
    rw [hsep y fun n => ?_, map_one]
    exact (Subgroup.mem_map_iff_mem hf).1 (hx n)
  · rw [mem_charRadical_iff] at hx
    obtain ⟨hxn, -⟩ := hx ⟨fun _ => 0, fun _ _ => (add_zero 0).symm⟩
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hxn
    refine Subgroup.mem_map_of_mem f (hstep n ⟨y, hy⟩ fun χ => ?_)
    let e := (N n).equivMapOfInjective f hf
    obtain ⟨_, h0⟩ := hx ⟨fun k => (χ (e.symm k)).toAdd, fun a b => by
      dsimp only; rw [map_mul, map_mul, toAdd_mul]⟩
    have he : e.symm ⟨f y, hxn⟩ = ⟨y, hy⟩ := e.symm_apply_eq.2 (Subtype.ext rfl)
    dsimp only at h0
    rw [he] at h0
    exact Multiplicative.toAdd.injective h0
  · simp [h₀, MonoidHom.range_eq_map]

end VirtualFibring
