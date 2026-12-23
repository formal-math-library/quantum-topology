/-
Choices and values on the sublinks of a smoothing.
-/
import Canon.Lemmas.LMOV.Configuration.Flip.Smoothing

/-!
# Choices of decorated positions at a crossing

Positions at the crossing, completed by the first positions of the classes away from it, are a
choice for the configuration and for its smoothings, and a sublink away from the crossing has the
same value in all of them.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Config.isChoice_union`.
* `LMOV.Configuration.Config.value_smoothed_of_notMem`.
-/

noncomputable section

namespace LMOV.Configuration.Config

open Congruence Cable HeckeAlgebraB

variable {C C' : Config} {i : ℕ} {v : List (ℕ × Bool)} {R : Type*} [CommRing R] {P : Setting R}
  {N : ℕ}

/-- The other sign of the first letter is valid. -/
theorem IsValid.withWord_neg (hC : C.IsValid) (hw : C.word = (i, true) :: v) :
    (C.withWord ((i, false) :: v)).IsValid := by
  obtain ⟨h₁, h₂, h₃⟩ := hC
  rw [hw] at h₁ h₂ h₃
  exact ⟨List.forall_mem_cons.2 ⟨(List.forall_mem_cons.1 h₁).1, (List.forall_mem_cons.1 h₁).2⟩,
    h₂, h₃⟩

/-- A configuration with its own word. -/
theorem withWord_self (hw : C.word = (i, true) :: v) : C.withWord ((i, true) :: v) = C := by
  rw [← hw]
  rfl

/-- The decorated positions away from the classes of `T`. -/
def restPositions (C : Config) (T : Finset ℕ) : Finset ℕ :=
  C.firstPositions.filter fun p => C.lab p ∉ T

/-- The decorated positions away from `T` are marked and away from `T`. -/
theorem mem_restPositions {T : Finset ℕ} {p : ℕ} (h : p ∈ C.restPositions T) :
    p < C.k ∧ C.marked (C.lab p) = true ∧ C.lab p ∉ T := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 h
  obtain ⟨h₃, h₄, -⟩ := Finset.mem_filter.1 h₁
  exact ⟨Finset.mem_range.1 h₃, h₄, h₂⟩

/-- Positions with one of each marked class over `T`, completed by first positions, are a
choice. -/
theorem isChoice_union {S S' T F₀ : Finset ℕ} (hk : C'.k = C.k)
    (hout : ∀ p < C.k, C.lab p ∉ T → C'.lab p = C.lab p ∧
      C'.marked (C.lab p) = C.marked (C.lab p))
    (hdisj : ∀ p < C.k, ∀ q < C.k, C.lab p ∈ T → C.lab q ∉ T → C'.lab p ≠ C'.lab q)
    (hS : ∀ p < C.k, C'.lab p ∈ S' ↔ C.lab p ∈ S)
    (hF₀ : ∀ q ∈ F₀, q < C.k ∧ C.lab q ∈ T ∧ C'.marked (C'.lab q) = true)
    (hinj : ∀ q ∈ F₀, ∀ q' ∈ F₀, C'.lab q = C'.lab q' → q = q')
    (hrep : ∀ p < C.k, C.lab p ∈ S → C.lab p ∈ T → C'.marked (C'.lab p) = true →
      ∃ q ∈ F₀, C'.lab q = C'.lab p) :
    C'.IsChoice S' (F₀ ∪ C.restPositions T) := by
  intro p hp hpS
  rw [hk] at hp
  refine ⟨fun h => ?_, fun hm => ?_⟩
  · rcases Finset.mem_union.1 h with h | h
    · exact (hF₀ p h).2.2
    · obtain ⟨-, hm, hT⟩ := mem_restPositions h
      rw [(hout p hp hT).1, (hout p hp hT).2, hm]
  by_cases hT : C.lab p ∈ T
  · obtain ⟨q, hq, hql⟩ := hrep p hp ((hS p hp).1 hpS) hT hm
    refine ⟨q, ⟨hk.symm ▸ (hF₀ q hq).1, hql, Finset.mem_union_left _ hq⟩, ?_⟩
    rintro y ⟨hy, hyl, hyF⟩
    rw [hk] at hy
    rcases Finset.mem_union.1 hyF with h | h
    · exact hinj y h q hq (hyl.trans hql.symm)
    · exact absurd hyl.symm (hdisj p hp y hy hT (mem_restPositions h).2.2)
  · obtain ⟨e, e'⟩ := hout p hp hT
    rw [e, e'] at hm
    obtain ⟨q, ⟨hq, hql, hqF⟩, huniq⟩ :=
      (C.isChoice_firstPositions S p hp ((hS p hp).1 hpS)).2 hm
    have hqT : C.lab q ∉ T := by rwa [hql]
    refine ⟨q, ⟨hk.symm ▸ hq, ?_, Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hqF, hqT⟩)⟩, ?_⟩
    · rw [(hout q hq hqT).1, hql, e]
    · rintro y ⟨hy, hyl, hyF⟩
      rw [hk] at hy
      rcases Finset.mem_union.1 hyF with h | h
      · exact absurd hyl (hdisj y hy p hp (hF₀ y h).2.1 hT)
      · obtain ⟨-, -, hyT⟩ := mem_restPositions h
        exact huniq y ⟨hy, by rw [← (hout y hy hyT).1, hyl, e], (Finset.mem_filter.1 h).1⟩

/-- Configurations with the same classes on a sublink give it the same weight. -/
theorem weightProd_eq_of_lab_eq {S : Finset ℕ} (hk : C'.k = C.k)
    (hlab : ∀ p < C.k, C'.lab p ∈ S ↔ C.lab p ∈ S)
    (heq : ∀ p < C.k, C.lab p ∈ S → C'.lab p = C.lab p ∧
      C'.marked (C.lab p) = C.marked (C.lab p)) :
    C'.weightProd P S = C.weightProd P S := by
  have hmc : (C'.markedClasses.filter fun c => c ∈ S) = C.markedClasses.filter fun c => c ∈ S := by
    rw [markedClasses_filter_eq, markedClasses_filter_eq, hk]
    ext d
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor <;> rintro ⟨p, ⟨hp, hm, hS⟩, rfl⟩
    · obtain ⟨e, e'⟩ := heq p hp ((hlab p hp).1 hS)
      rw [e, e'] at hm
      exact ⟨p, ⟨hp, hm, (hlab p hp).1 hS⟩, e.symm⟩
    · obtain ⟨e, e'⟩ := heq p hp hS
      exact ⟨p, ⟨hp, by rw [e, e', hm], (hlab p hp).2 hS⟩, e⟩
  rw [weightProd, weightProd, hmc]
  refine Finset.prod_congr rfl fun c hc => ?_
  have hcS := (Finset.mem_filter.1 hc).2
  rw [show C'.positions c = C.positions c by
    rw [positions, positions, hk]
    refine Finset.filter_congr fun p hp => ?_
    have hp := Finset.mem_range.1 hp
    by_cases hS : C.lab p ∈ S
    · rw [(heq p hp hS).1]
    · exact iff_of_false (fun e => hS ((hlab p hp).1 (e ▸ hcS))) fun e => hS (e ▸ hcS)]

/-- **A sublink away from the crossing** has the same value after smoothing. -/
theorem value_smoothed_of_notMem {S T : Finset ℕ} (hC : C.IsValid) (hC' : C'.IsValid)
    (hw : C.word = (i, true) :: v) (hN : C.strands P.n C.classes ≤ N) (hk : C'.k = C.k)
    (hv : C'.word = v) (hiT : C.lab i ∈ T) (hiT' : C.lab (i + 1) ∈ T)
    (hST : Disjoint S T) (hlab : ∀ p < C.k, C'.lab p ∈ S ↔ C.lab p ∈ S)
    (hout : ∀ p < C.k, C.lab p ∉ T → C'.lab p = C.lab p ∧
      C'.marked (C.lab p) = C.marked (C.lab p))
    (hdisj : ∀ p < C.k, ∀ q < C.k, C.lab p ∈ T → C.lab q ∉ T → C'.lab p ≠ C'.lab q) :
    C'.value P N S = (C.withWord ((i, false) :: v)).value P N S := by
  have hnT : ∀ {p}, C.lab p ∈ S → C.lab p ∉ T := fun h => Finset.disjoint_left.1 hST h
  have hmk : ∀ p < C.k, C.lab p ∈ S → C'.marked (C'.lab p) = C.marked (C.lab p) := fun p hp h => by
    rw [(hout p hp (hnT h)).1, (hout p hp (hnT h)).2]
  have hsz : C'.sizes P.n S = C.sizes P.n S := sizes_eq_of hk hlab hmk
  have hstr : C.strands P.n S ≤ N := C.strands_le_strands_classes.trans hN
  have hstr' : C'.strands P.n S = C.strands P.n S := by rw [strands, strands, hk, hsz]
  have hF' : C'.IsChoice S (∅ ∪ C.restPositions T) :=
    isChoice_union hk hout hdisj hlab (fun q hq => absurd hq (Finset.notMem_empty q))
      (fun q hq => absurd hq (Finset.notMem_empty q)) fun p _ hS hT _ => absurd hT (hnT hS)
  have hF : (C.withWord ((i, false) :: v)).IsChoice S (∅ ∪ C.restPositions T) :=
    isChoice_union rfl (fun p _ _ => ⟨rfl, rfl⟩) (fun p _ q _ hp hq e => hq (e ▸ hp))
      (fun p _ => Iff.rfl) (fun q hq => absurd hq (Finset.notMem_empty q))
      (fun q hq => absurd hq (Finset.notMem_empty q)) fun p _ hS hT _ => absurd hT (hnT hS)
  have hz : C.sizes P.n S i = 0 ∧ C.sizes P.n S (i + 1) = 0 :=
    ⟨if_neg fun h => hnT h.2 hiT, if_neg fun h => hnT h.2 hiT'⟩
  have hdeco : C'.decoProd P N S (∅ ∪ C.restPositions T) =
      C.decoProd P N S (∅ ∪ C.restPositions T) :=
    decoProd_eq_of hk hsz fun p hp => and_congr_right fun _ => hlab p hp
  rw [← valueAt_eq_value P hC' (hstr'.trans_le hstr) hF',
    ← valueAt_eq_value P (hC.withWord_neg hw) hstr hF]
  show _ = C.weightProd P S * P.circle ^ C.strands P.n S * Induced.family P.param N
    (C.decoProd P N S (∅ ∪ C.restPositions T) *
      (crossHom P.s N (wordBraid N ((i, false) :: v) (C.sizes P.n S)) : Hk P.s N))
  rw [valueAt, hdeco, hstr', hv, hsz,
    weightProd_eq_of_lab_eq hk hlab (fun p hp h => hout p hp (hnT h)), wordBraid,
    letterBraid_eq_one N (sz := C.sizes P.n S) (l := (i, false)) (Or.inl hz.1), one_mul,
    comp_swapPos_eq (hz.1.trans hz.2.symm)]

/-- The two signs agree on a sublink that misses a bundle of the crossing. -/
theorem value_flip_of_notMem (hw : C.word = (i, true) :: v) {S : Finset ℕ}
    (h : ¬(C.lab i ∈ S ∧ C.lab (i + 1) ∈ S)) :
    C.value P N S = (C.withWord ((i, false) :: v)).value P N S := by
  conv_lhs => rw [← withWord_self hw]
  exact valueAt_flip_of_notMem h true false

end LMOV.Configuration.Config
