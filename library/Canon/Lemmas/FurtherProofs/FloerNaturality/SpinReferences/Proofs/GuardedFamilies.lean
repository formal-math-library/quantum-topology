/-
Guards for lifts of combinations of several families of cuts.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.TripleWitness
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.ChernFunction
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.LinearBound

/-!
# Guarded families of cuts

For several families of cuts of a space an integral combination of all cut functions, with a real
lift of its class, has an integer as its value at every point; for families in general position
these are the periodic domains.  The families are guarded when a lift whose values are at least half
of its pairing is trivial.  They stay guarded when a family joins them that is wound often enough:
its coefficients cost more than the pairing can pay.

## Main definitions

* `FurtherProofs.FloerNaturality.cutLifts`: coefficients with a lift.
* `FurtherProofs.FloerNaturality.IsGuarded`: guarded families.
* `FurtherProofs.FloerNaturality.Follows`: a family follows another one off a set.

## Main results

* `FurtherProofs.FloerNaturality.IsGuarded.exists_forall_joinCuts`: wound families join.
-/

open Set Function Topology unitInterval FloerAnalysis.Isotopy

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : Type} [TopologicalSpace X] {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- The class modulo integers of a combination of the cut functions of one family. -/
def comboClass (F : CutFamily X ι) : (ι → ℤ) →+ C(X, AddCircle (1 : ℝ)) where
  toFun v := ⟨fun x => (F.combo v x : AddCircle (1 : ℝ)), F.continuous_coe_combo v⟩
  map_zero' := by
    ext x
    simp
  map_add' v v' := by
    ext x
    simp [CutFamily.combo_add]

/-- The class modulo integers of a combination of the cut functions of several families. -/
def cutClass (F : κ → CutFamily X ι) : (κ → ι → ℤ) →+ C(X, AddCircle (1 : ℝ)) :=
  ∑ a, (comboClass (F a)).comp (Pi.evalAddMonoidHom (fun _ => ι → ℤ) a)

/-- The value at a point of coefficients with a real function: the function less the combination. -/
def cutValue (F : κ → CutFamily X ι) (x : X) : (κ → ι → ℤ) × C(X, ℝ) →+ ℝ where
  toFun q := q.2 x - ∑ a, (F a).combo (q.1 a) x
  map_zero' := by simp
  map_add' q q' := by
    simp [CutFamily.combo_add, Finset.sum_add_distrib]
    ring

/-- Coefficients with a lift of the class of the combination whose value at `w` is zero. -/
def cutLifts (F : κ → CutFamily X ι) (w : X) : AddSubgroup ((κ → ι → ℤ) × C(X, ℝ)) :=
  (realClass.comp (AddMonoidHom.snd _ _) - (cutClass F).comp (AddMonoidHom.fst _ _)).ker ⊓
    (cutValue F w).ker

variable {F : κ → CutFamily X ι} {w : X} {q : (κ → ι → ℤ) × C(X, ℝ)}

/-- The class of a combination at a point. -/
theorem cutClass_apply (N : κ → ι → ℤ) (x : X) :
    cutClass F N x = ((∑ a, (F a).combo (N a) x : ℝ) : AddCircle (1 : ℝ)) := by
  simp only [cutClass, AddMonoidHom.finsetSum_apply, ContinuousMap.coe_sum, Finset.sum_apply]
  exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _).symm

/-- Membership in the lifts. -/
theorem mem_cutLifts :
    q ∈ cutLifts F w ↔ realClass q.2 = cutClass F q.1 ∧ cutValue F w q = 0 := by
  simp [cutLifts, AddMonoidHom.mem_ker, sub_eq_zero]

/-- The values of a lift are integers. -/
theorem exists_int_cutValue (h : q ∈ cutLifts F w) (x : X) : ∃ m : ℤ, (m : ℝ) = cutValue F x q := by
  have h1 := DFunLike.congr_fun (mem_cutLifts.1 h).1 x
  rw [realClass_apply, cutClass_apply] at h1
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1
    (show ((cutValue F x q : ℝ) : AddCircle (1 : ℝ)) = 0 by
      show ((q.2 x - ∑ a, (F a).combo (q.1 a) x : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [AddCircle.coe_sub, h1, sub_self])
  exact ⟨m, by simpa using hm⟩

/-- The families `F` are *guarded* for the pairing `p` on the set `Z`: a lift with coefficients for
the families in `U` whose values on `Z` are at least half of its pairing, an integer, is trivial; if
`P` is false this is asked for the pairing zero only. -/
def IsGuarded (F : κ → CutFamily X ι) (w : X) (p : (κ → ι → ℤ) →+ ℝ) (P : Prop) (U : Set κ)
    (Z : Set X) : Prop :=
  ∀ q ∈ cutLifts F w, (∀ a ∉ U, q.1 a = 0) → ∀ m : ℤ, 2 * (m : ℝ) = p q.1 → (P ∨ m = 0) →
    (∀ z ∈ Z, (m : ℝ) ≤ cutValue F z q) → q.1 = 0

/-- The combinations of the family `F'` are those of `F` up to real functions that account for the
difference on `Z`, as after an isotopy that fixes `Z`. -/
def Follows (F F' : CutFamily X ι) (Z : Set X) : Prop :=
  ∀ n, ∃ g : C(X, ℝ), (∀ x, (F'.combo n x : AddCircle (1 : ℝ)) =
    ((g x + F.combo n x : ℝ) : AddCircle (1 : ℝ))) ∧ ∀ z ∈ Z, F'.combo n z = g z + F.combo n z

/-- The families with one more. -/
abbrev joinCuts (F : κ → CutFamily X ι) (F' : CutFamily X ι) (o : Option κ) : CutFamily X ι :=
  o.elim F' F

variable {F₀ F₁ : CutFamily X ι} {Z : Set X} {r : (Option κ → ι → ℤ) × C(X, ℝ)}

/-- The values for one more family. -/
theorem cutValue_joinCuts (x : X) :
    cutValue (joinCuts F F₁) x r = cutValue F x (r.1 ∘ some, r.2) - F₁.combo (r.1 none) x := by
  simp only [cutValue, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fintype.sum_option, Option.elim,
    comp_apply]
  ring

/-- A lift for one more family without coefficients there. -/
theorem mem_cutLifts_of_joinCuts (h : r ∈ cutLifts (joinCuts F F₁) w) (h0 : r.1 none = 0) :
    (r.1 ∘ some, r.2) ∈ cutLifts F w := by
  obtain ⟨h1, h2⟩ := mem_cutLifts.1 h
  refine mem_cutLifts.2 ⟨h1.trans ?_, ?_⟩
  · ext x
    rw [cutClass_apply, cutClass_apply, Fintype.sum_option]
    simp [h0]
  · rw [cutValue_joinCuts, h0] at h2
    simpa using h2

/-- **Lifts follow an isotopy** of the last family that fixes a set and keep their values there. -/
theorem Follows.exists_mem_cutLifts (h : Follows F₀ F₁ Z) (hw : w ∈ Z)
    (hr : r ∈ cutLifts (joinCuts F F₁) w) :
    ∃ L : C(X, ℝ), (r.1, L) ∈ cutLifts (joinCuts F F₀) w ∧
      ∀ z ∈ Z, cutValue (joinCuts F F₀) z (r.1, L) = cutValue (joinCuts F F₁) z r := by
  obtain ⟨g, hg, hgZ⟩ := h (r.1 none)
  have hv : ∀ z ∈ Z, cutValue (joinCuts F F₀) z (r.1, r.2 - g) = cutValue (joinCuts F F₁) z r :=
    fun z hz => by
      rw [cutValue_joinCuts, cutValue_joinCuts, hgZ z hz]
      simp only [cutValue, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ContinuousMap.sub_apply]
      ring
  obtain ⟨h1, h2⟩ := mem_cutLifts.1 hr
  refine ⟨r.2 - g, mem_cutLifts.2 ⟨?_, (hv w hw).trans h2⟩, hv⟩
  ext x
  have h3 := DFunLike.congr_fun h1 x
  rw [realClass_apply, cutClass_apply, Fintype.sum_option, AddCircle.coe_add] at h3
  rw [realClass_apply, cutClass_apply, Fintype.sum_option, ContinuousMap.sub_apply,
    AddCircle.coe_sub, h3, AddCircle.coe_add]
  have h4 := hg x
  simp only [Option.elim] at h4 ⊢
  rw [h4, AddCircle.coe_add]
  abel

/-- A larger set guards as well, and fewer families. -/
theorem IsGuarded.mono {p : (κ → ι → ℤ) →+ ℝ} {P : Prop} {U U' : Set κ} {Z' : Set X}
    (h : IsGuarded F w p P U Z) (hU : U' ⊆ U) (hZ : Z ⊆ Z') : IsGuarded F w p P U' Z' :=
  fun q hq hq' m hm hP hle => h q hq (fun a ha => hq' a fun h' => ha (hU h')) m hm hP
    fun z hz => hle z (hZ hz)

/-- The value changes along a path off the other families by the crossing numbers. -/
theorem sum_crossing_eq_cutValue (hr : r ∈ cutLifts (joinCuts F F₁) w) {x y : X} (γ : Path x y)
    (hγ : ∀ a t, γ t ∉ (F a).union) :
    ∑ i, (r.1 none i : ℝ) * crossing (F₁.isCut i) γ =
      cutValue (joinCuts F F₁) y r - cutValue (joinCuts F F₁) x r := by
  have hc : Continuous fun t => r.2 (γ t) - ∑ a, (F a).combo (r.1 (some a)) (γ t) :=
    (r.2.continuous.comp γ.continuous).sub <| continuous_finsetSum _ fun a _ =>
      continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := (F a).combo (r.1 (some a)))
        (f := fun t => γ t) ((F a).continuousAt_combo_of_notMem _ (hγ a t))
        γ.continuous.continuousAt
  rw [sum_mul_crossing F₁ (r.1 none) γ ⟨_, hc⟩ fun t => ?_]
  · rw [cutValue_joinCuts, cutValue_joinCuts]
    simp [cutValue]
  · have h := DFunLike.congr_fun (mem_cutLifts.1 hr).1 (γ t)
    rw [realClass_apply, cutClass_apply, Fintype.sum_option, AddCircle.coe_add] at h
    show ((r.2 (γ t) - ∑ a, (F a).combo (r.1 (some a)) (γ t) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.coe_sub, h]
    exact add_sub_cancel_right _ _

/-- **Wound families join.**  Guarded families stay guarded with one more family that follows a
given one off a finite guarding set and is wound often enough in their complement. -/
theorem IsGuarded.exists_forall_joinCuts {d : ℕ} {F : κ → CutFamily X (Fin d)}
    {p : (κ → Fin d → ℤ) →+ ℝ} {P : Prop} {U : Set κ} (h : IsGuarded F w p P U Z)
    (hZ : Z.Finite) (hw : w ∈ Z) (F₀ : CutFamily X (Fin d)) {p' : (Option κ → Fin d → ℤ) →+ ℝ}
    (hp : ∀ N, N none = 0 → p' N = p (N ∘ some)) :
    ∃ C : ℕ, ∀ (F₁ : CutFamily X (Fin d)) (V Q : Set X) (n : ℕ), C < n → Follows F₀ F₁ Z →
      (∀ a, Disjoint V (F a).union) → HasWindingPaths F₁ w V Q n →
        IsGuarded (joinCuts F F₁) w p' P (insert none (some '' U)) (Z ∪ Q) := by
  have : Finite Z := hZ
  -- lifts without coefficients for the last family
  have hzero : ∀ {F₁ : CutFamily X (Fin d)} {r : (Option κ → Fin d → ℤ) × C(X, ℝ)} {m : ℤ},
      r ∈ cutLifts (joinCuts F F₁) w → r.1 none = 0 → (∀ a ∉ U, r.1 (some a) = 0) →
      2 * (m : ℝ) = p' r.1 → (P ∨ m = 0) → (∀ z ∈ Z, (m : ℝ) ≤ cutValue (joinCuts F F₁) z r) →
      r.1 = 0 := by
    intro F₁ r m hr h0 hU hm hP hle
    have := h _ (mem_cutLifts_of_joinCuts hr h0) hU m (hm.trans (hp _ h0)) hP fun z hz => by
      have := hle z hz
      rw [cutValue_joinCuts, h0] at this
      simpa using this
    funext o
    cases o with
    | none => exact h0
    | some a => exact congrFun this a
  let G : AddSubgroup ((Z → ℤ) × (Fin d → ℤ) × ℤ) :=
    { carrier := {t | ∃ r ∈ cutLifts (joinCuts F F₀) w, (∀ a ∉ U, r.1 (some a) = 0) ∧
        (∀ z : Z, (t.1 z : ℝ) = cutValue (joinCuts F F₀) z r) ∧ t.2.1 = r.1 none ∧
        2 * (t.2.2 : ℝ) = p' r.1 ∧ (P ∨ t.2.2 = 0)}
      zero_mem' := ⟨0, zero_mem _, fun _ _ => rfl, fun z => by simp, rfl, by simp, .inr rfl⟩
      add_mem' := by
        rintro t t' ⟨r, hr, hU, hv, hn, hm, hP⟩ ⟨r', hr', hU', hv', hn', hm', hP'⟩
        refine ⟨r + r', add_mem hr hr', fun a ha => ?_, fun z => ?_, ?_, ?_, ?_⟩
        · simp [hU a ha, hU' a ha]
        · simp [hv, hv']
        · simp [hn, hn']
        · simp [← hm, ← hm', mul_add]
        · rcases hP with hP | hP
          · exact .inl hP
          · exact hP'.imp_right fun hP' => by simp [hP, hP']
      neg_mem' := by
        rintro t ⟨r, hr, hU, hv, hn, hm, hP⟩
        refine ⟨-r, neg_mem hr, fun a ha => ?_, fun z => ?_, ?_, ?_, ?_⟩
        · simp [hU a ha]
        · simp [hv]
        · simp [hn]
        · simp [← hm]
        · exact hP.imp_right fun hP => by simp [hP] }
  obtain ⟨C, hC⟩ := exists_forall_neg_le (G := G) <| by
    rintro k m ⟨r, hr, hU, hv, hn, hm, hP⟩ hle
    have := hzero hr hn.symm hU hm hP fun z hz => by
      rw [← hv ⟨z, hz⟩]
      exact_mod_cast hle ⟨z, hz⟩
    rw [this, map_zero] at hm
    simp at hm
    exact hm.ge
  refine ⟨d * C, fun F₁ V Q n hn hF hV hpath r hr hU m hm hP hle => ?_⟩
  have hU' : ∀ a ∉ U, r.1 (some a) = 0 := fun a ha => hU _ (by simpa using ha)
  refine hzero hr ?_ hU' hm hP fun z hz => hle z (.inl hz)
  -- the values at the points of the guarding set
  obtain ⟨L, hL, hLZ⟩ := hF.exists_mem_cutLifts hw hr
  choose v hv using fun z : Z => exists_int_cutValue hL z
  have hbound := hC v (r.1 none) m ⟨_, hL, hU', hv, rfl, hm, hP⟩ fun z => by
    have := hle z (.inl z.2)
    rw [← hLZ z z.2, ← hv] at this
    exact_mod_cast this
  -- the values at the ends of the paths
  have hpay : ∀ i, n * |r.1 none i| ≤ -m := by
    intro i
    have key : ∀ e : ℤ, e = 1 ∨ e = -1 → m ≤ r.1 none i * (e * n) := by
      intro e he
      obtain ⟨y, hy, γ, hγ, h1, h2⟩ := hpath i e (by exact_mod_cast he)
      have hs := sum_crossing_eq_cutValue hr γ fun a t h' => disjoint_left.1 (hV a) (hγ t) h'
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [h2 j hj, mul_zero])
        (fun h => absurd (Finset.mem_univ i) h), h1, (mem_cutLifts.1 hr).2, sub_zero] at hs
      have := hle y (.inr hy)
      rw [← hs] at this
      exact_mod_cast this
    have h1 := key 1 (.inl rfl)
    have h2 := key (-1) (.inr rfl)
    rcases abs_cases (r.1 none i) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have hsum : n * ∑ i, |r.1 none i| ≤ d * (C * ∑ i, |r.1 none i|) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => hpay i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)
  have hnonneg : 0 ≤ ∑ i, |r.1 none i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs0 : ∑ i, |r.1 none i| = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne hnonneg (Ne.symm hne)
    have : ((d * C : ℕ) : ℤ) < n := by exact_mod_cast hn
    push_cast at this
    nlinarith
  funext i
  exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 hs0 i
    (Finset.mem_univ i))

end FurtherProofs.FloerNaturality
