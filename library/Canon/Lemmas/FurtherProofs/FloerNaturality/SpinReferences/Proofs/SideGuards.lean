/-
Guards for families on two sides.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.GuardedFamilies

/-!
# Guards for families on two sides

Of several families of cuts some are lower ones.  The pairing of a combination with a lift is minus
the value of a function of maps to the circle at the lower part of the combination.  Guards pass to
some of the families, and a finite set that meets every region of the cuts guards as well as all
points off the cuts.

## Main definitions

* `FurtherProofs.FloerNaturality.sidePairing`: the pairing.

## Main results

* `FurtherProofs.FloerNaturality.IsGuarded.comp`: some of the families.
* `FurtherProofs.FloerNaturality.IsGuarded.exists_forall_sidePairing`: one more family.
* `FurtherProofs.FloerNaturality.IsGuarded.of_meets`: finite guarding sets.
-/

open Set Function Topology FloerAnalysis.Isotopy

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : Type} [TopologicalSpace X] {κ κ' ι : Type*} [Fintype κ] [Fintype κ'] [Fintype ι]
  {F : κ → CutFamily X ι} {w : X} {P : Prop} {Z Z' : Set X} {T T' : Set κ} {T₁ T₁' : Set κ'}
  {χ : C(X, AddCircle (1 : ℝ)) →+ ℝ}

/-- The pairing of the coefficients of several families of which those in `T` are the lower ones:
minus the value of `χ` at the class of the lower part. -/
def sidePairing (χ : C(X, AddCircle (1 : ℝ)) →+ ℝ) (F : κ → CutFamily X ι) (T : Set κ) :
    (κ → ι → ℤ) →+ ℝ where
  toFun N := -χ (cutClass F (T.indicator N))
  map_zero' := by simp
  map_add' N N' := by
    rw [indicator_add', map_add, map_add, neg_add]

/-- The class of the part of a combination that belongs to one family. -/
theorem cutClass_indicator_singleton (a : κ) (N : κ → ι → ℤ) :
    cutClass F (({a} : Set κ).indicator N) = comboClass (F a) (N a) := by
  ext x
  rw [cutClass_apply, Finset.sum_eq_single a (fun b _ hb => by
    rw [indicator_of_notMem (by simpa using hb)]
    simp) fun h => absurd (Finset.mem_univ a) h, indicator_of_mem (mem_singleton a)]
  rfl

/-- The pairing when one family is the only lower one. -/
theorem sidePairing_singleton (a : κ) (N : κ → ι → ℤ) :
    sidePairing χ F {a} N = -χ (comboClass (F a) (N a)) :=
  congrArg (-χ ·) (cutClass_indicator_singleton a N)

/-- The pairing of a lift when one family is the only upper one. -/
theorem sidePairing_compl_singleton (hχ : ∀ g, χ (realClass g) = 0) {q : (κ → ι → ℤ) × C(X, ℝ)}
    (hq : q ∈ cutLifts F w) (a : κ) : sidePairing χ F {a}ᶜ q.1 = χ (comboClass (F a) (q.1 a)) := by
  show -χ (cutClass F (({a} : Set κ)ᶜ.indicator q.1)) = _
  rw [indicator_compl, map_sub, map_sub, ← (mem_cutLifts.1 hq).1, hχ, cutClass_indicator_singleton]
  ring

/-- The values of a lift are constant on the regions. -/
theorem cutValue_eq_of_mem {q : (κ → ι → ℤ) × C(X, ℝ)} (hq : q ∈ cutLifts F w) {x y : X}
    (hx : x ∉ ⋃ a, (F a).union) (hy : y ∈ connectedComponentIn (⋃ a, (F a).union)ᶜ x) :
    cutValue F y q = cutValue F x q := by
  set C := connectedComponentIn (⋃ a, (F a).union)ᶜ x
  have hC : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1
    isPreconnected_connectedComponentIn
  have hc : Continuous fun z : C => cutValue F z q := by
    refine continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (g := fun z => cutValue F z q)
      (f := Subtype.val) ?_ continuousAt_subtype_val
    have hz : ∀ a, z.1 ∉ (F a).union := fun a ha =>
      connectedComponentIn_subset _ _ z.2 (mem_iUnion.2 ⟨a, ha⟩)
    exact q.2.continuous.continuousAt.sub
      (tendsto_finsetSum _ fun a _ => (F a).continuousAt_combo_of_notMem _ (hz a))
  exact eq_of_forall_exists_int hc (fun z => (exists_int_cutValue hq z).imp fun _ h => h.symm)
    ⟨y, hy⟩ ⟨x, mem_connectedComponentIn hx⟩

/-- **A set that meets every region** guards as well as all points off the cuts. -/
theorem IsGuarded.of_meets {p : (κ → ι → ℤ) →+ ℝ} {U : Set κ}
    (h : IsGuarded F w p P U (⋃ a, (F a).union)ᶜ)
    (hZ : ∀ x ∉ ⋃ a, (F a).union, ∃ z ∈ Z, z ∈ connectedComponentIn (⋃ a, (F a).union)ᶜ x) :
    IsGuarded F w p P U Z := fun q hq hU m hm hP hle => h q hq hU m hm hP fun x hx => by
  obtain ⟨z, hz, hzx⟩ := hZ x hx
  exact (hle z hz).trans_eq (cutValue_eq_of_mem hq hx hzx)

/-- **Some of the families** are guarded. -/
theorem IsGuarded.comp (h : IsGuarded F w (sidePairing χ F T) P (T ∪ T') Z) (hd : Disjoint T T')
    {e : κ' → κ} (he : Injective e) (hT : ∀ a ∈ T₁, e a ∈ T) (hT' : ∀ a ∈ T₁', e a ∈ T') :
    IsGuarded (F ∘ e) w (sidePairing χ (F ∘ e) T₁) P (T₁ ∪ T₁') Z := by
  classical
  intro q hq hU m hm hP hle
  have hsum : ∀ (N : κ' → ι → ℤ) (x : X), ∑ a, (F a).combo (extend e N 0 a) x =
      ∑ a, ((F ∘ e) a).combo (N a) x := fun N x => by
    refine (Fintype.sum_of_injective e he _ _ (fun a ha => ?_) fun a => ?_).symm
    · rw [extend_apply' _ _ _ fun ⟨b, hb⟩ => ha ⟨b, hb⟩]
      simp
    · rw [he.extend_apply]
      rfl
  have hcls : ∀ N : κ' → ι → ℤ, cutClass F (extend e N 0) = cutClass (F ∘ e) N := fun N => by
    ext x
    rw [cutClass_apply, cutClass_apply, hsum]
  have hval : ∀ x, cutValue F x (extend e q.1 0, q.2) = cutValue (F ∘ e) x q := fun x =>
    congrArg (q.2 x - ·) (hsum q.1 x)
  have hind : T.indicator (extend e q.1 0) = extend e (T₁.indicator q.1) 0 := by
    funext a
    by_cases ha : ∃ b, e b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [he.extend_apply]
      by_cases hb : b ∈ T₁
      · rw [indicator_of_mem hb, indicator_of_mem (hT b hb), he.extend_apply]
      rw [indicator_of_notMem hb]
      by_cases hb' : b ∈ T₁'
      · exact indicator_of_notMem (disjoint_right.1 hd (hT' b hb')) _
      · have : q.1 b = 0 := hU b fun h => h.elim hb hb'
        rw [indicator_apply, he.extend_apply, this, ite_self]
    · rw [extend_apply' _ _ _ ha, indicator_apply, extend_apply' _ _ _ ha]
      exact ite_self _
  have hzero := h (extend e q.1 0, q.2) (mem_cutLifts.2 ⟨(mem_cutLifts.1 hq).1.trans (hcls _).symm,
    (hval w).trans (mem_cutLifts.1 hq).2⟩) (fun a ha => ?_) m (hm.trans ?_) hP fun z hz =>
      (hle z hz).trans_eq (hval z).symm
  · funext a
    rw [← he.extend_apply q.1 0 a]
    exact congrFun hzero (e a)
  · show extend e q.1 0 a = 0
    by_cases hb : ∃ b, e b = a
    · obtain ⟨b, rfl⟩ := hb
      rw [he.extend_apply]
      exact hU b fun h => ha (h.imp (hT b) (hT' b))
    · exact extend_apply' _ _ _ hb
  · show -χ (cutClass (F ∘ e) (T₁.indicator q.1)) = -χ (cutClass F (T.indicator (extend e q.1 0)))
    rw [hind, hcls]

/-- The pairing for one more family that follows a given one off a set. -/
theorem sidePairing_joinCuts (hχ : ∀ g : C(X, ℝ), χ (realClass g) = 0) {F₀ F₁ : CutFamily X ι}
    (h : Follows F₀ F₁ Z) (V : Set (Option κ)) :
    sidePairing χ (joinCuts F F₁) V = sidePairing χ (joinCuts F F₀) V := by
  ext N
  obtain ⟨g, hg, -⟩ := h (V.indicator N none)
  have e : cutClass (joinCuts F F₁) (V.indicator N) =
      realClass g + cutClass (joinCuts F F₀) (V.indicator N) := by
    ext x
    rw [ContinuousMap.add_apply, cutClass_apply, cutClass_apply, realClass_apply,
      Fintype.sum_option, Fintype.sum_option, AddCircle.coe_add, AddCircle.coe_add]
    simp only [Option.elim]
    rw [hg, AddCircle.coe_add]
    abel
  exact congrArg Neg.neg ((congrArg χ e).trans (by rw [map_add, hχ, zero_add]))

/-- **Wound families join on either side.** -/
theorem IsGuarded.exists_forall_sidePairing {d : ℕ} {F : κ → CutFamily X (Fin d)}
    (h : IsGuarded F w (sidePairing χ F T) P (T ∪ T') Z) (hZ : Z.Finite) (hw : w ∈ Z)
    (hχ : ∀ g : C(X, ℝ), χ (realClass g) = 0) (F₀ : CutFamily X (Fin d)) {V V' : Set (Option κ)}
    (hV : ∀ a, some a ∈ V ↔ a ∈ T) (hV' : ∀ a, some a ∈ V' ↔ a ∈ T') :
    ∃ C : ℕ, ∀ (F₁ : CutFamily X (Fin d)) (U Q : Set X) (n : ℕ), C < n → Follows F₀ F₁ Z →
      (∀ a, Disjoint U (F a).union) → HasWindingPaths F₁ w U Q n →
        IsGuarded (joinCuts F F₁) w (sidePairing χ (joinCuts F F₁) V) P (V ∪ V') (Z ∪ Q) := by
  classical
  obtain ⟨C, hC⟩ := h.exists_forall_joinCuts hZ hw F₀ (p' := sidePairing χ (joinCuts F F₀) V)
    fun N hN => by
      have e : cutClass (joinCuts F F₀) (V.indicator N) = cutClass F (T.indicator (N ∘ some)) := by
        ext x
        rw [cutClass_apply, cutClass_apply, Fintype.sum_option]
        have h0 : V.indicator N none = 0 := by
          rw [indicator_apply, hN, ite_self]
        simp only [Option.elim, h0, CutFamily.combo_zero, Pi.zero_apply, zero_add, indicator_apply,
          hV, comp_apply]
      exact congrArg (-χ ·) e
  refine ⟨C, fun F₁ U Q n hn hF hU hpath => ?_⟩
  rw [sidePairing_joinCuts hχ hF]
  refine (hC F₁ U Q n hn hF hU hpath).mono (fun o ho => ?_) subset_rfl
  cases o with
  | none => exact mem_insert _ _
  | some a => exact mem_insert_of_mem _ ⟨a, ho.imp (hV a).1 (hV' a).1, rfl⟩

end FurtherProofs.FloerNaturality
