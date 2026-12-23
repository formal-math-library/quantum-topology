import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Structure.SkewPrimitive

/-!
# Powers of root vectors in the span of central group-like elements

Let `Y r` be elements of a bialgebra with a skew family, graded by the group, whose comultiplication
is skew primitive up to tensors of products of the `Y s` of smaller height.  If they have trivial
self-braiding and braid symmetrically with the family, then each lies in the span of the group-like
elements that every character of the family kills, and vanishes unless its character is trivial.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.centralPart`: these elements of the group.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.power_mem_groupSpan`: the induction.
* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.commute_lift_of_mem_centralPart`: centrality.
-/

noncomputable section

open TensorProduct

namespace GarsideBaxter.FiniteGeneration.Pointed.SkewFamily

variable {k A Γ ι : Type*} [Field k] [Ring A] [Bialgebra k A] [CommGroup Γ]
  (F : SkewFamily k A Γ ι)

/-- The elements of the group that all characters of the family kill. -/
def centralPart : Subgroup Γ := ⨅ j, (F.χ j).ker

/-- The central part is where all characters of the family are trivial. -/
theorem mem_centralPart_iff {a : Γ} : a ∈ F.centralPart ↔ ∀ j, F.χ j a = 1 := by
  simp [centralPart, Subgroup.mem_iInf]

/-- The span of a submonoid of the group is closed under products. -/
theorem groupSpan_mul_mem {S : Submonoid Γ} {y z : A} (hy : y ∈ F.groupSpan (S : Set Γ))
    (hz : z ∈ F.groupSpan (S : Set Γ)) : y * z ∈ F.groupSpan (S : Set Γ) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, hb, rfl⟩ := hz
      rw [← map_mul]
      exact F.group_mem_groupSpan (S.mul_mem ha hb)
    | zero => simp
    | add z z' _ _ h h' => rw [mul_add]; exact add_mem h h'
    | smul r z _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
  | zero => simp
  | add y y' _ _ h h' => rw [add_mul]; exact add_mem h h'
  | smul r y _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h

/-- A product of a list of elements in the span of a submonoid stays in it. -/
theorem list_prod_mem_groupSpan {S : Submonoid Γ} {σ : Type*} {Y : σ → A} {L : List σ}
    (h : ∀ s ∈ L, Y s ∈ F.groupSpan (S : Set Γ)) : (L.map Y).prod ∈ F.groupSpan (S : Set Γ) := by
  induction L with
  | nil =>
    rw [List.map_nil, List.prod_nil, ← map_one F.group]
    exact F.group_mem_groupSpan S.one_mem
  | cons s L ih =>
    rw [List.map_cons, List.prod_cons]
    exact F.groupSpan_mul_mem (h s List.mem_cons_self)
      (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

/-- A tensor of two elements in the span of the group is a combination of tensors of its
elements. -/
theorem tmul_mem_span_group {S S' : Set Γ} {y z : A} (hy : y ∈ F.groupSpan S)
    (hz : z ∈ F.groupSpan S') : y ⊗ₜ[k] z ∈
      Submodule.span k {t | ∃ a ∈ S, ∃ b ∈ S', t = F.group a ⊗ₜ[k] F.group b} := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, hb, rfl⟩ := hz
      exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
    | zero => simp
    | add z z' _ _ h h' => rw [tmul_add]; exact add_mem h h'
    | smul r z _ h => rw [tmul_smul]; exact Submodule.smul_mem _ r h
  | zero => simp
  | add y y' _ _ h h' => rw [add_tmul]; exact add_mem h h'
  | smul r y _ h => rw [← smul_tmul']; exact Submodule.smul_mem _ r h

variable [Fintype Γ] [DecidableEq ι] [Fintype ι] [CharZero k] [Module.Finite k A]

omit [DecidableEq ι] [Fintype ι] in
/-- **The powers of the root vectors.**  They lie in the span of the central part of the group,
and vanish unless their character is trivial. -/
theorem power_mem_groupSpan {σ : Type*} (Y : σ → A) (G : σ → Γ) (χ' : σ → Γ →* kˣ)
    (ht : σ → ℕ) (hchar : ∀ r a, F.group a * Y r = (χ' r a : k) • (Y r * F.group a))
    (hself : ∀ r, χ' r (G r) = 1) (hsym : ∀ r j, F.χ j (G r) * χ' r (F.g j) = 1)
    (hΔ : ∀ r, Coalgebra.comul (Y r) - Y r ⊗ₜ[k] 1 - F.group (G r) ⊗ₜ Y r ∈
      Submodule.span k {z | ∃ L L' : List σ, (∀ s ∈ L ++ L', ht s < ht r) ∧
        z = (F.group (L'.map G).prod * (L.map Y).prod) ⊗ₜ[k] (L'.map Y).prod})
    (r : σ) : Y r ∈ F.groupSpan F.centralPart ∧ (χ' r ≠ 1 → Y r = 0) := by
  induction hn : ht r using Nat.strong_induction_on generalizing r with
  | _ n ih =>
  have hG : ∀ s, χ' s = 1 → G s ∈ F.centralPart := fun s hs => F.mem_centralPart_iff.2 fun j => by
    simpa [hs] using hsym s j
  refine F.mem_groupSpan_of_skew ?_ (hchar r) (hself r) (hG r)
  refine (Submodule.span_le.2 ?_) (hΔ r)
  rintro z ⟨L, L', hlt, rfl⟩
  have hY : ∀ s ∈ L ++ L', Y s ∈ F.groupSpan F.centralPart ∧ (χ' s ≠ 1 → Y s = 0) :=
    fun s hs => ih (ht s) (hn ▸ hlt s hs) s rfl
  by_cases htriv : ∀ s ∈ L', χ' s = 1
  · refine F.tmul_mem_span_group (S := (F.centralPart : Set Γ)) (S' := (F.centralPart : Set Γ))
      (F.groupSpan_mul_mem (S := F.centralPart.toSubmonoid) (F.group_mem_groupSpan ?_) ?_) ?_
    · refine Subgroup.list_prod_mem _ fun x hx => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      exact hG s (htriv s hs)
    · exact F.list_prod_mem_groupSpan fun s hs => (hY s (List.mem_append_left _ hs)).1
    · exact F.list_prod_mem_groupSpan (S := F.centralPart.toSubmonoid)
        fun s hs => (hY s (List.mem_append_right _ hs)).1
  · simp only [not_forall] at htriv
    obtain ⟨s, hs, hne⟩ := htriv
    have h0 : (L'.map Y).prod = 0 := List.prod_eq_zero
      (List.mem_map.2 ⟨s, hs, (hY s (List.mem_append_right _ hs)).2 hne⟩)
    rw [h0, tmul_zero]
    exact zero_mem _

omit [Fintype Γ] [DecidableEq ι] [Fintype ι] [CharZero k] [Module.Finite k A] in
/-- The span of the central part commutes with the family and the group. -/
theorem commute_lift_of_mem_centralPart {y : A} (hy : y ∈ F.groupSpan F.centralPart)
    (u : FreeAlgebra k ι) (a : Γ) : Commute y (F.lift u * F.group a) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hb, rfl⟩ := hy
    refine Commute.mul_right ?_ ((Commute.all b a).map F.group)
    have hs : scaleHom (fun j => (F.χ j b : k)) u = u := by
      rw [show (fun j => (F.χ j b : k)) = fun _ => 1 from funext fun j => by
        rw [F.mem_centralPart_iff.1 hb j, Units.val_one]]
      induction u using FreeAlgebra.induction with
      | grade0 r => rw [AlgHom.commutes]
      | grade1 j => rw [scaleHom_ι, one_smul]
      | mul u v hu hv => rw [map_mul, hu, hv]
      | add u v hu hv => rw [map_add, hu, hv]
    rw [Commute, SemiconjBy, F.group_mul_lift, hs]
  | zero => exact Commute.zero_left _
  | add y y' _ _ h h' => exact h.add_left h'
  | smul r y _ h => exact h.smul_left r

end GarsideBaxter.FiniteGeneration.Pointed.SkewFamily
