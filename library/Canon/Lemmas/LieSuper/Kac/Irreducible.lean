/-
The roots of a simple Lie superalgebra do not split into two orthogonal parts.
-/
import Canon.Lemmas.LieSuper.Kac.WeightPairing

/-!
# Irreducibility of the roots of a simple Lie superalgebra

Let `H` be a Cartan subspace of a finite-dimensional simple Lie superalgebra `g` metrized by a
form `B`, in which no element other than zero has adjoint action zero.  The roots are the
non-zero linear forms on `H` with a non-zero weight space; they are paired by
`LieSuperalgebraB.weightForm`.  This file shows that the roots are not the union of two
non-empty parts orthogonal to each other.

Indeed the roots span the dual of `H`, so a sum of a root of one part and a root of the other is
never a root, and the weight spaces of the roots of one part, with their coweights, span an
ideal.

## Main results

* `LieSuperalgebraB.IsCartanSubspace.eq_zero_of_forall_root_weightForm_eq_zero`: a linear form
  orthogonal to all the roots is zero.
* `LieSuperalgebraB.IsCartanSubspace.mem_of_orthogonal`: a set of linear forms that contains a
  root, and whose roots are orthogonal to the roots outside it, contains every root.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {H : Submodule K L}

/-- The opposite of a weight of a Cartan subspace is a weight. -/
theorem IsCartanSubspace.weightSpace_neg_ne_bot (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    {a : Module.Dual K H} (ha : g.weightSpace H a ≠ ⊥) : g.weightSpace H (-a) ≠ ⊥ := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp ha
  obtain ⟨w, hw, hvw⟩ := hH.exists_form_ne_zero h hv hv0
  refine (Submodule.ne_bot_iff _).mpr ⟨w, hw, ?_⟩
  rintro rfl
  exact hvw (map_zero _)

variable [FiniteDimensional K L]

/-- If no non-zero element of a finite-dimensional metrized Lie superalgebra has zero adjoint
action, a linear form on a Cartan subspace that is orthogonal to all the roots is zero. -/
theorem IsCartanSubspace.eq_zero_of_forall_root_weightForm_eq_zero (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (hz : ∀ x : L, g.bracket x = 0 → x = 0) {b : Module.Dual K H}
    (hb : ∀ c : Module.Dual K H, c ≠ 0 → g.weightSpace H c ≠ ⊥ → weightForm B H b c = 0) :
    b = 0 :=
  (hH.coweight_eq_zero_iff h).mp (hH.eq_zero_of_forall_weight_eq_zero hz fun c hc => by
    by_cases hc0 : c = 0
    · rw [hc0, LinearMap.zero_apply]
    · exact hb c hc0 hc)

/-- The pairing of linear forms on a Cartan subspace is additive in the first form. -/
theorem IsCartanSubspace.weightForm_add_left (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (a b d : Module.Dual K H) :
    weightForm B H (a + b) d = weightForm B H a d + weightForm B H b d := by
  rw [weightForm, hH.coweight_add h, map_add, weightForm, weightForm]

/-- **The roots of a simple Lie superalgebra do not split.** Let `H` be a Cartan subspace of a
finite-dimensional simple Lie superalgebra metrized by `B`, in which no element other than zero
has adjoint action zero, and `S` a set of linear forms on `H` such that every root in `S` is
orthogonal to every root outside `S`.  If `S` contains a root, it contains all the roots. -/
theorem IsCartanSubspace.mem_of_orthogonal (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hs : g.IsSimple) (hz : ∀ x : L, g.bracket x = 0 → x = 0) (S : Set (Module.Dual K H))
    (hS : ∀ a ∈ S, a ≠ 0 → g.weightSpace H a ≠ ⊥ → ∀ b ∉ S, b ≠ 0 → g.weightSpace H b ≠ ⊥ →
      weightForm B H a b = 0)
    {a : Module.Dual K H} (haS : a ∈ S) (ha : a ≠ 0) (ha' : g.weightSpace H a ≠ ⊥)
    {b : Module.Dual K H} (hb : b ≠ 0) (hb' : g.weightSpace H b ≠ ⊥) : b ∈ S := by
  -- the roots in `S`
  set R : Set (Module.Dual K H) := {a | a ∈ S ∧ a ≠ 0 ∧ g.weightSpace H a ≠ ⊥}
  -- a root in `S` and a root outside are orthogonal, in both orders
  have hST : ∀ a ∈ R, ∀ b ∉ S, b ≠ 0 → g.weightSpace H b ≠ ⊥ →
      weightForm B H a b = 0 ∧ weightForm B H b a = 0 := by
    intro a haR b hbS hb hb'
    have h1 := hS a haR.1 haR.2.1 haR.2.2 b hbS hb hb'
    exact ⟨h1, (hH.weightForm_comm h b a).trans h1⟩
  -- the opposite of a root in `S` is in `S`
  have hneg : ∀ a ∈ R, -a ∈ S := by
    intro a haR
    by_contra hna
    have hna0 : -a ≠ 0 := neg_ne_zero.mpr haR.2.1
    have hna' := hH.weightSpace_neg_ne_bot h haR.2.2
    refine haR.2.1 (hH.eq_zero_of_forall_root_weightForm_eq_zero h hz fun c hc hc' => ?_)
    by_cases hcS : c ∈ S
    · have h1 := (hST c ⟨hcS, hc, hc'⟩ (-a) hna hna0 hna').2
      rw [weightForm, hH.coweight_neg h, map_neg, neg_eq_zero] at h1
      exact h1
    · exact (hST a haR c hcS hc hc').1
  -- a root in `S` plus a root outside `S` is neither zero nor a root
  have hsum : ∀ a ∈ R, ∀ b ∉ S, b ≠ 0 → g.weightSpace H b ≠ ⊥ →
      a + b ≠ 0 ∧ g.weightSpace H (a + b) = ⊥ := by
    intro a haR b hbS hb hb'
    have h0 : a + b ≠ 0 := by
      intro h0
      rw [eq_neg_of_add_eq_zero_right h0] at hbS
      exact hbS (hneg a haR)
    refine ⟨h0, ?_⟩
    by_contra hc'
    by_cases hcS : a + b ∈ S
    · refine hb (hH.eq_zero_of_forall_root_weightForm_eq_zero h hz fun d hd hd' => ?_)
      by_cases hdS : d ∈ S
      · exact (hST d ⟨hdS, hd, hd'⟩ b hbS hb hb').2
      · have h1 := (hST (a + b) ⟨hcS, h0, hc'⟩ d hdS hd hd').1
        rw [hH.weightForm_add_left h, (hST a haR d hdS hd hd').1, zero_add] at h1
        exact h1
    · refine haR.2.1 (hH.eq_zero_of_forall_root_weightForm_eq_zero h hz fun d hd hd' => ?_)
      by_cases hdS : d ∈ S
      · have h1 := (hST d ⟨hdS, hd, hd'⟩ (a + b) hcS h0 hc').2
        rw [hH.weightForm_add_left h, (hST d ⟨hdS, hd, hd'⟩ b hbS hb hb').2, add_zero] at h1
        exact h1
      · exact (hST a haR d hdS hd hd').1
  -- the sum of two roots in `S`, if it is a root, is in `S`
  have hadd : ∀ a ∈ R, ∀ d ∈ R, a + d ≠ 0 → g.weightSpace H (a + d) ≠ ⊥ → a + d ∈ S := by
    intro a haR d hdR h0 hc'
    by_contra hcS
    refine h0 (hH.eq_zero_of_forall_root_weightForm_eq_zero h hz fun e he he' => ?_)
    by_cases heS : e ∈ S
    · exact (hST e ⟨heS, he, he'⟩ (a + d) hcS h0 hc').2
    · rw [hH.weightForm_add_left h, (hST a haR e heS he he').1, (hST d hdR e heS he he').1,
        add_zero]
  -- the ideal: the coweights of the roots in `S` and their weight spaces
  set T : Submodule K L := Submodule.span K ((fun a => (coweight B H a : L)) '' R)
  set M : Submodule K L := T ⊔ ⨆ a : R, g.weightSpace H (a : Module.Dual K H)
  have hTM : T ≤ M := le_sup_left
  have hRM : ∀ a ∈ R, g.weightSpace H a ≤ M := fun a haR =>
    le_sup_of_le_right (le_iSup (fun a : R => g.weightSpace H (a : Module.Dual K H)) ⟨a, haR⟩)
  have key : ∀ (α : Module.Dual K H) (x : L), x ∈ g.weightSpace H α → ∀ y ∈ M,
      g.bracket x y ∈ M := by
    intro α x hx y hy
    by_cases hx0 : x = 0
    · rw [hx0, map_zero, LinearMap.zero_apply]
      exact M.zero_mem
    have hα' : g.weightSpace H α ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨x, hx, hx0⟩
    obtain ⟨t, ht, u, hu, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    refine M.add_mem ?_ ?_
    · -- brackets with the coweights
      refine Submodule.span_induction (p := fun t _ => g.bracket x t ∈ M) ?_ ?_ ?_ ?_ ht
      · rintro _ ⟨a, haR, rfl⟩
        have h1 : g.bracket x (coweight B H a : L) = -(weightForm B H a α • x) := by
          rw [← neg_eq_iff_eq_neg.mpr
            (g.bracket_eq_neg_of_mem_part_zero (hH.le_part_zero (coweight B H a).2) x),
            hx (coweight B H a), weightForm]
        rw [h1]
        by_cases h2 : weightForm B H a α = 0
        · rw [h2, zero_smul, neg_zero]
          exact M.zero_mem
        · have hα0 : α ≠ 0 := by
            rintro rfl
            exact h2 (LinearMap.zero_apply _)
          have hαS : α ∈ S := by
            by_contra hαS
            exact h2 (hST a haR α hαS hα0 hα').1
          exact M.neg_mem (M.smul_mem _ (hRM α ⟨hαS, hα0, hα'⟩ hx))
      · rw [map_zero]
        exact M.zero_mem
      · intro t t' _ _ ht ht'
        rw [map_add]
        exact M.add_mem ht ht'
      · intro c t _ ht
        rw [map_smul]
        exact M.smul_mem c ht
    · -- brackets with the weight vectors
      refine Submodule.iSup_induction _ (motive := fun u => g.bracket x u ∈ M) hu ?_ ?_ ?_
      · rintro ⟨a, haR⟩ u hu
        replace hu : u ∈ g.weightSpace H a := hu
        have hxu := g.bracket_mem_weightSpace hH.le_part_zero hx hu
        by_cases hα0 : α = 0
        · rw [hα0, zero_add] at hxu
          exact hRM a haR hxu
        by_cases hαS : α ∈ S
        · by_cases h0 : α + a = 0
          · have ha : a = -α := eq_neg_of_add_eq_zero_right h0
            rw [ha] at hu
            rw [hH.bracket_eq_form_smul_coweight h hx hu]
            exact M.smul_mem _ (hTM (Submodule.subset_span ⟨α, ⟨hαS, hα0, hα'⟩, rfl⟩))
          · by_cases hc' : g.weightSpace H (α + a) = ⊥
            · rw [hc', Submodule.mem_bot] at hxu
              rw [hxu]
              exact M.zero_mem
            · exact hRM _ ⟨hadd α ⟨hαS, hα0, hα'⟩ a haR h0 hc', h0, hc'⟩ hxu
        · rw [add_comm, (hsum a haR α hαS hα0 hα').2, Submodule.mem_bot] at hxu
          rw [hxu]
          exact M.zero_mem
      · rw [map_zero]
        exact M.zero_mem
      · intro u u' hu hu'
        rw [map_add]
        exact M.add_mem hu hu'
  have hideal : g.IsIdeal M := by
    refine ⟨sup_le (Submodule.span_le.mpr ?_) (iSup_le fun a => ?_), fun x y hy => ?_⟩
    · rintro _ ⟨a, haR, rfl⟩
      exact Submodule.mem_sup_left ⟨hTM (Submodule.subset_span ⟨a, haR, rfl⟩),
        hH.le_part_zero (coweight B H a).2⟩
    · exact (weightSpace_le_inf_part_sup_inf_part hH.le_part_zero (a : Module.Dual K H)).trans
        (sup_le_sup (inf_le_inf_right _ (hRM a a.2)) (inf_le_inf_right _ (hRM a a.2)))
    · have hx : x ∈ ⨆ α : Module.Dual K H, g.weightSpace H α := by
        rw [hH.iSup_weightSpace]
        exact Submodule.mem_top
      refine Submodule.iSup_induction _ (motive := fun x => g.bracket x y ∈ M) hx
        (fun α x hx => key α x hx y hy) ?_ fun x x' hx hx' => ?_
      · rw [map_zero, LinearMap.zero_apply]
        exact M.zero_mem
      · rw [map_add, LinearMap.add_apply]
        exact M.add_mem hx hx'
  -- the ideal is everything
  have hMtop : M = ⊤ := by
    refine (hs.2 M hideal).resolve_left fun hbot => ha' ?_
    rw [eq_bot_iff, ← hbot]
    exact hRM a ⟨haS, ha, ha'⟩
  -- so every weight space other than those of `S` and of zero vanishes
  by_contra hbS
  refine hb' (eq_bot_iff.mpr ?_)
  have hle : g.weightSpace H b ≤ ⨆ (c : Module.Dual K H) (_ : c ≠ b), g.weightSpace H c := by
    have h1 : g.weightSpace H b ≤ M := by
      rw [hMtop]
      exact le_top
    refine h1.trans (sup_le ?_ (iSup_le fun a => ?_))
    · refine le_trans (Submodule.span_le.mpr ?_) (le_iSup₂_of_le 0 hb.symm le_rfl)
      rintro _ ⟨a, -, rfl⟩
      rw [SetLike.mem_coe, hH.weightSpace_zero]
      exact (coweight B H a).2
    · exact le_iSup₂_of_le (a : Module.Dual K H) (fun hab => hbS (hab ▸ a.2.1)) le_rfl
  exact (le_inf le_rfl hle).trans (iSupIndep_weightSpace g H b).le_bot

end LieSuperalgebraB
