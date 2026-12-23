import Canon.Lemmas.LatticeConjectures.LevinWen.General.Locality
import Canon.Lemmas.LatticeConjectures.LevinWen.General.NetProduct
import Canon.Lemmas.LatticeConjectures.LevinWen.General.Vacuum

/-!
# Strings commute with operators at the vertices they miss

Let `I` be a set of vertices all whose darts are glued, and let a string operator carry the
vacuum at all corners at `I`. It commutes with every operator on the registers in `I` that is
cut off to the families of states that agree on the glued edges: between such families the string
operator does not see the registers in `I` beyond the labels on the edges that leave `I`, and
these labels are those outside.

## Main results

* `LatticeConjectures.LevinWenNet.commute_loopNet_mul_mul_loopNet_net`
-/

-- the sums over bonds need a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F} {dir : E → D}

/-- The states at the two ends of each edge in `gl` agree. -/
def AgreesOn (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) (dir : E → D) (gl : Finset D)
    (y : V → State T) : Prop :=
  ∀ d ∈ gl, stateLabel Γ dir (y (Γ.vert (Γ.flip d))) (Γ.flip d) =
    stateLabel Γ dir (y (Γ.vert d)) d

variable (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent) {W : Finset V} {gl : Finset D}
  (hR : IsRegion Γ W gl)
include hb hΓ

include hR in
/-- A non-zero entry of strings joins families that agree on the glued edges. -/
theorem agreesOn_of_net_ne_zero {σ : D → M} {β : D → Bond T} {y' y : V → State T}
    (h : net T Γ dir W gl σ β y' y ≠ 0) :
    AgreesOn T Γ dir gl y' ∧ AgreesOn T Γ dir gl y := by
  simp only [net, Matrix.of_apply] at h
  obtain ⟨-, h⟩ := ite_ne_right_iff.1 h
  obtain ⟨g, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨⟨hg, -⟩, h⟩ := ite_ne_right_iff.1 h
  constructor <;> intro d hd
  all_goals
    obtain ⟨-, -, a₁, -, a₂⟩ := bondFits_of_term_ne_zero hb hΓ h (hR.vert_mem d hd)
    obtain ⟨-, -, b₁, -, b₂⟩ :=
      bondFits_of_term_ne_zero hb hΓ h (hR.vert_mem _ (hR.flip_mem d hd))
    rw [hg d hd] at b₁ b₂
  exacts [b₂.symm.trans a₂, b₁.symm.trans a₁]

variable {I : Finset V} {σ : D → M} (hσ : ∀ d, Γ.vert d ∈ I → σ d = T.one)
include hσ

omit [Fintype V] in
/-- In a non-zero term the bonds at `I` are unit bonds, and the states at `I` are kept. -/
theorem vacuum_of_term_ne_zero (hIW : I ⊆ W) {g : D → Bond T} {y' y : V → State T}
    (h : ∏ r ∈ Finset.univ.filter (fun r => Γ.IsRoot dir r ∧ Γ.vert r ∈ W),
      rootMatrix T Γ dir σ g r (y' (Γ.vert r)) (y (Γ.vert r)) ≠ 0) :
    (∀ d, Γ.vert d ∈ I → g d = unitBond T (stateLabel Γ dir (y (Γ.vert d)) d)) ∧
      ∀ v ∈ I, y' v = y v := by
  have h' : ∏ r ∈ Finset.univ.filter (fun r => Γ.IsRoot dir r ∧ Γ.vert r ∈ I),
      rootMatrix T Γ dir (fun _ => T.one) g r (y' (Γ.vert r)) (y (Γ.vert r)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun r hr => ?_
    obtain ⟨-, hr, hv⟩ := Finset.mem_filter.1 hr
    rw [← rootMatrix_congr (σ := σ) (g := g) (fun d hd => hσ d (hd ▸ hv)) fun _ _ => rfl]
    exact Finset.prod_ne_zero_iff.1 h r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr, hIW hv⟩)
  have hg := fun d (hd : Γ.vert d ∈ I) => eq_unitBond_of_term_ne_zero hb hΓ h' hd
  refine ⟨hg, fun v hv => ?_⟩
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := hb.existsUnique_isRoot hΓ v
  subst hrv
  have hr' := Finset.prod_ne_zero_iff.1 h' r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr, hv⟩)
  rw [rootMatrix_unitBond hb hΓ hr (fun _ _ => rfl)
    fun d hd => by rw [hg d (hd ▸ hv), hd]] at hr'
  exact (ite_ne_right_iff.1 hr').1

/-- The entry of strings between families that agree on `I` depends on the registers in `I` only
through the labels on the edges that leave `I`. -/
theorem net_apply_eq_of_agree (hIW : I ⊆ W) (hI : ∀ d, Γ.vert d ∈ I → d ∈ gl) (β : D → Bond T)
    {a b a' b' : V → State T} (hab : ∀ v ∈ I, a v = b v) (hab' : ∀ v ∈ I, a' v = b' v)
    (ha : ∀ v ∉ I, a' v = a v) (hb' : ∀ v ∉ I, b' v = b v) (hbA : AgreesOn T Γ dir gl b)
    (hb'A : AgreesOn T Γ dir gl b')
    (hedge : ∀ d, Γ.vert d ∈ I → Γ.vert (Γ.flip d) ∉ I →
      stateLabel Γ dir (b' (Γ.vert d)) d = stateLabel Γ dir (b (Γ.vert d)) d) :
    net T Γ dir W gl σ β a' b' = net T Γ dir W gl σ β a b := by
  classical
  -- the bonds at `I` are those of the labels of the states there
  have key : ∀ (a b a' b' : V → State T), (∀ v ∈ I, a' v = b' v) → (∀ v ∉ I, a' v = a v) →
      (∀ v ∉ I, b' v = b v) → AgreesOn T Γ dir gl b' →
      (∀ d, Γ.vert d ∈ I → Γ.vert (Γ.flip d) ∉ I →
        stateLabel Γ dir (b' (Γ.vert d)) d = stateLabel Γ dir (b (Γ.vert d)) d) →
      ∀ g : D → Bond T, (∀ d ∈ gl, g (Γ.flip d) = g d) → (∀ d, d ∉ gl → g d = β d) →
      ∏ r ∈ Finset.univ.filter (fun r => Γ.IsRoot dir r ∧ Γ.vert r ∈ W),
        rootMatrix T Γ dir σ g r (a (Γ.vert r)) (b (Γ.vert r)) ≠ 0 →
      let g' : D → Bond T := fun d =>
        if Γ.vert d ∈ I then unitBond T (stateLabel Γ dir (b' (Γ.vert d)) d) else g d
      (∀ d ∈ gl, g' (Γ.flip d) = g' d) ∧ (∀ d, d ∉ gl → g' d = β d) ∧
        ∏ r ∈ Finset.univ.filter (fun r => Γ.IsRoot dir r ∧ Γ.vert r ∈ W),
            rootMatrix T Γ dir σ g' r (a' (Γ.vert r)) (b' (Γ.vert r)) =
          ∏ r ∈ Finset.univ.filter (fun r => Γ.IsRoot dir r ∧ Γ.vert r ∈ W),
            rootMatrix T Γ dir σ g r (a (Γ.vert r)) (b (Γ.vert r)) := by
    intro a b a' b' hab' ha hb' hb'A hedge g hg hgβ hne g'
    obtain ⟨hgI, hy⟩ := vacuum_of_term_ne_zero hb hΓ hσ hIW hne
    refine ⟨fun d hd => ?_, fun d hd => ?_, Finset.prod_congr rfl fun r hr => ?_⟩
    · by_cases h₁ : Γ.vert d ∈ I <;> by_cases h₂ : Γ.vert (Γ.flip d) ∈ I
      · simp only [g', if_pos h₁, if_pos h₂, hb'A d hd]
      · simp only [g', if_pos h₁, if_neg h₂, hg d hd, hgI d h₁, hedge d h₁ h₂]
      · simp only [g', if_neg h₁, if_pos h₂]
        rw [hedge _ h₂ (by rwa [Γ.flip_flip]), ← hgI _ h₂, hg d hd]
      · simp only [g', if_neg h₁, if_neg h₂, hg d hd]
    · simp only [g', if_neg fun h => hd (hI d h), hgβ d hd]
    · obtain ⟨-, hr, -⟩ := Finset.mem_filter.1 hr
      by_cases hv : Γ.vert r ∈ I
      · rw [rootMatrix_unitBond hb hΓ hr (fun d hd => hσ d (hd ▸ hv))
            fun d hd => by simp only [g', if_pos (hd ▸ hv), hd],
          if_pos (hab' _ hv),
          rootMatrix_unitBond hb hΓ hr (fun d hd => hσ d (hd ▸ hv))
            fun d hd => by rw [hgI d (hd ▸ hv), hd],
          if_pos (hy _ hv)]
      · rw [ha _ hv, hb' _ hv, rootMatrix_congr (σ' := σ) (g' := g) (fun _ _ => rfl)
          fun d hd => by simp only [g', if_neg (hd ▸ hv)]]
  have hagree : (∀ v, v ∉ W → a' v = b' v) ↔ ∀ v, v ∉ W → a v = b v :=
    forall₂_congr fun v hv => by rw [ha v fun h => hv (hIW h), hb' v fun h => hv (hIW h)]
  have hedge' : ∀ d, Γ.vert d ∈ I → Γ.vert (Γ.flip d) ∉ I →
      stateLabel Γ dir (b (Γ.vert d)) d = stateLabel Γ dir (b' (Γ.vert d)) d :=
    fun d h₁ h₂ => (hedge d h₁ h₂).symm
  simp only [net, Matrix.of_apply]
  refine if_congr hagree ?_ rfl
  refine Finset.sum_bij_ne_zero
    (fun g _ _ => fun d =>
      if Γ.vert d ∈ I then unitBond T (stateLabel Γ dir (b (Γ.vert d)) d) else g d)
    (fun _ _ _ => Finset.mem_univ _) (fun g _ hg g₁ _ hg₁ e => ?_) (fun g _ hg => ?_)
    (fun g _ hg => ?_)
  · obtain ⟨-, hg⟩ := ite_ne_right_iff.1 hg
    obtain ⟨-, hg₁⟩ := ite_ne_right_iff.1 hg₁
    funext d
    by_cases h : Γ.vert d ∈ I
    · rw [(vacuum_of_term_ne_zero hb hΓ hσ hIW hg).1 d h,
        (vacuum_of_term_ne_zero hb hΓ hσ hIW hg₁).1 d h]
    · simpa [h] using congrFun e d
  · obtain ⟨⟨hg₁, hg₂⟩, hg⟩ := ite_ne_right_iff.1 hg
    obtain ⟨k₁, k₂, k₃⟩ := key a b a' b' hab' ha hb' hb'A hedge g hg₁ hg₂ hg
    refine ⟨fun d =>
        if Γ.vert d ∈ I then unitBond T (stateLabel Γ dir (b' (Γ.vert d)) d) else g d,
      Finset.mem_univ _, ?_, funext fun d => ?_⟩
    · rw [if_pos ⟨k₁, k₂⟩, k₃]
      exact hg
    · by_cases h : Γ.vert d ∈ I
      · simp [h, (vacuum_of_term_ne_zero hb hΓ hσ hIW hg).1 d h]
      · simp [h]
  · obtain ⟨⟨hg₁, hg₂⟩, hg⟩ := ite_ne_right_iff.1 hg
    obtain ⟨k₁, k₂, k₃⟩ := key a' b' a b hab (fun v hv => (ha v hv).symm)
      (fun v hv => (hb' v hv).symm) hbA hedge' g hg₁ hg₂ hg
    rw [if_pos ⟨hg₁, hg₂⟩, if_pos ⟨k₁, k₂⟩, k₃]

omit hσ in
include hR in
/-- An entry of an operator cut off to the families that agree on the glued edges. -/
theorem loopNet_mul_mul_loopNet_apply (A : Matrix (V → State T) (V → State T) ℂ)
    (y' y : V → State T) [Decidable (AgreesOn T Γ dir gl y' ∧ AgreesOn T Γ dir gl y)] :
    (loopNet T Γ dir W gl (fun _ => T.one) * A * loopNet T Γ dir W gl (fun _ => T.one)) y' y =
      if AgreesOn T Γ dir gl y' ∧ AgreesOn T Γ dir gl y then A y' y else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y, Matrix.mul_apply, Finset.sum_eq_single y',
    loopNet_vacuum_apply hb hΓ hR, loopNet_vacuum_apply hb hΓ hR]
  · unfold AgreesOn at *
    split_ifs <;> first | (exfalso; tauto) | simp
  · exact fun x _ hx => by rw [loopNet_vacuum_apply hb hΓ hR, if_neg fun e => hx e.1.symm, zero_mul]
  · simp
  · exact fun x _ hx => by rw [loopNet_vacuum_apply hb hΓ hR, if_neg fun e => hx e.1, mul_zero]
  · simp

include hR in
/-- **Strings that miss `I` commute with operators on `I`** cut off to the families of states that
agree on the glued edges. -/
theorem commute_loopNet_mul_mul_loopNet_net (hIW : I ⊆ W) (hI : ∀ d, Γ.vert d ∈ I → d ∈ gl)
    {A : Matrix (V → State T) (V → State T) ℂ} (hA : IsLocalOn I A) (β : D → Bond T) :
    Commute (loopNet T Γ dir W gl (fun _ => T.one) * A * loopNet T Γ dir W gl (fun _ => T.one))
      (net T Γ dir W gl σ β) := by
  classical
  refine Matrix.ext fun y' y => ?_
  set S := net T Γ dir W gl σ β with hSdef
  have hkeep : ∀ z' z, S z' z ≠ 0 → ∀ v ∈ I, z' v = z v := by
    intro z' z hz
    simp only [hSdef, net, Matrix.of_apply] at hz
    obtain ⟨-, hz⟩ := ite_ne_right_iff.1 hz
    obtain ⟨g, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact (vacuum_of_term_ne_zero hb hΓ hσ hIW (ite_ne_right_iff.1 hz).2).2
  obtain ⟨z₁, hz₁⟩ : ∃ z : V → State T, ∀ v, z v = if v ∈ I then y v else y' v := ⟨_, fun _ => rfl⟩
  obtain ⟨z₂, hz₂⟩ : ∃ z : V → State T, ∀ v, z v = if v ∈ I then y' v else y v := ⟨_, fun _ => rfl⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single z₁, Finset.sum_eq_single z₂,
    loopNet_mul_mul_loopNet_apply hb hΓ hR, loopNet_mul_mul_loopNet_apply hb hΓ hR]
  · have hloc : A y' z₁ = A z₂ y := hA.2 z₂ y y' z₁
      (fun v hv => ⟨by rw [hz₂, if_pos hv], by rw [hz₁, if_pos hv]⟩)
      (fun v hv => by rw [hz₂, if_neg hv]) (fun v hv => by rw [hz₁, if_neg hv])
    have hS : ∀ (_ : AgreesOn T Γ dir gl y) (_ : AgreesOn T Γ dir gl y'),
        AgreesOn T Γ dir gl z₁ ∨ AgreesOn T Γ dir gl z₂ →
        AgreesOn T Γ dir gl z₁ ∧ AgreesOn T Γ dir gl z₂ ∧ S z₁ y = S y' z₂ := by
      intro hy hy' hor
      have hedge : ∀ d, Γ.vert d ∈ I → Γ.vert (Γ.flip d) ∉ I →
          stateLabel Γ dir (y' (Γ.vert d)) d = stateLabel Γ dir (y (Γ.vert d)) d := by
        intro d h₁ h₂
        have e := hy d (hI d h₁)
        have e' := hy' d (hI d h₁)
        rcases hor with h | h
        · have := h d (hI d h₁)
          rw [hz₁, hz₁, if_neg h₂, if_pos h₁] at this
          exact e'.symm.trans this
        · have := h d (hI d h₁)
          rw [hz₂, hz₂, if_neg h₂, if_pos h₁] at this
          exact this.symm.trans e
      have hmix : ∀ (p q : V → State T), AgreesOn T Γ dir gl p → AgreesOn T Γ dir gl q →
          (∀ d, Γ.vert d ∈ I → Γ.vert (Γ.flip d) ∉ I →
            stateLabel Γ dir (p (Γ.vert d)) d = stateLabel Γ dir (q (Γ.vert d)) d) →
          AgreesOn T Γ dir gl fun v => if v ∈ I then p v else q v := by
        intro p q hp hq hpq d hd
        by_cases h₁ : Γ.vert d ∈ I <;> by_cases h₂ : Γ.vert (Γ.flip d) ∈ I
        · simp only [if_pos h₁, if_pos h₂]; exact hp d hd
        · simp only [if_pos h₁, if_neg h₂]; exact (hq d hd).trans (hpq d h₁ h₂).symm
        · simp only [if_neg h₁, if_pos h₂]
          rw [hpq _ h₂ (by rwa [Γ.flip_flip])]
          exact hq d hd
        · simp only [if_neg h₁, if_neg h₂]; exact hq d hd
      have g₁ : AgreesOn T Γ dir gl z₁ := by
        rw [funext hz₁]
        exact hmix y y' hy hy' fun d h₁ h₂ => (hedge d h₁ h₂).symm
      have g₂ : AgreesOn T Γ dir gl z₂ := by
        rw [funext hz₂]
        exact hmix y' y hy' hy hedge
      refine ⟨g₁, g₂, net_apply_eq_of_agree hb hΓ hσ hIW hI β (fun v hv => ?_) (fun v hv => ?_)
        (fun v hv => ?_) (fun v hv => ?_) g₂ hy fun d h₁ h₂ => ?_⟩
      · rw [hz₂, if_pos hv]
      · rw [hz₁, if_pos hv]
      · rw [hz₁, if_neg hv]
      · rw [hz₂, if_neg hv]
      · rw [hz₂, if_pos h₁, hedge d h₁ h₂]
    by_cases hy : AgreesOn T Γ dir gl y ∧ AgreesOn T Γ dir gl y'
    · by_cases hor : AgreesOn T Γ dir gl z₁ ∨ AgreesOn T Γ dir gl z₂
      · obtain ⟨g₁, g₂, e⟩ := hS hy.1 hy.2 hor
        rw [if_pos ⟨hy.2, g₁⟩, if_pos ⟨g₂, hy.1⟩, hloc, e, mul_comm]
      · push Not at hor
        rw [if_neg fun h => hor.1 h.2, if_neg fun h => hor.2 h.1, zero_mul, mul_zero]
    · have hS₁ : ¬AgreesOn T Γ dir gl y → S z₁ y = 0 := fun h =>
        by_contra fun hne => h (agreesOn_of_net_ne_zero hb hΓ hR hne).2
      have hS₂ : ¬AgreesOn T Γ dir gl y' → S y' z₂ = 0 := fun h =>
        by_contra fun hne => h (agreesOn_of_net_ne_zero hb hΓ hR hne).1
      rcases not_and_or.1 hy with h | h
      · rw [hS₁ h, mul_zero, if_neg fun e => h e.2, mul_zero]
      · rw [hS₂ h, zero_mul, if_neg fun e => h e.1, zero_mul]
  · intro z _ hz
    by_contra hne
    obtain ⟨hS, hX⟩ := mul_ne_zero_iff.1 hne
    rw [loopNet_mul_mul_loopNet_apply hb hΓ hR] at hX
    obtain ⟨-, hX⟩ := ite_ne_right_iff.1 hX
    refine hz (funext fun v => ?_)
    rw [hz₂]
    by_cases hv : v ∈ I
    · rw [if_pos hv, hkeep _ _ hS v hv]
    · rw [if_neg hv, hA.1 _ _ hX v hv]
  · simp
  · intro z _ hz
    by_contra hne
    obtain ⟨hX, hS⟩ := mul_ne_zero_iff.1 hne
    rw [loopNet_mul_mul_loopNet_apply hb hΓ hR] at hX
    obtain ⟨-, hX⟩ := ite_ne_right_iff.1 hX
    refine hz (funext fun v => ?_)
    rw [hz₁]
    by_cases hv : v ∈ I
    · rw [if_pos hv, hkeep _ _ hS v hv]
    · rw [if_neg hv, hA.1 _ _ hX v hv]
  · simp

end LatticeConjectures.LevinWenNet
