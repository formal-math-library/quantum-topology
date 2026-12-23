import Canon.Lemmas.Khovanov.EdgeMap
import Canon.Lemmas.Khovanov.EdgeRigidity
import Canon.Lemmas.Khovanov.EdgeWeights
import Canon.Lemmas.Khovanov.ScaledCubeComplex

/-!
# A cube with the actions of the points is Khovanov's cube

Let a matrix on the enhanced states of a diagram, over a field of characteristic zero, be supported
along the edges of the cube, commute with the variable of every point, keep the degree, be non-zero
on every edge and square to zero. Then it is Khovanov's matrix with non-zero scalars on the edges
that anticommute around every square.

## Main results

* `KhovanovB.exists_scalars_of_marked`
-/

namespace KhovanovB

open Diagram Function Finset

namespace CubeCommutes

variable {X A B : Type*} [DecidableEq A] [DecidableEq B] {f : X → A} {g : X → B} {p q : X}

/-- An edge map sends a labelling without two `x` on circles that it merges to a combination
with a positive coefficient, which needs no `x` besides those given and one at `g q`. -/
theorem exists_edgeCoeff_pos [Fintype X] (h : MergeOrSplit f g p q) (hg : Surjective g)
    (ℓ : A → Bool) (hℓ : f p ≠ f q → ¬(ℓ (f p) = true ∧ ℓ (f q) = true)) :
    ∃ ℓ' : B → Bool, 0 < edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' ∧
      ∀ b, ℓ' b = true → (∃ a, ℓ a = true) ∨ b = g q := by
  obtain ⟨σ, hσ⟩ := hg.hasRightInverse
  have key : ∀ φ : B → Bool, ∀ z, f z ≠ f p → f z ≠ f q →
      (if f (σ (g z)) = f p ∨ f (σ (g z)) = f q then φ (g z) else ℓ (f (σ (g z)))) = ℓ (f z) := by
    intro φ z hz hz'
    have hgz : g (σ (g z)) = g z := hσ (g z)
    have hfz : f (σ (g z)) = f z := by
      by_cases he : f p = f q
      · exact (h.split he).of_fine_eq hgz
      · rcases ((h.merge he).2.2 (σ (g z)) z).1 hgz with h' | ⟨-, h'⟩
        · exact h'
        · exact absurd h' (not_or.2 ⟨hz, hz'⟩)
    rw [hfz, if_neg (not_or.2 ⟨hz, hz'⟩)]
  have onCircle : ∀ z, (f z = f p ∨ f z = f q) → f (σ (g z)) = f p ∨ f (σ (g z)) = f q := by
    intro z hz
    by_cases he : f p = f q
    · rwa [(h.split he).of_fine_eq (hσ (g z))]
    · exact ((h.merge he).coarse_eq_iff _).1
        ((hσ (g z)).trans (((h.merge he).coarse_eq_iff z).2 hz))
  let φ : B → Bool := fun b =>
    if f p = f q then (if b = g p then ℓ (f p) else true) else ℓ (f p) || ℓ (f q)
  let ℓ' : B → Bool := fun b => if f (σ b) = f p ∨ f (σ b) = f q then φ b else ℓ (f (σ b))
  refine ⟨ℓ', ?_, fun b hb => ?_⟩
  · have hp : ℓ' (g p) = φ (g p) := if_pos (onCircle p (Or.inl rfl))
    have hq : ℓ' (g q) = φ (g q) := if_pos (onCircle q (Or.inr rfl))
    rw [edgeCoeff, if_pos fun z hz hz' => key φ z hz hz', hp, hq]
    by_cases he : f p = f q
    · have hne : g q ≠ g p := Ne.symm (h.split he).1
      simp only [φ, if_pos he, if_true, if_neg hne]
      cases ℓ (f p) <;> simp [comulCoeff]
    · simp only [φ, if_neg he]
      have := hℓ he
      cases hp' : ℓ (f p) <;> cases hq' : ℓ (f q) <;> simp_all [mulCoeff]
  · by_cases hon : f (σ b) = f p ∨ f (σ b) = f q
    · simp only [ℓ', if_pos hon, φ] at hb
      split_ifs at hb with he hbp
      · exact Or.inl ⟨_, hb⟩
      · refine Or.inr ?_
        rw [← hσ b] at hbp ⊢
        exact (((h.split he).coarse_eq_iff (σ b)).1
          (hon.elim id (·.trans he.symm))).resolve_left hbp
      · rw [Bool.or_eq_true] at hb
        exact Or.inl (hb.elim (fun hb => ⟨_, hb⟩) fun hb => ⟨_, hb⟩)
    · simp only [ℓ', if_neg hon] at hb
      exact Or.inl ⟨_, hb⟩

end CubeCommutes

variable {D : PD}

/-- From the generator of a vertex two successive edges have a positive coefficient somewhere. -/
theorem exists_pos_square (s : D.State) {c c' : D.Crossing} (hne : c ≠ c') (hc : s c = false)
    (hc' : s c' = false) : ∃ z : EnhancedState D, z.state = update (update s c true) c' true ∧
      0 < ∑ y, edgeIncidence mulCoeff comulCoeff D c ⟨s, fun _ => false⟩ y *
        edgeIncidence mulCoeff comulCoeff D c' y z := by
  have step : ∀ (t : D.State) (d : D.Crossing), t d = false → ∀ ℓ : D.Circle t → Bool,
      (∀ a b, ℓ a = true → ℓ b = true → a = b) → ∃ ℓ',
        0 < edgeIncidence mulCoeff comulCoeff D d ⟨t, ℓ⟩ ⟨update t d true, ℓ'⟩ ∧
        ∀ b, ℓ' b = true → (∃ a, ℓ a = true) ∨
          b = D.circleOf (update t d true) (D.edgeOf (d, 2)) := by
    intro t d hd ℓ hℓ
    obtain ⟨ℓ', h₁, h₂⟩ := CubeCommutes.exists_edgeCoeff_pos
      (CubeCommutes.mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) (fun s c hs => D.isPlanar.circleOf_merge_or_split s c hs)
        t _ d hd rfl) (D.circleOf_surjective _) ℓ fun he ⟨ha, hb⟩ => he (hℓ _ _ ha hb)
    exact ⟨ℓ', by rwa [edgeIncidence_eq_edgeCoeff D t d hd], h₂⟩
  obtain ⟨ℓ₁, hpos₁, htrue₁⟩ := step s c hc (fun _ => false) (by simp)
  have hc'' : update s c true c' = false := by rw [update_of_ne hne.symm, hc']
  obtain ⟨ℓ₂, hpos₂, -⟩ := step _ c' hc'' ℓ₁ fun a b ha hb => by
    obtain ⟨_, h⟩ | ha := htrue₁ a ha
    · exact Bool.noConfusion h
    obtain ⟨_, h⟩ | hb := htrue₁ b hb
    · exact Bool.noConfusion h
    exact ha.trans hb.symm
  refine ⟨⟨_, ℓ₂⟩, rfl, (mul_pos hpos₁ hpos₂).trans_le ?_⟩
  exact Finset.single_le_sum (fun y _ => mul_nonneg (edgeIncidence_nonneg c _ y)
    (edgeIncidence_nonneg c' y _)) (Finset.mem_univ _)

universe u

variable {K : Type u} [Field K]

/-- The square of an edge-scaled matrix, at the opposite vertex of a square. -/
theorem sum_mul_of_square (b : D.State → D.Crossing → K) {c c' : D.Crossing} (hne : c ≠ c')
    {x z : EnhancedState D} (hc : x.state c = false) (hc' : x.state c' = false)
    (hz : z.state = update (update x.state c true) c' true) :
    ∑ y, (∑ d, b x.state d * (edgeIncidence mulCoeff comulCoeff D d x y : K)) *
        (∑ d, b y.state d * (edgeIncidence mulCoeff comulCoeff D d y z : K)) =
      b x.state c * b (update x.state c true) c' *
          ((∑ y, edgeIncidence mulCoeff comulCoeff D c x y *
            edgeIncidence mulCoeff comulCoeff D c' y z : ℤ) : K) +
        b x.state c' * b (update x.state c' true) c *
          ((∑ y, edgeIncidence mulCoeff comulCoeff D c' x y *
            edgeIncidence mulCoeff comulCoeff D c y z : ℤ) : K) := by
  let T : D.Crossing × D.Crossing → K := fun d =>
    ∑ y, (b x.state d.1 * (edgeIncidence mulCoeff comulCoeff D d.1 x y : K)) *
      (b y.state d.2 * (edgeIncidence mulCoeff comulCoeff D d.2 y z : K))
  have hT : ∀ d, T d = b x.state d.1 * b (update x.state d.1 true) d.2 *
      ((∑ y, edgeIncidence mulCoeff comulCoeff D d.1 x y *
        edgeIncidence mulCoeff comulCoeff D d.2 y z : ℤ) : K) := fun d => by
    simp only [T, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : edgeIncidence mulCoeff comulCoeff D d.1 x y = 0
    · simp [h]
    rw [(state_of_edgeIncidence_ne_zero h).2]
    ring
  have hoff : ∀ d, d ≠ (c, c') → d ≠ (c', c) → T d = 0 := fun d h₁ h₂ =>
    Finset.sum_eq_zero fun y _ => by
      by_contra h
      have e₁ : edgeIncidence mulCoeff comulCoeff D d.1 x y ≠ 0 := fun e => h (by simp [e])
      have e₂ : edgeIncidence mulCoeff comulCoeff D d.2 y z ≠ 0 := fun e => h (by simp [e])
      obtain ⟨hd₁, hy⟩ := state_of_edgeIncidence_ne_zero e₁
      obtain ⟨hd₂, hz'⟩ := state_of_edgeIncidence_ne_zero e₂
      rw [hy] at hd₂ hz'
      have hd : d.2 ≠ d.1 := fun e => by simp [e] at hd₂
      have := hz'.symm.trans hz
      have k₁ := congrFun this d.1
      have k₂ := congrFun this d.2
      rw [update_of_ne hd.symm, update_self] at k₁
      rw [update_self] at k₂
      rw [update_of_ne hd] at hd₂
      obtain rfl | hdc₁ := eq_or_ne d.1 c
      · obtain rfl | hdc₂ := eq_or_ne d.2 c'
        · exact h₁ rfl
        · rw [update_of_ne hdc₂, update_of_ne hd, hd₂] at k₂
          simp at k₂
      · obtain rfl | hdc₁' := eq_or_ne d.1 c'
        · obtain rfl | hdc₂ := eq_or_ne d.2 c
          · exact h₂ rfl
          · rw [update_of_ne hd, update_of_ne hdc₂, hd₂] at k₂
            simp at k₂
        · rw [update_of_ne hdc₁', update_of_ne hdc₁, hd₁] at k₁
          simp at k₁
  calc _ = ∑ d : D.Crossing × D.Crossing, T d := by
        simp only [T, Finset.sum_mul_sum, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = T (c, c') + T (c', c) := Fintype.sum_eq_add (c, c') (c', c)
        (fun e => hne (congrArg Prod.fst e)) fun d hd => hoff d hd.1 hd.2
    _ = _ := by rw [hT, hT]

variable [CharZero K]

/-- **A marked cube is a rescaled Khovanov cube.** A matrix supported on the edges that commutes
with the variables of the points, keeps the degree, is non-zero on every edge and squares to zero
consists of the edge maps times anticommuting non-zero scalars. -/
theorem exists_scalars_of_marked (M : EnhancedState D → EnhancedState D → K)
    (hsupp : ∀ x y, M x y ≠ 0 → ∃ c, x.state c = false ∧ y.state = update x.state c true)
    (hdeg : ∀ x y, M x y ≠ 0 → y.qDegree = x.qDegree)
    (hmark : ∀ s c, s c = false → ∀ e, CubeCommutes.MarkCommutes (D.circleOf s)
      (D.circleOf (update s c true)) (fun ℓ ℓ' => M ⟨s, ℓ⟩ ⟨update s c true, ℓ'⟩) e)
    (hne : ∀ s c, s c = false → ∃ ℓ ℓ', M ⟨s, ℓ⟩ ⟨update s c true, ℓ'⟩ ≠ 0)
    (hsq : ∀ x z, ∑ y, M x y * M y z = 0) :
    ∃ a : D.State → D.Crossing → K, (∀ s c, s c = false → a s c ≠ 0) ∧
      (∀ s c c', c ≠ c' → s c = false → s c' = false →
        a s c * a (update s c true) c' = -(a s c' * a (update s c' true) c)) ∧
      ∀ x y, M x y = ∑ c, a x.state c * (edgeIncidence mulCoeff comulCoeff D c x y : K) := by
  have hex : ∀ s c, ∃ r : K, s c = false → ∀ ℓ ℓ', M ⟨s, ℓ⟩ ⟨update s c true, ℓ'⟩ =
      r * (edgeIncidence mulCoeff comulCoeff D c ⟨s, ℓ⟩ ⟨update s c true, ℓ'⟩ : K) := by
    intro s c
    by_cases hs : s c = false
    · obtain ⟨r, hr⟩ := exists_eq_mul_edgeIncidence D s c hs
        (fun ℓ ℓ' => M ⟨s, ℓ⟩ ⟨update s c true, ℓ'⟩) (hmark s c hs) fun ℓ ℓ' h => hdeg _ _ h
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose a ha using hex
  have hM : ∀ x y, M x y = ∑ c, a x.state c * (edgeIncidence mulCoeff comulCoeff D c x y : K) := by
    rintro ⟨s, ℓ⟩ ⟨t, ℓ'⟩
    by_cases h : ∃ c, s c = false ∧ t = update s c true
    · obtain ⟨c, hc, rfl⟩ := h
      rw [ha s c hc, Finset.sum_eq_single c]
      · intro d _ hd
        by_cases he : edgeIncidence mulCoeff comulCoeff D d ⟨s, ℓ⟩ ⟨update s c true, ℓ'⟩ = 0
        · simp [he]
        obtain ⟨hds, hu⟩ := state_of_edgeIncidence_ne_zero he
        have hd' := congrFun hu d
        change update s c true d = update s d true d at hd'
        rw [update_of_ne hd, update_self, show s d = false from hds] at hd'
        exact Bool.noConfusion hd'
      · simp
    · rw [Finset.sum_eq_zero]
      · exact not_not.1 fun hne' => h (hsupp _ _ hne')
      · intro d _
        by_cases he : edgeIncidence mulCoeff comulCoeff D d ⟨s, ℓ⟩ ⟨t, ℓ'⟩ = 0
        · simp [he]
        exact absurd ⟨d, state_of_edgeIncidence_ne_zero he⟩ h
  refine ⟨a, fun s c hs h0 => ?_, fun s c c' hcc hc hc' => ?_, hM⟩
  · obtain ⟨ℓ, ℓ', h⟩ := hne s c hs
    exact h (by rw [ha s c hs, h0, zero_mul])
  · obtain ⟨z, hz, hpos⟩ := exists_pos_square s hcc hc hc'
    set x : EnhancedState D := ⟨s, fun _ => false⟩
    set S₁ := ∑ y, edgeIncidence mulCoeff comulCoeff D c x y *
      edgeIncidence mulCoeff comulCoeff D c' y z
    set S₂ := ∑ y, edgeIncidence mulCoeff comulCoeff D c' x y *
      edgeIncidence mulCoeff comulCoeff D c y z
    have h₁ := hsq x z
    simp only [hM] at h₁
    rw [sum_mul_of_square a hcc hc hc' hz] at h₁
    have h₂ : ∑ y, (∑ d, (edgeSign x.state d : K) *
        (edgeIncidence mulCoeff comulCoeff D d x y : K)) *
        (∑ d, (edgeSign y.state d : K) * (edgeIncidence mulCoeff comulCoeff D d y z : K)) = 0 := by
      have h := congrArg (Int.cast : ℤ → K) (incidence_comp_self D.isPlanar x z)
      simpa [incidence, cubeIncidence] using h
    rw [sum_mul_of_square (fun s d => (edgeSign s d : K)) hcc hc hc' hz] at h₂
    have hσ : (edgeSign s c : K) * edgeSign (update s c true) c' =
        -((edgeSign s c' : K) * edgeSign (update s c' true) c) := by
      have h : edgeSign s c * edgeSign (update s c true) c' =
          -(edgeSign s c' * edgeSign (update s c' true) c) :=
        CubeCommutes.edgeSign_antisymm s hcc hc hc'
      exact_mod_cast congrArg (Int.cast : ℤ → K) h
    have hunit : (edgeSign s c' : K) * edgeSign (update s c' true) c ≠ 0 := by
      simp [edgeSign]
    change (edgeSign s c : K) * edgeSign (update s c true) c' * (S₁ : K) +
      (edgeSign s c' : K) * edgeSign (update s c' true) c * (S₂ : K) = 0 at h₂
    have hS : (S₂ : K) = S₁ := by
      rw [hσ] at h₂
      exact mul_left_cancel₀ hunit (by linear_combination h₂)
    change a s c * a (update s c true) c' * (S₁ : K) +
      a s c' * a (update s c' true) c * (S₂ : K) = 0 at h₁
    have hS₁ : (S₁ : K) ≠ 0 := Int.cast_ne_zero.2 hpos.ne'
    rw [hS] at h₁
    exact mul_right_cancel₀ hS₁ (by linear_combination h₁)

end KhovanovB
