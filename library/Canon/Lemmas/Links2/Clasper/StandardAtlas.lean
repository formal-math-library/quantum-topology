/-
Atlases of the flat graph claspers with one edge, and with one node and three edges.
-/
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.HexLattice
import Canon.Lemmas.Clasper.StdTube

/-!
# Atlases of two flat graph claspers

The flat graph claspers of this file have leaves and disk-leaves at the ends of one edge, or at the
outer ends of the three edges of a node.  Their kinds and their numbers are prescribed by a
bijection `e` of the leaves and the disk-leaves with the ends.

## Main results

* `Published2.GraphClasper.isAtlas_chord`: an atlas of the clasper with one edge.
* `Published2.GraphClasper.isAtlas_star`: an atlas of the clasper with one node.
-/

open Clasper

namespace Published2.GraphClasper

variable {l d : ℕ}

/-- The ends of the edge of a clasper with one edge. -/
def chordEnds (e : Fin l ⊕ Fin d ≃ Bool) : Fin l ⊕ Fin d ⊕ Fin 0 × Fin 3 ≃ Fin 1 × Bool where
  toFun x := (0, Sum.elim (fun i => e (.inl i)) (Sum.elim (fun i => e (.inr i)) fun v => v.1.elim0) x)
  invFun y := Sum.elim .inl (fun i => .inr (.inl i)) (e.symm y.2)
  left_inv x := by
    rcases x with i | i | v
    · simp
    · simp
    · exact v.1.elim0
  right_inv y := by
    obtain ⟨a, b⟩ := y
    obtain ⟨i | i, rfl⟩ := e.surjective b
    · simp [Subsingleton.elim a 0]
    · simp [Subsingleton.elim a 0]

/-- The ends of the edges of a clasper with one node: the inner ends are at the node. -/
def starEnds (e : Fin l ⊕ Fin d ≃ Fin 3) : Fin l ⊕ Fin d ⊕ Fin 1 × Fin 3 ≃ Fin 3 × Bool where
  toFun := Sum.elim (fun i => (e (.inl i), true)) (Sum.elim (fun i => (e (.inr i), true))
    fun v => (v.2, false))
  invFun y := if y.2 then Sum.elim .inl (fun i => .inr (.inl i)) (e.symm y.1) else .inr (.inr (0, y.1))
  left_inv x := by
    rcases x with i | i | v
    · simp
    · simp
    · simp [Prod.ext_iff, Subsingleton.elim v.1 0]
  right_inv y := by
    rcases y with ⟨k, _ | _⟩
    · simp
    · obtain ⟨i | i, rfl⟩ := e.surjective k
      · simp
      · simp

/-- The rigid motion that carries the standard disc to the outer end of the band of the slot `k`:
the half turn of the band of the slot `0`, followed by the rotation to the slot `k`. -/
noncomputable def outerEnd (k : Fin 3) (p : ℝ × ℂ) : ℝ × ℂ := slotRot k (stdFlip false p)

/-- The motion to the outer end of a band in coordinates. -/
theorem rigidChart_slotDir (k : Fin 3) (p : ℝ × ℂ) :
    rigidChart (-slotDir k) (26 / 5 * slotDir k) p = outerEnd k p := by
  rw [outerEnd, stdFlip_false]
  refine Prod.ext rfl ?_
  show -slotDir k * p.2 + 26 / 5 * slotDir k = slotDir k * (26 / 5 - p.2)
  ring

/-- The outer ends of the bands of two slots are more than `42 / 5` apart. -/
theorem le_norm_slotDir_sub {k k' : Fin 3} (h : k ≠ k') :
    42 / 5 ≤ ‖26 / 5 * slotDir k - 26 / 5 * slotDir k'‖ := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have key : ∀ s : ℝ, s * s = 3 → 42 / 5 ≤ ‖26 / 5 * slotDir k - 26 / 5 *
      (slotDir k * ⟨-1 / 2, s / 2⟩)‖ := fun s hs => by
    have h1 : 26 / 5 * slotDir k - 26 / 5 * (slotDir k * ⟨-1 / 2, s / 2⟩) =
        slotDir k * (26 / 5 * ⟨3 / 2, -(s / 2)⟩) := by
      have h2 : (⟨3 / 2, -(s / 2)⟩ : ℂ) = 1 - ⟨-1 / 2, s / 2⟩ := by
        apply Complex.ext
        · simp
          norm_num
        · simp
      rw [h2]
      ring
    rw [h1, norm_mul, norm_slotDir, one_mul, norm_mul]
    have h4 : ‖(⟨3 / 2, -(s / 2)⟩ : ℂ)‖ * ‖(⟨3 / 2, -(s / 2)⟩ : ℂ)‖ = 3 := by
      rw [Complex.norm_mul_self_eq_normSq, Complex.normSq_mk]
      linear_combination hs / 4
    have h5 : ‖(26 / 5 : ℂ)‖ = 26 / 5 := by
      rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
    rw [h5]
    nlinarith [norm_nonneg (⟨3 / 2, -(s / 2)⟩ : ℂ)]
  rcases slotDir_eq_mul_of_ne h with h1 | h1
  · rw [h1]
    exact key _ h3
  · rw [h1, ← neg_div]
    exact key _ (by rw [neg_mul_neg, h3])

/-- The star charts of a flat clasper with one node at the centre. -/
noncomputable def starChart (e : Fin l ⊕ Fin d ≃ Fin 3) : Fin l ⊕ Fin d ⊕ Fin 1 → ℝ × ℂ → ℝ × ℂ :=
  Sum.elim (fun i => outerEnd (e (.inl i)))
    (Sum.elim (fun i => outerEnd (e (.inr i))) fun _ p => p)

/-- **The atlas of the clasper with one node.**  The node is the standard disc, the edges are the
three standard bands, and at the outer ends of the bands sit leaves and disk-leaves, as the
bijection `e` prescribes. -/
theorem isAtlas_star (e : Fin l ⊕ Fin d ≃ Fin 3) {γ : Set (ℝ × ℂ)}
    (hl : ∀ i, ∀ p ∈ leafDomain, outerEnd (e (.inl i)) p ∉ γ)
    (hd : ∀ i, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, outerEnd (e (.inr i)) p ∈ γ ↔ p.2 ∈ F)
    (hn : ∀ p ∈ nodeDomain, p ∉ γ) :
    IsAtlas stdOr γ (fun i => outerEnd (e (.inl i)) '' stdAnnulus)
      (fun i => outerEnd (e (.inr i)) '' stdDisc) (fun _ => stdDisc)
      (fun k => slotRot k '' stdBand) (starEnds e) (fun _ => false) (starChart e) := by
  let a : Fin l ⊕ Fin d ⊕ Fin 1 → ℂ :=
    Sum.elim (fun i => -slotDir (e (.inl i))) (Sum.elim (fun i => -slotDir (e (.inr i))) fun _ => 1)
  let b : Fin l ⊕ Fin d ⊕ Fin 1 → ℂ := Sum.elim (fun i => 26 / 5 * slotDir (e (.inl i)))
    (Sum.elim (fun i => 26 / 5 * slotDir (e (.inr i))) fun _ => 0)
  have hone : ∀ p : ℝ × ℂ, rigidChart 1 0 p = p := fun p => by simp [rigidChart]
  have hc : ∀ c, rigidChart (a c) (b c) = starChart e c := by
    rintro (i | i | v)
    · exact funext (rigidChart_slotDir _)
    · exact funext (rigidChart_slotDir _)
    · exact funext hone
  have h := isAtlas_rigid γ (starEnds e) a b ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [hc] at h
    have hk : (fun k => slotRot k '' stdBand) = fun k =>
        starChart e (endConstituent ((starEnds e).symm (k, false))) ''
          (slotRot (endSlot ((starEnds e).symm (k, false))) '' stdBand) :=
      funext fun k => (Set.image_id (slotRot k '' stdBand)).symm
    have hv : (fun _ : Fin 1 => stdDisc) = fun v => starChart e (.inr (.inr v)) '' stdDisc :=
      funext fun _ => (Set.image_id stdDisc).symm
    rw [hk, hv]
    exact h
  · rintro (i | i | v)
    · exact (norm_neg _).trans (norm_slotDir _)
    · exact (norm_neg _).trans (norm_slotDir _)
    · exact norm_one
  · rintro (i | i | ⟨v, k⟩) (j | j | ⟨v', k'⟩) hxy he
    · exact absurd (congrArg Sum.inl (Sum.inl.inj (e.injective he))) hxy
    · exact absurd (e.injective he) Sum.inl_ne_inr
    · have he' : e (.inl i) = k' := he
      subst he'
      constructor
      · show -slotDir (e (.inl i)) * slotDir 0 = -(1 * slotDir (e (.inl i)))
        rw [slotDir_zero]
        ring
      · show 26 / 5 * slotDir (e (.inl i)) = 26 / 5 * (1 * slotDir (e (.inl i))) + 0
        ring
    · exact absurd (e.injective he) Sum.inr_ne_inl
    · exact absurd (congrArg (Sum.inr ∘ Sum.inl) (Sum.inr.inj (e.injective he))) hxy
    · have he' : e (.inr i) = k' := he
      subst he'
      constructor
      · show -slotDir (e (.inr i)) * slotDir 0 = -(1 * slotDir (e (.inr i)))
        rw [slotDir_zero]
        ring
      · show 26 / 5 * slotDir (e (.inr i)) = 26 / 5 * (1 * slotDir (e (.inr i))) + 0
        ring
    · have he' : k = e (.inl j) := he
      subst he'
      constructor
      · show 1 * slotDir (e (.inl j)) = -(-slotDir (e (.inl j)) * slotDir 0)
        rw [slotDir_zero]
        ring
      · show 0 = 26 / 5 * (-slotDir (e (.inl j)) * slotDir 0) + 26 / 5 * slotDir (e (.inl j))
        rw [slotDir_zero]
        ring
    · have he' : k = e (.inr j) := he
      subst he'
      constructor
      · show 1 * slotDir (e (.inr j)) = -(-slotDir (e (.inr j)) * slotDir 0)
        rw [slotDir_zero]
        ring
      · show 0 = 26 / 5 * (-slotDir (e (.inr j)) * slotDir 0) + 26 / 5 * slotDir (e (.inr j))
        rw [slotDir_zero]
        ring
    · have he' : k = k' := he
      subst he'
      exact absurd (by rw [Subsingleton.elim v v']) hxy
  · rintro (i | i | v) (j | j | v') hc' hlt
    · exact absurd hlt (not_lt.2 (le_norm_slotDir_sub fun h => hc' (congrArg _ (Sum.inl.inj
        (e.injective h)))))
    · exact absurd hlt (not_lt.2 (le_norm_slotDir_sub fun h => Sum.inl_ne_inr (e.injective h)))
    · exact ⟨.inl i, .inr (.inr (v', e (.inl i))), rfl, rfl, rfl⟩
    · exact absurd hlt (not_lt.2 (le_norm_slotDir_sub fun h => Sum.inr_ne_inl (e.injective h)))
    · exact absurd hlt (not_lt.2 (le_norm_slotDir_sub fun h => hc' (congrArg (Sum.inr ∘ Sum.inl)
        (Sum.inr.inj (e.injective h)))))
    · exact ⟨.inr (.inl i), .inr (.inr (v', e (.inr i))), rfl, rfl, rfl⟩
    · exact ⟨.inr (.inr (v, e (.inl j))), .inl j, rfl, rfl, rfl⟩
    · exact ⟨.inr (.inr (v, e (.inr j))), .inr (.inl j), rfl, rfl, rfl⟩
    · exact absurd (by rw [Subsingleton.elim v v']) hc'
  · exact fun i p hp => by rw [hc]; exact hl i p hp
  · exact fun i p hp => by rw [hc]; exact hn p hp
  · exact fun i => by
      obtain ⟨F, hF, hF'⟩ := hd i
      exact ⟨F, hF, fun p hp => by rw [hc]; exact hF' p hp⟩

/-- The rigid motion that carries the centre of the standard disc to an end of the standard band:
the identity at the end `false`, the half turn of the band at the end `true`. -/
noncomputable def bandEnd (b : Bool) (p : ℝ × ℂ) : ℝ × ℂ := if b then stdFlip false p else p

/-- The star charts of a flat clasper with one edge. -/
noncomputable def chordChart (e : Fin l ⊕ Fin d ≃ Bool) : Fin l ⊕ Fin d ⊕ Fin 0 → ℝ × ℂ → ℝ × ℂ :=
  Sum.elim (fun i => bandEnd (e (.inl i))) (Sum.elim (fun i => bandEnd (e (.inr i)))
    fun v => v.elim0)

/-- **The atlas of the clasper with one edge.**  The edge is the standard band, and at its ends sit
leaves and disk-leaves, as the bijection `e` prescribes. -/
theorem isAtlas_chord (e : Fin l ⊕ Fin d ≃ Bool) {γ : Set (ℝ × ℂ)}
    (hl : ∀ i, ∀ p ∈ leafDomain, bandEnd (e (.inl i)) p ∉ γ)
    (hd : ∀ i, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, bandEnd (e (.inr i)) p ∈ γ ↔ p.2 ∈ F) :
    IsAtlas stdOr γ (fun i => bandEnd (e (.inl i)) '' stdAnnulus)
      (fun i => bandEnd (e (.inr i)) '' stdDisc) (fun v : Fin 0 => v.elim0)
      (fun _ => stdBand) (chordEnds e) (fun _ => false) (chordChart e) := by
  let a₀ : Bool → ℂ := fun b => if b then -1 else 1
  let b₀ : Bool → ℂ := fun b => if b then 26 / 5 else 0
  let a : Fin l ⊕ Fin d ⊕ Fin 0 → ℂ :=
    Sum.elim (fun i => a₀ (e (.inl i))) (Sum.elim (fun i => a₀ (e (.inr i))) fun v => v.elim0)
  let b : Fin l ⊕ Fin d ⊕ Fin 0 → ℂ :=
    Sum.elim (fun i => b₀ (e (.inl i))) (Sum.elim (fun i => b₀ (e (.inr i))) fun v => v.elim0)
  have hturn : ∀ x, rigidChart (a₀ x) (b₀ x) = bandEnd x := by
    rintro (_ | _)
    · funext p
      simp [rigidChart, a₀, b₀, bandEnd]
    · funext p
      refine Prod.ext (by simp [rigidChart, bandEnd, stdFlip_false]) ?_
      simp only [rigidChart, a₀, b₀, bandEnd, stdFlip_false, if_true]
      ring
  have hc : ∀ c, rigidChart (a c) (b c) = chordChart e c := by
    rintro (i | i | v)
    · exact hturn _
    · exact hturn _
    · exact v.elim0
  have hadj : ∀ x y : Bool, x ≠ y → a₀ x * slotDir 0 = -(a₀ y * slotDir 0) ∧
      b₀ x = 26 / 5 * (a₀ y * slotDir 0) + b₀ y := by
    rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · simp [a₀, b₀, slotDir_zero]
    · simp [a₀, b₀, slotDir_zero]
    · exact absurd rfl h
  have h := isAtlas_rigid γ (chordEnds e) a b ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [hc] at h
    have hk : (fun _ : Fin 1 => stdBand) = fun k =>
        chordChart e (endConstituent ((chordEnds e).symm (k, false))) ''
          (slotRot (endSlot ((chordEnds e).symm (k, false))) '' stdBand) := by
      funext k
      have hrot : slotRot 0 '' stdBand = stdBand := by
        rw [funext slotRot_zero, Set.image_id']
      obtain ⟨i | i, hi⟩ : ∃ x, e x = false := e.surjective false
      · have hx : (chordEnds e).symm (k, false) = .inl i := by
          rw [Equiv.symm_apply_eq]
          exact Prod.ext (Subsingleton.elim _ _) hi.symm
        rw [hx]
        show stdBand = bandEnd (e (.inl i)) '' (slotRot 0 '' stdBand)
        rw [hi, hrot]
        exact (Set.image_id stdBand).symm
      · have hx : (chordEnds e).symm (k, false) = .inr (.inl i) := by
          rw [Equiv.symm_apply_eq]
          exact Prod.ext (Subsingleton.elim _ _) hi.symm
        rw [hx]
        show stdBand = bandEnd (e (.inr i)) '' (slotRot 0 '' stdBand)
        rw [hi, hrot]
        exact (Set.image_id stdBand).symm
    have hv : (fun v : Fin 0 => v.elim0 : Fin 0 → Set (ℝ × ℂ)) =
        fun v => chordChart e (.inr (.inr v)) '' stdDisc := funext fun v => v.elim0
    rw [hk, hv]
    exact h
  · rintro (i | i | v)
    · show ‖a₀ _‖ = 1
      cases e (.inl i) <;> simp [a₀]
    · show ‖a₀ _‖ = 1
      cases e (.inr i) <;> simp [a₀]
    · exact v.elim0
  · rintro (i | i | v) (j | j | v') hxy -
    · exact hadj _ _ fun h => hxy (congrArg Sum.inl (Sum.inl.inj (e.injective h)))
    · exact hadj _ _ fun h => Sum.inl_ne_inr (e.injective h)
    · exact v'.1.elim0
    · exact hadj _ _ fun h => Sum.inr_ne_inl (e.injective h)
    · exact hadj _ _ fun h => hxy (congrArg (Sum.inr ∘ Sum.inl) (Sum.inr.inj (e.injective h)))
    · exact v'.1.elim0
    all_goals exact v.1.elim0
  · rintro (i | i | v) (j | j | v') - -
    · exact ⟨.inl i, .inl j, rfl, rfl, rfl⟩
    · exact ⟨.inl i, .inr (.inl j), rfl, rfl, rfl⟩
    · exact v'.elim0
    · exact ⟨.inr (.inl i), .inl j, rfl, rfl, rfl⟩
    · exact ⟨.inr (.inl i), .inr (.inl j), rfl, rfl, rfl⟩
    · exact v'.elim0
    all_goals exact v.elim0
  · exact fun i p hp => by rw [hc]; exact hl i p hp
  · exact fun v => v.elim0
  · exact fun i => by
      obtain ⟨F, hF, hF'⟩ := hd i
      exact ⟨F, hF, fun p hp => by rw [hc]; exact hF' p hp⟩

end Published2.GraphClasper
