/-
Series of chord diagrams on one strand, put on a component of a tangle.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.KnotSlide
import Canon.Lemmas.StandardForms.AssociatorIndependence.Rotate
import Canon.Lemmas.StrandChord.GlueBead
import Canon.Lemmas.StrandChord.GlueChord

/-!
# Beads on the components of a tangle

A series of chord diagrams on one strand may be put on any component of a tangle.  It comes out of
a gluing of short strands, and it respects the moves of the points at which circles are cut open.

## Main results

* `FurtherTheory.glue_pull_beadOn_mul`: a series on one piece comes out of a gluing.
* `FurtherTheory.component_pull_beadOn_mul_mem_rotationRel`: a series on one component respects
  the moves of the cuts.
-/

namespace FurtherTheory

open StrandChord StrandChord.Diagram
open StandardForms.AssociatorIndependence (rotationRel rotate_ofRaw
  glue_of_sub_glue_of_mem_rotationRel)
open ParenthesizedTangle (rotate)

variable {R : Type*} [CommRing R]

/-- **A series on one piece comes out of a gluing**, onto the line of the piece, if the piece is
not turned. -/
theorem glue_pull_beadOn_mul {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool} {s : ι} (hs : r s = false)
    (x : CompletedChordAlgebra R (Fin 1)) (y : CompletedChordAlgebra R ι) :
    CompletedChordAlgebra.glue R p r (CompletedChordAlgebra.pull R (beadOn s) x * y) =
      CompletedChordAlgebra.pull R (beadOn (p s).1) x * CompletedChordAlgebra.glue R p r y := by
  have hq : Function.Injective fun a : ι => (a, 0) := fun a b h => (Prod.mk.inj h).1
  have key : ∀ w, CompletedChordAlgebra.glue R p r w = CompletedChordAlgebra.glue R p
      (fun _ => false) (CompletedChordAlgebra.glue R (fun a : ι => (a, 0)) r w) := fun w =>
    (CompletedChordAlgebra.glue_glue R hq hp r (fun _ => false) hp (fun _ => rfl)
      (fun _ _ _ hlt => Or.inl hlt) (fun a => (Bool.xor_false _).symm) w).symm
  rw [key, key y, CompletedChordAlgebra.glue_mul_of_last hq (S := {s}) ?_
      (CompletedChordAlgebra.supportedOn_pull_beadOn s x) y,
    show CompletedChordAlgebra.glue R (fun a : ι => (a, 0)) r
        (CompletedChordAlgebra.pull R (beadOn s) x) =
      CompletedChordAlgebra.pull R (FiniteTypeFoundations.singleStrand s) x from
        CompletedChordAlgebra.glue_pull_single R hq hs x,
    FiniteTypeFoundations.completed_glue_pull_single_mul hp]
  · rfl
  · rintro b rfl
    exact ⟨hs, fun a ha hab => absurd hab ha⟩

variable {a c : ℕ}

/-- **Another cut of a circle**: a diagram on the lines and the diagram with the uppermost end
point on the circle `j` moved to its lowest place are two gluings of one diagram, in which that end
point has a strand of its own. -/
theorem exists_glue_eq_rotate (D : Diagram (Fin a ⊕ Fin c)) (j : Fin c) :
    ∃ E : Diagram ((Fin a ⊕ Fin c) ⊕ Unit), E.degree = D.degree ∧
      ChordAlgebra.glue R (Sum.elim (fun l => (l, 0)) fun _ => (.inr j, 1)) (fun _ => false)
        (ChordAlgebra.of R _ E) = ChordAlgebra.of R _ D ∧
      ChordAlgebra.glue R (Sum.elim (fun l => (l, 1)) fun _ => (.inr j, 0)) (fun _ => false)
        (ChordAlgebra.of R _ E) = ChordAlgebra.of R _ (rotate D j) := by
  classical
  set n := D.count (Sum.inr j : Fin a ⊕ Fin c) with hn
  have hlt : ∀ z ∈ Raw.points D.chords, z.1 = .inr j → z.2 < n := fun z hz hz1 => by
    have h := (D.mem_points_iff z.1 z.2).1 hz
    rwa [hz1] at h
  let ψ : (Fin a ⊕ Fin c) × ℕ → ((Fin a ⊕ Fin c) ⊕ Unit) × ℕ := fun z =>
    if z = (.inr j, n - 1) then (.inr (), 0) else (.inl z.1, z.2)
  have hψ₁ : ψ (.inr j, n - 1) = (.inr (), 0) := if_pos rfl
  have hψ₀ : ∀ z, z ≠ (.inr j, n - 1) → ψ z = (.inl z.1, z.2) := fun z h => if_neg h
  have hψ : Function.Injective ψ := by
    intro y z h
    by_cases hy : y = (.inr j, n - 1) <;> by_cases hz : z = (.inr j, n - 1)
    · rw [hy, hz]
    · rw [hy, hψ₁, hψ₀ z hz] at h
      exact absurd (Prod.mk.inj h).1 (by simp)
    · rw [hz, hψ₁, hψ₀ y hy] at h
      exact absurd (Prod.mk.inj h).1 (by simp)
    · rw [hψ₀ y hy, hψ₀ z hz] at h
      exact Prod.ext (Sum.inl_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hU : Raw.IsValid (D.chords.image (Sym2.map ψ)) := D.isValid_chords.image hψ.injOn
  have hsign : glueSign (fun _ => false) (ofRaw (D.chords.image (Sym2.map ψ))) = 1 := by
    simp [glueSign]
  have hpt : ∀ x ∈ Raw.points (D.chords.image (Sym2.map ψ)),
      x = (.inr (), 0) ∨ x.1 ≠ .inr () ∧ (x.1 = .inl (.inr j) → x.2 + 1 < n) := by
    intro x hx
    rw [Raw.points_image] at hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    by_cases h : z = (.inr j, n - 1)
    · exact .inl (by rw [h, hψ₁])
    · rw [hψ₀ z h]
      refine .inr ⟨Sum.inl_ne_inr, fun hz1 => ?_⟩
      have hzj := Sum.inl_injective hz1
      have h1 := hlt z hz hzj
      have h2 : z.2 ≠ n - 1 := fun e => h (Prod.ext hzj e)
      show z.2 + 1 < n
      omega
  refine ⟨ofRaw (D.chords.image (Sym2.map ψ)), ?_, ?_, ?_⟩
  · rw [degree_ofRaw hU]
    exact Finset.card_image_of_injective _ (Sym2.map.injective hψ)
  · have hp : Function.Injective (Sum.elim (fun l : Fin a ⊕ Fin c => (l, 0))
        fun _ : Unit => ((.inr j : Fin a ⊕ Fin c), 1)) := by
      rintro (x | x) (y | y) h <;> simp_all
    rw [ChordAlgebra.glue_of R hp, hsign, one_smul, glue_ofRaw hU hp (fun _ => false)
      (φ := fun w => w.1.elim (fun l => (l, w.2)) fun _ => (.inr j, n - 1)), Raw.image_image_map]
    · refine congrArg _ ((congrArg ofRaw ?_).trans (ofRaw_chords D))
      conv_rhs => rw [← Finset.image_id (s := D.chords), ← Sym2.map_id]
      refine Raw.image_map_congr fun z _ => ?_
      by_cases h : z = (.inr j, n - 1)
      · rw [Function.comp_apply, h, hψ₁]
        rfl
      · rw [Function.comp_apply, hψ₀ z h]
        rfl
    · rintro ⟨x | x, h⟩ - <;> rfl
    · rintro ⟨x | x, h⟩ hx ⟨y | y, h'⟩ hy h1 h2
      · simp at h2
      · rcases hpt _ hx with e | ⟨-, e⟩
        · exact absurd (congrArg Prod.fst e) Sum.inl_ne_inr
        · have := e (congrArg Sum.inl h1)
          show h < n - 1
          simp only at this
          omega
      · simp at h2
      · simp at h2
    · rintro ⟨x | x, h⟩ hx ⟨y | y, h'⟩ hy h1 h2
      · simpa using h2
      · exact absurd h1 Sum.inl_ne_inr
      · exact absurd h1.symm Sum.inl_ne_inr
      · rcases hpt _ hy with e | ⟨e, -⟩
        · have := congrArg Prod.snd e
          simp only at this h2
          omega
        · exact absurd rfl e
  · have hp : Function.Injective (Sum.elim (fun l : Fin a ⊕ Fin c => (l, 1))
        fun _ : Unit => ((.inr j : Fin a ⊕ Fin c), 0)) := by
      rintro (x | x) (y | y) h <;> simp_all
    set φ : ((Fin a ⊕ Fin c) ⊕ Unit) × ℕ → (Fin a ⊕ Fin c) × ℕ :=
      fun w => w.1.elim (fun l => (l, w.2 + 1)) fun _ => (.inr j, 0)
    have hφ₁ : (φ ∘ ψ) (.inr j, n - 1) = (.inr j, 0) := by rw [Function.comp_apply, hψ₁]; rfl
    have hφ₀ : ∀ z, z ≠ (.inr j, n - 1) → (φ ∘ ψ) z = (z.1, z.2 + 1) := fun z h => by
      rw [Function.comp_apply, hψ₀ z h]; rfl
    have hfst : ∀ z, ((φ ∘ ψ) z).1 = z.1 := fun z => by
      by_cases h : z = (.inr j, n - 1)
      · rw [h, hφ₁]
      · rw [hφ₀ z h]
    rw [ChordAlgebra.glue_of R hp, hsign, one_smul, glue_ofRaw hU hp (fun _ => false) (φ := φ),
      Raw.image_image_map]
    · refine congrArg _ (ofRaw_image_eq_of_order D.isValid_chords ?_ ?_ ?_).symm
      · intro y _ z _ h
        have h1 : y.1 = z.1 := by rw [← hfst y, h, hfst]
        by_cases hy : y = (.inr j, n - 1) <;> by_cases hz : z = (.inr j, n - 1)
        · rw [hy, hz]
        · rw [hy, hφ₁, hφ₀ z hz] at h
          exact absurd (Prod.mk.inj h).2 (by omega)
        · rw [hz, hφ₁, hφ₀ y hy] at h
          exact absurd (Prod.mk.inj h).2 (by omega)
        · rw [hφ₀ y hy, hφ₀ z hz] at h
          exact Prod.ext h1 (Nat.succ_injective (Prod.mk.inj h).2)
      · intro z _
        rw [hfst]
        split_ifs <;> rfl
      · intro y hy z hz h h'
        rw [hfst, hfst] at h
        have hz' : z ≠ (.inr j, n - 1) := fun e => by
          rw [e, hφ₁] at h'
          exact Nat.not_lt_zero _ h'
        rw [hφ₀ z hz'] at h'
        change (if y.1 = Sum.inr j then (y.1, (y.2 + 1) % n) else y).2 <
          (if z.1 = Sum.inr j then (z.1, (z.2 + 1) % n) else z).2
        by_cases hj : z.1 = .inr j
        · have hzn : z.2 + 1 < n := by
            have h1 := hlt z hz hj
            have h2 : z.2 ≠ n - 1 := fun e => hz' (Prod.ext hj e)
            omega
          rw [if_pos (h.trans hj), if_pos hj, Nat.mod_eq_of_lt hzn]
          by_cases hy' : y = (.inr j, n - 1)
          · have hn1 : n - 1 + 1 = n := by omega
            rw [hy', hn1, Nat.mod_self]
            exact Nat.succ_pos _
          · rw [hφ₀ y hy'] at h'
            simp only at h' ⊢
            rwa [Nat.mod_eq_of_lt (h'.trans hzn)]
        · have hy' : y ≠ (.inr j, n - 1) := fun e => hj (by rw [← h, e])
          rw [hφ₀ y hy'] at h'
          rw [if_neg (h ▸ hj), if_neg hj]
          exact Nat.lt_of_succ_lt_succ h'
    · rintro ⟨x | x, h⟩ - <;> rfl
    · rintro ⟨x | x, h⟩ hx ⟨y | y, h'⟩ hy h1 h2
      · simp at h2
      · simp at h2
      · exact Nat.succ_pos _
      · simp at h2
    · rintro ⟨x | x, h⟩ hx ⟨y | y, h'⟩ hy h1 h2
      · simpa [φ] using h2
      · exact absurd h1 Sum.inl_ne_inr
      · exact absurd h1.symm Sum.inl_ne_inr
      · rcases hpt _ hy with e | ⟨e, -⟩
        · have := congrArg Prod.snd e
          simp only at this h2
          omega
        · exact absurd rfl e

/-- **A series on one component respects the moves of the cuts**: multiplied by it, a series of
relations is one again. -/
theorem component_pull_beadOn_mul_mem_rotationRel (l : Fin a ⊕ Fin c)
    (x : CompletedChordAlgebra R (Fin 1)) {z : CompletedChordAlgebra R (Fin a ⊕ Fin c)}
    (hz : ∀ d, GradedCompletion.component (ChordAlgebra.degreePart R _) d z ∈ rotationRel R a c d)
    (d : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart R _) d
        (CompletedChordAlgebra.pull R (beadOn l) x * z) ∈ rotationRel R a c d := by
  rw [GradedCompletion.component_mul]
  refine Submodule.sum_mem _ fun e he => ?_
  rw [CompletedChordAlgebra.component_pull, ← Finset.mem_antidiagonal.1 he]
  set b := GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) e.1 x
  refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv => ?_) (fun r u _ hu => ?_)
    (hz e.2)
  · rintro _ ⟨D, j, hD, rfl⟩
    obtain ⟨E, hE, h₀, h₁⟩ := exists_glue_eq_rotate (R := R) D j
    have hp₀ : Function.Injective (Sum.elim (fun l : Fin a ⊕ Fin c => (l, 0))
        fun _ : Unit => ((.inr j : Fin a ⊕ Fin c), 1)) := by
      rintro (x | x) (y | y) h <;> simp_all
    have hp₁ : Function.Injective (Sum.elim (fun l : Fin a ⊕ Fin c => (l, 1))
        fun _ : Unit => ((.inr j : Fin a ⊕ Fin c), 0)) := by
      rintro (x | x) (y | y) h <;> simp_all
    have e₀ := FiniteTypeFoundations.glue_pull_single_mul hp₀ (.inl l) b (ChordAlgebra.of R _ E)
    have e₁ := FiniteTypeFoundations.glue_pull_single_mul hp₁ (.inl l) b (ChordAlgebra.of R _ E)
    rw [h₀] at e₀
    rw [h₁] at e₁
    rw [mul_sub]
    refine (congrArg₂ (· - ·) e₀ e₁) ▸ ?_
    have hY : ChordAlgebra.pull R (FiniteTypeFoundations.singleStrand (.inl l)) b *
        ChordAlgebra.of R _ E ∈ ChordAlgebra.degreePart R ((Fin a ⊕ Fin c) ⊕ Unit) (e.1 + e.2) :=
      SetLike.mul_mem_graded
        (ChordAlgebra.pull_mem_degreePart R _ e.1 b (GradedCompletion.component_mem e.1 x))
        (hD ▸ hE ▸ ChordAlgebra.of_mem_degreePart R _ E)
    refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv => ?_) (fun r u _ hu => ?_) hY
    · rintro _ ⟨F, hF, rfl⟩
      refine hF ▸ glue_of_sub_glue_of_mem_rotationRel hp₀ hp₁ _ (j := j) {.inr ()} ?_ ?_ ?_ F
      · rintro (s | s) (t | t) - ht hs hs'
        · exact absurd hs Sum.inl_ne_inr
        · exact absurd hs Sum.inl_ne_inr
        · exact ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩
        · exact absurd rfl hs'
      · rintro (s | s) <;> rfl
      · rintro (s | s) (t | t) hst hlt hside
        · exact absurd hlt (lt_irrefl _)
        · exact absurd ((hside hst).2 rfl) Sum.inl_ne_inr
        · exact absurd hlt (Nat.not_lt_zero _)
        · exact absurd hlt (lt_irrefl _)
    · rw [map_add, map_add, add_sub_add_comm]
      exact add_mem hu hv
    · rw [map_smul, map_smul, ← smul_sub]
      exact Submodule.smul_mem _ r hu
  · rw [mul_add]
    exact add_mem hu hv
  · rw [mul_smul_comm]
    exact Submodule.smul_mem _ r hu

end FurtherTheory
