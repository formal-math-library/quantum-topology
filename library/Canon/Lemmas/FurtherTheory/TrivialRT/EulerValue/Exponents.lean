import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Anchors

/-!
# Insertions on surfaces

Powers of the insertion of a surface move from the edges of a triangulation to its triangles and
between the triangles of the surface.
-/

universe u

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.GraphChoices

noncomputable section

namespace FurtherTheory.EulerRT

/-- A sum over families that agrees after summing one of the indices agrees. -/
theorem sum_eq_of_one {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (i : ι) {R : Type*} [AddCommMonoid R] {F F' : (∀ l, α l) → R}
    (h : ∀ a, ∑ x, F (Function.update a i x) = ∑ x, F' (Function.update a i x)) :
    ∑ a, F a = ∑ a, F' a := by
  rw [← (Equiv.piSplitAt i α).symm.sum_comp, ← (Equiv.piSplitAt i α).symm.sum_comp,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun p _ => ?_
  rcases isEmpty_or_nonempty (α i) with h0 | ⟨⟨x₀⟩⟩
  · rw [univ_eq_empty, sum_empty, sum_empty]
  · have hx : ∀ x, (Equiv.piSplitAt i α).symm (x, p) =
        Function.update ((Equiv.piSplitAt i α).symm (x₀, p)) i x := fun x => funext fun l => by
      by_cases hl : l = i
      · subst hl
        simp [Equiv.piSplitAt]
      · simp [Equiv.piSplitAt, hl]
    exact (sum_congr rfl fun x _ => congrArg F (hx x)).trans
      ((h _).trans (sum_congr rfl fun x _ => congrArg F' (hx x).symm))

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0}

section Update

variable [DecidableEq (Flag K)] (a : ∀ f : Flag K, Fin f.1.label.rank)

theorem flagIndex_update_self (f : Flag K) (y : Fin f.1.label.rank) :
    flagIndex (Function.update a f y) f.1 f.2.1 = y :=
  (dif_pos f.2.2).trans (congrArg Fin.val (Function.update_self f y a))

theorem flagIndex_update_of_ne {f : Flag K} (y : Fin f.1.label.rank) {t : SurfaceCell K}
    {e : Finset ℕ} (h : t = f.1 → e ≠ f.2.1) :
    flagIndex (Function.update a f y) t e = flagIndex a t e := by
  unfold flagIndex
  split_ifs with h'
  · rw [Function.update_of_ne fun hh => h (congrArg Sigma.fst hh)
      (congrArg (fun f : Flag K => f.2.1) hh)]
  · rfl

end Update

open Classical in
/-- The weight of another triangle does not see the index on a strand. -/
theorem triangleWeightWith_update {a : ∀ f : Flag K, Fin f.1.label.rank} {f : Flag K}
    (y : Fin f.1.label.rank) {t : SurfaceCell K} (ht : t ≠ f.1) (n : ℤ) :
    triangleWeightWith (Function.update a f y) t n = triangleWeightWith a t n :=
  triangleWeightWith_congr (fun _ => flagIndex_update_of_ne a y fun h => absurd h ht) n

open Classical in
/-- Powers of the insertions on factors each of which has a strand of its own move to the triangles
of these strands. -/
theorem sum_mul_prod_eq [Fintype (SurfaceCell K)] [Fintype (Flag K)] {L : Type*} [Fintype L]
    (f : L → Flag K) (w : L → ℤ → (∀ f : Flag K, Fin f.1.label.rank) → k)
    (hw : ∀ l l', l' ≠ l → ∀ m a y, w l' m (Function.update a (f l) y) = w l' m a)
    (hm : ∀ l m a (φ : (f l).1.label.carrier →ₗ[k] k),
      ∑ y : Fin (f l).1.label.rank,
        φ ((f l).1.label.vec y) * w l m (Function.update a (f l) y) =
      ∑ y : Fin (f l).1.label.rank, φ (eulerPow (f l).1.label m * (f l).1.label.vec y) *
        w l 0 (Function.update a (f l) y))
    (F : (∀ f : Flag K, Fin f.1.label.rank) → k)
    (hF : ∀ l a y, F (Function.update a (f l) y) = F a) (n : SurfaceCell K → ℤ) (m : L → ℤ) :
    ∑ a, F a * ((∏ t, triangleWeightWith a t (n t)) * ∏ l, w l (m l) a) =
      ∑ a, F a * ((∏ t, triangleWeightWith a t (n t + ∑ l, if (f l).1 = t then m l else 0)) *
        ∏ l, w l 0 a) := by
  suffices key : ∀ S : Finset L,
      ∑ a, F a * ((∏ t, triangleWeightWith a t (n t)) * ∏ l, w l (m l) a) =
      ∑ a, F a * ((∏ t, triangleWeightWith a t (n t + ∑ l ∈ S, if (f l).1 = t then m l else 0)) *
        ∏ l, w l (if l ∈ S then 0 else m l) a) by
    simpa using key univ
  intro S
  induction S using Finset.induction with
  | empty => simp
  | @insert l₀ S hl₀ ih =>
    rw [ih]
    refine sum_eq_of_one (f l₀) fun a => ?_
    set N : SurfaceCell K → ℤ := fun t => n t + ∑ l ∈ S, if (f l).1 = t then m l else 0
    obtain ⟨φ, hφ⟩ := exists_linear_triangleWeightWith (f l₀).2.2.1 (f l₀).2.2.2 (N (f l₀).1) a
    have key : ∀ (N' : SurfaceCell K → ℤ) (m' : L → ℤ) (δ : ℤ), N' (f l₀).1 = N (f l₀).1 + δ →
        (∀ t ≠ (f l₀).1, N' t = N t) → (∀ l ≠ l₀, m' l = if l ∈ S then 0 else m l) → ∀ y,
        F (Function.update a (f l₀) y) *
          ((∏ t, triangleWeightWith (Function.update a (f l₀) y) t (N' t)) *
            ∏ l, w l (m' l) (Function.update a (f l₀) y)) =
        F a * (∏ t ∈ univ.erase (f l₀).1, triangleWeightWith a t (N t)) *
          (∏ l ∈ univ.erase l₀, w l (if l ∈ S then 0 else m l) a) *
          (φ (eulerPow (f l₀).1.label δ * (f l₀).1.label.vec y) *
            w l₀ (m' l₀) (Function.update a (f l₀) y)) := fun N' m' δ h₀ hN hm' y => by
      have ht : ∏ t, triangleWeightWith (Function.update a (f l₀) y) t (N' t) =
          φ (eulerPow (f l₀).1.label δ * (f l₀).1.label.vec y) *
            ∏ t ∈ univ.erase (f l₀).1, triangleWeightWith a t (N t) := by
        rw [← mul_prod_erase univ _ (mem_univ (f l₀).1), h₀]
        refine congrArg₂ (· * ·) (hφ δ y) (prod_congr rfl fun t ht => ?_)
        rw [triangleWeightWith_update y (ne_of_mem_erase ht), hN t (ne_of_mem_erase ht)]
      have hl : ∏ l, w l (m' l) (Function.update a (f l₀) y) =
          w l₀ (m' l₀) (Function.update a (f l₀) y) *
            ∏ l ∈ univ.erase l₀, w l (if l ∈ S then 0 else m l) a := by
        rw [← mul_prod_erase univ _ (mem_univ l₀)]
        refine congrArg _ (prod_congr rfl fun l hl => ?_)
        rw [hw l₀ l (ne_of_mem_erase hl), hm' l (ne_of_mem_erase hl)]
      rw [hF, ht, hl]
      ring
    rw [sum_congr rfl fun y _ => key N (fun l => if l ∈ S then 0 else m l) 0 (add_zero _).symm
        (fun _ _ => rfl) (fun _ _ => rfl) y,
      sum_congr rfl fun y _ => key _ (fun l => if l ∈ insert l₀ S then 0 else m l) (m l₀)
        ?_ ?_ ?_ y, ← mul_sum, ← mul_sum]
    · refine congrArg _ ?_
      rw [if_neg hl₀, if_pos (mem_insert_self _ _), ← hm]
      refine sum_congr rfl fun y _ => ?_
      rw [show eulerPow (f l₀).1.label 0 = 1 from by rw [eulerPow, zpow_zero]; rfl, one_mul]
    · simp only [N]
      rw [sum_insert hl₀, if_pos rfl]
      ring
    · intro t ht
      simp only [N]
      rw [sum_insert hl₀, if_neg ht.symm, zero_add]
    · intro l hl
      simp [hl]

end FurtherTheory.EulerRT
