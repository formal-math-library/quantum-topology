/-
The result of inserting a straight string off an escape arc is unique up to link homotopy.
-/
import Canon.Knot.DiscStringLink.Insertion
import Canon.Lemmas.LinkHomotopy.Monoid
import Canon.Lemmas.LinkHomotopy.Monotone

/-!
# Uniqueness of straight insertion

Two configurations whose `i`-th strands are vertical, whose other strands stay off the wall over an
arc from `p i` to the circle and form link-homotopic configurations, are link-homotopic: pull the
middle part of the `i`-th strand along the arc to the wall of the cylinder, perform the link
homotopy of the other strands, and pull back.

## Main results

* `LinkHomotopy.Config.Homotopic.exists_family_norm_lt`: link homotopies inside the open disc.
* `LinkHomotopy.Config.homotopic_of_insertion`: the statement for configurations.
* `LinkHomotopy.eq_of_isStraightInsertion`: at most one class arises by straight insertion.
-/

open Set Function
open scoped unitInterval

noncomputable section

namespace LinkHomotopy

namespace Config

/-- A link homotopy can be chosen to keep in the open disc the strands that lie there at both
ends: draw the middle of each strand towards the axis. -/
theorem Homotopic.exists_family_norm_lt {n : ℕ} {p : Fin n → ℂ} {c c' : Config p}
    (h : c.Homotopic c') {s : Set (Fin n)} (hc : ∀ j ∈ s, ∀ t, ‖(c.path j t).1‖ < 1)
    (hc' : ∀ j ∈ s, ∀ t, ‖(c'.path j t).1‖ < 1) :
    ∃ C : I → Config p, (∀ j, Continuous fun z : I × I => (C z.1).path j z.2) ∧ C 0 = c ∧
      C 1 = c' ∧ ∀ u, ∀ j ∈ s, ∀ t, ‖((C u).path j t).1‖ < 1 := by
  obtain ⟨C, hC, hC0, hC1⟩ := h.exists_family
  let g : I → ℝ → ℝ := fun u y => 1 - u * (1 - u) * (y * (1 - y))
  have hg : ∀ (u : I) (y : ℝ), y ∈ Icc (0 : ℝ) 1 → 0 < g u y ∧ g u y ≤ 1 := fun u y hy => by
    have a : (u : ℝ) * (1 - u) ∈ Icc (0 : ℝ) (1 / 4) :=
      ⟨mul_nonneg u.2.1 (by linarith [u.2.2]), by nlinarith [sq_nonneg ((u : ℝ) - 1 / 2)]⟩
    have b : y * (1 - y) ∈ Icc (0 : ℝ) (1 / 4) :=
      ⟨mul_nonneg hy.1 (by linarith [hy.2]), by nlinarith [sq_nonneg (y - 1 / 2)]⟩
    constructor <;> simp only [g] <;> nlinarith [a.1, a.2, b.1, b.2]
  let D : I → Config p := fun u =>
    { path := fun j =>
        { toFun := fun t => (g u ((C u).path j t).2 • ((C u).path j t).1, ((C u).path j t).2)
          continuous_toFun := by fun_prop
          source' := by simp [g]
          target' := by simp [g] }
      mem := fun j t => by
        obtain ⟨a, b⟩ := (C u).mem j t
        refine ⟨mem_closedBall_zero_iff.2 ?_, b⟩
        show ‖g u ((C u).path j t).2 • ((C u).path j t).1‖ ≤ 1
        rw [norm_smul, Real.norm_of_nonneg (hg u _ b).1.le]
        exact mul_le_one₀ (hg u _ b).2 (norm_nonneg _) (mem_closedBall_zero_iff.1 a)
      height_mem := fun j t h0 h1 => (C u).height_mem j t h0 h1
      path_ne := fun j k hjk s t e => (C u).path_ne j k hjk s t <| by
        obtain ⟨ex, ey⟩ := Prod.mk.inj e
        rw [ey] at ex
        exact Prod.ext (smul_right_injective ℂ (hg u _ ((C u).mem k t).2).1.ne' ex) ey }
  have hD0 : D 0 = c := by rw [← hC0]; ext1 j t; simp [D, g]
  have hD1 : D 1 = c' := by rw [← hC1]; ext1 j t; simp [D, g]
  refine ⟨D, fun j => ?_, hD0, hD1, fun u j hj t => ?_⟩
  · show Continuous fun z : I × I => (g z.1 ((C z.1).path j z.2).2 • ((C z.1).path j z.2).1,
      ((C z.1).path j z.2).2)
    have := hC j
    fun_prop
  have hpj : ‖p j‖ < 1 := by simpa using hc j hj 0
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [hD0]; exact hc j hj t
  rcases eq_or_ne u 1 with rfl | hu1
  · rw [hD1]; exact hc' j hj t
  rcases eq_or_ne t 0 with rfl | ht0
  · simpa using hpj
  rcases eq_or_ne t 1 with rfl | ht1
  · simpa using hpj
  obtain ⟨a, b⟩ := (C u).mem j t
  obtain ⟨v, w⟩ := coe_mem_Ioo hu0 hu1
  obtain ⟨x, y⟩ := (C u).height_mem j t ht0 ht1
  show ‖g u ((C u).path j t).2 • ((C u).path j t).1‖ < 1
  rw [norm_smul, Real.norm_of_nonneg (hg u _ b).1.le]
  refine (mul_le_of_le_one_right (hg u _ b).1.le (mem_closedBall_zero_iff.1 a)).trans_lt ?_
  exact sub_lt_self 1 (mul_pos (mul_pos v (by linarith)) (mul_pos x (by linarith)))

variable {n : ℕ} {p : Fin (n + 1) → ℂ} {i : Fin (n + 1)}

/-- The configuration with one more strand `P`, put in at the place `i`. -/
def insertStrand (P : Path ((p i, 0) : ℂ × ℝ) (p i, 1)) (D : Config fun j => p (i.succAbove j))
    (hm : ∀ t, P t ∈ DiscStringLink.cylinder)
    (hh : ∀ t, t ≠ 0 → t ≠ 1 → (P t).2 ∈ Ioo (0 : ℝ) 1)
    (hne : ∀ j s t, P s ≠ D.path j t) : Config p where
  path := Fin.insertNth (α := fun j => Path ((p j, 0) : ℂ × ℝ) (p j, 1)) i P D.path
  mem := Fin.forall_iff_succAbove i |>.2
    ⟨fun t => by simpa using hm t, fun j t => by simpa using D.mem j t⟩
  height_mem := Fin.forall_iff_succAbove i |>.2
    ⟨fun t h0 h1 => by simpa using hh t h0 h1,
      fun j t h0 h1 => by simpa using D.height_mem j t h0 h1⟩
  path_ne := Fin.forall_iff_succAbove i |>.2
    ⟨Fin.forall_iff_succAbove i |>.2
        ⟨fun h => absurd rfl h, fun j _ s t => by simpa using hne j s t⟩,
      fun j => Fin.forall_iff_succAbove i |>.2
        ⟨fun _ s t => by simpa using (hne j t s).symm,
          fun k hk s t => by simpa using D.path_ne j k (fun e => hk (congrArg _ e)) s t⟩⟩

/-- Configurations with a vertical `i`-th strand whose other strands stay off the wall over an arc
from `p i` to the circle are link-homotopic as soon as the other strands are. -/
theorem homotopic_of_insertion (α : C(I, ℂ)) (h0 : α 0 = p i) (h1 : ‖α 1‖ = 1)
    (hα : ∀ t, ‖α t‖ ≤ 1) (hoff : ∀ j, j ≠ i → ∀ t, α t ≠ p j) {c c' : Config p}
    (hci : ∀ t, (c.path i t).1 = p i) (hci' : ∀ t, (c'.path i t).1 = p i)
    (hcK : ∀ j, j ≠ i → ∀ t, ‖(c.path j t).1‖ < 1 ∧ (c.path j t).1 ∉ range α)
    (hcK' : ∀ j, j ≠ i → ∀ t, ‖(c'.path j t).1‖ < 1 ∧ (c'.path j t).1 ∉ range α)
    (h : (c.restrict i.succAbove Fin.succAbove_right_injective).Homotopic
      (c'.restrict i.succAbove Fin.succAbove_right_injective)) : c.Homotopic c' := by
  -- the homotopy of the other strands, inside the open disc
  obtain ⟨D, hDc, hD0, hD1, hDn'⟩ := h.exists_family_norm_lt (s := univ)
    (fun j _ t => (hcK _ (Fin.succAbove_ne i j) t).1)
    fun j _ t => (hcK' _ (Fin.succAbove_ne i j) t).1
  have hDn : ∀ u j t, ‖((D u).path j t).1‖ < 1 := fun u j t => hDn' u j trivial t
  -- these strands meet the wall over the arc away from the faces only
  obtain ⟨ε, hε, hεD⟩ : ∃ ε > 0, ∀ u j t, ((D u).path j t).1 ∈ range α →
      ε ≤ min ((D u).path j t).2 (1 - ((D u).path j t).2) := by
    let F : Fin n × I × I → ℂ × ℝ := fun w => (D w.2.1).path w.1 w.2.2
    have hF : Continuous F := continuous_prod_of_discrete_left.2 fun j => hDc j
    have hS : IsCompact {w | (F w).1 ∈ range α} :=
      ((isCompact_range α.continuous).isClosed.preimage (continuous_fst.comp hF)).isCompact
    obtain ⟨ε, hε, h⟩ := hS.exists_forall_le' (f := fun w => min (F w).2 (1 - (F w).2)) (a := 0)
      (Continuous.continuousOn (by fun_prop)) (by
        rintro ⟨j, u, t⟩ (hw : ((D u).path j t).1 ∈ range α)
        have hne : t ≠ 0 ∧ t ≠ 1 := by
          constructor <;> rintro rfl <;> obtain ⟨s, hs⟩ := hw <;>
            simp only [Path.source, Path.target] at hs <;>
            exact hoff _ (Fin.succAbove_ne i j) s hs
        obtain ⟨x, y⟩ := (D u).height_mem j t hne.1 hne.2
        exact lt_min x (by linarith : 0 < 1 - ((D u).path j t).2))
    exact ⟨ε, hε, fun u j t hw => h (j, u, t) hw⟩
  -- the height of the inserted strand and its detour to the circle
  let η : I → I → ℝ := fun u t => (1 - (u : ℝ)) * (c.path i t).2 + u * (c'.path i t).2
  have hη : ∀ u t, η u t ∈ Icc (0 : ℝ) 1 := fun u t =>
    convex_Icc (0 : ℝ) 1 (c.mem i t).2 (c'.mem i t).2 (by linarith [u.2.2]) u.2.1 (by ring)
  have hη' : ∀ u t, t ≠ 0 → t ≠ 1 → η u t ∈ Ioo (0 : ℝ) 1 := fun u t a b =>
    convex_Ioo (0 : ℝ) 1 (c.height_mem i t a b) (c'.height_mem i t a b) (by linarith [u.2.2])
      u.2.1 (by ring)
  let φ : ℝ → I := fun y => projIcc 0 1 zero_le_one (min y (1 - y) / ε)
  have hφ : φ 0 = 0 ∧ φ 1 = 0 :=
    ⟨projIcc_of_le_left _ (by simp), projIcc_of_le_left _ (by simp)⟩
  have hφc : Continuous φ := continuous_projIcc.comp (by fun_prop)
  let P : I → I → Path ((p i, 0) : ℂ × ℝ) (p i, 1) := fun r u =>
    { toFun := fun t => (α (r * φ (η u t)), η u t)
      continuous_toFun := by fun_prop
      source' := by
        have e : η u 0 = 0 := by simp [η]
        simp [e, hφ.1, h0]
      target' := by
        have e : η u 1 = 1 := by simp [η]
        simp [e, hφ.2, h0] }
  let ins : ∀ r u : I, (∀ j t, ((D u).path j t).1 ∈ range α → r = 1) → Config p := fun r u hu =>
    insertStrand (P r u) (D u) (fun t => ⟨mem_closedBall_zero_iff.2 (hα _), hη u t⟩) (hη' u)
      fun j s t e => by
        have ex : α (r * φ (η u s)) = ((D u).path j t).1 := congrArg Prod.fst e
        have ey : η u s = ((D u).path j t).2 := congrArg Prod.snd e
        have hmem : ((D u).path j t).1 ∈ range α := ⟨_, ex⟩
        have h' : φ (η u s) = 1 :=
          projIcc_of_right_le _ ((one_le_div hε).2 (ey ▸ hεD u j t hmem))
        rw [hu j t hmem, h', mul_one] at ex
        exact absurd (ex ▸ h1) (hDn u j t).ne
  have hins : ∀ r u : I → I, Continuous r → Continuous u →
      ∀ hu : ∀ s j t, ((D (u s)).path j t).1 ∈ range α → r s = 1,
      (ins (r 0) (u 0) (hu 0)).Homotopic (ins (r 1) (u 1) (hu 1)) := fun r u hr hu' hu =>
    homotopic_of_family (fun s => ins (r s) (u s) (hu s)) <| Fin.forall_iff_succAbove i |>.2
      ⟨by
        simp only [ins, insertStrand, Fin.insertNth_apply_same]
        show Continuous fun z : I × I => (α (r z.1 * φ (η (u z.1) z.2)), η (u z.1) z.2)
        fun_prop,
      fun j => by
        simp only [ins, insertStrand, Fin.insertNth_apply_succAbove]
        exact (hDc j).comp ((hu'.comp continuous_fst).prodMk continuous_snd)⟩
  have hK0 : ∀ r : I, ∀ j t, ((D 0).path j t).1 ∈ range α → r = 1 := fun r j t hw => by
    rw [hD0] at hw
    exact absurd hw (hcK _ (Fin.succAbove_ne i j) t).2
  have hK1 : ∀ r : I, ∀ j t, ((D 1).path j t).1 ∈ range α → r = 1 := fun r j t hw => by
    rw [hD1] at hw
    exact absurd hw (hcK' _ (Fin.succAbove_ne i j) t).2
  have e0 : ins 0 0 (hK0 0) = c := Config.ext <| Fin.forall_iff_succAbove i |>.2
    ⟨fun t => Prod.ext (by simp [ins, insertStrand, P, h0, hci])
      (by simp [ins, insertStrand, P, η]),
      fun j t => by simp [ins, insertStrand, hD0, restrict]⟩
  have e1 : ins 0 1 (hK1 0) = c' := Config.ext <| Fin.forall_iff_succAbove i |>.2
    ⟨fun t => Prod.ext (by simp [ins, insertStrand, P, h0, hci'])
      (by simp [ins, insertStrand, P, η]),
      fun j t => by simp [ins, insertStrand, hD1, restrict]⟩
  have a := hins id (fun _ => 0) continuous_id continuous_const fun r => hK0 r
  have b := hins (fun _ => 1) id continuous_const continuous_id fun _ _ _ _ => rfl
  have d := hins id (fun _ => 1) continuous_id continuous_const fun r => hK1 r
  rw [← e0, ← e1]
  exact (a.trans b).trans d.symm

end Config

open DiscStringLink (openDisc IsEscapeArc HomotopyClass)

variable {n : ℕ} {p : Fin (n + 1) ↪ openDisc} {i : Fin (n + 1)} {α : C(I, ℂ)}

/-- A point of an escape arc lies in the closed disc. -/
theorem norm_le_one_of_isEscapeArc (hα : IsEscapeArc p i α) (t : I) : ‖α t‖ ≤ 1 := by
  rcases eq_or_ne t 1 with rfl | ht
  · exact hα.2.1.le
  · exact (hα.2.2.1 t ht).le

/-- At most one class arises from a given one by straight insertion along a given escape arc. -/
theorem eq_of_isStraightInsertion (hα : IsEscapeArc p i α)
    {τ : HomotopyClass (i.succAboveEmb.trans p)} {u u' : HomotopyClass p}
    (hu : HomotopyClass.IsStraightInsertion i α τ u)
    (hu' : HomotopyClass.IsStraightInsertion i α τ u') : u = u' := by
  obtain ⟨-, γ, hγ, hγK, rfl, hτ⟩ := hu
  obtain ⟨-, γ', hγ', hγK', rfl, hτ'⟩ := hu'
  refine HomotopyClass.mk_eq_mk_iff.2 (Config.homotopic_ofDisc_iff.1 ?_)
  refine Config.homotopic_of_insertion α hα.1 hα.2.1 (norm_le_one_of_isEscapeArc hα)
    hα.2.2.2.2 (fun t => hγ t) (fun t => hγ' t) (fun j hj t => ?_) (fun j hj t => ?_) ?_
  · exact ⟨mem_ball_zero_iff.1 (γ.strand j t).2, fun ⟨s, hs⟩ => hγK j hj t s hs.symm⟩
  · exact ⟨mem_ball_zero_iff.1 (γ'.strand j t).2, fun ⟨s, hs⟩ => hγK' j hj t s hs.symm⟩
  · exact Config.homotopic_ofDisc_iff.2 (HomotopyClass.mk_eq_mk_iff.1 (hτ.trans hτ'.symm))

end LinkHomotopy

end
