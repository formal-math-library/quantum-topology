/-
Families of strands that close up around the annulus, and the isotopies of links that they give.
-/
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.TangleClosure.ClosureMap
import Canon.Lemmas.Knot.TangleClosure.Curves
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Strand families and closed links

A strand family is a smooth family of `n` curves in `D × ℝ` that a shift of the parameter by `1`
carries into one another, raised by `1`.  Its image under the gluing map is a family of closed
curves.  A link with the points of the first member lifts to the strands, and so follows the
family by an annular isotopy, whatever the directions of its components.

## Main results

* `Knot.StrandFamily`: the families.
* `Knot.StrandFamily.exists_annularIsotopic`: the isotopy.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- A smooth family of `n` strands in `D × ℝ`, periodic up to a permutation and the shift of the
height by `1`, immersed, and embedded over one period. -/
structure StrandFamily (n : ℕ) where
  /-- The strand that continues a strand. -/
  next : Equiv.Perm (Fin n)
  /-- The strands at each time. -/
  curve : ℝ → Fin n → ℝ → ℂ × ℝ
  contDiff : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => curve p.1 i p.2
  curve_add_one : ∀ u i s, curve u i (s + 1) = ((curve u (next i) s).1, (curve u (next i) s).2 + 1)
  mem_disc : ∀ u i s, ‖(curve u i s).1‖ < 1
  deriv_ne_zero : ∀ u i s, deriv (curve u i) s ≠ 0
  height_mem : ∀ u i, ∀ s ∈ Ico (0 : ℝ) 1, (curve u i s).2 ∈ Ico (0 : ℝ) 1
  injective : ∀ u i j, ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1,
    curve u i s = curve u j s' → i = j ∧ s = s'

/-- Two reals give one point of the circle exactly when they differ by a whole number. -/
theorem coe_addCircle_one_eq_iff {x y : ℝ} :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) ↔ ∃ k : ℤ, x + k = y := by
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_one, eq_sub_iff_add_eq, add_comm x]

namespace StrandFamily

variable {n : ℕ} (E : StrandFamily n)

/-- The image of a strand in the thickened annulus. -/
def point (u : ℝ) (i : Fin n) (s : ℝ) : EuclideanSpace ℝ (Fin 3) := closureMap (E.curve u i s)

/-- The strand and the parameter in `[0, 1)` of a point. -/
def key (i : Fin n) (s : ℝ) : Fin n × ℝ := ((E.next ^ ⌊s⌋) i, Int.fract s)

/-- The points of the member at one time over one period. -/
def carrier (u : ℝ) : Set (ℂ × ℝ) := ⋃ i, E.curve u i '' Ico (0 : ℝ) 1

/-- Whole shifts of the parameter. -/
theorem curve_add_int (u : ℝ) (k : ℤ) : ∀ i s,
    E.curve u i (s + k) = ((E.curve u ((E.next ^ k) i) s).1,
      (E.curve u ((E.next ^ k) i) s).2 + k) := by
  induction k with
  | zero => intro i s; simp
  | succ k ih =>
    intro i s
    have hσ : (E.next ^ ((k : ℤ) + 1)) i = (E.next ^ (k : ℤ)) (E.next i) := by
      rw [zpow_add_one]; rfl
    rw [show s + (((k : ℤ) + 1 : ℤ) : ℝ) = s + ((k : ℤ) : ℝ) + 1 by push_cast; ring,
      E.curve_add_one, ih, hσ]
    exact Prod.ext rfl (by push_cast; ring)
  | pred k ih =>
    intro i s
    have hσ : (E.next ^ (-(k : ℤ) - 1)) i = (E.next ^ (-(k : ℤ))) (E.next.symm i) := by
      rw [zpow_sub_one]; rfl
    have h := E.curve_add_one u (E.next.symm i) (s + ((-(k : ℤ) - 1 : ℤ) : ℝ))
    rw [Equiv.apply_symm_apply, show s + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = s + ((-(k : ℤ) : ℤ) : ℝ)
      by push_cast; ring, ih (E.next.symm i) s] at h
    rw [hσ]
    refine Prod.ext (congrArg Prod.fst h).symm ?_
    have h2 := congrArg Prod.snd h
    simp only at h2 ⊢
    push_cast at h2 ⊢
    linarith

/-- A point is that of its strand and parameter over one period. -/
theorem point_eq_point_key (u : ℝ) (i : Fin n) (s : ℝ) :
    E.point u i s = E.point u (E.key i s).1 (E.key i s).2 := by
  have h := E.curve_add_int u ⌊s⌋ i (Int.fract s)
  rw [Int.fract_add_floor] at h
  simp only [point, key, h, closureMap_add_int]

/-- Whole shifts of the parameter of a point. -/
theorem point_add_int (u : ℝ) (i : Fin n) (s : ℝ) (k : ℤ) :
    E.point u i (s + k) = E.point u ((E.next ^ k) i) s := by
  simp only [point, E.curve_add_int, closureMap_add_int]

/-- Two points agree exactly when they have one strand and one parameter over one period. -/
theorem point_eq_iff (u : ℝ) (i j : Fin n) (s s' : ℝ) :
    E.point u i s = E.point u j s' ↔ E.key i s = E.key j s' := by
  refine ⟨fun h => ?_, fun h => by rw [E.point_eq_point_key, h, ← E.point_eq_point_key]⟩
  have hm : ∀ i s, Int.fract s ∈ Ico (0 : ℝ) 1 ∧ (E.key i s).2 = Int.fract s :=
    fun i s => ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, rfl⟩
  rw [E.point_eq_point_key u i, E.point_eq_point_key u j] at h
  have he := eq_of_closureMap_eq (E.mem_disc _ _ _) (E.mem_disc _ _ _)
    (E.height_mem _ _ _ (hm i s).1) (E.height_mem _ _ _ (hm j s').1) h
  obtain ⟨h1, h2⟩ := E.injective u _ _ _ (hm i s).1 _ (hm j s').1 he
  exact Prod.ext h1 h2

/-- The key of a parameter in `[0, 1)`. -/
theorem key_of_mem (i : Fin n) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : E.key i s = (i, s) := by
  simp [key, Int.floor_eq_zero_iff.2 hs, Int.fract_eq_self.2 hs]

/-- A parameter determines the strand of a point. -/
theorem eq_of_point_eq {u : ℝ} {i j : Fin n} {s : ℝ} (h : E.point u i s = E.point u j s) :
    i = j :=
  (E.next ^ ⌊s⌋).injective (congrArg Prod.fst ((E.point_eq_iff u i j s s).1 h))

/-- The images of the strands are smooth in both parameters. -/
theorem contDiff_point (i : Fin n) : ContDiff ℝ ∞ fun p : ℝ × ℝ => E.point p.1 i p.2 :=
  contDiff_closureMap.comp (E.contDiff i)

/-- A strand is smooth. -/
theorem contDiff_curve (u : ℝ) (i : Fin n) : ContDiff ℝ ∞ (E.curve u i) :=
  (E.contDiff i).comp (contDiff_const.prodMk contDiff_id)

/-- The images of the strands are immersed. -/
theorem deriv_point_ne_zero (u : ℝ) (i : Fin n) (s : ℝ) : deriv (E.point u i) s ≠ 0 :=
  deriv_closureMap_comp_ne_zero ((E.contDiff_curve u i).differentiable (by simp) s)
    (E.mem_disc u i s) (E.deriv_ne_zero u i s)

/-- The image of one member over one period is the set of all images of its strands. -/
theorem mem_image_carrier_iff {u : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ closureMap '' E.carrier u ↔ ∃ i s, E.point u i s = q := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, s, -, rfl⟩ := mem_iUnion.1 hp
    exact ⟨i, s, rfl⟩
  · rintro ⟨i, s, rfl⟩
    exact ⟨_, mem_iUnion.2 ⟨_, _, ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, rfl⟩,
      (E.point_eq_point_key u i s).symm⟩

variable {m : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- **Near one parameter, a curve on the closed strands is a smooth strand.** -/
theorem eventually_eq_point (hL : L.carrier = closureMap '' E.carrier 0) {j : Fin m} {t₀ s₀ : ℝ}
    {i₀ : Fin n} (h₀ : L j t₀ = E.point 0 i₀ s₀) :
    ∃ x : ℝ → ℝ, ContinuousAt x t₀ ∧ x t₀ = s₀ ∧ ∀ᶠ t in 𝓝 t₀, L j t = E.point 0 i₀ (x t) := by
  have he : ContDiff ℝ ∞ (E.point 0 i₀) :=
    (E.contDiff_point i₀).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨ρ, hρ, hρe⟩ := exists_leftInverse_curve he (E.deriv_point_ne_zero 0 i₀ s₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hρe
  set V : Set (Fin n × ℝ) := ⋃ k : ℤ, ({(E.next ^ k) i₀} : Set (Fin n)) ×ˢ
    {s : ℝ | dist (s + k) s₀ < δ} with hV
  have hVo : IsOpen V := isOpen_iUnion fun k => (isOpen_discrete _).prod
    (isOpen_lt ((continuous_id.add continuous_const).dist continuous_const) continuous_const)
  set K : Set (Fin n × ℝ) := (univ ×ˢ Icc (0 : ℝ) 1) \ V with hK
  have hKc : IsCompact K := (isCompact_univ.prod isCompact_Icc).diff hVo
  have hpc : Continuous fun p : Fin n × ℝ => E.point 0 p.1 p.2 :=
    continuous_prod_of_discrete_left.2 fun i =>
      ((E.contDiff_point i).continuous.comp (continuous_const.prodMk continuous_id))
  have hq : E.point 0 i₀ s₀ ∉ (fun p : Fin n × ℝ => E.point 0 p.1 p.2) '' K := by
    rintro ⟨⟨i, s⟩, hp, hps⟩
    refine hp.2 (mem_iUnion.2 ?_)
    have hkey := (E.point_eq_iff 0 i i₀ s s₀).1 hps
    refine ⟨⌊s₀⌋ - ⌊s⌋, ?_, ?_⟩
    · show i = (E.next ^ (⌊s₀⌋ - ⌊s⌋)) i₀
      have h1 : (E.next ^ ⌊s⌋) i = (E.next ^ ⌊s₀⌋) i₀ := congrArg Prod.fst hkey
      rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, ← h1, ← Equiv.Perm.mul_apply, ← zpow_add,
        neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    · show dist (s + ((⌊s₀⌋ - ⌊s⌋ : ℤ) : ℝ)) s₀ < δ
      have h2 : Int.fract s = Int.fract s₀ := congrArg Prod.snd hkey
      have : s + ((⌊s₀⌋ - ⌊s⌋ : ℤ) : ℝ) = s₀ := by
        push_cast
        linarith [Int.fract_add_floor s, Int.fract_add_floor s₀]
      rwa [this, dist_self]
  have hev : ∀ᶠ t in 𝓝 t₀, L j t ∉ (fun p : Fin n × ℝ => E.point 0 p.1 p.2) '' K :=
    (L.contDiff j).continuous.continuousAt.eventually
      ((hKc.image hpc).isClosed.isOpen_compl.mem_nhds (h₀ ▸ hq))
  refine ⟨fun t => ρ (L j t), ?_, ?_, ?_⟩
  · exact ContinuousAt.comp (g := ρ) (h₀ ▸ hρ.continuousAt) (L.contDiff j).continuous.continuousAt
  · show ρ (L j t₀) = s₀
    rw [h₀]
    exact hball (by simpa using hδ)
  · filter_upwards [hev] with t ht
    obtain ⟨p, hp, hpt⟩ : L j t ∈ closureMap '' E.carrier 0 :=
      hL ▸ mem_iUnion.2 ⟨j, t, rfl⟩
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
    have hsV : (i, s) ∈ V := by
      by_contra h
      exact ht ⟨(i, s), ⟨⟨mem_univ _, Ico_subset_Icc_self hs⟩, h⟩, hpt⟩
    obtain ⟨k, hi, hk⟩ := mem_iUnion.1 hsV
    have hx : L j t = E.point 0 i₀ (s + k) := by
      rw [E.point_add_int, ← (show i = (E.next ^ k) i₀ from hi)]
      exact hpt.symm
    rw [hx, hball hk]

/-- **The lift of a curve on the closed strands to one strand.** -/
theorem exists_lift (hL : L.carrier = closureMap '' E.carrier 0) (j : Fin m) :
    ∃ (r : Fin n) (S : ℝ → ℝ), ContDiff ℝ ∞ S ∧ (∀ t, deriv S t ≠ 0) ∧
      ∀ t, L j t = E.point 0 r (S t) := by
  have hex : ∀ t, ∃ i, ∃ s ∈ Ico (0 : ℝ) 1, E.point 0 i s = L j t := fun t => by
    obtain ⟨p, hp, hpt⟩ : L j t ∈ closureMap '' E.carrier 0 := hL ▸ mem_iUnion.2 ⟨j, t, rfl⟩
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
    exact ⟨i, s, hs, hpt⟩
  choose κi κs hκs hκ using hex
  set Θ : ℝ → AddCircle (1 : ℝ) := fun t => (κs t : AddCircle (1 : ℝ)) with hΘ
  -- where the curve is a strand, the circle parameter is that of the strand
  have hΘeq : ∀ t i x, L j t = E.point 0 i x → Θ t = (x : AddCircle (1 : ℝ)) := by
    intro t i x h
    have hk := (E.point_eq_iff 0 (κi t) i (κs t) x).1 ((hκ t).trans h)
    rw [E.key_of_mem _ (hκs t)] at hk
    show (κs t : AddCircle (1 : ℝ)) = x
    rw [show κs t = Int.fract x from congrArg Prod.snd hk]
    exact coe_addCircle_one_eq_iff.2 ⟨⌊x⌋, Int.fract_add_floor x⟩
  have hΘc : Continuous Θ := continuous_iff_continuousAt.2 fun t₀ => by
    obtain ⟨x, hx, hx0, hxe⟩ := E.eventually_eq_point hL (hκ t₀).symm
    have h : Θ =ᶠ[𝓝 t₀] fun t => (x t : AddCircle (1 : ℝ)) := hxe.mono fun t ht => hΘeq t _ _ ht
    exact ((AddCircle.isCoveringMap_coe (1 : ℝ)).continuous.continuousAt.comp hx).congr h.symm
  obtain ⟨S, ⟨-, hS⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨Θ, hΘc⟩ (0 : ℝ) (κs 0) rfl
  have hSt : ∀ t, (S t : AddCircle (1 : ℝ)) = Θ t := fun t => congrFun hS t
  -- the strand at the lifted parameter
  have hidx : ∀ t, ∃ i, L j t = E.point 0 i (S t) := fun t => by
    obtain ⟨k, hk⟩ := coe_addCircle_one_eq_iff.1 ((hSt t).symm)
    refine ⟨(E.next ^ (-k)) (κi t), ?_⟩
    rw [← hk, E.point_add_int, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel,
      zpow_zero, Equiv.Perm.one_apply, hκ]
  choose idx hidx using hidx
  have hloc : IsLocallyConstant idx := IsLocallyConstant.iff_eventually_eq _ |>.2 fun t₀ => by
    obtain ⟨x, hx, hx0, hxe⟩ := E.eventually_eq_point hL (hidx t₀)
    have hc : ContinuousAt (fun t => S t - x t) t₀ := S.continuous.continuousAt.sub hx
    have hsmall : ∀ᶠ t in 𝓝 t₀, |S t - x t| < 1 :=
      hc.abs.eventually (eventually_lt_nhds (by simp [hx0]))
    filter_upwards [hxe, hsmall] with t ht hlt
    obtain ⟨k, hk⟩ := coe_addCircle_one_eq_iff.1
      ((hSt t).trans (hΘeq t _ _ ht)).symm
    have hk0 : k = 0 := by
      rw [show S t - x t = (k : ℝ) by linarith] at hlt
      rw [← Int.abs_lt_one_iff]
      exact_mod_cast hlt
    rw [hk0, Int.cast_zero, add_zero] at hk
    exact E.eq_of_point_eq ((hidx t).symm.trans (ht.trans (by rw [← hk])))
  have hr : ∀ t, L j t = E.point 0 (idx 0) (S t) := fun t => by
    rw [hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ 0) (mem_univ t)]
    exact hidx t
  have he : ContDiff ℝ ∞ (E.point 0 (idx 0)) :=
    (E.contDiff_point _).comp (contDiff_const.prodMk contDiff_id)
  have hsm : ContDiff ℝ ∞ S := contDiffOn_univ.1 fun t _ =>
    contDiffWithinAt_of_comp_curve he (((L.contDiff j).contDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun t => (hr t).symm)).contDiffWithinAt) S.continuous.continuousWithinAt
      (mem_univ t) (E.deriv_point_ne_zero _ _ _)
  refine ⟨idx 0, S, hsm, fun t h0 => L.deriv_ne_zero j t ?_, hr⟩
  rw [show (L j : ℝ → EuclideanSpace ℝ (Fin 3)) = E.point 0 (idx 0) ∘ S from funext hr,
    deriv.scomp t (he.differentiable (by simp) _) (hsm.differentiable (by simp) t), h0, zero_smul]

/-- **A link on the first member follows the family.**  It is annularly isotopic to a link whose
components run along the strands of the member at time `1`. -/
theorem exists_annularIsotopic (hL : L.carrier = closureMap '' E.carrier 0) :
    ∃ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) (r : Fin m → Fin n)
      (S : Fin m → ℝ → ℝ), L.AnnularIsotopic K ∧ (∀ j, ContDiff ℝ ∞ (S j)) ∧
        (∀ j t, deriv (S j) t ≠ 0) ∧ (∀ j t, K j t = E.point 1 (r j) (S j t)) ∧
          K.carrier = closureMap '' E.carrier 1 := by
  choose r S hS hS' hLS using E.exists_lift hL
  have hinj : ∀ u i j t t', E.point u (r i) (S i t) = E.point u (r j) (S j t') →
      L i t = L j t' := fun u i j t t' h => by
    rw [hLS, hLS, E.point_eq_iff]
    exact (E.point_eq_iff u _ _ _ _).1 h
  have hsc : ∀ u j, ContDiff ℝ ∞ fun t => E.point u (r j) (S j t) := fun u j =>
    ((E.contDiff_point (r j)).comp (contDiff_const.prodMk contDiff_id)).comp (hS j)
  let F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m := fun u =>
    Link.ofContDiff (fun j t => E.point u (r j) (S j t)) (hsc u)
      (fun j t => by
        show E.point u (r j) (S j (t + 2 * Real.pi)) = E.point u (r j) (S j t)
        rw [E.point_eq_iff, ← E.point_eq_iff 0, ← hLS, ← hLS, L.periodic j t])
      (fun j t => by
        have he : ContDiff ℝ ∞ (E.point u (r j)) :=
          (E.contDiff_point (r j)).comp (contDiff_const.prodMk contDiff_id)
        rw [show (fun t => E.point u (r j) (S j t)) = E.point u (r j) ∘ S j from rfl,
          deriv.scomp t (he.differentiable (by simp) _) ((hS j).differentiable (by simp) t)]
        exact smul_ne_zero (hS' j t) (E.deriv_point_ne_zero _ _ _))
      (fun i j t t' h => L.injective (hinj u i j t t' h))
  refine ⟨F 1, r, S, ⟨1, F, fun j => Link.contMDiff_prod_iff_contDiff.2 ((E.contDiff_point (r j)).comp
      (contDiff_fst.prodMk ((hS j).comp contDiff_snd))), ?_, rfl,
      fun u j t => closureMap_mem_thickenedAnnulus (E.mem_disc _ _ _)⟩, hS, hS', fun j t => rfl, ?_⟩
  · exact Link.ext fun j t => (hLS j t).symm
  · refine Subset.antisymm ?_ fun q hq => ?_
    · refine iUnion_subset fun j => ?_
      rintro _ ⟨t, rfl⟩
      exact E.mem_image_carrier_iff.2 ⟨r j, S j t, rfl⟩
    · obtain ⟨i, s, rfl⟩ := E.mem_image_carrier_iff.1 hq
      obtain ⟨j, t, hjt⟩ := mem_iUnion.1 (hL ▸ E.mem_image_carrier_iff.2 ⟨i, s, rfl⟩ :
        E.point 0 i s ∈ L.carrier)
      refine mem_iUnion.2 ⟨j, t, ?_⟩
      show E.point 1 (r j) (S j t) = _
      rw [E.point_eq_iff, ← E.point_eq_iff 0, ← hLS]
      exact hjt

end StrandFamily

end Knot
