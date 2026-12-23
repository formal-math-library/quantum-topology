/-
Foams moved up and down along the verticals.
-/
import Canon.Lemmas.FloerLinks.FlatMap.Interpolate
import Canon.Lemmas.FoamCategories.Lasagna.FoamMapMoved
import Canon.Lemmas.FoamCategories.Lasagna.LocalPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamMapPoints
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sheared foams

A displacement along the verticals that is Lipschitz on each of them, vanishes outside a band of
the slab and is affine on every triangle of a foam moves it, if it is small enough, to a foam with
the same map.

* `FloerLinks.shear`: the move.
* `FloerLinks.eventually_exists_sheared`: the moved foam.
-/

namespace FloerLinks

open GlFoam GlFoam.Triangulation FoamCat Set Filter
open scoped Topology

/-- Space moved along the verticals by `s` times `Δ`. -/
def shear (Δ : Space → ℝ) (s : ℝ) (x : Space) : Space := (x.1, x.2 + s * Δ x)

/-- The displacement vanishes outside the band and is Lipschitz along the verticals. -/
structure IsBandShift (Δ : Space → ℝ) (K : ℝ) : Prop where
  /-- It vanishes outside the band. -/
  eq_zero : ∀ x, x.2 ∉ Ioo (1 / 2 : ℝ) (3 / 4) → Δ x = 0
  /-- It is Lipschitz along the verticals. -/
  lipschitz : ∀ q z z', |Δ (q, z) - Δ (q, z')| ≤ K * |z - z'|

variable {Δ : Space → ℝ} {K s : ℝ}

theorem IsBandShift.shear_eq_self (h : IsBandShift Δ K) {x : Space}
    (hx : x.2 ≤ 1 / 2 ∨ 3 / 4 ≤ x.2) : shear Δ s x = x := by
  rw [shear, h.eq_zero x fun hm => hx.elim (not_le.2 hm.1) (not_le.2 hm.2), mul_zero, add_zero]

theorem IsBandShift.strictMono (h : IsBandShift Δ K) (hs : |s| * K < 1) (q : ℝ × ℝ) :
    StrictMono fun z => z + s * Δ (q, z) := fun z z' hz => by
  have h₁ : |s * (Δ (q, z) - Δ (q, z'))| ≤ |s| * (K * |z - z'|) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.lipschitz q z z') (abs_nonneg s)
  have h₂ : |s| * (K * |z - z'|) < |z - z'| := by
    rw [← mul_assoc]
    exact mul_lt_of_lt_one_left (abs_pos.2 (sub_ne_zero.2 hz.ne)) hs
  rw [abs_of_neg (sub_neg.2 hz)] at h₁ h₂
  show z + _ < z' + _
  linarith [le_abs_self (s * (Δ (q, z) - Δ (q, z')))]

theorem IsBandShift.continuous (h : IsBandShift Δ K) (q : ℝ × ℝ) :
    Continuous fun z => z + s * Δ (q, z) := by
  refine continuous_id.add (continuous_const.mul
    (LipschitzWith.of_dist_le' (K := K) fun z z' => ?_).continuous)
  exact h.lipschitz q z z'

theorem IsBandShift.shear_injective (h : IsBandShift Δ K) (hs : |s| * K < 1) :
    Function.Injective (shear Δ s) := by
  rintro ⟨q, z⟩ ⟨q', z'⟩ e
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  exact Prod.ext rfl ((h.strictMono hs q).injective e)

theorem IsBandShift.shear_surjective (h : IsBandShift Δ K) :
    Function.Surjective (shear Δ s) := by
  rintro ⟨q, y⟩
  rcases le_or_gt y (1 / 2) with hy | hy
  · exact ⟨(q, y), h.shear_eq_self (Or.inl hy)⟩
  rcases le_or_gt (3 / 4) y with hy' | hy'
  · exact ⟨(q, y), h.shear_eq_self (Or.inr hy')⟩
  have e₀ : (1 / 2 : ℝ) + s * Δ (q, 1 / 2) = 1 / 2 := by
    rw [h.eq_zero _ fun hm => hm.1.ne rfl, mul_zero, add_zero]
  have e₁ : (3 / 4 : ℝ) + s * Δ (q, 3 / 4) = 3 / 4 := by
    rw [h.eq_zero _ fun hm => hm.2.ne rfl, mul_zero, add_zero]
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num)
    (h.continuous q (s := s)).continuousOn (show y ∈ Icc _ _ by
      simp only [e₀, e₁]; exact ⟨hy.le, hy'.le⟩)
  exact ⟨(q, z), Prod.ext rfl hz⟩

/-- Being met in an order about a direction persists under small linear moves. -/
theorem eventually_leftHandOrder_line (d u v w d' u' v' w' : Space) (h : LeftHandOrder d u v w) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      LeftHandOrder (d + s • d') (u + s • u') (v + s • v') (w + s • w') := by
  let S : Set ℝ := {s | LeftHandOrder (d + s • d') (u + s • u') (v + s • v') (w + s • w')}
  have hopen : IsOpen S := by
    simp only [S, LeftHandOrder, RightHandOrder, det3, ofPred_or, ofPred_and]
    refine ((isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_)).union
      (((isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_)).union
        ((isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_))) <;> fun_prop
  exact hopen.mem_nhds (show (0 : ℝ) ∈ S by simpa [S] using h)

/-- The displacement is affine on the triangles of the foam. -/
def IsAffineOn {Γ Γ' : PlaneWeb} (Δ : Space → ℝ) (W : FoamBetween Γ Γ') : Prop :=
  ∀ t (w : Fin 3 → ℝ), (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
    Δ (∑ k, w k • W.vertex t k) = ∑ k, w k * Δ (W.vertex t k)

/-- **The moved foam.** -/
theorem eventually_exists_sheared {Γ Γ' : PlaneWeb} {W : FoamBetween Γ Γ'}
    (hW : IsUndecorated W) (h : IsBandShift Δ K) (haff : IsAffineOn Δ W)
    (hlow : ∀ t k, (W.vertex t k).2 = 0 → ∀ l, (W.vertex t l).2 ≤ 1 / 2)
    (hhigh : ∀ t k, (W.vertex t k).2 = 1 → ∀ l, 3 / 4 ≤ (W.vertex t l).2) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∃ W' : FoamBetween Γ Γ', IsUndecorated W' ∧
      (∀ N, StateSpace.foamMap N ℤ W' = StateSpace.foamMap N ℤ W) ∧
      foamSupport W' = shear Δ s '' foamSupport W ∧
      (∀ U, localPieces U W' = (fun p => (shear Δ s ∘ p.1, p.2)) '' localPieces U W) ∧
      ∀ U, Convex ℝ U → IsWallsOutside U W → (∀ x : Space, x.1 ∈ webSupport Γ \ interior U → Δ x = 0) →
        IsWallsOutside U W' := by
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), |s| * K < 1 :=
    (isOpen_lt ((continuous_abs).mul continuous_const) continuous_const).mem_nhds (by simp)
  let d : Space → Space := fun x => ((0, 0), Δ x)
  have hd : ∀ s x, shear Δ s x = x + s • d x := fun s x => by
    simp [shear, d, Prod.ext_iff]
  have horder : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ a, IsThick W.vertex W.prev a →
      LeftHandOrder (shear Δ s (tail W.vertex a) - shear Δ s (head W.vertex a))
        (shear Δ s (W.vertex a.1 (a.2 + 2)) - shear Δ s (head W.vertex a))
        (shear Δ s (W.vertex (W.prev (W.prev a)).1 ((W.prev (W.prev a)).2 + 2)) -
          shear Δ s (head W.vertex a))
        (shear Δ s (W.vertex (W.prev a).1 ((W.prev a).2 + 2)) - shear Δ s (head W.vertex a)) := by
    refine eventually_all.2 fun a => ?_
    by_cases ha : IsThick W.vertex W.prev a
    · filter_upwards [eventually_leftHandOrder_line _ _ _ _
        (d (tail W.vertex a) - d (head W.vertex a))
        (d (W.vertex a.1 (a.2 + 2)) - d (head W.vertex a))
        (d (W.vertex (W.prev (W.prev a)).1 ((W.prev (W.prev a)).2 + 2)) - d (head W.vertex a))
        (d (W.vertex (W.prev a).1 ((W.prev a).2 + 2)) - d (head W.vertex a))
        (W.embedded.2.2.2 a ha)] with s hs _
      simpa only [hd, id_eq, smul_sub, add_sub_add_comm] using hs
    · exact Eventually.of_forall fun s h' => absurd h' ha
  filter_upwards [hsmall, horder] with s hs hs'
  set g := shear Δ s with hg
  have hinj : Function.Injective g := h.shear_injective hs
  have hgaff : ∀ t (w : Fin 3 → ℝ), (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
      g (∑ k, w k • W.vertex t k) = ∑ k, w k • g (W.vertex t k) := fun t w h₀ h₁ => by
    simp only [hg, hd, smul_add, Finset.sum_add_distrib, smul_comm _ s, ← Finset.smul_sum]
    congr 2
    simp [d, haff t w h₀ h₁, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  have hfix : ∀ {x : Space}, x.2 ≤ 1 / 2 ∨ 3 / 4 ≤ x.2 → g x = x := h.shear_eq_self
  have hheight : ∀ {x : Space}, x.2 ∈ Icc (0 : ℝ) 1 → (g x).2 ∈ Icc (0 : ℝ) 1 := by
    rintro ⟨q, z⟩ ⟨h₀, h₁⟩
    have e₀ : g (q, 0) = (q, 0) := hfix (Or.inl (by norm_num))
    have e₁ : g (q, 1) = (q, 1) := hfix (Or.inr (by norm_num))
    exact ⟨(congrArg Prod.snd e₀).ge.trans ((h.strictMono hs q).monotone h₀),
      ((h.strictMono hs q).monotone h₁).trans (congrArg Prod.snd e₁).le⟩
  have hplane : ∀ (t : Fin W.numTriangles) k (c : ℝ), c = 0 ∨ c = 1 →
      ((g (W.vertex t k)).2 = c ↔ (W.vertex t k).2 = c) := fun t k c hc => by
    have hq : g ((W.vertex t k).1, c) = ((W.vertex t k).1, c) := hfix (hc.imp
      (fun e => show c ≤ _ by rw [e]; norm_num) fun e => show _ ≤ c by rw [e]; norm_num)
    refine ⟨fun e => ?_, fun e => ?_⟩
    · exact congrArg Prod.snd
        (hinj ((Prod.ext rfl e : g (W.vertex t k) = ((W.vertex t k).1, c)).trans hq.symm))
    · have e' : W.vertex t k = ((W.vertex t k).1, c) := Prod.ext rfl e
      rw [e', hq]
  have hcollar : ∀ t k, (W.vertex t k).2 = 0 ∨ (W.vertex t k).2 = 1 →
      g ∘ W.vertex t = W.vertex t := fun t k hk => funext fun l =>
    hfix (hk.imp (fun e => hlow t k e l) fun e => hhigh t k e l)
  let W' : FoamBetween Γ Γ' :=
    { toFoam := W.toFoam.mapPoints hinj
      decoration := fun _ => 1
      embedded := by
        refine ⟨Function.injective_id.injOn, fun t => ?_, fun t t' => ?_, fun a ha => ?_⟩
        · show AffineIndependent ℝ (g ∘ W.vertex t)
          exact affineIndependent_image (v := W.vertex t) (W.embedded.2.1 t) hinj (hgaff t)
        · simp only [Function.id_comp, image_id]
          show convexHull ℝ (range (g ∘ W.vertex t)) ∩ convexHull ℝ (range (g ∘ W.vertex t')) ⊆ _
          exact inter_image hinj (hgaff t) (hgaff t') (by simpa using W.embedded.2.2.1 t t')
        · exact hs' a ((isThick_comp hinj W.prev a).1 ha)
      mem_slab := fun v hv => by
        obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
        exact hheight (W.mem_slab _ (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩))
      lower_collar := by
        obtain ⟨ε, hε, fan, hfan, hfan'⟩ := W.lower_collar
        refine ⟨ε, hε, fan, fun e j => ⟨(hfan e j).1, ?_⟩, fun t k hk =>
          hfan' t k ((hplane t k 0 (Or.inl rfl)).1 hk)⟩
        obtain ⟨r, hr⟩ := (hfan e j).2
        refine ⟨r, fun k => ?_⟩
        show g (W.vertex _ _) = _
        rw [← hr k]
        refine hfix (Or.inl ?_)
        have hε2 : ε ≤ 1 / 2 := by
          obtain ⟨r₁, hr₁⟩ := (hfan e 1).2
          have := hlow _ (0 + r₁) (by rw [hr₁ 0]; rfl) (1 + r₁)
          rwa [hr₁ 1] at this
        rw [hr k]
        rcases collarFan_cases (Γ.head e) (Γ.tail e) 0 ε j k with ⟨-, e₀ | e₀⟩ | e₀ <;>
          rw [e₀] <;> linarith [hε.1]
      upper_collar := by
        obtain ⟨ε, hε, fan, hfan, hfan'⟩ := W.upper_collar
        refine ⟨ε, hε, fan, fun e j => ⟨(hfan e j).1, ?_⟩, fun t k hk =>
          hfan' t k ((hplane t k 1 (Or.inr rfl)).1 hk)⟩
        obtain ⟨r, hr⟩ := (hfan e j).2
        refine ⟨r, fun k => ?_⟩
        show g (W.vertex _ _) = _
        rw [← hr k]
        refine hfix (Or.inr ?_)
        have hε2 : 3 / 4 ≤ 1 - ε := by
          obtain ⟨r₁, hr₁⟩ := (hfan e 1).2
          have := hhigh _ (0 + r₁) (by rw [hr₁ 0]; rfl) (1 + r₁)
          rwa [hr₁ 1] at this
        rw [hr k]
        rcases collarFan_cases (Γ'.tail e) (Γ'.head e) 1 (1 - ε) j k with ⟨-, e₀ | e₀⟩ | e₀ <;>
          rw [e₀] <;> linarith [hε.1]
      boundary_mem_planes := fun a ha => by
        refine (W.boundary_mem_planes a ((congrArg Finset.card
          (sidesAlong_comp hinj a).symm).trans ha)).imp (fun e => ?_) fun e => ?_ <;>
          exact ⟨(hplane _ _ _ (by simp)).2 e.1, (hplane _ _ _ (by simp)).2 e.2⟩ }
  refine ⟨W', fun _ => rfl, fun N => ?_, ?_, fun U => ?_, fun U hU hWU hΔU => ⟨fun t ht => ?_, ?_⟩⟩
  · refine (foamMap_eq_of_relabelling (Equiv.ofBijective g ⟨hinj, h.shear_surjective⟩)
      (fun v hv => hfix (hv.imp (fun e => e.trans (by norm_num)) fun e => le_trans (by norm_num) e))
      (W := W) (W' := W') (W.toFoam.mapPointsRelabelling hinj) (fun _ _ => rfl) fun c => ?_).symm
    exact (Finset.prod_eq_one fun _ _ => map_one _).trans
      (Finset.prod_eq_one fun f _ => by rw [hW f]; exact map_one _).symm
  · simp only [foamSupport, image_iUnion]
    exact iUnion_congr fun t => convexHull_range_image (hgaff t)
  · ext p
    constructor
    · rintro ⟨t, r, hall, h₁, h₂⟩
      exact ⟨(fun i => W.vertex t (i + r), W.thickness (W.toFoam.facet t)),
        ⟨t, r, hall, rfl, rfl⟩, Prod.ext h₁.symm h₂.symm⟩
    · rintro ⟨q, ⟨t, r, hall, h₁, h₂⟩, rfl⟩
      refine ⟨t, r, hall, ?_, h₂⟩
      show g ∘ q.1 = _
      rw [h₁]
      rfl
  · obtain ⟨i, hi⟩ := ht
    have hsub := hWU.subset_walls t ⟨i, hi⟩
    have hid : g ∘ W.vertex t = W.vertex t := funext fun l => by
      show shear Δ s _ = _
      obtain ⟨hl, hl'⟩ := (hsub (subset_convexHull ℝ _ ⟨l, rfl⟩)).1
      obtain ⟨_, ⟨e, -, rfl⟩, he⟩ := mem_iUnion₂.1 hl
      rw [shear, hΔU _ ⟨mem_iUnion.2 ⟨e, he⟩, hl'⟩, mul_zero, add_zero]
    show convexHull ℝ (range (g ∘ W.vertex t)) ⊆ _
    rw [hid]
    exact hsub
  · rintro ⟨q, z⟩ hx
    obtain ⟨t, ht⟩ := mem_iUnion.1 (hWU.walls_subset hx)
    refine mem_iUnion.2 ⟨t, ?_⟩
    show _ ∈ convexHull ℝ (range (g ∘ W.vertex t))
    rw [convexHull_range_image (hgaff t)]
    refine ⟨(q, z), ht, Prod.ext rfl ?_⟩
    show z + s * Δ (q, z) = z
    rw [hΔU _ ⟨hx.1.1, fun hi => hx.1.2 (interior_subset hi)⟩, mul_zero, add_zero]

end FloerLinks
