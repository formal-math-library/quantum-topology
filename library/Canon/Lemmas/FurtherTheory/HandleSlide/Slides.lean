/-
Slides of the handles of a surface exist, and homotopic ones have equivalent mapping cylinders.
-/
import Canon.Lemmas.FurtherTheory.HandleSlide.Moves
import Canon.Lemmas.FurtherTheory.HandleSlide.Places
import Canon.Lemmas.FurtherTheory.HandleSlide.Translations

/-!
# Slides of handles along paths of places

The handles of `F_n` slide along a path of places in which they stay apart.  Two slides along paths
with the same ends have equivalent mapping cylinders, when no handle passes behind one of a later
block.

## Main definitions

* `FurtherTheory.SlidesAlong P φ`: the homeomorphism `φ` slides the handles along the places `P`.

## Main results

* `FurtherTheory.exists_slidesAlong`: existence.
* `FurtherTheory.SlidesAlong.equivalent`: uniqueness.
-/

open FiniteTypeFoundations Function Set
open scoped unitInterval

noncomputable section

namespace FurtherTheory

variable {n : ℕ} {π : Equiv.Perm (Fin n)}

/-- The inverses of a continuous family of bijections of the plane which are constant far out form a
continuous family. -/
theorem exists_inverseFamily (G : C(I × (ℝ × ℝ), ℝ × ℝ)) (hb : ∀ τ, Bijective fun p => G (τ, p))
    (ho : ∀ τ p, 1 ≤ ‖p‖ → G (τ, p) = p) :
    ∃ G' : C(I × (ℝ × ℝ), ℝ × ℝ), ∀ τ p, G' (τ, G (τ, p)) = p := by
  let T : I × (ℝ × ℝ) → I × (ℝ × ℝ) := fun z => (z.1, G z)
  have hT : Continuous T := continuous_fst.prodMk G.continuous
  have hTb : Bijective T := ⟨fun ⟨τ, p⟩ ⟨τ', p'⟩ e => by
    obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
    exact Prod.ext rfl ((hb τ).1 e), fun z => ((hb z.1).2 z.2).imp' (Prod.mk z.1)
      fun p e => Prod.ext rfl e⟩
  have hc : IsClosedMap T := fun C hC => by
    have e : T '' C = T '' (C ∩ univ ×ˢ Metric.closedBall 0 1) ∪ C ∩ {z | 1 ≤ ‖z.2‖} := by
      refine Subset.antisymm ?_ (union_subset (image_mono inter_subset_left) fun z hz =>
        ⟨z, hz.1, Prod.ext rfl (ho z.1 z.2 hz.2)⟩)
      rintro _ ⟨z, hz, rfl⟩
      rcases le_total ‖z.2‖ 1 with h | h
      · exact Or.inl ⟨z, ⟨hz, trivial, mem_closedBall_zero_iff.2 h⟩, rfl⟩
      · rw [show T z = z from Prod.ext rfl (ho z.1 z.2 h)]
        exact Or.inr ⟨hz, h⟩
    rw [e]
    exact (((isCompact_univ.prod (isCompact_closedBall _ _)).inter_left hC).image hT).isClosed.union
      (hC.inter (isClosed_le continuous_const (by fun_prop)))
  let F := (Equiv.ofBijective T hTb).toHomeomorphOfContinuousClosed hT hc
  exact ⟨⟨fun z => (F.symm z).2, by fun_prop⟩,
    fun τ p => congrArg Prod.snd (F.symm_apply_apply (τ, p))⟩

/-- The homeomorphism `φ` of `F_n` slides the handles along the path `P` of places.  This is
`SlidesHandles` with the places of the handles for their displacements. -/
def SlidesAlong (P : I → Fin n → ℝ × ℝ) (φ : standardSurface n ≃ₜ standardSurface n) : Prop :=
  ∃ Φ : C(I × (ℝ × ℝ), ℝ × ℝ), (∀ τ, MovesHandles (P τ) fun p => Φ (τ, p)) ∧
    (∀ p, Φ (0, p) = p) ∧ ∀ q : standardSurface n, (φ q : Space) = onSurface (fun p => Φ (1, p)) q

variable {P P' : I → Fin n → ℝ × ℝ} {φ φ' : standardSurface n ≃ₜ standardSurface n}

theorem slidesHandles_iff {d : Fin n → I → ℝ × ℝ} :
    SlidesHandles d φ ↔ SlidesAlong (fun τ i => ((i : ℕ) + (d i τ).1, (d i τ).2)) φ := by
  simp only [SlidesAlong, MovesHandles, footShift, add_sub_cancel_left]
  exact ⟨fun ⟨Φ, hb, h0, ho, hm, h1⟩ => ⟨Φ, fun τ => ⟨hb τ, ho τ, hm τ⟩, h0, h1⟩,
    fun ⟨Φ, h, h0, h1⟩ => ⟨Φ, fun τ => (h τ).1, h0, fun τ => (h τ).2.1, fun τ => (h τ).2.2, h1⟩⟩

/-- A slide of handles fixes the rim. -/
theorem SlidesAlong.fixesRim (h : SlidesAlong P φ) : FixesRim φ := fun x hx => by
  obtain ⟨Φ, h, -, h1⟩ := h
  exact Subtype.ext ((h1 x).trans (onSurface_eq_self ((h 1).2.1 _ hx.ge)))

/-- The region of a handle is not empty. -/
theorem exists_mem_footRegion (i : Fin n) : ∃ p, p ∈ footRegion n i := by
  refine ⟨(2 / ((n : ℝ) + 1) * ((i : ℕ) + 1) - 1, 0), (congrArg abs ?_).trans_le
    (abs_zero.trans_le (by norm_num)), by norm_num⟩
  show ((n : ℝ) + 1) / 2 * (2 / ((n : ℝ) + 1) * ((i : ℕ) + 1) - 1 + 1) - ((i : ℕ) + 1) = 0
  field_simp
  ring

/-- The places of the handles are determined by the map. -/
theorem MovesHandles.place_eq {P : Fin n → ℝ × ℝ} {f : ℝ × ℝ → ℝ × ℝ} (h : MovesHandles P f)
    {i : Fin n} {p : ℝ × ℝ} (hp : p ∈ footRegion n i) :
    P i = ((i : ℕ) + ((n : ℝ) + 1) / 2 * ((f p).1 - p.1), (f p).2 - p.2) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [h.2.2 i p hp]
  refine Prod.ext ?_ (add_sub_cancel_left _ _).symm
  show _ = ((i : ℕ) : ℝ) + ((n : ℝ) + 1) / 2 *
    (p.1 + 2 / ((n : ℝ) + 1) * ((P i).1 - (i : ℕ)) - p.1)
  field_simp
  ring

/-- Slides of handles have continuous paths, which start at the standard places. -/
theorem SlidesAlong.continuous (h : SlidesAlong P φ) :
    Continuous P ∧ P 0 = rowPlaces (Equiv.refl _) := by
  obtain ⟨Φ, h, h0, -⟩ := h
  choose p hp using exists_mem_footRegion (n := n)
  refine ⟨continuous_pi fun i => ?_, funext fun i => ?_⟩
  · simp only [fun τ => (h τ).place_eq (hp i)]
    fun_prop
  · rw [(h 0).place_eq (hp i), h0]
    simp [rowPlaces]

/-- A lower bound for the distance of the feet of handles at the places `x` and `y`. -/
def footGap (n : ℕ) (x y : ℝ × ℝ) : ℝ :=
  max (2 / ((n : ℝ) + 1) * (|x.1 - y.1| - 5 / 6)) (|x.2 - y.2| - 1 / 3)

theorem footGap_pos {b : Fin n → ℤ} {P : Fin n → ℝ × ℝ} (hP : P ∈ blockPlaces b) {i j : Fin n}
    (hij : i ≠ j) : 0 < footGap n (P i) (P j) := by
  have hn : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  refine lt_max_iff.2 (Or.imp (fun h => mul_pos hn (sub_pos.2 h)) (fun h => sub_pos.2 h) ?_)
  rcases lt_or_gt_of_ne hij with h | h <;> rcases hP.2 _ _ h with h' | ⟨-, h' | h'⟩
  · exact Or.inl (h'.trans_le ((le_abs_self _).trans_eq (abs_sub_comm _ _)))
  · exact Or.inl (h'.trans_le (le_abs_self _))
  · exact Or.inr (h'.trans_le ((le_abs_self _).trans_eq (abs_sub_comm _ _)))
  · exact Or.inl (h'.trans_le (le_abs_self _))
  · exact Or.inl (h'.trans_le ((le_abs_self _).trans_eq (abs_sub_comm _ _)))
  · exact Or.inr (h'.trans_le (le_abs_self _))

/-- The first coordinate of a foot, in the stretched coordinate. -/
theorem abs_stretch_le {i : Fin n} {p : ℝ × ℝ} (hp : p ∈ footRegion n i) (x : ℝ × ℝ) :
    |((n : ℝ) + 1) / 2 * ((p + footShift i x).1 + 1) - (x.1 + 1)| ≤ 5 / 12 := by
  refine (congrArg abs ?_).trans_le hp.1
  show ((n : ℝ) + 1) / 2 * (p.1 + 2 / ((n : ℝ) + 1) * (x.1 - (i : ℕ)) + 1) - (x.1 + 1) =
    ((n : ℝ) + 1) / 2 * (p.1 + 1) - ((i : ℕ) + 1)
  field_simp
  ring

theorem footGap_le_dist {i j : Fin n} {p q : ℝ × ℝ} (hp : p ∈ footRegion n i)
    (hq : q ∈ footRegion n j) (x y : ℝ × ℝ) :
    footGap n x y ≤ dist (p + footShift i x) (q + footShift j y) := by
  have h1 := abs_stretch_le hp x
  have h2 := abs_stretch_le hq y
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine max_le_max ?_ ?_
  · rw [Real.dist_eq, div_mul_eq_mul_div, div_le_iff₀ hn]
    have h3 : |x.1 - y.1| ≤ |((n : ℝ) + 1) / 2 * ((p + footShift i x).1 - (q + footShift j y).1)| +
        5 / 6 := by
      rw [abs_le] at h1 h2
      have h5 := abs_le.1 (le_refl
        |((n : ℝ) + 1) / 2 * ((p + footShift i x).1 - (q + footShift j y).1)|)
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / 2)] at h3
    linarith
  · have h3 := abs_le.1 hp.2
    have h4 := abs_le.1 hq.2
    show |x.2 - y.2| - 1 / 3 ≤ |p.2 + x.2 - (q.2 + y.2)|
    rw [sub_le_iff_le_add, abs_le]
    have h5 := abs_le.1 (le_refl |p.2 + x.2 - (q.2 + y.2)|)
    constructor <;> linarith

theorem norm_add_footShift_le {b : Fin n → ℤ} {P : Fin n → ℝ × ℝ} (hP : P ∈ blockPlaces b)
    {i : Fin n} {p : ℝ × ℝ} (hp : p ∈ footRegion n i) :
    ‖p + footShift i (P i)‖ ≤ 1 - 1 / (3 * ((n : ℝ) + 1)) := by
  have h1 := abs_le.1 (abs_stretch_le hp (P i))
  have h2 := (hP.1 i).1
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine max_le ?_ ?_
  · have h3 : ((n : ℝ) + 1) * |(p + footShift i (P i)).1| ≤ (n : ℝ) + 1 - 1 / 3 := by
      rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, abs_le]
      constructor <;> linarith [h2.1, h2.2]
    rw [Real.norm_eq_abs, ← mul_le_mul_iff_right₀ hn]
    refine h3.trans_eq ?_
    field_simp
  · have h3 := abs_le.1 hp.2
    have h4 := abs_le.1 (hP.1 i).2
    have h5 : 1 / (3 * ((n : ℝ) + 1)) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    refine (abs_le.2 ⟨?_, ?_⟩).trans (by linarith : (2 : ℝ) / 3 ≤ _)
    · show -(2 / 3) ≤ p.2 + (P i).2
      linarith
    · show p.2 + (P i).2 ≤ 2 / 3
      linarith

/-- **Slides of handles exist** along families of paths. -/
theorem exists_slideFamily {b : Fin n → ℤ} (u : C(I × I, blockPlaces b))
    (hu : ∀ s i, (u (s, 0) : Fin n → ℝ × ℝ) i = (((i : ℕ) : ℝ), 0)) :
    ∃ Φ : C((I × I) × (ℝ × ℝ), ℝ × ℝ), (∀ x, MovesHandles (u x : Fin n → ℝ × ℝ) fun p => Φ (x, p)) ∧
      ∀ s p, Φ ((s, 0), p) = p := by
  have hc : ∀ i, Continuous fun x => (u x : Fin n → ℝ × ℝ) i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp u.continuous)
  have hgap : ∀ i j, i ≠ j → ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), ∀ x : I × I,
      δ ≤ footGap n ((u x : Fin n → ℝ × ℝ) i) ((u x : Fin n → ℝ × ℝ) j) := fun i j hij => by
    have hg : Continuous fun x =>
        footGap n ((u x : Fin n → ℝ × ℝ) i) ((u x : Fin n → ℝ × ℝ) j) := by
      have := hc i
      have := hc j
      unfold footGap
      fun_prop
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hg.continuousOn
    filter_upwards [Ioc_mem_nhdsGT (footGap_pos (u x).2 hij)] with δ hδ y
    exact hδ.2.trans (hx (mem_univ y))
  obtain ⟨δ, h1, h2, hδ⟩ := ((Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
    Filter.eventually_imp_distrib_left.2 (hgap i j)).and
      (Ioc_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (3 * ((n : ℝ) + 1))))).exists
  have hv : Continuous fun x i => footShift i ((u x : Fin n → ℝ × ℝ) i) := continuous_pi fun i =>
    ((continuous_const.mul ((hc i).fst.sub continuous_const)).prodMk (hc i).snd)
  obtain ⟨Φ, hb, h0, ho, hm⟩ := exists_translationFamily (R := footRegion n) (O := {p | ‖p‖ < 1})
    exists_mem_footRegion h2 ⟨_, hv⟩ (fun s => funext fun i => by simp [footShift, hu])
    (fun x i j hij p hp q hq => (h1 i j hij x).trans (footGap_le_dist hp hq _ _))
    fun x i p hp q hq => hδ.trans (by
      have h3 := norm_add_footShift_le (u x).2 hp
      have h4 : 1 ≤ ‖q‖ := not_lt.1 hq
      have h5 := norm_sub_norm_le q (p + footShift i ((u x : Fin n → ℝ × ℝ) i))
      rw [dist_comm, dist_eq_norm]
      exact le_trans (by linarith) h5)
  exact ⟨Φ, fun x => ⟨hb x, fun p hp => ho x p hp.not_gt, hm x⟩, h0⟩

/-- **Slides of handles exist.** -/
theorem exists_slidesAlong {b : Fin n → ℤ} (hP : Continuous P) (hb : ∀ τ, P τ ∈ blockPlaces b)
    (h0 : P 0 = rowPlaces (Equiv.refl _)) (h1 : P 1 = rowPlaces π) : ∃ φ, SlidesAlong P φ := by
  obtain ⟨Φ, hΦ, hΦ0⟩ := exists_slideFamily ⟨fun x => ⟨P x.2, hb x.2⟩, by fun_prop⟩
    fun _ i => congrFun h0 i
  have hΦ1 : MovesHandles (P 1) fun p => Φ ((0, 1), p) := hΦ (0, 1)
  rw [h1] at hΦ1
  obtain ⟨φ, -, hφ⟩ := exists_surfaceHomeomorph ⟨fun p => Φ ((0, 1), p), by fun_prop⟩ hΦ1
  exact ⟨φ, ⟨fun z => Φ ((0, z.1), z.2), by fun_prop⟩, fun τ => hΦ (0, τ), hΦ0 0, hφ⟩

/-- Two slides along the same path have equivalent mapping cylinders. -/
theorem SlidesAlong.equivalent_of_samePath (h : SlidesAlong P φ) (h' : SlidesAlong P φ')
    (hP : P 1 = rowPlaces π) :
    (Cobordism.mappingCylinder φ.symm h.fixesRim.symm).Equivalent
      (Cobordism.mappingCylinder φ'.symm h'.fixesRim.symm) := by
  have hφ := h.fixesRim
  have hφ' := h'.fixesRim
  obtain ⟨Φ, hΦ, hΦ0, h⟩ := h
  obtain ⟨Ψ, hΨ, hΨ0, h'⟩ := h'
  obtain ⟨G, hG⟩ := exists_inverseFamily Φ (fun τ => (hΦ τ).1) fun τ => (hΦ τ).2.1
  have hG' : ∀ τ p, Φ (τ, G (τ, p)) = p := fun τ p => by
    obtain ⟨q, rfl⟩ := (hΦ τ).1.2 p
    exact congrArg (fun q => Φ (τ, q)) (hG τ q)
  have hGb : ∀ τ, Bijective fun p => G (τ, p) := fun τ => ⟨fun p q e => by
    rw [← hG' τ p, ← hG' τ q]
    exact congrArg (fun r => Φ (τ, r)) e, fun p => ⟨_, hG τ p⟩⟩
  refine equivalent_of_family (π := π) ⟨fun z => Φ (1, G (z.1, Ψ z)), by fun_prop⟩ (fun τ =>
    ⟨(hΦ 1).1.comp ((hGb τ).comp (hΨ τ).1), fun p hp => ?_, fun i p hp => ?_⟩) hφ hφ'
    (fun q => (h q).trans (congrArg (onSurface · _) (funext fun p => ?_)))
    fun q => (h' q).trans (congrArg (onSurface · _) (funext fun p => (hG' 1 _).symm))
  · have e : G (τ, p) = p := (congrArg (fun q => G (τ, q)) ((hΦ τ).2.1 p hp).symm).trans (hG τ p)
    show Φ (1, G (τ, Ψ (τ, p))) = p
    rw [show Ψ (τ, p) = p from (hΨ τ).2.1 p hp, e]
    exact (hΦ 1).2.1 p hp
  · have e : Ψ (τ, p) = Φ (τ, p) := ((hΨ τ).2.2 i p hp).trans ((hΦ τ).2.2 i p hp).symm
    show Φ (1, G (τ, Ψ (τ, p))) = _
    rw [e, hG, ← hP]
    exact (hΦ 1).2.2 i p hp
  · show Φ (1, p) = Φ (1, G (0, Ψ (0, p)))
    have e := hG 0 p
    rw [hΦ0] at e
    rw [hΨ0, e]

/-- **Slides of handles along paths with the same ends have equivalent mapping cylinders**, when the
places are those of blocks. -/
theorem SlidesAlong.equivalent (h : SlidesAlong P φ) (h' : SlidesAlong P' φ')
    {b : Fin n → ℤ} (hb : ∀ i, |b i| ≤ 1) (hP : ∀ τ, P τ ∈ blockPlaces b)
    (hP' : ∀ τ, P' τ ∈ blockPlaces b) (e : P 1 = rowPlaces π) (e' : P' 1 = rowPlaces π) :
    (Cobordism.mappingCylinder φ.symm h.fixesRim.symm).Equivalent
      (Cobordism.mappingCylinder φ'.symm h'.fixesRim.symm) := by
  have := contractibleSpace_blockPlaces hb
  obtain ⟨hc, h0⟩ := h.continuous
  obtain ⟨hc', h0'⟩ := h'.continuous
  let x₀ : blockPlaces b := ⟨_, hP 0⟩
  let x₁ : blockPlaces b := ⟨_, hP 1⟩
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic
    (⟨⟨fun τ => ⟨_, hP τ⟩, hc.subtype_mk _⟩, rfl, rfl⟩ : Path x₀ x₁)
    ⟨⟨fun τ => ⟨_, hP' τ⟩, hc'.subtype_mk _⟩, Subtype.ext (h0'.trans h0.symm),
      Subtype.ext (e'.trans e.symm)⟩
  obtain ⟨Ψ, hΨ, hΨ0⟩ := exists_slideFamily F.toContinuousMap fun s i => by
    rw [show F.toContinuousMap (s, 0) = x₀ from F.source s, show (x₀ : Fin n → ℝ × ℝ) = _ from h0]
    rfl
  have hΨ1 : ∀ s, MovesHandles (rowPlaces π) fun p => Ψ ((s, 1), p) := fun s => by
    have := hΨ (s, 1)
    rwa [show F.toContinuousMap (s, 1) = x₁ from F.target s, show (x₁ : Fin n → ℝ × ℝ) = _ from e]
      at this
  obtain ⟨ψ, hψ, hq⟩ := exists_surfaceHomeomorph ⟨fun p => Ψ ((0, 1), p), by fun_prop⟩ (hΨ1 0)
  obtain ⟨ψ', hψ', hq'⟩ := exists_surfaceHomeomorph ⟨fun p => Ψ ((1, 1), p), by fun_prop⟩ (hΨ1 1)
  have k : SlidesAlong P ψ := ⟨⟨fun z => Ψ ((0, z.1), z.2), by fun_prop⟩, fun τ => by
    have := hΨ (0, τ)
    rwa [show F.toContinuousMap (0, τ) = ⟨_, hP τ⟩ from F.apply_zero τ] at this, hΨ0 0, hq⟩
  have k' : SlidesAlong P' ψ' := ⟨⟨fun z => Ψ ((1, z.1), z.2), by fun_prop⟩, fun τ => by
    have := hΨ (1, τ)
    rwa [show F.toContinuousMap (1, τ) = ⟨_, hP' τ⟩ from F.apply_one τ] at this, hΨ0 1, hq'⟩
  exact (h.equivalent_of_samePath k e).trans ((equivalent_of_family
    ⟨fun z => Ψ ((z.1, 1), z.2), by fun_prop⟩ hΨ1 hψ hψ' hq hq').trans
      (k'.equivalent_of_samePath h' e'))

end FurtherTheory

end
