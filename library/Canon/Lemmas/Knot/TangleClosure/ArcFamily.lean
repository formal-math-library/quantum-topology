/-
Smooth families of arcs that run from the bottom of the cylinder to its top.
-/
import Canon.Knot.BalancedTangle
import Canon.Lemmas.Knot.TangleClosure.Curves
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Connected.Clopen

/-!
# Families of arcs in `D × I`

An isotopy of tangles is turned into one family of parametrised upward arcs: at each junction of
the isotopy the next family is run through the fixed change of parameter between the two
parametrisations.

## Main definitions and results

* `Knot.IsArcMotion`: a family of parametrised systems of disjoint proper arcs.
* `Knot.ArcFamily`: such a family whose arcs all run from the bottom to the top.
* `Knot.ArcFamily.exists_extend`: a family is prolonged along a motion of its last member.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace Knot

variable {n : ℕ}

/-- A family over the line of `n` disjoint, immersed, proper arcs of the cylinder, parametrised by
`[0, 1]`, transverse to the end discs, smooth in both parameters up to the ends. -/
structure IsArcMotion (γ : ℝ → Fin n → ℝ → ℂ × ℝ) : Prop where
  contDiffOn : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => γ p.1 i p.2) (univ ×ˢ Icc 0 1)
  derivWithin_ne_zero : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (γ u i) (Icc 0 1) t ≠ 0
  injective : ∀ u i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    γ u i t = γ u i' t' → i = i' ∧ t = t'
  mem_openCylinder : ∀ u i, ∀ t ∈ Ioo (0 : ℝ) 1, γ u i t ∈ openCylinder
  zero_mem : ∀ u i, γ u i 0 ∈ endDiscs
  one_mem : ∀ u i, γ u i 1 ∈ endDiscs
  zero_transverse : ∀ u i, (derivWithin (γ u i) (Icc 0 1) 0).2 ≠ 0
  one_transverse : ∀ u i, (derivWithin (γ u i) (Icc 0 1) 1).2 ≠ 0

/-- A member of a motion is smooth up to its ends. -/
theorem IsArcMotion.contDiffOn_arc {γ : ℝ → Fin n → ℝ → ℂ × ℝ} (h : IsArcMotion γ) (u : ℝ)
    (i : Fin n) : ContDiffOn ℝ ∞ (γ u i) (Icc 0 1) :=
  (h.contDiffOn i).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ ht => ⟨mem_univ _, ht⟩

/-- The interior of the cylinder has no point in the end discs. -/
theorem notMem_endDiscs_of_mem_openCylinder {p : ℂ × ℝ} (h : p ∈ openCylinder) : p ∉ endDiscs := by
  rintro ⟨-, h0 | h0⟩
  · exact h.2.1.ne' h0
  · exact h.2.2.ne h0

/-- An end disc lies in the cylinder. -/
theorem endDiscs_subset_cylinder : endDiscs ⊆ cylinder := by
  rintro p ⟨hp, h0 | h1⟩
  · exact ⟨ball_subset_closedBall hp, by simp [h0]⟩
  · exact ⟨ball_subset_closedBall hp, by rw [mem_singleton_iff] at h1; simp [h1]⟩

/-- A point of an arc that lies in an end disc is one of its ends. -/
theorem IsArcMotion.eq_zero_or_one {γ : ℝ → Fin n → ℝ → ℂ × ℝ} (h : IsArcMotion γ) {u : ℝ}
    {i : Fin n} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (he : γ u i t ∈ endDiscs) : t = 0 ∨ t = 1 := by
  by_contra hne
  rw [not_or] at hne
  exact notMem_endDiscs_of_mem_openCylinder
    (h.mem_openCylinder u i t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩) he

/-- The height of an end of a moving arc is constant in time. -/
theorem IsArcMotion.height_end_eq {γ : ℝ → Fin n → ℝ → ℂ × ℝ} (h : IsArcMotion γ) {t : ℝ}
    (ht : t = 0 ∨ t = 1) (u v : ℝ) (i : Fin n) : (γ u i t).2 = (γ v i t).2 := by
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  have hc : Continuous fun w => (γ w i t).2 :=
    continuous_snd.comp ((h.contDiffOn i).continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) fun w => ⟨mem_univ _, htI⟩)
  have hmem : ∀ w, (γ w i t).2 ∈ ({0, 1} : Set ℝ) := fun w => by
    rcases ht with rfl | rfl
    · exact (h.zero_mem w i).2
    · exact (h.one_mem w i).2
  exact IsPreconnected.constant_of_mapsTo isPreconnected_univ (T := ({0, 1} : Set ℝ))
    (Set.toFinite _).isDiscrete hc.continuousOn (fun w _ => hmem w) (mem_univ u) (mem_univ v)

/-- A motion run through a fixed renumbering and changes of parameter is a motion. -/
theorem IsArcMotion.reparam {γ : ℝ → Fin n → ℝ → ℂ × ℝ} (h : IsArcMotion γ) {π : Fin n → Fin n}
    (hπ : Function.Injective π) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) (Icc 0 1)) (hmaps : ∀ i, MapsTo (φ i) (Icc 0 1) (Icc 0 1))
    (hinj : ∀ i, InjOn (φ i) (Icc 0 1))
    (hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (φ i) (Icc 0 1) t ≠ 0)
    (hends : ∀ i, φ i 0 = 0 ∧ φ i 1 = 1 ∨ φ i 0 = 1 ∧ φ i 1 = 0) :
    IsArcMotion fun u i t => γ u (π i) (φ i t) := by
  have hder : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (fun x => γ u (π i) (φ i x)) (Icc 0 1) t =
        derivWithin (φ i) (Icc 0 1) t • derivWithin (γ u (π i)) (Icc 0 1) (φ i t) := fun u i t ht =>
    (((h.contDiffOn_arc u (π i)).differentiableOn (by simp) _
      (hmaps i ht)).hasDerivWithinAt.scomp t
        ((hφ i).differentiableOn (by simp) t ht).hasDerivWithinAt (hmaps i)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨fun i => ?_, fun u i t ht => ?_, fun u i i' t ht t' ht' he => ?_, fun u i t ht => ?_,
    fun u i => ?_, fun u i => ?_, fun u i => ?_, fun u i => ?_⟩
  · exact (h.contDiffOn (π i)).comp
      (f := fun p : ℝ × ℝ => (p.1, φ i p.2))
      (contDiff_fst.contDiffOn.prodMk ((hφ i).comp contDiff_snd.contDiffOn fun p hp => hp.2))
      fun p hp => ⟨mem_univ _, hmaps i hp.2⟩
  · rw [hder u i t ht]
    exact smul_ne_zero (hd i t ht) (h.derivWithin_ne_zero u _ _ (hmaps i ht))
  · obtain ⟨hi, hφt⟩ := h.injective u _ _ _ (hmaps i ht) _ (hmaps i' ht') he
    obtain rfl := hπ hi
    exact ⟨rfl, hinj i ht ht' hφt⟩
  · refine h.mem_openCylinder u _ _ ?_
    have hmem := hmaps i (Ioo_subset_Icc_self ht)
    have hne : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ t → φ i s ≠ φ i t := fun s hs hst he =>
      hst (hinj i hs (Ioo_subset_Icc_self ht) he)
    refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
    · rcases hends i with ⟨e0, -⟩ | ⟨-, e1⟩
      · exact e0 ▸ hne 0 h0 ht.1.ne
      · exact e1 ▸ hne 1 h1 ht.2.ne'
    · rcases hends i with ⟨-, e1⟩ | ⟨e0, -⟩
      · exact (e1 ▸ hne 1 h1 ht.2.ne').symm
      · exact (e0 ▸ hne 0 h0 ht.1.ne).symm
  · rcases hends i with ⟨e0, -⟩ | ⟨e0, -⟩
    · simp only [e0]; exact h.zero_mem u _
    · simp only [e0]; exact h.one_mem u _
  · rcases hends i with ⟨-, e1⟩ | ⟨-, e1⟩
    · simp only [e1]; exact h.one_mem u _
    · simp only [e1]; exact h.zero_mem u _
  · rw [hder u i 0 h0, Prod.smul_snd]
    refine smul_ne_zero (hd i 0 h0) ?_
    rcases hends i with ⟨e0, -⟩ | ⟨e0, -⟩ <;> rw [e0]
    exacts [h.zero_transverse u _, h.one_transverse u _]
  · rw [hder u i 1 h1, Prod.smul_snd]
    refine smul_ne_zero (hd i 1 h1) ?_
    rcases hends i with ⟨-, e1⟩ | ⟨-, e1⟩ <;> rw [e1]
    exacts [h.one_transverse u _, h.zero_transverse u _]

/-- A motion whose arcs run from the bottom disc to the top disc. -/
structure ArcFamily (n : ℕ) where
  /-- The arcs at each time; only `[0, 1]` matters. -/
  arc : ℝ → Fin n → ℝ → ℂ × ℝ
  isArcMotion : IsArcMotion arc
  height_zero : ∀ u i, (arc u i 0).2 = 0
  height_one : ∀ u i, (arc u i 1).2 = 1

/-- The points of the arcs of a family at one time. -/
def ArcFamily.carrier (α : ArcFamily n) (u : ℝ) : Set (ℂ × ℝ) := ⋃ i, α.arc u i '' Icc (0 : ℝ) 1

/-- A family run through a smooth change of time. -/
def ArcFamily.comp (α : ArcFamily n) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : ArcFamily n where
  arc u := α.arc (f u)
  isArcMotion :=
    ⟨fun i => (α.isArcMotion.contDiffOn i).comp
      (f := fun p : ℝ × ℝ => (f p.1, p.2))
      ((hf.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ hp => ⟨mem_univ _, hp.2⟩,
    fun u => α.isArcMotion.derivWithin_ne_zero (f u), fun u => α.isArcMotion.injective (f u),
    fun u => α.isArcMotion.mem_openCylinder (f u), fun u => α.isArcMotion.zero_mem (f u),
    fun u => α.isArcMotion.one_mem (f u), fun u => α.isArcMotion.zero_transverse (f u),
    fun u => α.isArcMotion.one_transverse (f u)⟩
  height_zero u := α.height_zero (f u)
  height_one u := α.height_one (f u)

/-- Two families, the second beginning with the last member of the first, follow one another. -/
theorem ArcFamily.exists_glue (α β : ArcFamily n)
    (h : ∀ i, EqOn (α.arc 1 i) (β.arc 0 i) (Icc 0 1)) :
    ∃ δ : ArcFamily n, δ.arc 0 = α.arc 0 ∧ δ.arc 1 = β.arc 1 := by
  set f : ℝ → ℝ := fun u => Real.smoothTransition (3 * u) with hf
  set g : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 2) with hg
  have hfs : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hgs : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hf1 : ∀ u : ℝ, 1 / 3 ≤ u → f u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hg0 : ∀ u : ℝ, u ≤ 2 / 3 → g u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  set A := α.comp f hfs
  set B := β.comp g hgs
  set arc : ℝ → Fin n → ℝ → ℂ × ℝ := fun u => if u < 1 / 2 then A.arc u else B.arc u with harc
  have hlow : ∀ u : ℝ, u < 2 / 3 → ∀ i, EqOn (arc u i) (A.arc u i) (Icc 0 1) := by
    intro u hu i t ht
    simp only [harc]
    split_ifs with hc
    · rfl
    · show β.arc (g u) i t = α.arc (f u) i t
      rw [hf1 u (by linarith), hg0 u hu.le]
      exact (h i ht).symm
  have hpick : ∀ u, arc u = A.arc u ∨ arc u = B.arc u := fun u => by
    simp only [harc]
    split_ifs
    exacts [Or.inl rfl, Or.inr rfl]
  have hhigh : ∀ u : ℝ, 1 / 2 ≤ u → ∀ i, arc u i = B.arc u i := fun u hu i => by
    simp only [harc, if_neg (not_lt.2 hu)]
  refine ⟨⟨arc, ⟨fun i p hp => ?_, fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_,
    fun u => ?_, fun u => ?_, fun u => ?_⟩, fun u => ?_, fun u => ?_⟩, ?_, ?_⟩
  · rcases lt_or_ge p.1 (2 / 3) with hp1 | hp1
    · refine (A.isArcMotion.contDiffOn i p hp).congr_of_eventuallyEq_of_mem ?_ hp
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_Iio.preimage continuous_fst).mem_nhds hp1), self_mem_nhdsWithin] with q hq hq'
      exact hlow q.1 hq i hq'.2
    · refine (B.isArcMotion.contDiffOn i p hp).congr_of_eventuallyEq_of_mem ?_ hp
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_Ioi.preimage continuous_fst).mem_nhds
        (show (1 / 2 : ℝ) < p.1 by linarith))] with q hq
      exact congrFun (hhigh q.1 (le_of_lt hq) i) q.2
  · rcases hpick u with e | e <;> rw [e]
    exacts [A.isArcMotion.derivWithin_ne_zero u, B.isArcMotion.derivWithin_ne_zero u]
  · rcases hpick u with e | e <;> rw [e]
    exacts [A.isArcMotion.injective u, B.isArcMotion.injective u]
  · rcases hpick u with e | e <;> rw [e]
    exacts [A.isArcMotion.mem_openCylinder u, B.isArcMotion.mem_openCylinder u]
  · rcases hpick u with e | e <;> rw [e]
    exacts [A.isArcMotion.zero_mem u, B.isArcMotion.zero_mem u]
  · rcases hpick u with e | e <;> rw [e]
    exacts [A.isArcMotion.one_mem u, B.isArcMotion.one_mem u]
  · rcases hpick u with e | e <;> rw [e]
    exacts [A.isArcMotion.zero_transverse u, B.isArcMotion.zero_transverse u]
  · rcases hpick u with e | e <;> rw [e]
    exacts [A.isArcMotion.one_transverse u, B.isArcMotion.one_transverse u]
  · rcases hpick u with e | e <;> rw [e]
    exacts [A.height_zero u, B.height_zero u]
  · rcases hpick u with e | e <;> rw [e]
    exacts [A.height_one u, B.height_one u]
  · show arc 0 = α.arc 0
    simp only [harc, A, ArcFamily.comp]
    norm_num [hf, Real.smoothTransition.zero]
  · show arc 1 = β.arc 1
    simp only [harc, B, ArcFamily.comp]
    norm_num [hg, Real.smoothTransition.one]

/-- A connected set inside a finite union of disjoint closed sets lies in any one of them that it
meets. -/
theorem subset_of_isPreconnected_of_mem {X ι : Type*} [TopologicalSpace X] [Finite ι] {S : Set X}
    (hS : IsPreconnected S) {K : ι → Set X} (hK : ∀ i, IsClosed (K i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (hsub : S ⊆ ⋃ i, K i) {x : X} (hx : x ∈ S)
    {j : ι} (hxj : x ∈ K j) : S ⊆ K j := by
  set R := ⋃ i : {i // i ≠ j}, K i.1
  have hR : IsClosed R := isClosed_iUnion_of_finite fun i => hK i.1
  have hjR : K j ∩ R = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy.2
    exact (hdisj j i.1 i.2.symm).notMem_of_mem_left hy.1 hi
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS (K j) R (hK j) hR
    (fun y hy => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hy)
      by_cases h : i = j
      · exact Or.inl (h ▸ hi)
      · exact Or.inr (mem_iUnion.2 ⟨⟨i, h⟩, hi⟩))
    (by rw [hjR, inter_empty]) with h | h
  · exact h
  · exact absurd (show x ∈ K j ∩ R from ⟨hxj, h hx⟩) (by simp [hjR])

/-- **A family is prolonged along a motion of its last member.**  The first member of the motion
is given by parametrisations that are smooth on the whole line; the new family begins as the old
one and ends with the points of the last member of the motion. -/
theorem ArcFamily.exists_extend (α : ArcFamily n) {γ : ℝ → Fin n → ℝ → ℂ × ℝ}
    (hγ : IsArcMotion γ) {a : Fin n → ℝ → ℂ × ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (ha' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (a i) t ≠ 0)
    (haγ : ∀ i, EqOn (γ 0 i) (a i) (Icc 0 1))
    (hcar : α.carrier 1 = ⋃ i, a i '' Icc (0 : ℝ) 1) :
    ∃ β : ArcFamily n, β.arc 0 = α.arc 0 ∧ β.carrier 1 = ⋃ i, γ 1 i '' Icc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set K : Fin n → Set (ℂ × ℝ) := fun j => a j '' Icc (0 : ℝ) 1 with hKdef
  have hK : ∀ j, IsClosed (K j) := fun j =>
    (isCompact_Icc.image (ha j).continuous).isClosed
  have hainj : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      a i t = a j t' → i = j ∧ t = t' := fun i j t ht t' ht' h =>
    hγ.injective 0 i j t ht t' ht' (by rw [haγ i ht, haγ j ht', h])
  have hdisj : ∀ i j, i ≠ j → Disjoint (K i) (K j) := fun i j hij => disjoint_left.2 <| by
    rintro x ⟨t, ht, rfl⟩ ⟨t', ht', he⟩
    exact hij (hainj i j t ht t' ht' he.symm).1
  have hmem : ∀ i, α.arc 1 i 0 ∈ ⋃ j, K j := fun i =>
    hcar ▸ mem_iUnion.2 ⟨i, 0, h0, rfl⟩
  choose π hπ using fun i => mem_iUnion.1 (hmem i)
  have hsub : ∀ i, MapsTo (α.arc 1 i) (Icc 0 1) (K (π i)) := fun i t ht =>
    subset_of_isPreconnected_of_mem
      (isPreconnected_Icc.image _ (α.isArcMotion.contDiffOn_arc 1 i).continuousOn) hK hdisj
      (by rw [← hcar]; exact fun x hx => mem_iUnion.2 ⟨i, hx⟩) ⟨0, h0, rfl⟩ (hπ i) ⟨t, ht, rfl⟩
  have hends : ∀ i, α.arc 1 i 0 = a (π i) 0 ∧ α.arc 1 i 1 = a (π i) 1 ∨
      α.arc 1 i 0 = a (π i) 1 ∧ α.arc 1 i 1 = a (π i) 0 := by
    intro i
    obtain ⟨s, hs, hs'⟩ := hsub i h0
    obtain ⟨r, hr, hr'⟩ := hsub i h1
    have hz := α.height_zero 1 i
    have ho := α.height_one 1 i
    have hsne : s ≠ r := fun h => by
      rw [← hs', h, hr', ho] at hz
      exact one_ne_zero hz
    rcases hγ.eq_zero_or_one hs (by rw [haγ _ hs, hs']; exact α.isArcMotion.zero_mem 1 i) with
      rfl | rfl <;>
    rcases hγ.eq_zero_or_one hr (by rw [haγ _ hr, hr']; exact α.isArcMotion.one_mem 1 i) with
      rfl | rfl
    · exact absurd rfl hsne
    · exact Or.inl ⟨hs'.symm, hr'.symm⟩
    · exact Or.inr ⟨hs'.symm, hr'.symm⟩
    · exact absurd rfl hsne
  choose φ hφ hφmaps hφeq hφd hφsurj hφends using fun i =>
    exists_reparam_arc (ha (π i)) (ha' (π i)) (fun t ht t' ht' h => (hainj _ _ t ht t' ht' h).2)
      (α.isArcMotion.contDiffOn_arc 1 i) (α.isArcMotion.derivWithin_ne_zero 1 i) (hsub i) (hends i)
  have hπinj : Function.Injective π := fun i j hij => by
    obtain ⟨t, ht, hφt⟩ := hφsurj j (hφmaps i h0)
    exact (α.isArcMotion.injective 1 i j 0 h0 t ht
      (by rw [hφeq i 0 h0, hφeq j t ht, hφt, hij])).1
  have hφinj : ∀ i, InjOn (φ i) (Icc 0 1) := fun i t ht t' ht' h =>
    (α.isArcMotion.injective 1 i i t ht t' ht' (by rw [hφeq i t ht, hφeq i t' ht', h])).2
  set β : ℝ → Fin n → ℝ → ℂ × ℝ := fun u i t => γ u (π i) (φ i t) with hβ
  have hβm : IsArcMotion β := hγ.reparam hπinj hφ hφmaps hφinj hφd hφends
  have heq : ∀ i, EqOn (β 0 i) (α.arc 1 i) (Icc 0 1) := fun i t ht =>
    (haγ _ (hφmaps i ht)).trans (hφeq i t ht).symm
  let B : ArcFamily n :=
    ⟨β, hβm,
      fun u i => by rw [hβm.height_end_eq (Or.inl rfl) u 0 i, heq i h0, α.height_zero],
      fun u i => by rw [hβm.height_end_eq (Or.inr rfl) u 0 i, heq i h1, α.height_one]⟩
  obtain ⟨δ, hδ0, hδ1⟩ := α.exists_glue B fun i => (heq i).symm
  refine ⟨δ, hδ0, ?_⟩
  show ⋃ i, δ.arc 1 i '' Icc (0 : ℝ) 1 = _
  rw [hδ1]
  refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun j => ?_)
  · rintro _ ⟨t, ht, rfl⟩
    exact mem_iUnion.2 ⟨π i, φ i t, hφmaps i ht, rfl⟩
  · obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hπinj j
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hφsurj i ht
    exact mem_iUnion.2 ⟨i, s, hs, rfl⟩

end Knot
