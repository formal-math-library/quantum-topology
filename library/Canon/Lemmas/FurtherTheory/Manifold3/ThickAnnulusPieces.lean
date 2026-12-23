/-
Pieces of the thickened annulus.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.FibredPieces
import Canon.Lemmas.FurtherTheory.Manifold3.ThickAnnulus

/-!
# Pieces of the thickened annulus

In the thickened annulus `(S¹ × [0, 1]) × [0, 1]` with its two ends, the vertical annulus over a
circle is essential, and the part over an interval of radii is a fibred submanifold.  Two parallel
slabs are joined by a product region, and an isotopy squeezes them together.

## Main results

* `FurtherTheory.isEssentialAnnulus_circle`.
* `FurtherTheory.isFibredSubmanifold_slab`, `isFibredSubmanifold_collar`.
* `FurtherTheory.isProductRegion_gap`.
* `FurtherTheory.exists_squeeze`.
-/

open Set Topology TopManifold Manifold3
open CharacteristicPairExamples (ThickAnnulus ends)

namespace FurtherTheory

/-- In the thickened annulus the vertical annulus over a circle is essential, even if it is parallel
into the rest of the boundary. -/
theorem isEssentialAnnulus_circle {a : unitInterval} (h0 : a ≠ 0) (h1 : a ≠ 1) :
    IsEssentialAnnulus (ends (Circle × unitInterval)) {p : ThickAnnulus | p.1.2 = a} :=
  exists_neighbourhood_circle h0 h1

/-- The part of the thickened annulus over an interval of radii is a fibred submanifold, with the
annuli over the ends of the interval for frontier. -/
theorem isFibredSubmanifold_radii {K : Set unitInterval} (hK : IsClosed K) (hc : IsPreconnected K)
    (hr : closure (interior K) = K) {s : Finset unitInterval} (hs : frontier K = s)
    (h01 : ∀ a ∈ s, a ≠ 0 ∧ a ≠ 1) :
    IsFibredSubmanifold (ends (Circle × unitInterval)) {p : ThickAnnulus | p.1.2 ∈ K} := by
  classical
  have hπ : Continuous fun p : ThickAnnulus => p.1.2 := by fun_prop
  have hπo : IsOpenMap fun p : ThickAnnulus => p.1.2 := isOpenMap_snd.comp isOpenMap_fst
  have hpre : IsPreconnected {p : ThickAnnulus | p.1.2 ∈ K} := by
    have e : {p : ThickAnnulus | p.1.2 ∈ K} = (univ ×ˢ K) ×ˢ univ := by
      ext p
      simp
    exact e ▸ (isPreconnected_univ.prod hc).prod isPreconnected_univ
  refine ⟨hK.preimage hπ, ?_, fun x hx => Or.inl ?_,
    s.image fun a => {p : ThickAnnulus | p.1.2 = a}, ?_, ?_, ?_⟩
  · have h1 := hπo.preimage_interior_eq_interior_preimage hπ K
    have h2 := hπo.preimage_closure_eq_closure_preimage hπ (interior K)
    rw [hr, h1] at h2
    exact h2.symm
  · rw [Subset.antisymm (connectedComponentIn_subset _ _)
      (hpre.subset_connectedComponentIn hx subset_rfl)]
    exact isIntervalBundlePiece_over (A := {x : Circle × unitInterval | x.2 ∈ K})
      (hK.preimage continuous_snd).isCompact
  · intro A hA
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hA
    exact isEssentialAnnulus_circle (h01 a ha).1 (h01 a ha).2
  · intro A hA B hB hAB
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hB
    refine disjoint_left.2 fun p hp hp' => hAB ?_
    obtain rfl : p.1.2 = a := hp
    obtain rfl : p.1.2 = b := hp'
    rfl
  · have h1 := hπo.preimage_frontier_eq_frontier_preimage hπ K
    refine h1.symm.trans ?_
    rw [hs]
    ext p
    constructor
    · exact fun h => mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ h, rfl⟩
    · intro h
      obtain ⟨A, hA, hp⟩ := mem_iUnion₂.1 h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hA
      obtain rfl : p.1.2 = a := hp
      exact ha

/-- A slab of the thickened annulus, with two annuli for frontier. -/
theorem isFibredSubmanifold_slab {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    IsFibredSubmanifold (ends (Circle × unitInterval))
      {p : ThickAnnulus | (p.1.2 : ℝ) ∈ Icc a b} := by
  classical
  let a' : unitInterval := ⟨a, ha.le, by linarith⟩
  let b' : unitInterval := ⟨b, by linarith, hb.le⟩
  have hab' : a' < b' := hab
  have h0 : (0 : unitInterval) < a' := ha
  have h1 : b' < 1 := hb
  have hi : interior (Icc a' b') = Ioo a' b' := by
    rw [← Ici_inter_Iic, interior_inter, interior_Ici' (a := a') ⟨0, h0⟩,
      interior_Iic' (a := b') ⟨1, h1⟩, Ioi_inter_Iio]
  refine isFibredSubmanifold_radii (K := Icc a' b') isClosed_Icc isPreconnected_Icc
    (by rw [hi, closure_Ioo hab'.ne]) (s := {a', b'}) ?_ ?_
  · rw [isClosed_Icc.frontier_eq, hi, Icc_sdiff_Ioo_same hab'.le]
    simp
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨⟨h0.ne', (hab'.trans h1).ne⟩, (h0.trans hab').ne', h1.ne⟩

/-- The collar of the boundary annulus `s = 0`, with one annulus for frontier. -/
theorem isFibredSubmanifold_collar :
    IsFibredSubmanifold (ends (Circle × unitInterval))
      {p : ThickAnnulus | (p.1.2 : ℝ) ≤ 1 / 4} := by
  let a : unitInterval := ⟨1 / 4, by norm_num⟩
  have h0 : (0 : unitInterval) < a := show (0 : ℝ) < 1 / 4 by norm_num
  have h1 : a < 1 := show (1 / 4 : ℝ) < 1 by norm_num
  refine isFibredSubmanifold_radii (K := Iic a) isClosed_Iic isPreconnected_Iic
    (by rw [interior_Iic' (a := a) ⟨1, h1⟩, closure_Iio' (a := a) ⟨0, h0⟩]) (s := {a}) ?_ ?_
  · rw [frontier_Iic' (a := a) ⟨1, h1⟩]
    simp
  · simp only [Finset.mem_singleton, forall_eq]
    exact ⟨h0.ne', h1.ne⟩

/-- Two parallel slabs of the thickened annulus. -/
def slabs : Set ThickAnnulus := {p | (p.1.2 : ℝ) ∈ Icc (1 / 4) (1 / 3) ∪ Icc (2 / 5) (3 / 4)}

/-- An isotopy of the interval squeezes its middle. -/
theorem exists_squeeze : ∃ f : unitInterval → unitInterval ≃ₜ unitInterval,
    Continuous (fun p : unitInterval × unitInterval => f p.1 p.2) ∧ f 0 = Homeomorph.refl _ ∧
      ∀ s : unitInterval, (s : ℝ) ∈ Icc (1 / 4) (3 / 4) → (f 1 s : ℝ) ∈ Icc (7 / 16) (9 / 16) := by
  let F : ℝ → ℝ → ℝ := fun t s => (1 - t) * s + t * (1 / 2 + 4 * (s - 1 / 2) ^ 3)
  have hmono : ∀ t : unitInterval, StrictMono (F t) := fun t a b hab => by
    have hq : 0 < (b - 1 / 2) ^ 2 + (b - 1 / 2) * (a - 1 / 2) + (a - 1 / 2) ^ 2 := by
      nlinarith [sq_nonneg (a + b - 1), sq_pos_of_pos (sub_pos.2 hab)]
    have h1 : 0 < (1 - (t : ℝ)) +
        t * (4 * ((b - 1 / 2) ^ 2 + (b - 1 / 2) * (a - 1 / 2) + (a - 1 / 2) ^ 2)) := by
      rcases t.2.1.eq_or_lt with h | h
      · rw [← h]
        norm_num
      · have := t.2.2
        positivity
    have h2 : F t b - F t a = (b - a) * ((1 - (t : ℝ)) +
        t * (4 * ((b - 1 / 2) ^ 2 + (b - 1 / 2) * (a - 1 / 2) + (a - 1 / 2) ^ 2))) := by
      simp only [F]
      ring
    exact sub_pos.1 (h2 ▸ mul_pos (sub_pos.2 hab) h1)
  have h0 : ∀ t, F t 0 = 0 := fun t => by simp only [F]; ring
  have h1 : ∀ t, F t 1 = 1 := fun t => by simp only [F]; ring
  have hmem : ∀ t s : unitInterval, F t s ∈ Icc (0 : ℝ) 1 := fun t s =>
    ⟨(h0 t).symm.trans_le ((hmono t).monotone s.2.1), ((hmono t).monotone s.2.2).trans_eq (h1 t)⟩
  let e : unitInterval → unitInterval ≃ unitInterval := fun t =>
    Equiv.ofBijective (fun s => ⟨F t s, hmem t s⟩)
      ⟨fun a b h => Subtype.ext ((hmono t).injective (congrArg Subtype.val h)), fun y => by
        obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc zero_le_one
          (f := F t) (Continuous.continuousOn (by fun_prop))
          (show (y : ℝ) ∈ Icc (F t 0) (F t 1) by rw [h0, h1]; exact y.2)
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have hF : Continuous fun p : unitInterval × unitInterval => F p.1 p.2 := by fun_prop
  have hc : Continuous fun p : unitInterval × unitInterval => e p.1 p.2 :=
    hF.subtype_mk fun p => hmem p.1 p.2
  refine ⟨fun t => Continuous.homeoOfEquivCompactToT2 (f := e t)
    (hc.comp (Continuous.prodMk_right t)), hc, ?_, fun s hs => ?_⟩
  · ext s
    show (1 - ((0 : unitInterval) : ℝ)) * s + _ = s
    simp
  · have ha : F (1 : unitInterval) (1 / 4) = 7 / 16 := by norm_num [F]
    have hb : F (1 : unitInterval) (3 / 4) = 9 / 16 := by norm_num [F]
    exact ⟨ha.symm.trans_le ((hmono 1).monotone hs.1), ((hmono 1).monotone hs.2).trans_eq hb⟩

/-- The slab of the thickened annulus between the two. -/
theorem isProductRegion_gap : IsProductRegion (ends (Circle × unitInterval)) slabs
    {p | (p.1.2 : ℝ) ∈ Icc (1 / 3) (2 / 5)} := by
  obtain ⟨g, hg, hr, hs, h2⟩ := exists_slab_product (a := 1 / 3) (b := 2 / 5) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨g, hg, hr, fun p s => ?_, fun p s h => by rwa [← h2 p s] at h⟩
  have h0 := s.2.1
  have h1 := s.2.2
  show ((g (p, s)).1.2 : ℝ) ∈ Icc (1 / 4) (1 / 3) ∪ Icc (2 / 5) (3 / 4) ↔ _
  rw [hs]
  constructor
  · rintro (⟨-, b⟩ | ⟨a, -⟩)
    · exact Or.inl (Subtype.ext (show (s : ℝ) = 0 by linarith))
    · exact Or.inr (Subtype.ext (show (s : ℝ) = 1 by linarith))
  · rintro (rfl | rfl)
    exacts [Or.inl (by norm_num), Or.inr (by norm_num)]

/-- Two parallel slabs are a fibred submanifold. -/
theorem isFibredSubmanifold_slabs : IsFibredSubmanifold (ends (Circle × unitInterval)) slabs :=
  isFibredSubmanifold_union
    (isFibredSubmanifold_slab (a := 1 / 4) (b := 1 / 3) (by norm_num) (by norm_num) (by norm_num))
    (isFibredSubmanifold_slab (a := 2 / 5) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num))
    (disjoint_left.2 fun p hp hq => by linarith [hp.2, hq.1])

/-- They come from a larger slab by splitting it along an annulus. -/
theorem not_isFull_slabs : ¬ IsFull (ends (Circle × unitInterval)) slabs := fun h => by
  refine h _ isProductRegion_gap ?_
  refine (congrArg (IsFibredSubmanifold _) ?_).mpr (isFibredSubmanifold_slab (a := 1 / 4)
    (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num))
  ext p
  constructor
  · rintro ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩) <;> exact ⟨by linarith, by linarith⟩
  · rintro ⟨a, b⟩
    rcases le_total (p.1.2 : ℝ) (1 / 3) with h1 | h1
    · exact Or.inl (Or.inl ⟨a, h1⟩)
    · rcases le_total (p.1.2 : ℝ) (2 / 5) with h2 | h2
      exacts [Or.inr ⟨h1, h2⟩, Or.inl (Or.inr ⟨h2, b⟩)]

/-- An isotopy moves both into one of them. -/
theorem not_isIrredundant_slabs : ¬ IsIrredundant (ends (Circle × unitInterval)) slabs := by
  intro h
  obtain ⟨f, hf, hf0, hf1⟩ := exists_squeeze
  let x : ThickAnnulus := ((1, ⟨3 / 10, by norm_num⟩), 0)
  have hx : x ∈ slabs := Or.inl ⟨by norm_num [x], by norm_num [x]⟩
  refine h x hx ⟨fun t => ((Homeomorph.refl Circle).prodCongr (f t)).prodCongr (Homeomorph.refl _),
    ?_, ?_, fun t => ?_, ?_⟩
  · have h1 : Continuous fun p : unitInterval × ThickAnnulus => f p.1 p.2.1.2 :=
      hf.comp (g := fun p : unitInterval × unitInterval => f p.1 p.2)
        (f := fun p : unitInterval × ThickAnnulus => (p.1, p.2.1.2)) (by fun_prop)
    have h2 : Continuous fun p : unitInterval × ThickAnnulus => p.2.1.1 := by fun_prop
    have h3 : Continuous fun p : unitInterval × ThickAnnulus => p.2.2 := by fun_prop
    exact (h2.prodMk h1).prodMk h3
  · show ((Homeomorph.refl Circle).prodCongr (f 0)).prodCongr _ = _
    rw [hf0]
    rfl
  · refine Subset.antisymm (image_subset_iff.2 fun p hp => hp) fun p hp => ?_
    exact ⟨((p.1.1, (f t).symm p.1.2), p.2), hp,
      Prod.ext (Prod.ext rfl ((f t).apply_symm_apply _)) rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    have h1 := hf1 p.1.2 (by rcases hp with ⟨a, b⟩ | ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩)
    refine ⟨Or.inr ⟨le_trans (by norm_num) h1.1, h1.2.trans (by norm_num)⟩, fun hc => ?_⟩
    have hJ := (isPreconnected_connectedComponentIn (F := slabs) (x := x)).image
      (fun q : ThickAnnulus => (q.1.2 : ℝ)) (Continuous.continuousOn (by fun_prop))
    obtain ⟨q, hq, hq0⟩ := hJ.Icc_subset ⟨_, mem_connectedComponentIn hx, rfl⟩ ⟨_, hc, rfl⟩
      (show (7 / 20 : ℝ) ∈ Icc _ _ from ⟨by norm_num [x], le_trans (by norm_num) h1.1⟩)
    have h2 : (q.1.2 : ℝ) = 7 / 20 := hq0
    rcases connectedComponentIn_subset _ _ hq with ⟨-, b⟩ | ⟨a, -⟩
    · norm_num [h2] at b
    · norm_num [h2] at a

/-- A product region meets `C` in two separate annuli. -/
theorem not_isPreconnected_of_isProductRegion {M : Type*} [TopologicalSpace M] {P C R : Set M}
    (h : IsProductRegion P C R) : ¬ IsPreconnected (R ∩ C) := by
  obtain ⟨g, hg, rfl, hC, -⟩ := h
  intro hpre
  have e : range g ∩ C = g '' {p | p.2 = 0 ∨ p.2 = 1} := by
    ext x
    constructor
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, (hC p.1 p.2).1 hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, rfl⟩, (hC p.1 p.2).2 hp⟩
  rw [e, hg.isInducing.isPreconnected_image] at hpre
  obtain ⟨p, hp, h2⟩ := (hpre.image (fun p => (p.2 : ℝ)) (by fun_prop)).Icc_subset
    ⟨((1, 0), 0), Or.inl rfl, rfl⟩ ⟨((1, 0), 1), Or.inr rfl, rfl⟩
    (show (1 / 2 : ℝ) ∈ Icc ((0 : unitInterval) : ℝ) ((1 : unitInterval) : ℝ) by norm_num)
  rcases hp with hp | hp <;> simp [hp] at h2

end FurtherTheory
