/-
Links twisted along disjoint discs.
-/
import Canon.Knot.Basic
import Canon.Lemmas.FurtherProofs.HaydenSundberg.DiscTwist
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Links twisted along discs

A site in a manifold is an open embedding of the model space `ℂ × ℝ`, with its cylinder and its
circle.  Sites with disjoint cylinders give the twist of the manifold that puts any numbers of full
turns into the cylinders.  It is a bijection, smooth off the circles of the sites, and carries links
that avoid these circles to links.

## Main definitions

* `FurtherProofs.HaydenSundberg.IsTwistSites`: sites with disjoint cylinders.
* `FurtherProofs.HaydenSundberg.twist`: the twist of the manifold.
* `FurtherProofs.HaydenSundberg.twistedLink`: the image of a link.

## Main results

* `FurtherProofs.HaydenSundberg.isotopicB_twistedLink`: an isotopy that avoids the circles gives
  an isotopy of the twisted links.
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

variable {M ι : Type*} {κ : ι → ℂ × ℝ → M}

/-- The circles of the sites. -/
def twistCircles (κ : ι → ℂ × ℝ → M) : Set M := ⋃ i, κ i '' twistCircle

open Classical in
/-- The twist that puts `n i` full turns into the cylinder of the `i`-th site. -/
def twist (κ : ι → ℂ × ℝ → M) (n : ι → ℤ) (x : M) : M :=
  if h : ∃ q : ι × (ℂ × ℝ), q.2 ∈ twistCylinder ∧ κ q.1 q.2 = x then
    κ h.choose.1 (discTwist (n h.choose.1) h.choose.2) else x

/-- Points outside the cylinders do not move. -/
theorem twist_of_notMem (n : ι → ℤ) {x : M} (hx : ∀ i, x ∉ κ i '' twistCylinder) :
    twist κ n x = x :=
  dif_neg fun ⟨q, hq, h⟩ => hx q.1 ⟨q.2, hq, h⟩

/-- A point lies in a cylinder or outside all of them. -/
theorem exists_mem_twistCylinder_or (κ : ι → ℂ × ℝ → M) (x : M) :
    (∃ i, ∃ p ∈ twistCylinder, κ i p = x) ∨ ∀ i, x ∉ κ i '' twistCylinder := by
  by_cases h : ∃ i, ∃ p ∈ twistCylinder, κ i p = x
  · exact .inl h
  · exact .inr fun i ⟨p, hp, e⟩ => h ⟨i, p, hp, e⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- Sites of twists in a manifold: open embeddings of the model space that are diffeomorphisms onto
their images, with pairwise disjoint cylinders. -/
structure IsTwistSites (κ : ι → ℂ × ℝ → M) : Prop where
  /-- Each site is a local diffeomorphism. -/
  isLocalDiffeomorph (i : ι) : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) I ∞ (κ i)
  /-- Each site is injective. -/
  injective (i : ι) : Injective (κ i)
  /-- The cylinders are disjoint. -/
  disjoint : Pairwise (onFun Disjoint fun i => κ i '' twistCylinder)

namespace IsTwistSites

variable (hκ : IsTwistSites I κ) {n : ι → ℤ} {i : ι} {p : ℂ × ℝ} {x : M}
include hκ

/-- The twist in the cylinder of a site. -/
theorem twist_apply (n : ι → ℤ) (i : ι) (hp : p ∈ twistCylinder) :
    twist κ n (κ i p) = κ i (discTwist (n i) p) := by
  have h : ∃ q : ι × (ℂ × ℝ), q.2 ∈ twistCylinder ∧ κ q.1 q.2 = κ i p := ⟨(i, p), hp, rfl⟩
  rw [twist, dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  generalize h.choose = q at h1 h2 ⊢
  obtain ⟨j, q⟩ := q
  obtain rfl : j = i := by
    by_contra hj
    exact disjoint_left.1 (hκ.disjoint hj) ⟨q, h1, h2⟩ ⟨p, hp, rfl⟩
  rw [hκ.injective _ h2]

/-- The twist at the points of a site outside the cylinders of the other sites. -/
theorem twist_apply_of_notMem (n : ι → ℤ) (hp : ∀ j ≠ i, κ i p ∉ κ j '' twistCylinder) :
    twist κ n (κ i p) = κ i (discTwist (n i) p) := by
  by_cases h : p ∈ twistCylinder
  · exact hκ.twist_apply n i h
  · rw [discTwist_of_notMem _ h, twist_of_notMem]
    intro j hj
    by_cases hji : j = i
    · subst hji
      obtain ⟨q, hq, e⟩ := hj
      exact h (hκ.injective _ e ▸ hq)
    · exact hp j hji hj

/-- Twists compose by adding their numbers of turns. -/
theorem twist_twist (m n : ι → ℤ) (x : M) : twist κ m (twist κ n x) = twist κ (m + n) x := by
  rcases exists_mem_twistCylinder_or κ x with ⟨i, p, hp, rfl⟩ | h
  · rw [hκ.twist_apply _ _ hp, hκ.twist_apply _ _ hp,
      hκ.twist_apply _ _ ((discTwist_mem_twistCylinder_iff _).2 hp), discTwist_discTwist]
    rfl
  · rw [twist_of_notMem _ h, twist_of_notMem _ h, twist_of_notMem _ h]

/-- Without turns nothing moves. -/
theorem twist_zero (x : M) : twist κ 0 x = x := by
  rcases exists_mem_twistCylinder_or κ x with ⟨i, p, hp, rfl⟩ | h
  · rw [hκ.twist_apply _ _ hp, Pi.zero_apply, discTwist_zero]
  · exact twist_of_notMem _ h

/-- The opposite twist is the inverse. -/
theorem twist_neg_twist (n : ι → ℤ) (x : M) : twist κ (-n) (twist κ n x) = x := by
  rw [hκ.twist_twist, neg_add_cancel, hκ.twist_zero]

theorem injective_twist (n : ι → ℤ) : Injective (twist κ n) :=
  LeftInverse.injective (hκ.twist_neg_twist n)

/-- The twist preserves the union of the circles. -/
theorem twist_mem_twistCircles_iff (n : ι → ℤ) :
    twist κ n x ∈ twistCircles κ ↔ x ∈ twistCircles κ := by
  have key : ∀ (n : ι → ℤ) x, x ∈ twistCircles κ → twist κ n x ∈ twistCircles κ := by
    intro n x hx
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    rw [hκ.twist_apply _ _ (twistCircle_subset hp)]
    exact mem_iUnion.2 ⟨i, _, (discTwist_mem_twistCircle_iff _).2 hp, rfl⟩
  exact ⟨fun h => by simpa [hκ.twist_neg_twist] using key (-n) _ h, key n x⟩

variable [T2Space M] [Finite ι]

/-- The cylinders of the sites other than `i` form a closed set. -/
theorem isClosed_iUnion_twistCylinder (s : Set ι) : IsClosed (⋃ j ∈ s, κ j '' twistCylinder) :=
  s.toFinite.isClosed_biUnion fun j _ =>
    (isCompact_twistCylinder.image (hκ.isLocalDiffeomorph j).contMDiff.continuous).isClosed

/-- The twist is smooth off the circles of the sites. -/
theorem contMDiffAt_twist (n : ι → ℤ) (hx : x ∉ twistCircles κ) :
    ContMDiffAt I I ∞ (twist κ n) x := by
  rcases exists_mem_twistCylinder_or κ x with ⟨i, p, hp, rfl⟩ | h
  · have hp' : p ∉ twistCircle := fun h => hx (mem_iUnion.2 ⟨i, p, h, rfl⟩)
    have hloc := hκ.isLocalDiffeomorph i p
    have hinv : hloc.localInverse (κ i p) = p := hloc.localInverse_left_inv
      hloc.localInverse_mem_target
    have hs : ContMDiffAt I I ∞ (κ i ∘ discTwist (n i) ∘ hloc.localInverse) (κ i p) := by
      refine ((hκ.isLocalDiffeomorph i).contMDiff _).comp _ ?_
      refine ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × ℝ)) _ ?_ hloc.localInverse_contMDiffAt
      rw [hinv]
      exact (contDiffAt_discTwist _ hp').contMDiffAt
    refine hs.congr_of_eventuallyEq ?_
    have hout : κ i p ∉ ⋃ j ∈ ({i}ᶜ : Set ι), κ j '' twistCylinder := by
      simp only [mem_iUnion, not_exists]
      exact fun j hj h => disjoint_left.1 (hκ.disjoint hj) h ⟨p, hp, rfl⟩
    filter_upwards [hloc.localInverse_eventuallyEq_right,
      (hκ.isClosed_iUnion_twistCylinder {i}ᶜ).isOpen_compl.mem_nhds hout] with y hy hy'
    have e : κ i (hloc.localInverse y) = y := hy
    show _ = κ i (discTwist (n i) (hloc.localInverse y))
    rw [← hκ.twist_apply_of_notMem, e]
    intro j hj
    rw [e]
    exact fun h => hy' (mem_iUnion₂.2 ⟨j, hj, h⟩)
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    have hout : x ∉ ⋃ j ∈ (univ : Set ι), κ j '' twistCylinder := by simpa using h
    filter_upwards [(hκ.isClosed_iUnion_twistCylinder univ).isOpen_compl.mem_nhds hout] with y hy
    exact twist_of_notMem _ fun j h => hy (mem_iUnion₂.2 ⟨j, trivial, h⟩)

/-- The differential of the twist is injective off the circles of the sites. -/
theorem injective_mfderiv_twist (n : ι → ℤ) (hx : x ∉ twistCircles κ) :
    Injective (mfderiv I I (twist κ n) x) := by
  have h1 := (hκ.contMDiffAt_twist n hx).mdifferentiableAt (by simp)
  have h2 := (hκ.contMDiffAt_twist (-n)
    ((hκ.twist_mem_twistCircles_iff n).not.2 hx)).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp x h2 h1
  rw [show twist κ (-n) ∘ twist κ n = id from funext (hκ.twist_neg_twist n), mfderiv_id] at h3
  exact LeftInverse.injective fun v => (DFunLike.congr_fun h3 v).symm

end IsTwistSites

section Link

variable {m : ℕ} {L : Knot.Link I M m}

/-- The points of a link that avoids the circles of the sites. -/
theorem notMem_twistCircles (hL : Disjoint L.carrier (twistCircles κ)) (j : Fin m) (t : ℝ) :
    L j t ∉ twistCircles κ :=
  disjoint_left.1 hL (mem_iUnion.2 ⟨j, t, rfl⟩)

variable [Finite ι]

/-- The twist of a component of a link has nonzero differential. -/
theorem mfderiv_twist_comp_ne_zero (hκ : IsTwistSites I κ)
    (hL : Disjoint L.carrier (twistCircles κ)) (n : ι → ℤ) (j : Fin m) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t => twist κ n (L j t)) t ≠ 0 := by
  have := L.t2Space
  have hx := notMem_twistCircles hL j t
  have h := mfderiv_comp t ((hκ.contMDiffAt_twist n hx).mdifferentiableAt (by simp))
    ((L.contMDiff j t).mdifferentiableAt (by simp))
  intro h0
  refine L.mfderiv_ne_zero j t (ContinuousLinearMap.ext fun v => hκ.injective_mfderiv_twist n hx ?_)
  exact (DFunLike.congr_fun (h.symm.trans h0) v).trans (map_zero _).symm

/-- The image of a link that avoids the circles of the sites under the twist. -/
def twistedLink (hκ : IsTwistSites I κ) (hL : Disjoint L.carrier (twistCircles κ)) (n : ι → ℤ) :
    Knot.Link I M m where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun j t := twist κ n (L j t)
  contMDiff' j t := by
    have := L.t2Space
    exact (hκ.contMDiffAt_twist n (notMem_twistCircles hL j t)).comp t (L.contMDiff j t)
  periodic' j t := congrArg (twist κ n) (L.periodic j t)
  mfderiv_ne_zero' := mfderiv_twist_comp_ne_zero hκ hL n
  injective' _ _ _ _ h := L.injective (hκ.injective_twist n h)

@[simp] theorem twistedLink_apply (hκ : IsTwistSites I κ)
    (hL : Disjoint L.carrier (twistCircles κ)) (n : ι → ℤ) (j : Fin m) (t : ℝ) :
    twistedLink hκ hL n j t = twist κ n (L j t) := rfl

/-- The carrier of a twisted link. -/
theorem carrier_twistedLink (hκ : IsTwistSites I κ) (hL : Disjoint L.carrier (twistCircles κ))
    (n : ι → ℤ) : (twistedLink hκ hL n).carrier = twist κ n '' L.carrier := by
  simp only [Knot.Link.carrier, image_iUnion, ← range_comp]
  rfl

/-- **Isotopies avoiding the circles.**  A smooth family of links that avoid the circles of the
sites gives an isotopy of the twisted links. -/
theorem isotopicB_twistedLink (hκ : IsTwistSites I κ) {F : ℝ → Knot.Link I M m}
    (hF : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => F p.1 j p.2)
    (hd : ∀ u, Disjoint (F u).carrier (twistCircles κ)) (n : ι → ℤ) :
    (twistedLink hκ (hd 0) n).IsotopicB (twistedLink hκ (hd 1) n) := by
  have := (F 0).t2Space
  exact ⟨fun u => twistedLink hκ (hd u) n, fun j p =>
    (hκ.contMDiffAt_twist n (notMem_twistCircles (hd p.1) j p.2)).comp p (hF j p), rfl, rfl⟩

end Link

end FurtherProofs.HaydenSundberg

end
