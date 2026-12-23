import Canon.Lemmas.FusionTheory.Vacuum
import Canon.Lemmas.LatticeConjectures.LevinWen.General.GaugeInterface
import Canon.Lemmas.LatticeConjectures.LevinWen.General.NetProduct
import Canon.Lemmas.LatticeConjectures.LevinWen.General.NetSupport

/-!
# An open string that empties a leg

A string runs along the corners `C` and ends on free darts, among them the leg `d₀`. Laid with
the label that takes the label `a` of the leg to the vacuum, and then with the dual label, it has
channels at the corners. Contracting the bonds at the other free darts with the conjugate gauge
of the vacuum channel leaves the vacuum channel there, so along the whole string, and at `d₀` the
one non-zero value of the gauge at a cut edge.

## Main results

* `LatticeConjectures.LevinWenNet.openCut_ne_zero`: the value at the leg is not zero.
* `LatticeConjectures.LevinWenNet.sum_openCoeff_mul_gauge`: the contraction of the bonds.
* `LatticeConjectures.LevinWenNet.sum_openReturn_mul_openEmpty`: the strings restore every vector.
* `LatticeConjectures.LevinWenNet.stateLabel_eq_one_of_openEmpty`: the first string empties the
  leg.
-/

-- the sums over bonds need a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] {T : FusionTheory M}
  {Γ : CombinatorialMapB D V E F} {dir : E → D}
  {K : Bond T → Bond T → State T → State T → Bond T → ℂ}

/-- Two states that split the vacuum into the same first label are equal. -/
theorem state_ext_one {i j : State T} (hi : i.2.2.1 = T.one) (hj : j.2.2.1 = T.one)
    (h : i.1 = j.1) : i = j := by
  obtain ⟨a, b, c, x⟩ := i
  obtain ⟨a', b', c', y⟩ := j
  dsimp only at hi hj h
  subst hi hj h
  obtain rfl : b = b' := T.eq_of_V_one x y
  have := T.subsingleton_V_one a b
  rw [Subsingleton.elim x y]

variable (T) in
/-- The channel of a string and its dual into the vacuum. -/
def pairChannel (s : M) : State T := ⟨s, T.dual s, T.one, T.cup s⟩

/-- A channel of two strings into the vacuum is `pairChannel`. -/
theorem eq_pairChannel {i : State T} (h : i.2.2.1 = T.one) : i = pairChannel T i.1 :=
  state_ext_one h rfl rfl

/-- The channel of two vacuum strings. -/
theorem eq_pairChannel_of_isChannel_one {i : State T} (h : IsChannel T T.one T.one i) :
    i = pairChannel T T.one := by
  obtain ⟨a, b, c, x⟩ := i
  obtain ⟨rfl, rfl⟩ : a = T.one ∧ b = T.one := h
  obtain rfl : T.one = c := T.vacuum_left _ _ x
  exact state_ext_one rfl rfl rfl

/-- The bond of vacuum strings determines the label of its edge. -/
theorem unitBond_injective : Function.Injective (unitBond T) := fun _ _ h =>
  congrArg (fun m : Bond T => m.1.2.1) h

/-- The bond of vacuum strings carries the vacuum channels. -/
theorem isChannelBond_unitBond {iL iR : State T} (hL : iL.2.2.1 = T.one)
    (hR : iR.2.2.1 = T.one) (x : M) : IsChannelBond T iL iR (unitBond T x) :=
  ⟨hL.symm, by rw [hR, dual_vacuum T]; rfl, rfl⟩

/-- The two channels at the dart `d`, the one on the left of its edge first. -/
def edgeChannels (Γ : CombinatorialMapB D V E F) (dir : E → D) (i : D → State T) (d : D) :
    State T × State T :=
  if dir (Γ.edge d) = d then (i d, i (Γ.rot.symm d)) else (i (Γ.rot.symm d), i d)

/-- The two channels at a dart are those at the corners on the left and on the right of its
edge. -/
theorem edgeChannels_eq (i : D → State T) (d : D) :
    edgeChannels Γ dir i d = (i (leftCorner Γ dir d), i (rightCorner Γ dir d)) := by
  unfold edgeChannels leftCorner rightCorner
  split_ifs <;> rfl

/-- The gauge at a dart read on its two channels. -/
theorem dartGauge_eq (d : D) (i : D → State T) (p q m : Bond T) :
    dartGauge T Γ dir K d i p q m =
      if dir (Γ.edge d) = d then K p q (edgeChannels Γ dir i d).1 (edgeChannels Γ dir i d).2 m
      else star (K p q (edgeChannels Γ dir i d).1 (edgeChannels Γ dir i d).2 m) := by
  unfold dartGauge edgeChannels
  split_ifs <;> rfl

/-- Two families of channels have the same pair at a dart exactly when they agree at the two
corners next to it. -/
theorem edgeChannels_eq_iff {i j : D → State T} {d : D} :
    ((edgeChannels Γ dir i d).1 = (edgeChannels Γ dir j d).1 ∧
      (edgeChannels Γ dir i d).2 = (edgeChannels Γ dir j d).2) ↔
      i d = j d ∧ i (Γ.rot.symm d) = j (Γ.rot.symm d) := by
  unfold edgeChannels
  split_ifs
  · rfl
  · exact and_comm

variable (Γ dir) in
/-- Whether the string at the corners `C` is on the left of the edge of the leg `d₀`. -/
def OnLeft (C : Finset D) (d₀ : D) : Prop := dir (Γ.edge d₀) = d₀ ↔ d₀ ∈ C

instance instDecidableOnLeft (C : Finset D) (d₀ : D) : Decidable (OnLeft Γ dir C d₀) := by
  unfold OnLeft
  infer_instance

variable (T Γ dir) in
/-- The label of the string laid last, which brings the leg back to the label `a`. -/
def riseLabel (C : Finset D) (d₀ : D) (a : M) : M :=
  if OnLeft Γ dir C d₀ then a else T.dual a

variable (T Γ dir) in
/-- The bond at the leg of the string laid last. -/
def riseBond (C : Finset D) (d₀ : D) (a : M) : Bond T :=
  if OnLeft Γ dir C d₀ then leftRise T a else rightRise T (T.dual a)

variable (T Γ dir) in
/-- The bond at the leg of the string laid first. -/
def fallBond (C : Finset D) (d₀ : D) (a : M) : Bond T :=
  if OnLeft Γ dir C d₀ then leftFall T a else rightFall T a

variable (T Γ dir) in
/-- The labels of the corners for the string laid last. -/
def openLabels (C : Finset D) (d₀ : D) (a : M) (d : D) : M :=
  if d ∈ C then riseLabel T Γ dir C d₀ a else T.one

variable (T Γ dir) in
/-- The vacuum channels of the two strings at all corners. -/
def openChannels (C : Finset D) (d₀ : D) (a : M) (d : D) : State T :=
  pairChannel T (openLabels T Γ dir C d₀ a d)

variable (Γ dir K) in
/-- The value of the gauge at the leg. -/
noncomputable def openCut (C : Finset D) (d₀ : D) (a : M) : ℂ :=
  dartGauge T Γ dir K d₀ (openChannels T Γ dir C d₀ a) (riseBond T Γ dir C d₀ a)
    (fallBond T Γ dir C d₀ a) (unitBond T a)

variable (Γ dir) in
/-- The channels at the leg, in terms of the side of the string. -/
theorem edgeChannels_openChannels {C : Finset D} {d₀ : D}
    (hd₀ : d₀ ∈ C ↔ Γ.rot.symm d₀ ∉ C) (a : M) :
    edgeChannels Γ dir (openChannels T Γ dir C d₀ a) d₀ =
      if OnLeft Γ dir C d₀ then (pairChannel T a, pairChannel T T.one)
      else (pairChannel T T.one, pairChannel T (T.dual a)) := by
  unfold edgeChannels openChannels openLabels riseLabel OnLeft
  by_cases hdir : dir (Γ.edge d₀) = d₀ <;> by_cases hC : d₀ ∈ C <;>
    simp_all

/-- The squared norms of the values at a cut edge, for a channel into the vacuum, are
`1 / d_a ^ 2` at the bond of vacuum strings with the label of the edge and zero elsewhere. -/
theorem cut_gauge_mul_star (hK : IsNormalisedGauge T K) (C : Finset D) (d₀ : D) (a : M)
    (m : Bond T) :
    let L := if OnLeft Γ dir C d₀ then (pairChannel T a, pairChannel T T.one)
      else (pairChannel T T.one, pairChannel T (T.dual a))
    K (riseBond T Γ dir C d₀ a) (fallBond T Γ dir C d₀ a) L.1 L.2 (unitBond T a) *
        star (K (riseBond T Γ dir C d₀ a) (fallBond T Γ dir C d₀ a) L.1 L.2 m) =
      if unitBond T a = m then ((T.qdim T.one / (T.qdim a * T.qdim a) : ℝ) : ℂ) else 0 := by
  have h1 : (⟨T.one, T.one, T.one, T.unitR T.one⟩ : State T) = pairChannel T T.one :=
    eq_pairChannel rfl
  intro L
  by_cases hl : OnLeft Γ dir C d₀
  · have hL : L = (pairChannel T a, pairChannel T T.one) := if_pos hl
    rw [hL, riseBond, fallBond, if_pos hl, if_pos hl]
    have := T.subsingleton_V_one a (T.dual a)
    have h := hK.left_cut a a T.one (unitBond T a) m
      (isChannelBond_unitBond rfl rfl a) rfl rfl
    rw [Fintype.sum_subsingleton _ (T.cup a), h1] at h
    exact h
  · have hL : L = (pairChannel T T.one, pairChannel T (T.dual a)) := if_neg hl
    rw [hL, riseBond, fallBond, if_neg hl, if_neg hl]
    have hi : ∀ i : T.V (T.dual a) a T.one,
        (⟨T.dual a, a, T.one, i⟩ : State T) = pairChannel T (T.dual a) :=
      fun i => eq_pairChannel rfl
    have := T.subsingleton_V_one (T.dual a) a
    have h := hK.right_cut (T.dual a) a T.one (unitBond T a) m
      (isChannelBond_unitBond rfl rfl a) rfl (T.dual_dual a).symm
    rw [Fintype.sum_subsingleton _ (T.cupRev a), hi, h1] at h
    rw [h, T.qdim_dual]

/-- The value of the gauge at the leg is not zero. -/
theorem openCut_ne_zero (hK : IsNormalisedGauge T K) {C : Finset D} {d₀ : D}
    (hd₀ : d₀ ∈ C ↔ Γ.rot.symm d₀ ∉ C) (a : M) : openCut Γ dir K C d₀ a ≠ 0 := by
  have h := cut_gauge_mul_star (Γ := Γ) (dir := dir) hK C d₀ a (unitBond T a)
  rw [if_pos rfl] at h
  intro h0
  rw [openCut, dartGauge_eq, edgeChannels_openChannels Γ dir hd₀] at h0
  have hne : ((T.qdim T.one / (T.qdim a * T.qdim a) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (div_pos (T.qdim_pos _) (mul_pos (T.qdim_pos a) (T.qdim_pos a))).ne'
  refine hne ?_
  by_cases hdir : dir (Γ.edge d₀) = d₀
  · rw [if_pos hdir] at h0
    rw [← h, h0, zero_mul]
  · rw [if_neg hdir] at h0
    rw [← h, h0, mul_zero]

/-- At the leg only the bond of vacuum strings with the label of the leg has a non-zero value. -/
theorem dartGauge_leg (hK : IsNormalisedGauge T K) {C : Finset D} {d₀ : D}
    (hd₀ : d₀ ∈ C ↔ Γ.rot.symm d₀ ∉ C) (a : M) (m : Bond T) :
    dartGauge T Γ dir K d₀ (openChannels T Γ dir C d₀ a) (riseBond T Γ dir C d₀ a)
        (fallBond T Γ dir C d₀ a) m =
      if m = unitBond T a then openCut Γ dir K C d₀ a else 0 := by
  split_ifs with hm
  · rw [hm, openCut]
  · have h := cut_gauge_mul_star (Γ := Γ) (dir := dir) hK C d₀ a m
    have hne := openCut_ne_zero (dir := dir) hK hd₀ a
    rw [if_neg (Ne.symm hm)] at h
    rw [openCut, dartGauge_eq, edgeChannels_openChannels Γ dir hd₀] at hne
    rw [dartGauge_eq, edgeChannels_openChannels Γ dir hd₀]
    by_cases hdir : dir (Γ.edge d₀) = d₀
    · rw [if_pos hdir] at hne ⊢
      exact star_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hne)
    · rw [if_neg hdir] at hne ⊢
      exact (mul_eq_zero.1 h).resolve_left fun h0 => hne (by rw [h0, star_zero])

/-- The conjugate gauge of given channels, summed over the bonds of vacuum strings, contracts two
bonds to those channels and such a bond. -/
theorem sum_star_dartGauge_mul (hK : IsBondGauge T K) (d : D) (i j : D → State T) (m : Bond T)
    (hj : ∀ d, (j d).2.2.1 = T.one)
    (hm : IsChannelBond T (edgeChannels Γ dir i d).1 (edgeChannels Γ dir i d).2 m) :
    ∑ p : Bond T, ∑ q : Bond T,
        (∑ x : M, star (dartGauge T Γ dir K d j p q (unitBond T x))) *
          dartGauge T Γ dir K d i p q m =
      if (i d = j d ∧ i (Γ.rot.symm d) = j (Γ.rot.symm d)) ∧ ∃ x, m = unitBond T x then 1
      else 0 := by
  have hjL : (edgeChannels Γ dir j d).1.2.2.1 = T.one := by
    rw [edgeChannels_eq]
    exact hj _
  have hjR : (edgeChannels Γ dir j d).2.2.2.1 = T.one := by
    rw [edgeChannels_eq]
    exact hj _
  have key : ∀ x : M,
      ∑ p : Bond T, ∑ q : Bond T, star (dartGauge T Γ dir K d j p q (unitBond T x)) *
          dartGauge T Γ dir K d i p q m =
        if (i d = j d ∧ i (Γ.rot.symm d) = j (Γ.rot.symm d)) ∧ m = unitBond T x then 1 else 0 := by
    intro x
    have hx := isChannelBond_unitBond hjL hjR x
    by_cases hdir : dir (Γ.edge d) = d
    · have h := hK.orthonormal _ _ _ _ m (unitBond T x) hm hx
      simp only [dartGauge_eq, if_pos hdir]
      simp only [mul_comm (star _)]
      rw [h]
      exact if_congr (by rw [← and_assoc, edgeChannels_eq_iff]) rfl rfl
    · have h := hK.orthonormal _ _ _ _ (unitBond T x) m hx hm
      simp only [dartGauge_eq, if_neg hdir, star_star]
      rw [h]
      refine if_congr ?_ rfl rfl
      rw [← and_assoc, edgeChannels_eq_iff]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1.symm, h2.symm⟩, h3.symm⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
  simp only [key]
  by_cases hh : (i d = j d ∧ i (Γ.rot.symm d) = j (Γ.rot.symm d)) ∧ ∃ x, m = unitBond T x
  · obtain ⟨hij, x, rfl⟩ := hh
    rw [if_pos ⟨hij, x, rfl⟩, Fintype.sum_eq_single x]
    · rw [if_pos ⟨hij, rfl⟩]
    · exact fun y hy => if_neg fun h => hy (unitBond_injective h.2).symm
  · rw [if_neg hh]
    exact Finset.sum_eq_zero fun x _ => if_neg fun h => hh ⟨h.1, x, h.2⟩

variable [DecidableEq V]

variable (Γ dir K) in
/-- The weight of a pair of families of bonds: at the leg the bonds of rise and fall, at the
other free darts the conjugate gauge of the vacuum channels, elsewhere vacuum bonds. -/
noncomputable def openCoeff (W : Finset V) (gl C : Finset D) (d₀ : D) (a : M)
    (β β' : D → Bond T) : ℂ :=
  ∏ d : D,
    if d ∈ freeDarts Γ W gl then
      if d = d₀ then
        if β d = riseBond T Γ dir C d₀ a ∧ β' d = fallBond T Γ dir C d₀ a then 1 else 0
      else ∑ x : M, star (dartGauge T Γ dir K d (openChannels T Γ dir C d₀ a) (β d) (β' d)
        (unitBond T x))
    else if β d = unitBond T T.one ∧ β' d = unitBond T T.one then 1 else 0

/-- The corners `C` are reached from the free darts other than the leg along glued darts. -/
def IsReached (Γ : CombinatorialMapB D V E F) (W : Finset V) (gl C : Finset D) (d₀ : D) : Prop :=
  ∀ Q : D → Prop, (∀ d, d ∉ C → Q d) →
    (∀ d ∈ freeDarts Γ W gl, d ≠ d₀ → Q d ∧ Q (Γ.rot.symm d)) →
    (∀ d ∈ gl, Q (Γ.rot.symm (Γ.flip d)) ↔ Q d) → ∀ d, Q d

/-- A chain of corners along glued darts whose last corner is beside a free dart other than the
leg is reached. -/
theorem isReached_of_list {W : Finset V} {gl C : Finset D} {d₀ e : D} (he : e ∈ freeDarts Γ W gl)
    (hne : e ≠ d₀) (l : List D) (c : D)
    (hchain : List.IsChain (fun x y => y ∈ gl ∧ Γ.rot.symm (Γ.flip y) = x) (l ++ [c]))
    (hlast : c = e ∨ c = Γ.rot.symm e) (hC : ∀ d ∈ C, d ∈ l ++ [c]) :
    IsReached Γ W gl C d₀ := by
  intro Q hout hend hstep d
  by_cases hd : d ∈ C
  · suffices h : ∀ x ∈ l ++ [c], Q x from h d (hC d hd)
    clear hC hd
    induction l with
    | nil =>
      intro x hx
      obtain rfl : x = c := List.mem_singleton.1 hx
      rcases hlast with rfl | rfl
      exacts [(hend _ he hne).1, (hend _ he hne).2]
    | cons a l ih =>
      rw [List.cons_append] at hchain ⊢
      intro x hx
      have hl := ih hchain.tail
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨hy, hyx⟩ := hchain.rel_head? (y := (l ++ [c]).head (by simp))
          (by simp [List.head?_eq_some_head])
        rw [← hyx]
        exact (hstep _ hy).2 (hl _ (List.head_mem _))
      · exact hl x hx
  · exact hout d hd

/-- **The contraction of an open string**: for channels of the two strings, proper on the glued
darts, and bonds that carry them, the weighted sum of the products of the gauges at the free darts
vanishes unless all channels are the vacuum, all bonds are those of vacuum strings and the leg
keeps the label `a`; then it is `openCut`. -/
theorem sum_openCoeff_mul_gauge (hK : IsNormalisedGauge T K) {W : Finset V} {gl C : Finset D}
    {d₀ : D} (hfree : d₀ ∈ freeDarts Γ W gl) (hd₀ : d₀ ∈ C ↔ Γ.rot.symm d₀ ∉ C)
    (hreach : IsReached Γ W gl C d₀) (a : M) (i : D → State T)
    (hi : ∀ d, IsChannel T (openLabels T Γ dir C d₀ a d) (T.dual (openLabels T Γ dir C d₀ a d))
      (i d))
    (hgl : ∀ d ∈ gl, i (Γ.rot.symm (Γ.flip d)) = i d) (μ : D → Bond T)
    (hμ : ∀ d ∈ freeDarts Γ W gl,
      IsChannelBond T (edgeChannels Γ dir i d).1 (edgeChannels Γ dir i d).2 (μ d)) :
    ∑ β : D → Bond T, ∑ β' : D → Bond T, openCoeff Γ dir K W gl C d₀ a β β' *
        ∏ d ∈ freeDarts Γ W gl, dartGauge T Γ dir K d i (β d) (β' d) (μ d) =
      if i = openChannels T Γ dir C d₀ a ∧ μ d₀ = unitBond T a ∧
          ∀ d ∈ freeDarts Γ W gl, ∃ x, μ d = unitBond T x then openCut Γ dir K C d₀ a
      else 0 := by
  classical
  set i₀ := openChannels T Γ dir C d₀ a with hi₀def
  let c : D → Bond T → Bond T → ℂ := fun d p q =>
    if d ∈ freeDarts Γ W gl then
      if d = d₀ then
        if p = riseBond T Γ dir C d₀ a ∧ q = fallBond T Γ dir C d₀ a then 1 else 0
      else ∑ x : M, star (dartGauge T Γ dir K d i₀ p q (unitBond T x))
    else if p = unitBond T T.one ∧ q = unitBond T T.one then 1 else 0
  let G : D → Bond T → Bond T → ℂ := fun d p q =>
    if d ∈ freeDarts Γ W gl then dartGauge T Γ dir K d i p q (μ d) else 1
  have hprod : ∀ β β' : D → Bond T, openCoeff Γ dir K W gl C d₀ a β β' *
      ∏ d ∈ freeDarts Γ W gl, dartGauge T Γ dir K d i (β d) (β' d) (μ d) =
        ∏ d : D, c d (β d) (β' d) * G d (β d) (β' d) := by
    intro β β'
    rw [Finset.prod_mul_distrib]
    congr 1
    simp [G, Finset.prod_ite_mem]
  simp only [hprod]
  rw [Finset.sum_congr rfl fun β _ =>
      (Fintype.prod_sum (fun d q => c d (β d) q * G d (β d) q)).symm,
    ← Fintype.prod_sum (fun d p => ∑ q, c d p q * G d p q)]
  have hloc : ∀ d : D, ∑ p, ∑ q, c d p q * G d p q =
      if d ∈ freeDarts Γ W gl then
        if d = d₀ then dartGauge T Γ dir K d i (riseBond T Γ dir C d₀ a)
          (fallBond T Γ dir C d₀ a) (μ d)
        else if (i d = i₀ d ∧ i (Γ.rot.symm d) = i₀ (Γ.rot.symm d)) ∧
            ∃ x, μ d = unitBond T x then 1 else 0
      else 1 := by
    intro d
    by_cases hd : d ∈ freeDarts Γ W gl
    · simp only [c, G, if_pos hd]
      by_cases h0 : d = d₀
      · simp [h0, ite_and]
      · simp only [if_neg h0]
        exact sum_star_dartGauge_mul hK.toIsBondGauge d i i₀ (μ d) (fun _ => rfl) (hμ d hd)
    · simp [c, G, hd, ite_and]
  simp only [hloc]
  by_cases hall : ∀ d ∈ freeDarts Γ W gl, d ≠ d₀ →
      (i d = i₀ d ∧ i (Γ.rot.symm d) = i₀ (Γ.rot.symm d)) ∧ ∃ x, μ d = unitBond T x
  · have hii : i = i₀ := by
      refine funext (hreach (fun d => i d = i₀ d) (fun d hd => ?_)
        (fun d hd hne => (hall d hd hne).1) (fun d hd => ?_))
      · have h := hi d
        rw [openLabels, if_neg hd, dual_vacuum T] at h
        rw [eq_pairChannel_of_isChannel_one h, hi₀def, openChannels, openLabels, if_neg hd]
      · rw [hgl d hd]
        by_cases hC : i₀ (Γ.rot.symm (Γ.flip d)) = i₀ d
        · rw [hC]
        · exfalso
          have h1 := (hi (Γ.rot.symm (Γ.flip d))).1
          have h2 := (hi d).1
          rw [hgl d hd] at h1
          exact hC (by rw [hi₀def, openChannels, openChannels, ← h1, ← h2])
    rw [Fintype.prod_eq_single d₀ fun d hne => ?_]
    · rw [if_pos hfree, if_pos rfl, hii, dartGauge_leg hK hd₀ a (μ d₀)]
      refine if_congr ⟨fun h => ⟨rfl, h, fun d hd => ?_⟩, fun h => h.2.1⟩ rfl rfl
      by_cases h0 : d = d₀
      · exact ⟨a, h0 ▸ h⟩
      · exact (hall d hd h0).2
    · by_cases hd : d ∈ freeDarts Γ W gl
      · rw [if_pos hd, if_neg hne, if_pos (hall d hd hne)]
      · rw [if_neg hd]
  · rw [if_neg fun h => hall fun d hd _ => ⟨⟨congrFun h.1 d, congrFun h.1 _⟩, h.2.2 d hd⟩]
    push Not at hall
    obtain ⟨d, hd, hne, hh⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ d) ?_
    rw [if_pos hd, if_neg hne, if_neg fun h => ?_]
    obtain ⟨x, hx⟩ := h.2
    exact hh h.1 x hx

variable [Fintype V]

/-- A string operator vanishes unless the bond at each free dart carries its two corner labels. -/
theorem net_eq_zero_of_not_fits (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent) {W : Finset V}
    {gl : Finset D} {σ : D → M} {β : D → Bond T} {d : D} (hd : d ∈ freeDarts Γ W gl)
    (h : ¬((β d).1.1 = σ (leftCorner Γ dir d) ∧ (β d).2.2.1 = T.dual (σ (rightCorner Γ dir d)) ∧
      (β d).1.2.2.1 = (β d).2.1)) : net T Γ dir W gl σ β = 0 := by
  simp only [freeDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hd
  ext y' y
  simp only [net, Matrix.of_apply, Matrix.zero_apply]
  split_ifs with hW
  · refine Finset.sum_eq_zero fun g _ => ?_
    split_ifs with hg
    · by_contra hne
      have hfit := bondFits_of_term_ne_zero hb hΓ hne hd.1
      rw [hg.2 d hd.2] at hfit
      exact h ⟨hfit.1, hfit.2.1, hfit.2.2.2.1⟩
    · rfl
  · rfl

/-- A string operator writes at a free dart the label where its bond ends. -/
theorem stateLabel_eq_of_net_ne_zero (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent)
    {W : Finset V} {gl : Finset D} {σ : D → M} {β : D → Bond T} {d : D}
    (hd : d ∈ freeDarts Γ W gl) {y' y : V → State T} (h : net T Γ dir W gl σ β y' y ≠ 0) :
    stateLabel Γ dir (y' (Γ.vert d)) d = (β d).2.2.2.1 := by
  simp only [freeDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hd
  simp only [net, Matrix.of_apply] at h
  split_ifs at h with hW
  · obtain ⟨g, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split_ifs at hne with hg
    · have hfit := bondFits_of_term_ne_zero hb hΓ hne hd.1
      rw [hg.2 d hd.2] at hfit
      exact hfit.2.2.2.2.symm
    · exact absurd rfl hne
  · exact absurd rfl h

variable (Γ dir K) in
/-- The string laid first, with the bonds `β'` at the free darts; it is zero unless its bond at
the leg takes the label `a` to the vacuum. -/
noncomputable def openEmpty (W : Finset V) (gl C : Finset D) (d₀ : D) (a : M)
    (β' : D → Bond T) : Matrix (V → State T) (V → State T) ℂ :=
  if β' d₀ = fallBond T Γ dir C d₀ a then
    net T Γ dir W gl (fun d => T.dual (openLabels T Γ dir C d₀ a d)) β'
  else 0

variable (Γ dir K) in
/-- The string laid last, contracted with the bonds `β'` of the string laid first. -/
noncomputable def openReturn (W : Finset V) (gl C : Finset D) (d₀ : D) (a : M)
    (β' : D → Bond T) : Matrix (V → State T) (V → State T) ℂ :=
  (openCut Γ dir K C d₀ a)⁻¹ • ∑ β : D → Bond T,
    openCoeff Γ dir K W gl C d₀ a β β' • net T Γ dir W gl (openLabels T Γ dir C d₀ a) β

/-- **The first string empties the leg.** -/
theorem stateLabel_eq_one_of_openEmpty (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent)
    {W : Finset V} {gl C : Finset D} {d₀ : D} (hfree : d₀ ∈ freeDarts Γ W gl) {a : M}
    {β' : D → Bond T} {y' y : V → State T} (h : openEmpty Γ dir W gl C d₀ a β' y' y ≠ 0) :
    stateLabel Γ dir (y' (Γ.vert d₀)) d₀ = T.one := by
  unfold openEmpty at h
  split_ifs at h with hf
  · rw [stateLabel_eq_of_net_ne_zero hb hΓ hfree h, hf]
    by_cases hl : OnLeft Γ dir C d₀
    · rw [fallBond, if_pos hl]; rfl
    · rw [fallBond, if_neg hl]; rfl
  · exact absurd rfl h

omit [Fintype V] in
/-- The weight vanishes unless the bond of the first string at the leg empties it. -/
theorem openCoeff_eq_zero {W : Finset V} {gl C : Finset D} {d₀ : D}
    (hfree : d₀ ∈ freeDarts Γ W gl) (a : M) (β β' : D → Bond T)
    (h : β' d₀ ≠ fallBond T Γ dir C d₀ a) : openCoeff Γ dir K W gl C d₀ a β β' = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ d₀) (by
    rw [if_pos hfree, if_pos rfl, if_neg fun hh => h hh.2])

/-- **The strings restore every vector**: the product of the two strings, summed over the labels
and the bonds, is the vacuum strings on the region. -/
theorem sum_openReturn_mul_openEmpty (hK : IsNormalisedGauge T K) (hb : Γ.IsBranching dir)
    (hΓ : Γ.IsTrivalent) {W : Finset V} {gl C : Finset D} (hR : IsRegion Γ W gl) {d₀ : D}
    (hfree : d₀ ∈ freeDarts Γ W gl) (hd₀ : d₀ ∈ C ↔ Γ.rot.symm d₀ ∉ C)
    (hreach : IsReached Γ W gl C d₀)
    (hC : ∀ d ∈ gl, Γ.rot.symm (Γ.flip d) ∈ C ↔ d ∈ C)
    (hCW : ∀ d ∈ C, Γ.vert d ∈ W) :
    ∑ a : M, ∑ β' : D → Bond T,
        openReturn Γ dir K W gl C d₀ a β' * openEmpty Γ dir W gl C d₀ a β' =
      loopNet T Γ dir W gl fun _ => T.one := by
  classical
  set I : M → Finset (D → State T) := fun a => channelLabellings T Γ W gl
    (openLabels T Γ dir C d₀ a) fun d => T.dual (openLabels T Γ dir C d₀ a d)
  set B : Finset (D → Bond T) := freeBonds T Γ W gl
  have hB : ∀ μ, μ ∈ B ↔ ∀ d, d ∉ freeDarts Γ W gl → μ d = unitBond T T.one :=
    fun μ => by simp [B, freeBonds]
  have hvac : (vacuumChannel T : State T) = pairChannel T T.one := eq_pairChannel rfl
  have hI : ∀ a i, i ∈ I a ↔
      (∀ d, Γ.vert d ∈ W → IsChannel T (openLabels T Γ dir C d₀ a d)
        (T.dual (openLabels T Γ dir C d₀ a d)) (i d)) ∧
      (∀ d, Γ.vert d ∉ W → i d = pairChannel T T.one) ∧ IsStringLabelling Γ gl i :=
    fun a i => by rw [← hvac]; exact mem_channelLabellings
  have hmul : ∀ a β β',
      net T Γ dir W gl (openLabels T Γ dir C d₀ a) β *
          net T Γ dir W gl (fun d => T.dual (openLabels T Γ dir C d₀ a d)) β' =
        ∑ i ∈ I a, ∑ μ ∈ B,
          (∏ d ∈ freeDarts Γ W gl, dartGauge T Γ dir K d i (β d) (β' d) (μ d)) •
            net T Γ dir W gl (fun d => (i d).2.2.1) μ :=
    fun a β β' => net_mul_net hK.toIsBondGauge hΓ hb hR _ _ β β'
  have hterm : ∀ a : M, ∑ β' : D → Bond T,
      openReturn Γ dir K W gl C d₀ a β' * openEmpty Γ dir W gl C d₀ a β' =
        ∑ μ ∈ B, if μ d₀ = unitBond T a ∧ ∀ d ∈ freeDarts Γ W gl, ∃ x, μ d = unitBond T x
          then net T Γ dir W gl (fun _ => T.one) μ else 0 := by
    intro a
    set σ := openLabels T Γ dir C d₀ a with hσ
    set i₀ := openChannels T Γ dir C d₀ a with hi₀def
    have hi₀ : i₀ ∈ I a := by
      refine (hI a i₀).2 ⟨fun d _ => ⟨rfl, rfl⟩, fun d hd => ?_, fun d hd => ?_⟩
      · rw [hi₀def, openChannels, openLabels, if_neg fun h => hd (hCW d h)]
      · simp only [hi₀def, openChannels, openLabels, hC d hd]
    have hprod : ∀ β', openReturn Γ dir K W gl C d₀ a β' * openEmpty Γ dir W gl C d₀ a β' =
        (openCut Γ dir K C d₀ a)⁻¹ • ∑ β, openCoeff Γ dir K W gl C d₀ a β β' •
          (net T Γ dir W gl σ β * net T Γ dir W gl (fun d => T.dual (σ d)) β') := by
      intro β'
      rw [openReturn, Matrix.smul_mul, Matrix.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Matrix.smul_mul, openEmpty]
      split_ifs with h
      · rfl
      · rw [openCoeff_eq_zero hfree a β β' h, zero_smul, zero_smul]
    simp only [hprod, hσ, hmul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_congr rfl fun β' _ => Finset.sum_comm, Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (D → Bond T))) (t := B),
      ← Finset.sum_smul, ← Finset.mul_sum]
    have hval : ∀ i ∈ I a, ∀ μ : D → Bond T,
        ((openCut Γ dir K C d₀ a)⁻¹ * ∑ β' : D → Bond T, ∑ β : D → Bond T,
          openCoeff Γ dir K W gl C d₀ a β β' *
            ∏ d ∈ freeDarts Γ W gl, dartGauge T Γ dir K d i (β d) (β' d) (μ d)) •
            net T Γ dir W gl (fun d => (i d).2.2.1) μ =
          if i = i₀ ∧ μ d₀ = unitBond T a ∧ ∀ d ∈ freeDarts Γ W gl, ∃ x, μ d = unitBond T x
          then net T Γ dir W gl (fun _ => T.one) μ else 0 := by
      intro i hi μ
      obtain ⟨hch, hout, hlab⟩ := (hI a i).1 hi
      by_cases hμ : ∀ d ∈ freeDarts Γ W gl,
          IsChannelBond T (edgeChannels Γ dir i d).1 (edgeChannels Γ dir i d).2 (μ d)
      · have hi' : ∀ d, IsChannel T (σ d) (T.dual (σ d)) (i d) := fun d => by
          by_cases hd : Γ.vert d ∈ W
          · exact hch d hd
          · rw [hout d hd, hσ, openLabels, if_neg fun h => hd (hCW d h)]
            exact ⟨rfl, rfl⟩
        rw [Finset.sum_comm, sum_openCoeff_mul_gauge hK hfree hd₀ hreach a i hi' hlab μ hμ]
        by_cases h : i = i₀ ∧ μ d₀ = unitBond T a ∧
            ∀ d ∈ freeDarts Γ W gl, ∃ x, μ d = unitBond T x
        · rw [if_pos h, if_pos h, inv_mul_cancel₀ (openCut_ne_zero hK hd₀ a), one_smul, h.1]
          rfl
        · rw [if_neg h, if_neg h, mul_zero, zero_smul]
      · rw [if_neg]
        · push Not at hμ
          obtain ⟨d, hd, hnot⟩ := hμ
          rw [net_eq_zero_of_not_fits hb hΓ hd, smul_zero]
          rintro ⟨h1, h2, h3⟩
          refine hnot ?_
          rw [edgeChannels_eq]
          exact ⟨h1, h2, h3⟩
        · rintro ⟨rfl, h1, h2⟩
          refine hμ fun d hd => ?_
          obtain ⟨x, hx⟩ := h2 d hd
          rw [hx, edgeChannels_eq]
          exact isChannelBond_unitBond rfl rfl x
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun μ _ => hval i hi μ,
      Finset.sum_eq_single_of_mem i₀ hi₀ fun i _ hne =>
        Finset.sum_eq_zero fun μ _ => if_neg fun h => hne h.1]
    simp only [true_and]
  simp only [hterm, loopNet]
  rw [Finset.sum_comm, ← Finset.sum_filter]
  refine Finset.sum_subset_zero_on_sdiff ?_ (fun μ hμ => ?_) (fun μ hμ => ?_) |>.symm
  · intro μ hμ
    exact (hB μ).2 (Finset.mem_filter.1 hμ).2.2
  · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hμ
    refine Finset.sum_eq_zero fun a _ => if_neg fun h => hμ.2 ⟨h.2, (hB μ).1 hμ.1⟩
  · obtain ⟨h1, -⟩ := (Finset.mem_filter.1 hμ).2
    obtain ⟨x, hx⟩ := h1 d₀ hfree
    rw [Fintype.sum_eq_single x fun a ha => if_neg fun h => ha
      (unitBond_injective (hx.symm.trans h.1)).symm, if_pos ⟨hx, h1⟩]

end LatticeConjectures.LevinWenNet
