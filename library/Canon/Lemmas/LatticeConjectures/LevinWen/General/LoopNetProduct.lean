import Canon.Lemmas.FusionTheory.Duality
import Canon.Lemmas.LatticeConjectures.LevinWen.General.NetProduct
import Canon.Lemmas.LatticeConjectures.LevinWen.General.FaceMove
import Canon.Lemmas.LatticeConjectures.LevinWen.General.OpenString
import Canon.Lemmas.LatticeConjectures.LevinWen.Corner.Units

/-!
# Products of loops with loops and with strings

The consequences of the product of two string operators for strings that keep away from the free
darts. Two such operators multiply to a sum over channels of such operators. Where two labellings
are vacuum in turn, their product is one operator in either order, so loops commute with strings
at other corners. A loop round one face multiplies by the fusion rules, so the plaquette operator
is idempotent, and plaquette operators commute.

## Main results

* `LatticeConjectures.LevinWenNet.loopNet_mul_loopNet`.
* `LatticeConjectures.LevinWenNet.loopNet_mul_net_of_disjoint`, `net_mul_loopNet_of_disjoint`.
* `LatticeConjectures.LevinWenNet.netPlaquette_mul_self`, `commute_netPlaquette`,
  `commute_netPlaquette_vacuum`, `commute_netPlaquette_net`.
-/

-- the sums over bonds need a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] {T : FusionTheory M} {Γ : CombinatorialMapB D V E F} {dir : E → D}
  {K : Bond T → Bond T → State T → State T → Bond T → ℂ}

/-- The channel of a string laid before a vacuum string. -/
def channelUnitL (T : FusionTheory M) (s : M) : State T :=
  ⟨s, T.one, s, T.unitL s⟩

/-- The channel of a vacuum string laid before a string. -/
def channelUnitR (T : FusionTheory M) (t : M) : State T :=
  ⟨T.one, t, t, T.unitR t⟩

/-- The unit channels of the vacuum are the vacuum channel. -/
theorem channelUnit_one :
    channelUnitL T T.one = vacuumChannel T ∧ channelUnitR T T.one = vacuumChannel T := by
  refine ⟨rfl, ?_⟩
  rw [channelUnitR, vacuumChannel, T.unitR_one]

/-- A channel with the vacuum as first string is a unit channel. -/
theorem eq_channelUnitR {t : M} {i : State T} (h : IsChannel T T.one t i) :
    i = channelUnitR T t := by
  obtain ⟨a, b, c, x⟩ := i
  obtain ⟨rfl, rfl⟩ : a = T.one ∧ b = t := h
  obtain rfl := T.vacuum_left _ _ x
  rw [T.unitR_unique _ x]
  rfl

/-- A channel with the vacuum as second string is a unit channel. -/
theorem eq_channelUnitL {s : M} {i : State T} (h : IsChannel T s T.one i) :
    i = channelUnitL T s := by
  obtain ⟨a, b, c, x⟩ := i
  obtain ⟨rfl, rfl⟩ : a = s ∧ b = T.one := h
  obtain rfl := T.vacuum_right _ _ x
  rw [T.unitL_unique _ x]
  rfl

variable (Γ) in
/-- A property of the two corners beside a dart, read along the orientation, is one of both. -/
theorem corners_iff (d : D) (p : D → Prop) :
    (p (leftCorner Γ dir d) ∧ p (rightCorner Γ dir d)) ↔ (p d ∧ p (Γ.rot.symm d)) := by
  unfold leftCorner rightCorner
  split_ifs
  · exact Iff.rfl
  · exact and_comm

/-- The change of variables at a dart reads the channels at its two corners, on the left and on
the right of its edge. -/
theorem dartGauge_corners (d : D) (i : D → State T) (p q m : Bond T) :
    dartGauge T Γ dir K d i p q m =
      if dir (Γ.edge d) = d then K p q (i (leftCorner Γ dir d)) (i (rightCorner Γ dir d)) m
      else star (K p q (i (leftCorner Γ dir d)) (i (rightCorner Γ dir d)) m) := by
  unfold dartGauge leftCorner rightCorner
  split_ifs <;> rfl

/-- Laid first, a vacuum string changes nothing at a dart. -/
theorem dartGauge_mul_unit (hK : IsNormalisedGauge T K) {p : Bond T} {l r : M}
    (hl : p.1.1 = l) (hr : p.2.2.1 = T.dual r) (hc : p.1.2.2.1 = p.2.1) (x : M) (d : D)
    (i : D → State T) (m : Bond T) :
    dartGauge T Γ dir K d i p (unitBond T x) m =
      if x = p.1.2.1 ∧ m = p ∧ i (leftCorner Γ dir d) = channelUnitL T l ∧
          i (rightCorner Γ dir d) = channelUnitL T r then 1 else 0 := by
  rw [dartGauge_corners, hK.mul_unit _ _ _ _ _ hc]
  subst hl
  have e : T.dual p.2.2.1 = r := by rw [hr, T.dual_dual]
  subst e
  split_ifs <;> simp_all [channelUnitL]

/-- Laid last, a vacuum string changes nothing at a dart. -/
theorem dartGauge_unit_mul (hK : IsNormalisedGauge T K) {q : Bond T} {l r : M}
    (hl : q.1.1 = l) (hr : q.2.2.1 = T.dual r) (hc : q.1.2.2.1 = q.2.1) (x : M) (d : D)
    (i : D → State T) (m : Bond T) :
    dartGauge T Γ dir K d i (unitBond T x) q m =
      if x = q.2.2.2.1 ∧ m = q ∧ i (leftCorner Γ dir d) = channelUnitR T l ∧
          i (rightCorner Γ dir d) = channelUnitR T r then 1 else 0 := by
  rw [dartGauge_corners, hK.unit_mul _ _ _ _ _ hc]
  subst hl
  have e : T.dual q.2.2.1 = r := by rw [hr, T.dual_dual]
  subst e
  split_ifs <;> simp_all [channelUnitR]

variable [DecidableEq V] [Fintype V]

omit [Fintype V] in
/-- The labels on the free darts give the vacuum bonds there, each once. -/
theorem sum_loopBonds {A : Type*} [AddCommMonoid A] (W : Finset V) (gl : Finset D)
    (f : (D → Bond T) → A) :
    ∑ β ∈ loopBonds T Γ W gl, f β =
      ∑ x ∈ Finset.univ.filter (fun x : D → M => ∀ d, d ∉ freeDarts Γ W gl → x d = T.one),
        f fun d => unitBond T (x d) := by
  refine Finset.sum_nbij' (fun β d => (β d).1.2.1) (fun x d => unitBond T (x d)) ?_ ?_ ?_ ?_ ?_
  · intro β hβ
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun d hd => ?_⟩
    change (β d).1.2.1 = T.one
    rw [(Finset.mem_filter.1 hβ).2.2 d hd]
    rfl
  · intro x hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun d _ => ⟨_, rfl⟩,
      fun d hd => congrArg (unitBond T) ((Finset.mem_filter.1 hx).2 d hd)⟩
  · intro β hβ
    funext d
    by_cases hd : d ∈ freeDarts Γ W gl
    · obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hβ).2.1 d hd
      dsimp only
      rw [hx]
      rfl
    · dsimp only
      rw [(Finset.mem_filter.1 hβ).2.2 d hd]
      rfl
  · exact fun x _ => rfl
  · intro β hβ
    congr 1
    funext d
    change β d = unitBond T (β d).1.2.1
    by_cases hd : d ∈ freeDarts Γ W gl
    · obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hβ).2.1 d hd
      rw [hx]
      rfl
    · rw [(Finset.mem_filter.1 hβ).2.2 d hd]
      rfl

/-- Two string operators away from the free darts multiply to the sum over the channels that are
vacuum beside the free darts. -/
theorem loopNet_mul_loopNet (hK : IsNormalisedGauge T K) (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl)
    (σ τ : D → M) :
    loopNet T Γ dir W gl σ * loopNet T Γ dir W gl τ =
      ∑ i ∈ channelLabellings T Γ W gl σ τ,
        if ∀ d ∈ freeDarts Γ W gl, i d = vacuumChannel T ∧ i (Γ.rot.symm d) = vacuumChannel T then
          loopNet T Γ dir W gl fun d => (i d).2.2.1
        else 0 := by
  classical
  simp only [loopNet_eq_sum, Finset.sum_mul, Finset.mul_sum,
    net_mul_net hK.toIsBondGauge hΓ hdir hR, sum_loopBonds (T := T)]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  set X := Finset.univ.filter fun x : D → M => ∀ d, d ∉ freeDarts Γ W gl → x d = T.one
  have hgauge : ∀ (x y : D → M) (μ : D → Bond T),
      ∏ d ∈ freeDarts Γ W gl,
          dartGauge T Γ dir K d i (unitBond T (x d)) (unitBond T (y d)) (μ d) =
        if ∀ d ∈ freeDarts Γ W gl, y d = x d ∧ μ d = unitBond T (x d) ∧
            i d = vacuumChannel T ∧ i (Γ.rot.symm d) = vacuumChannel T then 1 else 0 := by
    intro x y μ
    refine (Finset.prod_congr rfl fun d _ => ?_).trans
      (Finset.prod_boole.trans (by congr))
    rw [dartGauge_mul_unit hK (l := T.one) (r := T.one) rfl (dual_vacuum T).symm rfl,
      channelUnit_one.1]
    exact if_congr (by rw [corners_iff Γ d fun c => i c = vacuumChannel T]; rfl) rfl rfl
  by_cases hi : ∀ d ∈ freeDarts Γ W gl, i d = vacuumChannel T ∧ i (Γ.rot.symm d) = vacuumChannel T
  · rw [if_pos hi]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_eq_single_of_mem x hx, Finset.sum_eq_single_of_mem (fun d => unitBond T (x d))]
    · rw [hgauge, if_pos fun d hd => ⟨rfl, rfl, hi d hd⟩, one_smul]
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        fun d hd => congrArg (unitBond T) ((Finset.mem_filter.1 hx).2 d hd)⟩
    · intro μ hμ hne
      rw [hgauge, if_neg, zero_smul]
      refine fun h => hne (funext fun d => ?_)
      by_cases hd : d ∈ freeDarts Γ W gl
      · exact (h d hd).2.1
      · rw [(Finset.mem_filter.1 hμ).2 d hd, (Finset.mem_filter.1 hx).2 d hd]
    · intro y hy hne
      refine Finset.sum_eq_zero fun μ _ => ?_
      rw [hgauge, if_neg, zero_smul]
      refine fun h => hne (funext fun d => ?_)
      by_cases hd : d ∈ freeDarts Γ W gl
      · exact (h d hd).1.symm
      · rw [(Finset.mem_filter.1 hy).2 d hd, (Finset.mem_filter.1 hx).2 d hd]
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
      Finset.sum_eq_zero fun μ _ => ?_
    rw [hgauge, if_neg fun h => hi fun d hd => (h d hd).2.2, zero_smul]

/-- The label of two strings of which one is vacuum at each corner. -/
def joinLabels (T : FusionTheory M) (σ τ : D → M) (d : D) : M :=
  if σ d = T.one then τ d else σ d

omit [Fintype D] [DecidableEq D] in
/-- Where one of two labellings is the vacuum at each corner, joining them is symmetric. -/
theorem joinLabels_comm {σ τ : D → M} {d : D} (h : σ d = T.one ∨ τ d = T.one) :
    joinLabels T σ τ d = joinLabels T τ σ d := by
  unfold joinLabels
  rcases h with h | h <;> by_cases h' : σ d = T.one <;> simp_all

omit [Fintype V] in
/-- For two labellings of which one is vacuum at each corner, the one family of channels. -/
theorem channelLabellings_disjoint {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl)
    {σ τ : D → M} (h : ∀ d, Γ.vert d ∈ W → σ d = T.one ∨ τ d = T.one)
    (hσ : IsStringLabelling Γ gl σ) (hτ : IsStringLabelling Γ gl τ) :
    channelLabellings T Γ W gl σ τ = {fun d => if Γ.vert d ∈ W then
      (if σ d = T.one then channelUnitR T (τ d) else channelUnitL T (σ d))
      else vacuumChannel T} := by
  ext i
  rw [mem_channelLabellings, Finset.mem_singleton]
  constructor
  · rintro ⟨hin, hout, -⟩
    funext d
    by_cases hd : Γ.vert d ∈ W
    · rw [if_pos hd]
      by_cases h1 : σ d = T.one
      · rw [if_pos h1]
        exact eq_channelUnitR (h1 ▸ hin d hd)
      · rw [if_neg h1]
        exact eq_channelUnitL ((h d hd).resolve_left h1 ▸ hin d hd)
    · rw [if_neg hd]
      exact hout d hd
  · rintro rfl
    refine ⟨fun d hd => ?_, fun d hd => if_neg hd, fun d hd => ?_⟩
    · dsimp only
      rw [if_pos hd]
      by_cases h1 : σ d = T.one
      · rw [if_pos h1, h1]
        exact ⟨rfl, rfl⟩
      · rw [if_neg h1, (h d hd).resolve_left h1]
        exact ⟨rfl, rfl⟩
    · have hw : Γ.vert (Γ.rot.symm (Γ.flip d)) ∈ W := by
        have := hR.vert_mem _ (hR.flip_mem d hd)
        rwa [← vert_rot_apply Γ (Γ.rot.symm (Γ.flip d)), Equiv.apply_symm_apply]
      dsimp only
      rw [if_pos (hR.vert_mem d hd), if_pos hw, hσ d hd, hτ d hd]

omit [DecidableEq V] [Fintype V] in
/-- Both corners beside a dart stand at its vertex. -/
theorem vert_corners (d : D) :
    Γ.vert (leftCorner Γ dir d) = Γ.vert d ∧ Γ.vert (rightCorner Γ dir d) = Γ.vert d := by
  have h : Γ.vert (Γ.rot.symm d) = Γ.vert d :=
    (vert_rot_apply Γ (Γ.rot.symm d)).symm.trans (by rw [Equiv.apply_symm_apply])
  unfold leftCorner rightCorner
  split_ifs <;> simp [h]

/-- A loop laid after a string at other corners gives the joined string. -/
theorem loopNet_mul_net_of_disjoint (hK : IsNormalisedGauge T K) (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl)
    {σ τ : D → M} (h : ∀ d, Γ.vert d ∈ W → σ d = T.one ∨ τ d = T.one)
    (hσ : IsStringLabelling Γ gl σ) (hτ : IsStringLabelling Γ gl τ)
    (hfree : ∀ d ∈ freeDarts Γ W gl, σ d = T.one ∧ σ (Γ.rot.symm d) = T.one) (β : D → Bond T) :
    loopNet T Γ dir W gl σ * net T Γ dir W gl τ β =
      net T Γ dir W gl (joinLabels T σ τ) β := by
  classical
  have hjoin : ∀ d ∈ freeDarts Γ W gl, joinLabels T σ τ (leftCorner Γ dir d) =
      τ (leftCorner Γ dir d) ∧ joinLabels T σ τ (rightCorner Γ dir d) =
      τ (rightCorner Γ dir d) := by
    intro d hd
    obtain ⟨h1, h2⟩ := (corners_iff Γ (dir := dir) d fun c => σ c = T.one).2 (hfree d hd)
    exact ⟨if_pos h1, if_pos h2⟩
  by_cases hfit : ∀ d ∈ freeDarts Γ W gl, (β d).1.1 = τ (leftCorner Γ dir d) ∧
      (β d).2.2.1 = T.dual (τ (rightCorner Γ dir d)) ∧ (β d).1.2.2.1 = (β d).2.1
  swap
  · simp only [not_forall] at hfit
    obtain ⟨d, hd, hne⟩ := hfit
    rw [net_eq_zero_of_not_fits hdir hΓ hd hne, mul_zero,
      net_eq_zero_of_not_fits hdir hΓ hd (by rwa [(hjoin d hd).1, (hjoin d hd).2])]
  rw [loopNet_eq_sum, Finset.sum_mul]
  simp only [net_mul_net hK.toIsBondGauge hΓ hdir hR, channelLabellings_disjoint hR h hσ hτ,
    Finset.sum_singleton]
  set i : D → State T := fun d => if Γ.vert d ∈ W then
      (if σ d = T.one then channelUnitR T (τ d) else channelUnitL T (σ d))
      else vacuumChannel T
  have hcorner : ∀ d ∈ freeDarts Γ W gl,
      i (leftCorner Γ dir d) = channelUnitR T (τ (leftCorner Γ dir d)) ∧
        i (rightCorner Γ dir d) = channelUnitR T (τ (rightCorner Γ dir d)) := by
    intro d hd
    obtain ⟨h1, h2⟩ := (corners_iff Γ (dir := dir) d fun c => σ c = T.one).2 (hfree d hd)
    obtain ⟨v1, v2⟩ := vert_corners (Γ := Γ) (dir := dir) d
    have hw := (Finset.mem_filter.1 hd).2.1
    exact ⟨(if_pos (v1.symm ▸ hw)).trans (if_pos h1), (if_pos (v2.symm ▸ hw)).trans (if_pos h2)⟩
  have hgauge : ∀ (x : D → M) (μ : D → Bond T),
      ∏ d ∈ freeDarts Γ W gl, dartGauge T Γ dir K d i (unitBond T (x d)) (β d) (μ d) =
        if ∀ d ∈ freeDarts Γ W gl, x d = (β d).2.2.2.1 ∧ μ d = β d then 1 else 0 := by
    intro x μ
    refine (Finset.prod_congr rfl fun d hd => ?_).trans
      (Finset.prod_boole.trans (by congr))
    rw [dartGauge_unit_mul hK (hfit d hd).1 (hfit d hd).2.1 (hfit d hd).2.2]
    exact if_congr ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hcorner d hd⟩⟩ rfl rfl
  rw [sum_loopBonds, Finset.sum_eq_single_of_mem
    (fun d => if d ∈ freeDarts Γ W gl then (β d).2.2.2.1 else T.one)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun d hd => if_neg hd⟩),
    Finset.sum_eq_single_of_mem (s := freeBonds T Γ W gl)
      (fun d => if d ∈ freeDarts Γ W gl then β d else unitBond T T.one)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun d hd => if_neg hd⟩)]
  · rw [hgauge, if_pos fun d hd => ⟨if_pos hd, if_pos hd⟩, one_smul]
    refine net_congr hΓ hdir hR (fun d hd => ?_) fun d hd => if_pos hd
    refine (congrArg (fun c : State T => c.2.2.1) (if_pos hd)).trans ?_
    rw [apply_ite fun c : State T => c.2.2.1]
    rfl
  · intro μ hμ hne
    rw [hgauge, if_neg, zero_smul]
    refine fun h => hne (funext fun d => ?_)
    split_ifs with hd
    · exact (h d hd).2
    · exact (Finset.mem_filter.1 hμ).2 d hd
  · intro x hx hne
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [hgauge, if_neg, zero_smul]
    refine fun h => hne (funext fun d => ?_)
    split_ifs with hd
    · exact (h d hd).1
    · exact (Finset.mem_filter.1 hx).2 d hd

/-- A string laid after a loop at other corners gives the joined string. -/
theorem net_mul_loopNet_of_disjoint (hK : IsNormalisedGauge T K) (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl)
    {σ τ : D → M} (h : ∀ d, Γ.vert d ∈ W → σ d = T.one ∨ τ d = T.one)
    (hσ : IsStringLabelling Γ gl σ) (hτ : IsStringLabelling Γ gl τ)
    (hfree : ∀ d ∈ freeDarts Γ W gl, σ d = T.one ∧ σ (Γ.rot.symm d) = T.one) (β : D → Bond T) :
    net T Γ dir W gl τ β * loopNet T Γ dir W gl σ =
      net T Γ dir W gl (joinLabels T σ τ) β := by
  classical
  have hjoin : ∀ d ∈ freeDarts Γ W gl, joinLabels T σ τ (leftCorner Γ dir d) =
      τ (leftCorner Γ dir d) ∧ joinLabels T σ τ (rightCorner Γ dir d) =
      τ (rightCorner Γ dir d) := by
    intro d hd
    obtain ⟨h1, h2⟩ := (corners_iff Γ (dir := dir) d fun c => σ c = T.one).2 (hfree d hd)
    exact ⟨if_pos h1, if_pos h2⟩
  by_cases hfit : ∀ d ∈ freeDarts Γ W gl, (β d).1.1 = τ (leftCorner Γ dir d) ∧
      (β d).2.2.1 = T.dual (τ (rightCorner Γ dir d)) ∧ (β d).1.2.2.1 = (β d).2.1
  swap
  · simp only [not_forall] at hfit
    obtain ⟨d, hd, hne⟩ := hfit
    rw [net_eq_zero_of_not_fits hdir hΓ hd hne, zero_mul,
      net_eq_zero_of_not_fits hdir hΓ hd (by rwa [(hjoin d hd).1, (hjoin d hd).2])]
  rw [loopNet_eq_sum, Finset.mul_sum]
  simp only [net_mul_net hK.toIsBondGauge hΓ hdir hR,
    channelLabellings_disjoint hR (fun d hd => (h d hd).symm) hτ hσ, Finset.sum_singleton]
  set i : D → State T := fun d => if Γ.vert d ∈ W then
      (if τ d = T.one then channelUnitR T (σ d) else channelUnitL T (τ d))
      else vacuumChannel T
  have hcorner : ∀ d ∈ freeDarts Γ W gl,
      i (leftCorner Γ dir d) = channelUnitL T (τ (leftCorner Γ dir d)) ∧
        i (rightCorner Γ dir d) = channelUnitL T (τ (rightCorner Γ dir d)) := by
    intro d hd
    obtain ⟨h1, h2⟩ := (corners_iff Γ (dir := dir) d fun c => σ c = T.one).2 (hfree d hd)
    obtain ⟨v1, v2⟩ := vert_corners (Γ := Γ) (dir := dir) d
    have hw := (Finset.mem_filter.1 hd).2.1
    refine ⟨(if_pos (v1.symm ▸ hw)).trans ?_, (if_pos (v2.symm ▸ hw)).trans ?_⟩ <;>
      split_ifs with ht <;> simp [ht, h1, h2, channelUnit_one]
  have hgauge : ∀ (x : D → M) (μ : D → Bond T),
      ∏ d ∈ freeDarts Γ W gl, dartGauge T Γ dir K d i (β d) (unitBond T (x d)) (μ d) =
        if ∀ d ∈ freeDarts Γ W gl, x d = (β d).1.2.1 ∧ μ d = β d then 1 else 0 := by
    intro x μ
    refine (Finset.prod_congr rfl fun d hd => ?_).trans
      (Finset.prod_boole.trans (by congr))
    rw [dartGauge_mul_unit hK (hfit d hd).1 (hfit d hd).2.1 (hfit d hd).2.2]
    exact if_congr ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hcorner d hd⟩⟩ rfl rfl
  rw [sum_loopBonds, Finset.sum_eq_single_of_mem
    (fun d => if d ∈ freeDarts Γ W gl then (β d).1.2.1 else T.one)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun d hd => if_neg hd⟩),
    Finset.sum_eq_single_of_mem (s := freeBonds T Γ W gl)
      (fun d => if d ∈ freeDarts Γ W gl then β d else unitBond T T.one)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun d hd => if_neg hd⟩)]
  · rw [hgauge, if_pos fun d hd => ⟨if_pos hd, if_pos hd⟩, one_smul]
    refine net_congr hΓ hdir hR (fun d hd => ?_) fun d hd => if_pos hd
    rw [joinLabels_comm (h d hd)]
    refine (congrArg (fun c : State T => c.2.2.1) (if_pos hd)).trans ?_
    rw [apply_ite fun c : State T => c.2.2.1]
    rfl
  · intro μ hμ hne
    rw [hgauge, if_neg, zero_smul]
    refine fun h => hne (funext fun d => ?_)
    split_ifs with hd
    · exact (h d hd).2
    · exact (Finset.mem_filter.1 hμ).2 d hd
  · intro x hx hne
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [hgauge, if_neg, zero_smul]
    refine fun h => hne (funext fun d => ?_)
    split_ifs with hd
    · exact (h d hd).1
    · exact (Finset.mem_filter.1 hx).2 d hd

/-- A loop commutes with a string at other corners. -/
theorem commute_loopNet_net (hK : IsNormalisedGauge T K) (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl)
    {σ τ : D → M} (h : ∀ d, Γ.vert d ∈ W → σ d = T.one ∨ τ d = T.one)
    (hσ : IsStringLabelling Γ gl σ) (hτ : IsStringLabelling Γ gl τ)
    (hfree : ∀ d ∈ freeDarts Γ W gl, σ d = T.one ∧ σ (Γ.rot.symm d) = T.one) (β : D → Bond T) :
    Commute (loopNet T Γ dir W gl σ) (net T Γ dir W gl τ β) :=
  (loopNet_mul_net_of_disjoint hK hΓ hdir hR h hσ hτ hfree β).trans
    (net_mul_loopNet_of_disjoint hK hΓ hdir hR h hσ hτ hfree β).symm

variable [DecidableEq F]

omit [DecidableEq F] in
/-- A string operator whose labels do not continue along the glued edges is zero. -/
theorem net_eq_zero_of_not_isStringLabelling (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent)
    {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl) {σ : D → M}
    (h : ¬ IsStringLabelling Γ gl σ) (β : D → Bond T) :
    net T Γ dir W gl σ β = 0 := by
  ext y' y
  simp only [net, Matrix.of_apply, Matrix.zero_apply]
  split_ifs with hW
  · refine Finset.sum_eq_zero fun g _ => ?_
    split_ifs with hg
    · by_contra hne
      refine h fun d hd => ?_
      obtain ⟨a1, a2, -⟩ := bondFits_of_term_ne_zero hb hΓ hne (hR.vert_mem d hd)
      obtain ⟨b1, b2, -⟩ := bondFits_of_term_ne_zero hb hΓ hne (hR.vert_mem _ (hR.flip_mem d hd))
      rw [hg.1 d hd] at b1 b2
      by_cases ho : dir (Γ.edge d) = d
      · have hi : dir (Γ.edge (Γ.flip d)) ≠ Γ.flip d := by
          rw [Γ.edge_flip_apply, ho]
          exact (Γ.flip_ne d).symm
        rw [leftCorner, if_pos ho] at a1
        rw [leftCorner, if_neg hi] at b1
        exact b1.symm.trans a1
      · have hi : dir (Γ.edge (Γ.flip d)) = Γ.flip d := by
          rw [Γ.edge_flip_apply, hb.dir_edge_eq_flip ho]
        rw [rightCorner, if_neg ho] at a2
        rw [rightCorner, if_pos hi] at b2
        simpa [T.dual_dual] using congrArg T.dual (b2.symm.trans a2)
    · rfl
  · rfl

/-- A loop round one face commutes with a string at the corners of other faces. -/
theorem commute_netPlaquette_net (hK : IsNormalisedGauge T K) (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl) {p : F}
    (hp : ∀ d, Γ.face d = p → d ∈ gl) {τ : D → M}
    (hpτ : ∀ d, Γ.face d = p → τ d = T.one) (β : D → Bond T) :
    Commute (netPlaquette T Γ dir W gl p) (net T Γ dir W gl τ β) := by
  by_cases hτ : IsStringLabelling Γ gl τ
  swap
  · rw [net_eq_zero_of_not_isStringLabelling hdir hΓ hR hτ]
    exact Commute.zero_right _
  refine Commute.smul_left (Commute.sum_left _ _ _ fun s _ => Commute.smul_left ?_ _) _
  refine commute_loopNet_net hK hΓ hdir hR (fun d _ => ?_) (isStringLabelling_faceLabel T Γ gl p s)
    hτ (fun d hd => ?_) β
  · by_cases e : Γ.face d = p
    exacts [Or.inr (hpτ d e), Or.inl (if_neg e)]
  · obtain ⟨h1, h2⟩ := face_ne_of_free hR hp (Finset.mem_filter.1 hd).2.2
    exact ⟨if_neg h1, if_neg h2⟩

/-- The plaquette operator commutes with the vacuum strings. -/
theorem commute_netPlaquette_vacuum (hK : IsNormalisedGauge T K) (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl) {p : F}
    (hp : ∀ d, Γ.face d = p → d ∈ gl) :
    Commute (netPlaquette T Γ dir W gl p) (loopNet T Γ dir W gl fun _ => T.one) := by
  rw [loopNet_eq_sum]
  exact Commute.sum_right _ _ _ fun β _ =>
    commute_netPlaquette_net hK hΓ hdir hR hp (fun _ _ => rfl) β

/-- Plaquette operators commute. -/
theorem commute_netPlaquette (hK : IsNormalisedGauge T K) (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl) {p q : F}
    (hp : ∀ d, Γ.face d = p → d ∈ gl) :
    Commute (netPlaquette T Γ dir W gl p) (netPlaquette T Γ dir W gl q) := by
  rcases eq_or_ne p q with rfl | hpq
  · exact Commute.refl _
  refine Commute.smul_right (Commute.sum_right _ _ _ fun t _ => Commute.smul_right ?_ _) _
  rw [loopNet_eq_sum]
  exact Commute.sum_right _ _ _ fun β _ => commute_netPlaquette_net hK hΓ hdir hR hp
    (fun d e => if_neg (e ▸ hpq)) β

omit [DecidableEq D] [DecidableEq V] [Fintype V] [DecidableEq F] in
/-- A family that does not change along the sides of a face is constant on its corners. -/
theorem eq_of_face_eq {α : Type*} {gl : Finset D} {i : D → α} (hi : IsStringLabelling Γ gl i)
    {p : F} (hp : ∀ d, Γ.face d = p → d ∈ gl) {d d' : D} (hd : Γ.face d = p)
    (hd' : Γ.face d' = p) : i d' = i d := by
  obtain ⟨n, rfl⟩ := ((Γ.face_eq_iff d d').1 (hd.trans hd'.symm)).exists_nat_pow_eq
  clear hd'
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hn : Γ.face (((Γ.rot⁻¹ * Γ.flip) ^ n) d) = p :=
      ((Γ.face_eq_iff _ _).2 ⟨n, by simp⟩).symm.trans hd
    exact (hi _ (hp _ hn)).trans ih

/-- Two loops round one face multiply by the fusion rules. -/
theorem loopNet_faceLabel_mul (hK : IsNormalisedGauge T K) (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl) {p : F}
    (hp : ∀ d, Γ.face d = p → d ∈ gl) (s t : M) :
    loopNet T Γ dir W gl (faceLabel T Γ p s) * loopNet T Γ dir W gl (faceLabel T Γ p t) =
      ∑ u, (Fintype.card (T.V s t u) : ℂ) • loopNet T Γ dir W gl (faceLabel T Γ p u) := by
  classical
  obtain ⟨d₀, hd₀⟩ := Γ.face_surjective p
  have hW : ∀ {d}, Γ.face d = p → Γ.vert d ∈ W := fun h => hR.vert_mem _ (hp _ h)
  have hcorner : ∀ d ∈ gl, (Γ.face (Γ.rot.symm (Γ.flip d)) = p ↔ Γ.face d = p) := fun d _ => by
    rw [face_rot_symm_flip Γ d]
  have hmem : ∀ k : Σ u, T.V s t u,
      (fun d => if Γ.face d = p then (⟨s, t, k⟩ : State T) else vacuumChannel T) ∈
        channelLabellings T Γ W gl (faceLabel T Γ p s) (faceLabel T Γ p t) := by
    intro k
    refine mem_channelLabellings.2 ⟨fun d _ => ?_, fun d hd => if_neg fun e => hd (hW e),
      fun d hd => ?_⟩
    · simp only [faceLabel]
      split_ifs <;> exact ⟨rfl, rfl⟩
    · simp only [hcorner d hd]
  rw [loopNet_mul_loopNet hK hΓ hdir hR]
  rw [Finset.sum_congr rfl fun i hi => if_pos fun d hd => ?_]
  swap
  · obtain ⟨hin, hout, -⟩ := mem_channelLabellings.1 hi
    have hv : ∀ c, Γ.vert c = Γ.vert d → Γ.face c ≠ p → i c = vacuumChannel T := fun c hc hne => by
      have h := hin c (hc ▸ (Finset.mem_filter.1 hd).2.1)
      simp only [faceLabel, if_neg hne] at h
      exact eq_vacuumChannel h
    obtain ⟨h1, h2⟩ := face_ne_of_free hR hp (Finset.mem_filter.1 hd).2.2
    exact ⟨hv d rfl h1,
      hv _ ((vert_rot_apply Γ (Γ.rot.symm d)).symm.trans (by rw [Equiv.apply_symm_apply])) h2⟩
  simp only [Nat.cast_smul_eq_nsmul, ← Finset.card_univ, ← Finset.sum_const]
  rw [← Fintype.sum_sigma (fun k : Σ u, T.V s t u =>
    loopNet T Γ dir W gl (faceLabel T Γ p k.1))]
  symm
  refine Finset.sum_bij (fun k _ => fun d => if Γ.face d = p then (⟨s, t, k⟩ : State T)
    else vacuumChannel T) (fun k _ => hmem k) ?_ ?_ ?_
  · intro k _ k' _ hkk
    have := congrFun hkk d₀
    simp only [if_pos hd₀] at this
    simpa using this
  · intro i hi
    obtain ⟨hin, hout, hlab⟩ := mem_channelLabellings.1 hi
    have h0 := hin d₀ (hW hd₀)
    simp only [faceLabel, if_pos hd₀] at h0
    obtain ⟨a, b, k, hk⟩ : ∃ a b k, i d₀ = ⟨a, b, k⟩ := ⟨_, _, _, rfl⟩
    obtain ⟨rfl, rfl⟩ : a = s ∧ b = t := by rw [hk] at h0; exact h0
    refine ⟨k, Finset.mem_univ _, funext fun d => ?_⟩
    split_ifs with e
    · rw [← hk]
      exact (eq_of_face_eq hlab hp hd₀ e).symm
    · by_cases hd : Γ.vert d ∈ W
      · have h := hin d hd
        simp only [faceLabel, if_neg e] at h
        exact (eq_vacuumChannel h).symm
      · exact (hout d hd).symm
  · intro k _
    congr 1
    funext d
    exact (apply_ite (fun c : State T => c.2.2.1) (Γ.face d = p) ⟨s, t, k⟩ (vacuumChannel T)).symm

/-- The plaquette operator is idempotent. -/
theorem netPlaquette_mul_self (hK : IsNormalisedGauge T K) (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl) {p : F}
    (hp : ∀ d, Γ.face d = p → d ∈ gl) :
    netPlaquette T Γ dir W gl p * netPlaquette T Γ dir W gl p =
      netPlaquette T Γ dir W gl p := by
  have hD : ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Finset.sum_pos (fun s _ => mul_pos (T.qdim_pos s) (T.qdim_pos s))
      ⟨T.one, Finset.mem_univ _⟩).ne'
  have hu : ∀ u, ∑ s, ∑ t, (T.qdim s : ℂ) * ((T.qdim t : ℂ) * (Fintype.card (T.V s t u) : ℂ)) =
      ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ) * (T.qdim u : ℂ) := by
    intro u
    rw [← Complex.ofReal_mul, ← T.sum_qdim_mul_qdim_mul_card_V u]
    push_cast
    simp only [mul_assoc]
  have key : (∑ s, (T.qdim s : ℂ) • loopNet T Γ dir W gl (faceLabel T Γ p s)) *
      ∑ t, (T.qdim t : ℂ) • loopNet T Γ dir W gl (faceLabel T Γ p t) =
      ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ) •
        ∑ u, (T.qdim u : ℂ) • loopNet T Γ dir W gl (faceLabel T Γ p u) := by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
      loopNet_faceLabel_mul hK hΓ hdir hR hp, Finset.smul_sum, smul_smul]
    rw [Finset.sum_congr rfl fun t _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [← Finset.sum_smul]
    rw [← hu u, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  rw [netPlaquette, smul_mul_smul_comm, key, smul_smul, mul_assoc, inv_mul_cancel₀ hD, mul_one]

end LatticeConjectures.LevinWenNet
