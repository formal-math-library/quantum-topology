import Canon.Lemmas.LatticeConjectures.LevinWen.General.NetProduct
import Canon.Lemmas.LatticeConjectures.LevinWen.General.Region
import Canon.Lemmas.LatticeConjectures.LevinWen.General.Cut
import Canon.Lemmas.LatticeConjectures.LevinWen.General.NetSupport
import Canon.Lemmas.LatticeConjectures.LevinWen.General.FaceNet
import Canon.Lemmas.FusionTheory.Vacuum

/-!
# Moving a string off an edge across a plaquette

Where a plaquette operator acts, the label of an edge that has the face on one side only may be
moved to the vacuum: laying the dual string round the face, keeping the vacuum on the edge and
applying the plaquette operator is the plaquette operator divided by the dimension of the label.

## Main results

* `LatticeConjectures.LevinWenNet.netPlaquette_mul_labelProj_mul_loopNet`
-/

-- the sums over bonds need a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB Matrix

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- A vector of splittings off the vacuum on the right is the unit. -/
theorem state_unitL (a x : M) (ψ : T.V a T.one x) :
    (⟨a, T.one, x, ψ⟩ : State T) = ⟨a, T.one, a, T.unitL a⟩ := by
  obtain rfl := T.vacuum_right a x ψ
  rw [T.unitL_unique a ψ]

/-- The only channel of two vacuum strings. -/
theorem eq_vacuumChannel {i : State T} (h : IsChannel T T.one T.one i) : i = vacuumChannel T := by
  obtain ⟨p, q, x, ψ⟩ := i
  obtain ⟨rfl, rfl⟩ := h
  exact state_unitL T.one x ψ

/-- A string `s` on the left that finds the vacuum on an edge leaves its own label. -/
theorem edgeFits_rise_left (s : M) {x x' : M} {m : Bond T} (h : EdgeFits T s T.one x x' m) :
    (x = T.one ↔ m = leftRise T s) ∧ (x = T.one → x' = s) := by
  obtain ⟨⟨p, a, mid, φ⟩, ⟨a', q, z, ψ⟩⟩ := m
  obtain ⟨hp, hq, ha, hmid, hz⟩ := h
  dsimp only at hp hq ha hmid hz
  rw [dual_vacuum] at hq
  subst hp hq hmid ha hz
  obtain rfl : mid = z := T.vacuum_right _ _ ψ
  refine ⟨⟨fun h => ?_, fun h => congrArg (fun m : Bond T => m.1.2.1) h⟩, fun h => ?_⟩
  · subst h
    obtain rfl : p = mid := T.vacuum_right _ _ φ
    rw [leftRise, T.unitL_unique p φ, T.unitL_unique p ψ]
  · subst h
    exact (T.vacuum_right _ _ φ).symm

/-- A string `s` on the right that finds the vacuum on an edge leaves its dual label. -/
theorem edgeFits_rise_right (s : M) {x x' : M} {m : Bond T} (h : EdgeFits T T.one s x x' m) :
    (x = T.one ↔ m = rightRise T s) ∧ (x = T.one → x' = T.dual s) := by
  obtain ⟨⟨p, a, mid, φ⟩, ⟨a', q, z, ψ⟩⟩ := m
  obtain ⟨hp, hq, ha, hmid, hz⟩ := h
  dsimp only at hp hq ha hmid hz
  subst hp hq hmid ha hz
  obtain rfl : a = mid := T.vacuum_left _ _ φ
  refine ⟨⟨fun h => ?_, fun h => congrArg (fun m : Bond T => m.1.2.1) h⟩, fun h => ?_⟩
  · subst h
    obtain rfl : T.dual s = z := T.vacuum_left _ _ ψ
    rw [rightRise, T.unitR_unique _ φ, T.unitR_unique _ ψ]
  · subst h
    exact (T.vacuum_left _ _ ψ).symm

/-- The string on the left that takes the label `a` to the vacuum has one bond. -/
theorem edgeFits_fall_left (a : M) {x x' : M} {m : Bond T}
    (h : EdgeFits T (T.dual a) T.one x x' m) :
    (x' = T.one ∧ x = a) ↔ m = leftFall T a := by
  obtain ⟨⟨p, a₀, mid, φ⟩, ⟨a', q, z, ψ⟩⟩ := m
  obtain ⟨hp, hq, ha, hmid, hz⟩ := h
  dsimp only at hp hq ha hmid hz
  rw [dual_vacuum] at hq
  subst hp hq hmid ha hz
  refine ⟨?_, fun h => ⟨congrArg (fun m : Bond T => m.2.2.2.1) h,
    congrArg (fun m : Bond T => m.1.2.1) h⟩⟩
  rintro ⟨rfl, rfl⟩
  obtain rfl : mid = T.one := T.vacuum_right _ _ ψ
  have := T.subsingleton_V_one (T.dual a₀) a₀
  rw [leftFall, Subsingleton.elim φ (T.cupRev a₀), T.unitL_unique _ ψ]

/-- The string on the right that takes the label `a` to the vacuum has one bond. -/
theorem edgeFits_fall_right (a : M) {x x' : M} {m : Bond T} (h : EdgeFits T T.one a x x' m) :
    (x' = T.one ∧ x = a) ↔ m = rightFall T a := by
  obtain ⟨⟨p, a₀, mid, φ⟩, ⟨a', q, z, ψ⟩⟩ := m
  obtain ⟨hp, hq, ha, hmid, hz⟩ := h
  dsimp only at hp hq ha hmid hz
  subst hp hq hmid ha hz
  obtain rfl : a₀ = mid := T.vacuum_left _ _ φ
  refine ⟨?_, fun h => ⟨congrArg (fun m : Bond T => m.2.2.2.1) h,
    congrArg (fun m : Bond T => m.1.2.1) h⟩⟩
  rintro ⟨rfl, rfl⟩
  have := T.subsingleton_V_one a₀ (T.dual a₀)
  rw [rightFall, T.unitR_unique _ φ, Subsingleton.elim ψ (T.cup a₀)]

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {dir : E → D}

/-- The labels at the dart `d` of the new and of the old family in a matrix entry. -/
noncomputable def restrictLabels (Γ : CombinatorialMapB D V E F) (dir : E → D) (d : D)
    (P : M → M → Prop) [DecidableRel P] (A : Matrix (V → State T) (V → State T) ℂ) :
    Matrix (V → State T) (V → State T) ℂ :=
  Matrix.of fun y' y =>
    if P (stateLabel Γ dir (y' (Γ.vert d)) d) (stateLabel Γ dir (y (Γ.vert d)) d) then A y' y else 0

/-- Left and right label projections restrict the labels of an entry. -/
theorem labelProj_mul_mul (d : D) (x' x : M) (A : Matrix (V → State T) (V → State T) ℂ) :
    labelProj T Γ dir d x' * A * labelProj T Γ dir d x =
      restrictLabels Γ dir d (fun z' z => z' = x' ∧ z = x) A := by
  ext y' y
  simp only [labelProj, Matrix.mul_diagonal, Matrix.diagonal_mul, restrictLabels, Matrix.of_apply,
    ite_and]
  split_ifs <;> simp

/-- A right label projection restricts the old label of an entry. -/
theorem mul_labelProj (d : D) (x : M) (A : Matrix (V → State T) (V → State T) ℂ) :
    A * labelProj T Γ dir d x = restrictLabels Γ dir d (fun _ z => z = x) A := by
  ext y' y
  simp only [labelProj, Matrix.mul_diagonal, restrictLabels, Matrix.of_apply]
  split_ifs <;> simp

/-- If the bonds that fit at a cut edge and have given labels are one bond, then restricting the
labels there leaves the strings cut there with this bond. -/
theorem restrictLabels_net (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent) {W : Finset V}
    {gl : Finset D} (hR : IsRegion Γ W gl) {d : D} (hd : d ∈ gl) (σ : D → M)
    (β : D → Bond T) (P : M → M → Prop) [DecidableRel P] (b₀ : Bond T)
    (hfit : ∀ x' x b, EdgeFits T (σ (leftCorner Γ dir d)) (σ (rightCorner Γ dir d)) x x' b →
      (P x' x ↔ b = b₀)) :
    restrictLabels Γ dir d P (net T Γ dir W gl σ β) =
      net T Γ dir W (cutDarts Γ gl d) σ (cutBonds Γ β d b₀) := by
  rw [net_eq_sum_cut hd (hR.flip_mem d hd)]
  ext y' y
  have key : ∀ b, net T Γ dir W (cutDarts Γ gl d) σ (cutBonds Γ β d b) y' y ≠ 0 →
      (P (stateLabel Γ dir (y' (Γ.vert d)) d) (stateLabel Γ dir (y (Γ.vert d)) d) ↔ b = b₀) := by
    intro b h
    simp only [net, Matrix.of_apply] at h
    split_ifs at h with hW
    · obtain ⟨g, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      split_ifs at h with hg
      · refine hfit _ _ b ?_
        have hgd : g d = b := by
          rw [hg.2 d fun hm => (mem_cutDarts.1 hm).2.1 rfl]
          simp [cutBonds]
        rw [← hgd]
        exact bondFits_of_term_ne_zero hb hΓ h (hR.vert_mem d hd)
      · exact absurd rfl h
    · exact absurd rfl h
  simp only [restrictLabels, Matrix.of_apply, Matrix.sum_apply]
  split_ifs with hP
  · refine Finset.sum_eq_single b₀ (fun b _ hb0 => ?_) fun h => absurd (Finset.mem_univ _) h
    by_contra hne
    exact hb0 ((key b hne).1 hP)
  · by_contra hne
    exact hP ((key b₀ (Ne.symm hne)).2 rfl)

/-- The bonds of strings that do not reach the free darts. -/
def loopBonds (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) (W : Finset V)
    (gl : Finset D) : Finset (D → Bond T) :=
  Finset.univ.filter fun β => (∀ d, d ∈ freeDarts Γ W gl → ∃ x, β d = unitBond T x) ∧
    ∀ d, d ∉ freeDarts Γ W gl → β d = unitBond T T.one

/-- A loop operator is the sum of its strings over the bonds at the free darts. -/
theorem loopNet_eq_sum (W : Finset V) (gl : Finset D) (σ : D → M) :
    loopNet T Γ dir W gl σ = ∑ β ∈ loopBonds T Γ W gl, net T Γ dir W gl σ β := by
  rw [loopNet, loopBonds, Finset.sum_filter]

/-- A label projection is idempotent. -/
theorem labelProj_mul_self (d : D) (x : M) :
    labelProj T Γ dir d x * labelProj T Γ dir d x = labelProj T Γ dir d x := by
  simp only [labelProj, Matrix.diagonal_mul_diagonal, mul_boole]
  congr 1
  funext y
  split_ifs <;> simp

omit [DecidableEq V] in
/-- The label projections at a dart add up to the identity. -/
theorem sum_labelProj (d : D) : ∑ x : M, labelProj T Γ dir d x = 1 := by
  ext y' y
  simp only [Matrix.sum_apply, labelProj, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h <;> simp

/-- A sum of terms between two factors collapses to its diagonal, when the coefficients of the
terms that are not zero do. -/
theorem mul_sum_mul_eq_diag {R : Type*} [Ring R] [Algebra ℂ R] {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {ρ : ι → Type*} [∀ u, Fintype (ρ u)] (L L' : R)
    (c : ∀ u, ρ u → κ → κ → ℂ) (X : ι → κ → κ → R) (w : ι → ℂ)
    (hw : ∀ u m m', L * X u m m' * L' ≠ 0 → ∑ ψ, c u ψ m m' = if m = m' then w u else 0) :
    L * (∑ u, ∑ ψ, ∑ m, ∑ m', c u ψ m m' • X u m m') * L' =
      ∑ u, w u • (L * (∑ m, X u m m) * L') := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, mul_smul_comm, smul_mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_eq_single m]
  · by_cases h0 : L * X u m m * L' = 0
    · rw [h0, smul_zero, smul_zero]
    · rw [hw u m m h0, if_pos rfl]
  · intro m' _ hne
    by_cases h0 : L * X u m m' * L' = 0
    · rw [h0, smul_zero]
    · rw [hw u m m' h0, if_neg hne.symm, zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

section Face

variable [DecidableEq F] {W : Finset V} {gl : Finset D} {p : F} {o : D}
  {K : Bond T → Bond T → State T → State T → Bond T → ℂ}

/-- The channel `i` at the corners of the face `p` and the vacuum at the others. -/
def faceChannel (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) (p : F) (i : State T)
    (d : D) : State T :=
  if Γ.face d = p then i else vacuumChannel T

/-- The bonds `β` with `m` at `o` and `m'` at the other end of its edge. -/
def splitBonds (Γ : CombinatorialMapB D V E F) (β : D → Bond T) (o : D) (m m' : Bond T) (d : D) :
    Bond T :=
  if d = o then m else if d = Γ.flip o then m' else β d

omit [DecidableEq V] [Fintype V] [DecidableEq F] in
/-- Where a face runs through all corners but across one cut, one channel runs round it. -/
theorem eq_of_isStringLabelling_cut {α : Type*} {i : D → α}
    (hp : ∀ d, Γ.face d = p → d ∈ gl)
    (hsep : Γ.face o ≠ Γ.face (Γ.flip o)) (hside : Γ.face o = p ∨ Γ.face (Γ.flip o) = p)
    (hi : IsStringLabelling Γ (cutDarts Γ gl o) i) {d d' : D} (hd : Γ.face d = p)
    (hd' : Γ.face d' = p) : i d = i d' := by
  obtain ⟨d₀, hd₀, hcut⟩ : ∃ d₀, Γ.face d₀ = p ∧
      ∀ x, Γ.face x = p → x ≠ d₀ → x ∈ cutDarts Γ gl o := by
    rcases hside with h | h
    · exact ⟨o, h, fun x hx hne => mem_cutDarts.2 ⟨hp x hx, hne,
        fun e => hsep (h.trans (hx.symm.trans (congrArg Γ.face e)))⟩⟩
    · exact ⟨Γ.flip o, h, fun x hx hne => mem_cutDarts.2 ⟨hp x hx,
        fun e => hsep (((congrArg Γ.face e).symm.trans hx).trans h.symm), hne⟩⟩
  suffices key : ∀ x, Γ.face x = p → i x = i d₀ from (key d hd).trans (key d' hd').symm
  intro x hx
  let φ := Γ.rot⁻¹ * Γ.flip
  have hface : ∀ n : ℕ, Γ.face ((φ ^ n) d₀) = p := fun n => by
    rw [(Γ.face_eq_iff _ d₀).2 ((Equiv.Perm.sameCycle_pow_left).2 (Equiv.Perm.SameCycle.refl _ _))]
    exact hd₀
  have hstep : ∀ y, Γ.face y = p → y ≠ d₀ → i (φ y) = i y := fun y hy hne => hi y (hcut y hy hne)
  -- running backwards from any corner one meets `d₀` before coming back
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (φ ^ n) x = d₀ :=
    (((Γ.face_eq_iff x d₀).1 (hx.trans hd₀.symm))).exists_nat_pow_eq
  induction n generalizing x with
  | zero => exact congrArg i hn
  | succ n ih =>
    by_cases hne : x = d₀
    · rw [hne]
    · rw [pow_succ, Equiv.Perm.mul_apply] at hn
      have hφ : Γ.face (φ x) = p := by
        rw [(Γ.face_eq_iff _ x).2 ((Equiv.Perm.sameCycle_apply_left).2
          (Equiv.Perm.SameCycle.refl _ _))]
        exact hx
      rw [← hstep x hx hne, ih (φ x) hφ hn]

omit [DecidableEq D] [DecidableEq V] [Fintype V] [DecidableEq F] in
/-- The corners on both sides of a free dart lie outside a face of the region. -/
theorem face_ne_of_free (hR : IsRegion Γ W gl) (hp : ∀ d, Γ.face d = p → d ∈ gl) {d : D}
    (hd : d ∉ gl) : Γ.face d ≠ p ∧ Γ.face (Γ.rot.symm d) ≠ p := by
  refine ⟨fun h => hd (hp d h), fun h => hd ?_⟩
  have := hR.flip_mem _ (hp (Γ.flip d) ((face_flip_eq Γ d).trans h))
  rwa [Γ.flip_flip] at this

omit [Fintype V] in
/-- The channel labellings of two strings on a face cut at one edge: one channel round the
face. -/
theorem channelLabellings_cut (hR : IsRegion Γ W gl) (hp : ∀ d, Γ.face d = p → d ∈ gl)
    (hsep : Γ.face o ≠ Γ.face (Γ.flip o)) (hside : Γ.face o = p ∨ Γ.face (Γ.flip o) = p)
    (t s : M) :
    channelLabellings T Γ W (cutDarts Γ gl o) (faceLabel T Γ p t) (faceLabel T Γ p s) =
      (Finset.univ.filter (IsChannel T t s)).image (faceChannel T Γ p) := by
  obtain ⟨d₀, hd₀⟩ := Γ.face_surjective p
  ext i
  simp only [mem_channelLabellings, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hc, hout, hi⟩
    refine ⟨i d₀, by simpa [faceLabel, hd₀] using hc d₀ (hR.vert_mem d₀ (hp d₀ hd₀)), ?_⟩
    funext d
    unfold faceChannel
    split_ifs with h
    · exact eq_of_isStringLabelling_cut hp hsep hside hi hd₀ h
    · by_cases hW : Γ.vert d ∈ W
      · exact (eq_vacuumChannel (by simpa [faceLabel, h] using hc d hW)).symm
      · exact (hout d hW).symm
  · rintro ⟨j, hj, rfl⟩
    refine ⟨fun d _ => ?_, fun d hd => ?_, fun d _ => ?_⟩
    · unfold faceChannel faceLabel
      split_ifs
      exacts [hj, ⟨rfl, rfl⟩]
    · rw [faceChannel, if_neg fun h => hd (hR.vert_mem d (hp d h))]
    · rw [faceChannel, faceChannel, face_rot_symm_flip Γ d]

omit [DecidableEq D] [DecidableEq V] [Fintype V] [DecidableEq F] in
/-- The corner behind an end of an edge lies in the face of the other end. -/
theorem face_rot_symm (d : D) : Γ.face (Γ.rot.symm d) = Γ.face (Γ.flip d) :=
  (face_flip_eq Γ d).symm

variable (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent)
  (hK : IsNormalisedGauge T K) (hR : IsRegion Γ W gl) (hp : ∀ d, Γ.face d = p → d ∈ gl)
  (hout : dir (Γ.edge o) = o) (ho : o ∈ gl) (hsep : Γ.face o ≠ Γ.face (Γ.flip o))
  (hside : Γ.face o = p ∨ Γ.face (Γ.flip o) = p)

omit [Fintype V] in
include hK hR hp in
/-- At a free dart two vacuum strings keep the bond and ask for equal bonds. -/
theorem dartGauge_free (i : State T) {β β' : D → Bond T}
    (hβ : β ∈ loopBonds T Γ W gl) (hβ' : β' ∈ loopBonds T Γ W gl) {d : D}
    (hd : d ∈ freeDarts Γ W gl) (m : Bond T) :
    dartGauge T Γ dir K d (faceChannel T Γ p i) (β d) (β' d) m =
      if β' d = β d ∧ m = β d then 1 else 0 := by
  obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hβ).2.1 d hd
  obtain ⟨x', hx'⟩ := (Finset.mem_filter.1 hβ').2.1 d hd
  obtain ⟨-, -, hgl⟩ := Finset.mem_filter.1 hd
  obtain ⟨h1, h2⟩ := face_ne_of_free hR hp hgl
  have hinj : unitBond T x' = unitBond T x ↔ x' = x :=
    ⟨fun h => congrArg (fun m : Bond T => m.1.2.1) h, fun h => h ▸ rfl⟩
  have hdual : vacuumChannel T =
      ⟨T.dual T.one, T.one, T.dual T.one, T.unitL (T.dual T.one)⟩ := by
    rw [dual_vacuum]
    rfl
  have key : K (unitBond T x) (unitBond T x') (vacuumChannel T) (vacuumChannel T) m =
      if x' = x ∧ m = unitBond T x then 1 else 0 := by
    rw [hK.mul_unit _ x' _ _ _ rfl]
    exact if_congr ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, rfl, hdual⟩⟩ rfl rfl
  simp only [dartGauge, faceChannel, if_neg h1, if_neg h2, hx, hx', hinj, key]
  split_ifs <;> simp

omit [Fintype V] [DecidableEq F] in
include hR ho in
/-- Cutting the edge of `o` open frees its two darts and no other. -/
theorem freeDarts_cut :
    freeDarts Γ W (cutDarts Γ gl o) = insert o (insert (Γ.flip o) (freeDarts Γ W gl)) := by
  have hf : Γ.flip o ∈ gl := hR.flip_mem o ho
  ext d
  simp only [freeDarts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    mem_cutDarts]
  constructor
  · tauto
  · rintro (rfl | rfl | h)
    · exact ⟨hR.vert_mem _ ho, by tauto⟩
    · exact ⟨hR.vert_mem _ hf, by tauto⟩
    · tauto

omit [Fintype V] [DecidableEq F] in
include hR ho in
/-- The two darts of a glued edge are different and not free. -/
theorem cut_notMem_freeDarts :
    o ∉ insert (Γ.flip o) (freeDarts Γ W gl) ∧ Γ.flip o ∉ freeDarts Γ W gl := by
  constructor
  · simp [freeDarts, (Γ.flip_ne o).symm, ho]
  · simp [freeDarts, hR.flip_mem o ho]

omit [Fintype V] in
include hK hR hp hout ho in
/-- The gauges at the darts that are free when the edge of `o` is cut: the two at the cut, and
equal bonds at the others. -/
theorem prod_dartGauge_cut (i : State T) (q q' : Bond T) (β β' μ : D → Bond T)
    (hβ : β ∈ loopBonds T Γ W gl) (hβ' : β' ∈ loopBonds T Γ W gl) :
    ∏ d ∈ freeDarts Γ W (cutDarts Γ gl o), dartGauge T Γ dir K d (faceChannel T Γ p i)
        (cutBonds Γ β o q d) (cutBonds Γ β' o q' d) (μ d) =
      if ∀ d ∈ freeDarts Γ W gl, β' d = β d ∧ μ d = β d then
        K q q' (faceChannel T Γ p i o) (faceChannel T Γ p i (Γ.flip o)) (μ o) *
          star (K q q' (faceChannel T Γ p i o) (faceChannel T Γ p i (Γ.flip o)) (μ (Γ.flip o)))
      else 0 := by
  obtain ⟨ho', hf'⟩ := cut_notMem_freeDarts hR ho
  have hin : dir (Γ.edge (Γ.flip o)) ≠ Γ.flip o := by
    rw [Γ.edge_flip_apply, hout]
    exact (Γ.flip_ne o).symm
  have h1 : faceChannel T Γ p i (Γ.rot.symm o) = faceChannel T Γ p i (Γ.flip o) := by
    simp only [faceChannel, face_rot_symm]
  have h2 : faceChannel T Γ p i (Γ.rot.symm (Γ.flip o)) = faceChannel T Γ p i o := by
    simp only [faceChannel, face_rot_symm_flip Γ o]
  have h0 : ∏ d ∈ freeDarts Γ W gl, dartGauge T Γ dir K d (faceChannel T Γ p i)
      (cutBonds Γ β o q d) (cutBonds Γ β' o q' d) (μ d) =
        if ∀ d ∈ freeDarts Γ W gl, β' d = β d ∧ μ d = β d then (1 : ℂ) else 0 := by
    have hterm : ∀ d ∈ freeDarts Γ W gl, dartGauge T Γ dir K d (faceChannel T Γ p i)
        (cutBonds Γ β o q d) (cutBonds Γ β' o q' d) (μ d) =
          if β' d = β d ∧ μ d = β d then (1 : ℂ) else 0 := by
      intro d hd
      have hd1 : d ≠ o := fun e => ho' (Finset.mem_insert_of_mem (e ▸ hd))
      have hd2 : d ≠ Γ.flip o := fun e => hf' (e ▸ hd)
      simp only [cutBonds, hd1, hd2, or_self, if_false]
      exact dartGauge_free hK hR hp i hβ hβ' hd (μ d)
    split_ifs with hall
    · exact Finset.prod_eq_one fun d hd => (hterm d hd).trans (if_pos (hall d hd))
    · push Not at hall
      obtain ⟨d, hd, hne'⟩ := hall
      exact Finset.prod_eq_zero hd ((hterm d hd).trans (if_neg fun h => hne' h.1 h.2))
  rw [freeDarts_cut hR ho, Finset.prod_insert ho', Finset.prod_insert hf', h0]
  simp only [dartGauge, hout, hin, if_true, if_false, cutBonds, true_or, or_true, h1, h2]
  split_ifs <;> simp

include hK hR hp hout ho in
/-- Of the strings that meet a given one at the cut edge, the one with the same bonds at the
other free darts gives a term. -/
theorem sum_loopBonds_dartGauge_smul (i : State T) (q q' : Bond T) (β μ : D → Bond T)
    (hβ : β ∈ loopBonds T Γ W gl) :
    ∑ β' ∈ loopBonds T Γ W gl,
      (∏ d ∈ freeDarts Γ W (cutDarts Γ gl o), dartGauge T Γ dir K d (faceChannel T Γ p i)
        (cutBonds Γ β' o q d) (cutBonds Γ β o q' d) (μ d)) •
        net T Γ dir W (cutDarts Γ gl o) (faceLabel T Γ p i.2.2.1) μ =
      if ∀ d ∈ freeDarts Γ W gl, μ d = β d then
        (K q q' (faceChannel T Γ p i o) (faceChannel T Γ p i (Γ.flip o)) (μ o) *
            star (K q q' (faceChannel T Γ p i o) (faceChannel T Γ p i (Γ.flip o))
              (μ (Γ.flip o)))) •
          net T Γ dir W (cutDarts Γ gl o) (faceLabel T Γ p i.2.2.1) μ
      else 0 := by
  rw [Finset.sum_eq_single β]
  · rw [prod_dartGauge_cut hK hR hp hout ho i q q' β β μ hβ hβ]
    simp only [true_and]
    split_ifs <;> simp
  · intro β' hβ' hne'
    rw [prod_dartGauge_cut hK hR hp hout ho i q q' β' β μ hβ' hβ,
      if_neg fun h => hne' (funext fun d => ?_), zero_smul]
    by_cases hd : d ∈ freeDarts Γ W gl
    · exact (h d hd).1.symm
    · rw [(Finset.mem_filter.1 hβ').2.2 d hd, (Finset.mem_filter.1 hβ).2.2 d hd]
  · exact fun h => absurd hβ h

omit [Fintype V] [DecidableEq F] in
include hR ho in
/-- The bonds at the darts freed by the cut that agree with a string elsewhere: one pair. -/
theorem sum_freeBonds_cut {β : D → Bond T} (hβ : β ∈ loopBonds T Γ W gl) {A : Type*}
    [AddCommMonoid A] (f : (D → Bond T) → A) :
    ∑ μ ∈ (freeBonds T Γ W (cutDarts Γ gl o)).filter fun μ => ∀ d ∈ freeDarts Γ W gl, μ d = β d,
        f μ = ∑ m : Bond T, ∑ m' : Bond T, f (splitBonds Γ β o m m') := by
  obtain ⟨ho', hf'⟩ := cut_notMem_freeDarts hR ho
  have hne : o ≠ Γ.flip o := (Γ.flip_ne o).symm
  have hfree := freeDarts_cut hR ho
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun μ _ => (μ o, μ (Γ.flip o)))
    (fun m _ => splitBonds Γ β o m.1 m.2) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro m _
    simp only [freeBonds, Finset.mem_filter, Finset.mem_univ, true_and, hfree, Finset.mem_insert,
      not_or]
    refine ⟨fun d hd => ?_, fun d hd => ?_⟩
    · rw [splitBonds, if_neg hd.1, if_neg hd.2.1, (Finset.mem_filter.1 hβ).2.2 d hd.2.2]
    · rw [splitBonds, if_neg fun e => ho' (Finset.mem_insert_of_mem (by rwa [← e])),
        if_neg fun e => hf' (by rwa [← e])]
  · intro μ hμ
    simp only [freeBonds, Finset.mem_filter, Finset.mem_univ, true_and, hfree, Finset.mem_insert,
      not_or] at hμ
    funext d
    unfold splitBonds
    split_ifs with e1 e2
    · rw [e1]
    · rw [e2]
    · by_cases hd : d ∈ freeDarts Γ W gl
      · exact (hμ.2 d hd).symm
      · rw [(Finset.mem_filter.1 hβ).2.2 d hd, hμ.1 d ⟨e1, e2, hd⟩]
  · intro m _
    simp [splitBonds, hne.symm]
  · intro μ hμ
    simp only [freeBonds, Finset.mem_filter, Finset.mem_univ, true_and, hfree, Finset.mem_insert,
      not_or] at hμ
    congr 1
    funext d
    unfold splitBonds
    split_ifs with e1 e2
    · rw [e1]
    · rw [e2]
    · by_cases hd : d ∈ freeDarts Γ W gl
      · exact hμ.2 d hd
      · rw [(Finset.mem_filter.1 hβ).2.2 d hd, hμ.1 d ⟨e1, e2, hd⟩]

include hb hΓ hK hR hp hout ho hsep hside in
/-- Two strings on a face, the edge of `o` cut open with given bonds, are a sum over channels of
one string cut open. -/
theorem loopNet_cut_mul (t s : M) (q q' : Bond T) :
    (∑ β ∈ loopBonds T Γ W gl,
        net T Γ dir W (cutDarts Γ gl o) (faceLabel T Γ p t) (cutBonds Γ β o q)) *
      (∑ β ∈ loopBonds T Γ W gl,
        net T Γ dir W (cutDarts Γ gl o) (faceLabel T Γ p s) (cutBonds Γ β o q')) =
      ∑ i ∈ Finset.univ.filter (IsChannel T t s), ∑ m : Bond T, ∑ m' : Bond T,
        (K q q' (faceChannel T Γ p i o) (faceChannel T Γ p i (Γ.flip o)) m *
          star (K q q' (faceChannel T Γ p i o) (faceChannel T Γ p i (Γ.flip o)) m')) •
          ∑ β ∈ loopBonds T Γ W gl,
            net T Γ dir W (cutDarts Γ gl o) (faceLabel T Γ p i.2.2.1) (splitBonds Γ β o m m') := by
  have hR' : IsRegion Γ W (cutDarts Γ gl o) :=
    ⟨fun d hd => by
      obtain ⟨h, h1, h2⟩ := mem_cutDarts.1 hd
      refine mem_cutDarts.2 ⟨hR.flip_mem d h, fun e => h2 ?_, fun e => h1 (Γ.flip.injective e)⟩
      rw [← e, Γ.flip_flip],
    fun d hd => hR.vert_mem d (mem_cutDarts.1 hd).1⟩
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, net_mul_net hK.toIsBondGauge hΓ hb hR',
    channelLabellings_cut hR hp hsep hside]
  rw [Finset.sum_congr rfl fun β _ => Finset.sum_comm, Finset.sum_comm]
  rw [Finset.sum_image fun i hi j hj h => ?_]
  swap
  · obtain ⟨d₀, hd₀⟩ := Γ.face_surjective p
    simpa [faceChannel, hd₀] using congrFun h d₀
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.smul_sum]
  refine Eq.trans ?_ ((Finset.sum_congr rfl fun m _ => Finset.sum_comm).trans Finset.sum_comm).symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hlab : (fun d => (faceChannel T Γ p i d).2.2.1) = faceLabel T Γ p i.2.2.1 := by
    funext d
    unfold faceChannel faceLabel
    by_cases h : Γ.face d = p
    · exact (congrArg (fun x : State T => x.2.2.1) (if_pos h)).trans (if_pos h).symm
    · exact (congrArg (fun x : State T => x.2.2.1) (if_neg h)).trans (if_neg h).symm
  rw [hlab]
  rw [Finset.sum_comm]
  simp only [sum_loopBonds_dartGauge_smul hK hR hp hout ho i q q' β _ hβ]
  rw [← Finset.sum_filter]
  refine (sum_freeBonds_cut hR ho hβ fun μ =>
    (K q q' (faceChannel T Γ p i o) (faceChannel T Γ p i (Γ.flip o)) (μ o) *
        star (K q q' (faceChannel T Γ p i o) (faceChannel T Γ p i (Γ.flip o)) (μ (Γ.flip o)))) •
      net T Γ dir W (cutDarts Γ gl o) (faceLabel T Γ p i.2.2.1) μ).trans ?_
  simp [splitBonds, (Γ.flip_ne o)]

include hb hΓ hK hR hp hout ho hsep hside in
/-- The cut product of two strings on a face, kept to one old and one new label: a weighted sum
of single strings. -/
theorem labelProj_mul_cut_mul (t s : M) (q q' : Bond T) (z a : M) (w : M → ℂ)
    (hw : ∀ u : M, ∀ m m' : Bond T,
      EdgeFits T (if Γ.face o = p then u else T.one) (if Γ.face (Γ.flip o) = p then u else T.one)
          a z m →
        ∑ ψ : T.V t s u,
          K q q' (faceChannel T Γ p ⟨t, s, u, ψ⟩ o) (faceChannel T Γ p ⟨t, s, u, ψ⟩ (Γ.flip o)) m *
            star (K q q' (faceChannel T Γ p ⟨t, s, u, ψ⟩ o)
              (faceChannel T Γ p ⟨t, s, u, ψ⟩ (Γ.flip o)) m') =
          if m = m' then w u else 0) :
    labelProj T Γ dir o z *
        ((∑ β ∈ loopBonds T Γ W gl,
            net T Γ dir W (cutDarts Γ gl o) (faceLabel T Γ p t) (cutBonds Γ β o q)) *
          (∑ β ∈ loopBonds T Γ W gl,
            net T Γ dir W (cutDarts Γ gl o) (faceLabel T Γ p s) (cutBonds Γ β o q'))) *
      labelProj T Γ dir o a =
      ∑ u : M, w u •
        (labelProj T Γ dir o z * loopNet T Γ dir W gl (faceLabel T Γ p u) *
          labelProj T Γ dir o a) := by
  have hchan : ∀ f : State T → Matrix (V → State T) (V → State T) ℂ,
      ∑ i ∈ Finset.univ.filter (IsChannel T t s), f i = ∑ u, ∑ ψ : T.V t s u, f ⟨t, s, u, ψ⟩ := by
    intro f
    rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single t
      (fun a _ ha => Finset.sum_eq_zero fun _ _ => if_neg fun h => ha h.1) (by simp),
      Fintype.sum_sigma, Finset.sum_eq_single s
      (fun a _ ha => Finset.sum_eq_zero fun _ _ => if_neg fun h => ha h.2) (by simp),
      Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun ψ _ => if_pos ⟨rfl, rfl⟩
  have hmul : ∀ (A : Matrix (V → State T) (V → State T) ℂ), labelProj T Γ dir o z * A *
      labelProj T Γ dir o a = restrictLabels Γ dir o (fun x' x => x' = z ∧ x = a) A :=
    labelProj_mul_mul o z a
  let N : M → Bond T → Bond T → Matrix (V → State T) (V → State T) ℂ := fun u m m' =>
    labelProj T Γ dir o z * (∑ β ∈ loopBonds T Γ W gl,
      net T Γ dir W (cutDarts Γ gl o) (faceLabel T Γ p u) (splitBonds Γ β o m m')) *
        labelProj T Γ dir o a
  -- a term that is not zero fits the labels
  have hfit : ∀ u m m', N u m m' ≠ 0 →
      EdgeFits T (if Γ.face o = p then u else T.one)
        (if Γ.face (Γ.flip o) = p then u else T.one) a z m := by
    intro u m m' h
    obtain ⟨y', y, h⟩ : ∃ y' y, N u m m' y' y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h (Matrix.ext fun y' y => hall y' y)
    simp only [N, hmul, restrictLabels, Matrix.of_apply, Matrix.sum_apply] at h
    split_ifs at h with hl
    · obtain ⟨β, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      simp only [net, Matrix.of_apply] at h
      split_ifs at h with hW
      · obtain ⟨g, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        split_ifs at h with hg
        · have hb' := bondFits_of_term_ne_zero hb hΓ h (hR.vert_mem o ho)
          have hgo : g o = m := by
            rw [hg.2 o fun hm => (mem_cutDarts.1 hm).2.1 rfl]
            simp [splitBonds]
          simp only [BondFits, leftCorner, rightCorner, hout, if_true, hl.1, hl.2, faceLabel,
            face_rot_symm, hgo] at hb'
          exact hb'
        · exact absurd rfl h
      · exact absurd rfl h
    · exact absurd rfl h
  have hdiag : ∀ u, labelProj T Γ dir o z * (∑ m : Bond T, ∑ β ∈ loopBonds T Γ W gl,
      net T Γ dir W (cutDarts Γ gl o) (faceLabel T Γ p u) (splitBonds Γ β o m m)) *
        labelProj T Γ dir o a =
      labelProj T Γ dir o z * loopNet T Γ dir W gl (faceLabel T Γ p u) *
        labelProj T Γ dir o a := by
    intro u
    rw [loopNet_eq_sum, Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [net_eq_sum_cut ho (hR.flip_mem o ho)]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    funext d
    unfold splitBonds cutBonds
    by_cases e1 : d = o
    · rw [if_pos e1, if_pos (Or.inl e1)]
    · by_cases e2 : d = Γ.flip o
      · rw [if_neg e1, if_pos e2, if_pos (Or.inr e2)]
      · rw [if_neg e1, if_neg e2, if_neg (not_or.2 ⟨e1, e2⟩)]
  rw [loopNet_cut_mul hb hΓ hK hR hp hout ho hsep hside t s q q', hchan]
  rw [mul_sum_mul_eq_diag (labelProj T Γ dir o z) (labelProj T Γ dir o a)
    (fun u ψ m m' => K q q' (faceChannel T Γ p ⟨t, s, u, ψ⟩ o)
        (faceChannel T Γ p ⟨t, s, u, ψ⟩ (Γ.flip o)) m *
      star (K q q' (faceChannel T Γ p ⟨t, s, u, ψ⟩ o)
        (faceChannel T Γ p ⟨t, s, u, ψ⟩ (Γ.flip o)) m'))
    (fun u m m' => ∑ β ∈ loopBonds T Γ W gl,
      net T Γ dir W (cutDarts Γ gl o) (faceLabel T Γ p u) (splitBonds Γ β o m m')) w
    fun u m m' h => hw u m m' (hfit u m m' h)]
  exact Finset.sum_congr rfl fun u _ => congrArg (w u • ·) (hdiag u)

omit [DecidableEq F] in
include hb hΓ hR ho in
/-- A restricted loop operator is cut open with one bond. -/
theorem restrictLabels_loopNet (σ : D → M) (P : M → M → Prop) [DecidableRel P] (b₀ : Bond T)
    (hfit : ∀ x' x b, EdgeFits T (σ (leftCorner Γ dir o)) (σ (rightCorner Γ dir o)) x x' b →
      (P x' x ↔ b = b₀)) :
    restrictLabels Γ dir o P (loopNet T Γ dir W gl σ) =
      ∑ β ∈ loopBonds T Γ W gl, net T Γ dir W (cutDarts Γ gl o) σ (cutBonds Γ β o b₀) := by
  rw [loopNet_eq_sum]
  simp only [← restrictLabels_net hb hΓ hR ho σ _ P b₀ hfit]
  ext y' y
  simp only [restrictLabels, Matrix.of_apply, Matrix.sum_apply]
  split_ifs <;> simp

include hb hΓ hR ho hout in
/-- A string round the face that finds the vacuum at `o` leaves one label there. -/
theorem labelProj_mul_loopNet_mul_labelProj_one (t z : M)
    (hz : ∀ x x' m, EdgeFits T (if Γ.face o = p then t else T.one)
      (if Γ.face (Γ.flip o) = p then t else T.one) x x' m → x = T.one → x' = z) :
    labelProj T Γ dir o z *
        (loopNet T Γ dir W gl (faceLabel T Γ p t) * labelProj T Γ dir o T.one) =
      loopNet T Γ dir W gl (faceLabel T Γ p t) * labelProj T Γ dir o T.one := by
  ext y' y
  simp only [labelProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : stateLabel Γ dir (y' (Γ.vert o)) o = z
  · simp [h]
  · rw [if_neg h, zero_mul]
    symm
    by_contra hne
    obtain ⟨hA, hx⟩ := mul_ne_zero_iff.1 hne
    simp only [loopNet_eq_sum, Matrix.sum_apply] at hA
    obtain ⟨β, -, hA⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
    simp only [net, Matrix.of_apply] at hA
    split_ifs at hA with hW
    · obtain ⟨g, -, hA⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
      split_ifs at hA with hg
      · have hb' := bondFits_of_term_ne_zero hb hΓ hA (hR.vert_mem o ho)
        simp only [BondFits, leftCorner, rightCorner, hout, if_true, faceLabel,
          face_rot_symm] at hb'
        exact h (hz _ _ _ hb' (by simpa using hx))
      · exact absurd rfl hA
    · exact absurd rfl hA

include hb hΓ hK hR hp hout ho hsep hside in
/-- The string that takes the label `a` of the edge of `o` to the vacuum, the vacuum kept there,
and a string `t`: the strings of the channels with the weights `d_u / (d_t d_a)`. -/
theorem loopNet_mul_labelProj_mul_loopNet (t a : M) :
    loopNet T Γ dir W gl (faceLabel T Γ p t) * labelProj T Γ dir o T.one *
        loopNet T Γ dir W gl (faceLabel T Γ p (if Γ.face o = p then T.dual a else a)) *
      labelProj T Γ dir o a =
    ∑ u : M, ((T.qdim u / (T.qdim t * T.qdim a) : ℝ) : ℂ) •
      (labelProj T Γ dir o (if Γ.face o = p then t else T.dual t) *
        loopNet T Γ dir W gl (faceLabel T Γ p u) * labelProj T Γ dir o a) := by
  have hvac : vacuumChannel T = ⟨T.one, T.one, T.one, T.unitR T.one⟩ := by
    rw [vacuumChannel, T.unitR_one]
  obtain ⟨s, q, q', z, hs, hzdef, hrise, hfall, hz, hw⟩ :
      ∃ (s : M) (q q' : Bond T) (z : M), s = (if Γ.face o = p then T.dual a else a) ∧
        z = (if Γ.face o = p then t else T.dual t) ∧
        (∀ x' x b, EdgeFits T (faceLabel T Γ p t (leftCorner Γ dir o))
          (faceLabel T Γ p t (rightCorner Γ dir o)) x x' b → (x = T.one ↔ b = q)) ∧
        (∀ x' x b, EdgeFits T (faceLabel T Γ p s (leftCorner Γ dir o))
          (faceLabel T Γ p s (rightCorner Γ dir o)) x x' b →
            (x' = T.one ∧ x = a ↔ b = q')) ∧
        (∀ x x' m, EdgeFits T (if Γ.face o = p then t else T.one)
          (if Γ.face (Γ.flip o) = p then t else T.one) x x' m → x = T.one → x' = z) ∧
        ∀ u : M, ∀ m m' : Bond T,
          EdgeFits T (if Γ.face o = p then u else T.one)
              (if Γ.face (Γ.flip o) = p then u else T.one) a z m →
            ∑ ψ : T.V t s u, K q q' (faceChannel T Γ p ⟨t, s, u, ψ⟩ o)
                (faceChannel T Γ p ⟨t, s, u, ψ⟩ (Γ.flip o)) m *
              star (K q q' (faceChannel T Γ p ⟨t, s, u, ψ⟩ o)
                (faceChannel T Γ p ⟨t, s, u, ψ⟩ (Γ.flip o)) m') =
              if m = m' then ((T.qdim u / (T.qdim t * T.qdim a) : ℝ) : ℂ) else 0 := by
    simp only [leftCorner, rightCorner, hout, if_true, faceLabel, face_rot_symm, faceChannel]
    rcases hside with h | h
    · have h' : ¬Γ.face (Γ.flip o) = p := fun e => hsep (h.trans e.symm)
      simp only [h, h', if_true, if_false, hvac]
      refine ⟨T.dual a, leftRise T t, leftFall T a, t, rfl, rfl,
        fun x' x b hf => (edgeFits_rise_left t hf).1, fun x' x b hf => edgeFits_fall_left a hf,
        fun x x' m hf => (edgeFits_rise_left t hf).2, fun u m m' hf => ?_⟩
      obtain ⟨f1, f2, f3, f4, f5⟩ := hf
      exact hK.left_cut t a u m m' ⟨f1, f2, f4⟩ f3 f5
    · have h' : ¬Γ.face o = p := fun e => hsep (e.trans h.symm)
      simp only [h, h', if_true, if_false, hvac]
      refine ⟨a, rightRise T t, rightFall T a, T.dual t, rfl, rfl,
        fun x' x b hf => (edgeFits_rise_right t hf).1, fun x' x b hf => edgeFits_fall_right a hf,
        fun x x' m hf => (edgeFits_rise_right t hf).2, fun u m m' hf => ?_⟩
      obtain ⟨f1, f2, f3, f4, f5⟩ := hf
      exact hK.right_cut t a u m m' ⟨f1, f2, f4⟩ f3 f5
  rw [← hs, ← hzdef]
  have e1 : loopNet T Γ dir W gl (faceLabel T Γ p t) * labelProj T Γ dir o T.one =
      ∑ β ∈ loopBonds T Γ W gl,
        net T Γ dir W (cutDarts Γ gl o) (faceLabel T Γ p t) (cutBonds Γ β o q) := by
    rw [mul_labelProj, restrictLabels_loopNet hb hΓ hR ho _ _ q hrise]
  have e2 : labelProj T Γ dir o T.one * loopNet T Γ dir W gl (faceLabel T Γ p s) *
      labelProj T Γ dir o a = ∑ β ∈ loopBonds T Γ W gl,
        net T Γ dir W (cutDarts Γ gl o) (faceLabel T Γ p s) (cutBonds Γ β o q') := by
    rw [labelProj_mul_mul, restrictLabels_loopNet hb hΓ hR ho _ _ q' hfall]
  have hlhs : loopNet T Γ dir W gl (faceLabel T Γ p t) * labelProj T Γ dir o T.one *
      loopNet T Γ dir W gl (faceLabel T Γ p s) * labelProj T Γ dir o a =
      labelProj T Γ dir o z *
        ((loopNet T Γ dir W gl (faceLabel T Γ p t) * labelProj T Γ dir o T.one) *
          (labelProj T Γ dir o T.one * loopNet T Γ dir W gl (faceLabel T Γ p s) *
            labelProj T Γ dir o a)) * labelProj T Γ dir o a := by
    rw [← mul_assoc (labelProj T Γ dir o z),
      labelProj_mul_loopNet_mul_labelProj_one hb hΓ hR hout ho t z hz]
    simp only [mul_assoc, labelProj_mul_self]
    rw [← mul_assoc (labelProj T Γ dir o T.one) (labelProj T Γ dir o T.one), labelProj_mul_self]
  rw [hlhs, e1, e2, labelProj_mul_cut_mul hb hΓ hK hR hp hout ho hsep hside t s q q' z a _ hw]

include hb hΓ hK hR hp hout ho hsep hside in
/-- On an edge with the face `p` on one side, the string that takes the label `a` to the vacuum,
the vacuum kept there and the plaquette operator: the plaquette operator over `d_a`. -/
theorem netPlaquette_mul_labelProj_mul_loopNet (a : M) :
    netPlaquette T Γ dir W gl p * labelProj T Γ dir o T.one *
        loopNet T Γ dir W gl (faceLabel T Γ p (if Γ.face o = p then T.dual a else a)) *
      labelProj T Γ dir o a =
    ((T.qdim a : ℂ))⁻¹ • (netPlaquette T Γ dir W gl p * labelProj T Γ dir o a) := by
  have hsum : ∑ t, labelProj T Γ dir o (if Γ.face o = p then t else T.dual t) = 1 := by
    split_ifs
    · exact sum_labelProj o
    · rw [← sum_labelProj (T := T) o]
      exact Equiv.sum_comp (Function.Involutive.toPerm T.dual T.dual_dual)
        fun x => labelProj T Γ dir o x
  simp only [netPlaquette, Matrix.smul_mul, Finset.sum_mul,
    loopNet_mul_labelProj_mul_loopNet hb hΓ hK hR hp hout ho hsep hside, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← one_mul (loopNet T Γ dir W gl (faceLabel T Γ p u) * labelProj T Γ dir o a), ← hsum,
    Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mul_assoc]
  congr 1
  have h1 : (T.qdim t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (T.qdim_pos t).ne'
  push_cast
  field_simp

end Face

end LatticeConjectures.LevinWenNet
