/-
Chains of tubes in a neck.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Excision
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumSlicing
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Tubes
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameMatrixAt

/-!
# Chains of tubes

A twisted space is cut in several necks into many tubes.  Every second one is put into one half, and
the other tubes are put into the other half together with the rest of the space.  The union of both
halves is the space again, with longer necks.

## Main definitions

* `FurtherProofs.PropertyP.chainTime m a k`: the time in the middle of the tube `k`.
* `FurtherProofs.PropertyP.IsChainMap n T g`: a change of the time from a chain to one tube.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_function`: functions on a union.
* `FurtherProofs.PropertyP.TwistedHalf.IsSum.exists_isPart_chain`: chains of tubes.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Function Filter
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The time `t` on a chain of tubes is the time `g t` on one tube: at the ends the length is
changed, and the middle is mapped linearly. -/
structure IsChainMap (n T : ℝ) (g : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) : Prop where
  strictMono : StrictMono g
  deriv_pos (t : ℝ) : 0 < deriv g t
  eq_add (t : ℝ) : t ≤ -(n + T + 1) → g t = t + n
  eq_sub (t : ℝ) : n + T + 1 ≤ t → g t = t - n
  eq_mul (t : ℝ) : |t| ≤ n → g t = 2 / (n + 1) * t

theorem exists_isChainMap {n T : ℝ} (hn : 0 ≤ n) (hT : 1 ≤ T) : ∃ g, IsChainMap n T g := by
  have hn' : 0 < n + 1 := by linarith
  set κ := 2 / (n + 1) with hκ'
  have hκ : 0 < κ := by positivity
  have h1 : κ * n < 2 := by
    rw [hκ', div_mul_eq_mul_div, div_lt_iff₀ hn']
    linarith
  have h2 : 0 ≤ κ * n := by positivity
  obtain ⟨b₁, hb₁, hd₁, h3, h4, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := -(n + T + 1)) (b := -n) (α₀ := 1) (β₀ := n) (α₁ := κ) (β₁ := 0) (by linarith) one_pos hκ
    (by linarith)
  obtain ⟨b₂, hb₂, hd₂, h5, h6, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := κ * n) (b := κ * (n + T + 1)) (α₀ := 1) (β₀ := 0) (α₁ := κ⁻¹) (β₁ := -n)
    (mul_lt_mul_of_pos_left (by linarith) hκ) one_pos (by positivity)
    (by rw [inv_mul_cancel_left₀ hκ.ne']; linarith)
  refine ⟨b₁.trans b₂, hb₂.comp hb₁, fun t => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h7 := ((contMDiff_iff_contDiff.1 b₂.contMDiff).differentiable (by simp) (b₁ t)).hasDerivAt
    have h8 := ((contMDiff_iff_contDiff.1 b₁.contMDiff).differentiable (by simp) t).hasDerivAt
    exact (h7.comp t h8).deriv ▸ mul_pos (hd₂ _) (hd₁ _)
  · show b₂ (b₁ t) = _
    rw [h3 t ht, h5 _ (by linarith)]
    ring
  · show b₂ (b₁ t) = _
    rw [h4 t (by linarith), h6 _ (by rw [add_zero]; exact mul_le_mul_of_nonneg_left ht hκ.le),
      add_zero, inv_mul_cancel_left₀ hκ.ne', sub_eq_add_neg]
  · show b₂ (b₁ t) = _
    obtain ⟨h7, h8⟩ := abs_le.1 ht
    rw [h4 t h7, h5 _ (by rw [add_zero]; exact mul_le_mul_of_nonneg_left h8 hκ.le)]
    ring

theorem IsChainMap.abs_le {n T r s : ℝ} {g : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ} (hg : IsChainMap n T g)
    (hr : T + 1 ≤ r) (hs : |s| ≤ n + r) : |g s| ≤ r := by
  obtain ⟨h1, h2⟩ := _root_.abs_le.1 hs
  refine _root_.abs_le.2 ⟨?_, ?_⟩
  · have h3 := hg.strictMono.monotone h1
    rw [hg.eq_add (-(n + r)) (by linarith)] at h3
    linarith
  · have h3 := hg.strictMono.monotone h2
    rw [hg.eq_sub (n + r) (by linarith)] at h3
    linarith

theorem IsChainMap.exists_eq {n T r s : ℝ} {g : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ}
    (hg : IsChainMap n T g) (hr : T + 1 ≤ r) (hs : |s| ≤ r) : ∃ t, |t| ≤ n + r ∧ g t = s := by
  obtain ⟨h1, h2⟩ := _root_.abs_le.1 hs
  refine ⟨g.symm s, _root_.abs_le.2 ⟨?_, ?_⟩, g.apply_symm_apply s⟩
  · refine hg.strictMono.le_iff_le.1 ?_
    rw [hg.eq_add (-(n + r)) (by linarith), g.apply_symm_apply]
    linarith
  · refine hg.strictMono.le_iff_le.1 ?_
    rw [hg.eq_sub (n + r) (by linarith), g.apply_symm_apply]
    linarith

/-- The time in the middle of the tube `k` in a chain of `2 m + 1` tubes of length `2 a`. -/
def chainTime (m : ℕ) (a : ℝ) (k : ℕ) : ℝ := 2 * (k - m) * a

theorem chainTime_add_one (m : ℕ) (a : ℝ) (k : ℕ) :
    chainTime m a (k + 1) = chainTime m a k + 2 * a := by
  rw [chainTime, chainTime, Nat.cast_succ]
  ring

theorem abs_chainTime_add_le {m k : ℕ} {a r t : ℝ} (ha : 0 ≤ a) (hk : k ≤ 2 * m) (ht : |t| ≤ r) :
    |chainTime m a k + t| ≤ 2 * m * a + r := by
  have h1 : (k : ℝ) ≤ 2 * m := by exact_mod_cast hk
  have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine (abs_add_le _ _).trans (add_le_add (abs_le.2 ⟨?_, ?_⟩) ht) <;> rw [chainTime] <;> nlinarith

/-- The tubes with odd numbers lie in the middle of the chain. -/
theorem abs_chainTime_odd_add_le {m : ℕ} (p : Fin m) {T t : ℝ} (hT : 1 ≤ T) (ht : |t| < T + 3) :
    |chainTime m (T + 2) (2 * p + 1) + t| ≤ 2 * m * (T + 2) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have h3 : (2 * (p : ℕ) + 1 : ℝ) + 1 ≤ 2 * m := by
    exact_mod_cast (by omega : 2 * (p : ℕ) + 1 + 1 ≤ 2 * m)
  have h4 : (0 : ℝ) ≤ (p : ℕ) := Nat.cast_nonneg _
  rw [chainTime]
  push_cast
  refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith

/-- Every time on a chain is a time on one of the tubes. -/
theorem exists_abs_sub_chainTime_le {m : ℕ} {a s : ℝ} (hs : |s| ≤ (2 * m + 1) * a) :
    ∃ k ≤ 2 * m, |s - chainTime m a k| ≤ a := by
  classical
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  have h3 : ∃ k : ℕ, s ≤ chainTime m a k + a := ⟨2 * m, h2.trans_eq (by
    rw [chainTime]
    push_cast
    ring)⟩
  refine ⟨Nat.find h3, Nat.find_min' h3 (h2.trans_eq (by
    rw [chainTime]
    push_cast
    ring)), abs_le.2 ⟨?_, by linarith [Nat.find_spec h3]⟩⟩
  rcases h4 : Nat.find h3 with _ | k
  · rw [chainTime, Nat.cast_zero]
    linarith
  · have h5 := Nat.find_min h3 (m := k) (by omega)
    rw [chainTime_add_one]
    linarith [not_le.1 h5]

/-- The tubes of a chain do not overlap. -/
theorem le_add_one_of_abs_sub_chainTime_le {m : ℕ} {a s : ℝ} (ha : 0 < a) {k k' : ℕ}
    (h : |s - chainTime m a k| ≤ a) (h' : |s - chainTime m a k'| ≤ a) : k ≤ k' + 1 := by
  have h1 := (abs_le.1 h).1
  have h2 := (abs_le.1 h').2
  have h3 : (k : ℝ) ≤ k' + 1 := by
    rw [chainTime] at h1 h2
    nlinarith
  exact_mod_cast h3

theorem eq_of_abs_sub_chainTime_lt {m : ℕ} {a s : ℝ} {k k' : ℕ}
    (h : |s - chainTime m a k| < a) (h' : |s - chainTime m a k'| ≤ a) : k = k' := by
  have ha : 0 < a := (abs_nonneg _).trans_lt h
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  obtain ⟨h3, h4⟩ := abs_le.1 h'
  have h5 : (k : ℝ) < k' + 1 := by
    rw [chainTime] at h1 h4
    nlinarith
  have h6 : (k' : ℝ) < k + 1 := by
    rw [chainTime] at h2 h3
    nlinarith
  have h7 : k < k' + 1 := by exact_mod_cast h5
  have h8 : k' < k + 1 := by exact_mod_cast h6
  omega

theorem lineEndTime_lt_iff {s t : ℝ} (hs : 0 < s) : lineEndTime t < s ↔ |t| < s + 2 := by
  rcases le_or_gt 2 |t| with h | h
  · rw [lineEndTime_eq h, sub_lt_iff_lt_add]
  · have h1 : lineEndTime t ≤ 0 := not_lt.1 fun h1 => (lineEndTime_pos_iff.1 h1).not_gt h
    exact ⟨fun _ => by linarith, fun _ => h1.trans_lt hs⟩

theorem lineEndTime_le_iff {s t : ℝ} (hs : 0 < s) : lineEndTime t ≤ s ↔ |t| ≤ s + 2 := by
  rcases le_or_gt 2 |t| with h | h
  · rw [lineEndTime_eq h, sub_le_iff_le_add]
  · have h1 : lineEndTime t ≤ 0 := not_lt.1 fun h1 => (lineEndTime_pos_iff.1 h1).not_gt h
    exact ⟨fun _ => by linarith, fun _ => h1.trans hs.le⟩

variable {N Q K E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace Q] [ChartedSpace H' Q] [TopologicalSpace K] [ChartedSpace H' K]
  [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) Q] [MulAction (Fin 2 → ℤˣ) K]
  {f : Fin 3 → (y : N) → TangentSpace J y} {f₁ : Fin 3 → (y : Q) → TangentSpace J y}
  {A : Q → Matrix (Fin 4) (Fin 4) ℝ} {c : Q → ℍ[ℝ]}

namespace TwistedHalf

section Tube

variable {g : Fin 3 → (y : K) → TangentSpace J y} {B : K → Matrix (Fin 4) (Fin 4) ℝ} {b : K → ℍ[ℝ]}
  {R : TwistedHalf g B b} {A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c' : N → ℍ[ℝ]} {φ : ℤˣ → N → K}
  {τ : R.toPiece → ℝ} {w : OpenPartialHomeomorph (ℝ × N) R.toPiece}

/-- All slices of a tube are at its ends. -/
theorem IsTube.exists_end_eq (h : R.IsTube f A' c' φ τ w) (y : K) : ∃ s z, φ s z = y := by
  have h1 : 0 < (1 : ℝ) := one_pos
  have h2 := h.neckTime_eq (R.neck (1, y))
  rw [show R.neckTime _ = 1 from R.isProductEnd.height (1, y) h1] at h2
  obtain ⟨z, hz⟩ := h.isProductPart.exists_eq (mem_univ (τ (R.neck (1, y))))
  have h3 : |τ (R.neck (1, y))| = 3 := by
    have h4 : 2 < |τ (R.neck (1, y))| := lineEndTime_pos_iff.1 (h2 ▸ h1)
    rw [lineEndTime_eq h4.le] at h2
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ, τ (R.neck (1, y)) = -((s : ℤ) : ℝ) * (1 + 2) := by
    rcases eq_or_eq_neg_of_abs_eq h3 with h4 | h4
    · exact ⟨-1, by rw [h4]; norm_num⟩
    · exact ⟨1, by rw [h4]; norm_num⟩
  refine ⟨s, z, ?_⟩
  rw [hs, ← h.neck_eq s 1 z h1] at hz
  exact congrArg Prod.snd (R.neck.injOn (R.isProductEnd.mem_source h1)
    (R.isProductEnd.mem_source h1) hz)

theorem IsTube.coord_surjective (h : R.IsTube f A' c' φ τ w) (x : R.toPiece) :
    ∃ t y, w (t, y) = x := by
  obtain ⟨y, hy⟩ := h.isProductPart.exists_eq (mem_univ (τ x))
  exact ⟨_, y, hy⟩

theorem IsTube.neckTime_coord (h : R.IsTube f A' c' φ τ w) (t : ℝ) (y : N) :
    R.neckTime (w (t, y)) = lineEndTime t :=
  (h.neckTime_eq _).trans (congrArg lineEndTime (h.isProductPart.height (t, y) (mem_univ _)))

theorem IsTube.symm_coord (h : R.IsTube f A' c' φ τ w) (p : ℝ × N) : w.symm (w p) = p :=
  w.left_inv (h.isProductPart.mem_source (mem_univ _))

/-- A tube is mapped to another one, with a positive change of the time. -/
theorem IsTube.exists_hasFrameMatrixAt {π : N → Q}
    (h : R.IsTube f (fun y => A (π y)) c' φ τ w) (hπ : IsFrameEmbedding J J (Fin 2 → ℤˣ) f f₁ π)
    {X : Piece (Fin 2 → ℤˣ) pairTwist} {l : ℝ × Q → X} {θ : ℝ → ℝ} {t : ℝ} {y : N}
    (hl : HasFrameMatrixAt (cylinderFrame f₁) X.frame l (A (π y)) (θ t, π y))
    (hθ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ θ t) (hθ' : 0 < deriv θ t) :
    ∃ P, P.PosDef ∧ HasFrameMatrixAt R.toPiece.frame X.frame
      (fun x => l (θ (w.symm x).1, π (w.symm x).2)) P (w (t, y)) := by
  have h1 := h.isProductPart.hasFrameMatrixAt (mem_univ (t, y).1)
  have h2 := HasFrameMatrixAt.comp (F := fun p : ℝ × N => (θ p.1, π p.2)) (x := (t, y)) hl
    (hasFrameMatrixAt_time hθ (hπ.isLocalDiffeomorph y) fun i => hπ.mfderiv_eq i y)
  have hA := h.isProductPart.turn_mem y
  refine ⟨_, posDef_turn hA hθ', h1.of_comp ?_ (h2.congr (.of_forall fun p => ?_))⟩
  · rw [(Matrix.mem_specialOrthogonalGroup_iff.1 hA).2]
    exact isUnit_one
  · rw [comp_apply, h.symm_coord]
    rfl

end Tube

/-- **Functions on a union** are given by functions on the halves which agree in the middle of the
neck. -/
theorem IsUnion.exists_function {g g' : Fin 3 → (y : K) → TangentSpace J y}
    {B B' : K → Matrix (Fin 4) (Fin 4) ℝ} {b : K → ℍ[ℝ]} {L : TwistedHalf g B b}
    {R : TwistedHalf g' B' b} {X : TwistedSpace} {i : OpenPartialHomeomorph L.toPiece X}
    {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ} (h : L.IsUnion R X i k T) {V : Type*}
    {a : L.toPiece → V} {a' : R.toPiece → V}
    (ha : ∀ t ∈ Ioo (T - 1) (T + 1), ∀ y, a (L.neck (t, y)) = a' (R.neck (2 * T - t, y))) :
    ∃ F : X → V, (∀ x, L.neckTime x < T + 1 → F (i x) = a x) ∧
      ∀ x, R.neckTime x < T + 1 → F (k x) = a' x := by
  classical
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hT := h.one_le
  have h1 : ∀ x, L.neckTime x < T + 1 → i.symm (i x) = x := fun x hx =>
    i.left_inv (hσ.left.source_eq.superset (show _ < 2 * T by linarith))
  refine ⟨fun z => if z ∈ i '' {x | L.neckTime x < T + 1} then a (i.symm z) else a' (k.symm z),
    fun x hx => ?_, fun x hx => ?_⟩
  · exact (if_pos ⟨x, hx, rfl⟩).trans (congrArg a (h1 x hx))
  · by_cases h2 : k x ∈ i '' {x | L.neckTime x < T + 1}
    · refine (if_pos h2).trans ?_
      obtain ⟨x', hx', h2⟩ := h2
      have hx' : L.neckTime x' < T + 1 := hx'
      obtain ⟨t, ht, y, rfl, rfl⟩ := h.exists_neck_eq (by linarith) (by linarith) h2
      rw [← h2, h1 _ hx']
      have h3 := L.isProductEnd.height (t, y) ht.1
      have h4 := R.isProductEnd.height (2 * T - t, y) (by linarith [ht.2])
      refine ha t ⟨?_, ?_⟩ y
      · rw [h4] at hx
        linarith
      · exact h3.symm.trans_lt hx'
    · exact (if_neg h2).trans (congrArg a' (k.left_inv (hσ.right.source_eq.superset
        (show _ < 2 * T by linarith))))

section Chain

variable {ι : Type} {N : ι → Type} [∀ a, TopologicalSpace (N a)] [∀ a, ChartedSpace H' (N a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (N a)] {f : ∀ a, Fin 3 → (y : N a) → TangentSpace J y} {m : ι → ℕ}
  {S : Type} [TopologicalSpace S] [ChartedSpace H' S] [MulAction (Fin 2 → ℤˣ) S]
  {u u' : Fin 3 → (y : S) → TangentSpace J y} {U U' : S → Matrix (Fin 4) (Fin 4) ℝ} {v : S → ℍ[ℝ]}
  {P : Option (Σ a, Fin (m a)) → Type} [∀ a, TopologicalSpace (P a)] [∀ a, ChartedSpace H' (P a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (P a)] {e : ∀ a, Fin 3 → (y : P a) → TangentSpace J y}
  {B : ∀ a, P a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, P a → ℍ[ℝ]}
  {P' : (Σ a, Fin (m a + 1)) → Type} [∀ r, TopologicalSpace (P' r)] [∀ r, ChartedSpace H' (P' r)]
  [∀ r, MulAction (Fin 2 → ℤˣ) (P' r)] {e' : ∀ r, Fin 3 → (y : P' r) → TangentSpace J y}
  {B' : ∀ r, P' r → Matrix (Fin 4) (Fin 4) ℝ} {b' : ∀ r, P' r → ℍ[ℝ]}
  {L : TwistedHalf u U v} {M : ∀ a, TwistedHalf (e a) (B a) (b a)} {φ : ∀ a, P a → S}
  {jL : ∀ a, (M a).toPiece → L.toPiece}
  {R : TwistedHalf u' U' v} {M' : ∀ r, TwistedHalf (e' r) (B' r) (b' r)} {φ' : ∀ r, P' r → S}
  {jR : ∀ r, (M' r).toPiece → R.toPiece} {π : ∀ a, N a → Q}
  {χ : ∀ a, ℤˣ → N a.1 → P (some a)} {τ : ∀ a, (M (some a)).toPiece → ℝ}
  {w : ∀ a, OpenPartialHomeomorph (ℝ × N a.1) (M (some a)).toPiece}
  {χ' : ∀ r, ℤˣ → N r.1 → P' r} {τ' : ∀ r, (M' r).toPiece → ℝ}
  {w' : ∀ r, OpenPartialHomeomorph (ℝ × N r.1) (M' r).toPiece}
  {e₁ : Fin 3 → (y : P none) → TangentSpace J y} {B₁ : P none → Matrix (Fin 4) (Fin 4) ℝ}
  {R₁ : TwistedHalf e₁ B₁ (b none)} {φ₁ : ℤˣ → Q → P none} {τ₁ : R₁.toPiece → ℝ}
  {j₁ : OpenPartialHomeomorph (ℝ × Q) R₁.toPiece}
  {X Z : TwistedSpace} {i₁ : OpenPartialHomeomorph (M none).toPiece X}
  {k₁ : OpenPartialHomeomorph R₁.toPiece X} {i : OpenPartialHomeomorph L.toPiece Z}
  {k : OpenPartialHomeomorph R.toPiece Z} {T : ℝ}

/-- The map of a chain of tubes to one tube. -/
theorem IsSum.exists_chain_function (hL : L.IsSum M φ jL) (hR : R.IsSum M' φ' jR)
    (hw : ∀ a, (M (some a)).IsTube (f a.1) (fun y => A (π a.1 y)) (fun y => c (π a.1 y)) (χ a) (τ a)
      (w a))
    (hw' : ∀ r, (M' r).IsTube (f r.1) (fun y => A (π r.1 y)) (fun y => c (π r.1 y)) (χ' r) (τ' r)
      (w' r))
    (hR₁ : R₁.IsTube f₁ A c φ₁ τ₁ j₁)
    (h1 : ∀ a y, φ' ⟨a, 0⟩ (χ' _ 1 y) = φ none (φ₁ 1 (π a y)))
    (h2 : ∀ a y, φ' ⟨a, Fin.last _⟩ (χ' _ (-1) y) = φ none (φ₁ (-1) (π a y)))
    (h3 : ∀ a p y, φ' ⟨a, p.castSucc⟩ (χ' _ (-1) y) = φ (some ⟨a, p⟩) (χ _ 1 y))
    (h4 : ∀ a p y, φ' ⟨a, p.succ⟩ (χ' _ 1 y) = φ (some ⟨a, p⟩) (χ _ (-1) y))
    (hX : (M none).IsUnion R₁ X i₁ k₁ T) (hZ : L.IsUnion R Z i k T)
    {g : ι → ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ} (hg : ∀ a, IsChainMap (2 * m a * (T + 2)) T (g a)) :
    ∃ F : Z.toPiece → X.toPiece,
      (∀ x, (M none).neckTime x < T + 1 → F (i (jL none x)) = i₁ x) ∧
      (∀ a t y, |t| < T + 3 → F (i (jL (some a) (w a (t, y)))) =
        k₁ (j₁ (g a.1 (chainTime (m a.1) (T + 2) (2 * a.2 + 1) + t), π a.1 y))) ∧
      ∀ r t y, |t| < T + 3 → F (k (jR r (w' r (t, y)))) =
        k₁ (j₁ (g r.1 (chainTime (m r.1) (T + 2) (2 * r.2) + t), π r.1 y)) := by
  have hT := hX.one_le
  -- the maps on the parts
  let FL : ∀ a, (M a).toPiece → X := fun a => match a with
    | none => i₁
    | some a => fun x => (k₁ ∘ j₁) (g a.1 (chainTime (m a.1) (T + 2) (2 * a.2 + 1) +
        ((w a).symm x).1), π a.1 ((w a).symm x).2)
  let FR : ∀ r, (M' r).toPiece → X := fun r x => (k₁ ∘ j₁) (g r.1 (chainTime (m r.1) (T + 2)
    (2 * r.2) + ((w' r).symm x).1), π r.1 ((w' r).symm x).2)
  have hsum : ∀ {α : Type} {Y : α → Type} {Y' : Type} {l : ∀ a, Y a → Y'}
      (_ : Bijective fun p : Σ a, Y a => l p.1 p.2) (F : ∀ a, Y a → X),
      ∃ F' : Y' → X, ∀ a y, F' (l a y) = F a y := fun {α Y Y' l} hb F =>
    ⟨fun z => F ((Equiv.ofBijective _ hb).symm z).1 ((Equiv.ofBijective _ hb).symm z).2,
      fun a y => congrArg (fun p : Σ a, Y a => F p.1 p.2)
        ((Equiv.ofBijective _ hb).symm_apply_apply ⟨a, y⟩)⟩
  obtain ⟨aL, haL⟩ := hsum hL.bijective FL
  obtain ⟨aR, haR⟩ := hsum hR.bijective FR
  have hLw : ∀ a t y, aL (jL (some a) (w a (t, y))) = k₁ (j₁ (g a.1 (chainTime (m a.1) (T + 2)
      (2 * a.2 + 1) + t), π a.1 y)) := fun a t y => by
    rw [haL]
    show (k₁ ∘ j₁) (g a.1 (_ + ((w a).symm (w a (t, y))).1), π a.1 ((w a).symm (w a (t, y))).2) = _
    rw [(hw a).symm_coord]
    rfl
  have hRw : ∀ r t y, aR (jR r (w' r (t, y))) = k₁ (j₁ (g r.1 (chainTime (m r.1) (T + 2)
      (2 * r.2) + t), π r.1 y)) := fun r t y => by
    rw [haR]
    show (k₁ ∘ j₁) (g r.1 (_ + ((w' r).symm (w' r (t, y))).1),
      π r.1 ((w' r).symm (w' r (t, y))).2) = _
    rw [(hw' r).symm_coord]
    rfl
  -- they agree in the necks
  have hab : ∀ t ∈ Ioo (T - 1) (T + 1), ∀ y, aL (L.neck (t, y)) = aR (R.neck (2 * T - t, y)) := by
    rintro t ⟨ht, ht'⟩ y
    have ht0 : 0 < t := by linarith
    have ht0' : 0 < 2 * T - t := by linarith
    obtain ⟨⟨⟨a, q⟩, y⟩, rfl⟩ := hR.bijective_slices.2 y
    obtain ⟨s, z, rfl⟩ := (hw' _).exists_end_eq y
    show aL (L.neck (t, φ' ⟨a, q⟩ (χ' ⟨a, q⟩ s z))) = aR (R.neck (_, φ' ⟨a, q⟩ (χ' ⟨a, q⟩ s z)))
    rw [hR.neck_eq _ _ _ ht0', (hw' _).neck_eq _ _ _ ht0', hRw]
    rcases Int.units_eq_one_or s with rfl | rfl
    · induction q using Fin.cases with
      | zero =>
        rw [h1, hL.neck_eq _ _ _ ht0, haL]
        refine (hX.apply_neck t _ ht0 (by linarith)).trans ?_
        rw [hR₁.neck_eq _ _ _ ht0']
        congr 3
        rw [(hg a).eq_add _ (by
          rw [chainTime, Fin.val_zero]
          push_cast
          linarith), chainTime, Fin.val_zero]
        push_cast
        ring
      | succ p =>
        rw [h4, hL.neck_eq _ _ _ ht0, (hw _).neck_eq _ _ _ ht0, hLw]
        congr 4
        rw [chainTime, chainTime, Fin.val_succ]
        push_cast
        ring
    · induction q using Fin.lastCases with
      | last =>
        rw [h2, hL.neck_eq _ _ _ ht0, haL]
        refine (hX.apply_neck t _ ht0 (by linarith)).trans ?_
        rw [hR₁.neck_eq _ _ _ ht0']
        congr 3
        rw [(hg a).eq_sub _ (by
          rw [chainTime, Fin.val_last]
          push_cast
          linarith), chainTime, Fin.val_last]
        push_cast
        ring
      | cast p =>
        rw [h3, hL.neck_eq _ _ _ ht0, (hw _).neck_eq _ _ _ ht0, hLw]
        congr 4
        rw [chainTime, chainTime, Fin.val_castSucc]
        push_cast
        ring
  obtain ⟨F, hFL, hFR⟩ := hZ.exists_function hab
  refine ⟨F, fun x hx => ?_, fun a t y ht => ?_, fun r t y ht => ?_⟩
  · exact (hFL _ ((hL.neckTime_eq _ _).trans_lt hx)).trans (haL _ _)
  · refine (hFL _ ?_).trans (hLw a t y)
    rw [hL.neckTime_eq, (hw a).neckTime_coord, lineEndTime_lt_iff (by linarith)]
    linarith
  · refine (hFR _ ?_).trans (hRw r t y)
    rw [hR.neckTime_eq, (hw' r).neckTime_coord, lineEndTime_lt_iff (by linarith)]
    linarith

/-- **Chains of tubes.**  In the union `Z` the neck `a` is a chain of `2 m a + 1` tubes, which are
in turn parts of `R` and of `L`.  Then `Z` is the union `X`, in which each of these chains is one
tube, up to the frame. -/
theorem IsSum.exists_isPart_chain [Finite ι] (hL : L.IsSum M φ jL) (hR : R.IsSum M' φ' jR)
    (hπ : ∀ a, IsFrameEmbedding J J (Fin 2 → ℤˣ) (f a) f₁ (π a))
    (hπb : Bijective fun p : Σ a, N a => π p.1 p.2)
    (hw : ∀ a, (M (some a)).IsTube (f a.1) (fun y => A (π a.1 y)) (fun y => c (π a.1 y)) (χ a) (τ a)
      (w a))
    (hw' : ∀ r, (M' r).IsTube (f r.1) (fun y => A (π r.1 y)) (fun y => c (π r.1 y)) (χ' r) (τ' r)
      (w' r))
    (hR₁ : R₁.IsTube f₁ A c φ₁ τ₁ j₁)
    (h1 : ∀ a y, φ' ⟨a, 0⟩ (χ' _ 1 y) = φ none (φ₁ 1 (π a y)))
    (h2 : ∀ a y, φ' ⟨a, Fin.last _⟩ (χ' _ (-1) y) = φ none (φ₁ (-1) (π a y)))
    (h3 : ∀ a p y, φ' ⟨a, p.castSucc⟩ (χ' _ (-1) y) = φ (some ⟨a, p⟩) (χ _ 1 y))
    (h4 : ∀ a p y, φ' ⟨a, p.succ⟩ (χ' _ 1 y) = φ (some ⟨a, p⟩) (χ _ (-1) y))
    (hX : (M none).IsUnion R₁ X i₁ k₁ T) (hZ : L.IsUnion R Z i k T) :
    ∃ F : Z.toPiece → X.toPiece, Piece.IsPart F ∧ Surjective F ∧
      (∃ K, IsCompact K ∧ ∀ x ∉ K, ∀ n,
        mfderiv (𝓡 4) (𝓡 4) F x (Z.toPiece.frame n x) = X.toPiece.frame n (F x)) ∧
      (∀ x, ∃ D : Matrix (Fin 4) (Fin 4) ℝ, D.PosDef ∧ ∀ n,
        mfderiv (𝓡 4) (𝓡 4) F x (Z.toPiece.frame n x) = ∑ l, D n l • X.toPiece.frame l (F x)) ∧
      (∀ x : Z, X.complexField (F x) = Z.complexField x) ∧
      (∀ x, (M none).neckTime x < T + 1 → F (i (jL none x)) = i₁ x) ∧
      ∀ a t y, |t| < T + 3 → F (i (jL (some a) (w a (t, y)))) =
        k₁ (j₁ (2 / (2 * m a.1 * (T + 2) + 1) *
          (chainTime (m a.1) (T + 2) (2 * a.2 + 1) + t), π a.1 y)) := by
  have hT := hX.one_le
  have hT2 : 0 < T + 2 := by linarith
  choose g hg using fun a => exists_isChainMap (n := 2 * m a * (T + 2)) (by positivity) hT
  obtain ⟨F, h5, h6, h7⟩ := hL.exists_chain_function hR hw hw' hR₁ h1 h2 h3 h4 hX hZ hg
  obtain ⟨σ₁, hσ₁⟩ := hX.exists_isLongNeck
  obtain ⟨σ, hσ⟩ := hZ.exists_isLongNeck
  have hL2 : ∀ {a} {x : (M a).toPiece}, (M a).neckTime x < 2 * T → jL a x ∈ i.source :=
    fun {a x} hx => hσ.left.source_eq.superset ((hL.neckTime_eq a x).trans_lt hx)
  have hR2 : ∀ {r} {x : (M' r).toPiece}, (M' r).neckTime x < 2 * T → jR r x ∈ k.source :=
    fun {r x} hx => hσ.right.source_eq.superset ((hR.neckTime_eq r x).trans_lt hx)
  have hwt : ∀ {a t s} (y), 0 < s → |t| < s + 2 → (M (some a)).neckTime (w a (t, y)) < s :=
    fun {a t s} y hs ht => by rwa [(hw a).neckTime_coord, lineEndTime_lt_iff hs]
  have hwt' : ∀ {r t s} (y), 0 < s → |t| < s + 2 → (M' r).neckTime (w' r (t, y)) < s :=
    fun {r t s} y hs ht => by rwa [(hw' r).neckTime_coord, lineEndTime_lt_iff hs]
  -- all points lie on one of the parts
  have hcov : ∀ z : Z, (∃ x, (M none).neckTime x < T ∧ i (jL none x) = z) ∨
      (∃ a t y, |t| < T + 2 ∧ i (jL (some a) (w a (t, y))) = z) ∨
      ∃ r t y, |t| ≤ T + 2 ∧ k (jR r (w' r (t, y))) = z := fun z => by
    rcases lt_or_ge (σ z) 0 with h8 | h8
    · have h9 : z ∈ i.target := hσ.left.target_eq.superset (show σ z < T by linarith)
      have h10 := hσ.left.apply_eq (i.symm z) (hσ.left.source_eq.subset (i.map_target h9))
      rw [i.right_inv h9] at h10
      obtain ⟨⟨a, x⟩, hx⟩ := hL.bijective.2 (i.symm z)
      have hx : jL a x = i.symm z := hx
      rw [← hx, hL.neckTime_eq] at h10
      have h11 : i (jL a x) = z := by rw [hx, i.right_inv h9]
      rcases a with _ | a
      · exact .inl ⟨x, by linarith, h11⟩
      · obtain ⟨t, y, rfl⟩ := (hw a).coord_surjective x
        rw [(hw a).neckTime_coord] at h10
        exact .inr (.inl ⟨a, t, y, (lineEndTime_lt_iff (by linarith)).1 (by linarith), h11⟩)
    · have h9 : z ∈ k.target := hσ.right.target_eq.superset (show -σ z < T by linarith)
      have h10 := hσ.right.apply_eq (k.symm z) (hσ.right.source_eq.subset (k.map_target h9))
      rw [k.right_inv h9] at h10
      obtain ⟨⟨r, x⟩, hx⟩ := hR.bijective.2 (k.symm z)
      have hx : jR r x = k.symm z := hx
      rw [← hx, hR.neckTime_eq] at h10
      obtain ⟨t, y, rfl⟩ := (hw' r).coord_surjective x
      rw [(hw' r).neckTime_coord] at h10
      exact .inr (.inr ⟨r, t, y, (lineEndTime_le_iff (by linarith)).1 (by linarith),
        by rw [hx, k.right_inv h9]⟩)
  -- the coordinates of the tubes in `X`
  have hk₁ : ∀ {s : ℝ} (y), |s| ≤ T + 2 → R₁.neckTime (j₁ (s, y)) ≤ T := fun {s} y hs => by
    rwa [hR₁.neckTime_coord, lineEndTime_le_iff (by linarith)]
  have hk₂ : ∀ {s : ℝ} (y), |s| ≤ T + 2 → j₁ (s, y) ∈ k₁.source := fun {s} y hs =>
    hσ₁.right.source_eq.superset (show _ < 2 * T by linarith [hk₁ y hs])
  have hl : ∀ {s : ℝ} (y), |s| ≤ T + 2 → HasFrameMatrixAt (cylinderFrame f₁) X.toPiece.frame
      (fun p => k₁ (j₁ p)) (A y) (s, y) := fun {s} y hs => by
    have h8 := HasFrameMatrixAt.comp (Piece.hasFrameMatrixAt_of_identification
      (L := R₁.toPiece) (X := X.toPiece) hσ₁.right.identification (hk₂ y hs))
      (hR₁.isProductPart.hasFrameMatrixAt (mem_univ (s, y).1))
    rw [mul_one] at h8
    exact h8
  have hli : ∀ {a a' s s' y y'}, |g a s| ≤ T + 2 → |g a' s'| ≤ T + 2 →
      k₁ (j₁ (g a s, π a y)) = k₁ (j₁ (g a' s', π a' y')) →
        (⟨a, y⟩ : Σ a, N a) = ⟨a', y'⟩ ∧ s = s' :=
    fun {a a' s s' y y'} hs hs' h => by
      have h8 := congrArg j₁.symm (k₁.injOn (hk₂ _ hs) (hk₂ _ hs') h)
      rw [hR₁.symm_coord, hR₁.symm_coord, Prod.mk.injEq] at h8
      cases hπb.1 (a₁ := ⟨a, y⟩) (a₂ := ⟨a', y'⟩) h8.2
      exact ⟨rfl, (hg a).strictMono.injective h8.1⟩
  have hgs : ∀ {a q t}, q ≤ 2 * m a → |t| ≤ T + 2 →
      |g a (chainTime (m a) (T + 2) q + t)| ≤ T + 2 := fun {a q t} hq ht =>
    (hg a).abs_le (by linarith) (abs_chainTime_add_le hT2.le hq ht)
  have hq1 : ∀ a : Σ a, Fin (m a), 2 * (a.2 : ℕ) + 1 ≤ 2 * m a.1 := fun a => by
    have := a.2.isLt
    omega
  have hq2 : ∀ r : Σ a, Fin (m a + 1), 2 * (r.2 : ℕ) ≤ 2 * m r.1 := fun r => by
    have := r.2.isLt
    omega
  -- the matrices
  have hE : ∀ a x, (M a).neckTime x < 2 * T → HasFrameMatrixAt (M a).toPiece.frame Z.toPiece.frame
      (fun x => i (jL a x)) 1 x := fun a x hx => by
    have h8 := HasFrameMatrixAt.comp (Piece.hasFrameMatrixAt_of_identification
      (L := L.toPiece) (X := Z.toPiece) hσ.left.identification (hL2 hx))
      ((hL.isEmbedding a).hasFrameMatrixAt x)
    rw [mul_one] at h8
    exact h8
  have hE' : ∀ r x, (M' r).neckTime x < 2 * T → HasFrameMatrixAt (M' r).toPiece.frame
      Z.toPiece.frame (fun x => k (jR r x)) 1 x := fun r x hx => by
    have h8 := HasFrameMatrixAt.comp (Piece.hasFrameMatrixAt_of_identification
      (L := R.toPiece) (X := Z.toPiece) hσ.right.identification (hR2 hx))
      ((hR.isEmbedding r).hasFrameMatrixAt x)
    rw [mul_one] at h8
    exact h8
  have hgl : ∀ a s t, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t => g a (s + t)) t :=
    fun a s t => (Diffeomorph.trans (⟨Equiv.addLeft s, (contDiff_const.add contDiff_id).contMDiff,
      (contDiff_const.add contDiff_id).contMDiff⟩ : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ)
        (g a)).isLocalDiffeomorph t
  have hgd : ∀ a s t, 0 < deriv (fun t => g a (s + t)) t := fun a s t => by
    rw [deriv_comp_const_add]
    exact (hg a).deriv_pos _
  have hD0 : ∀ x, (M none).neckTime x < T →
      HasFrameMatrixAt Z.toPiece.frame X.toPiece.frame F 1 (i (jL none x)) := fun x hx => by
    refine HasFrameMatrixAt.of_eventuallyEq (j := fun x => i (jL none x)) (hE none x (by linarith))
      (Piece.hasFrameMatrixAt_of_identification (L := (M none).toPiece) (X := X.toPiece)
        hσ₁.left.identification (hσ₁.left.source_eq.superset (show _ < 2 * T by linarith))) ?_
    filter_upwards [(isOpen_lt (M none).isNeckTimeFunction.contMDiff.continuous
      continuous_const).mem_nhds (show (M none).neckTime x < T + 1 by linarith)] with x' hx'
    exact h5 x' hx'
  have hD1 : ∀ a t y, |t| < T + 2 → ∃ D, D.PosDef ∧
      HasFrameMatrixAt Z.toPiece.frame X.toPiece.frame F D (i (jL (some a) (w a (t, y)))) :=
    fun a t y ht => by
      have h8 := hwt (a := a) y (by linarith) ht
      obtain ⟨D, hD, h9⟩ := (hw a).exists_hasFrameMatrixAt (hπ a.1)
        (θ := fun t => g a.1 (chainTime (m a.1) (T + 2) (2 * a.2 + 1) + t))
        (hl (π a.1 y) (hgs (hq1 a) ht.le)) (hgl _ _ _) (hgd _ _ _)
      refine ⟨D, hD, (hE (some a) _ (by linarith)).of_eventuallyEq h9 ?_⟩
      filter_upwards [(isOpen_lt (M (some a)).isNeckTimeFunction.contMDiff.continuous
        continuous_const).mem_nhds (show (M (some a)).neckTime (w a (t, y)) < T + 1 by linarith)]
        with x hx
      obtain ⟨t, y, rfl⟩ := (hw a).coord_surjective x
      rw [(hw a).symm_coord]
      refine h6 a t y ?_
      have h10 : (M (some a)).neckTime (w a (t, y)) < T + 1 := hx
      rw [(hw a).neckTime_coord, lineEndTime_lt_iff (by linarith)] at h10
      linarith
  have hD2 : ∀ r t y, |t| ≤ T + 2 → ∃ D, D.PosDef ∧
      HasFrameMatrixAt Z.toPiece.frame X.toPiece.frame F D (k (jR r (w' r (t, y)))) :=
    fun r t y ht => by
      have h8 := hwt' (r := r) (s := T + 1) y (by linarith) (by linarith)
      obtain ⟨D, hD, h9⟩ := (hw' r).exists_hasFrameMatrixAt (hπ r.1)
        (θ := fun t => g r.1 (chainTime (m r.1) (T + 2) (2 * r.2) + t))
        (hl (π r.1 y) (hgs (hq2 r) ht)) (hgl _ _ _) (hgd _ _ _)
      refine ⟨D, hD, (hE' r _ ?_).of_eventuallyEq h9 ?_⟩
      · rw [(hw' r).neckTime_coord, lineEndTime_lt_iff (by linarith)]
        linarith
      filter_upwards [(isOpen_lt (M' r).isNeckTimeFunction.contMDiff.continuous
        continuous_const).mem_nhds h8] with x hx
      obtain ⟨t, y, rfl⟩ := (hw' r).coord_surjective x
      rw [(hw' r).symm_coord]
      refine h7 r t y ?_
      have h10 : (M' r).neckTime (w' r (t, y)) < T + 1 := hx
      rw [(hw' r).neckTime_coord, lineEndTime_lt_iff (by linarith)] at h10
      linarith
  have hD : ∀ z, ∃ D, D.PosDef ∧
      HasFrameMatrixAt Z.toPiece.frame X.toPiece.frame F D z := fun z => by
    rcases hcov z with ⟨x, hx, rfl⟩ | ⟨a, t, y, ht, rfl⟩ | ⟨r, t, y, ht, rfl⟩
    exacts [⟨1, .one, hD0 x hx⟩, hD1 a t y ht, hD2 r t y ht]
  have hno : ∀ {x s y}, (M none).neckTime x < T → |s| ≤ T + 2 → i₁ x ≠ k₁ (j₁ (s, y)) :=
    fun {x s y} hx hs h => by
      have h8 := hk₁ y hs
      obtain ⟨t, ht, y', rfl, h9⟩ := hX.exists_neck_eq (by linarith) (by linarith) h
      have h10 := (M none).isProductEnd.height (t, y') ht.1
      have h11 := R₁.isProductEnd.height (2 * T - t, y') (by linarith [ht.2])
      rw [h9] at h11
      rw [h10] at hx
      rw [h11] at h8
      linarith
  have hlg : ∀ (h : Fin 2 → ℤˣ) {a s} (y), |s| ≤ T + 2 →
      k₁ (j₁ (s, π a (h • y))) = h • k₁ (j₁ (s, π a y)) := fun h {a s} y hs => by
    rw [(hπ a).map_smul, hR₁.isProductPart.smul h s _ (mem_univ _), hσ₁.right.map_smul h _
      (by linarith [hk₁ (π a y) hs])]
  have hlc : ∀ {s : ℝ} (y), |s| ≤ T + 2 → X.complexField (k₁ (j₁ (s, y))) = c y :=
    fun {s} y hs => (hX.complexField_right _ (hk₂ y hs)).trans (hR₁.complexField_eq _)
  have hpar : ∀ {a q q' t t'}, chainTime (m a) (T + 2) q + t = chainTime (m a) (T + 2) q' + t' →
      |t| < T + 2 → |t'| ≤ T + 2 → q = q' ∧ t = t' := fun {a q q' t t'} h ht ht' => by
    obtain rfl := eq_of_abs_sub_chainTime_lt (m := m a) (s := chainTime (m a) (T + 2) q + t)
      (k := q) (k' := q') (by rwa [add_sub_cancel_left]) (by rwa [h, add_sub_cancel_left])
    exact ⟨rfl, add_left_cancel h⟩
  have hF1 : ∀ {a t} (y), |t| ≤ T + 2 → F (i (jL (some a) (w a (t, y)))) =
      k₁ (j₁ (g a.1 (chainTime (m a.1) (T + 2) (2 * a.2 + 1) + t), π a.1 y)) := fun {a t} y ht =>
    h6 a t y (by linarith)
  have hF2 : ∀ {r t} (y), |t| ≤ T + 2 → F (k (jR r (w' r (t, y)))) =
      k₁ (j₁ (g r.1 (chainTime (m r.1) (T + 2) (2 * r.2) + t), π r.1 y)) := fun {r t} y ht =>
    h7 r t y (by linarith)
  refine ⟨F, ⟨fun z z' hz => ?_, fun z => ?_, fun h z => ?_, fun z => ?_⟩, fun x => ?_, ?_,
    fun z => ?_, fun z => ?_, h5, fun a t y ht => ?_⟩
  · rcases hcov z with ⟨x, hx, rfl⟩ | ⟨⟨a, p⟩, t, y, ht, rfl⟩ | ⟨⟨a, p⟩, t, y, ht, rfl⟩ <;>
      rcases hcov z' with
        ⟨x', hx', rfl⟩ | ⟨⟨a', p'⟩, t', y', ht', rfl⟩ | ⟨⟨a', p'⟩, t', y', ht', rfl⟩
    · rw [h5 x (by linarith), h5 x' (by linarith)] at hz
      rw [i₁.injOn (hσ₁.left.source_eq.superset (show _ < 2 * T by linarith))
        (hσ₁.left.source_eq.superset (show _ < 2 * T by linarith)) hz]
    · rw [h5 x (by linarith), hF1 y' ht'.le] at hz
      exact (hno hx (hgs (hq1 _) ht'.le) hz).elim
    · rw [h5 x (by linarith), hF2 y' ht'] at hz
      exact (hno hx (hgs (hq2 _) ht') hz).elim
    · rw [hF1 y ht.le, h5 x' (by linarith)] at hz
      exact (hno hx' (hgs (hq1 _) ht.le) hz.symm).elim
    · rw [hF1 y ht.le, hF1 y' ht'.le] at hz
      obtain ⟨⟨⟩, h8⟩ := hli (hgs (hq1 _) ht.le) (hgs (hq1 _) ht'.le) hz
      obtain ⟨h9, rfl⟩ := hpar h8 ht ht'.le
      rw [Fin.ext (by simpa using h9 : (p : ℕ) = p')]
    · rw [hF1 y ht.le, hF2 y' ht'] at hz
      obtain ⟨⟨⟩, h8⟩ := hli (hgs (hq1 _) ht.le) (hgs (hq2 _) ht') hz
      have h9 : 2 * (p : ℕ) + 1 = 2 * p' := (hpar h8 ht ht').1
      omega
    · rw [hF2 y ht, h5 x' (by linarith)] at hz
      exact (hno hx' (hgs (hq2 _) ht) hz.symm).elim
    · rw [hF2 y ht, hF1 y' ht'.le] at hz
      obtain ⟨⟨⟩, h8⟩ := hli (hgs (hq2 _) ht) (hgs (hq1 _) ht'.le) hz
      have h9 : 2 * (p' : ℕ) + 1 = 2 * p := (hpar h8.symm ht' ht).1
      omega
    · rw [hF2 y ht, hF2 y' ht'] at hz
      obtain ⟨⟨⟩, h8⟩ := hli (hgs (hq2 _) ht) (hgs (hq2 _) ht') hz
      have h9 : ∀ {q}, |chainTime (m a) (T + 2) q + t - chainTime (m a) (T + 2) q| ≤ T + 2 := by
        simpa only [add_sub_cancel_left, forall_const] using ht
      have h10 : |chainTime (m a) (T + 2) (2 * p) + t - chainTime (m a) (T + 2) (2 * p')| ≤
          T + 2 := by
        rwa [h8, add_sub_cancel_left]
      have h11 := le_add_one_of_abs_sub_chainTime_le hT2 h9 h10
      have h12 := le_add_one_of_abs_sub_chainTime_le hT2 h10 h9
      obtain rfl : p = p' := Fin.ext (by omega)
      rw [add_left_cancel h8]
  · obtain ⟨D, -, h8⟩ := hD z
    exact h8.isLocalDiffeomorphAt.contMDiffAt
  · rcases hcov z with ⟨x, hx, rfl⟩ | ⟨a, t, y, ht, rfl⟩ | ⟨r, t, y, ht, rfl⟩
    · have h8 : (M none).neckTime (h • x) = _ := (M none).isNeckTimeFunction.smul h x
      refine (congrArg F ((congrArg i ((hL.isEmbedding _).map_smul h x)).trans
        (hσ.left.map_smul h _ ((hL.neckTime_eq _ _).trans_lt (by linarith))))).symm.trans ?_
      rw [h5 x (by linarith), h5 _ (by linarith)]
      exact hσ₁.left.map_smul h _ (by linarith)
    · have h8 := hwt (a := a) y (by linarith) ht
      refine (congrArg F ((congrArg i ((hL.isEmbedding _).map_smul h _)).trans
        (hσ.left.map_smul h _ ((hL.neckTime_eq _ _).trans_lt (by linarith))))).symm.trans ?_
      rw [← (hw a).isProductPart.smul h t y (mem_univ _), hF1 _ ht.le, hF1 _ ht.le]
      exact hlg h y (hgs (hq1 a) ht.le)
    · have h8 := hwt' (r := r) (t := t) (s := T + 1 / 2) y (by linarith) (by linarith)
      refine (congrArg F ((congrArg k ((hR.isEmbedding _).map_smul h _)).trans
        (hσ.right.map_smul h _ ((hR.neckTime_eq _ _).trans_lt (by linarith))))).symm.trans ?_
      rw [← (hw' r).isProductPart.smul h t y (mem_univ _), hF2 _ ht, hF2 _ ht]
      exact hlg h y (hgs (hq2 r) ht)
  · obtain ⟨D, hD, h8⟩ := hD z
    exact ⟨D, hD.det_pos, h8.mfderiv_eq⟩
  · rcases lt_or_ge (σ₁ x) 0 with h8 | h8
    · have h9 : x ∈ i₁.target := hσ₁.left.target_eq.superset (show σ₁ x < T by linarith)
      have h10 := hσ₁.left.apply_eq (i₁.symm x) (hσ₁.left.source_eq.subset (i₁.map_target h9))
      rw [i₁.right_inv h9] at h10
      exact ⟨_, (h5 _ (by linarith)).trans (i₁.right_inv h9)⟩
    · have h9 : x ∈ k₁.target := hσ₁.right.target_eq.superset (show -σ₁ x < T by linarith)
      have h10 := hσ₁.right.apply_eq (k₁.symm x) (hσ₁.right.source_eq.subset (k₁.map_target h9))
      rw [k₁.right_inv h9] at h10
      obtain ⟨s, y, hy⟩ := hR₁.coord_surjective (k₁.symm x)
      rw [← hy, hR₁.neckTime_coord] at h10
      obtain ⟨⟨a, y⟩, rfl⟩ := hπb.2 y
      obtain ⟨s, hs, rfl⟩ := (hg a).exists_eq (by linarith)
        ((lineEndTime_le_iff (s := T) (t := s) (by linarith)).1 (by linarith))
      obtain ⟨q, hq, hqs⟩ := exists_abs_sub_chainTime_le (m := m a) (a := T + 2) (s := s)
        (hs.trans_eq (by ring))
      have h11 : x = k₁ (j₁ (g a (chainTime (m a) (T + 2) q + (s - chainTime (m a) (T + 2) q)),
          π a y)) := by
        rw [add_sub_cancel, hy, k₁.right_inv h9]
      rcases q.even_or_odd' with ⟨p, rfl | rfl⟩
      · exact ⟨_, (hF2 (r := ⟨a, p, by omega⟩) y hqs).trans h11.symm⟩
      · exact ⟨_, (hF1 (a := ⟨a, p, by omega⟩) y hqs).trans h11.symm⟩
  · refine ⟨(⋃ a, (fun x => i (jL (some a) x)) '' {x | (M (some a)).neckTime x ≤ T}) ∪
      ⋃ r, (fun x => k (jR r x)) '' {x | (M' r).neckTime x ≤ T}, ?_, fun z hz n => ?_⟩
    · refine (isCompact_iUnion fun a => ?_).union (isCompact_iUnion fun r => ?_)
      · refine ((M (some a)).isCompact_neckTime_le (hw a).card_eq T).image_of_continuousOn
          fun x hx => ContinuousAt.continuousWithinAt ?_
        have h8 := (hE _ x (by linarith [show _ ≤ T from hx])).isLocalDiffeomorphAt
        exact h8.contMDiffAt.continuousAt
      · refine ((M' r).isCompact_neckTime_le (hw' r).card_eq T).image_of_continuousOn
          fun x hx => ContinuousAt.continuousWithinAt ?_
        have h8 := (hE' _ x (by linarith [show _ ≤ T from hx])).isLocalDiffeomorphAt
        exact h8.contMDiffAt.continuousAt
    · rcases hcov z with ⟨x, hx, rfl⟩ | ⟨a, t, y, ht, rfl⟩ | ⟨r, t, y, ht, rfl⟩
      · exact ((hD0 x hx).mfderiv_eq n).trans (by simp [Matrix.one_apply])
      · exact (hz (.inl (mem_iUnion.2 ⟨a, _, (hwt y (by linarith) ht).le, rfl⟩))).elim
      · refine (hz (.inr (mem_iUnion.2 ⟨r, _, ?_, rfl⟩))).elim
        show (M' r).neckTime _ ≤ T
        rwa [(hw' r).neckTime_coord, lineEndTime_le_iff (by linarith)]
  · obtain ⟨D, hD, h8⟩ := hD z
    exact ⟨D, hD, h8.mfderiv_eq⟩
  · rcases hcov z with ⟨x, hx, rfl⟩ | ⟨a, t, y, ht, rfl⟩ | ⟨r, t, y, ht, rfl⟩
    · rw [h5 x (by linarith)]
      refine (hX.complexField_left _ (hσ₁.left.source_eq.superset
        (show _ < 2 * T by linarith))).trans
          (.trans ?_ (hZ.complexField_left _ (hL2 (by linarith))).symm)
      exact (hL.complexField_eq _ _).symm
    · have h8 := hwt (a := a) y (by linarith) ht
      rw [hF1 y ht.le, hlc _ (hgs (hq1 a) ht.le)]
      refine .trans ?_ (hZ.complexField_left _ (hL2 (by linarith))).symm
      rw [hL.complexField_eq, (hw a).complexField_eq]
    · have h8 := hwt' (r := r) (t := t) (s := T + 1 / 2) y (by linarith) (by linarith)
      rw [hF2 y ht, hlc _ (hgs (hq2 r) ht)]
      refine .trans ?_ (hZ.complexField_right _ (hR2 (by linarith))).symm
      rw [hR.complexField_eq, (hw' r).complexField_eq]
  · rw [h6 a t y ht, (hg a.1).eq_mul _ (abs_chainTime_odd_add_le a.2 hT ht)]

end Chain

end TwistedHalf

end FurtherProofs.PropertyP
