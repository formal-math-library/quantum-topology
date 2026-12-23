/-
Operators with parameters and conditions on a manifold with a long neck and on its halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Edge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Exhausting

/-!
# Operators on long necks and on their halves

Let `X` be a manifold with a neck of length `r`, made of two halves. An operator `D` on `X` with
parameters and conditions is compared with an operator `D'` on the left half: `IsHalf` says that `D`
is `D'` up to `ε` on the left half, and `IsCuttable` that `D'` almost commutes with the cut-offs in
the neck. Then `D` and `D'` almost commute with cutting off and with glueing.

## Main results

* `LongNeck.IsHalf.norm_fst_cut_sub_le`, `LongNeck.IsHalf.norm_snd_cut_sub_le`: cutting off.
* `LongNeck.IsHalf.norm_fst_glue_sub_le`, `LongNeck.IsHalf.norm_snd_glue_sub_le`,
  `LongNeck.IsHalf.norm_snd_glue_le`: glueing.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_zero neckLeft_eq_one)

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n}
  {T'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ} {r ε δ C : ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}
  {Λ Λ' Λ'' Φ Φ' Φ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ'']

namespace LongNeck

variable (X : LongNeck T' s T'' s' T r)

variable (W) in
/-- Functions on the manifold as functions on the left half. -/
def leftLp : Lp W 2 T.volume →L[ℝ] Lp W 2 T'.volume :=
  (X.isSharedCutoff_edge (a := 11 / 16) (by norm_num)).cutLp W

variable (W) in
/-- Functions on the left half, cut off. -/
def trimLp : Lp W 2 T'.volume →L[ℝ] Lp W 2 T'.volume :=
  (X.isSharedCutoff_edge_self (11 / 16)).cutLp W

variable (W) in
/-- Functions and conditions on the left half. -/
def restrict (ϖ : Φ →L[ℝ] Φ') : Lp W 2 T.volume × Φ →L[ℝ] Lp W 2 T'.volume × Φ' :=
  (X.leftLp W).prodMap ϖ

variable (W Φ') in
/-- Functions on the left half, cut off, and conditions. -/
def trim : Lp W 2 T'.volume × Φ' →L[ℝ] Lp W 2 T'.volume × Φ' := (X.trimLp W).prodMap (.id ℝ Φ')

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
theorem norm_trim_le (v : Lp W 2 T'.volume × Φ') : ‖X.trim W Φ' v‖ ≤ ‖v‖ :=
  norm_prod_le_iff.2 ⟨((X.isSharedCutoff_edge_self _).norm_cutLp_le _).trans (norm_fst_le v),
    norm_snd_le v⟩

theorem cutLp_leftLp (f : Lp W 2 T.volume) :
    X.isSharedCutoff_self.cutLp W (X.leftLp W f) = X.isSharedCutoff.cutLp W f :=
  (X.isSharedCutoff_edge (a := 11 / 16) (by norm_num)).cutLp_cutLp_eq X.isSharedCutoff_self
    X.isSharedCutoff (fun _ => neckLeft_mul_edge (by norm_num) _) (fun _ _ => rfl) f

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
theorem cutLp_trimLp (f : Lp W 2 T'.volume) :
    X.isSharedCutoff_self.cutLp W (X.trimLp W f) = X.isSharedCutoff_self.cutLp W f :=
  (X.isSharedCutoff_edge_self _).cutLp_cutLp_eq X.isSharedCutoff_self X.isSharedCutoff_self
    (fun _ => neckLeft_mul_edge (by norm_num) _) (fun _ _ => rfl) f

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
theorem trimLp_cutLp (f : Lp W 2 T'.volume) :
    X.trimLp W (X.isSharedCutoff_self.cutLp W f) = X.isSharedCutoff_self.cutLp W f :=
  X.isSharedCutoff_self.cutLp_cutLp_eq (X.isSharedCutoff_edge_self _) X.isSharedCutoff_self
    (fun _ => (mul_comm _ _).trans (neckLeft_mul_edge (by norm_num) _)) (fun _ _ => rfl) f

theorem edge_leftLp (f : Lp W 2 T.volume) :
    (X.isSharedCutoff_edge_self (-(11 / 16))).cutLp W (X.leftLp W f) =
      (X.isSharedCutoff_edge (a := -(11 / 16)) (by norm_num)).cutLp W f :=
  (X.isSharedCutoff_edge (a := 11 / 16) (by norm_num)).cutLp_cutLp_eq
    (X.isSharedCutoff_edge_self _) (X.isSharedCutoff_edge (by norm_num))
    (fun _ => edge_mul_edge (by norm_num) _) (fun _ _ => rfl) f

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
theorem edge_trimLp (f : Lp W 2 T'.volume) :
    (X.isSharedCutoff_edge_self (-(11 / 16))).cutLp W (X.trimLp W f) =
      (X.isSharedCutoff_edge_self (-(11 / 16))).cutLp W f :=
  (X.isSharedCutoff_edge_self (11 / 16)).cutLp_cutLp_eq (X.isSharedCutoff_edge_self _)
    (X.isSharedCutoff_edge_self _) (fun _ => edge_mul_edge (by norm_num) _) (fun _ _ => rfl) f

section Jets

variable [T2Space L] (hF' : F'.IsIdentification F X.left)

/-- Sections over the manifold as sections over the left half, cut off late. -/
def leftJets : F.jets →L[ℝ] F'.jets :=
  (X.isSharedCutoff_edge (a := 13 / 16) (by norm_num)).cutJets hF'

theorem cutJets_leftJets (J : F.jets) :
    X.isSharedCutoff_self.cutJets F'.isIdentification_refl (X.leftJets hF' J) =
      X.isSharedCutoff.cutJets hF' J :=
  (X.isSharedCutoff_edge (a := 13 / 16) (by norm_num)).cutJets_cutJets_eq X.isSharedCutoff_self
    X.isSharedCutoff hF' F'.isIdentification_refl hF' (fun _ => neckLeft_mul_edge (by norm_num) _)
    (fun _ _ => rfl) J

theorem norm_leftJets_le (hr : 8 * neckSlope ≤ r) (J : F.jets) :
    ‖X.leftJets hF' J‖ ≤ 2 * ‖J‖ := by
  have h1 : 8 * neckSlope / r ≤ 1 := (div_le_one X.pos).2 hr
  exact ((X.isSharedCutoff_edge (a := 13 / 16) (by norm_num)).norm_cutJets_le hF' J).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg J))

/-- Parameters and sections on the left half. -/
def toHalf (π : Λ →L[ℝ] Λ') : Λ × F.jets →L[ℝ] Λ' × F'.jets := π.prodMap (X.leftJets hF')

/-- On the left half the operator `D` is the operator `D'`, up to `ε`. -/
def IsHalf (π : Λ →L[ℝ] Λ') (ϖ : Φ →L[ℝ] Φ') (D : Λ × F.jets →L[ℝ] Lp W 2 T.volume × Φ)
    (D' : Λ' × F'.jets →L[ℝ] Lp W 2 T'.volume × Φ') (ε : ℝ) : Prop :=
  ∀ y, ‖X.restrict W ϖ (D y) - X.trim W Φ' (D' (X.toHalf hF' π y))‖ ≤ ε * ‖y‖

variable {X hF'} in
theorem IsHalf.fst_le {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'} {D : Λ × F.jets →L[ℝ] Lp W 2 T.volume × Φ}
    {D' : Λ' × F'.jets →L[ℝ] Lp W 2 T'.volume × Φ'} (h : X.IsHalf hF' π ϖ D D' ε)
    (y : Λ × F.jets) :
    ‖X.leftLp W (D y).1 - X.trimLp W (D' (π y.1, X.leftJets hF' y.2)).1‖ ≤ ε * ‖y‖ :=
  (norm_fst_le _).trans (h y)

variable {X hF'} in
theorem IsHalf.snd_le {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'} {D : Λ × F.jets →L[ℝ] Lp W 2 T.volume × Φ}
    {D' : Λ' × F'.jets →L[ℝ] Lp W 2 T'.volume × Φ'} (h : X.IsHalf hF' π ϖ D D' ε)
    (y : Λ × F.jets) : ‖ϖ (D y).2 - (D' (π y.1, X.leftJets hF' y.2)).2‖ ≤ ε * ‖y‖ :=
  (norm_snd_le _).trans (h y)

/-- The operator `D'` almost commutes with the cut-offs in the neck, and the parts with parameters
and conditions live before the neck, up to `ε`. -/
structure IsCuttable (D' : Λ' × F'.jets →L[ℝ] Lp W 2 T'.volume × Φ') (ε : ℝ) : Prop where
  norm_cutLp_sub_le (l : Λ') :
    ‖X.isSharedCutoff_self.cutLp W (D' (l, 0)).1 - (D' (l, 0)).1‖ ≤ ε * ‖l‖
  norm_snd_le (J : F'.jets) : J ∈ F'.supportedJets {x | s x < r / 2}ᶜ → ‖(D' (0, J)).2‖ ≤ ε * ‖J‖
  norm_neckLeft_le (J : F'.jets) :
    ‖(D' (0, X.isSharedCutoff_self.cutJets F'.isIdentification_refl J)).1 -
      X.isSharedCutoff_self.cutLp W (D' (0, J)).1‖ ≤ ε * ‖J‖
  norm_edge_le (J : F'.jets) :
    ‖(D' (0, (X.isSharedCutoff_edge_self (-(11 / 16))).cutJets F'.isIdentification_refl J)).1 -
      (X.isSharedCutoff_edge_self (-(11 / 16))).cutLp W (D' (0, J)).1‖ ≤ ε * ‖J‖

variable {X hF'} {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'}
  {D : Λ × F.jets →L[ℝ] Lp W 2 T.volume × Φ} {D' : Λ' × F'.jets →L[ℝ] Lp W 2 T'.volume × Φ'}

theorem IsHalf.swap_swap (h : X.IsHalf hF' π ϖ D D' ε) : X.swap.swap.IsHalf hF' π ϖ D D' ε := by
  have h1 : ∀ Y : LongNeck T' s T'' s' T r, Y = X → ∀ h₁ : F'.IsIdentification F Y.left,
      Y.IsHalf h₁ π ϖ D D' ε := by
    rintro _ rfl _
    exact h
  exact h1 _ X.swap_swap hF'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
theorem IsCuttable.swap_swap (h : X.IsCuttable D' ε) : X.swap.swap.IsCuttable D' ε := by
  rwa [X.swap_swap]

/-- The operators commute with cutting off. -/
theorem IsHalf.norm_fst_cut_sub_le (h : X.IsHalf hF' π ϖ D D' ε) (hD' : X.IsCuttable D' ε)
    (hr : 8 * neckSlope ≤ r) (hε : 0 ≤ ε) (hπ : ∀ l, ‖π l‖ ≤ ‖l‖) (y : Λ × F.jets) :
    ‖(D' (π y.1, X.isSharedCutoff.cutJets hF' y.2)).1 - X.isSharedCutoff.cutLp W (D y).1‖ ≤
      4 * ε * ‖y‖ := by
  let K := X.leftJets hF' y.2
  let c := X.isSharedCutoff_self.cutLp W
  have h1 := (X.isSharedCutoff_self.norm_cutLp_le _).trans (h.fst_le y)
  have h2 := (hD'.norm_neckLeft_le K).trans
    (mul_le_mul_of_nonneg_left (X.norm_leftJets_le hF' hr y.2) hε)
  have h3 := (hD'.norm_cutLp_sub_le (π y.1)).trans (mul_le_mul_of_nonneg_left (hπ y.1) hε)
  have h4 (K : F'.jets) : (D' (π y.1, K)).1 = (D' (π y.1, 0)).1 + (D' (0, K)).1 := by
    rw [← Prod.fst_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h5 : c (X.leftLp W (D y).1 - X.trimLp W (D' (π y.1, K)).1) =
      X.isSharedCutoff.cutLp W (D y).1 - (c (D' (π y.1, 0)).1 + c (D' (0, K)).1) :=
    (map_sub c _ _).trans (congrArg₂ _ (X.cutLp_leftLp _)
      ((X.cutLp_trimLp _).trans ((congrArg c (h4 K)).trans (map_add c _ _))))
  rw [← X.cutJets_leftJets, h4]
  change ‖c (X.leftLp W (D y).1 - X.trimLp W (D' (π y.1, K)).1)‖ ≤ _ at h1
  rw [h5] at h1
  have h6 := mul_le_mul_of_nonneg_left (norm_fst_le y) hε
  have h7 := mul_le_mul_of_nonneg_left (norm_snd_le y) hε
  have h8 (p q p' q' a : Lp W 2 T'.volume) :
      ‖p + q - a‖ ≤ ‖q - q'‖ + ‖p' - p‖ + ‖a - (p' + q')‖ := by
    rw [show p + q - a = (q - q') - (p' - p) - (a - (p' + q')) by abel]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  exact (h8 _ _ _ _ _).trans ((add_le_add (add_le_add h2 h3) h1).trans (by linarith))

/-- The conditions commute with cutting off. -/
theorem IsHalf.norm_snd_cut_sub_le (h : X.IsHalf hF' π ϖ D D' ε) (hD' : X.IsCuttable D' ε)
    (hr : 8 * neckSlope ≤ r) (hε : 0 ≤ ε) (y : Λ × F.jets) :
    ‖(D' (π y.1, X.isSharedCutoff.cutJets hF' y.2)).2 - ϖ (D y).2‖ ≤ 7 * ε * ‖y‖ := by
  have hs : neckSlope / r ≤ 1 := (div_le_one X.pos).2 (by linarith [neckSlope_nonneg])
  have h1 := h.snd_le y
  have h2 := X.norm_leftJets_le hF' hr y.2
  rw [← X.cutJets_leftJets]
  generalize X.leftJets hF' y.2 = K at h1 h2 ⊢
  have h3 := hD'.norm_snd_le _ (X.isSharedCutoff_self.cutJets_sub_mem
    (K := {x | s x < r / 2}) (fun x hx => X.eventuallyEq_one hx) K)
  have h4 := X.isSharedCutoff_self.norm_cutJets_le F'.isIdentification_refl K
  generalize X.isSharedCutoff_self.cutJets F'.isIdentification_refl K = K' at h3 h4 ⊢
  have h5 : (D' (0, K' - K)).2 = (D' (π y.1, K')).2 - (D' (π y.1, K)).2 := by
    rw [← Prod.snd_sub, ← map_sub, Prod.mk_sub_mk, sub_self]
  have h6 : ‖K' - K‖ ≤ 6 * ‖y‖ := by
    have := mul_le_mul_of_nonneg_right hs (norm_nonneg K)
    linarith [norm_sub_le K' K, norm_snd_le y]
  rw [h5] at h3
  have h7 := norm_sub_le_norm_sub_add_norm_sub (D' (π y.1, K')).2 (D' (π y.1, K)).2 (ϖ (D y).2)
  rw [norm_sub_rev] at h1
  linarith [mul_le_mul_of_nonneg_left h6 hε]

end Jets

section Glue

variable [BoundarylessManifold I M] [SigmaCompactSpace M]

theorem leftLp_glue (f : Lp W 2 T'.volume) :
    X.leftLp W (X.isSharedCutoff.symm.cutLp W f) = X.isSharedCutoff_self.cutLp W f :=
  X.isSharedCutoff.symm.cutLp_cutLp_eq (X.isSharedCutoff_edge (a := 11 / 16) (by norm_num))
    X.isSharedCutoff_self (X.edge_mul_neckLeft (by norm_num) (by norm_num))
    (fun _ => X.symm_left_of_ne_zero) f

theorem leftJets_glue [T2Space L] [T2Space M] (hF' : F'.IsIdentification F X.left) (J : F'.jets) :
    X.leftJets hF' (X.isSharedCutoff.symm.cutJets hF'.symm J) =
      X.isSharedCutoff_self.cutJets F'.isIdentification_refl J :=
  X.isSharedCutoff.symm.cutJets_cutJets_eq (X.isSharedCutoff_edge (a := 13 / 16) (by norm_num))
    X.isSharedCutoff_self hF'.symm hF' F'.isIdentification_refl
    (X.edge_mul_neckLeft (by norm_num) (by norm_num)) (fun _ => X.symm_left_of_ne_zero) J

omit [BoundarylessManifold I' L] [SigmaCompactSpace L] [NormedSpace ℝ Λ] in
private theorem norm_glue_le [T2Space M] (hF' : F'.IsIdentification F X.left)
    (hr : 8 * neckSlope ≤ r) (l : Λ) (J : F'.jets) :
    ‖(l, X.isSharedCutoff.symm.cutJets hF'.symm J)‖ ≤ 2 * ‖(l, J)‖ := by
  have h1 : neckSlope / r ≤ 1 := (div_le_one X.pos).2 (by linarith [neckSlope_nonneg])
  have h2 := X.isSharedCutoff.symm.norm_cutJets_le hF'.symm J
  have h3 := mul_le_mul_of_nonneg_right h1 (norm_nonneg J)
  have h4 := norm_fst_le (l, J)
  have h5 := norm_snd_le (l, J)
  have h6 := norm_nonneg J
  exact (Prod.norm_def _).trans_le (max_le (by dsimp only at h4 ⊢; linarith [norm_nonneg (l, J)])
    (by dsimp only at h5 ⊢; linarith))

section Left

variable [T2Space L] [T2Space M] {X} {hF' : F'.IsIdentification F X.left} {π' : Λ →L[ℝ] Λ'}
  {ϖ' : Φ →L[ℝ] Φ'} {D : Λ × F.jets →L[ℝ] Lp W 2 T.volume × Φ}
  {D' : Λ' × F'.jets →L[ℝ] Lp W 2 T'.volume × Φ'}

/-- The operators commute with glueing, seen on the left half. -/
private theorem norm_leftLp_sub_le (h : X.IsHalf hF' π' ϖ' D D' ε) (hD' : X.IsCuttable D' ε)
    (hr : 8 * neckSlope ≤ r) (hε : 0 ≤ ε) (hπ : ∀ l, ‖π' l‖ ≤ ‖l‖) (l : Λ) (J : F'.jets) :
    ‖X.leftLp W ((D (l, X.isSharedCutoff.symm.cutJets hF'.symm J)).1 -
      X.isSharedCutoff.symm.cutLp W (D' (π' l, J)).1)‖ ≤ 4 * ε * ‖(l, J)‖ := by
  let c := X.isSharedCutoff_self.cutLp W
  have h1 := (h.fst_le (l, X.isSharedCutoff.symm.cutJets hF'.symm J)).trans
    (mul_le_mul_of_nonneg_left (X.norm_glue_le hF' hr l J) hε)
  dsimp only at h1
  rw [X.leftJets_glue hF'] at h1
  have h2 := hD'.norm_neckLeft_le J
  have h3 := (hD'.norm_cutLp_sub_le (π' l)).trans (mul_le_mul_of_nonneg_left (hπ l) hε)
  have h4 (K : F'.jets) : (D' (π' l, K)).1 = (D' (π' l, 0)).1 + (D' (0, K)).1 := by
    rw [← Prod.fst_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h5 : c (D' (π' l, J)).1 = c (D' (π' l, 0)).1 + c (D' (0, J)).1 :=
    (congrArg c (h4 J)).trans (map_add c _ _)
  generalize X.isSharedCutoff_self.cutJets F'.isIdentification_refl J = K at h1 h2
  have h6 : ‖(D' (π' l, K)).1 - c (D' (π' l, J)).1‖ ≤ ε * ‖l‖ + ε * ‖J‖ := by
    rw [h4, h5, show (D' (π' l, 0)).1 + (D' (0, K)).1 - (c (D' (π' l, 0)).1 + c (D' (0, J)).1) =
      ((D' (0, K)).1 - c (D' (0, J)).1) - (c (D' (π' l, 0)).1 - (D' (π' l, 0)).1) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add h2 h3).trans_eq (add_comm _ _))
  have h7 := ((X.isSharedCutoff_edge_self (11 / 16)).norm_cutLp_le
    ((D' (π' l, K)).1 - c (D' (π' l, J)).1)).trans h6
  change ‖X.trimLp W ((D' (π' l, K)).1 - c (D' (π' l, J)).1)‖ ≤ _ at h7
  rw [map_sub, X.trimLp_cutLp] at h7
  rw [map_sub, X.leftLp_glue]
  have h8 := mul_le_mul_of_nonneg_left (norm_fst_le (l, J)) hε
  have h9 := mul_le_mul_of_nonneg_left (norm_snd_le (l, J)) hε
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h7).trans (by linarith))

/-- The conditions on the left half commute with glueing. -/
theorem IsHalf.norm_snd_glue_sub_le (h : X.IsHalf hF' π' ϖ' D D' ε) (hD' : X.IsCuttable D' ε)
    (hr : 8 * neckSlope ≤ r) (hε : 0 ≤ ε) (l : Λ) (J : F'.jets) :
    ‖ϖ' (D (l, X.isSharedCutoff.symm.cutJets hF'.symm J)).2 - (D' (π' l, J)).2‖ ≤
      5 * ε * ‖(l, J)‖ := by
  have hs : neckSlope / r ≤ 1 := (div_le_one X.pos).2 (by linarith [neckSlope_nonneg])
  have h1 := (h.snd_le (l, X.isSharedCutoff.symm.cutJets hF'.symm J)).trans
    (mul_le_mul_of_nonneg_left (X.norm_glue_le hF' hr l J) hε)
  dsimp only at h1
  rw [X.leftJets_glue hF'] at h1
  have h3 := hD'.norm_snd_le _ (X.isSharedCutoff_self.cutJets_sub_mem
    (K := {x | s x < r / 2}) (fun x hx => X.eventuallyEq_one hx) J)
  have h4 := X.isSharedCutoff_self.norm_cutJets_le F'.isIdentification_refl J
  generalize X.isSharedCutoff_self.cutJets F'.isIdentification_refl J = K at h1 h3 h4
  have h5 : (D' (0, K - J)).2 = (D' (π' l, K)).2 - (D' (π' l, J)).2 := by
    rw [← Prod.snd_sub, ← map_sub, Prod.mk_sub_mk, sub_self]
  have h6 : ‖K - J‖ ≤ 3 * ‖(l, J)‖ := by
    have h7 := mul_le_mul_of_nonneg_right hs (norm_nonneg J)
    have h8 := norm_snd_le (l, J)
    dsimp only at h8
    linarith [norm_sub_le K J]
  rw [h5] at h3
  have h9 := mul_le_mul_of_nonneg_left h6 hε
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h3).trans (by linarith))

end Left

variable [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R]

/-- The size of a function is seen on both halves. -/
theorem norm_le_add (f : Lp W 2 T.volume) : ‖f‖ ≤ ‖X.leftLp W f‖ +
    ‖(X.swap.isSharedCutoff_edge (a := -(11 / 16)) (by norm_num)).cutLp W f‖ := by
  have h1 := (X.isSharedCutoff_edge (a := 11 / 16) (by norm_num)).cutLp_symm_cutLp_add
    (X.swap.isSharedCutoff_edge (a := -(11 / 16)) (by norm_num)) (fun y => by
      rw [swap_time, neg_div]
      exact edge_sq_add _ _) f
  nth_rw 1 [← h1]
  exact (norm_add_le _ _).trans (add_le_add (IsSharedCutoff.norm_cutLp_le _ _)
    (IsSharedCutoff.norm_cutLp_le _ _))

omit [BoundarylessManifold I' L] [SigmaCompactSpace L] in
/-- Glued functions vanish on the other side. -/
theorem edge_glue (f : Lp W 2 T'.volume) :
    (X.swap.isSharedCutoff_edge (a := -(11 / 16)) (by norm_num)).cutLp W
      (X.isSharedCutoff.symm.cutLp W f) = 0 :=
  X.isSharedCutoff.symm.cutLp_cutLp_eq_zero
    (X.swap.isSharedCutoff_edge (a := -(11 / 16)) (by norm_num)) X.edge_mul_neckLeft_eq_zero f

omit [BoundarylessManifold I' L] [SigmaCompactSpace L] in
/-- Glued sections vanish on the other side. -/
theorem edge_leftJets_glue [T2Space M] [T2Space R] (hF' : F'.IsIdentification F X.left)
    (hF'' : F''.IsIdentification F X.right) (J : F'.jets) :
    (X.swap.isSharedCutoff_edge_self (-(11 / 16))).cutJets F''.isIdentification_refl
      (X.swap.leftJets hF'' (X.isSharedCutoff.symm.cutJets hF'.symm J)) = 0 :=
  ((X.swap.isSharedCutoff_edge (a := 13 / 16) (by norm_num)).cutJets_cutJets_eq
    (X.swap.isSharedCutoff_edge_self _) (X.swap.isSharedCutoff_edge (a := -(11 / 16)) (by norm_num))
    hF'' F''.isIdentification_refl hF'' (fun _ => edge_mul_edge (by norm_num) _) (fun _ _ => rfl)
    _).trans (X.isSharedCutoff.symm.cutJets_cutJets_eq_zero
      (X.swap.isSharedCutoff_edge (by norm_num)) hF'.symm hF'' X.edge_mul_neckLeft_eq_zero J)

variable [T2Space M] [T2Space R] {X} {hF' : F'.IsIdentification F X.left}
  {hF'' : F''.IsIdentification F X.right} {π' : Λ →L[ℝ] Λ'} {π'' : Λ →L[ℝ] Λ''} {ϖ'' : Φ →L[ℝ] Φ''}
  {D : Λ × F.jets →L[ℝ] Lp W 2 T.volume × Φ}
  {D'' : Λ'' × F''.jets →L[ℝ] Lp W 2 T''.volume × Φ''}

omit [BoundarylessManifold I' L] [SigmaCompactSpace L] in
/-- The operators commute with glueing, seen on the right half. -/
private theorem norm_edge_sub_le (h : X.swap.IsHalf hF'' π'' ϖ'' D D'' ε)
    (hD'' : X.swap.IsCuttable D'' ε) (hr : 8 * neckSlope ≤ r) (hε : 0 ≤ ε) {l : Λ} (hl : π'' l = 0)
    (J : F'.jets) (b : Lp W 2 T'.volume) :
    ‖(X.swap.isSharedCutoff_edge (a := -(11 / 16)) (by norm_num)).cutLp W
      ((D (l, X.isSharedCutoff.symm.cutJets hF'.symm J)).1 - X.isSharedCutoff.symm.cutLp W b)‖ ≤
        6 * ε * ‖(l, J)‖ := by
  let c := (X.swap.isSharedCutoff_edge_self (-(11 / 16))).cutLp W
  have h0 := X.norm_glue_le hF' hr l J
  have h1 := (h.fst_le (l, X.isSharedCutoff.symm.cutJets hF'.symm J)).trans
    (mul_le_mul_of_nonneg_left h0 hε)
  dsimp only at h1
  rw [hl] at h1
  have h2 := hD''.norm_edge_le
    (X.swap.leftJets hF'' (X.isSharedCutoff.symm.cutJets hF'.symm J))
  rw [X.edge_leftJets_glue hF' hF''] at h2
  have h3 := (X.swap.norm_leftJets_le hF'' hr _).trans (mul_le_mul_of_nonneg_left
    ((norm_snd_le (l, X.isSharedCutoff.symm.cutJets hF'.symm J)).trans h0) zero_le_two)
  generalize X.swap.leftJets hF'' (X.isSharedCutoff.symm.cutJets hF'.symm J) = K at h1 h2 h3
  rw [map_sub, X.edge_glue, sub_zero, ← X.swap.edge_leftLp]
  have h4 := ((X.swap.isSharedCutoff_edge_self (-(11 / 16))).norm_cutLp_le _).trans h1
  rw [map_sub, X.swap.edge_trimLp] at h4
  have h5 : (D'' ((0 : Λ''), (0 : F''.jets))).1 = 0 := congrArg Prod.fst (map_zero D'')
  rw [h5, zero_sub, norm_neg] at h2
  have h6 := mul_le_mul_of_nonneg_left h3 hε
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h4 h2).trans (by linarith))

/-- **The operators commute with glueing.** -/
theorem IsHalf.norm_fst_glue_sub_le [T2Space L] {ϖ' : Φ →L[ℝ] Φ'}
    {D' : Λ' × F'.jets →L[ℝ] Lp W 2 T'.volume × Φ'} (h : X.IsHalf hF' π' ϖ' D D' ε)
    (h'' : X.swap.IsHalf hF'' π'' ϖ'' D D'' ε) (hD' : X.IsCuttable D' ε)
    (hD'' : X.swap.IsCuttable D'' ε) (hr : 8 * neckSlope ≤ r) (hε : 0 ≤ ε)
    (hπ : ∀ l, ‖π' l‖ ≤ ‖l‖) {l : Λ} (hl : π'' l = 0) (J : F'.jets) :
    ‖(D (l, X.isSharedCutoff.symm.cutJets hF'.symm J)).1 -
      X.isSharedCutoff.symm.cutLp W (D' (π' l, J)).1‖ ≤ 10 * ε * ‖(l, J)‖ :=
  (X.norm_le_add _).trans ((add_le_add (norm_leftLp_sub_le h hD' hr hε hπ l J)
    (norm_edge_sub_le (hF' := hF') h'' hD'' hr hε hl J _)).trans_eq (by ring))

omit [BoundarylessManifold I' L] [SigmaCompactSpace L] in
/-- The conditions on the right half do not see what is glued on the left. -/
theorem IsHalf.norm_snd_glue_le (h : X.swap.IsHalf hF'' π'' ϖ'' D D'' ε)
    (hD'' : X.swap.IsCuttable D'' ε) (hr : 8 * neckSlope ≤ r) (hε : 0 ≤ ε) {l : Λ} (hl : π'' l = 0)
    (J : F'.jets) :
    ‖ϖ'' (D (l, X.isSharedCutoff.symm.cutJets hF'.symm J)).2‖ ≤ 6 * ε * ‖(l, J)‖ := by
  have h0 := X.norm_glue_le hF' hr l J
  have h1 := (h.snd_le (l, X.isSharedCutoff.symm.cutJets hF'.symm J)).trans
    (mul_le_mul_of_nonneg_left h0 hε)
  dsimp only at h1
  rw [hl] at h1
  have h3 := (X.swap.norm_leftJets_le hF'' hr _).trans (mul_le_mul_of_nonneg_left
    ((norm_snd_le (l, X.isSharedCutoff.symm.cutJets hF'.symm J)).trans h0) zero_le_two)
  have h4 : X.swap.leftJets hF'' (X.isSharedCutoff.symm.cutJets hF'.symm J) ∈
      F''.supportedJets {x | s' x < r / 2}ᶜ := by
    have h5 : (X.right ⁻¹' tsupport fun y => neckLeft (X.time y / r)) ⊆ {x | s' x < r / 2}ᶜ := by
      intro x hx (hx' : s' x < r / 2)
      have h6 : X.time (X.right x) ≤ r / 2 := by
        refine closure_minimal (t := {y | X.time y ≤ r / 2}) (fun y hy => ?_)
          (isClosed_le X.isNeckTime.contMDiff.continuous continuous_const) hx
        by_contra h7
        have h8 : r / 2 < X.time y := not_le.1 h7
        exact hy (neckLeft_eq_zero ((le_div_iff₀ X.pos).2 (by linarith)))
      linarith [X.isNeckHalf_right.apply_eq x (by linarith [X.pos])]
    exact MetricBundle.supportedJets_mono h5
      ((X.swap.isSharedCutoff_edge (a := 13 / 16) (by norm_num)).cutJets_mem_preimage hF''
        (X.isSharedCutoff.symm.cutJets_mem_tsupport hF'.symm J))
  have h5 := (hD''.norm_snd_le _ h4).trans (mul_le_mul_of_nonneg_left h3 hε)
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h1 h5).trans (by linarith))

end Glue

end LongNeck

end FurtherProofs.InstantonKnot
