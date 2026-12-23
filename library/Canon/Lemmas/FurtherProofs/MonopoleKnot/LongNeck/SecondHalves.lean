/-
Operators of first order on sections of class `L²_2` over long necks and over their halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Edge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SecondPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Injective
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Beside

/-!
# Operators on sections of class `L²_2` and long necks

An operator from the sections of class `L²_2` over a manifold with a long neck to the sections of
class `L²_1`, with parameters and conditions, almost splits into two operators on the halves if it
is close to them there and if they almost commute with a cut-off in the neck.  The operators are
compared at two places of the neck.

## Main definitions

* `FurtherProofs.InstantonKnot.LongNeck.cutSections`,
  `FurtherProofs.InstantonKnot.LongNeck.cutValues`: cutting off at a place of the neck.
* `FurtherProofs.InstantonKnot.LongNeck.IsNearAt`: an operator over the manifold is close to an
  operator over the left half.
* `FurtherProofs.InstantonKnot.LongNeck.CommutesWithCut`: an operator over the left half almost
  commutes with the cut-off in the middle of the neck.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.isSplit_secondPieces`: the operator splits.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_zero)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Abstract

variable {A B A' B' B'' A'' : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup A'] [NormedSpace ℝ A']
  [NormedAddCommGroup B'] [NormedSpace ℝ B'] [NormedAddCommGroup A''] [NormedSpace ℝ A'']
  [NormedAddCommGroup B''] [NormedSpace ℝ B''] {T : A →L[ℝ] B} {T' : A' →L[ℝ] B'}
  {T'' : A'' →L[ℝ] B''} {ρ : A →L[ℝ] A'} {k : B →L[ℝ] B'} {K m : B' →L[ℝ] B'} {x : A' →L[ℝ] A'}
  {c ε : ℝ}

/-- Operators on a space and on one piece commute with cutting off if they are close there. -/
private theorem norm_cut_sub_le {p : A → A'} {q : B → B'} (hp : ∀ u, x (ρ u) = p u)
    (hq : ∀ y, m (k y) = q y) (hK : ∀ w, m (K w) = m w) (hm : ∀ w, ‖m w‖ ≤ c * ‖w‖)
    (hρ : ∀ u, ‖ρ u‖ ≤ c * ‖u‖) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (h : ∀ u, ‖k (T u) - K (T' (ρ u))‖ ≤ ε * ‖u‖) (h' : ∀ v, ‖m (T' v) - T' (x v)‖ ≤ ε * ‖v‖)
    (u : A) : ‖T' (p u) - q (T u)‖ ≤ 2 * c * ε * ‖u‖ := by
  rw [← hp, ← hq]
  have h1 : T' (x (ρ u)) - m (k (T u)) =
      -(m (T' (ρ u)) - T' (x (ρ u))) - m (k (T u) - K (T' (ρ u))) := by
    rw [map_sub m, hK]
    abel
  have h2 := (h' (ρ u)).trans (mul_le_mul_of_nonneg_left (hρ u) hε)
  have h3 := (hm (k (T u) - K (T' (ρ u)))).trans (mul_le_mul_of_nonneg_left (h u) hc)
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  linarith

/-- They commute with glueing if they are also close on the other piece. -/
private theorem norm_glue_sub_le {g : A' →L[ℝ] A} {gF : B' →L[ℝ] B} {ρ' : A →L[ℝ] A''}
    {k' : B →L[ℝ] B''} {K' : B'' →L[ℝ] B''} (h1 : ∀ v, ρ (g v) = x v) (h2 : ∀ w, k (gF w) = m w)
    (h3 : ∀ w, K (m w) = m w) (h4 : ∀ v, ρ' (g v) = 0) (h5 : ∀ w, k' (gF w) = 0)
    (hB : ∀ y, ‖y‖ ≤ c * (‖k y‖ + ‖k' y‖)) (hK : ∀ w, ‖K w‖ ≤ c * ‖w‖) (hg : ∀ v, ‖g v‖ ≤ c * ‖v‖)
    (hc : 0 ≤ c) (hε : 0 ≤ ε) (h : ∀ u, ‖k (T u) - K (T' (ρ u))‖ ≤ ε * ‖u‖)
    (h'' : ∀ u, ‖k' (T u) - K' (T'' (ρ' u))‖ ≤ ε * ‖u‖)
    (h' : ∀ v, ‖m (T' v) - T' (x v)‖ ≤ ε * ‖v‖) (v : A') :
    ‖T (g v) - gF (T' v)‖ ≤ 3 * c ^ 2 * ε * ‖v‖ := by
  have hg' := mul_le_mul_of_nonneg_left (hg v) hε
  have h6 : k (T (g v) - gF (T' v)) = (k (T (g v)) - K (T' (ρ (g v)))) -
      K (m (T' v) - T' (x v)) := by
    rw [map_sub k, h2, map_sub K, h3, h1]
    abel
  have h7 : ‖k (T (g v) - gF (T' v))‖ ≤ 2 * c * ε * ‖v‖ := by
    rw [h6]
    have h8 := (hK (m (T' v) - T' (x v))).trans (mul_le_mul_of_nonneg_left (h' v) hc)
    exact (norm_sub_le _ _).trans (by linarith [h (g v)])
  have h8 : ‖k' (T (g v) - gF (T' v))‖ ≤ c * ε * ‖v‖ := by
    have h9 := h'' (g v)
    rw [h4, map_zero, map_zero, sub_zero] at h9
    rw [map_sub k', h5, sub_zero]
    linarith
  exact (hB _).trans ((mul_le_mul_of_nonneg_left (add_le_add h7 h8) hc).trans_eq (by ring))

end Abstract

section Assembly

variable {A B A₁ A₂ B₁ B₂ U₁ U₂ W₁ W₂ : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
  [NormedAddCommGroup A₂] [NormedSpace ℝ A₂] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [NormedAddCommGroup U₁] [NormedSpace ℝ U₁]
  [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] {ε : ℝ}

/-- An operator with parameters and conditions splits if it does so on both sides. -/
private theorem isSplit_extend (P : Pieces A B (A₁ × A₂) (B₁ × B₂))
    {D : (U₁ × U₂) × A →L[ℝ] B × (W₁ × W₂)} {D₁ : U₁ × A₁ →L[ℝ] B₁ × W₁}
    {D₂ : U₂ × A₂ →L[ℝ] B₂ × W₂} {g₁ : A₁ → A} {g₂ : A₂ → A} {f₁ : B₁ → B} {f₂ : B₂ → B}
    (hg : ∀ v, P.glue v = g₁ v.1 + g₂ v.2) (hf : ∀ w, P.glueF w = f₁ w.1 + f₂ w.2) (hε : 0 ≤ ε)
    (h₁ : ∀ u, ‖D₁ (u.1.1, (P.cut u.2).1) - ((P.cutF (D u).1).1, (D u).2.1)‖ ≤ ε * ‖u‖)
    (h₂ : ∀ u, ‖D₂ (u.1.2, (P.cut u.2).2) - ((P.cutF (D u).1).2, (D u).2.2)‖ ≤ ε * ‖u‖)
    (h₃ : ∀ v, ‖D ((v.1, 0), g₁ v.2) - (f₁ (D₁ v).1, ((D₁ v).2, 0))‖ ≤ ε * ‖v‖)
    (h₄ : ∀ v, ‖D ((0, v.1), g₂ v.2) - (f₂ (D₂ v).1, (0, (D₂ v).2))‖ ≤ ε * ‖v‖) :
    (P.extend (U₁ × U₂) (W₁ × W₂)).IsSplit
      (D ∘L (ContinuousLinearEquiv.prodComm ℝ A (U₁ × U₂) : _ →L[ℝ] _))
      (beside (D₁ ∘L (ContinuousLinearEquiv.prodComm ℝ A₁ U₁ : _ →L[ℝ] _))
        (D₂ ∘L (ContinuousLinearEquiv.prodComm ℝ A₂ U₂ : _ →L[ℝ] _))) (2 * ε) where
  comm_cut u := by
    have hu : ε * ‖(u.2, u.1)‖ ≤ 2 * ε * ‖u‖ := by
      rw [show ‖(u.2, u.1)‖ = ‖u‖ from max_comm _ _]
      nlinarith [norm_nonneg u]
    have h5 := norm_prod_le_iff.1 ((h₁ (u.2, u.1)).trans hu)
    have h6 := norm_prod_le_iff.1 ((h₂ (u.2, u.1)).trans hu)
    rw [beside_apply]
    exact norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨h5.1, h6.1⟩, norm_prod_le_iff.2 ⟨h5.2, h6.2⟩⟩
  comm_glue v := by
    obtain ⟨⟨J, K⟩, l, m⟩ := v
    have h5 : D ((l, m), P.glue (J, K)) - (P.glueF ((D₁ (l, J)).1, (D₂ (m, K)).1),
        ((D₁ (l, J)).2, (D₂ (m, K)).2)) = (D ((l, 0), g₁ J) - (f₁ (D₁ (l, J)).1,
          ((D₁ (l, J)).2, 0))) + (D ((0, m), g₂ K) - (f₂ (D₂ (m, K)).1, (0, (D₂ (m, K)).2))) := by
      have h6 : ((l, m), P.glue (J, K)) = ((l, (0 : U₂)), g₁ J) + (((0 : U₁), m), g₂ K) :=
        Prod.ext (Prod.ext (add_zero _).symm (zero_add _).symm) (hg _)
      have h7 : (P.glueF ((D₁ (l, J)).1, (D₂ (m, K)).1), ((D₁ (l, J)).2, (D₂ (m, K)).2)) =
          (f₁ (D₁ (l, J)).1, ((D₁ (l, J)).2, (0 : W₂))) +
            (f₂ (D₂ (m, K)).1, ((0 : W₁), (D₂ (m, K)).2)) :=
        Prod.ext (hf _) (Prod.ext (add_zero _).symm (zero_add _).symm)
      rw [h6, map_add, h7, add_sub_add_comm]
    have h6 : ‖(l, J)‖ ≤ ‖((J, K), (l, m))‖ := norm_prod_le_iff.2
      ⟨(norm_fst_le (l, m)).trans (norm_snd_le ((J, K), (l, m))),
        (norm_fst_le (J, K)).trans (norm_fst_le ((J, K), (l, m)))⟩
    have h7 : ‖(m, K)‖ ≤ ‖((J, K), (l, m))‖ := norm_prod_le_iff.2
      ⟨(norm_snd_le (l, m)).trans (norm_snd_le ((J, K), (l, m))),
        (norm_snd_le (J, K)).trans (norm_fst_le ((J, K), (l, m)))⟩
    rw [beside_apply]
    exact (congrArg norm h5).trans_le ((norm_add_le_of_le ((h₃ (l, J)).trans
      (mul_le_mul_of_nonneg_left h6 hε)) ((h₄ (m, K)).trans
        (mul_le_mul_of_nonneg_left h7 hε))).trans_eq (by ring))

end Assembly

theorem abs_deriv_deriv_edge_le (a t : ℝ) : |deriv (deriv (edge a)) t| ≤ 64 * neckBend := by
  have h1 : deriv (edge a) = fun t => 8 * deriv neckLeft (8 * (t - a)) := funext fun t => by
    have h2 : HasDerivAt (edge a) (deriv neckLeft (8 * (t - a)) * (8 * 1)) t :=
      ((PropertyP.contDiff_neckLeft.differentiable (by simp)).differentiableAt.hasDerivAt).comp t
        (((hasDerivAt_id t).sub_const a).const_mul 8)
    rw [h2.deriv, mul_one, mul_comm]
  have h2 : HasDerivAt (fun t => 8 * deriv neckLeft (8 * (t - a)))
      (8 * (deriv (deriv neckLeft) (8 * (t - a)) * (8 * 1))) t :=
    ((((PropertyP.contDiff_neckLeft.iterate_deriv 1).differentiable (by simp)).differentiableAt
      |>.hasDerivAt.comp t (((hasDerivAt_id t).sub_const a).const_mul 8)).const_mul 8)
  rw [h1, h2.deriv, mul_one, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  linarith [abs_deriv_deriv_neckLeft_le (8 * (t - a))]

open MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n}
  {T'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ} {r a c ε : ℝ}

/-- The second derivative of the cut-off at a place of the neck. -/
theorem LongNeck.hasHessianBound_edge (X : LongNeck T' s T'' s' T r)
    (hc : T.HasHessianBound X.time c) (a : ℝ) :
    T.HasHessianBound (fun y => edge a (X.time y / r))
      (64 * neckBend / r ^ 2 + 8 * neckSlope * c / r) := by
  simpa only [add_zero] using hc.comp_div X.isNeckTime (contDiff_edge a) (abs_deriv_edge_le a)
    (abs_deriv_deriv_edge_le a) X.pos 0

variable [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E''] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L]
  [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {G : MetricBundle T W} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}
  {G' : MetricBundle T' W} {G'' : MetricBundle T'' W}

section Twice

variable {j : OpenPartialHomeomorph L M} {j₂ : OpenPartialHomeomorph R L}
  {j₃ : OpenPartialHomeomorph R M} {δ δ₂ δ₃ c₂ c₃ : ℝ} {χ : L → ℝ} {χ' : M → ℝ} {χ₂ : R → ℝ}
  {χ₂' : L → ℝ} {χ₃ : R → ℝ} {χ₃' : M → ℝ}

/-- **Cutting off sections of class `L²_2` twice.** -/
theorem MetricFrame.IsSharedCutoff.cutSecondJets_cutSecondJets_eq (h : T'.IsSharedCutoff T j δ χ χ')
    (h₂ : T''.IsSharedCutoff T' j₂ δ₂ χ₂ χ₂') (h₃ : T''.IsSharedCutoff T j₃ δ₃ χ₃ χ₃')
    (hc : T.HasHessianBound χ' c) (hc₂ : T'.HasHessianBound χ₂' c₂)
    (hc₃ : T.HasHessianBound χ₃' c₃) (hF : F'.IsIdentification F j)
    (hF₂ : F''.IsIdentification F' j₂) (hF₃ : F''.IsIdentification F j₃)
    (hχ : ∀ x, χ₂ x * χ (j₂ x) = χ₃ x) (hj : ∀ x, χ₃ x ≠ 0 → j (j₂ x) = j₃ x) (J : F.secondJets) :
    h₂.cutSecondJets hc₂ hF₂ (h.cutSecondJets hc hF J) = h₃.cutSecondJets hc₃ hF₃ J :=
  F''.injective_toJet <| by
    rw [toJet_cutSecondJets, toJet_cutSecondJets, toJet_cutSecondJets,
      h.cutJets_cutJets_eq h₂ h₃ hF hF₂ hF₃ hχ hj]

/-- Nothing is left if the product of the cut-offs vanishes. -/
theorem MetricFrame.IsSharedCutoff.cutSecondJets_cutSecondJets_eq_zero
    (h : T'.IsSharedCutoff T j δ χ χ') (h₂ : T''.IsSharedCutoff T' j₂ δ₂ χ₂ χ₂')
    (hc : T.HasHessianBound χ' c) (hc₂ : T'.HasHessianBound χ₂' c₂) (hF : F'.IsIdentification F j)
    (hF₂ : F''.IsIdentification F' j₂) (hχ : ∀ x, χ₂ x * χ (j₂ x) = 0) (J : F.secondJets) :
    h₂.cutSecondJets hc₂ hF₂ (h.cutSecondJets hc hF J) = 0 :=
  F''.injective_toJet <| by
    rw [toJet_cutSecondJets, toJet_cutSecondJets, h.cutJets_cutJets_eq_zero h₂ hF hF₂ hχ, map_zero]

end Twice

variable {Λ Λ' Λ'' Φ Φ' Φ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']

namespace LongNeck

variable (X : LongNeck T' s T'' s' T r) (hc : T.HasHessianBound X.time c)
  (hF' : F'.IsIdentification F X.left) (hG' : G'.IsIdentification G X.left)

/-- Sections of class `L²_2` and parameters on the left half, cut off at the place `a`. -/
def cutSections (π : Λ →L[ℝ] Λ') (ha : a < 15 / 16) : Λ × F.secondJets →L[ℝ] Λ' × F'.secondJets :=
  π.prodMap ((X.isSharedCutoff_edge ha).cutSecondJets (X.hasHessianBound_edge hc a) hF')

/-- Sections of class `L²_1` and conditions on the left half, cut off at the place `a`. -/
def cutValues (ϖ : Φ →L[ℝ] Φ') (ha : a < 15 / 16) : G.jets × Φ →L[ℝ] G'.jets × Φ' :=
  ((X.isSharedCutoff_edge ha).cutJets hG').prodMap ϖ

variable (G' Φ') in
/-- Sections over the left half, cut off at the place `a`, and conditions. -/
def trimValues (a : ℝ) : G'.jets × Φ' →L[ℝ] G'.jets × Φ' :=
  ((X.isSharedCutoff_edge_self a).cutJets G'.isIdentification_refl).prodMap (.id ℝ Φ')

/-- At the place `a` of the left half the operator `D` is the operator `D'`, up to `ε`. -/
def IsNearAt (π : Λ →L[ℝ] Λ') (ϖ : Φ →L[ℝ] Φ') (D : Λ × F.secondJets →L[ℝ] G.jets × Φ)
    (D' : Λ' × F'.secondJets →L[ℝ] G'.jets × Φ') (ha : a + 1 / 8 < 15 / 16) (ε : ℝ) : Prop :=
  ∀ u, ‖X.cutValues hG' ϖ (a := a) (by linarith) (D u) -
    X.trimValues G' Φ' a (D' (X.cutSections hc hF' π ha u))‖ ≤ ε * ‖u‖

variable (G' Φ') in
/-- Sections over the left half, cut off in the middle of the neck, and conditions. -/
def halveValues : G'.jets × Φ' →L[ℝ] G'.jets × Φ' :=
  (X.isSharedCutoff_self.cutJets G'.isIdentification_refl).prodMap (.id ℝ Φ')

variable (F' Λ') in
/-- Sections of class `L²_2` over the left half, cut off in the middle of the neck, and
parameters. -/
def halveSections : Λ' × F'.secondJets →L[ℝ] Λ' × F'.secondJets :=
  (ContinuousLinearMap.id ℝ Λ').prodMap (X.isSharedCutoff_self.cutSecondJets
    (X.isSharedCutoff.hasHessianBound (X.hasHessianBound hc)) F'.isIdentification_refl)

/-- The operator `D'` almost commutes with the cut-off in the middle of the neck. -/
def CommutesWithCut (D' : Λ' × F'.secondJets →L[ℝ] G'.jets × Φ') (ε : ℝ) : Prop :=
  ∀ v, ‖X.halveValues G' Φ' (D' v) - D' (X.halveSections F' Λ' hc v)‖ ≤ ε * ‖v‖

variable {X hc hF' hG'} {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'} {D : Λ × F.secondJets →L[ℝ] G.jets × Φ}
  {D' : Λ' × F'.secondJets →L[ℝ] G'.jets × Φ'} {D'' : Λ'' × F''.secondJets →L[ℝ] G''.jets × Φ''}

section One

omit [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R]

theorem norm_cutSections_le (hr : 8 * neckSlope / r ≤ 1)
    (hr' : 64 * neckBend / r ^ 2 + 8 * neckSlope * c / r ≤ 1) (hπ : ∀ l, ‖π l‖ ≤ ‖l‖)
    (ha : a < 15 / 16) (u : Λ × F.secondJets) : ‖X.cutSections hc hF' π ha u‖ ≤ 8 * ‖u‖ := by
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · exact ((hπ _).trans (norm_fst_le u)).trans (by linarith [norm_nonneg u])
  · refine ((X.isSharedCutoff_edge ha).norm_cutSecondJets_le (X.hasHessianBound_edge hc a) hF'
      u.2).trans (mul_le_mul (by linarith) (norm_snd_le u) (norm_nonneg _) (by norm_num))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L] in
private theorem neckSlope_div_le (X : LongNeck T' s T'' s' T r) (hr : 8 * neckSlope / r ≤ 1) :
    neckSlope / r ≤ 1 := by
  refine le_trans ?_ hr
  have h1 := X.pos
  have h2 := neckSlope_nonneg
  gcongr
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
private theorem norm_halveValues_le (X : LongNeck T' s T'' s' T r) (hr : 8 * neckSlope / r ≤ 1)
    (w : G'.jets × Φ') : ‖X.halveValues G' Φ' w‖ ≤ 8 * ‖w‖ := by
  refine norm_prod_le_iff.2 ⟨?_, (norm_snd_le w).trans (by linarith [norm_nonneg w])⟩
  exact (X.isSharedCutoff_self.norm_cutJets_le G'.isIdentification_refl _).trans (mul_le_mul
    (by linarith [neckSlope_div_le X hr]) (norm_fst_le w) (norm_nonneg _) (by norm_num))

/-- The operators commute with cutting off. -/
private theorem norm_cut_le (hr : 8 * neckSlope / r ≤ 1)
    (hr' : 64 * neckBend / r ^ 2 + 8 * neckSlope * c / r ≤ 1)
    (ha : (11 / 16 : ℝ) + 1 / 8 < 15 / 16)
    (h : X.IsNearAt hc hF' hG' π ϖ D D' ha ε) (hD' : X.CommutesWithCut hc D' ε)
    (hπ : ∀ l, ‖π l‖ ≤ ‖l‖) (hε : 0 ≤ ε) (u : Λ × F.secondJets) :
    ‖D' (π u.1, X.isSharedCutoff.cutSecondJets (X.hasHessianBound hc) hF' u.2) -
      (X.isSharedCutoff.cutJets hG' (D u).1, ϖ (D u).2)‖ ≤ 16 * ε * ‖u‖ := by
  have h1 (u : Λ × F.secondJets) : X.halveSections F' Λ' hc (X.cutSections hc hF' π ha u) =
      (π u.1, X.isSharedCutoff.cutSecondJets (X.hasHessianBound hc) hF' u.2) :=
    Prod.ext rfl ((X.isSharedCutoff_edge ha).cutSecondJets_cutSecondJets_eq X.isSharedCutoff_self
      X.isSharedCutoff (X.hasHessianBound_edge hc _) (X.isSharedCutoff.hasHessianBound
        (X.hasHessianBound hc)) (X.hasHessianBound hc) hF' F'.isIdentification_refl hF'
      (fun _ => neckLeft_mul_edge (by norm_num) _) (fun _ _ => rfl) u.2)
  have h2 (y : G.jets × Φ) :
      X.halveValues G' Φ' (X.cutValues hG' ϖ (a := 11 / 16) (by norm_num) y) =
        (X.isSharedCutoff.cutJets hG' y.1, ϖ y.2) :=
    Prod.ext ((X.isSharedCutoff_edge (a := 11 / 16) (by norm_num)).cutJets_cutJets_eq
      X.isSharedCutoff_self X.isSharedCutoff hG' G'.isIdentification_refl hG'
      (fun _ => neckLeft_mul_edge (by norm_num) _) (fun _ _ => rfl) y.1) rfl
  have h3 (w : G'.jets × Φ') : X.halveValues G' Φ' (X.trimValues G' Φ' (11 / 16) w) =
      X.halveValues G' Φ' w :=
    Prod.ext ((X.isSharedCutoff_edge_self (11 / 16)).cutJets_cutJets_eq X.isSharedCutoff_self
      X.isSharedCutoff_self G'.isIdentification_refl G'.isIdentification_refl
      G'.isIdentification_refl (fun _ => neckLeft_mul_edge (by norm_num) _) (fun _ _ => rfl) w.1)
      rfl
  exact (norm_cut_sub_le h1 h2 h3 (norm_halveValues_le X hr) (norm_cutSections_le hr hr' hπ ha)
    (by norm_num) hε h hD' u).trans_eq (by ring)

end One

section Glue

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {hF'' : F''.IsIdentification F X.swap.left} {hG'' : G''.IsIdentification G X.swap.left}
  {π' : Λ →L[ℝ] Λ''} {ϖ' : Φ →L[ℝ] Φ''}

variable (X hG') in
/-- Sections of class `L²_1` over the left half and conditions, glued. -/
private def glueValues (i : Φ' →L[ℝ] Φ) : G'.jets × Φ' →L[ℝ] G.jets × Φ :=
  (X.isSharedCutoff.symm.cutJets hG'.symm).prodMap i

variable (X hc hF') in
/-- Sections of class `L²_2` over the left half and parameters, glued. -/
private def glueSections (i : Λ' →L[ℝ] Λ) : Λ' × F'.secondJets →L[ℝ] Λ × F.secondJets :=
  i.prodMap (X.isSharedCutoff.symm.cutSecondJets
    (X.isSharedCutoff.hasHessianBound (X.hasHessianBound hc)) hF'.symm)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E''] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E'] [BorelSpace E']
  [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L]
  [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] in
/-- The cut-off of the left half vanishes on the right of the neck. -/
private theorem edge_mul_neckLeft_eq_zero' (ha : a ≤ -(9 / 16)) (x : R) :
    edge a (s' x / r - 1) * neckLeft (X.time (X.right x) / r) = 0 := by
  by_cases hx : a + 1 / 16 ≤ s' x / r - 1
  · rw [edge_eq_zero hx, zero_mul]
  · have h1 : s' x / r < 1 / 2 := by linarith
    have h2 := X.isNeckHalf_right.apply_eq x (by linarith [(div_lt_iff₀ X.pos).1 h1, X.pos])
    have h3 : X.time (X.right x) / r = 1 - s' x / r := by
      rw [show X.time (X.right x) = r - s' x by linarith, sub_div, div_self X.pos.ne']
    rw [h3, neckLeft_eq_zero (by linarith), mul_zero]

/-- The size of values is seen on both halves. -/
theorem norm_le_cutValues (hr : 8 * neckSlope / r ≤ 1) (hn : ∀ y, ‖y‖ ≤ ‖ϖ y‖ + ‖ϖ' y‖)
    (y : G.jets × Φ) : ‖y‖ ≤ 8 * (‖X.cutValues hG' ϖ (a := 11 / 16) (by norm_num) y‖ +
      ‖X.swap.cutValues hG'' ϖ' (a := -(11 / 16)) (by norm_num) y‖) := by
  set p := X.cutValues hG' ϖ (a := 11 / 16) (by norm_num) y
  set q := X.swap.cutValues hG'' ϖ' (a := -(11 / 16)) (by norm_num) y
  have h1 := (X.isSharedCutoff_edge (a := 11 / 16) (by norm_num)).cutJets_symm_cutJets_add hG'
    (X.swap.isSharedCutoff_edge (a := -(11 / 16)) (by norm_num)) hG'' (fun y => by
      rw [swap_time, neg_div]
      exact edge_sq_add _ _) y.1
  have h2 := ((X.isSharedCutoff_edge (a := 11 / 16) (by norm_num)).symm.norm_cutJets_le hG'.symm
    p.1).trans (mul_le_mul (by linarith) (norm_fst_le p) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 8))
  have h3 := ((X.swap.isSharedCutoff_edge (a := -(11 / 16)) (by norm_num)).symm.norm_cutJets_le
    hG''.symm q.1).trans
      (mul_le_mul (by linarith) (norm_fst_le q) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 8))
  refine norm_prod_le_iff.2 ⟨?_, (hn _).trans ?_⟩
  · rw [← h1]
    exact (norm_add_le _ _).trans ((add_le_add h2 h3).trans_eq (mul_add _ _ _).symm)
  · linarith [show ‖ϖ y.2‖ ≤ ‖p‖ from norm_snd_le p, show ‖ϖ' y.2‖ ≤ ‖q‖ from norm_snd_le q,
      norm_nonneg p, norm_nonneg q]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E''] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
theorem norm_trimValues_le (X : LongNeck T' s T'' s' T r) (hr : 8 * neckSlope / r ≤ 1)
    (a : ℝ) (w : G'.jets × Φ') : ‖X.trimValues G' Φ' a w‖ ≤ 8 * ‖w‖ := by
  refine norm_prod_le_iff.2 ⟨?_, (norm_snd_le w).trans (by linarith [norm_nonneg w])⟩
  exact ((X.isSharedCutoff_edge_self a).norm_cutJets_le G'.isIdentification_refl _).trans
    (mul_le_mul (by linarith) (norm_fst_le w) (norm_nonneg _) (by norm_num))

omit [FiniteDimensional ℝ E''] [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L]
  [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R] in
private theorem norm_glueSections_le (hr : 8 * neckSlope / r ≤ 1)
    (hr' : 64 * neckBend / r ^ 2 + 8 * neckSlope * c / r ≤ 1) {i : Λ' →L[ℝ] Λ}
    (hi : ∀ l, ‖i l‖ ≤ ‖l‖) (v : Λ' × F'.secondJets) :
    ‖glueSections X hc hF' i v‖ ≤ 8 * ‖v‖ := by
  refine norm_prod_le_iff.2 ⟨((hi _).trans (norm_fst_le v)).trans (by linarith [norm_nonneg v]), ?_⟩
  refine (X.isSharedCutoff.symm.norm_cutSecondJets_le (X.isSharedCutoff.hasHessianBound
    (X.hasHessianBound hc)) hF'.symm v.2).trans (mul_le_mul ?_ (norm_snd_le v) (norm_nonneg _)
      (by norm_num))
  have h1 : neckBend / r ^ 2 + neckSlope * c / r ≤ 1 := by
    refine le_trans ?_ hr'
    have h2 := X.pos
    have h3 := neckSlope_nonneg
    have h4 : 0 ≤ neckBend := Real.iSup_nonneg fun t => abs_nonneg _
    have h5 := hc.nonneg
    gcongr <;> linarith
  linarith [neckSlope_div_le X hr]

/-- The operators commute with glueing. -/
private theorem norm_glue_le (hr : 8 * neckSlope / r ≤ 1)
    (hr' : 64 * neckBend / r ^ 2 + 8 * neckSlope * c / r ≤ 1)
    (ha : (11 / 16 : ℝ) + 1 / 8 < 15 / 16) (ha' : -(11 / 16 : ℝ) + 1 / 8 < 15 / 16)
    (h : X.IsNearAt hc hF' hG' π ϖ D D' ha ε)
    (h' : X.swap.IsNearAt hc.neg hF'' hG'' π' ϖ' D D'' ha' ε) (hD' : X.CommutesWithCut hc D' ε)
    {i : Λ' →L[ℝ] Λ} {i' : Φ' →L[ℝ] Φ} (hi : ∀ l, ‖i l‖ ≤ ‖l‖) (hπ : ∀ l, π (i l) = l)
    (hπ' : ∀ l, π' (i l) = 0) (hϖ : ∀ l, ϖ (i' l) = l) (hϖ' : ∀ l, ϖ' (i' l) = 0)
    (hn : ∀ y, ‖y‖ ≤ ‖ϖ y‖ + ‖ϖ' y‖) (hε : 0 ≤ ε) (v : Λ' × F'.secondJets) :
    ‖D (glueSections X hc hF' i v) - glueValues X hG' i' (D' v)‖ ≤ 192 * ε * ‖v‖ := by
  have h1 (v : Λ' × F'.secondJets) : X.cutSections hc hF' π ha (glueSections X hc hF' i v) =
      X.halveSections F' Λ' hc v :=
    Prod.ext (hπ _) (X.isSharedCutoff.symm.cutSecondJets_cutSecondJets_eq (X.isSharedCutoff_edge ha)
      X.isSharedCutoff_self (X.isSharedCutoff.hasHessianBound (X.hasHessianBound hc))
      (X.hasHessianBound_edge hc _) (X.isSharedCutoff.hasHessianBound (X.hasHessianBound hc))
      hF'.symm hF' F'.isIdentification_refl (X.edge_mul_neckLeft (by norm_num) (by norm_num))
      (fun _ => X.symm_left_of_ne_zero) v.2)
  have h2 (w : G'.jets × Φ') : X.cutValues hG' ϖ (a := 11 / 16) (by norm_num)
      (glueValues X hG' i' w) = X.halveValues G' Φ' w :=
    Prod.ext (X.isSharedCutoff.symm.cutJets_cutJets_eq
      (X.isSharedCutoff_edge (a := 11 / 16) (by norm_num)) X.isSharedCutoff_self hG'.symm hG'
      G'.isIdentification_refl (X.edge_mul_neckLeft (by norm_num) (by norm_num))
      (fun _ => X.symm_left_of_ne_zero) w.1) (hϖ _)
  have h3 (w : G'.jets × Φ') : X.trimValues G' Φ' (11 / 16) (X.halveValues G' Φ' w) =
      X.halveValues G' Φ' w :=
    Prod.ext (X.isSharedCutoff_self.cutJets_cutJets_eq (X.isSharedCutoff_edge_self (11 / 16))
      X.isSharedCutoff_self G'.isIdentification_refl G'.isIdentification_refl
      G'.isIdentification_refl (fun _ => (mul_comm _ _).trans (neckLeft_mul_edge (by norm_num) _))
      (fun _ _ => rfl) w.1) rfl
  have h4 (v : Λ' × F'.secondJets) : X.swap.cutSections hc.neg hF'' π' ha'
      (glueSections X hc hF' i v) = 0 :=
    Prod.ext (hπ' _) (X.isSharedCutoff.symm.cutSecondJets_cutSecondJets_eq_zero
      (X.swap.isSharedCutoff_edge ha') (X.isSharedCutoff.hasHessianBound (X.hasHessianBound hc))
      (X.swap.hasHessianBound_edge hc.neg _) hF'.symm hF''
      (edge_mul_neckLeft_eq_zero' (X := X) (by norm_num)) v.2)
  have h5 (w : G'.jets × Φ') : X.swap.cutValues hG'' ϖ' (a := -(11 / 16)) (by norm_num)
      (glueValues X hG' i' w) = 0 :=
    Prod.ext (X.isSharedCutoff.symm.cutJets_cutJets_eq_zero
      (X.swap.isSharedCutoff_edge (a := -(11 / 16)) (by norm_num)) hG'.symm hG''
      (edge_mul_neckLeft_eq_zero' (X := X) (by norm_num)) w.1) (hϖ' _)
  exact (norm_glue_sub_le h1 h2 h3 h4 h5 (norm_le_cutValues hr hn) (norm_trimValues_le X hr _)
    (norm_glueSections_le hr hr' hi) (by norm_num) hε h h' hD' v).trans_eq (by ring)

end Glue

section Split

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {hF'' : F''.IsIdentification F X.swap.left} {hG'' : G''.IsIdentification G X.swap.left}
  {D : (Λ' × Λ'') × F.secondJets →L[ℝ] G.jets × (Φ' × Φ'')}

omit [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
private theorem IsNearAt.swap_swap (ha : a + 1 / 8 < 15 / 16)
    {D : Λ × F.secondJets →L[ℝ] G.jets × Φ} (h : X.IsNearAt hc hF' hG' π ϖ D D' ha ε) :
    X.swap.swap.IsNearAt hc.neg.neg hF' hG' π ϖ D D' ha ε := by
  have h1 : ∀ Y : LongNeck T' s T'' s' T r, Y = X → ∀ (h₁ : F'.IsIdentification F Y.left)
      (h₂ : G'.IsIdentification G Y.left) (h₃ : T.HasHessianBound Y.time c),
      Y.IsNearAt h₃ h₁ h₂ π ϖ D D' ha ε := by
    rintro _ rfl _ _ _
    exact h
  exact h1 _ X.swap_swap hF' hG' _

private theorem norm_le_norm_fst_add {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] (y : X × Y) : ‖y‖ ≤ ‖y.1‖ + ‖y.2‖ :=
  max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

section

variable (hr : 8 * neckSlope / r ≤ 1) (hr' : 64 * neckBend / r ^ 2 + 8 * neckSlope * c / r ≤ 1)
  (ha : (11 / 16 : ℝ) + 1 / 8 < 15 / 16) (ha' : -(11 / 16 : ℝ) + 1 / 8 < 15 / 16)
  (h₁ : X.IsNearAt hc hF' hG' (.fst ℝ Λ' Λ'') (.fst ℝ Φ' Φ'') D D' ha ε)
  (h₂ : X.IsNearAt hc hF' hG' (.fst ℝ Λ' Λ'') (.fst ℝ Φ' Φ'') D D' ha' ε)
  (h₃ : X.swap.IsNearAt hc.neg hF'' hG'' (.snd ℝ Λ' Λ'') (.snd ℝ Φ' Φ'') D D'' ha ε)
  (h₄ : X.swap.IsNearAt hc.neg hF'' hG'' (.snd ℝ Λ' Λ'') (.snd ℝ Φ' Φ'') D D'' ha' ε)
  (hD' : X.CommutesWithCut hc D' ε) (hD'' : X.swap.CommutesWithCut hc.neg D'' ε) (hε : 0 ≤ ε)

include hr hr' ha h₁ h₃ hD' hD'' hε in
private theorem norm_cut_sub_le_and (u : (Λ' × Λ'') × F.secondJets) :
    ‖D' (u.1.1, ((X.secondPieces hc hF' hF'' hG' hG'').cut u.2).1) -
      (((X.secondPieces hc hF' hF'' hG' hG'').cutF (D u).1).1, (D u).2.1)‖ ≤ 192 * ε * ‖u‖ ∧
    ‖D'' (u.1.2, ((X.secondPieces hc hF' hF'' hG' hG'').cut u.2).2) -
      (((X.secondPieces hc hF' hF'' hG' hG'').cutF (D u).1).2, (D u).2.2)‖ ≤ 192 * ε * ‖u‖ := by
  have h5 : 16 * ε * ‖u‖ ≤ 192 * ε * ‖u‖ := by gcongr; norm_num
  exact ⟨(norm_cut_le hr hr' ha h₁ hD' (fun l => norm_fst_le l) hε u).trans h5,
    (norm_cut_le (X := X.swap) hr hr' ha h₃ hD'' (fun l => norm_snd_le l) hε u).trans h5⟩

include hr hr' ha ha' h₁ h₄ hD' hε in
private theorem norm_glue_left_le (v : Λ' × F'.secondJets) :
    ‖D ((v.1, 0), X.isSharedCutoff.symm.cutSecondJets (X.isSharedCutoff.hasHessianBound
      (X.hasHessianBound hc)) hF'.symm v.2) - (X.isSharedCutoff.symm.cutJets hG'.symm (D' v).1,
        ((D' v).2, 0))‖ ≤ 192 * ε * ‖v‖ :=
  norm_glue_le hr hr' ha ha' h₁ h₄ hD' (i := .inl ℝ Λ' Λ'')
    (i' := .inl ℝ Φ' Φ'')
    (fun l => (norm_prod_le_iff.2 ⟨le_rfl, norm_zero.trans_le (norm_nonneg l)⟩))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) norm_le_norm_fst_add hε v

include hr hr' ha ha' h₂ h₃ hD'' hε in
private theorem norm_glue_right_le (v : Λ'' × F''.secondJets) :
    ‖D ((0, v.1), X.swap.isSharedCutoff.symm.cutSecondJets (X.swap.isSharedCutoff.hasHessianBound
      (X.swap.hasHessianBound hc.neg)) hF''.symm v.2) -
        (X.swap.isSharedCutoff.symm.cutJets hG''.symm (D'' v).1, (0, (D'' v).2))‖ ≤
          192 * ε * ‖v‖ :=
  norm_glue_le (X := X.swap) hr hr' ha ha' h₃ (IsNearAt.swap_swap ha' h₂) hD''
    (i := .inr ℝ Λ' Λ'') (i' := .inr ℝ Φ' Φ'')
    (fun l => (norm_prod_le_iff.2 ⟨norm_zero.trans_le (norm_nonneg l), le_rfl⟩))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun y => (norm_le_norm_fst_add y).trans_eq (add_comm _ _)) hε v

include hr hr' ha ha' h₁ h₂ h₃ h₄ hD' hD'' hε

/-- **Operators with parameters and conditions split.** -/
theorem isSplit_secondPieces :
    ((X.secondPieces hc hF' hF'' hG' hG'').extend (Λ' × Λ'') (Φ' × Φ'')).IsSplit
      (D ∘L (ContinuousLinearEquiv.prodComm ℝ F.secondJets (Λ' × Λ'') : _ →L[ℝ] _))
      (beside (D' ∘L (ContinuousLinearEquiv.prodComm ℝ F'.secondJets Λ' : _ →L[ℝ] _))
        (D'' ∘L (ContinuousLinearEquiv.prodComm ℝ F''.secondJets Λ'' : _ →L[ℝ] _)))
          (2 * (192 * ε)) :=
  isSplit_extend (X.secondPieces hc hF' hF'' hG' hG'') (D := D) (D₁ := D') (D₂ := D'')
    (ε := 192 * ε)
    (g₁ := X.isSharedCutoff.symm.cutSecondJets
      (X.isSharedCutoff.hasHessianBound (X.hasHessianBound hc)) hF'.symm)
    (g₂ := X.swap.isSharedCutoff.symm.cutSecondJets
      (X.swap.isSharedCutoff.hasHessianBound (X.swap.hasHessianBound hc.neg)) hF''.symm)
    (f₁ := X.isSharedCutoff.symm.cutJets hG'.symm)
    (f₂ := X.swap.isSharedCutoff.symm.cutJets hG''.symm) (fun _ => rfl) (fun _ => rfl)
    (mul_nonneg (by norm_num) hε) (fun u => (norm_cut_sub_le_and hr hr' ha h₁ h₃ hD' hD'' hε u).1)
    (fun u => (norm_cut_sub_le_and hr hr' ha h₁ h₃ hD' hD'' hε u).2)
    (norm_glue_left_le hr hr' ha ha' h₁ h₄ hD' hε) (norm_glue_right_le hr hr' ha ha' h₂ h₃ hD'' hε)

end

end Split

end LongNeck

end FurtherProofs.InstantonKnot
