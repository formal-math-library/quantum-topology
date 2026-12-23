/-
Signs do not change if the places where sections are cut move a little.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Coherent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Framing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TwoCuts

/-!
# Cuts which are close to each other

Two ways to cut the sections over manifolds with long necks may differ by less and less as the necks
grow.  Then orientations which are compatible with glueing in one way are so in the other way.

## Main definition

* `FurtherProofs.InstantonKnot.Pieces.IsClose P P' η`: the maps which cut and glue differ by `η`.

## Main result

* `FurtherProofs.InstantonKnot.Orientation.IsGlued.of_isClose`
-/

open Filter

namespace FurtherProofs.InstantonKnot

open PropertyP

section

variable {E F E' F' U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

namespace Pieces

/-- The maps which cut and glue elements in two ways differ by at most `η`. -/
structure IsClose (P P' : Pieces E F E' F') (η : ℝ) : Prop where
  norm_cut_sub_le (u : E) : ‖P'.cut u - P.cut u‖ ≤ η * ‖u‖
  norm_cutF_sub_le (w : F) : ‖P'.cutF w - P.cutF w‖ ≤ η * ‖w‖
  norm_glue_sub_le (v : E') : ‖P'.glue v - P.glue v‖ ≤ η * ‖v‖
  norm_glueF_sub_le (w : F') : ‖P'.glueF w - P.glueF w‖ ≤ η * ‖w‖

variable {P P' : Pieces E F E' F'} {T : E →L[ℝ] F} {A : E' →L[ℝ] F'} {c ε η : ℝ}

theorem IsClose.mono {η' : ℝ} (h : P.IsClose P' η) (hη : η ≤ η') : P.IsClose P' η' where
  norm_cut_sub_le u := (h.norm_cut_sub_le u).trans (by gcongr)
  norm_cutF_sub_le w := (h.norm_cutF_sub_le w).trans (by gcongr)
  norm_glue_sub_le v := (h.norm_glue_sub_le v).trans (by gcongr)
  norm_glueF_sub_le w := (h.norm_glueF_sub_le w).trans (by gcongr)

theorem IsClose.symm (h : P.IsClose P' η) : P'.IsClose P η where
  norm_cut_sub_le u := (norm_sub_rev _ _).trans_le (h.norm_cut_sub_le u)
  norm_cutF_sub_le w := (norm_sub_rev _ _).trans_le (h.norm_cutF_sub_le w)
  norm_glue_sub_le v := (norm_sub_rev _ _).trans_le (h.norm_glue_sub_le v)
  norm_glueF_sub_le w := (norm_sub_rev _ _).trans_le (h.norm_glueF_sub_le w)

/-- An operator which splits in one way is bounded. -/
private theorem IsSplit.norm_apply_le (h : P.IsSplit T A ε) (hP : P.IsBoundedBy c) (hc : 1 ≤ c)
    (hA : ∀ v, ‖A v‖ ≤ c * ‖v‖) (hε : ε ≤ 1) (u : E) : ‖T u‖ ≤ 2 * c ^ 3 * ‖u‖ := by
  have h1 : ‖T u‖ ≤ ε * ‖P.cut u‖ + c * (c * ‖P.cut u‖) := by
    have h2 := h.comm_glue (P.cut u)
    rw [P.glue_cut] at h2
    refine (norm_le_norm_sub_add _ (P.glueF (A (P.cut u)))).trans (add_le_add h2 ?_)
    exact (hP.norm_glueF _).trans (mul_le_mul_of_nonneg_left (hA _) (by linarith))
  have h3 := hP.norm_cut u
  have h4 : ε * ‖P.cut u‖ ≤ c ^ 2 * ‖P.cut u‖ :=
    mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  have h5 : c ^ 2 * ‖P.cut u‖ ≤ c ^ 2 * (c * ‖u‖) := mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

theorem IsBoundedBy.of_isClose (hP : P.IsBoundedBy c) (h : P.IsClose P' η) :
    P'.IsBoundedBy (c + η) where
  norm_cut u := (norm_le_norm_add_norm_sub' _ _).trans
    ((add_le_add (hP.norm_cut u) (h.norm_cut_sub_le u)).trans_eq (add_mul _ _ _).symm)
  norm_cutF w := (norm_le_norm_add_norm_sub' _ _).trans
    ((add_le_add (hP.norm_cutF w) (h.norm_cutF_sub_le w)).trans_eq (add_mul _ _ _).symm)
  norm_glue v := (norm_le_norm_add_norm_sub' _ _).trans
    ((add_le_add (hP.norm_glue v) (h.norm_glue_sub_le v)).trans_eq (add_mul _ _ _).symm)
  norm_glueF w := (norm_le_norm_add_norm_sub' _ _).trans
    ((add_le_add (hP.norm_glueF w) (h.norm_glueF_sub_le w)).trans_eq (add_mul _ _ _).symm)

/-- An operator which splits in one way splits in the other way. -/
private theorem IsSplit.of_isClose (h : P'.IsSplit T A ε) (hPP' : P.IsClose P' η)
    (hP' : P'.IsBoundedBy c) (hc : 1 ≤ c) (hA : ∀ v, ‖A v‖ ≤ c * ‖v‖) (hε : ε ≤ 1) (hη : 0 ≤ η) :
    P.IsSplit T A (ε + 3 * c ^ 3 * η) where
  comm_cut u := by
    have h1 := h.norm_apply_le hP' hc hA hε u
    have h2 : A (P.cut u) - P.cutF (T u) = A (P'.cut u) - P'.cutF (T u) -
        A (P'.cut u - P.cut u) + (P'.cutF (T u) - P.cutF (T u)) := by
      rw [map_sub]
      abel
    have h3 := (hA _).trans (mul_le_mul_of_nonneg_left (hPP'.norm_cut_sub_le u) (by linarith))
    have h4 := (hPP'.norm_cutF_sub_le (T u)).trans (mul_le_mul_of_nonneg_left h1 hη)
    have h5 : c * (η * ‖u‖) ≤ c ^ 3 * (η * ‖u‖) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by simp)) (by positivity)
    rw [h2]
    refine (norm_add_le _ _).trans (le_trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (h.comm_cut u) (h3.trans h5))) h4) (le_of_eq (by ring)))
  comm_glue v := by
    have h1 := h.norm_apply_le hP' hc hA hε (P'.glue v - P.glue v)
    have h2 : T (P.glue v) - P.glueF (A v) = T (P'.glue v) - P'.glueF (A v) -
        T (P'.glue v - P.glue v) + (P'.glueF (A v) - P.glueF (A v)) := by
      rw [map_sub]
      abel
    have h3 := h1.trans (mul_le_mul_of_nonneg_left (hPP'.norm_glue_sub_le v) (by positivity))
    have h4 := (hPP'.norm_glueF_sub_le (A v)).trans (mul_le_mul_of_nonneg_left (hA v) hη)
    have h5 : c * (η * ‖v‖) ≤ c ^ 3 * (η * ‖v‖) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by simp)) (by positivity)
    rw [h2]
    refine (norm_add_le _ _).trans (le_trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (h.comm_glue v) h3)) (h4.trans ((mul_left_comm _ _ _).trans_le h5)))
        (le_of_eq (by ring)))

variable {S : E' × U →L[ℝ] F' × W}

/-- Glued operators are close to each other. -/
private theorem norm_glued_sub_le (hPP' : P.IsClose P' η) (hS : ∀ x, ‖S x‖ ≤ c * ‖x‖) (hc : 0 ≤ c)
    (hη : 0 ≤ η) : ‖P'.glued T S - P.glued T S‖ ≤ c * η := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h1 : (P'.glued T S - P.glued T S) x = (P'.glueF (S (0, x.2)).1 - P.glueF (S (0, x.2)).1,
      (S (P'.cut x.1 - P.cut x.1, 0)).2) := by
    rw [sub_apply, glued_apply, glued_apply, Prod.mk_sub_mk, add_sub_add_left_eq_sub,
      ← Prod.snd_sub, ← map_sub, Prod.mk_sub_mk, sub_self]
  have h2 : ‖((0 : E'), x.2)‖ ≤ ‖x‖ := max_le (norm_zero.trans_le (norm_nonneg x)) (norm_snd_le x)
  have h3 : ‖(P'.cut x.1 - P.cut x.1, (0 : U))‖ ≤ η * ‖x‖ :=
    max_le ((hPP'.norm_cut_sub_le x.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) hη))
      (norm_zero.trans_le (by positivity))
  rw [h1]
  refine max_le ((hPP'.norm_glueF_sub_le _).trans ?_)
    ((norm_snd_le (S (P'.cut x.1 - P.cut x.1, 0))).trans ((hS _).trans ?_))
  · refine (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans ((hS _).trans
      (mul_le_mul_of_nonneg_left h2 hc))) hη).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left h3 hc).trans_eq (mul_assoc _ _ _).symm

/-- They differ by an operator of finite rank. -/
private theorem glued_sub_glued_mem [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] :
    P'.glued T S - P.glued T S ∈ approximable (E × U) (F × W) := by
  refine mem_approximable_prod ?_ (mem_approximable_of_finiteDimensional _ (.inr inferInstance))
  refine mem_approximable_coprod ?_ (mem_approximable_of_finiteDimensional _ (.inl inferInstance))
  have h1 : (.fst ℝ F W ∘L (P'.glued T S - P.glued T S)) ∘L .inl ℝ E U = 0 := by
    ext x
    simp [glued_apply, Prod.mk_zero_zero]
  rw [h1]
  exact zero_mem _

private theorem corner_glued : corner (P.glued T S) = T := by
  ext x
  simp [glued_apply, Prod.mk_zero_zero]

end Pieces

namespace Orientation

variable {Z : Type*} [TopologicalSpace Z] {D : Z → E →L[ℝ] F} {c ε η : ℝ}

/-- Operators which are close to each other have the same sign. -/
private theorem sign_eq_of_norm_lt [CompleteSpace E] [CompleteSpace F] (o : Orientation D) {z : Z}
    {p q : ℕ} {G G' : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (h : corner G = D z)
    (h' : corner G' = D z) (hG : G.IsInvertible) (hGG' : G' - G ∈ approximable _ _) {a : ℝ}
    (ha : ∀ x, a * ‖x‖ ≤ ‖G x‖) (hn : ‖G' - G‖ < a) : o.sign z G' = o.sign z G := by
  have h1 := isInvertible_of_norm_sub_lt hG ha hn
  have h2 : relSign (padded G) (padded G') = relSign G G' := sign_eq_relSign hG h1 hGG'
  rw [o.sign_eq_mul_relSign h h' hG h1, h2, relSign_eq_one_of_norm_lt hG hGG' ha hn, mul_one]

end Orientation

end

section Splitting

variable {ι : Type*} {l : Filter ι} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {P P' : ∀ i, Pieces (E i) (F i) E' F'} {T : ∀ i, E i →L[ℝ] F i}
  {S : E' →L[ℝ] F'}

/-- **Operators which split in the limit** do so for other cuts which are close. -/
theorem IsSplitting.of_isClose (h : IsSplitting l P' T S) (hP' : IsExhausting l P')
    (hPP' : ∀ η > 0, ∀ᶠ i in l, (P i).IsClose (P' i) η) : IsSplitting l P T S := by
  intro ε hε
  obtain ⟨c, hc1, hcS, hc⟩ := hP'.exists_one_le ‖S‖
  have hc0 : 0 < c ^ 3 := by positivity
  filter_upwards [h _ (lt_min one_pos (half_pos hε)), hPP' (ε / (6 * c ^ 3)) (by positivity), hc]
    with i h1 h2 h3
  refine (h1.of_isClose h2 h3 hc1 (fun v => S.le_of_opNorm_le hcS v) (min_le_left _ _)
    (by positivity)).mono ((add_le_add_left (min_le_right _ _) _).trans_eq ?_)
  field_simp
  ring

end Splitting

namespace Orientation

variable {ι : Type*} {l : Filter ι} {E F Z : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, TopologicalSpace (Z i)] {D : ∀ i, Z i → E i →L[ℝ] F i}
  {E₁ F₁ Z₁ E₂ F₂ Z₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [TopologicalSpace Z₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [TopologicalSpace Z₂] {D₁ : Z₁ → E₁ →L[ℝ] F₁}
  {D₂ : Z₂ → E₂ →L[ℝ] F₂} {P P' : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)}
  {χ : ι → Z₁ → Z₂ → ℤ} {o : ∀ i, Orientation (D i)} {o₁ : Orientation D₁} {o₂ : Orientation D₂}

/-- **Glued orientations** do not depend on the exact places of the cuts. -/
theorem IsGlued.of_isClose [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]
    (h : IsGlued l P χ o o₁ o₂) (hP : IsExhausting l P)
    (hPP' : ∀ η > 0, ∀ᶠ i in l, (P i).IsClose (P' i) η) : IsGlued l P' χ o o₁ o₂ := by
  intro z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂
  obtain ⟨ε₀, hε₀, h0⟩ := h z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂
  have hS := isInvertible_together hS₁ hS₂
  have hA : corner (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂) =
      (D₁ z₁).prodMap (D₂ z₂) := by
    rw [corner_together, h₁, h₂]
  generalize together S₁ S₂ = S at hS hA h0 ⊢
  obtain ⟨b, hb, hbS, hPb⟩ := hP.exists_one_le (max ‖S‖ ‖S.inverse‖)
  obtain ⟨c, hc⟩ : ∃ c, c = b + 1 := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by linarith
  have hS1 (x) : ‖S x‖ ≤ c * ‖x‖ := S.le_of_opNorm_le (by linarith [le_max_left ‖S‖ ‖S.inverse‖]) x
  have hS2 (x) : ‖S.inverse x‖ ≤ c * ‖x‖ :=
    S.inverse.le_of_opNorm_le (by linarith [le_max_right ‖S‖ ‖S.inverse‖]) x
  have hA1 (v) : ‖(D₁ z₁).prodMap (D₂ z₂) v‖ ≤ c * ‖v‖ := by
    rw [← hA, corner_apply]
    refine (norm_fst_le _).trans ((hS1 _).trans_eq ?_)
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg v)]
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = min 1 ε₀ / (16 * c ^ 5) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := hθ ▸ by positivity
  have hθ1 : 16 * (c ^ 5 * θ) = min 1 ε₀ := by
    rw [hθ]
    field_simp
  have hm (n : ℕ) (hn : n ≤ 5) : c ^ n * θ ≤ c ^ 5 * θ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc1 hn) hθ0.le
  have hm0 := hm 0 (by simp)
  have hm1 := hm 1 (by simp)
  have hm3 := hm 3 (by simp)
  have hmin := min_le_left 1 ε₀
  have hmin' := min_le_right 1 ε₀
  refine ⟨θ, hθ0, ?_⟩
  filter_upwards [h0, hPb, hPP' θ hθ0,
    hP.eventually_norm_cutF_le (K := .fst ℝ _ _ ∘L S ∘L .inr ℝ _ _)
      (mem_approximable_of_finiteDimensional _ (.inl inferInstance)) hθ0,
    hP.eventually_norm_cut_le (K := .snd ℝ _ _ ∘L S ∘L .inl ℝ _ _)
      (mem_approximable_of_finiteDimensional _ (.inr inferInstance)) hθ0] with i h1 h2 h3 h4 h5 z hz
  have h6 := hz.of_isClose h3 ((h2.of_isClose h3).mono (by linarith)) hc1 hA1 (by linarith) hθ0.le
  rw [← h1 z (h6.mono (by linarith))]
  rw [← hA] at h6
  have h7 := h6.glued h4 h5 (by positivity) hθ0.le
  obtain ⟨G, hG, hG1⟩ := h7.exists_equiv ((h2.mono (by linarith)).extend hc1) hS hc1 hS2
    (by positivity) (by linear_combination 4 * hm 2 (by simp) + 5 / 8 * hmin + 5 / 8 * hθ1)
  refine sign_eq_of_norm_lt (o i) Pieces.corner_glued Pieces.corner_glued ⟨G, hG⟩
    Pieces.glued_sub_glued_mem (a := (2 * c ^ 3)⁻¹) (fun x => ?_) ?_
  · rw [inv_mul_le_iff₀ (by positivity), ← hG]
    simpa using hG1 (G x)
  · refine (Pieces.norm_glued_sub_le h3 hS1 (by positivity) hθ0.le).trans_lt ?_
    rw [← one_div, lt_div_iff₀ (by positivity)]
    linear_combination 2 * hm 4 (by simp) + 1 / 8 * hmin + 1 / 8 * hθ1

end Orientation

end FurtherProofs.InstantonKnot
