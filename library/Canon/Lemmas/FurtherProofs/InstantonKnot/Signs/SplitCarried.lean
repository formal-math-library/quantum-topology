/-
Signs are carried along isomorphisms which respect the cuts only in the limit.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedMoving
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CloseSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SignedLines

/-!
# Isomorphisms which respect the cuts in the limit

Isomorphisms of the unknowns and of the values carry operators to other operators.  If they respect
the places where the operators are cut up to errors which tend to zero, they carry signs which
multiply to such signs.

## Main definition

* `FurtherProofs.InstantonKnot.Pieces.IsNearlyCarried P Q a b a' b' η`: isomorphisms respect
  cutting and glueing up to `η`.

## Main results

* `FurtherProofs.InstantonKnot.Multiplies.nearlyCarried`: signs which multiply.
* `FurtherProofs.InstantonKnot.IsSignedLine.carried`: **coherent signs over a cylinder**.
-/

open Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E F E' F' G H G' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G'] [NormedSpace ℝ G']
  [NormedAddCommGroup H'] [NormedSpace ℝ H'] {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H} {a' : E' ≃L[ℝ] G'}
  {b' : F' ≃L[ℝ] H'}

namespace Pieces

/-- The isomorphisms `a` and `b` of the elements and `a'` and `b'` of their pieces respect cutting
and glueing up to errors of size `η`. -/
structure IsNearlyCarried (P : Pieces E F E' F') (Q : Pieces G H G' H') (a : E ≃L[ℝ] G)
    (b : F ≃L[ℝ] H) (a' : E' ≃L[ℝ] G') (b' : F' ≃L[ℝ] H') (η : ℝ) : Prop where
  norm_cut_sub_le (u : E) : ‖Q.cut (a u) - a' (P.cut u)‖ ≤ η * ‖u‖
  norm_cutF_sub_le (w : F) : ‖Q.cutF (b w) - b' (P.cutF w)‖ ≤ η * ‖w‖
  norm_glue_sub_le (v : E') : ‖Q.glue (a' v) - a (P.glue v)‖ ≤ η * ‖v‖
  norm_glueF_sub_le (w : F') : ‖Q.glueF (b' w) - b (P.glueF w)‖ ≤ η * ‖w‖

/-- Pieces which are carried along are nearly carried along. -/
theorem IsCarried.isNearlyCarried {P : Pieces E F E' F'} {Q : Pieces G H G' H'} {η : ℝ}
    (h : P.IsCarried Q a b a' b') (hη : 0 ≤ η) : P.IsNearlyCarried Q a b a' b' η where
  norm_cut_sub_le u := by
    rw [h.cut, sub_self, norm_zero]
    positivity
  norm_cutF_sub_le w := by
    rw [h.cutF, sub_self, norm_zero]
    positivity
  norm_glue_sub_le v := by
    rw [h.glue, sub_self, norm_zero]
    positivity
  norm_glueF_sub_le w := by
    rw [h.glueF, sub_self, norm_zero]
    positivity

/-- The way of cutting which belongs to `P` after the isomorphisms. -/
def carried (P : Pieces E F E' F') (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H) (a' : E' ≃L[ℝ] G')
    (b' : F' ≃L[ℝ] H') : Pieces G H G' H' where
  cut := a'.toContinuousLinearMap ∘L P.cut ∘L a.symm.toContinuousLinearMap
  cutF := b'.toContinuousLinearMap ∘L P.cutF ∘L b.symm.toContinuousLinearMap
  glue := a.toContinuousLinearMap ∘L P.glue ∘L a'.symm.toContinuousLinearMap
  glueF := b.toContinuousLinearMap ∘L P.glueF ∘L b'.symm.toContinuousLinearMap
  glue_cut u := by simp [P.glue_cut]
  glueF_cutF w := by simp [P.glueF_cutF]

theorem isCarried_carried (P : Pieces E F E' F') : P.IsCarried (P.carried a b a' b') a b a' b' :=
  ⟨fun u => by simp [carried], fun w => by simp [carried], fun v => by simp [carried],
    fun w => by simp [carried]⟩

variable {P : Pieces E F E' F'} {Q : Pieces G H G' H'} {c η : ℝ}

private theorem norm_sub_le_of_symm {X X' Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] {e : X ≃L[ℝ] X'}
    {f g : X' → Y} (h : ∀ x, ‖f (e x) - g (e x)‖ ≤ η * ‖x‖)
    (he : ‖e.symm.toContinuousLinearMap‖ ≤ c) (hη : 0 ≤ η) (y : X') :
    ‖f y - g y‖ ≤ c * η * ‖y‖ := by
  have h1 := h (e.symm y)
  rw [e.apply_symm_apply] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left
    (e.symm.toContinuousLinearMap.le_of_opNorm_le he y) hη).trans_eq (by ring))

theorem IsNearlyCarried.isClose (h : P.IsNearlyCarried Q a b a' b' η) (hη : 0 ≤ η)
    (ha : ‖a.symm.toContinuousLinearMap‖ ≤ c) (hb : ‖b.symm.toContinuousLinearMap‖ ≤ c)
    (ha' : ‖a'.symm.toContinuousLinearMap‖ ≤ c) (hb' : ‖b'.symm.toContinuousLinearMap‖ ≤ c) :
    (P.carried a b a' b').IsClose Q (c * η) where
  norm_cut_sub_le := norm_sub_le_of_symm (e := a) (fun u => by
    rw [(P.isCarried_carried (a := a) (b := b) (a' := a') (b' := b')).cut]
    exact h.norm_cut_sub_le u) ha hη
  norm_cutF_sub_le := norm_sub_le_of_symm (e := b) (fun u => by
    rw [(P.isCarried_carried (a := a) (b := b) (a' := a') (b' := b')).cutF]
    exact h.norm_cutF_sub_le u) hb hη
  norm_glue_sub_le := norm_sub_le_of_symm (e := a') (fun u => by
    rw [(P.isCarried_carried (a := a) (b := b) (a' := a') (b' := b')).glue]
    exact h.norm_glue_sub_le u) ha' hη
  norm_glueF_sub_le := norm_sub_le_of_symm (e := b') (fun u => by
    rw [(P.isCarried_carried (a := a) (b := b) (a' := a') (b' := b')).glueF]
    exact h.norm_glueF_sub_le u) hb' hη

/-- Only values are cut, for operators whose unknowns are values, too. -/
def values (P : Pieces E F E' F') : Pieces F F F' F' :=
  ⟨P.cutF, P.cutF, P.glueF, P.glueF, P.glueF_cutF, P.glueF_cutF⟩

end Pieces

/-- The sign of an operator which is carried along with the signs. -/
theorem BorderFunction.carried_apply (σ : BorderFunction E F) (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H)
    {p q : ℕ} (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) :
    σ.carried a b (InstantonKnot.carried a b S) = σ S :=
  congrArg (fun S => σ S) (carried_symm_carried S)

section Exhausting

variable {ι : Type*} {l : Filter ι} {P : ι → Pieces E F E' F'}

/-- A common bound of isomorphisms and their inverses. -/
private theorem exists_norm_le (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H) (a' : E' ≃L[ℝ] G')
    (b' : F' ≃L[ℝ] H') : ∃ c, 1 ≤ c ∧ (‖a.toContinuousLinearMap‖ ≤ c ∧
      ‖b.toContinuousLinearMap‖ ≤ c ∧ ‖a'.toContinuousLinearMap‖ ≤ c ∧
        ‖b'.toContinuousLinearMap‖ ≤ c) ∧ ‖a.symm.toContinuousLinearMap‖ ≤ c ∧
      ‖b.symm.toContinuousLinearMap‖ ≤ c ∧ ‖a'.symm.toContinuousLinearMap‖ ≤ c ∧
        ‖b'.symm.toContinuousLinearMap‖ ≤ c := by
  refine ⟨max 1 (max (max (max ‖a.toContinuousLinearMap‖ ‖b.toContinuousLinearMap‖)
    (max ‖a'.toContinuousLinearMap‖ ‖b'.toContinuousLinearMap‖))
      (max (max ‖a.symm.toContinuousLinearMap‖ ‖b.symm.toContinuousLinearMap‖)
        (max ‖a'.symm.toContinuousLinearMap‖ ‖b'.symm.toContinuousLinearMap‖))), ?_⟩
  simp

private theorem norm_comp_comp_symm_le {X X' Y Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {e : X ≃L[ℝ] X'} {e' : Y ≃L[ℝ] Y'} {f : X →L[ℝ] Y}
    {c d : ℝ} (hf : ∀ x, ‖f x‖ ≤ d * ‖x‖) (hd : 0 ≤ d) (he : ‖e.symm.toContinuousLinearMap‖ ≤ c)
    (he' : ‖e'.toContinuousLinearMap‖ ≤ c) (x : X') :
    ‖(e'.toContinuousLinearMap ∘L f ∘L e.symm.toContinuousLinearMap) x‖ ≤ c * d * c * ‖x‖ := by
  have hc := (norm_nonneg _).trans he
  have h1 := e.symm.toContinuousLinearMap.le_of_opNorm_le he x
  have h2 := e'.toContinuousLinearMap.le_of_opNorm_le he' (f (e.symm x))
  refine h2.trans ((mul_le_mul_of_nonneg_left ((hf _).trans (mul_le_mul_of_nonneg_left h1 hd))
    hc).trans_eq (by ring))

/-- The places of the cuts move away after the isomorphisms, too. -/
theorem IsExhausting.carried (hP : IsExhausting l P) (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H)
    (a' : E' ≃L[ℝ] G') (b' : F' ≃L[ℝ] H') :
    IsExhausting l fun i => (P i).carried a b a' b' where
  exists_isBoundedBy := by
    obtain ⟨c, -, ⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := exists_norm_le a b a' b'
    obtain ⟨d, hd1, -, hd⟩ := hP.exists_one_le 1
    have hd0 := zero_le_one.trans hd1
    exact ⟨c * d * c, hd.mono fun i hi => ⟨norm_comp_comp_symm_le hi.norm_cut hd0 h5 h3,
      norm_comp_comp_symm_le hi.norm_cutF hd0 h6 h4, norm_comp_comp_symm_le hi.norm_glue hd0 h7 h1,
      norm_comp_comp_symm_le hi.norm_glueF hd0 h8 h2⟩⟩
  tendsto_glueF w := by
    have h1 := (b'.continuous.tendsto _).comp (hP.tendsto_glueF (b'.symm w))
    rw [b'.apply_symm_apply] at h1
    refine h1.congr fun i => ?_
    simp [Pieces.carried]
  tendsto_comp φ := by
    have h1 : Continuous fun ψ : E' →L[ℝ] ℝ => ψ ∘L a'.symm.toContinuousLinearMap := by fun_prop
    have h2 := (h1.tendsto _).comp (hP.tendsto_comp (φ ∘L a'.toContinuousLinearMap))
    have h3 : (φ ∘L a'.toContinuousLinearMap) ∘L a'.symm.toContinuousLinearMap = φ := by
      ext x
      simp
    rw [h3] at h2
    refine h2.congr fun i => ?_
    ext x
    simp [Pieces.carried]

private theorem mul_norm_le {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] {c η : ℝ}
    (hc : 0 < c) {x : X} {y : Y} (h : ‖y‖ ≤ η / c * ‖x‖) : c * ‖y‖ ≤ η * ‖x‖ := by
  refine (mul_le_mul_of_nonneg_left h hc.le).trans_eq ?_
  rw [← mul_assoc, mul_div_cancel₀ η hc.ne']

/-- **An isomorphism which splits in the limit** respects the cuts in the limit, if the unknowns
become values. -/
theorem IsSplitting.eventually_isNearlyCarried {Q : ι → Pieces H H H' H'} {T : E ≃L[ℝ] F}
    {T' : E' ≃L[ℝ] F'} (h : IsSplitting l P (fun _ => T) (T' : E' →L[ℝ] F'))
    (hQ : ∀ᶠ i in l, (P i).values.IsCarried (Q i) b b b' b') {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, (P i).IsNearlyCarried (Q i) (T.trans b) b (T'.trans b') b' η := by
  obtain ⟨c, hc1, ⟨-, h1, -, h2⟩, -⟩ := exists_norm_le b b b' b'
  have hc := zero_lt_one.trans_le hc1
  filter_upwards [h (η / c) (div_pos hη hc), hQ] with i hi hQ
  refine ⟨fun u => ?_, fun w => ?_, fun v => ?_, fun w => ?_⟩
  · change ‖(Q i).cut (b (T u)) - b' (T' ((P i).cut u))‖ ≤ _
    rw [hQ.cut, ← map_sub]
    refine (b'.toContinuousLinearMap.le_of_opNorm_le h2 _).trans (mul_norm_le hc ?_)
    rw [norm_sub_rev]
    exact hi.comm_cut u
  · rw [hQ.cutF]
    exact (norm_eq_zero.2 (sub_self _)).trans_le (by positivity)
  · change ‖(Q i).glue (b' (T' v)) - b (T ((P i).glue v))‖ ≤ _
    rw [hQ.glue, ← map_sub]
    refine (b.toContinuousLinearMap.le_of_opNorm_le h1 _).trans (mul_norm_le hc ?_)
    rw [norm_sub_rev]
    exact hi.comm_glue v
  · rw [hQ.glueF]
    exact (norm_eq_zero.2 (sub_self _)).trans_le (by positivity)

end Exhausting

section Signs

variable {E₁ F₁ E₂ F₂ G₁ H₁ G₂ H₂ ι : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
  [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] {a₁ : E₁ ≃L[ℝ] G₁} {b₁ : F₁ ≃L[ℝ] H₁}
  {a₂ : E₂ ≃L[ℝ] G₂} {b₂ : F₂ ≃L[ℝ] H₂} {l : Filter ι} {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)}
  {Q : ι → Pieces G H (G₁ × G₂) (H₁ × H₂)} {χ : ℤ} {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F}
  {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {σ₁ : BorderFunction E₁ F₁} {𝒟₂ : Set (E₂ →L[ℝ] F₂)}
  {σ₂ : BorderFunction E₂ F₂} [CompleteSpace G] [CompleteSpace H]

/-- **Signs which multiply** are carried to such signs. -/
theorem Multiplies.nearlyCarried [CompleteSpace G₁] [CompleteSpace H₁] [CompleteSpace G₂]
    [CompleteSpace H₂] (h : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂)
    (hg : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) (hσ : Orients 𝒟 σ) (hσ₁ : Orients 𝒟₁ σ₁) (hσ₂ : Orients 𝒟₂ σ₂)
    (hPQ : ∀ η > 0, ∀ᶠ i in l,
      (P i).IsNearlyCarried (Q i) a b (a₁.prodCongr a₂) (b₁.prodCongr b₂) η) :
    Multiplies l Q χ (carriedClass a b 𝒟) (σ.carried a b) (carriedClass a₁ b₁ 𝒟₁)
      (σ₁.carried a₁ b₁) (carriedClass a₂ b₂ 𝒟₂) (σ₂.carried a₂ b₂) := by
  obtain ⟨c, hc1, -, h1, h2, h3, h4⟩ := exists_norm_le a b (a₁.prodCongr a₂) (b₁.prodCongr b₂)
  have hc := zero_lt_one.trans_le hc1
  refine (h.carried (.of_forall fun i => (P i).isCarried_carried)).of_isClose hg.whole.carried
    (hσ.carried hg.whole) (hσ₁.carried hg.first) (hσ₂.carried hg.second)
    (hg.isExhausting.carried a b _ _) fun η hη => ?_
  filter_upwards [hPQ (η / c) (div_pos hη hc)] with i hi
  have h5 := hi.isClose (div_pos hη hc).le h1 h2 h3 h4
  rwa [mul_div_cancel₀ η hc.ne'] at h5

/-- **Coherent signs over a cylinder** are carried to such signs. -/
theorem IsSignedLine.carried [l.NeBot] {𝓛 : Type*} {Y : ι → ι → Pieces E F (E × E) (F × F)}
    {Y' : ι → ι → Pieces G H (G × G) (H × H)} {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)}
    {𝒟' : 𝓛 → 𝓛 → Set (G →L[ℝ] H)} {σ : 𝓛 → 𝓛 → BorderFunction E F}
    (hσ : IsSignedLine l Y 𝒟 σ)
    (hg : ∀ r s t, ∀ᶠ i in l, IsGlueing l (Y' i) (𝒟' r t) (𝒟' r s) (𝒟' s t))
    (h𝒟 : ∀ s t, 𝒟' s t ⊆ carriedClass a b (𝒟 s t))
    (hY : ∀ᶠ i in l, ∀ η > 0, ∀ᶠ j in l,
      (Y i j).IsNearlyCarried (Y' i j) a b (a.prodCongr a) (b.prodCongr b) η) :
    IsSignedLine l Y' 𝒟' fun s t => (σ s t).carried a b where
  isGlueing := hg
  orients s t := ⟨fun hS hS' i i' => ((hσ.orients s t).carried (hσ.isOperatorClass s t)).mul_eq_sign
    (h𝒟 s t hS) (h𝒟 s t hS') i i'⟩
  multiplies r s t := by
    filter_upwards [hσ.isGlueing r s t, hσ.multiplies r s t, hY] with i g m hi
    have h1 := m.nearlyCarried g (hσ.orients r t) (hσ.orients r s) (hσ.orients s t) hi
    intro p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
    obtain ⟨ε, hε, h2⟩ := h1 S₁ S₂ (h𝒟 r s hS₁) (h𝒟 s t hS₂) i₁ i₂
    exact ⟨ε, hε, h2.mono fun j hj T hT => hj T (h𝒟 r t hT)⟩

end Signs

end FurtherProofs.InstantonKnot
