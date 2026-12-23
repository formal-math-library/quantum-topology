/-
Operators which are complex linear in pairs on a manifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Coherent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexGlued
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexTogether

/-!
# Pairs of operators and glueing

Over a manifold with ends take operators which are complex linear on the ends, and beside them one
fixed operator of this kind.  If an operator is followed by one over the cylinder, far out on an
end, then the complex sign of the pair is multiplied by that over the cylinder.  So the orientation
of pairs is coherent with the complex orientation over the cylinder.

## Main definitions

* `FurtherProofs.InstantonKnot.Pieces.after`: cutting and glueing with a further first factor.
* `FurtherProofs.InstantonKnot.assocI J J₃`: a complex structure of two factors and a third one.

## Main results

* `FurtherProofs.InstantonKnot.IsExhausting.exists_pairSign_glued`: the sign of a glued pair.
* `FurtherProofs.InstantonKnot.isCoherent_pairOrientation`: the orientation of pairs is coherent.
-/

open Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- Cutting and glueing leave a further first factor alone. -/
def Pieces.after (P : Pieces E F E' F') (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Pieces (X × E) (Y × F) (X × E') (Y × F') where
  cut := (ContinuousLinearMap.id ℝ X).prodMap P.cut
  cutF := (ContinuousLinearMap.id ℝ Y).prodMap P.cutF
  glue := (ContinuousLinearMap.id ℝ X).prodMap P.glue
  glueF := (ContinuousLinearMap.id ℝ Y).prodMap P.glueF
  glue_cut u := Prod.ext rfl (P.glue_cut u.2)
  glueF_cutF w := Prod.ext rfl (P.glueF_cutF w.2)

variable {ι : Type*} {l : Filter ι} {P : ι → Pieces E F E' F'} {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ X] in
private theorem norm_mk_le {c : ℝ} {f : E → F} (hf : ∀ x, ‖f x‖ ≤ c * ‖x‖) (hc : 1 ≤ c)
    (x : X × E) : ‖(x.1, f x.2)‖ ≤ c * ‖x‖ :=
  max_le ((norm_fst_le x).trans (le_mul_of_one_le_left (norm_nonneg x) hc))
    ((hf _).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) (zero_le_one.trans hc)))

/-- The places of the cuts also move away with a further first factor. -/
theorem IsExhausting.after (hP : IsExhausting l P) : IsExhausting l fun i => (P i).after X Y where
  exists_isBoundedBy := by
    obtain ⟨c, hc1, -, hc⟩ := hP.exists_one_le 1
    exact ⟨c, hc.mono fun i hi => ⟨norm_mk_le hi.norm_cut hc1, norm_mk_le hi.norm_cutF hc1,
      norm_mk_le hi.norm_glue hc1, norm_mk_le hi.norm_glueF hc1⟩⟩
  tendsto_glueF w := tendsto_const_nhds.prodMk_nhds (hP.tendsto_glueF w.2)
  tendsto_comp φ := by
    have h1 : Continuous fun ψ : E' →L[ℝ] ℝ =>
        φ ∘L .inl ℝ X E' ∘L .fst ℝ X E' + ψ ∘L .snd ℝ X E' := by fun_prop
    have h2 (ψ : E' →L[ℝ] E') : φ ∘L .inl ℝ X E' ∘L .fst ℝ X E' +
        (φ ∘L .inr ℝ X E' ∘L ψ) ∘L .snd ℝ X E' = φ ∘L (ContinuousLinearMap.id ℝ X).prodMap ψ :=
      ContinuousLinearMap.ext fun x => by simp [← map_add, Prod.map]
    have h3 := (h1.tendsto _).comp (hP.tendsto_comp (φ ∘L .inr ℝ X E'))
    have h4 : φ ∘L .inl ℝ X E' ∘L .fst ℝ X E' + (φ ∘L .inr ℝ X E') ∘L .snd ℝ X E' = φ :=
      ContinuousLinearMap.ext fun x => by simp [← map_add]
    rw [h4] at h3
    exact h3.congr fun i => h2 ((P i).cut ∘L (P i).glue)

section Assoc

variable {E₁ F₁ E₂ F₂ E₃ F₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {J : E₁ × E₂ →L[ℝ] E₁ × E₂}
  {J' : F₁ × F₂ →L[ℝ] F₁ × F₂} {J₃ : E₃ →L[ℝ] E₃} {J₃' : F₃ →L[ℝ] F₃} {p q p₁ q₁ p₂ q₂ p₃ q₃ : ℕ}
  {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)} {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)}
  {S₃ : E₃ × (Fin p₃ → ℝ) →L[ℝ] F₃ × (Fin q₃ → ℝ)}

/-- A complex structure of the first two factors and one of the third. -/
def assocI (J : E₁ × E₂ →L[ℝ] E₁ × E₂) (J₃ : E₃ →L[ℝ] E₃) : E₁ × E₂ × E₃ →L[ℝ] E₁ × E₂ × E₃ :=
  (ContinuousLinearEquiv.prodAssoc ℝ E₁ E₂ E₃ : _ →L[ℝ] _) ∘L J.prodMap J₃ ∘L
    ((ContinuousLinearEquiv.prodAssoc ℝ E₁ E₂ E₃).symm : _ →L[ℝ] _)

theorem assocI_apply (x : E₁ × E₂ × E₃) :
    assocI J J₃ x = ((J (x.1, x.2.1)).1, (J (x.1, x.2.1)).2, J₃ x.2.2) := rfl

private theorem padded_together_assoc : padded (E := E₁ × E₂ × E₃) (F := F₁ × F₂ × F₃)
    (together (E₂ := E₂ × E₃) (F₂ := F₂ × F₃) S₁ (together S₂ S₃)) =
      (ContinuousLinearEquiv.prodAssoc ℝ F₁ F₂ F₃ : _ →L[ℝ] _).prodMap (.id ℝ Tail) ∘L
        padded (E := (E₁ × E₂) × E₃) (F := (F₁ × F₂) × F₃)
          (together (E₁ := E₁ × E₂) (F₁ := F₁ × F₂) (together S₁ S₂) S₃) ∘L
            ((ContinuousLinearEquiv.prodAssoc ℝ E₁ E₂ E₃).symm : _ →L[ℝ] _).prodMap
              (.id ℝ Tail) := by
  refine ContinuousLinearMap.ext fun ⟨x, z⟩ => ?_
  obtain ⟨⟨a, z⟩, rfl⟩ := (Tail.cons p₁).surjective z
  obtain ⟨⟨b, z⟩, rfl⟩ := (Tail.cons p₂).surjective z
  obtain ⟨⟨c, y⟩, rfl⟩ := (Tail.cons p₃).surjective z
  have h1 := padded_together_apply (S := S₁) (E₂ := E₂ × E₃) (F₂ := F₂ × F₃) (S' := together S₂ S₃)
    x a (append p₂ p₃ (b, c)) y
  have h2 := padded_together_apply (E₁ := E₁ × E₂) (F₁ := F₁ × F₂) (S := together S₁ S₂) (S' := S₃)
    ((x.1, x.2.1), x.2.2) (append p₁ p₂ (a, b)) c y
  rw [Tail.cons_append, together_apply, Tail.cons_append] at h1
  rw [Tail.cons_append, together_apply, Tail.cons_append] at h2
  refine h1.trans ?_
  exact (congrArg (Prod.map (ContinuousLinearEquiv.prodAssoc ℝ F₁ F₂ F₃) id) h2).symm

variable [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]
  [CompleteSpace E₃] [CompleteSpace F₃]

private theorem complexSign_padded_assoc (hJ : J ∘L J = -.id ℝ (E₁ × E₂))
    (hJ' : J' ∘L J' = -.id ℝ (F₁ × F₂)) (hJ₃ : J₃ ∘L J₃ = -.id ℝ E₃)
    (hJ₃' : J₃' ∘L J₃' = -.id ℝ F₃) (h₁ : S₁.IsInvertible) (h₂ : S₂.IsInvertible)
    (h₃ : S₃.IsInvertible) (hc : IsAlmostComplex J J' ((corner S₁).prodMap (corner S₂)))
    (hc₃ : IsAlmostComplex J₃ J₃' (corner S₃)) :
    complexSign ((assocI J J₃).prodMap Tail.I) ((assocI J' J₃').prodMap Tail.I)
      (padded (E := E₁ × E₂ × E₃) (F := F₁ × F₂ × F₃)
        (together (E₂ := E₂ × E₃) (F₂ := F₂ × F₃) S₁ (together S₂ S₃))) = pairSign J J' S₁ S₂ *
          complexSign (J₃.prodMap Tail.I) (J₃'.prodMap Tail.I) (padded S₃) := by
  have h₁₂ := isInvertible_together h₁ h₂
  have hc' : IsAlmostComplex J J' (corner (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂)) :=
    (congrArg (IsAlmostComplex J J') corner_together).mpr hc
  have hC : IsAlmostComplex (J.prodMap J₃) (J'.prodMap J₃') (corner (E := (E₁ × E₂) × E₃)
      (F := (F₁ × F₂) × F₃) (together (E₁ := E₁ × E₂) (F₁ := F₁ × F₂) (together S₁ S₂) S₃)) :=
    (congrArg (IsAlmostComplex (J.prodMap J₃) (J'.prodMap J₃')) corner_together).mpr
      (hc'.prodMap hc₃)
  have hA : IsComplexIso (assocI J J₃) (J.prodMap J₃)
      ((ContinuousLinearEquiv.prodAssoc ℝ E₁ E₂ E₃).symm : _ →L[ℝ] _) := ⟨⟨_, rfl⟩, rfl⟩
  have hB : IsComplexIso (J'.prodMap J₃') (assocI J' J₃')
      (ContinuousLinearEquiv.prodAssoc ℝ F₁ F₂ F₃ : _ →L[ℝ] _) := ⟨⟨_, rfl⟩, rfl⟩
  rw [padded_together_assoc, complexSign_comp (prodMap_comp_self (prodMap_comp_self hJ hJ₃)
    Tail.I_comp_I) (prodMap_comp_self (prodMap_comp_self hJ' hJ₃') Tail.I_comp_I)
    (hB.prodMap (isComplexIso_id Tail.I)) (hA.prodMap (isComplexIso_id Tail.I))
    (isInvertible_padded (E := (E₁ × E₂) × E₃) (F := (F₁ × F₂) × F₃) (isInvertible_together h₁₂ h₃))
    (isAlmostComplex_padded (E := (E₁ × E₂) × E₃) (F := (F₁ × F₂) × F₃) (prodMap_comp_self hJ hJ₃)
      (prodMap_comp_self hJ' hJ₃') (isInvertible_together h₁₂ h₃) hC),
    complexSign_padded_together (E₁ := E₁ × E₂) (F₁ := F₁ × F₂) hJ hJ' hJ₃ hJ₃' h₁₂ h₃ hc' hc₃,
    pairSign]

omit [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]
  [CompleteSpace E₃] [CompleteSpace F₃] in
private theorem assocI_comp_self (hJ : J ∘L J = -.id ℝ (E₁ × E₂)) (hJ₃ : J₃ ∘L J₃ = -.id ℝ E₃) :
    assocI J J₃ ∘L assocI J J₃ = -.id ℝ (E₁ × E₂ × E₃) := by
  refine ContinuousLinearMap.ext fun x => ?_
  exact congrArg (ContinuousLinearEquiv.prodAssoc ℝ E₁ E₂ E₃)
    (DFunLike.congr_fun (prodMap_comp_self hJ hJ₃) ((x.1, x.2.1), x.2.2))

omit [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]
  [CompleteSpace E₃] [CompleteSpace F₃] in
private theorem isAlmostComplex_assoc {A : E₁ →L[ℝ] F₁} {B : E₂ →L[ℝ] F₂} {C : E₃ →L[ℝ] F₃}
    (h : IsAlmostComplex J J' (A.prodMap B)) (h₃ : IsAlmostComplex J₃ J₃' C) :
    IsAlmostComplex (assocI J J₃) (assocI J' J₃') (A.prodMap (B.prodMap C)) := by
  have h1 := comp_mem_approximable
    (ContinuousLinearEquiv.prodAssoc ℝ F₁ F₂ F₃ : ((F₁ × F₂) × F₃) →L[ℝ] F₁ × F₂ × F₃)
    (mem_approximable_comp (h.prodMap h₃)
      ((ContinuousLinearEquiv.prodAssoc ℝ E₁ E₂ E₃).symm : (E₁ × E₂ × E₃) →L[ℝ] (E₁ × E₂) × E₃))
  refine (congrArg (· ∈ approximable (E₁ × E₂ × E₃) (F₁ × F₂ × F₃))
    (ContinuousLinearMap.ext fun x => ?_)).mp h1
  rfl

omit [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]
  [CompleteSpace E₃] [CompleteSpace F₃] in
/-- A further operator beside a glued operator. -/
private theorem after_glued (P : Pieces E₂ F₂ (E₂ × E₃) (F₂ × F₃)) (T : E₂ →L[ℝ] F₂) :
    (P.after E₁ F₁).glued ((corner S₁).prodMap T)
      (together (E₂ := E₂ × E₃) (F₂ := F₂ × F₃) S₁ (together S₂ S₃)) =
        together S₁ (P.glued T (together S₂ S₃)) := by
  refine ContinuousLinearMap.ext fun ⟨x, d⟩ => ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := (append p₁ (p₂ + p₃)).surjective d
  have h1 := together_apply (E₂ := E₂ × E₃) (F₂ := F₂ × F₃) (S₁ := S₁) (S₂ := together S₂ S₃) 0 a b
  have h2 := together_apply (E₂ := E₂ × E₃) (F₂ := F₂ × F₃) (S₁ := S₁) (S₂ := together S₂ S₃)
    (x.1, P.cut x.2) a b
  have h3 : S₁ (x.1, a) = S₁ (x.1, 0) + S₁ (0, a) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [together_apply]
  refine (congrArg₂ (fun y z : (F₁ × F₂ × F₃) × (Fin (q₁ + (q₂ + q₃)) → ℝ) =>
    (((corner S₁).prodMap T) x + (P.after F₁ F₁).glueF y.1, z.2)) h1 h2).trans ?_
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  exact (congrArg Prod.fst h3).symm

/-- **Glueing multiplies the signs of pairs** by the complex signs over the other pieces. -/
theorem IsExhausting.exists_pairSign_glued {P : ι → Pieces E₂ F₂ (E₂ × E₃) (F₂ × F₃)}
    (hP : IsExhausting l P)
    (hPJ : ∀ᶠ i in l, ((P i).after E₁ F₁).IsComplex J J' (assocI J J₃) (assocI J' J₃'))
    (hJ : J ∘L J = -.id ℝ (E₁ × E₂)) (hJ' : J' ∘L J' = -.id ℝ (F₁ × F₂))
    (hJ₃ : J₃ ∘L J₃ = -.id ℝ E₃) (hJ₃' : J₃' ∘L J₃' = -.id ℝ F₃) (h₁ : S₁.IsInvertible)
    (h₂ : S₂.IsInvertible) (h₃ : S₃.IsInvertible)
    (hc : IsAlmostComplex J J' ((corner S₁).prodMap (corner S₂)))
    (hc₃ : IsAlmostComplex J₃ J₃' (corner S₃)) :
    ∃ ε > 0, ∀ᶠ i in l, ∀ T : E₂ →L[ℝ] F₂,
      (P i).IsSplit T ((corner S₂).prodMap (corner S₃)) ε →
        IsAlmostComplex J J' ((corner S₁).prodMap T) →
          pairSign J J' S₁ ((P i).glued T (together S₂ S₃)) =
            pairSign J J' S₁ S₂ *
              complexSign (J₃.prodMap Tail.I) (J₃'.prodMap Tail.I) (padded S₃) := by
  have hS := isInvertible_together (E₂ := E₂ × E₃) (F₂ := F₂ × F₃) h₁ (isInvertible_together h₂ h₃)
  have e : corner (E := E₁ × E₂ × E₃) (F := F₁ × F₂ × F₃) (together (E₂ := E₂ × E₃) (F₂ := F₂ × F₃)
      S₁ (together S₂ S₃)) = (corner S₁).prodMap ((corner S₂).prodMap (corner S₃)) := by
    rw [corner_together, corner_together]
  obtain ⟨ε, hε, h⟩ := (hP.after (X := E₁) (Y := F₁)).exists_complexSign_padded_eq hPJ (fun _ => hJ)
    (fun _ => hJ') (assocI_comp_self hJ hJ₃) (assocI_comp_self hJ' hJ₃') hS
      ((congrArg (IsAlmostComplex _ _) e).mpr (isAlmostComplex_assoc hc hc₃))
  refine ⟨ε, hε, h.mono fun i hi T hT hTJ => ?_⟩
  rw [← complexSign_padded_assoc hJ hJ' hJ₃ hJ₃' h₁ h₂ h₃ hc hc₃, ← hi ((corner S₁).prodMap T)
    ⟨fun u => ?_, fun v => ?_⟩ hTJ, after_glued, pairSign]
  · rw [e]
    refine max_le ((congrArg norm (sub_self (corner S₁ u.1))).trans_le ?_)
      ((hT.comm_cut u.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le u) hε.le))
    rw [norm_zero]
    positivity
  · rw [e]
    refine max_le ((congrArg norm (sub_self (corner S₁ v.1))).trans_le ?_)
      ((hT.comm_glue v.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le v) hε.le))
    rw [norm_zero]
    positivity

/-- **The orientation of pairs is coherent** with the complex orientation over the cylinder. -/
theorem isCoherent_pairOrientation {Z Z₃ : Type*} [TopologicalSpace Z] [TopologicalSpace Z₃]
    {D : Z → E₂ →L[ℝ] F₂} {D₃ : Z₃ → E₃ →L[ℝ] F₃} {P : ι → Pieces E₂ F₂ (E₂ × E₃) (F₂ × F₃)}
    (hP : IsExhausting l P)
    (hPJ : ∀ᶠ i in l, ((P i).after E₁ F₁).IsComplex J J' (assocI J J₃) (assocI J' J₃'))
    (hJ : J ∘L J = -.id ℝ (E₁ × E₂)) (hJ' : J' ∘L J' = -.id ℝ (F₁ × F₂))
    (hJ₃ : J₃ ∘L J₃ = -.id ℝ E₃) (hJ₃' : J₃' ∘L J₃' = -.id ℝ F₃) (h₁ : S₁.IsInvertible)
    (h : ∀ z, IsAlmostComplex J J' ((corner S₁).prodMap (D z)))
    (h₃ : ∀ z, IsAlmostComplex J₃ J₃' (D₃ z)) :
    Orientation.IsCoherent l P (pairOrientation hJ hJ' h₁ h) (complexOrientation hJ₃ hJ₃' h₃) := by
  intro z z₃ p q p' q' S S' hS hS' i i'
  obtain ⟨ε, hε, h4⟩ := hP.exists_pairSign_glued hPJ hJ hJ' hJ₃ hJ₃' h₁ i i'
    (hS ▸ h z) (hS' ▸ h₃ z₃)
  refine ⟨ε, hε, h4.mono fun i hi z' hz' => (hi _ (by rwa [hS, hS']) (h z')).trans ?_⟩
  have hpq := even_add_of_isAlmostComplex hJ₃ hJ₃' i' (hS' ▸ h₃ z₃)
  rw [(hpq.mul_left p).neg_one_pow, one_mul, one_mul]
  rfl

end Assoc

end FurtherProofs.InstantonKnot
