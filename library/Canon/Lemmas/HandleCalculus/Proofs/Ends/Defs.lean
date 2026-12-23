/-
Manifolds with two standard ends.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Exists

/-!
# Manifolds with standard ends

The interior of a bordism is an open manifold with a height which is proper and, outside a compact
set, increases along a complete field.  Functions are tame if they tend to the two infinities at
the two ends and increase along that field outside a compact set, fields and cuts are standard if
they are the given field, and have the signs of the height, outside a compact set.  The handle
calculus of Morse functions on closed manifolds is carried over to such functions, fields and
cuts, with isotopies of compact support.

## Main definitions

* `HandleCalculus.Ends n M`: the height and the field;
* `HandleCalculus.Ends.top`, `bot`: the filters of the two ends;
* `HandleCalculus.Ends.IsTame`, `IsStdField`, `IsStdCut`;
* `HandleCalculus.Ends.IsMorse`, `IsGradient`: tame Morse functions, standard pseudo-gradients.

## Main results

* `HandleCalculus.Ends.IsTame.isCompact_preimage_Icc`: the strips of a tame function are compact;
* `HandleCalculus.Ends.IsMorse.finite_setOf_isCriticalPoint`.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

/-- A height, proper to the two infinities, with a complete field along which it increases
outside a compact set. -/
structure Ends (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] where
  /-- The height. -/
  height : M → ℝ
  /-- The field. -/
  field : M → EuclideanSpace ℝ (Fin n)
  /-- The flow of the field. -/
  flow : ℝ → M → M
  /-- The height is smooth. -/
  contMDiff_height : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ height
  /-- The field is smooth. -/
  contMDiff_field : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
    fun x => (⟨x, field x⟩ : TangentBundle (𝓡 n) M)
  /-- The field is complete. -/
  isFlow : IsFlowOf flow field
  /-- The height is proper. -/
  tendsto_abs : Tendsto (fun x => |height x|) (cocompact M) atTop
  /-- The height increases along the field near the ends. -/
  pos : ∀ᶠ x in cocompact M, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) height x (field x)

namespace Ends

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (E : Ends n M)

/-- The filter of the upper end. -/
def top : Filter M := cocompact M ⊓ 𝓟 {x | 0 < E.height x}

/-- The filter of the lower end. -/
def bot : Filter M := cocompact M ⊓ 𝓟 {x | E.height x < 0}

/-- A function tame at the ends: it tends to the two infinities and increases along the standard
field outside a compact set. -/
structure IsTame (f : M → ℝ) : Prop where
  /-- It tends to `+∞` at the upper end. -/
  tendsto_top : Tendsto f E.top atTop
  /-- It tends to `-∞` at the lower end. -/
  tendsto_bot : Tendsto f E.bot atBot
  /-- It increases along the standard field near the ends. -/
  pos : ∀ᶠ x in cocompact M, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (E.field x)

/-- A field which is the standard one outside a compact set. -/
def IsStdField (X : M → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ᶠ x in cocompact M, X x = E.field x

/-- A cut with the signs of the two ends outside a compact set. -/
structure IsStdCut (h : M → ℝ) : Prop where
  /-- It is positive near the upper end. -/
  pos : ∀ᶠ x in E.top, 0 < h x
  /-- It is negative near the lower end. -/
  neg : ∀ᶠ x in E.bot, h x < 0

/-- A tame Morse function. -/
structure IsMorse (f : M → ℝ) : Prop where
  /-- It is a Morse function. -/
  isMorse : IsMorseFunction (𝓡 n) f
  /-- It is tame. -/
  isTame : E.IsTame f

/-- A standard pseudo-gradient. -/
structure IsGradient (f : M → ℝ) (X : M → EuclideanSpace ℝ (Fin n)) : Prop where
  /-- It is a pseudo-gradient. -/
  pseudo : IsPseudoGradient f X
  /-- It is standard near the ends. -/
  std : E.IsStdField X

/-- Outside a compact set a point is near one of the two ends. -/
theorem eventually_cocompact_iff {p : M → Prop} :
    (∀ᶠ x in cocompact M, p x) ↔ (∀ᶠ x in E.top, p x) ∧ ∀ᶠ x in E.bot, p x := by
  refine ⟨fun h => ⟨h.filter_mono inf_le_left, h.filter_mono inf_le_left⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  filter_upwards [eventually_inf_principal.1 h₁, eventually_inf_principal.1 h₂,
    E.tendsto_abs.eventually_gt_atTop 0] with x h₁ h₂ h₀
  rcases lt_trichotomy (E.height x) 0 with hlt | heq | hgt
  · exact h₂ hlt
  · simp [heq] at h₀
  · exact h₁ hgt

/-- The height is tame. -/
theorem isTame_height : E.IsTame E.height where
  tendsto_top := by
    refine (E.tendsto_abs.mono_left inf_le_left).congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with x (hx : 0 < E.height x)
    exact abs_of_pos hx
  tendsto_bot := by
    refine (tendsto_neg_atTop_atBot.comp (E.tendsto_abs.mono_left inf_le_left)).congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with x (hx : E.height x < 0)
    simp [abs_of_neg hx]
  pos := E.pos

/-- The standard field is standard. -/
theorem isStdField_field : E.IsStdField E.field := Eventually.of_forall fun _ => rfl

variable {E} {f g : M → ℝ} {X Y : M → EuclideanSpace ℝ (Fin n)}

namespace IsTame

/-- A tame function is proper. -/
theorem tendsto_abs (hf : E.IsTame f) : Tendsto (fun x => |f x|) (cocompact M) atTop :=
  tendsto_atTop.2 fun c => E.eventually_cocompact_iff.2
    ⟨(hf.tendsto_top.eventually_ge_atTop c).mono fun _ h => h.trans (le_abs_self _),
      (hf.tendsto_bot.eventually_le_atBot (-c)).mono fun x h =>
        (le_neg.1 h).trans (neg_le_abs (f x))⟩

/-- The strips of a tame function are compact. -/
theorem isCompact_preimage_Icc (hf : E.IsTame f) (hc : Continuous f) (a b : ℝ) :
    IsCompact (f ⁻¹' Icc a b) := by
  obtain ⟨K, hK, hKf⟩ :=
    mem_cocompact.1 (hf.tendsto_abs.eventually_gt_atTop (max |a| |b|))
  refine hK.of_isClosed_subset (isClosed_Icc.preimage hc) fun x hx => by_contra fun h => ?_
  exact (hKf h).not_ge (abs_le_max_abs_abs hx.1 hx.2)

/-- A function equal to a tame one outside a compact set is tame. -/
theorem congr [R1Space M] (hf : E.IsTame f) (h : ∀ᶠ x in cocompact M, g x = f x) :
    E.IsTame g where
  tendsto_top := hf.tendsto_top.congr' ((h.filter_mono inf_le_left).mono fun _ e => e.symm)
  tendsto_bot := hf.tendsto_bot.congr' ((h.filter_mono inf_le_left).mono fun _ e => e.symm)
  pos := by
    obtain ⟨K, hK, hKe⟩ := mem_cocompact.1 h
    filter_upwards [hf.pos, hK.closure.compl_mem_cocompact] with x hx hxK
    have he : g =ᶠ[𝓝 x] f :=
      eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hxK)
        fun y hy => hKe fun hyK => hy (subset_closure hyK)
    rw [differential, he.mfderiv_eq]
    exact hx

/-- The cut at any level of a tame function is standard. -/
theorem isStdCut_sub_const (hf : E.IsTame f) (c : ℝ) : E.IsStdCut fun x => f x - c :=
  ⟨(hf.tendsto_top.eventually_gt_atTop c).mono fun _ h => sub_pos.2 h,
    (hf.tendsto_bot.eventually_lt_atBot c).mono fun _ h => sub_neg.2 h⟩

end IsTame

/-- The level of a standard cut is compact. -/
theorem IsStdCut.isCompact_level {h : M → ℝ} (hh : E.IsStdCut h) (hc : Continuous h) :
    IsCompact {x | h x = 0} := by
  have hne : ∀ᶠ x in cocompact M, h x ≠ 0 :=
    E.eventually_cocompact_iff.2 ⟨hh.pos.mono fun _ h => h.ne', hh.neg.mono fun _ h => h.ne⟩
  obtain ⟨K, hK, hKh⟩ := mem_cocompact.1 hne
  exact hK.of_isClosed_subset (isClosed_eq hc continuous_const)
    fun x hx => by_contra fun hxK => hKh hxK hx

/-- Standard fields form a convex set. -/
theorem IsStdField.convexComb (hX : E.IsStdField X) (hY : E.IsStdField Y) (u : ℝ) :
    E.IsStdField fun x => (1 - u) • X x + u • Y x := by
  filter_upwards [hX, hY] with x h₁ h₂
  rw [h₁, h₂, ← add_smul, sub_add_cancel, one_smul]

/-- The zeros of a pseudo-gradient of a tame function lie in a compact set. -/
theorem IsTame.eventually_not_isCriticalPoint (hf : E.IsTame f) :
    ∀ᶠ x in cocompact M, ¬IsCriticalPoint (𝓡 n) f x :=
  hf.pos.mono fun x hx hc => by
    simp only [differential, hc.2] at hx
    exact lt_irrefl (0 : ℝ) hx

/-- A tame Morse function has finitely many critical points. -/
theorem IsMorse.finite_setOf_isCriticalPoint (hf : E.IsMorse f) :
    {x | IsCriticalPoint (𝓡 n) f x}.Finite := by
  obtain ⟨K, hK, hKf⟩ := mem_cocompact.1 hf.isTame.eventually_not_isCriticalPoint
  have hsub : {x | IsCriticalPoint (𝓡 n) f x} ⊆ K :=
    fun x hx => by_contra fun hxK => hKf hxK hx
  by_contra hinf
  obtain ⟨x, -, hx⟩ := (Set.not_finite.1 hinf).exists_accPt_of_subset_isCompact hK hsub
  have hfr : ∃ᶠ y in 𝓝[≠] x, IsCriticalPoint (𝓡 n) f y := accPt_iff_frequently_nhdsNE.1 hx
  by_cases hcrit : IsCriticalPoint (𝓡 n) f x
  · obtain ⟨y, hy, hy'⟩ := (hfr.and_eventually
      ((hf.isMorse.2 x hcrit).eventually_not_isCriticalPoint hf.isMorse.1)).exists
    exact hy' hy
  · have hev := Canon.eventually_not_isCriticalPoint
      (F := fun (_ : ℝ) => f) (p := 0) (hf.isMorse.1.comp contMDiff_snd)
      BoundarylessManifold.isInteriorPoint hcrit
    obtain ⟨y, hy, hy'⟩ := (hfr.and_eventually
      ((((Continuous.prodMk_right (0 : ℝ)).tendsto x).eventually hev).filter_mono
        nhdsWithin_le_nhds)).exists
    exact hy' hy

/-- The zeros of a standard pseudo-gradient of a tame Morse function are finitely many. -/
theorem IsGradient.finite_setOf_eq_zero (hX : E.IsGradient f X) (hf : E.IsMorse f) :
    {x | X x = 0}.Finite := by
  simpa only [hX.pseudo.eq_zero_iff] using hf.finite_setOf_isCriticalPoint

end Ends

end HandleCalculus

end
