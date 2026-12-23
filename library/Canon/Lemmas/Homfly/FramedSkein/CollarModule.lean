/-
Gluing into a collar makes the framed HOMFLYPT skein of a manifold a module.
-/
import Canon.Homfly.FramedCollarAction
import Canon.Lemmas.Skein.StackIsotopy

/-!
# The skein of a manifold as a module over the skein algebra of a boundary surface

Along an end collar `e : F × ℝ → M` the empty link of `F × ℝ` acts by the identity and a stack
acts by the composite: in a stack glued into the collar, outside a link of `M`, the three layers
are moved along the collar to three layers glued one after the other, their bounds on the heights
moving along.

## Main results

* `Homfly.FramedSkein.collarAction_map_one`, `Homfly.FramedSkein.collarAction_map_mul`: the laws.
* `Homfly.FramedSkein.exists_algHom_collarAction`: the collar action is a homomorphism of
  algebras.
-/

noncomputable section

namespace Homfly.FramedSkein

open scoped Manifold ContDiff
open Skein Set Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M} {e : F × ℝ → M}
  {R : Type*} [CommRing R] (a z δ : R)

omit [T2Space M] [T2Space F] in
/-- A link pushed along a collar by the squeeze profile has the class of the link. -/
theorem mk_collar_shrink (h : IsCollarOfEnd oF o e) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I' b) (hb' : IsBandFamily I' fun i p => Collar.shrink e (b i p)) :
    mk o a z δ (fun i p => Collar.shrink e (b i p)) hb' = mk o a z δ b hb := by
  set Φ : ℝ → ℝ → ℝ := Height.mix Collar.squeeze id with hΦ
  have hid : ∀ u t : ℝ, t ≤ 0 → Φ u t = t := fun u t ht => by
    simp only [hΦ, Height.mix, Collar.squeeze_of_nonpos ht, id]
    ring
  have hsq : Differentiable ℝ Collar.squeeze := Collar.contDiff_squeeze.differentiable (by simp)
  refine mk_congr _ _ _ _ (Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u i p => Collar.push e (Φ u) (b i p), Equiv.refl _, fun _ => 1,
      fun i => (Collar.contMDiff_push_family h.1 h.2.1 h.2.2.2 (Φ := fun q => Φ q.1 q.2)
        (Height.contDiff_mix Collar.contDiff_squeeze contDiff_id) hid).comp
          ((contDiff_fst.contMDiff).prodMk ((hb.1 i).comp contDiff_snd.contMDiff)),
      fun u _ => hb.comp_of_preserves
        (Collar.contMDiff_push h.1 h.2.1 h.2.2.2
          (Height.contDiff_mix_apply Collar.contDiff_squeeze contDiff_id u) (hid u))
        (Collar.injective_push h.2.1
          (Height.injective_mix hsq differentiable_id Collar.deriv_squeeze_pos
            Height.deriv_id_pos u))
        (Collar.preserves_push h.1 h.2.1 h.2.2.1 h.2.2.2
          (Height.contDiff_mix_apply Collar.contDiff_squeeze contDiff_id u)
          (Height.deriv_mix_pos hsq differentiable_id Collar.deriv_squeeze_pos
            Height.deriv_id_pos u) (hid u)),
      fun _ => abs_one, ?_, fun i s t => ?_⟩))
  · funext i p
    simp only [hΦ, show Height.mix Collar.squeeze id 0 = Collar.squeeze from
      funext fun t => Height.mix_zero _ _ t]
    rfl
  · simp only [hΦ, Equiv.refl_apply, one_mul, show Height.mix Collar.squeeze id 1 = id from
      funext fun t => Height.mix_one _ _ t, Collar.push_id h.2.1, id]

omit [T2Space F] in
/-- The value of the collar action on the classes of two links. -/
theorem collarAction_apply_mk (h : IsCollarOfEnd oF o e) {n m : ℕ} (b : Fin n → ℝ × ℝ → F × ℝ)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (b' : Fin m → ℝ × ℝ → M) (hb' : IsBandFamily I' b') :
    ∃ hc, collarAction a z δ h (mk (thickenedOrientation oF) a z δ b hb) (mk o a z δ b' hb') =
      mk o a z δ
        (Fin.append (fun i p => Collar.outer e (b i p)) fun i p => Collar.shrink e (b' i p)) hc :=
  ⟨_, pushUnion_mk (j := Collar.outer e) (j' := Collar.shrink e) a z δ _ _ _ _ _ _ _ b hb b' hb'⟩

omit [T2Space F] [T2Space M] in
/-- A stack glued into a collar outside a link is isotopic to its layers glued one after the
other. -/
theorem mk_collar_stack (h : IsCollarOfEnd oF o e) {n₁ n₂ n₃ : ℕ}
    {b₁ : Fin n₁ → ℝ × ℝ → F × ℝ} (hb₁ : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b₁)
    {b₂ : Fin n₂ → ℝ × ℝ → F × ℝ} (hb₂ : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b₂)
    {b₃ : Fin n₃ → ℝ × ℝ → M} (hb₃ : IsBandFamily I' b₃)
    {hc : IsBandFamily I' (Fin.append
      (fun i p => Collar.outer e (Fin.append (fun i p => ((b₁ i p).1, Height.up (b₁ i p).2))
        (fun i p => ((b₂ i p).1, Height.down (b₂ i p).2)) i p))
      fun i p => Collar.shrink e (b₃ i p))}
    {hd : IsBandFamily I' (Fin.append (fun i p => Collar.outer e (b₁ i p))
      fun i p => Collar.shrink e (Fin.append (fun i p => Collar.outer e (b₂ i p))
        (fun i p => Collar.shrink e (b₃ i p)) i p))} :
    OrientedLinkClass.mk _ hc = OrientedLinkClass.mk _ hd := by
  obtain ⟨he, hinj, ho, hcl⟩ := h
  have hl : Differentiable ℝ Collar.lift := Collar.contDiff_lift.differentiable (by simp)
  have hs : Differentiable ℝ Collar.squeeze := Collar.contDiff_squeeze.differentiable (by simp)
  set T₀ : ℝ → ℝ := fun t => Collar.lift (Height.up t)
  set M₀ : ℝ → ℝ := fun t => Collar.lift (Height.down t)
  set M₁ : ℝ → ℝ := fun t => Collar.squeeze (Collar.lift t)
  set B₁ : ℝ → ℝ := fun t => Collar.squeeze (Collar.squeeze t)
  have cT₀ : ContDiff ℝ ∞ T₀ := Collar.contDiff_lift.comp Height.contDiff_up
  have cM₀ : ContDiff ℝ ∞ M₀ := Collar.contDiff_lift.comp Height.contDiff_down
  have cM₁ : ContDiff ℝ ∞ M₁ := Collar.contDiff_squeeze.comp Collar.contDiff_lift
  have cB₁ : ContDiff ℝ ∞ B₁ := Collar.contDiff_squeeze.comp Collar.contDiff_squeeze
  have dT₀ : ∀ t, 0 < deriv T₀ t :=
    Collar.deriv_comp_pos hl Height.differentiable_up Collar.deriv_lift_pos Height.deriv_up_pos
  have dM₀ : ∀ t, 0 < deriv M₀ t :=
    Collar.deriv_comp_pos hl Height.differentiable_down Collar.deriv_lift_pos
      Height.deriv_down_pos
  have dM₁ : ∀ t, 0 < deriv M₁ t :=
    Collar.deriv_comp_pos hs hl Collar.deriv_squeeze_pos Collar.deriv_lift_pos
  have dB₁ : ∀ t, 0 < deriv B₁ t :=
    Collar.deriv_comp_pos hs hs Collar.deriv_squeeze_pos Collar.deriv_squeeze_pos
  have dT := Height.deriv_mix_pos (cT₀.differentiable (by simp)) hl dT₀ Collar.deriv_lift_pos
  have dM := Height.deriv_mix_pos (cM₀.differentiable (by simp)) (cM₁.differentiable (by simp))
    dM₀ dM₁
  have dB := Height.deriv_mix_pos hs (cB₁.differentiable (by simp)) Collar.deriv_squeeze_pos dB₁
  have hid : ∀ u t : ℝ, t ≤ 0 → Height.mix Collar.squeeze B₁ u t = t := fun u t ht => by
    simp only [Height.mix, B₁, Collar.squeeze_of_nonpos ht]
    ring
  -- the three layers are separated by moving bounds
  have hT : ∀ u t, (1 - Real.smoothTransition u) * 2 + Real.smoothTransition u * 1 <
      Height.mix T₀ Collar.lift u t := fun u t => by
    refine Height.lt_mix (h₀ := T₀) (h₁ := Collar.lift) ?_ (Collar.one_lt_lift t) u
    have := Real.one_lt_exp_iff.2 (Height.up_pos t)
    simp only [T₀, Collar.lift]
    linarith
  have hM : ∀ u t, Height.mix M₀ M₁ u t <
      (1 - Real.smoothTransition u) * 2 + Real.smoothTransition u * 1 := fun u t => by
    refine Height.mix_lt (h₀ := M₀) (h₁ := M₁) ?_ (Collar.squeeze_lt_one _) u
    have := Real.exp_lt_one_iff.2 (Height.down_neg t)
    simp only [M₀, Collar.lift]
    linarith
  have hM' : ∀ u t, (1 - Real.smoothTransition u) * 1 + Real.smoothTransition u *
      Collar.squeeze 1 < Height.mix M₀ M₁ u t := fun u t =>
    Height.lt_mix (h₀ := M₀) (h₁ := M₁) (Collar.one_lt_lift _)
      (Collar.strictMono_squeeze (Collar.one_lt_lift t)) u
  have hB : ∀ u t, Height.mix Collar.squeeze B₁ u t <
      (1 - Real.smoothTransition u) * 1 + Real.smoothTransition u * Collar.squeeze 1 :=
    fun u t => Height.mix_lt (h₀ := Collar.squeeze) (h₁ := B₁) (Collar.squeeze_lt_one t)
      (Collar.strictMono_squeeze (Collar.squeeze_lt_one t)) u
  let G₁ : ℝ → Fin n₁ → ℝ × ℝ → M := fun u i p =>
    e ((b₁ i p).1, Height.mix T₀ Collar.lift u (b₁ i p).2)
  let G₂ : ℝ → Fin n₂ → ℝ × ℝ → M := fun u i p =>
    e ((b₂ i p).1, Height.mix M₀ M₁ u (b₂ i p).2)
  let G₃ : ℝ → Fin n₃ → ℝ × ℝ → M := fun u i p =>
    Collar.push e (Height.mix Collar.squeeze B₁ u) (b₃ i p)
  refine Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u => Fin.append (Fin.append (G₁ u) (G₂ u)) (G₃ u), finCongr (Nat.add_assoc _ _ _),
      fun _ => 1,
      contMDiff_append_family (G := fun u => Fin.append (G₁ u) (G₂ u)) (G' := G₃)
        (contMDiff_append_family (G := G₁) (G' := G₂)
          (fun i => he.contMDiff.comp (Height.contMDiff_family_vector
            (Height.contDiff_mix cT₀ Collar.contDiff_lift)
            (Skein.contMDiff_const_family (hb₁.1 i))))
          fun i => he.contMDiff.comp (Height.contMDiff_family_vector
            (Height.contDiff_mix cM₀ cM₁) (Skein.contMDiff_const_family (hb₂.1 i))))
        fun i => (Collar.contMDiff_push_family he hinj hcl
          (Φ := fun q => Height.mix Collar.squeeze B₁ q.1 q.2)
          (Height.contDiff_mix Collar.contDiff_squeeze cB₁) hid).comp
            ((contDiff_fst.contMDiff).prodMk ((hb₃.1 i).comp contDiff_snd.contMDiff)),
      fun u _ => ?_, fun _ => abs_one, ?_, fun i s t => ?_⟩)
  · have f₁ : IsBandFamily I' (G₁ u) := hb₁.comp_of_preserves
      (Collar.contMDiff_level he.contMDiff (Height.contDiff_mix_apply cT₀ Collar.contDiff_lift u))
      (Collar.injective_level hinj (dT u))
      (Collar.preserves_level he.contMDiff ho
        (Height.contDiff_mix_apply cT₀ Collar.contDiff_lift u) (dT u))
    have f₂ : IsBandFamily I' (G₂ u) := hb₂.comp_of_preserves
      (Collar.contMDiff_level he.contMDiff (Height.contDiff_mix_apply cM₀ cM₁ u))
      (Collar.injective_level hinj (dM u))
      (Collar.preserves_level he.contMDiff ho (Height.contDiff_mix_apply cM₀ cM₁ u) (dM u))
    have f₃ : IsBandFamily I' (G₃ u) := hb₃.comp_of_preserves
      (Collar.contMDiff_push he hinj hcl
        (Height.contDiff_mix_apply Collar.contDiff_squeeze cB₁ u) (hid u))
      (Collar.injective_push hinj (Height.injective_of_deriv_pos (dB u)))
      (Collar.preserves_push he hinj ho hcl
        (Height.contDiff_mix_apply Collar.contDiff_squeeze cB₁ u) (dB u) (hid u))
    have h12 : Disjoint (bandSet (G₁ u)) (bandSet (G₂ u)) := by
      refine Set.disjoint_left.2 fun x ⟨i, s, t, _, hx⟩ ⟨j, s', t', _, hy⟩ => ?_
      have h' := congrArg Prod.snd (hinj (hx.trans hy.symm))
      exact ((hM u (b₂ j (s', t')).2).trans (hT u (b₁ i (s, t)).2)).ne' h'
    have hsep : ∀ {k : ℕ} (G : Fin k → ℝ × ℝ → F × ℝ) (φ : ℝ → ℝ),
        (∀ t, (1 - Real.smoothTransition u) * 1 + Real.smoothTransition u * Collar.squeeze 1 ≤
          φ t) → Disjoint (bandSet fun i p => e ((G i p).1, φ (G i p).2)) (bandSet (G₃ u)) := by
      intro k G φ hφ
      refine (((Collar.disjoint_range_push hinj (hB u)).mono_right
        (Collar.range_level_subset (e := e) (h := φ)
          (S := {r | (1 - Real.smoothTransition u) * 1 +
            Real.smoothTransition u * Collar.squeeze 1 ≤ r}) hφ)).symm).mono ?_ ?_
      · rintro x ⟨i, s, t, _, rfl⟩
        exact ⟨_, rfl⟩
      · rintro x ⟨i, s, t, _, rfl⟩
        exact ⟨_, rfl⟩
    refine (f₁.append f₂ h12).append f₃ ?_
    rw [bandSet_append, Set.disjoint_union_left]
    exact ⟨hsep b₁ _ fun t => (hM' u t).le.trans ((hM u t).le.trans (hT u t).le),
      hsep b₂ _ fun t => (hM' u t).le⟩
  · funext i p
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases <;>
        simp [G₁, G₂, T₀, M₀, Height.mix_zero, Collar.outer]
    | right i =>
      simp only [G₃, Fin.append_right, Collar.shrink,
        show Height.mix Collar.squeeze B₁ 0 = Collar.squeeze from
          funext fun t => Height.mix_zero _ _ t]
  · simp only [one_mul]
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i =>
        rw [show finCongr (Nat.add_assoc n₁ n₂ n₃) (Fin.castAdd n₃ (Fin.castAdd n₂ i)) =
          Fin.castAdd (n₂ + n₃) i from Fin.ext rfl]
        simp [G₁, Height.mix_one, Collar.outer]
      | right i =>
        rw [show finCongr (Nat.add_assoc n₁ n₂ n₃) (Fin.castAdd n₃ (Fin.natAdd n₁ i)) =
          Fin.natAdd n₁ (Fin.castAdd n₃ i) from Fin.ext rfl]
        simp [G₂, M₁, Height.mix_one, Collar.outer, Collar.shrink, Collar.push_apply hinj]
    | right i =>
      rw [show finCongr (Nat.add_assoc n₁ n₂ n₃) (Fin.natAdd (n₁ + n₂) i) =
        Fin.natAdd n₁ (Fin.natAdd n₂ i) from Fin.ext (Nat.add_assoc _ _ _)]
      simp only [G₃, Fin.append_right, Collar.shrink, Collar.push_push hinj,
        show Height.mix Collar.squeeze B₁ 1 = B₁ from funext fun t => Height.mix_one _ _ t]
      rfl

/-- The empty link of the surface acts by the identity. -/
theorem collarAction_map_one (h : IsCollarOfEnd oF o e) : collarAction a z δ h 1 = 1 := by
  refine hom_ext fun n b hb => ?_
  rw [show (1 : FramedSkeinAlgebra oF a z δ) = mk _ a z δ Fin.elim0 (IsBandFamily.of_fin_zero _)
    from rfl, Module.End.one_apply,
    (collarAction_apply_mk a z δ h Fin.elim0 (IsBandFamily.of_fin_zero _) b hb).choose_spec]
  have hb' : IsBandFamily I' fun i p => Collar.shrink e (b i p) :=
    hb.comp_of_preserves (Collar.contMDiff_shrink h.1 h.2.1 h.2.2.2)
      (Collar.injective_shrink h.2.1) (Collar.preserves_shrink h.1 h.2.1 h.2.2.1 h.2.2.2)
  refine (mk_congr _ _ _ _ ?_).trans (mk_collar_shrink a z δ h hb hb')
  exact OrientedLinkClass.mk_eq_of_reindex _ hb' (finCongr (Nat.zero_add n)) fun i => by
    induction i using Fin.addCases with
    | left i => exact i.elim0
    | right i =>
      rw [Fin.append_right]
      exact congrArg (fun k p => Collar.shrink e (b k p)) (Fin.ext (by simp))

/-- A stack of two links acts by the composite: the upper one is glued last. -/
theorem collarAction_map_mul (h : IsCollarOfEnd oF o e) (x y : FramedSkeinAlgebra oF a z δ) :
    collarAction a z δ h (x * y) = collarAction a z δ h x * collarAction a z δ h y := by
  have key : (LinearMap.llcomp R _ _ _ (collarAction a z δ h)).comp
        (FramedSkeinAlgebra.mul oF a z δ) =
      ((LinearMap.mul R (Module.End R (FramedSkein o a z δ))).comp
        (collarAction a z δ h)).compl₂ (collarAction a z δ h) := by
    refine hom_ext fun n₁ b₁ hb₁ => hom_ext fun n₂ b₂ hb₂ => hom_ext fun n₃ b₃ hb₃ => ?_
    simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.compl₂_apply,
      LinearMap.mul_apply', Module.End.mul_apply, FramedSkeinAlgebra.mul_mk]
    rw [(collarAction_apply_mk a z δ h _ (hb₁.stack hb₂) b₃ hb₃).choose_spec,
      (collarAction_apply_mk a z δ h b₂ hb₂ b₃ hb₃).choose_spec,
      (collarAction_apply_mk a z δ h b₁ hb₁ _ _).choose_spec]
    exact mk_congr _ _ _ _ (mk_collar_stack h hb₁ hb₂ hb₃)
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

omit [T2Space F] in
/-- The action on the empty link is the map induced by the collar. -/
theorem collarAction_apply_one_mk (h : IsCollarOfEnd oF o e)
    {n : ℕ} (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (b₀ : Fin 0 → ℝ × ℝ → M) (hb₀ : IsBandFamily I' b₀) :
    collarAction a z δ h (mk (thickenedOrientation oF) a z δ b hb) (mk o a z δ b₀ hb₀) =
      map (o := thickenedOrientation oF) a z δ h.1.contMDiff h.2.1 h.2.2.1
        (mk (thickenedOrientation oF) a z δ b hb) := by
  rw [(collarAction_apply_mk a z δ h b hb b₀ hb₀).choose_spec, map_mk]
  have hb' : IsBandFamily I' fun i p => Collar.outer e (b i p) :=
    hb.comp_of_preserves (Collar.contMDiff_level h.1.contMDiff Collar.contDiff_lift)
      (Collar.injective_level h.2.1 Collar.deriv_lift_pos)
      (Collar.preserves_level h.1.contMDiff h.2.2.1 Collar.contDiff_lift Collar.deriv_lift_pos)
  refine (mk_congr _ _ _ _ (b' := fun i p => Collar.outer e (b i p)) (hb' := hb')
    (OrientedLinkClass.mk_eq_of_reindex _ _ (finCongr (Nat.add_zero n)) fun i => ?_)).trans
    (mk_congr _ _ _ _ (Quotient.sound (Relation.EqvGen.rel _ _
      ⟨fun u i p => e ((b i p).1, Height.mix Collar.lift id u (b i p).2), Equiv.refl _, fun _ => 1,
        fun i => ?_, fun u _ => ?_, fun _ => abs_one, ?_, fun i s t => ?_⟩)))
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      rfl
    | right i => exact i.elim0
  · have hp := (hb.1 i).comp
      (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (n := ∞)).contMDiff
    exact h.1.contMDiff.comp ((contMDiff_fst.comp hp).prodMk
      ((Height.contDiff_mix Collar.contDiff_lift contDiff_id).contMDiff.comp
        (contDiff_fst.contMDiff.prodMk_space (contMDiff_snd.comp hp))))
  · have hd := Height.deriv_mix_pos (Collar.contDiff_lift.differentiable (by simp))
      differentiable_id Collar.deriv_lift_pos Height.deriv_id_pos u
    exact hb.comp_of_preserves
      (Collar.contMDiff_level h.1.contMDiff
        (Height.contDiff_mix_apply Collar.contDiff_lift contDiff_id u))
      (Collar.injective_level h.2.1 hd)
      (Collar.preserves_level h.1.contMDiff h.2.2.1
        (Height.contDiff_mix_apply Collar.contDiff_lift contDiff_id u) hd)
  · funext i p
    simp [Height.mix_zero, Collar.outer]
  · simp [Height.mix_one]

/-- **The collar action is a homomorphism of algebras.** -/
theorem exists_algHom_collarAction (h : IsCollarOfEnd oF o e) :
    ∃ ρ : FramedSkeinAlgebra oF a z δ →ₐ[R] Module.End R (FramedSkein o a z δ),
      ρ.toLinearMap = collarAction a z δ h :=
  ⟨AlgHom.ofLinearMap (collarAction a z δ h) (collarAction_map_one a z δ h)
    (collarAction_map_mul a z δ h), rfl⟩

end Homfly.FramedSkein

end
