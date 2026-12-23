/-
Gluing into a collar as the union of links.
-/
import Canon.Lemmas.Homfly.FramedSkein.CollarModule
import Canon.Lemmas.Skein.CollarAction

/-!
# Gluing framed HOMFLYPT skeins into a collar as the union of links

A framed link in the part of an end collar above the height `1` acts on a framed link of the
manifold off that part by the union of the two links, and this determines the action.

## Main result

* `Homfly.FramedSkein.eq_collarAction_iff`
-/

noncomputable section

namespace Homfly.FramedSkein

open scoped Manifold ContDiff
open Skein Set Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M} {e : F × ℝ → M}
  {R : Type*} [CommRing R] (a z δ : R)

/-- **Gluing into a collar is the union of links.**  The action along a collar is the only linear
map for which a link `L` in the part of the collar above the height `1` takes each link `L'` off
this part to the union of `L` and `L'`. -/
theorem eq_collarAction_iff (h : IsCollarOfEnd oF o e)
    {T : FramedSkein (thickenedOrientation oF) a z δ →ₗ[R] Module.End R (FramedSkein o a z δ)} :
    T = collarAction a z δ h ↔ ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (b' : Fin m → ℝ × ℝ → M)
      (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hb' : IsBandFamily I' b'),
      (∀ i p, 1 < (b i p).2) → (∀ i p q, b' i p = e q → q.2 < 1) →
        ∃ hc, T (mk (thickenedOrientation oF) a z δ b hb) (mk o a z δ b' hb') =
          mk o a z δ (Fin.append (fun i p => e (b i p)) b') hc := by
  have hid : ∀ u t : ℝ, t ≤ 0 → Height.mix Collar.squeeze id u t = t := fun u t ht => by
    rw [Height.mix, Collar.squeeze_of_nonpos ht]
    simp only [id]
    ring
  have hl := fun u => Height.deriv_mix_pos (Collar.contDiff_lift.differentiable (by simp))
    differentiable_id Collar.deriv_lift_pos Height.deriv_id_pos u
  have hs := fun u => Height.deriv_mix_pos (Collar.contDiff_squeeze.differentiable (by simp))
    differentiable_id Collar.deriv_squeeze_pos Height.deriv_id_pos u
  constructor
  · rintro rfl n m b b' hb hb' h1 h2
    let G₁ : ℝ → Fin n → ℝ × ℝ → M := fun u i p =>
      e ((b i p).1, Height.mix Collar.lift id u (b i p).2)
    let G₂ : ℝ → Fin m → ℝ × ℝ → M := fun u i p =>
      Collar.push e (Height.mix Collar.squeeze id u) (b' i p)
    have hG : ∀ u, IsBandFamily I' (Fin.append (G₁ u) (G₂ u)) := fun u => by
      refine (hb.comp_of_preserves (Collar.contMDiff_level h.1.contMDiff
        (Height.contDiff_mix_apply Collar.contDiff_lift contDiff_id u))
        (Collar.injective_level h.2.1 (hl u)) (Collar.preserves_level h.1.contMDiff h.2.2.1
          (Height.contDiff_mix_apply Collar.contDiff_lift contDiff_id u) (hl u))).append
        (hb'.comp_of_preserves (Collar.contMDiff_push h.1 h.2.1 h.2.2.2
          (Height.contDiff_mix_apply Collar.contDiff_squeeze contDiff_id u) (hid u))
        (Collar.injective_push h.2.1 (Height.injective_of_deriv_pos (hs u)))
        (Collar.preserves_push h.1 h.2.1 h.2.2.1 h.2.2.2
          (Height.contDiff_mix_apply Collar.contDiff_squeeze contDiff_id u) (hs u) (hid u))) ?_
      refine disjoint_left.2 ?_
      rintro _ ⟨i, s, t, -, rfl⟩ ⟨j, s', t', -, hx⟩
      change Collar.push e _ (b' j (s', t')) = _ at hx
      by_cases hr : b' j (s', t') ∈ range e
      · obtain ⟨q, hq⟩ := hr
        rw [← hq, Collar.push_apply h.2.1] at hx
        have h3 := congrArg Prod.snd (h.2.1 hx)
        have h4 := Height.lt_mix (h₀ := Collar.lift) (h₁ := id) (Collar.one_lt_lift _)
          (h1 i (s, t)) u
        have h5 := Height.mix_lt (h₀ := Collar.squeeze) (h₁ := id) (Collar.squeeze_lt_one _)
          (h2 j (s', t') q hq.symm) u
        simp only at h3
        linarith
      · rw [Collar.push_of_notMem_range hr] at hx
        exact hr ⟨_, hx.symm⟩
    have hG1 : Fin.append (G₁ 1) (G₂ 1) = Fin.append (fun i p => e (b i p)) b' :=
      congrArg₂ Fin.append (funext₂ fun i p => by simp [G₁, Height.mix_one]) (funext₂ fun i p => by
        simp only [G₂, show Height.mix Collar.squeeze id 1 = id from
          funext fun t => Height.mix_one _ _ t, Collar.push_id h.2.1, id])
    have hG0 : Fin.append (G₁ 0) (G₂ 0) =
        Fin.append (fun i p => Collar.outer e (b i p)) fun i p => Collar.shrink e (b' i p) :=
      congrArg₂ Fin.append (funext₂ fun i p => by simp [G₁, Height.mix_zero, Collar.outer])
        (funext₂ fun i p => by simp only [G₂, Collar.shrink,
          show Height.mix Collar.squeeze id 0 = Collar.squeeze from
            funext fun t => Height.mix_zero _ _ t])
    refine ⟨hG1 ▸ hG 1, (collarAction_apply_mk a z δ h b hb b' hb').choose_spec.trans
      (mk_congr _ _ _ _ (Quotient.sound (Relation.EqvGen.rel _ _
        ⟨fun u => Fin.append (G₁ u) (G₂ u), Equiv.refl _, fun _ => 1, contMDiff_append_family
          (fun i => h.1.contMDiff.comp (Height.contMDiff_family_vector
            (Height.contDiff_mix Collar.contDiff_lift contDiff_id)
            (Skein.contMDiff_const_family (hb.1 i))))
          (fun i => (Collar.contMDiff_push_family h.1 h.2.1 h.2.2.2
            (Φ := fun q => Height.mix Collar.squeeze id q.1 q.2)
            (Height.contDiff_mix Collar.contDiff_squeeze contDiff_id) hid).comp
              ((contDiff_fst.contMDiff).prodMk ((hb'.1 i).comp contDiff_snd.contMDiff))),
          fun u _ => hG u, fun _ => abs_one, hG0, fun i s t => by
            rw [one_mul]
            exact congrFun (congrFun hG1 i) (s, t)⟩)))⟩
  · intro hT
    have : T2Space (F × ℝ) := .of_injective_continuous h.2.1 h.1.contMDiff.continuous
    refine hom_ext fun n b hb => hom_ext fun m b' hb' => ?_
    have hb₁ : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i p => Collar.outer id (b i p) :=
      hb.comp_of_preserves (Collar.contMDiff_level contMDiff_id Collar.contDiff_lift)
        (Collar.injective_level injective_id Collar.deriv_lift_pos)
        (Collar.preserves_level contMDiff_id (isCollarOfEnd_id oF).2.2.1 Collar.contDiff_lift
          Collar.deriv_lift_pos)
    have hb₂ : IsBandFamily I' fun i p => Collar.shrink e (b' i p) :=
      hb'.comp_of_preserves (Collar.contMDiff_shrink h.1 h.2.1 h.2.2.2)
        (Collar.injective_shrink h.2.1) (Collar.preserves_shrink h.1 h.2.1 h.2.2.1 h.2.2.2)
    have h1 : mk (thickenedOrientation oF) a z δ b hb =
        mk (thickenedOrientation oF) a z δ _ hb₁ := by
      have h2 := collarAction_apply_one_mk a z δ (isCollarOfEnd_id oF) b hb Fin.elim0
        (IsBandFamily.of_fin_zero _)
      rw [(collarAction_apply_mk a z δ (isCollarOfEnd_id oF) b hb Fin.elim0
        (IsBandFamily.of_fin_zero _)).choose_spec, map_mk] at h2
      refine h2.symm.trans (mk_congr _ _ _ _ (OrientedLinkClass.mk_eq_of_reindex _ _
        (finCongr (Nat.add_zero n)) fun i => ?_))
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        rfl
      | right i => exact i.elim0
    obtain ⟨hc, h2⟩ := hT n m _ _ hb₁ hb₂ (fun i p => Collar.one_lt_lift _) fun i p q hq => by
      by_cases hr : b' i p ∈ range e
      · obtain ⟨r, hr⟩ := hr
        rw [← hr, Collar.shrink, Collar.push_apply h.2.1] at hq
        rw [← h.2.1 hq]
        exact Collar.squeeze_lt_one _
      · rw [Collar.shrink, Collar.push_of_notMem_range hr] at hq
        exact (hr ⟨q, hq.symm⟩).elim
    rw [← h1, mk_collar_shrink a z δ h hb' hb₂] at h2
    exact h2.trans (collarAction_apply_mk a z δ h b hb b' hb').choose_spec.symm

end Homfly.FramedSkein
