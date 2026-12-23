/-
The 1-handles become upright and the band germs straight.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Exists
import Canon.Lemmas.FurtherNotions.KirbyValue.LinkValue
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardBase

/-!
# Straight positions

The value of band germs in the front boundary of 1-handles is computed when the 1-handles are
upright and the band germs are straight.  This is reached by isotopies of the attaching maps.

## Main results

* `FurtherNotions.KirbyIsotopy.IsIsotopyEnd.germIsotopic`: the end of an isotopy carries band germs to
  isotopic ones.
* `FurtherNotions.RelativeHandlebody.Position.exists_isStraightAt`
-/

open Set Function Metric Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {s t n : ℕ}

/-- The end of an isotopy carries band germs to isotopic ones. -/
theorem KirbyIsotopy.IsIsotopyEnd.germIsotopic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {U : Set M} {f : M → M} (h : IsIsotopyEnd I U f)
    {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g) : GermIsotopic I g fun i => f ∘ g i := by
  obtain ⟨Φ, h1, h0, -, hf⟩ := h
  have h1' : ∀ p, (Φ.symm p).1 = p.1 := fun p => by
    have := h1 (Φ.symm p)
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  let Ψ : ℝ → M ≃ₘ⟮I, I⟯ M := fun u =>
    { toFun := fun x => (Φ (u, x)).2
      invFun := fun x => (Φ.symm (u, x)).2
      left_inv := fun x => by
        beta_reduce
        rw [show (u, (Φ (u, x)).2) = Φ (u, x) from Prod.ext (h1 (u, x)).symm rfl,
          Φ.symm_apply_apply]
      right_inv := fun x => by
        beta_reduce
        rw [show (u, (Φ.symm (u, x)).2) = Φ.symm (u, x) from Prod.ext (h1' (u, x)).symm rfl,
          Φ.apply_symm_apply]
      contMDiff_toFun := (Φ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).snd
      contMDiff_invFun := (Φ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).snd }
  refine ⟨_, hg.isGermFamily_diffeomorph (Ψ := Ψ) (Φ.contMDiff.snd) contDiff_id, ?_, ?_⟩
  · funext i q
    exact congrArg Prod.snd (h0 _)
  · funext i q
    exact congrArg Prod.snd (hf _)

namespace RelativeHandlebody

open KirbyIsotopy

/-- The 1-handles may be made upright. -/
theorem OneHandlebody.exists_isUpright (V : OneHandlebody s t) :
    ∃ (V' : OneHandlebody s t) (F : ℝ → Space → Space), (∀ φ ∈ V'.handles, IsUpright φ) ∧
      Handlebody.IsFaceIsotopy s t V.height V'.height F ∧ V.IsCarriedTo V' (F 1) := by
  have : Finite V.handles := (V.isFeet.finite.subset fun _ => V.mem_feet).to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin V.handles
  let V' : OneHandlebody s t := standingBase s m t (show (2 : ℝ) < 3 by norm_num)
  let k : Fin m → V'.handles := fun i => ⟨standardFoot (s + i) (1 / 2), i, i.2, rfl⟩
  have hk : Bijective k := by
    refine ⟨fun i j h => ?_, fun ⟨φ, i, hi, h⟩ => ⟨⟨i, hi⟩, Subtype.ext h.symm⟩⟩
    have h1 : standardFoot (s + i) (1 / 2) false 0 = standardFoot (s + j) (1 / 2) false 0 :=
      congrFun (congrFun (congrArg Subtype.val h) false) 0
    have h2 := (eq_of_standardFoot_apply_zero (by simp) (by simp)
      (congrArg (fun p : Space => p 0) h1)).1
    exact Fin.ext (by omega)
  let e' : V.handles ≃ V'.handles := e.trans (Equiv.ofBijective k hk)
  obtain ⟨F, hF, h⟩ := OneHandlebody.exists_isFaceIsotopy e'
  refine ⟨V', F, ?_, hF, fun φ hφ => ⟨_, (e' ⟨φ, hφ⟩).2, h ⟨φ, hφ⟩⟩, fun φ' hφ' =>
    ⟨_, (e'.symm ⟨φ', hφ'⟩).2, by simpa using h (e'.symm ⟨φ', hφ'⟩)⟩⟩
  rintro _ ⟨i, -, rfl⟩
  exact isUpright_standardFoot _ _

/-- **Straight positions**: by isotopies of the attaching maps the 1-handles become upright and the
band germs straight. -/
theorem Position.exists_isStraightAt (x : Position s t n) :
    ∃ y c, Relation.EqvGen Move x y ∧ y.IsStraightAt c := by
  obtain ⟨V, F, hV, hF, h⟩ := x.base.exists_isUpright
  have hE := h.isEmbedding hF
  have hg : IsBandGerm (𝓡 3) fun i q => hE.map (x.germ i q) :=
    isBandGerm_image x.isBandGerm hE.contMDiff_map hE.injective_map hE.injective_mfderiv_map
  obtain ⟨c, hc, f, hf, h1, h2⟩ := V.exists_isStraight hg (le_refl (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 2) le_rfl
  exact ⟨⟨V, _, hf.isBandGerm hg⟩, c, .trans _ ⟨V, _, hg⟩ _ (.rel _ _ (.face
    (.of_isFaceIsotopy hF h _))) (.rel _ _ (.germ hg (hf.isBandGerm hg) (hf.germIsotopic hg))),
    hc, hV, h1, h2⟩

end RelativeHandlebody

end FurtherNotions

end
