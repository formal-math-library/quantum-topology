import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.Universal
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Thickening

/-!
# Universal framed families for closed subgroups are formally smooth

Torsors of a smooth closed subgroup and their maps lift along square-zero thickenings, so its
families on a two-chart curve do, and with their frames the parameters of universal framed
families are formally smooth.

## Main results

* `LanglandsSpectral.OrbitChart.exists_thickening_family`: families lift.
* `LanglandsSpectral.OrbitChart.formallySmooth_universalFrames`: formal smoothness.
-/

noncomputable section

universe u

open TensorProduct RightComodule HopfAlgebra
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral.OrbitChart

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [CommRing H'] [HopfAlgebra k H'] [Algebra.Smooth k H'] {π : H →ₐc[k] H'} (O : OrbitChart π)
  (hπ : Function.Surjective π) {n : ℕ} {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)}
  (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c) {μ : H →ₗ[k] k}
  (hμ : IsNormalizedIntegral μ)
  (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
  {C : TwoChartCurve k}

include O hπ hσ hc hμ htop in
/-- **Families of torsors of the subgroup lift along square-zero thickenings.** -/
theorem exists_thickening_family {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] {f : R' →ₐ[k] R} (T : TwoChartTorsor H' C R) (hf : Function.Surjective f)
    (sq : RingHom.ker f.toRingHom ^ 2 = ⊥) :
    ∃ T' : TwoChartTorsor H' C R', Nonempty (TwoChartTorsor.Hom f T' T) := by
  have hs := fun A (_ : CommRing A) (_ : Algebra k A) ↦ TwoChartTorsor.surjective_map_id hf A
  have hk := fun A (_ : CommRing A) (_ : Algebra k A) ↦ TwoChartTorsor.ker_map_id_sq hf sq A
  obtain ⟨Q₀, ⟨g₀⟩⟩ := O.exists_hom_of_thickening hπ hσ hc hμ htop T.P₀
    (hs C.A₀ _ _) (hk C.A₀ _ _)
  obtain ⟨Q₁, ⟨g₁⟩⟩ := O.exists_hom_of_thickening hπ hσ hc hμ htop T.P₁
    (hs C.A₁ _ _) (hk C.A₁ _ _)
  let j := (C.res₀ R').restrictScalars k
  let g := (Q₀.baseChangeHom j).extend
    (χ := Algebra.TensorProduct.map f (AlgHom.id k C.A))
    (χ' := ((C.res₀ R).restrictScalars k).comp (Algebra.TensorProduct.map f (AlgHom.id k C.A₀)))
    (fun b ↦ (TwoChartTorsor.map_res C.i₀ f b).symm) (T.ι₀.comp g₀ fun _ ↦ rfl)
  obtain ⟨j₁, hj₁⟩ := exists_hom_lift_of_smooth g (hs C.A _ _) ⟨2, hk C.A _ _⟩
    (χ := (C.res₁ R').restrictScalars k)
    (χ₀ := ((C.res₁ R).restrictScalars k).comp (Algebra.TensorProduct.map f (AlgHom.id k C.A₁)))
    (fun b ↦ (TwoChartTorsor.map_res C.i₁ f b).symm) (T.ι₁.comp g₁ fun _ ↦ rfl)
  exact ⟨⟨Q₀, Q₁, Q₀.baseChange j, Q₀.baseChangeHom j, j₁⟩, ⟨⟨g₀.toAlgHom, g₁.toAlgHom, g.toAlgHom,
    g₀.map_algebraMap, g₁.map_algebraMap, g.map_algebraMap, g₀.isEquivariant, g₁.isEquivariant,
    g.isEquivariant, AlgHom.ext fun a ↦ AffineTorsor.Hom.extend_apply _ _ _ a,
    AlgHom.ext hj₁⟩⟩⟩

include O hπ hσ hc hμ htop in
/-- **The parameters of universal framed families of the subgroup are formally smooth.** -/
theorem formallySmooth_universalFrames {n' : ℕ} {c' : Fin n' → Fin n' → H'}
    (hc' : FDComod.IsComatrix (k := k) c') {m : ℤ} {a : ℕ} (F : UniversalFrames C c' m a)
    (i : F.ι) : Algebra.FormallySmooth k (F.B i) := by
  refine Algebra.FormallySmooth.of_comp_surjective fun R _ _ I hI χ ↦ ?_
  have hker : RingHom.ker (Ideal.Quotient.mkₐ k I) = I := Ideal.mk_ker
  have hnil : RingHom.ker (Ideal.Quotient.mkₐ k I) ≤ nilradical R := fun x hx ↦
    mem_nilradical.2 ⟨2, Ideal.mem_bot.1 (hI ▸ Ideal.pow_mem_pow (hker ▸ hx) 2)⟩
  have hjac : RingHom.ker (Ideal.Quotient.mkₐ k I) ≤ Ideal.jacobson ⊥ :=
    hnil.trans Ideal.radical_le_jacobson
  obtain ⟨T₀, ⟨h₀⟩⟩ := (F.U i).exists_hom χ
  obtain ⟨T, ⟨h⟩⟩ := O.exists_thickening_family hπ hσ hc hμ htop T₀
    (f := Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective (by
      show RingHom.ker (Ideal.Quotient.mkₐ k I) ^ 2 = ⊥
      rw [hker, hI])
  have hT := h.surjective_cech_of_ker_le hc' Ideal.Quotient.mk_surjective hjac
    (h₀.surjective_cech hc' (F.surjective_cech i))
  obtain ⟨w, hw, hww⟩ := h.exists_frame_lift hc' Ideal.Quotient.mk_surjective hjac
    (TwoChartTorsor.surjective_cech_mono hT (by omega))
    (h₀.isFrame hc' (F.surjective_cech_twist i) (F.isFrame i))
  obtain ⟨ψ, -, -, hψ, -⟩ :=
    F.exists_extend i Ideal.Quotient.mk_surjective hnil hT hw h h₀ hww
  exact ⟨ψ, hψ⟩

end LanglandsSpectral.OrbitChart

end
