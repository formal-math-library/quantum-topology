import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Induced
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.LiftingMaps
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.SectionSmooth
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.TorsorOfPoint

/-!
# Torsors of closed subgroups lift along thickenings

A torsor of a closed subgroup with an orbit chart is the reduction of an induced torsor at an
orbit point.  The induced torsor lifts along a square-zero thickening, and as the orbit points
form a smooth scheme over the base so does the point, hence the torsor.

## Main results

* `LanglandsSpectral.OrbitChart.exists_hom_of_thickening`: torsors of the subgroup lift.
-/

noncomputable section

universe u

open TensorProduct RightComodule HopfAlgebra

namespace LanglandsSpectral.OrbitChart

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'} (O : OrbitChart π)
  {B B₀ : Type u} [CommRing B] [Algebra k B] [CommRing B₀] [Algebra k B₀] {f : B →ₐ[k] B₀}

omit [Algebra.Smooth k H] in
/-- An orbit point of the reduction of a torsor lifts along a square-zero thickening. -/
theorem exists_isPoint_lift {T : AffineTorsor k H B} {T₀ : AffineTorsor k H B₀}
    (h : AffineTorsor.Hom f T T₀) (hf : Function.Surjective f)
    (sq : RingHom.ker f.toRingHom ^ 2 = ⊥) {ψ₀ : O.Q →ₐ[k] T₀.A} (hψ₀ : O.IsPoint T₀ ψ₀) :
    ∃ ψ : O.Q →ₐ[k] T.A, O.IsPoint T ψ ∧ h.toAlgHom.comp ψ = ψ₀ := by
  obtain ⟨f₀, hf₀, -⟩ := O.existsUnique_eval h hψ₀.isEquivariant
  have := T₀.isTorsor.faithfullyFlat
  have hinj : Function.Injective (algebraMap B₀ T₀.A) := FaithfulSMul.algebraMap_injective B₀ T₀.A
  have hf₀B : ∀ b, f₀ (algebraMap B _ b) = f b := fun b ↦ hinj <| by
    rw [hf₀, ← h.map_algebraMap]
    show Algebra.TensorProduct.lift _ _ _ (algebraMap B (T.A ⊗[k] O.Q) b) = _
    simp [Algebra.TensorProduct.algebraMap_apply]
  -- a neighbourhood of the point
  obtain ⟨s, hs, hsiff⟩ := O.exists_finset_orbit T
  obtain ⟨g, hg, hg₁⟩ : ∃ g : O.sectionAlgebra T, (g : T.A ⊗[k] O.Q) ∈
      Ideal.span (Set.range fun j ↦ (1 : T.A) ⊗ₜ[k] O.q j) ∧ f₀ g = 1 := by
    classical
    have htop : (1 : B₀) ∈ Ideal.span ((s.image f₀ : Finset B₀) : Set B₀) := by
      rw [Finset.coe_image, (O.span_eq_top_iff_of_map_eq (hsiff h ψ₀ f₀ hf₀)).1 hψ₀.span_eq_top]
      exact Submodule.mem_top
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 htop
    choose b hb using fun y ↦ hf (c y)
    let pick : B₀ → O.sectionAlgebra T := Function.invFunOn f₀ (s : Set (O.sectionAlgebra T))
    have hpick : ∀ y ∈ s.image f₀, pick y ∈ s ∧ f₀ (pick y) = y := fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨Function.invFunOn_mem ⟨x, hx, rfl⟩, Function.invFunOn_eq ⟨x, hx, rfl⟩⟩
    refine ⟨∑ y ∈ s.image f₀, algebraMap B _ (b y) * pick y, ?_, ?_⟩
    · rw [← Subalgebra.coe_val, map_sum]
      refine Ideal.sum_mem _ fun y hy ↦ ?_
      rw [map_mul, Subalgebra.coe_val]
      exact Ideal.mul_mem_left _ _ (hs _ (hpick y hy).1)
    · rw [map_sum, ← hc]
      exact Finset.sum_congr rfl fun y hy ↦ by rw [map_mul, hf₀B, hb, (hpick y hy).2, smul_eq_mul]
  have := O.smooth_away_sectionAlgebra T hg
  -- lift the point
  let _ : Algebra B B₀ := f.toRingHom.toAlgebra
  let e₀ : O.sectionAlgebra T →ₐ[B] B₀ := { f₀.toRingHom with commutes' := hf₀B }
  have hu : IsUnit (e₀ g) := by
    show IsUnit (f₀ g)
    rw [hg₁]
    exact isUnit_one
  let L₀ : Localization.Away g →ₐ[B] B₀ := IsLocalization.liftAlgHom (M := Submonoid.powers g)
    (f := e₀) (fun y ↦ by
      obtain ⟨m, hm⟩ := y.2
      rw [← hm, map_pow]
      exact hu.pow m)
  let f' : B →ₐ[B] B₀ := Algebra.ofId B B₀
  have hnil : IsNilpotent (RingHom.ker f'.toRingHom) := ⟨2, sq⟩
  let L := Algebra.FormallySmooth.liftOfSurjective L₀ f' hf hnil
  let fE : O.sectionAlgebra T →ₐ[B] B :=
    L.comp (IsScalarTower.toAlgHom B (O.sectionAlgebra T) (Localization.Away g))
  have hfE : ∀ z, f (fE z) = f₀ z := fun z ↦
    (DFunLike.congr_fun (Algebra.FormallySmooth.comp_liftOfSurjective L₀ f' hf hnil)
      (algebraMap _ _ z)).trans (IsLocalization.lift_eq _ z)
  obtain ⟨ψ, ⟨hψeq, hψev⟩, -⟩ :=
    O.existsUnique_equivariant (AffineTorsor.Hom.id T) (fE.restrictScalars k) fE.commutes
  have hψ : h.toAlgHom.comp ψ = ψ₀ := by
    have hev := IsEval.map O h (χ'' := f) (fun _ ↦ rfl) hψev
    have he : h.comp (AffineTorsor.Hom.id T) (χ := f) (fun _ ↦ rfl) = h :=
      AffineTorsor.Hom.ext (AlgHom.comp_id _)
    rw [he, show f.comp (fE.restrictScalars k) = f₀ from AlgHom.ext hfE] at hev
    refine (O.existsUnique_equivariant h f₀ hf₀B).unique ⟨?_, hev⟩ ⟨hψ₀.isEquivariant, hf₀⟩
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, AlgHom.comp_toLinearMap, LinearMap.rTensor_comp_apply]
    rw [hψeq.apply, h.isEquivariant.apply]
  refine ⟨ψ, ⟨hψeq, ?_⟩, hψ⟩
  set J := Ideal.span (Set.range fun j ↦ ψ (O.q j))
  have hJ : Ideal.map h.toAlgHom J = ⊤ := by
    rw [Ideal.map_span, ← Set.range_comp]
    subst hψ
    exact hψ₀.span_eq_top
  obtain ⟨a, ha, ha₁⟩ := (Ideal.mem_map_iff_of_surjective h.toAlgHom (h.surjective hf)).1
    (hJ ▸ Submodule.mem_top : (1 : T₀.A) ∈ Ideal.map h.toAlgHom J)
  have hn : IsNilpotent (1 - a) := ⟨2, Ideal.mem_bot.1 (h.ker_sq_eq_bot hf sq ▸
    Ideal.pow_mem_pow (show 1 - a ∈ h.ker by
      show h.toAlgHom (1 - a) = 0
      rw [map_sub, map_one, ha₁, sub_self]) 2)⟩
  have hua := hn.isUnit_one_sub
  rw [sub_sub_cancel] at hua
  exact J.eq_top_of_isUnit_mem ha hua

variable {n : ℕ} {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {μ : H →ₗ[k] k}

include O in
/-- **A torsor of the subgroup lifts along a square-zero thickening of the base.** -/
theorem exists_hom_of_thickening (hπ : Function.Surjective π) (hσ : IsSelfPairing c σ)
    (hc : FDComod.IsComatrix (k := k) c) (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    (T₀' : AffineTorsor k H' B₀) (hf : Function.Surjective f)
    (sq : RingHom.ker f.toRingHom ^ 2 = ⊥) :
    ∃ T' : AffineTorsor k H' B, Nonempty (AffineTorsor.Hom f T' T₀') := by
  obtain ⟨T₀, ⟨r₀⟩⟩ := exists_induced π hσ hc hμ htop T₀'
  obtain ⟨T, ⟨h⟩⟩ := AffineTorsor.exists_hom_of_thickening hμ T₀ hf sq
  obtain ⟨ψ₀, hψ₀, hval, -⟩ := O.exists_isPoint r₀
  obtain ⟨ψ, hψ, hhψ⟩ := O.exists_isPoint_lift h hf sq hψ₀
  obtain ⟨U, r, hr, hker⟩ := IsPoint.exists_reduction O hπ hψ
  obtain ⟨h', -, -⟩ := O.existsUnique_map_reduction hr hker r₀ h fun x ↦ by
    rw [show h.toAlgHom (ψ x) = ψ₀ x from DFunLike.congr_fun hhψ x]
    exact hval x
  exact ⟨U, ⟨h'⟩⟩

end LanglandsSpectral.OrbitChart

end
