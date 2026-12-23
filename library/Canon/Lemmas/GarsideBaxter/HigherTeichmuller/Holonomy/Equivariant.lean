/-
The universal coverings of two hyperbolic structures of one surface.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Interior
import Canon.Lemmas.Teichmuller.Penner.CuspArea

/-!
# Two hyperbolic structures of a compact surface

The interior of a compact surface has one universal covering.  Two hyperbolic structures give two
forms of it, matched by a homeomorphism of the hyperbolic plane that is equivariant for the two
holonomies.

## Main statement

* `FurtherNotions.IsHyperbolicHolonomy.exists_equivariant`
-/

open scoped MatrixGroups UpperHalfPlane unitInterval
open Topology Matrix TopManifold FundamentalGroup

namespace FurtherNotions

variable {S : Type*} [TopologicalSpace S] {x₀ : S}

/-- Every path class of a compact surface between points of the interior is that of a path of the
interior. -/
theorem exists_path_interior [CompactSpace S] (hS : IsTopologicalManifold 2 S)
    {x y : ↥(boundary 2 S)ᶜ} (c₀ : Path x y) (d : Path (x : S) y) :
    ∃ c : Path x y, (c.map continuous_subtype_val).Homotopic d := by
  obtain ⟨γ, hγ⟩ := (bijective_map_interiorIncl hS x).2
    (fromPath (.mk (d.trans (c₀.map continuous_subtype_val).symm)))
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  have hl : (Path.Homotopic.Quotient.mk (l.map continuous_subtype_val) :
      Path.Homotopic.Quotient (x : S) x) =
        .mk (d.trans (c₀.map continuous_subtype_val).symm) := hγ
  refine ⟨Path.trans l c₀, Path.Homotopic.Quotient.eq.1 ?_⟩
  rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, hl]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- A loop carried along a path in two steps. -/
theorem fromPath_trans_trans {x y z : S} (b : Path x y) (a : Path x z) {c : Path y z}
    (hc : c.Homotopic (b.symm.trans a)) (l : Path z z) :
    (fromPath (.mk ((b.trans ((c.trans l).trans c.symm)).trans b.symm)) : FundamentalGroup S x) =
      fromPath (.mk ((a.trans l).trans a.symm)) := by
  have h1 := Path.Homotopic.Quotient.eq.2 hc
  have h2 := Path.Homotopic.Quotient.eq.2 hc.symm₂
  rw [Path.trans_symm, Path.symm_symm] at h2
  refine congrArg _ ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, h1, h2]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

/-- **Two hyperbolic structures of a compact surface** have universal coverings that correspond
by a homeomorphism, equivariant for their holonomies. -/
theorem IsHyperbolicHolonomy.exists_equivariant [CompactSpace S] (hS : IsTopologicalManifold 2 S)
    {ρ₀ ρ₁ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsHyperbolicHolonomy ρ₀)
    (h₁ : IsHyperbolicHolonomy ρ₁) : ∃ f : ℍ ≃ₜ ℍ, ∀ γ (M N : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ →
      (N : PSL(2, ℝ)) = ρ₁ γ → ∀ z, f (M • z) = N • f z := by
  obtain ⟨-, p, Δ₀, z₀, a, -, hp, -, hloop⟩ := h₀.exists_deck hS
  obtain ⟨q, w₀, b, ⟨⟨Δ₁, hq⟩, -⟩, hval⟩ := h₁
  have covp : IsCoveringMap p :=
    Teichmuller.isCoveringMap_of_orbits Δ₀ p hp.2.1 hp.2.2.1 hp.2.2.2
  have covq : IsCoveringMap q :=
    Teichmuller.isCoveringMap_of_orbits Δ₁ q hq.2.1 hq.2.2.1 hq.2.2.2
  obtain ⟨z', hz'⟩ := hp.2.1.surjective (q w₀)
  obtain ⟨c, hc⟩ := exists_path_interior hS
    (((PathConnectedSpace.somePath z' z₀).map p.continuous).cast hz'.symm rfl) (b.symm.trans a)
  obtain ⟨e, he, he0⟩ := covq.exists_path_lifts c w₀ c.source
  have he1 : p z₀ = q (e 1) := c.target.symm.trans (congrFun he 1).symm
  obtain ⟨f, hf, hfz⟩ := covp.exists_homeomorph_of_simplyConnected covq z₀ (e 1) he1
  refine ⟨f, fun γ M N hM hN z => ?_⟩
  obtain ⟨M', hM'Δ, d, l, hl, hγ, hM'⟩ := hloop γ
  have hqf : ∀ z, q (f z) = p z := congrFun hf
  obtain ⟨N', hN'Δ, hN'⟩ := (hq.2.2.2 (e 1) (f (M' • z₀))).1
    (by rw [hqf, hp.apply_smul hM'Δ, he1])
  -- the loop lifts to the second covering
  let e' : Path w₀ (e 1) := ⟨e, he0, rfl⟩
  let L : Path (N' • w₀) w₀ := ((e'.map (continuous_const_smul N')).trans
    ((d.map f.continuous).cast hN' hfz.symm)).trans e'.symm
  have hval' := hval N' L (((c.map continuous_subtype_val).trans l).trans
    (c.map continuous_subtype_val).symm) (hq.apply_smul hN'Δ) fun t => ?_
  · rw [fromPath_trans_trans b a hc, ← hγ] at hval'
    have key : (fun z => f (M' • z)) = fun z => N' • f z :=
      covq.eq_of_comp_eq (by fun_prop) (by fun_prop)
        (funext fun z => by simp [hqf, hp.apply_smul hM'Δ, hq.apply_smul hN'Δ]) z₀
        (by rw [hfz, hN'])
    have hM1 : M • z = M' • z := by
      rcases Teichmuller.sl2_mk_eq_mk_iff.1 (hM.trans hM') with rfl | rfl
      exacts [rfl, Teichmuller.neg_smul_eq _ _]
    have hN1 : N • f z = N' • f z := by
      rcases Teichmuller.sl2_mk_eq_mk_iff.1 (hN.trans hval') with rfl | rfl
      exacts [rfl, Teichmuller.neg_smul_eq _ _]
    rw [hM1, hN1]
    exact congrFun key z
  · have hec : ∀ s, (c s : S) = q (e s) := fun s => congrArg Subtype.val (congrFun he s).symm
    simp only [Path.trans_apply, L]
    split_ifs
    · exact (hec _).trans (congrArg Subtype.val (hq.apply_smul hN'Δ _).symm)
    · exact (hl _).trans (congrArg Subtype.val (hqf _).symm)
    · exact hec _

end FurtherNotions
