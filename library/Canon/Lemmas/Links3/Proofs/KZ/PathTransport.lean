import Canon.CategoryTheory.Coherence.Basic
import Canon.Manifold.ConnectionHolonomy
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.Middle
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.PathTransport
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Transport of the Knizhnik–Zamolodchikov equation as holonomy

The transport `Canon.Kontsevich.IsPathTransport` along a smooth path of configurations of distinct
points is the value at the end of the path of the holonomy `Manifold.IsHolonomy` of the connection
whose one-form is the Knizhnik–Zamolodchikov form. The exchange of two neighbouring positions
`Canon.Kontsevich.ClosedBraid.letterPerm` by a letter of a braid word is the generator
`Equiv.Perm.coxeterGen` of the symmetric group.

## Main results

* `isPathTransport_iff`: transports are end values of holonomies.
* `letterPerm_eq_coxeterGen`: the permutation of a letter.
-/

noncomputable section

open Canon.Kontsevich Canon.NilpotentODE Set Filter Topology

open scoped Manifold ContDiff

namespace Published3.Links.KZ

variable {N : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {T : Fin N → Fin N → 𝔸} {S : Finset (Fin N)} {z : Fin N → ℝ → ℂ} {p q : ℝ}

/-- The Knizhnik–Zamolodchikov form of the family `T` for the points with index in `S`, at the
configuration `x`, as a continuous linear map. -/
def formMap (T : Fin N → Fin N → 𝔸) (S : Finset (Fin N)) (x : Fin N → ℂ) :
    (Fin N → ℂ) →L[ℝ] 𝔸 :=
  (∑ a ∈ S, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) a).smulRight
    (gaudin T S x a)).restrictScalars ℝ

/-- The values of the continuous linear map are those of the form. -/
theorem formMap_apply (x v : Fin N → ℂ) : formMap T S x v = kzForm T S x v := by
  simp [formMap, kzForm]

/-- The Knizhnik–Zamolodchikov form as a connection on the manifold `ℂ ^ N`. -/
def connection (T : Fin N → Fin N → 𝔸) (S : Finset (Fin N)) (x : Fin N → ℂ) :
    TangentSpace 𝓘(ℝ, Fin N → ℂ) x →L[ℝ] 𝔸 :=
  formMap T S x

/-- The connection on the velocity of a smooth path. -/
theorem connection_mfderivWithin (hpq : p < q) (hz : ∀ t ∈ Icc p q, ∀ a, ContDiffAt ℝ ∞ (z a) t)
    {t : ℝ} (ht : t ∈ Icc p q) :
    connection T S (fun a => z a t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin N → ℂ)
      (fun u a => z a u) (Icc p q) t (1 : ℝ)) = pathForm T S z t := by
  have hd (a : Fin N) : DifferentiableAt ℝ (z a) t := (hz t ht a).differentiableAt (by simp)
  have h : HasDerivAt (fun u a => z a u) (fun a => deriv (z a) t) t :=
    hasDerivAt_pi.2 fun a => (hd a).hasDerivAt
  have e : fderivWithin ℝ (fun u a => z a u) (Icc p q) t 1 = fun a => deriv (z a) t := by
    rw [h.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hpq t ht)]
    simp
  have e' : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin N → ℂ) (fun u a => z a u) (Icc p q) t (1 : ℝ) =
      fun a => deriv (z a) t := by
    rw [mfderivWithin_eq_fderivWithin]
    exact e
  exact (congrArg (formMap T S fun a => z a t) e').trans (formMap_apply _ _)

variable {I : Submodule ℂ 𝔸} {k : ℕ}

/-- A solution on `[p, q]` with one-sided derivatives at the ends is determined by its value at
`p`. -/
theorem eqOn_of_hasDerivWithinAt (hI : I ^ k = ⊥) (hmem : ∀ a b, T a b ∈ I) (hpq : p < q)
    {f g : ℝ → 𝔸} (hfg : f p = g p)
    (hf : ∀ t ∈ Icc p q, HasDerivWithinAt f (pathForm T S z t * f t) (Icc p q) t)
    (hg : ∀ t ∈ Icc p q, HasDerivWithinAt g (pathForm T S z t * g t) (Icc p q) t) :
    EqOn f g (Icc p q) := by
  have hd : ∀ t ∈ Icc p q, HasDerivWithinAt (fun u => f u - g u)
      (pathForm T S z t * (f t - g t)) (Icc p q) t := fun t ht => by
    rw [mul_sub]
    exact (hf t ht).sub (hg t ht)
  have hc : ContinuousOn (fun u => f u - g u) (Icc p q) := fun t ht =>
    (hd t ht).continuousWithinAt
  have h0 : Tendsto (fun u => f u - g u) (𝓝[Ioo p q] p) (𝓝 0) := by
    have := (hc p (left_mem_Icc.2 hpq.le)).tendsto.mono_left
      (nhdsWithin_mono p Ioo_subset_Icc_self)
    rwa [hfg, sub_self] at this
  have : (𝓝[Ioo p q] p).NeBot := left_nhdsWithin_Ioo_neBot hpq
  have hz0 : ∀ t ∈ Ioo p q, f t - g t = 0 := IsSolutionOn.eq_zero hI
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t _ => kzForm_mem hmem _ _) isOpen_Ioo isPreconnected_Ioo self_mem_nhdsWithin h0
  have key : EqOn (fun u => f u - g u) (fun _ => 0) (Icc p q) := by
    rw [← closure_Ioo hpq.ne]
    exact EqOn.of_subset_closure (s := Ioo p q) hz0 (by rwa [closure_Ioo hpq.ne])
      continuousOn_const subset_closure subset_rfl
  exact fun t ht => sub_eq_zero.1 (key ht)

/-- **Transports are holonomies**: for a smooth path of configurations, whose points with index in
`S` are distinct, and a family `T` with the infinitesimal braid relations in a nilpotent space, an
element `W` is the transport `Canon.Kontsevich.IsPathTransport` along the path from `p` to `q`
exactly when it is the value at `q` of the holonomy `Manifold.IsHolonomy` of the
Knizhnik–Zamolodchikov connection along the path. -/
theorem isPathTransport_iff [CompleteSpace 𝔸] (hI : I ^ k = ⊥)
    (hT : Canon.IsInfinitesimalBraidFamily T)
    (hmem : ∀ a b, T a b ∈ I) (hpq : p < q) (hz : ∀ t ∈ Icc p q, ∀ a, ContDiffAt ℝ ∞ (z a) t)
    (hS : ∀ t ∈ Icc p q, InjOn (fun a => z a t) S) (W : 𝔸) :
    IsPathTransport T S z p q W ↔
      ∃ h, Manifold.IsHolonomy 𝓘(ℝ, Fin N → ℂ) (connection T S) p q (fun t a => z a t) h ∧
        h q = W := by
  have hv := fun t ht => connection_mfderivWithin (T := T) (S := S) hpq hz (t := t) ht
  constructor
  · rintro ⟨Y, hY, hp, hq⟩
    refine ⟨Y, ⟨hpq, ?_, hp, fun t ht => ?_, fun g hg hd => ?_⟩, hq⟩
    · exact contMDiffOn_iff_contDiffOn.2 fun t ht =>
        (contDiffAt_pi.2 fun a => hz t ht a).contDiffWithinAt
    · rw [hv t ht]
      exact (hY t ht).hasDerivWithinAt
    · exact eqOn_of_hasDerivWithinAt (S := S) (z := z) hI hmem hpq (hg.trans hp.symm)
        (fun t ht => hv t ht ▸ hd t ht) fun t ht => (hY t ht).hasDerivWithinAt
  · rintro ⟨h, ⟨-, -, -, -, hu⟩, rfl⟩
    obtain ⟨W, Y, hY, hp, hq⟩ := exists_isPathTransport hI hT hmem
      (fun t ht => ⟨fun a _ => (hz t ht a).of_le (WithTop.coe_le_coe.2 le_top), hS t ht⟩) hpq.le
    refine ⟨Y, hY, hp, hu Y hp (fun t ht => ?_) (right_mem_Icc.2 hpq.le)⟩
    rw [hv t ht]
    exact (hY t ht).hasDerivWithinAt

/-- **The permutation of a letter is a generator of the symmetric group**: the exchange of the
strands in the positions `i` and `i + 1`, by a letter of a braid word on `n + 1` strands, is the
generator `Equiv.Perm.coxeterGen` of the standard presentation. -/
theorem letterPerm_eq_coxeterGen {n : ℕ} (l : Fin n × Bool) :
    ClosedBraid.letterPerm (n := n + 1) l = Equiv.Perm.coxeterGen n l.1 :=
  (Equiv.Perm.coxeterGen_eq_swap n l.1).symm

end Published3.Links.KZ

end
