import Canon.Lemmas.Links2.Proofs.SingularHomology.ChainsOver
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.OpenManifoldModTop
import Canon.Published2.SingularHomology.RelativeCycles

/-!
# Chains that are null modulo an integer away from a subset

The proofs call an integral singular chain of a space `X` null modulo `p` away from a subset `A` if
it is, up to a multiple of `p`, the sum of a boundary and of a chain that misses `A`. This file
proves that this holds exactly if the chain, taken with coefficients in the integers modulo `p`, is
an official relative boundary of the pair `(X, X ∖ A)`: for every space, every subset, every degree
and every integer `p`.

## Main results

* `Published2.Links.SingularHomology.overEquiv_mem_subspaceChains_iff`: the chains of a subspace.
* `Published2.Links.SingularHomology.isNullAwayMod_iff`: the chains that are null modulo `p`.
-/

open CategoryTheory Published2.SingularHomology

namespace Published2.Links.SingularHomology

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {n : ℕ}

/-- The map of official chains that a continuous map induces, on a combination of simplices. -/
theorem map_overEquiv {Y : Type} [TopologicalSpace Y] (f : C(X, Y))
    (c : Canon.TwistedChains X R n) :
    (((TopCat.singularChainComplexOver R).map (TopCat.ofHom f)).f n).hom (overEquiv X R n c) =
      overEquiv Y R n (Finsupp.lmapDomain R R (fun σ => f.comp σ) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ r =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul, overEquiv_single,
      map_overSimplex, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, overEquiv_single]

/-- The combinations of simplices in a subset are the official chains of the subspace. -/
theorem overEquiv_mem_subspaceChains_iff {B : Set X} {c : Canon.TwistedChains X R n} :
    overEquiv X R n c ∈ subspaceChains R B n ↔ c ∈ Canon.twistedWithin R B n := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, rfl⟩ := (overEquiv B R n).surjective a
    rw [map_overEquiv] at ha
    rw [← (overEquiv X R n).injective ha]
    classical
    intro σ hσ
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
    rintro _ ⟨t, rfl⟩
    exact (τ t).2
  · intro hc
    rw [Canon.twistedWithin, Finsupp.supported_eq_span_single] at hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨σ, hσ, rfl⟩ := hx
      refine ⟨overSimplex R ⟨fun t => ⟨σ t, hσ ⟨t, rfl⟩⟩, by fun_prop⟩, ?_⟩
      rw [map_overSimplex, overEquiv_single]
      rfl
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- An official relative boundary in terms of combinations of simplices. -/
theorem overEquiv_mem_relativeBoundaries_iff {B : Set X} {c : Canon.TwistedChains X R n} :
    overEquiv X R n c ∈ relativeBoundaries R B n ↔
      ∃ b, c - (Canon.EdgeTwist.trivial X R).boundary n b ∈ Canon.twistedWithin R B n := by
  rw [relativeBoundaries, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, a, ha, h⟩
    obtain ⟨b, rfl⟩ := (overEquiv X R (n + 1)).surjective b
    refine ⟨b, overEquiv_mem_subspaceChains_iff.1 ?_⟩
    rwa [map_sub, overEquiv_boundary, ← h, add_sub_cancel_left]
  · rintro ⟨b, hb⟩
    refine ⟨_, ⟨overEquiv X R (n + 1) b, rfl⟩, _, overEquiv_mem_subspaceChains_iff.2 hb, ?_⟩
    rw [map_sub, overEquiv_boundary, add_sub_cancel]

/-! ### Reduction modulo an integer -/

/-- The reduction of an integral combination of simplices. -/
theorem scalarChain_ofTwistedInt (c : Canon.TwistedChains X ℤ n) :
    Canon.scalarChain R n (Canon.ofTwistedInt n c) =
      c.mapRange (Int.cast : ℤ → R) Int.cast_zero := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, Finsupp.mapRange_add Int.cast_add]
  | single σ r =>
    rw [Canon.ofTwistedInt_single, map_zsmul, Canon.scalarChain_toChain, Finsupp.mapRange_single,
      Finsupp.smul_single, zsmul_one]

/-- Every chain is the integral combination of simplices that belongs to it. -/
theorem ofTwistedInt_scalarChain (c : Canon.singularChains X n) :
    Canon.ofTwistedInt n (Canon.scalarChain ℤ n c) = c :=
  DFunLike.congr_fun (Canon.singularChains_addHom_ext
    (f := (Canon.ofTwistedInt n).comp (Canon.scalarChain ℤ n)) (g := AddMonoidHom.id _)
    fun σ => by simp [Canon.ofTwistedInt_single]) c

/-- An integral combination of simplices in a subset is a chain in that subset. -/
theorem ofTwistedInt_mem_chainsWithin {B : Set X} {c : Canon.TwistedChains X ℤ n}
    (hc : c ∈ Canon.twistedWithin ℤ B n) : Canon.ofTwistedInt n c ∈ Canon.chainsWithin B n := by
  rw [Canon.twistedWithin, Finsupp.supported_eq_span_single] at hc
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, hσ, rfl⟩ := hx
    rw [Canon.ofTwistedInt_single, one_zsmul]
    exact Canon.toChain_mem_chainsOf hσ
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_zsmul]; exact zsmul_mem hx a

/-- Every chain modulo `N` in a subset is the reduction of an integral chain in that subset. -/
theorem exists_scalarChain_eq {N : ℕ} {B : Set X} {c : Canon.TwistedChains X (ZMod N) n}
    (hc : c ∈ Canon.twistedWithin (ZMod N) B n) :
    ∃ d ∈ Canon.chainsWithin B n, Canon.scalarChain (ZMod N) n d = c := by
  refine ⟨Canon.ofTwistedInt n (c.mapRange (fun a : ZMod N => (a.cast : ℤ)) ZMod.cast_zero),
    ofTwistedInt_mem_chainsWithin fun σ hσ => hc (Finsupp.support_mapRange hσ), ?_⟩
  rw [scalarChain_ofTwistedInt]
  ext σ
  simp only [Finsupp.mapRange_apply, ZMod.intCast_zmod_cast]

/-- An integral chain whose reduction modulo `N` vanishes is divisible by `N`. -/
theorem exists_eq_zsmul {N : ℕ} {c : Canon.singularChains X n}
    (hc : Canon.scalarChain (ZMod N) n c = 0) : ∃ w, c = (N : ℤ) • w := by
  rw [← ofTwistedInt_scalarChain c, scalarChain_ofTwistedInt] at hc
  have h (σ) : (N : ℤ) ∣ Canon.scalarChain ℤ n c σ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 (by simpa using DFunLike.congr_fun hc σ)
  refine ⟨Canon.ofTwistedInt n ((Canon.scalarChain ℤ n c).mapRange (· / (N : ℤ)) (Int.zero_ediv _)),
    ?_⟩
  rw [← map_zsmul]
  nth_rewrite 1 [← ofTwistedInt_scalarChain c]
  congr 1
  ext σ
  simpa using (Int.mul_ediv_cancel' (h σ)).symm

/-- **Null modulo an integer.** An integral singular chain is, up to a multiple of `p`, a boundary
plus a chain that misses `A` exactly if its reduction modulo `p` is an official relative boundary of
the pair `(X, X ∖ A)` with coefficients in the integers modulo `p`. -/
theorem isNullAwayMod_iff {p : ℤ} {A : Set X} {z : Canon.singularChains X n} :
    Canon.IsNullAwayMod p A z ↔
      overEquiv X (ZMod p.natAbs) n (Canon.scalarChain (ZMod p.natAbs) n z) ∈
        relativeBoundaries (ZMod p.natAbs) Aᶜ n := by
  rw [overEquiv_mem_relativeBoundaries_iff]
  constructor
  · rintro ⟨w, b, hb⟩
    refine ⟨Canon.scalarChain _ (n + 1) b, ?_⟩
    have h := Canon.scalarChain_mem_within (R := ZMod p.natAbs) hb
    have hp : (p : ZMod p.natAbs) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd]
    rwa [map_sub, map_add, map_zsmul, ← Canon.boundary_scalarChain,
      ← Int.cast_smul_eq_zsmul (ZMod p.natAbs), hp, zero_smul, add_zero] at h
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha, hab⟩ := exists_scalarChain_eq hb
    obtain ⟨b, -, rfl⟩ := exists_scalarChain_eq (B := Set.univ) (c := b)
      fun σ _ => Set.subset_univ _
    obtain ⟨w, hw⟩ := exists_eq_zsmul (N := p.natAbs) (c := z - Canon.singularBoundary X n b - a)
      (by rw [map_sub, map_sub, ← Canon.boundary_scalarChain, hab, sub_self])
    obtain ⟨w', hw'⟩ : ∃ w', (p.natAbs : ℤ) • w = -(p • w') := by
      rcases Int.natAbs_eq p with h | h
      · exact ⟨-w, by rw [zsmul_neg, neg_neg, ← h]⟩
      · exact ⟨w, by rw [← neg_zsmul, ← neg_eq_iff_eq_neg.2 h]⟩
    refine ⟨w', b, ?_⟩
    rwa [show z + p • w' - Canon.singularBoundary X n b = a by
      rw [← neg_eq_iff_eq_neg.2 hw', ← hw]; abel]

end Published2.Links.SingularHomology
