/-
Lescop's coefficient `ζ` of a link under isotopies and renumbered and reversed components.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.IntegralGamma.Proofs.SphereZeta

/-!
# Invariance of the coefficient `ζ`

The coefficient `ζ` of a link of the 3-sphere is the same for isotopic links, for every numbering
of the components and when components are reversed.

## Main results

* `FurtherProofs.IntegralGamma.sphereZeta_eq_of_isotopicB_reorient`
* `FurtherProofs.IntegralGamma.sphereZeta_sublink_of_range`
-/

noncomputable section

open AddMonoidAlgebra FurtherProofs.RationalSurgery.AddMonoidAlgebra Finset Function Knot
  FurtherProofs.RationalSurgery.Knot Lescop
open scoped Manifold ContDiff
open Metric (sphere)

namespace FurtherProofs.RationalSurgery.IntegralGamma

open FurtherProofs.RationalSurgery

@[reducible] private def S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m n k : ℕ}

/-- Every link has, beside it, a knot that links every component once and a potential family. -/
theorem exists_snoc_isFamily (L : Link (𝓡 3) S3 n) :
    ∃ (M : Link (𝓡 3) S3 (n + 1)) (e : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
      (F : PotentialFamily e), M.sublink Fin.castSuccEmb = L ∧
      (∀ i : Fin n, M.sphereLinkingNumber i.castSucc (Fin.last n) = 1) ∧ IsFamily M F := by
  obtain ⟨M, hM, hl, -⟩ := exists_snoc_one L (k := 0) Fin.elim0
  obtain ⟨F, hF⟩ := exists_isFamily M (linking_last hl) (e := M.sphereLinkingNumber)
    fun _ _ _ => rfl
  exact ⟨M, _, F, Link.ext hM, hl, hF⟩

/-- `ζ` does not depend on the numbering of the components of a sublink. -/
theorem sphereZeta_sublink_of_range {L : Link (𝓡 3) S3 n} {a b : ℕ} (ha : 0 < a)
    {f : Fin a ↪ Fin n} {g : Fin b ↪ Fin n} (hfg : Set.range g = Set.range f) :
    sphereZeta (L.sublink g) = sphereZeta (L.sublink f) := by
  obtain rfl : a = b := by
    simpa using (Nat.card_range_of_injective f.injective).symm.trans
      ((congrArg (fun s : Set (Fin n) => Nat.card s) hfg.symm).trans
        (Nat.card_range_of_injective g.injective))
  obtain ⟨M, e, F, rfl, hl, hF⟩ := exists_snoc_isFamily L
  have key : ∀ σ : Fin a ↪ Fin n, sphereZeta ((M.sublink Fin.castSuccEmb).sublink σ) =
      F.zeta (univ.map (σ.trans Fin.castSuccEmb)) := fun σ =>
    hF.sphereZeta_sublink ha (σ.trans Fin.castSuccEmb) (fun i => Fin.castSucc_ne_last _)
      fun i => hl _
  rw [key, key, ← map_map, ← map_map]
  refine congrArg (fun J => F.zeta (J.map Fin.castSuccEmb)) (Finset.coe_injective ?_)
  rw [coe_map, coe_map, coe_univ, Set.image_univ, Set.image_univ, hfg]

/-- Polynomials of the parts of the image of a link. -/
theorem IsPartPolynomial.mapDiffeo {K : Link (𝓡 3) S3 n} {J : Finset (Fin n)}
    {q : AddMonoidAlgebra ℤ (Fin n → ℚ)} (h : IsPartPolynomial K J q)
    (Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) : IsPartPolynomial (K.mapDiffeo Φ) J q := by
  obtain ⟨m, σ, p, hσ, hp, rfl⟩ := h
  have hp' := (Link.isSymmetrizedAlexanderPolynomial_mapDiffeo_iff (L := K.sublink σ) Φ p).2 hp
  have h : (K.mapDiffeo Φ).sublink σ = (K.sublink σ).mapDiffeo Φ := Link.ext fun _ _ => rfl
  exact ⟨m, σ, p, hσ, h ▸ hp', rfl⟩

/-- `ζ` is the same for the image under a diffeomorphism that keeps linking numbers. -/
theorem sphereZeta_mapDiffeo (hn : 0 < n) (L : Link (𝓡 3) S3 n) (Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hΦ : ∀ (M : Link (𝓡 3) S3 (n + 1)) (i j : Fin (n + 1)),
      (M.mapDiffeo Φ).sphereLinkingNumber i j = M.sphereLinkingNumber i j) :
    sphereZeta (L.mapDiffeo Φ) = sphereZeta L := by
  obtain ⟨M, e, F, rfl, hl, hF⟩ := exists_snoc_isFamily L
  have hF' : IsFamily (M.mapDiffeo Φ) F :=
    ⟨fun i j hij => (hF.1 i j hij).trans (hΦ M i j).symm, fun J hJ => (hF.2 J hJ).mapDiffeo _⟩
  have hL : (M.mapDiffeo Φ).sublink Fin.castSuccEmb = (M.sublink Fin.castSuccEmb).mapDiffeo Φ :=
    Link.ext fun _ _ => rfl
  rw [← hL, hF.sphereZeta_sublink hn _ (fun i => Fin.castSucc_ne_last _) hl,
    hF'.sphereZeta_sublink hn _ (fun i => Fin.castSucc_ne_last _) fun i => (hΦ _ _ _).trans (hl i)]

/-- `ζ` is the same for isotopic links. -/
theorem sphereZeta_eq_of_isotopicB {L L' : Link (𝓡 3) S3 n} (hn : 0 < n) (h : L.IsotopicB L') :
    sphereZeta L' = sphereZeta L := by
  obtain ⟨ψ, hψ, h0, h1⟩ := h.exists_diffeomorph_family_sphere
  obtain rfl : L.mapDiffeo (ψ 1) = L' := Link.ext h1
  refine sphereZeta_mapDiffeo hn L (ψ 1) fun M i j => ?_
  have hF : Link.IsSmoothFamily fun u : ℝ => M.mapDiffeo (ψ u) := fun c =>
    hψ.comp (contMDiff_fst.prodMk ((M.contMDiff c).comp contMDiff_snd))
  have h2 := (Link.isotopic_of_isSmoothFamily hF 0 1).sphereLinkingNumber_eq i j
  have h3 : M.mapDiffeo (ψ 0) = M := Link.ext fun c t => by
    show ψ 0 (M c t) = M c t
    rw [h0]
    rfl
  rwa [h3, eq_comm] at h2

/-- Polynomials of the parts of a link with reversed components. -/
theorem IsPartPolynomial.reorient {K : Link (𝓡 3) S3 n} {J : Finset (Fin n)}
    {q : AddMonoidAlgebra ℤ (Fin n → ℚ)} (h : IsPartPolynomial K J q) (ε : Fin n → Bool) :
    IsPartPolynomial (K.reorient ε) J (mapDomain (signExponent (orientSign ε)) q) := by
  obtain ⟨m, σ, p, hσ, hp, rfl⟩ := h
  have h : (K.reorient ε).sublink σ = (K.sublink σ).reorient (ε ∘ σ) := Link.ext fun _ _ => rfl
  refine ⟨m, σ, _, hσ, h ▸ isSymmetrizedAlexanderPolynomial_reorient (ε ∘ σ) hp, ?_⟩
  rw [mapDomain_mapDomain', mapDomain_mapDomain']
  refine congrArg (fun f => mapDomain f p) (funext fun v => funext fun j => ?_)
  rw [comp_apply, comp_apply, signExponent_apply]
  by_cases hj : ∃ i, σ i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [σ.injective.extend_apply, σ.injective.extend_apply]
    rfl
  · rw [extend_apply' _ _ _ hj, extend_apply' _ _ _ hj, Pi.zero_apply, mul_zero]

/-- The potential family of a link with reversed components. -/
theorem IsFamily.exists_reorient {K : Link (𝓡 3) S3 n} {e : Matrix (Fin n) (Fin n) ℤ}
    {F : PotentialFamily e} (hF : IsFamily K F) (ε : Fin n → Bool) :
    ∃ (e' : Matrix (Fin n) (Fin n) ℤ) (G : PotentialFamily e'), IsFamily (K.reorient ε) G ∧
      ∀ J, G.zeta J = F.zeta J := by
  obtain ⟨e', he'⟩ : ∃ e' : Matrix (Fin n) (Fin n) ℤ,
      ∀ i j, e' i j = orientSign ε i * e i j * orientSign ε j := ⟨_, fun _ _ => rfl⟩
  obtain ⟨G, hG⟩ := F.exists_reverse (orientSign_mul_self ε) fun i j _ => he' i j
  refine ⟨_, G, ⟨fun i j hij => ?_, fun J hJ => ?_⟩, fun J => ?_⟩
  · rw [he', hF.1 i j hij, Link.sphereLinkingNumber_reorient]
    simp only [orientSign]
    ring
  · have h := (hF.2 J hJ).reorient ε
    have hs : partSign (orientSign ε) J = 1 ∨ partSign (orientSign ε) J = -1 := by
      rw [partSign]
      split_ifs
      · exact .inl rfl
      · refine mul_self_eq_one_iff.1 ?_
        rw [← prod_mul_distrib]
        exact prod_eq_one fun i _ => orientSign_mul_self ε i
    rw [hG]
    rcases hs with h1 | h1 <;> rw [h1]
    · rwa [one_smul]
    · rw [neg_smul, one_smul]
      exact h.neg
  · rw [PotentialFamily.zeta, hG, linkZeta_reverse (orientSign_mul_self ε)]
    rfl

/-- `ζ` is the same when components are reversed. -/
theorem sphereZeta_reorient (hn : 0 < n) (L : Link (𝓡 3) S3 n) (ε : Fin n → Bool) :
    sphereZeta (L.reorient ε) = sphereZeta L := by
  obtain ⟨M, hM, hl, -⟩ :=
    exists_snoc_sphereLinkingNumber L (orientSign ε) (k := 0) Fin.elim0
  obtain ⟨N, e, F, rfl, hNl, hF⟩ := exists_snoc_isFamily M
  obtain rfl : (N.sublink Fin.castSuccEmb).sublink Fin.castSuccEmb = L := Link.ext hM
  obtain ⟨η, hη, hη'⟩ : ∃ η : Fin (n + 2) → Bool, (∀ i : Fin n, η i.castSucc.castSucc = ε i) ∧
      η (Fin.last n).castSucc = false :=
    ⟨Fin.snoc (α := fun _ => Bool) (Fin.snoc (α := fun _ => Bool) ε false) false, by simp, by simp⟩
  obtain ⟨e', G, hG, hz⟩ := hF.exists_reorient η
  have h1 : (N.reorient η).sublink (Fin.castSuccEmb.trans Fin.castSuccEmb) =
      ((N.sublink Fin.castSuccEmb).sublink Fin.castSuccEmb).reorient ε := Link.ext fun i t =>
    congrArg (fun b => N i.castSucc.castSucc (Link.flip b t)) (hη i)
  rw [← h1, hG.sphereZeta_sublink hn _ (d := (Fin.last n).castSucc) (fun i h => ?_) fun i => ?_, hz]
  · exact (hF.sphereZeta_sublink hn (Fin.castSuccEmb.trans Fin.castSuccEmb)
      (fun i => Fin.castSucc_ne_last _) fun i => hNl _).symm
  · exact Fin.castSucc_ne_last i (Fin.castSucc_injective _ h)
  · have h2 := hl i
    rw [Link.sphereLinkingNumber_sublink, Link.sphereLinkingNumber_symm] at h2
    rw [Link.sphereLinkingNumber_reorient]
    show (bif η i.castSucc.castSucc then -1 else 1) * (bif η (Fin.last n).castSucc then -1 else 1) *
      N.sphereLinkingNumber (Fin.castSuccEmb i.castSucc) (Fin.castSuccEmb (Fin.last n)) = 1
    rw [hη, hη', h2, cond_false, mul_one]
    exact orientSign_mul_self ε i

/-- `ζ` is the same for isotopic links and when components are reversed. -/
theorem sphereZeta_eq_of_isotopicB_reorient {L L' : Link (𝓡 3) S3 n} (hn : 0 < n)
    (ε : Fin n → Bool) (h : (L.reorient ε).IsotopicB L') : sphereZeta L' = sphereZeta L :=
  (sphereZeta_eq_of_isotopicB hn h).trans (sphereZeta_reorient hn L ε)

end FurtherProofs.RationalSurgery.IntegralGamma

end
