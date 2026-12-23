/-
Lescop's coefficient `ζ` of a link, read beside a knot that links every component once.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.IntegralGamma.Proofs.PartFamily

/-!
# The coefficient `ζ` of a link

Beside a link of the 3-sphere there is a knot that links every component once.  The potential
family of the link with this knot gives Lescop's coefficient `ζ` of the link, which does not depend
on the knot.

## Main results

* `FurtherProofs.IntegralGamma.sphereZeta`
-/

noncomputable section

open Finset Function Knot Lescop
open scoped Manifold ContDiff
open Metric (sphere)

namespace FurtherProofs.RationalSurgery.IntegralGamma

open FurtherProofs.RationalSurgery

@[reducible] private def S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m n k : ℕ}

/-- Disjoint components of links of the 3-sphere are the components of one link. -/
theorem exists_link_of_components {c : Fin n → ℝ → S3}
    (h : ∀ i, ∃ (k : ℕ) (L : Link (𝓡 3) S3 k) (j : Fin k), L j = c i)
    (hd : ∀ i j, i ≠ j → ∀ s t, c i s ≠ c j t) : ∃ K : Link (𝓡 3) S3 n, ∀ i, K i = c i := by
  choose k L j hL using h
  exact ⟨{
    toFun := c
    contMDiff' := fun i => hL i ▸ (L i).contMDiff (j i)
    periodic' := fun i => hL i ▸ (L i).periodic (j i)
    mfderiv_ne_zero' := fun i => hL i ▸ (L i).mfderiv_ne_zero (j i)
    injective' := fun a b s t hst => by
      by_cases hab : a = b
      · subst hab
        rw [← hL] at hst
        exact ⟨rfl, ((L a).injective hst).2⟩
      · exact absurd hst (hd a b hab s t) }, fun i => rfl⟩

/-- The coefficient `ζ` of a part of a part of a link. -/
theorem IsFamily.zeta_eq {K : Link (𝓡 3) S3 n} {e : Matrix (Fin n) (Fin n) ℤ}
    {F : PotentialFamily e} (hF : IsFamily K F) {M : Link (𝓡 3) S3 m} (σ : Fin m ↪ Fin n)
    (hσ : K.sublink σ = M) {e' : Matrix (Fin m) (Fin m) ℤ} {G : PotentialFamily e'}
    (hG : IsFamily M G) {d : Fin m} (hd : ∀ i, i ≠ d → M.sphereLinkingNumber i d = 1)
    {J : Finset (Fin m)} (hJ : J.Nonempty) : G.zeta J = F.zeta (J.map σ) := by
  subst hσ
  obtain ⟨G', hG', h⟩ := hF.exists_sublink σ (e' := e') fun i j hij => by
    rw [hG.1 i j hij, Link.sphereLinkingNumber_sublink, hF.1 _ _ (σ.injective.ne hij)]
  rw [← h, PotentialFamily.zeta, PotentialFamily.zeta, hG.poly_eq hd hG' hJ]

/-- `z` is the coefficient `ζ` of a link, read beside a knot that links every component once. -/
def IsZeta (L : Link (𝓡 3) S3 n) (z : ℚ) : Prop :=
  ∃ (M : Link (𝓡 3) S3 (n + 1)) (e : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (F : PotentialFamily e),
    (∀ i t, M i.castSucc t = L i t) ∧
    (∀ i : Fin n, M.sphereLinkingNumber i.castSucc (Fin.last n) = 1) ∧ IsFamily M F ∧
    F.zeta (univ.map Fin.castSuccEmb) = z

/-- The last component of such a link, with the condition on all the others. -/
theorem linking_last {M : Link (𝓡 3) S3 (n + 1)}
    (h : ∀ i : Fin n, M.sphereLinkingNumber i.castSucc (Fin.last n) = 1) (i : Fin (n + 1))
    (hi : i ≠ Fin.last n) : M.sphereLinkingNumber i (Fin.last n) = 1 := by
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
  exact h i

/-- Beside a link there is a knot that links every component once. -/
theorem exists_snoc_one (L : Link (𝓡 3) S3 n) (A : Fin k → Link (𝓡 3) S3 1) :
    ∃ M : Link (𝓡 3) S3 (n + 1), (∀ i t, M i.castSucc t = L i t) ∧
      (∀ i : Fin n, M.sphereLinkingNumber i.castSucc (Fin.last n) = 1) ∧
      ∀ j s t, M (Fin.last n) s ≠ A j 0 t := by
  obtain ⟨M, hM, hl, hA⟩ := exists_snoc_sphereLinkingNumber L (fun _ => 1) A
  exact ⟨M, hM, fun i => by rw [Link.sphereLinkingNumber_symm, hl], hA⟩

theorem exists_isZeta (L : Link (𝓡 3) S3 n) : ∃ z, IsZeta L z := by
  obtain ⟨M, hM, hl, -⟩ := exists_snoc_one L (k := 0) Fin.elim0
  obtain ⟨F, hF⟩ := exists_isFamily M (linking_last hl) (e := M.sphereLinkingNumber)
    fun _ _ _ => rfl
  exact ⟨_, M, _, F, hM, hl, hF, rfl⟩

/-- The coefficients beside two disjoint knots agree. -/
theorem IsFamily.zeta_eq_of_disjoint (hn : 0 < n) {M M' : Link (𝓡 3) S3 (n + 1)}
    (h : ∀ (i : Fin n) t, M' i.castSucc t = M i.castSucc t)
    (hl : ∀ i : Fin n, M.sphereLinkingNumber i.castSucc (Fin.last n) = 1)
    (hl' : ∀ i : Fin n, M'.sphereLinkingNumber i.castSucc (Fin.last n) = 1)
    (hd : ∀ s t, M (Fin.last n) s ≠ M' (Fin.last n) t)
    {e e' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} {F : PotentialFamily e} {F' : PotentialFamily e'}
    (hF : IsFamily M F) (hF' : IsFamily M' F') :
    F'.zeta (univ.map Fin.castSuccEmb) = F.zeta (univ.map Fin.castSuccEmb) := by
  obtain ⟨K, hK, hK'⟩ : ∃ K : Link (𝓡 3) S3 (n + 2), (∀ i : Fin (n + 1), K i.castSucc = M i) ∧
      K (Fin.last (n + 1)) = M' (Fin.last n) := by
    let c : Fin (n + 2) → ℝ → S3 := Fin.snoc (α := fun _ => ℝ → S3) M (M' (Fin.last n))
    have hc : ∀ i : Fin (n + 1), c i.castSucc = M i := fun i => Fin.snoc_castSucc ..
    have hc' : c (Fin.last (n + 1)) = M' (Fin.last n) := Fin.snoc_last ..
    have hdis : ∀ (i : Fin (n + 1)) s t, M i s ≠ M' (Fin.last n) t := fun i s t => by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      · rw [← h]
        exact fun e => Fin.castSucc_ne_last i (M'.injective e).1
      · exact hd s t
    obtain ⟨K, hK⟩ := exists_link_of_components (c := c) (by
      intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      · exact ⟨_, M, i, (hc i).symm⟩
      · exact ⟨_, M', _, hc'.symm⟩) (by
      intro i j hij s t
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · rw [hc, hc]
        exact fun e => hij (congrArg Fin.castSucc (M.injective e).1)
      · rw [hc, hc']
        exact hdis i s t
      · rw [hc, hc']
        exact (hdis j t s).symm
      · exact absurd rfl hij)
    exact ⟨K, fun i => (hK _).trans (hc i), (hK _).trans hc'⟩
  obtain ⟨N, hN, hNl, -⟩ := exists_snoc_one K (k := 0) Fin.elim0
  obtain ⟨G, hG⟩ := exists_isFamily N (linking_last hNl) (e := N.sphereLinkingNumber)
    fun _ _ _ => rfl
  obtain ⟨τ, hτ, hτ'⟩ : ∃ τ : Fin (n + 1) ↪ Fin (n + 3),
      (∀ i : Fin n, τ i.castSucc = i.castSucc.castSucc.castSucc) ∧
      τ (Fin.last n) = (Fin.last (n + 1)).castSucc := by
    have hmem : (Fin.last (n + 1)).castSucc ∉ Set.range
        (Fin.castSuccEmb.trans (Fin.castSuccEmb.trans (Fin.castSuccEmb (n := n + 2)))) := by
      rintro ⟨i, hi⟩
      exact Fin.castSucc_ne_last _ (Fin.castSucc_injective _ hi)
    exact ⟨Fin.Embedding.snoc _ hmem, fun i => Fin.Embedding.snoc_castSucc,
      Fin.Embedding.snoc_last⟩
  have hne : (univ.map (Fin.castSuccEmb (n := n))).Nonempty := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact univ_nonempty.map
  have h1 : N.sublink (Fin.castSuccEmb.trans Fin.castSuccEmb) = M := Link.ext fun i t =>
    (hN _ t).trans (congrFun (hK i) t)
  have h2 : N.sublink τ = M' := Link.ext fun i t => by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · rw [h]
      exact (congrArg (fun a => N a t) (hτ i)).trans ((hN _ t).trans (congrFun (hK _) t))
    · exact (congrArg (fun a => N a t) hτ').trans ((hN _ t).trans (congrFun hK' t))
  rw [hG.zeta_eq _ h1 hF (linking_last hl) hne, hG.zeta_eq τ h2 hF' (linking_last hl') hne,
    map_map, map_map]
  exact congrArg _ (congrArg (univ.map ·) (Embedding.ext hτ))

/-- **`ζ` does not depend on the knot** beside the link. -/
theorem IsZeta.unique (hn : 0 < n) {L : Link (𝓡 3) S3 n} {z z' : ℚ} (h : IsZeta L z)
    (h' : IsZeta L z') : z' = z := by
  obtain ⟨M, e, F, hM, hl, hF, rfl⟩ := h
  obtain ⟨M', e', F', hM', hl', hF', rfl⟩ := h'
  obtain ⟨N, hN, hNl, hd⟩ := exists_snoc_one L
    ![M.component (Fin.last n), M'.component (Fin.last n)]
  obtain ⟨G, hG⟩ := exists_isFamily N (linking_last hNl) (e := N.sphereLinkingNumber)
    fun _ _ _ => rfl
  rw [hG.zeta_eq_of_disjoint hn (fun i t => (hM i t).trans (hN i t).symm) hNl hl (hd 0) hF,
    hG.zeta_eq_of_disjoint hn (fun i t => (hM' i t).trans (hN i t).symm) hNl hl' (hd 1) hF']

/-- Lescop's coefficient `ζ` of a link of the sphere. -/
def sphereZeta (L : Link (𝓡 3) S3 n) : ℚ :=
  (exists_isZeta L).choose

theorem isZeta_sphereZeta (L : Link (𝓡 3) S3 n) : IsZeta L (sphereZeta L) :=
  (exists_isZeta L).choose_spec

theorem IsZeta.sphereZeta_eq (hn : 0 < n) {L : Link (𝓡 3) S3 n} {z : ℚ} (h : IsZeta L z) :
    sphereZeta L = z :=
  h.unique hn (isZeta_sphereZeta L)

/-- **`ζ` of a part of a link** is read in every family of the link, when a component outside the
part links every component of the part once. -/
theorem IsFamily.sphereZeta_sublink {K : Link (𝓡 3) S3 k} {e : Matrix (Fin k) (Fin k) ℤ}
    {F : PotentialFamily e} (hF : IsFamily K F) (hn : 0 < n) (σ : Fin n ↪ Fin k) {d : Fin k}
    (hd : ∀ i, σ i ≠ d) (hl : ∀ i, K.sphereLinkingNumber (σ i) d = 1) :
    sphereZeta (K.sublink σ) = F.zeta (univ.map σ) := by
  have hdσ : d ∉ Set.range σ := fun ⟨i, hi⟩ => hd i hi
  obtain ⟨G, hG, hz⟩ := hF.exists_sublink (Fin.Embedding.snoc σ hdσ)
    (e' := fun i j => e (Fin.Embedding.snoc σ hdσ i) (Fin.Embedding.snoc σ hdσ j)) fun _ _ _ => rfl
  refine IsZeta.sphereZeta_eq hn ⟨_, _, G, fun i t => ?_, fun i => ?_, hG, ?_⟩
  · exact congrArg (fun a => K a t) Fin.Embedding.snoc_castSucc
  · rw [Link.sphereLinkingNumber_sublink, Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last, hl]
  · rw [hz, map_map]
    exact congrArg _ (congrArg (univ.map ·)
      (Embedding.ext fun i => Fin.Embedding.snoc_castSucc (ha := hdσ)))

end FurtherProofs.RationalSurgery.IntegralGamma

end
