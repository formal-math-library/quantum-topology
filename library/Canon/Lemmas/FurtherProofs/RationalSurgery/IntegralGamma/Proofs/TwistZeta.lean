/-
Lescop's twist data of a blow-down, from symmetrised Alexander polynomials.
-/
import Canon.Kirby.FennRourke
import Canon.Lemmas.FurtherProofs.RationalSurgery.IntegralGamma.Proofs.KnotZeta
import Canon.Lemmas.FurtherProofs.RationalSurgery.IntegralGamma.Proofs.TwistPolynomial
import Canon.Lemmas.FurtherProofs.RationalSurgery.IntegralGamma.Proofs.ZetaInvariance

/-!
# Twist data of a blow-down

A blow-down twists a link about an unknotted component.  The potential families of the link and of
the twisted link, each with a knot that links every component once, are twist data for the change
of the coefficients `ζ`.

## Main results

* `FurtherProofs.IntegralGamma.exists_twistData`
-/

noncomputable section

open AddMonoidAlgebra FurtherProofs.RationalSurgery.AddMonoidAlgebra Finset Function Knot Lescop
  Real
open scoped Manifold ContDiff
open Metric (sphere)

namespace FurtherProofs.RationalSurgery.IntegralGamma

open FurtherProofs.RationalSurgery

@[reducible] private def S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m n : ℕ}

/-- The polynomial of the whole link. -/
theorem IsPartPolynomial.isSymmetrizedAlexanderPolynomial {K : Link (𝓡 3) S3 n}
    {q : AddMonoidAlgebra ℤ (Fin n → ℚ)} (h : IsPartPolynomial K univ q) :
    K.IsSymmetrizedAlexanderPolynomial q := by
  obtain ⟨p, hp, rfl⟩ := h.exists_of_map_eq (σ := .refl _) map_refl
  have he : (fun v : Fin n → ℚ => extend (Embedding.refl (Fin n)) v 0) = fun v => v :=
    funext fun v => funext fun i => (Embedding.refl (Fin n)).injective.extend_apply v 0 i
  rw [he, mapDomain_id']
  exact hp

/-- **Twist data of a link with a component on the great circle.**  The other components are
numbered by `κ`, and one of them links all the others and the great circle once. -/
theorem exists_twistData {κ : Type} [Fintype κ] [DecidableEq κ] {K K' : Link (𝓡 3) S3 n}
    {u : Fin n} {ε : ℤ} (hu : ∀ t, (K u t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0])
    (hK : ∀ i t, K' i t = Kirby.fullTwistSphere (-ε) (K i t)) (g : Option κ ≃ Fin n)
    (hg : g none = u) {e : Matrix κ κ ℤ} {l : κ → ℤ}
    (hl : ∀ i, K.sphereLinkingNumber u (g (some i)) = l i)
    (he : ∀ i j, i ≠ j → K.sphereLinkingNumber (g (some i)) (g (some j)) = e i j) {a : κ}
    (ha : l a = 1) (hea : ∀ i, i ≠ a → e i a = 1) :
    ∃ T : TwistData e l ε,
      (∀ (k : ℕ) (σ : Fin k ↪ Option κ), 0 < k → (∀ i, σ i ≠ some a) →
        sphereZeta (K.sublink (σ.trans g.toEmbedding)) = T.source.zeta (univ.map σ)) ∧
      ∀ (k : ℕ) (σ : Fin k ↪ κ), 0 < k →
        sphereZeta (K'.sublink (σ.trans (Embedding.some.trans g.toEmbedding))) =
          T.target.zeta (univ.map σ) := by
  have hd : ∀ i, i ≠ g (some a) → K.sphereLinkingNumber i (g (some a)) = 1 := fun i hi => by
    obtain ⟨o, rfl⟩ := g.surjective i
    rcases o with _ | b
    · rw [hg, hl, ha]
    · have hb : b ≠ a := fun h => hi (h ▸ rfl)
      rw [he b a hb, hea b hb]
  obtain ⟨F₀, hF₀⟩ := exists_isFamily K hd (e := K.sphereLinkingNumber) fun _ _ _ => rfl
  obtain ⟨N, e₁, G₁, hN, hNl, hG₁⟩ := exists_snoc_isFamily K'
  obtain ⟨G₀, hG₀, hG₀z⟩ := hG₁.exists_sublink Fin.castSuccEmb
    (e' := e₁.submatrix Fin.castSuccEmb Fin.castSuccEmb) fun _ _ _ => rfl
  rw [hN] at hG₀
  have hl' : ∀ i, K.sphereLinkingNumber (g (some i)) u = l i := fun i => by
    rw [Link.sphereLinkingNumber_symm, hl]
  obtain ⟨F, hF⟩ := F₀.exists_comap g.toEmbedding (consMatrix e l ε) fun i j hij => by
    rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl hij
    · exact (hl j).symm.trans (congrArg (K.sphereLinkingNumber · _) hg.symm)
    · exact (hl' i).symm.trans (congrArg (K.sphereLinkingNumber _) hg.symm)
    · exact (he i j fun h => hij (congrArg some h)).symm
  obtain ⟨G, hG⟩ := G₀.exists_comap g.toEmbedding (consMatrix (blowDownMatrix e l ε) l ε)
    fun i j hij => by
      refine Eq.trans ?_ ((hG₀.1 _ _ (g.injective.ne hij)).trans
        (Kirby.sphereLinkingNumber_twistedLink hu hK (g.injective.ne hij))).symm
      rcases i with _ | i <;> rcases j with _ | j
      · exact absurd rfl hij
      · rw [hg, hl, Link.sphereLinkingNumber_self, mul_zero, zero_mul, add_zero]
        rfl
      · rw [hg, hl', Link.sphereLinkingNumber_self, mul_zero, add_zero]
        rfl
      · rw [he i j fun h => hij (congrArg some h), hl, hl', neg_mul, neg_mul, ← sub_eq_add_neg]
        rfl
  have hun : (univ : Finset (Fin n)).Nonempty := ⟨u, mem_univ u⟩
  have huniv : (univ : Finset (Option κ)).map g.toEmbedding = univ := map_univ_equiv g
  have htr : ∀ p : AddMonoidAlgebra ℤ (Fin n → ℚ),
      mapDomain (compExponent g) (mapDomain
        (twistVector u fun i => -ε * K.sphereLinkingNumber u i) p) =
      mapDomain (partTwist l ε univ) (mapDomain (compExponent g) p) := fun p => by
    rw [Lescop.mapDomain_mapDomain, Lescop.mapDomain_mapDomain]
    refine congrArg (fun f => mapDomain f p) (funext fun v => funext fun o => ?_)
    rcases o with _ | i
    · simp [partTwist_apply, hg, twistVector_apply]
    · simp only [comp_apply, compExponent_apply, partTwist_apply, mem_univ, if_true,
        Option.elim_some, hg, hl, twistVector_apply]
      push_cast
      ring
  obtain ⟨T, hT, hT'⟩ := Lescop.exists_twistData F G ha
    (fun i hi => .inr (by rw [hea i hi]; exact one_ne_zero)) (by
      rw [hG, hF, huniv]
      rcases eq_or_eq_neg_of_isSymmetrizedAlexanderPolynomial
        (isSymmetrizedAlexanderPolynomial_twist hu hK
          (hF₀.2 univ hun).isSymmetrizedAlexanderPolynomial)
        (hG₀.2 univ hun).isSymmetrizedAlexanderPolynomial with h | h
      · exact .inl ((congrArg (mapDomain _) h).trans (htr _))
      · exact .inr ((congrArg (mapDomain _) h).trans ((mapDomain_neg' _ _).trans
          (congrArg Neg.neg (htr _)))))
  refine ⟨T, fun k σ hk hσ => ?_, fun k σ hk => ?_⟩
  · rw [PotentialFamily.zeta, hT, hF, linkZeta_mapDomain_comp, map_map]
    refine hF₀.sphereZeta_sublink hk _ (d := g (some a)) (fun i h => hσ i (g.injective h)) fun i =>
      hd _ fun h => hσ i (g.injective h)
  · rw [PotentialFamily.zeta, hT', linkZeta_mapDomain_comp, hG, linkZeta_mapDomain_comp, map_map,
      map_map]
    subst hN
    refine Eq.trans ?_ (hG₀z _).symm
    rw [map_map]
    exact hG₁.sphereZeta_sublink hk ((σ.trans (Embedding.some.trans g.toEmbedding)).trans
      Fin.castSuccEmb) (fun i => Fin.castSucc_ne_last _) fun i => hNl _

/-- An injection that misses one element numbers the elements with that one. -/
theorem exists_option_equiv {k : Fin m} {f : Fin n ↪ Fin m} (hf : Set.range f = {k}ᶜ) :
    ∃ σ : Option (Fin n) ≃ Fin m, σ none = k ∧ ∀ i, σ (some i) = f i :=
  ⟨(Equiv.optionCongr ((Equiv.ofInjective f f.injective).trans (Equiv.setCongr hf))).trans
    (Equiv.optionSubtypeNe k), rfl, fun _ => rfl⟩

variable {L : IntFramedLink (𝓡 3) S3 m} {L' : IntFramedLink (𝓡 3) S3 n}

/-- **Twist data of a blow-down.** -/
theorem exists_twistData_of_blowDown (h : Kirby.IsFennRourkeBlowDown L L') :
    ∃ (k : Fin m) (f : Fin n ↪ Fin m) (σ : Option (Fin n) ≃ Fin m)
      (T : TwistData (auxMatrix ((L.toLink.linkingMatrix L.framing).submatrix f f))
        (auxVector fun a => L.toLink.linkingMatrix L.framing k (f a)) (L.framing k)),
      Set.range f = {k}ᶜ ∧ (L.framing k = 1 ∨ L.framing k = -1) ∧ σ none = k ∧
      (∀ a, σ (some a) = f a) ∧
      (∀ a b, L'.toLink.linkingMatrix L'.framing a b =
        L.toLink.linkingMatrix L.framing (f a) (f b) - L.framing k *
          L.toLink.linkingMatrix L.framing (f a) k * L.toLink.linkingMatrix L.framing k (f b)) ∧
      T.source.zeta {none} = -1 / 24 ∧
      (∀ J : Finset (Option (Fin n)), J.Nonempty →
        sphereZeta (L.toLink.sublink ((J.map σ.toEmbedding).orderEmbOfFin rfl).toEmbedding) =
          T.source.zeta (J.map Embedding.some.optionMap)) ∧
      ∀ J : Finset (Fin n), J.Nonempty →
        sphereZeta (L'.toLink.sublink (J.orderEmbOfFin rfl).toEmbedding) =
          T.target.zeta (J.map .some) := by
  obtain ⟨k, f, ψ, hf, hε, hψ, hcirc, hL'⟩ := h
  have hfk : ∀ i, f i ≠ k := fun i => (hf.le ⟨i, rfl⟩ :)
  have hM := Kirby.linkingMatrix_apply_of_fullTwist L.toLink L'.toLink L.framing L'.framing k f ψ
    hfk hψ hcirc (fun i => (hL' i).1) fun i => (hL' i).2
  obtain ⟨σ, hσ, hσ'⟩ := exists_option_equiv hf
  obtain ⟨N, hN, hNl, -⟩ :=
    exists_snoc_one (L.toLink.mapDiffeo ψ) (k := 0) Fin.elim0
  have hNk : ∀ t, (N k.castSucc t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0] :=
    fun t => by rw [hN]; exact hcirc t
  obtain ⟨N', hN'⟩ := Kirby.exists_twistedLink hNk (-L.framing k)
  obtain ⟨g, hg, hg0, hgs⟩ : ∃ g : Option (Option (Fin n)) ≃ Fin (m + 1), g none = k.castSucc ∧
      g (some none) = Fin.last m ∧ ∀ a, g (some (some a)) = (f a).castSucc :=
    ⟨(Equiv.swap none (some none)).trans ((Equiv.optionCongr σ).trans finSuccEquivLast.symm),
      by simp [hσ], by simp, fun a => by simp [Equiv.swap_apply_of_ne_of_ne, hσ']⟩
  have hNl' : ∀ b : Fin m, N.sphereLinkingNumber (Fin.last m) b.castSucc = 1 := fun b => by
    rw [Link.sphereLinkingNumber_symm, hNl]
  have hold : ∀ a b : Fin m, a ≠ b → N.sphereLinkingNumber a.castSucc b.castSucc =
      L.toLink.linkingMatrix L.framing a b := fun a b hab => by
    rw [Link.linkingMatrix_apply_of_ne _ _ hab, ← Link.sphereLinkingNumber_mapDiffeo L.toLink ψ hψ,
      ← Link.ext (L := N.sublink Fin.castSuccEmb) hN, Link.sphereLinkingNumber_sublink]
    rfl
  obtain ⟨T, hT, hT'⟩ := exists_twistData hNk hN' g hg
    (e := auxMatrix ((L.toLink.linkingMatrix L.framing).submatrix f f))
    (l := auxVector fun a => L.toLink.linkingMatrix L.framing k (f a)) (fun o => by
      rcases o with _ | a
      · rw [hg0, hNl]
        rfl
      · rw [hgs, hold _ _ (hfk a).symm]
        rfl) (fun o o' h => by
      rcases o with _ | a <;> rcases o' with _ | b
      · exact absurd rfl h
      · rw [hg0, hgs, hNl']
        rfl
      · rw [hg0, hgs, hNl]
        rfl
      · rw [hgs, hgs, hold _ _ (f.injective.ne fun e => h (congrArg some e))]
        rfl) (a := none) rfl fun o ho => by
      rcases o with _ | a
      · exact absurd rfl ho
      · rfl
  refine ⟨k, f, σ, T, hf, hε, hσ, hσ', hM, ?_, fun J hJ => ?_, fun J hJ => ?_⟩
  · let c : Fin 1 ↪ Option (Option (Fin n)) := ⟨fun _ => none, injective_of_subsingleton _⟩
    have hc : N.sublink (c.trans g.toEmbedding) = unknot.toSphere := Link.ext fun i t => by
      rw [← SphereTube.greatCircle_eq_unknot_toSphere]
      refine Subtype.ext (Eq.trans ?_ (SphereTube.coe_greatCircle i t).symm)
      rw [← hNk, ← hg]
      rfl
    have h := hT 1 c one_pos fun _ => (Option.some_ne_none _).symm
    rw [hc, sphereZeta_unknot, univ_unique, map_singleton] at h
    exact h.symm
  · have hJ' := map_orderEmbOfFin_univ (J.map σ.toEmbedding) rfl
    have hgσ : ∀ i, g (Embedding.some.optionMap (σ.symm i)) = i.castSucc := fun i => by
      obtain ⟨o, rfl⟩ := σ.surjective i
      rw [σ.symm_apply_apply]
      rcases o with _ | a
      · exact hg.trans (congrArg _ hσ.symm)
      · exact (hgs a).trans (congrArg _ (hσ' a).symm)
    have hmap : (J.map σ.toEmbedding).map (σ.symm.toEmbedding.trans Embedding.some.optionMap) =
        J.map Embedding.some.optionMap := by
      rw [Finset.map_map]
      exact congrArg (J.map ·) (Embedding.ext fun o =>
        congrArg Embedding.some.optionMap (σ.symm_apply_apply o))
    have h := hT _ (((J.map σ.toEmbedding).orderEmbOfFin rfl).toEmbedding.trans
      (σ.symm.toEmbedding.trans Embedding.some.optionMap)) (card_pos.2 hJ.map) fun i hi => by
        have := (hgσ _).symm.trans ((congrArg g hi).trans hg0)
        exact Fin.castSucc_ne_last _ this
    rw [← Finset.map_map, hJ', hmap] at h
    refine (sphereZeta_mapDiffeo (card_pos.2 hJ.map) _ ψ fun M i j =>
      Link.sphereLinkingNumber_mapDiffeo M ψ hψ i j).symm.trans
        ((congrArg sphereZeta (Link.ext fun i t => ?_)).trans h)
    exact ((congrArg (fun a => N a t) (hgσ _)).trans (hN _ t)).symm
  · have h := hT' _ ((J.orderEmbOfFin rfl).toEmbedding.trans .some) (card_pos.2 hJ)
    rw [← Finset.map_map, map_orderEmbOfFin_univ] at h
    refine Eq.trans (congrArg sphereZeta (Link.ext fun i t => Subtype.ext ?_)) h
    refine ((hL' _).1 t).trans (Eq.trans ?_ (congrArg (fun a => (N' a t).1) (hgs _)).symm)
    rw [hN', Kirby.coe_fullTwistSphere, hN]
    rfl

end FurtherProofs.RationalSurgery.IntegralGamma

end
