/-
Seifert matrices of the reverse and of the mirror image of a link in Euclidean 3-space.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.SeifertForm
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.SeifertMatrixIsotopy
import Canon.Lemmas.Surface.TypeCompact

/-!
# Seifert matrices of the reverse and of the mirror image of a link

Reversing the direction of every component of a link `L` in `ℝ³` turns a Seifert matrix `S` of `L`
into its transpose, and the reflection `(x, y, z) ↦ (x, y, -z)` turns it into `-Sᵀ`.

A Seifert surface `F` of `L`, with the opposite orientation, is a Seifert surface of the reverse
link: its positive unit normal field is `-ν`, where `ν` is the one of `F`.  For closed curves
`a`, `b` of `F` the linking number of `a` with the push-off of `b` along `-ν` is the linking
number of the push-off of `a` along `ν` with `b`, both curves being moved by the amount of the
push-off along `ν`, and the linking number is symmetric.

The mirror image of `F` is a Seifert surface of the mirror image of `L`.  A reflection reverses
the orientation of `ℝ³`, so the positive unit normal field of the image surface is the negative
of the reflected field `ν`; a reflection changes the sign of the linking number.

## Main results

* `Knot.exists_seifertSurface_reverse`: the clauses of the definition of a Seifert matrix for
  `L`, a surface `F`, its normal field `ν` and the matrix `S` give the same clauses for the
  reverse of `L`, the surface `F`, the normal field `-ν` and the transpose of `S`.
* `Knot.exists_seifertSurface_mirror`: they give the same clauses for the mirror image of `L`,
  the mirror image of `F`, the negative of the reflected normal field and the matrix `-Sᵀ`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- **The transpose of a Seifert matrix is a Seifert matrix of the reverse link.**  Let `F` be a
compact connected surface with boundary `L`, let `ν` be its unit normal field for which the
orientation of `F` induces the directions of the components of `L`, and let `S` be the matrix of
the linking numbers `lk (aᵢ, aⱼ⁺)` of closed curves of `F` whose classes form a basis of the first
homology of `F` with their push-offs along `ν`.  Then `F` is such a surface for the reverse of
`L` with the unit normal field `-ν`, and the matrix of the same curves pushed off along `-ν` is
the transpose of `S`.  The hypotheses and the conclusion are the clauses of the definition of a
Seifert matrix. -/
theorem exists_seifertSurface_reverse {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : ∃ g, Surface.IsOfType F g n 0)
    (hint : ∀ p ∈ F \ L.carrier, IsSurfaceAt F p)
    (hedge : ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p)
    (hν : ContDiff ℝ ∞ ν) (h1 : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 →
        inner ℝ (ν (γ 0)) w = 0 ∧ ∀ i t, γ 0 = L i t →
          0 ≤ (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (L i) t).ofLp]).det)
    {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : ∃ (x₀ : F) (a : Fin r → C(Circle, F))
      (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀)))),
      (∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ i, ∃ g : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop g (a i) ∧
        b i = Additive.ofMul (Abelianization.of g)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
        S i j = curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
            ε • ν (a j (Circle.exp t)))) :
    ((∃ g, Surface.IsOfType F g n 0) ∧
        (∀ p ∈ F \ L.reverse.carrier, IsSurfaceAt F p) ∧
        (∀ p ∈ L.reverse.carrier, IsSurfaceWithEdgeAt F L.reverse.carrier p) ∧
        ContDiff ℝ ∞ (fun p => -ν p) ∧ (∀ p ∈ F, ‖-ν p‖ = 1) ∧
        ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
          (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 →
            inner ℝ (-ν (γ 0)) w = 0 ∧ ∀ i t, γ 0 = L.reverse i t →
              0 ≤ (Matrix.of ![w.ofLp, (-ν (γ 0)).ofLp, (deriv (L.reverse i) t).ofLp]).det) ∧
      ∃ (x₀ : F) (a : Fin r → C(Circle, F))
        (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀)))),
        (∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
        (∀ i, ∃ g : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop g (a i) ∧
          b i = Additive.ofMul (Abelianization.of g)) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
          S.transpose i j =
            curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
              (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
                ε • -ν (a j (Circle.exp t))) := by
  have hcar : L.reverse.carrier = L.carrier := L.carrier_reverse
  have hder : ∀ i t, deriv (L.reverse i) t = -deriv (L i) (-t) := by
    intro i t
    have e : (L.reverse i : ℝ → EuclideanSpace ℝ (Fin 3)) = fun s => L i (-s) := rfl
    rw [e, deriv_comp_neg]
  obtain ⟨g, hg⟩ := hF
  have hcomp : IsCompact F := isCompact_iff_compactSpace.2 hg.compactSpace
  obtain ⟨x₀, a, b, ha, hb, hlk⟩ := hS
  obtain ⟨ε₀, hε₀, hside⟩ := exists_pos_forall_sub_smul_ne_add_smul hcomp hint hedge
    hν.continuous.continuousOn h1 (fun γ w hγ hw => (ho γ w hγ hw).1)
  have hper : ∀ i, Function.Periodic
      (fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi) := by
    intro i t
    simp only [Circle.periodic_exp t]
  refine ⟨⟨⟨g, hg⟩, ?_, ?_, hν.neg, fun p hp => by rw [norm_neg, h1 p hp], ?_⟩,
    x₀, a, b, ha, hb, ?_⟩
  · rw [hcar]
    exact hint
  · rw [hcar]
    exact hedge
  · intro γ w hγ hw
    refine ⟨by rw [inner_neg_left, (ho γ w hγ hw).1, neg_zero], ?_⟩
    intro i t hit
    have h := (ho γ w hγ hw).2 i (-t) hit
    rw [hder]
    convert h using 1
    simp [Matrix.det_fin_three]
  · have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ε₀ :=
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds
    filter_upwards [hlk, hε, self_mem_nhdsWithin] with ε hε hlt hpos i j
    have hpos' : (0 : ℝ) < ε := hpos
    have hne := hside ε hpos' hlt
    rw [Matrix.transpose_apply, hε j i]
    unfold curveLinkingNumber
    have e1 := linkingIntegral_add_smul_eq_sub_smul hν hne (ha j) (ha i) (hper j) (hper i)
      (fun t => (a j (Circle.exp t)).2) (fun t => (a i (Circle.exp t)).2)
    have e2 : linkingIntegral
        (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) - ε • ν (a j (Circle.exp t)))
        (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) =
        linkingIntegral (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) -
            ε • ν (a j (Circle.exp t))) := by
      have hνa : ContDiff ℝ ∞ fun t => ν (a j (Circle.exp t)) := hν.comp (ha j)
      have hc₁ : ContDiff ℝ 1 fun t =>
          (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) - ε • ν (a j (Circle.exp t)) :=
        ((ha j).sub (hνa.const_smul ε)).of_le ENat.LEInfty.out
      have hc₂ : ContDiff ℝ 1 fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) :=
        (ha i).of_le ENat.LEInfty.out
      refine linkingIntegral_symm hc₁ hc₂ ?_
      · intro s t h
        have := hne 1 ⟨zero_le_one, le_refl _⟩ _ (a j (Circle.exp s)).2 _ (a i (Circle.exp t)).2
        apply this
        simpa using h
    rw [e1, e2]
    congr 3
    funext t
    rw [smul_neg, sub_eq_add_neg]

/-- **The negative transpose of a Seifert matrix is a Seifert matrix of the mirror image.**  Let
`F` be a compact connected surface with boundary `L`, let `ν` be its unit normal field for which
the orientation of `F` induces the directions of the components of `L`, and let `S` be the matrix
of the linking numbers `lk (aᵢ, aⱼ⁺)` of closed curves of `F` whose classes form a basis of the
first homology of `F` with their push-offs along `ν`.  Let `ρ` be the reflection
`(x, y, z) ↦ (x, y, -z)`.  Then `ρ(F)` is such a surface for the mirror image of `L` with the unit
normal field `q ↦ -ρ (ν (ρ q))`, and the matrix of the reflected curves pushed off along this
field is `-Sᵀ`.  The hypotheses and the conclusion are the clauses of the definition of a Seifert
matrix. -/
theorem exists_seifertSurface_mirror {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : ∃ g, Surface.IsOfType F g n 0)
    (hint : ∀ p ∈ F \ L.carrier, IsSurfaceAt F p)
    (hedge : ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p)
    (hν : ContDiff ℝ ∞ ν) (h1 : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 →
        inner ℝ (ν (γ 0)) w = 0 ∧ ∀ i t, γ 0 = L i t →
          0 ≤ (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (L i) t).ofLp]).det)
    {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : ∃ (x₀ : F) (a : Fin r → C(Circle, F))
      (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀)))),
      (∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ i, ∃ g : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop g (a i) ∧
        b i = Additive.ofMul (Abelianization.of g)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
        S i j = curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
            ε • ν (a j (Circle.exp t)))) :
    ((∃ g, Surface.IsOfType (mirrorMap '' F) g n 0) ∧
        (∀ p ∈ mirrorMap '' F \ L.mirror.carrier, IsSurfaceAt (mirrorMap '' F) p) ∧
        (∀ p ∈ L.mirror.carrier, IsSurfaceWithEdgeAt (mirrorMap '' F) L.mirror.carrier p) ∧
        ContDiff ℝ ∞ (fun q => -mirrorMap (ν (mirrorMap q))) ∧
        (∀ p ∈ mirrorMap '' F, ‖-mirrorMap (ν (mirrorMap p))‖ = 1) ∧
        ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
          (∀ s, 0 ≤ s → γ s ∈ mirrorMap '' F) → HasDerivWithinAt γ w (Set.Ici 0) 0 →
            inner ℝ (-mirrorMap (ν (mirrorMap (γ 0)))) w = 0 ∧ ∀ i t, γ 0 = L.mirror i t →
              0 ≤ (Matrix.of ![w.ofLp, (-mirrorMap (ν (mirrorMap (γ 0)))).ofLp,
                (deriv (L.mirror i) t).ofLp]).det) ∧
      ∃ (x₀ : mirrorMap '' F) (a : Fin r → C(Circle, mirrorMap '' F))
        (b : Module.Basis (Fin r) ℤ
          (Additive (Abelianization (FundamentalGroup (mirrorMap '' F) x₀)))),
        (∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
        (∀ i, ∃ g : FundamentalGroup (mirrorMap '' F) x₀,
          FundamentalGroup.RepresentsLoop g (a i) ∧
            b i = Additive.ofMul (Abelianization.of g)) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
          (-S.transpose) i j =
            curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
              (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
                ε • -mirrorMap (ν (mirrorMap (a j (Circle.exp t))))) := by
  have hinv : ∀ p, mirrorMap (mirrorMap p) = p := fun p => by
    ext i
    fin_cases i <;> simp [mirrorMap_apply]
  have hnorm : ∀ p, ‖mirrorMap p‖ = ‖p‖ := fun p => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, mirrorMap_apply]
  have hinner : ∀ p q, inner ℝ (mirrorMap p) q = inner ℝ p (mirrorMap q) := fun p q => by
    simp [mirrorMap_apply, PiLp.inner_apply, Fin.sum_univ_three]
  have hdet : ∀ u v w : EuclideanSpace ℝ (Fin 3),
      (Matrix.of ![u.ofLp, (-mirrorMap v).ofLp, (mirrorMap w).ofLp]).det =
        (Matrix.of ![(mirrorMap u).ofLp, v.ofLp, w.ofLp]).det := fun u v w => by
    simp [Matrix.det_fin_three, mirrorMap_apply]
  have hmir : ∀ i t, L.mirror i t = mirrorMap (L i t) := fun i t => rfl
  have hder : ∀ i t, deriv (L.mirror i) t = mirrorMap (deriv (L i) t) := by
    intro i t
    have hd : HasDerivAt (L i) (deriv (L i) t) t :=
      ((L.contDiff i).differentiable (by simp) t).hasDerivAt
    exact ((mirrorMap : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).deriv
  obtain ⟨g, hg⟩ := hF
  have hcomp : IsCompact F := isCompact_iff_compactSpace.2 hg.compactSpace
  obtain ⟨x₀, a, b, ha, hb, hlk⟩ := hS
  obtain ⟨ε₀, hε₀, hside⟩ := exists_pos_forall_sub_smul_ne_add_smul hcomp hint hedge
    hν.continuous.continuousOn h1 (fun γ w hγ hw => (ho γ w hγ hw).1)
  have hper : ∀ i, Function.Periodic
      (fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi) := by
    intro i t
    simp only [Circle.periodic_exp t]
  have hcar : L.mirror.carrier = mirrorMap '' L.carrier := Link.carrier_map _ _ _ _ _
  have hint' : ∀ q ∈ mirrorMap '' F \ L.mirror.carrier, IsSurfaceAt (mirrorMap '' F) q := by
    rintro q ⟨⟨p, hp, rfl⟩, hq⟩
    refine (hint p ⟨hp, fun hpL => hq ?_⟩).image mirrorMap.toDiffeomorph le_rfl
    rw [hcar]
    exact Set.mem_image_of_mem _ hpL
  have hedge' : ∀ q ∈ L.mirror.carrier,
      IsSurfaceWithEdgeAt (mirrorMap '' F) L.mirror.carrier q := by
    intro q hq
    rw [hcar] at hq ⊢
    obtain ⟨p, hp, rfl⟩ := hq
    exact (hedge p hp).image mirrorMap.toDiffeomorph le_rfl
  obtain ⟨e, he⟩ : ∃ e : F ≃ₜ mirrorMap '' F,
      ∀ x : F, (e x : EuclideanSpace ℝ (Fin 3)) = mirrorMap x :=
    ⟨mirrorMap.toHomeomorph.image F, fun x => rfl⟩
  have hmem : ∀ q ∈ mirrorMap '' F, mirrorMap q ∈ F := by
    rintro q ⟨p, hp, rfl⟩
    rwa [hinv]
  refine ⟨⟨⟨g, hg.of_homeomorph e⟩, hint', hedge', ?_, ?_, ?_⟩, ?_⟩
  · exact (mirrorMap.contDiff.comp (hν.comp mirrorMap.contDiff)).neg
  · intro p hp
    rw [norm_neg, hnorm, h1 _ (hmem p hp)]
  · intro γ w hγ hw
    have hγ₀ : ∀ s, 0 ≤ s → mirrorMap (γ s) ∈ F := fun s hs => hmem _ (hγ s hs)
    have hw₀ : HasDerivWithinAt (fun s => mirrorMap (γ s)) (mirrorMap w) (Set.Ici 0) 0 :=
      (mirrorMap : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp_hasDerivWithinAt 0 hw
    obtain ⟨hperp, hdir⟩ := ho _ _ hγ₀ hw₀
    refine ⟨by rw [inner_neg_left, hinner, hperp, neg_zero], ?_⟩
    intro i t hit
    have h := hdir i t (by rw [hit, hmir, hinv])
    rw [hder, hdet]
    exact h
  obtain ⟨b', hb'⟩ := FundamentalGroup.exists_basis_of_homeomorph e b a hb
  have hea : ∀ i (t : ℝ), (((e : C(F, mirrorMap '' F)).comp (a i)) (Circle.exp t) :
      EuclideanSpace ℝ (Fin 3)) = mirrorMap (a i (Circle.exp t)) := fun i t => he _
  refine ⟨e x₀, fun i => (e : C(F, mirrorMap '' F)).comp (a i), b', fun i => ?_, hb', ?_⟩
  · simp only [hea]
    exact mirrorMap.contDiff.comp (ha i)
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ε₀ :=
    (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds
  filter_upwards [hlk, hε, self_mem_nhdsWithin] with ε hε hlt hpos i j
  have hpos' : (0 : ℝ) < ε := hpos
  have hne := hside ε hpos' hlt
  rw [Matrix.neg_apply, Matrix.transpose_apply, hε j i]
  unfold curveLinkingNumber
  simp only [hea, hinv]
  have hνa : ∀ k, ContDiff ℝ ∞ fun t => ν (a k (Circle.exp t)) := fun k => hν.comp (ha k)
  have hc₁ : ContDiff ℝ 1 fun t =>
      (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) - ε • ν (a j (Circle.exp t)) :=
    ((ha j).sub ((hνa j).const_smul ε)).of_le ENat.LEInfty.out
  have hc₂ : ∀ k, ContDiff ℝ 1 fun t => (a k (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) :=
    fun k => (ha k).of_le ENat.LEInfty.out
  have hc₃ : ContDiff ℝ 1 fun t =>
      (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) + ε • ν (a i (Circle.exp t)) :=
    ((ha i).add ((hνa i).const_smul ε)).of_le ENat.LEInfty.out
  have e1 := linkingIntegral_add_smul_eq_sub_smul hν hne (ha j) (ha i) (hper j) (hper i)
    (fun t => (a j (Circle.exp t)).2) (fun t => (a i (Circle.exp t)).2)
  have e2 : linkingIntegral
      (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) - ε • ν (a j (Circle.exp t)))
      (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) =
      linkingIntegral (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) -
          ε • ν (a j (Circle.exp t))) := by
    refine linkingIntegral_symm hc₁ (hc₂ i) ?_
    intro s t h
    have := hne 1 ⟨zero_le_one, le_refl _⟩ _ (a j (Circle.exp s)).2 _ (a i (Circle.exp t)).2
    apply this
    simpa using h
  have e3 := linkingIntegral_mirror (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) - ε • ν (a j (Circle.exp t)))
  have e4 : (fun t => mirrorMap (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
      ε • -mirrorMap (ν (a j (Circle.exp t)))) = fun t =>
      mirrorMap ((a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) -
        ε • ν (a j (Circle.exp t))) := by
    funext t
    rw [map_sub, map_smul, smul_neg, sub_eq_add_neg]
  obtain ⟨k, hk⟩ := exists_int_linkingIntegral (hc₂ j) hc₃ (hper j)
    (fun t => by simp only [Circle.periodic_exp t]) (fun s t h => by
      have := hne 0 ⟨le_refl _, zero_le_one⟩ _ (a j (Circle.exp s)).2 _ (a i (Circle.exp t)).2
      apply this
      simpa using h)
  have hπ : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [e4]
  have e5 : linkingIntegral (fun t => mirrorMap (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
      (fun t => mirrorMap ((a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) -
        ε • ν (a j (Circle.exp t)))) = -(4 * Real.pi * k) := by
    rw [← hk, e1, e2]
    exact e3
  rw [e5, hk, neg_div, mul_div_cancel_left₀ _ hπ, ← Int.cast_neg, round_intCast, round_intCast]

end Knot
