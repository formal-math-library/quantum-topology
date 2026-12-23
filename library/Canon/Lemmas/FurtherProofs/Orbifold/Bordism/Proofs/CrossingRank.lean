/-
The rank of the homology of slices which arise by crosswise gluing.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.HopfJoin
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.JoinSide
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TubeComposite
import Canon.Lemmas.FurtherProofs.InstantonKnot.Proofs.AllLaws
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Proofs.HopfCuts
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Proofs.HopfCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.TorusParts
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.TorusPassage
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Proofs.Copies

/-!
# Slices which arise by crosswise gluing

A closed three-manifold with data of its instanton homology and a second three-manifold are cut
along one torus each and glued again crosswise.  Let the curve of the first manifold cross the torus
an odd number of times.  The homology of the first manifold then passes through the homology of each
slice over the new manifold: the bordism which joins the two manifolds and cuts them again contains
a piece of a three-torus, and the excision along the torus shows that not more is lost there than
the difference between the two eigenspaces of the class of a point.

## Main result

* `FurtherProofs.Orbifold.exists_finrank_le_rank_of_isCrossing`: **the rank of the homology of the
  slice** is at least the dimension of one of the eigenspaces.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Topology Module

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (IsTimed isTimed_refl officialNumbers)
open InstantonKnot.Join (IsCrossing IsCylinderJoin IsCut far earlyEnd lateEnd collarTube copy)
open Manifold3 (realLine)

section

variable {S Y Y₁ Y' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁]
  [IsManifold (𝓡 3) ∞ Y₁] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o₁ : Manifold.Orientation (𝓡 3) Y₁} {o' : Manifold.Orientation (𝓡 3) Y'} {u : S × ℝ → Y}
  {u₁ : S × ℝ → Y₁} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y₁ ⊕ Y ≃ Y'}

/-- The collars in two disjoint manifolds which are glued crosswise. -/
private theorem isCollar_of_isCrossing (hΨ : IsCrossing oS (o₁.sum o) o'
      (fun p => p.1.elim (fun s => .inr (u (s, p.2))) fun s => .inl (u₁ (s, p.2))) v Ψ) :
    (IsOpenEmbedding u ∧ IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u ∧
      (oS.prod realLine).Preserves o u) ∧ IsOpenEmbedding u₁ ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u₁ ∧ (oS.prod realLine).Preserves o₁ u₁ := by
  have h1 := hΨ.isReglued.isOpenEmbedding_source
  have h2 : IsOpenEmbedding fun p : S × ℝ => (Sum.inr (u p) : Y₁ ⊕ Y) :=
    h1.comp (IsOpenEmbedding.inl.prodMap .id)
  have h3 : IsOpenEmbedding fun p : S × ℝ => (Sum.inl (u₁ p) : Y₁ ⊕ Y) :=
    h1.comp (IsOpenEmbedding.inr.prodMap .id)
  have h4 : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u := fun p =>
    isLocalDiffeomorphAt_inr_comp_iff.1 (hΨ.source_inl p)
  have h5 : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u₁ := fun p =>
    isLocalDiffeomorphAt_inl_comp_iff.1 (hΨ.source_inr p)
  refine ⟨⟨.of_comp _ .inr h2, h4, fun p => ?_⟩, .of_comp _ .inl h3, h5, fun p => ?_⟩
  · exact .of_comp_left (Orientation.preserves_inr o₁ o _) (hΨ.preserves_inl p)
      ((isLocalDiffeomorphAt_inr (n := ∞) _).mdifferentiableAt (by simp))
      ((h4 p).mdifferentiableAt (by simp))
  · exact .of_comp_left (Orientation.preserves_inl o₁ o _) (hΨ.preserves_inr p)
      ((isLocalDiffeomorphAt_inl (n := ∞) _).mdifferentiableAt (by simp))
      ((h5 p).mdifferentiableAt (by simp))

end

private theorem exp_inv_mem {x : ℝ} (hx : 0 < x) :
    Real.exp (2 * Real.pi * (1 + x)⁻¹) ∈ Ioo 1 (Real.exp (2 * Real.pi)) :=
  ⟨Real.one_lt_exp_iff.2 (by positivity), Real.exp_lt_exp.2
    (mul_lt_of_lt_one_right Real.two_pi_pos (inv_lt_one_of_one_lt₀ (by linarith)))⟩

/-- **The rank of the homology of a slice** which arises by crosswise gluing.  A closed
three-manifold `A` and a three-manifold `Y₁` are cut along the torus `S` and glued crosswise to a
manifold `Y'`, and the curve of `A` crosses the torus an odd number of times.  The bundle over `A`
is that of a map `f` to the torus, that over `Y₁` belongs to a Hopf map `ψ₁`, and both are constant
along the collars.  The slice `H` over `Y₁` has a homology class that pairs with a class of
cohomology.  Then the homology of each slice `B` over `Y'` has at least the rank of one of the two
generalised eigenspaces of the class of a point. -/
theorem exists_finrank_le_rank_of_isCrossing {S Y₁ Y' : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S]
    [Nonempty S] [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁]
    [IsManifold (𝓡 3) ∞ Y₁] [CompactSpace Y₁] [T2Space Y₁] [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y'] [T2Space Y']
    (hS : Surface.IsOfType S 1 0 0) {A : InstantonKnot.FloerSlice}
    {oS : Manifold.Orientation (𝓡 2) S} {o₁ : Manifold.Orientation (𝓡 3) Y₁}
    {o' : Manifold.Orientation (𝓡 3) Y'} {u : S × ℝ → A.Space} {u₁ : S × ℝ → Y₁}
    {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y₁ ⊕ A.Space ≃ Y'}
    (hΨ : IsCrossing oS (o₁.sum A.marked.orientation) o'
      (fun p => p.1.elim (fun s => .inr (u (s, p.2))) fun s => .inl (u₁ (s, p.2))) v Ψ)
    (hodd : Odd {s | u (s, 0) ∈ A.marked.curve}.ncard) {f : A.Space → Circle × Circle}
    (hf : ContMDiff (𝓡 3) ((𝓡 1).prod (𝓡 1)) ∞ f)
    (hA : InstantonKnot.IsLineOf (𝓡 3) A.marked.curve fun y => torusLine (f y)) {ψ₁ : Y₁ → ℂ × ℂ}
    (hψ₁ : IsHopfMap (𝓡 3) ψ₁)
    (hψ : IsHopfMap (𝓡 3) (Sum.elim ψ₁ fun y => ((f y).1, (f y).2) : Y₁ ⊕ A.Space → ℂ × ℂ))
    {p : S → Circle × Circle} (hp : ∀ s x, f (u (s, x)) = p s)
    (hp₁ : ∀ s x, ψ₁ (u₁ (s, x)) = (↑(p s).1, ↑(p s).2)) {ψ' : Y' → ℂ × ℂ} (hψ' : Continuous ψ')
    (hψψ : ∀ y ∉ range (fun p : S ⊕ S =>
      (p.elim (fun s => .inr (u (s, 0))) fun s => .inl (u₁ (s, 0)) : Y₁ ⊕ A.Space)),
        ψ' (Ψ y) = Sum.elim ψ₁ (fun y => (↑(f y).1, ↑(f y).2)) y) {H B : FloerSlice}
    {a₁ : H.Space → Y₁} {m₁ : H.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hH : H.IsHopf o₁ ψ₁ a₁ m₁)
    (ha₁ : Bijective a₁) {b : B.Space → Y'} {n : B.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hB : B.IsHopf o' ψ' b n) (hb : Bijective b) {χ η : H.Generator → ℂ} {s s' : ZMod 2}
    (hχ : H.IsCycle s χ) (hη : H.IsCocycle s' η) (hχη : ∑ x, χ x * η x ≠ 0) :
    ∃ p : ℂ, (p = 2 ∨ p = -2) ∧
      finrank ℂ ↥(End.maxGenEigenspace A.orientation.muPoint p) ≤ Module.rank ℤ B.homology := by
  obtain ⟨⟨hu, hus, huo⟩, hu₁, hus₁, huo₁⟩ := isCollar_of_isCrossing hΨ
  have ρ (N : InstantonKnot.FloerSlice) : N.Retraction :=
    (officialNumbers.nonempty_retraction N).some
  -- the closed bordism
  obtain ⟨K, q, e, θ, T₀, C₀, R₀, X₀, _, _, _, _, _, _, hq, he, hθ, hSθ, hK, hT₀, h₀, hX₀, hR₀,
    hR₀'⟩ := InstantonKnot.exists_tubeComposite (officialNumbers.values ρ)
      InstantonKnot.allLaws.toOperatorLaws oS hS hu hus huo hA
      (fun s x => congrArg torusLine (hp s x)) hodd
  -- its copy over orbifolds
  obtain ⟨N, φ, e₁, hN⟩ := FloerSlice.exists_isCopy A
  obtain ⟨L, φ', e₂, hL⟩ := FloerSlice.exists_isCopy K
  obtain ⟨R₁, Φ, hΦ, hRr, hin, hout, hcount⟩ := Bordism.exists_copy
    (φ := Sum.rec (fun _ => φ) fun _ => φ') (φ' := Sum.rec (fun _ => φ) fun k => k.elim)
    (e := pairEquiv e₁ e₂) (e' := singleEquiv e₁) (Sum.rec (fun _ => hN) fun _ => hL)
    (Sum.rec (fun _ => hN) fun k => k.elim) R₀
  obtain ⟨r₁, hr₁⟩ := Countable.exists_injective_nat (Unit ⊕ Unit)
  obtain ⟨r₁', hr₁'⟩ := Countable.exists_injective_nat (Unit ⊕ Empty)
  obtain ⟨c₀, hc₀⟩ := officialNumbers.exists_isCount R₀ hr₁ hr₁'
  obtain ⟨c₁, hc₁, rfl⟩ := hcount hc₀
  have hN' := hN.isPlain
  have hL' := hL.isPlain
  have hNf := FloerSlice.isHopf_of_torusLine hN.isWindow hN.regular_eq hf (A.isOfLine hA)
  have hps : ContMDiff (𝓡 3) ((𝓡 1).prod (𝓡 1)) ∞ fun y => p (e y).1 := by
    have h1 : ContMDiff (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ p :=
      (funext fun s => (hp s 0).symm : p = fun s => f (u (s, 0))) ▸
        hf.comp (hus.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
    intro y
    obtain ⟨⟨s, x⟩, rfl⟩ := hq.surjective y
    refine (hq.isLocalDiffeomorph (s, x)).contMDiffAt_comp_iff.1 ?_
    rw [show (fun y => p (e y).1) ∘ q = fun z => p z.1 from funext fun z => by rw [comp_apply, he]]
    exact (h1.comp contMDiff_fst) _
  have hLf := FloerSlice.isHopf_of_torusLine hL.isWindow hL.regular_eq hps hK
  have hNd := hNf.isHopfDivision φ.symm.bijective
  have hHd := hH.isHopfDivision ha₁
  -- the join of the two manifolds
  obtain ⟨Z, _, _, _, _, _, oZ, i, r, t, hJ⟩ := hΨ.exists_isCylinderJoin
  have hU (s x) : Sum.elim ψ₁ (fun y => (((f y).1 : ℂ), ((f y).2 : ℂ)))
        (.inr (u (s, x)) : Y₁ ⊕ A.Space) = (↑(p s).1, ↑(p s).2) ∧
      Sum.elim ψ₁ (fun y => (((f y).1 : ℂ), ((f y).2 : ℂ)))
        (.inl (u₁ (s, x)) : Y₁ ⊕ A.Space) = (↑(p s).1, ↑(p s).2) :=
    ⟨congrArg (fun z : Circle × Circle => ((z.1 : ℂ), (z.2 : ℂ))) (hp s x), hp₁ s x⟩
  obtain ⟨ϕ, hϕ, hϕi, hϕr⟩ := hJ.exists_isHopfMap hΨ hψ hU
    fun s => ⟨Circle.coe_ne_zero _, Circle.coe_ne_zero _⟩
  have : LocallyCompactSpace Z :=
    Manifold.locallyCompact_of_finiteDimensional (𝓘(ℝ, ℝ).prod (𝓡 3))
  obtain ⟨_, hsZ, hdZ, -, T, F, U, hT, hF⟩ := hϕ.exists_isHopfBy oZ (n := 4) (by simp) (by simp)
  have hF : F.IsHopfOver oZ ϕ U := ⟨hF, hϕ, hsZ, hT⟩
  -- the cylinder over the manifold without a curve
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y₁
  obtain ⟨_, hsY, hdY, -, T₁, F₁, U₁, hT₁, hF₁⟩ := hψ₁.cylinder.exists_isHopfBy (realLine.prod o₁)
    (n := 4) (by simp) (by simp)
  have hF₁ : F₁.IsHopfOver (realLine.prod o₁) (fun x => ψ₁ x.2) U₁ := ⟨hF₁, hψ₁.cylinder, hsY, hT₁⟩
  -- the three cuts
  obtain ⟨V₁, W, W', _, _, _, _, h₁, hV₁⟩ := exists_isComposite_time hΨ hJ hdZ hF hϕi hϕr hψ' hψψ
    (hHd.sum hNd) hB hb
  obtain ⟨V₂, Q, R, _, _, _, _, h₂, hV₂, hQ, hR⟩ := exists_isComposite_ring hΨ hJ hdZ hF hϕi hϕr hq
    he hNd hHd hLf φ'.symm.bijective
  obtain ⟨Z₁, Q₁, C, _, _, _, _, h₃, hZ₁, hQ₁⟩ := exists_isComposite_tube hu₁ hus₁ huo₁ hdY hF₁ hp₁
    hq he hHd hLf φ'.symm.bijective
  have hfar : 1 < far := Real.one_lt_exp_iff.2 (by positivity)
  have hlo {x : ℝ} (hx : x < -1) : far ≤ |x - far| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hhi {x : ℝ} (hx : 1 < x) : far ≤ |x + far| := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hside {Y₀ : Type} {σ : Y₀ → Y₁ ⊕ A.Space} {j : ℝ × Y₀ → Z} {x : ℝ × Y₀}
      (hx : ∃ q' ∈ i.source, j x = i q' ∧ (q'.2 = σ x.2 ∨ ∃ (p : S ⊕ S) (x₀ x' : ℝ),
        σ x.2 = p.elim (fun s => .inr (u (s, x₀))) (fun s => .inl (u₁ (s, x₀))) ∧
        q'.2 = p.elim (fun s => .inr (u (s, x'))) fun s => .inl (u₁ (s, x')))) :
      ϕ (j x) = Sum.elim ψ₁ (fun y => (((f y).1 : ℂ), ((f y).2 : ℂ))) (σ x.2) := by
    obtain ⟨q', hq', h, h1 | ⟨s | s, x₀, x', h1, h2⟩⟩ := hx
    · rw [h, hϕi _ hq', h1]
    · rw [h, hϕi _ hq', h1, h2]
      exact (hU s _).1.trans (hU s _).1.symm
    · rw [h, hϕi _ hq', h1, h2]
      exact (hU s _).2.trans (hU s _).2.symm
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have : Nonempty Y₁ := ⟨u₁ (s₀, 0)⟩
  -- the side of the manifold without a curve
  obtain ⟨j₁, hj₁, hjt₁, hjs₁, hjs₁', hjo₁, hjf₁, hjr₁, hji₁⟩ := hJ.exists_side hΨ (Y₀ := Y₁)
    (o₀ := o₁) (σ := .inl) (u₀ := u₁) (b := false) (fun y => isLocalDiffeomorphAt_inl y)
    Sum.inl_injective (Orientation.preserves_inl _ _) (fun _ _ => rfl) fun _ _ => by simp [copy]
  have hQ₁' := hQ₁.image hF₁ hF hjs₁ hjs₁' hjo₁ hj₁.ge fun x hx => hside (σ := .inl)
    (hji₁ x (hj₁.ge hx))
  have hQ₁' := hQ₁'.congr (V' := i '' {q ∈ i.source | q.2 ∈ range .inl})
    (f := Sum.rec (fun _ p => i (p.1 - far, .inl (a₁ p.2))) fun j => j.elim)
    (f' := Sum.rec (fun _ p => i (p.1 + far, .inl (a₁ p.2))) fun _ p =>
      r ((e (φ'.symm p.2)).1, (Real.exp (2 * Real.pi * -(1 + p.1)⁻¹) : ℝ) * (e (φ'.symm p.2)).2))
    (by rw [← hjt₁, ← hj₁, j₁.image_source_eq_target])
    (Sum.rec (fun _ p hp => hjf₁ _ (hlo hp)) fun j => j.elim)
    (Sum.rec (fun _ p hp => hjf₁ _ (hhi hp)) fun _ p hp => by
      have h4 : ‖-((Real.exp (2 * Real.pi * -(1 + p.1)⁻¹) : ℝ) * (e (φ'.symm p.2)).2 : ℂ)⁻¹‖ =
          Real.exp (2 * Real.pi * (1 + p.1)⁻¹) := by
        rw [norm_neg, norm_inv, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_neg, mul_neg, neg_neg]
      have h5 := exp_inv_mem (zero_lt_one.trans hp)
      exact (hjr₁ _ _ (h4 ▸ h5.1) (h4 ▸ h5.2)).trans (by simp))
  obtain ⟨_, _, hQ⟩ := hQ₁'.exists_isIsomorphism hQ
  -- the side of the manifold with the curve
  obtain ⟨j₂, hj₂, hjt₂, hjs₂, hjs₂', hjo₂, hjf₂, hjr₂, hji₂⟩ := hJ.exists_side hΨ (Y₀ := A.Space)
    (o₀ := A.marked.orientation) (σ := .inr) (u₀ := u) (b := true)
    (fun y => isLocalDiffeomorphAt_inr y) Sum.inr_injective (Orientation.preserves_inr _ _)
    (fun _ _ => rfl) fun _ _ => by simp [copy]
  have hR₁ := Bordism.isHopfPart_of_isLined hΦ hRr hin hout hT₀ (hf.comp contMDiff_snd) hR₀'
    (l := Sum.rec (fun _ => f) fun _ y => p (e y).1)
    (Sum.rec (fun _ _ _ => rfl) fun _ _ _ => hp _ _) (l' := Sum.rec (fun _ => f) fun k => k.elim)
    (Sum.rec (fun _ _ _ => rfl) fun k => k.elim) hF hjs₂ hjs₂' hjo₂ hj₂.ge
    fun x hx => hside (σ := .inr) (hji₂ x (hj₂.ge hx))
  have hR₁' := (hR₁.congr (V' := i '' {q ∈ i.source | q.2 ∈ range .inr})
    (f := Sum.rec (fun _ p => i (p.1 - far, .inr (φ.symm p.2))) fun _ p =>
      r ((e (φ'.symm p.2)).1, (Real.exp (2 * Real.pi * (1 - p.1)⁻¹) : ℝ) * (e (φ'.symm p.2)).2))
    (f' := Sum.rec (fun _ p => i (p.1 + far, .inr (φ.symm p.2))) fun j => j.elim)
    (by rw [← hjt₂, ← hj₂, j₂.image_source_eq_target])
    (Sum.rec (fun _ p hp => hjf₂ _ (hlo hp)) fun _ p hp => by
      have h4 : ‖((Real.exp (2 * Real.pi * (1 - p.1)⁻¹) : ℝ) * (e (φ'.symm p.2)).2 : ℂ)‖ =
          Real.exp (2 * Real.pi * (1 + -p.1)⁻¹) := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le,
          sub_eq_add_neg]
      have h5 := exp_inv_mem (neg_pos.2 (hp.trans neg_one_lt_zero))
      exact hjr₂ _ _ (h4 ▸ h5.1) (h4 ▸ h5.2))
    (Sum.rec (fun _ p hp => hjf₂ _ (hhi hp)) fun j => j.elim)).congr_right
      (n := Sum.rec (fun _ y => torusMark A f (φ.symm y)) fun _ y =>
        torusMark K (fun y => p (e y).1) (φ'.symm y))
      (n' := Sum.rec (fun _ y => torusMark A f (φ.symm y)) fun k => k.elim)
      (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => rfl) fun k => k.elim)
  obtain ⟨_, _, hR⟩ := hR₁'.exists_isIsomorphism hR
  -- the composites
  obtain ⟨_, _, hV⟩ := (hV₁.congr rfl (Sum.rec (fun _ _ _ => rfl) fun _ _ _ => rfl)
    (Sum.rec (fun _ _ _ => rfl) fun _ _ _ => rfl)).exists_isIsomorphism hV₂
  obtain ⟨Y₀, hY, hY₀⟩ := hH.exists_isCylinder hF₁ ha₁ (b := far) (zero_le_one.trans hfar.le)
  obtain ⟨_, _, hZ⟩ := hZ₁.exists_isIsomorphism hY₀
  have hne {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} (X : Bordism N N') (i : ι) :
      Nonempty X.Space := ⟨X.incoming i (-1, (Classical.arbitrary (N i).Space :))⟩
  have := hne W (.inl (.inl ()))
  have := hne W' (.inr ())
  have := hne Q (.inl ())
  have := hne Q₁ (.inl ())
  have := hne R (.inl ())
  have := hne C (.inr ())
  exact exists_finrank_le_rank_homology InstantonKnot.allLaws ρ hθ hSθ h₀ hX₀ hN' hL' h₁ h₂ h₃ hQ hV
    hZ hY hR hc₁ (officialNumbers.isMatrix hc₀) hχ hη hχη

end FurtherProofs.Orbifold
