/-
The bifold of a standard excision cobordism over the line times the complement of the tori.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LineProducts
import Canon.Lemmas.FurtherProofs.Excision.CutIsotopy
import Canon.Lemmas.FurtherProofs.Excision.TwistedSlices

/-!
# The first piece of a standard excision cobordism

A bifold over the standard cobordism of an excision along tori is the product of the line and a
bifold over the first piece, if it is one at early and at late times.

## Main definition

* `FarTopology.Excision.TorusExcision.StandardCobordism.IsMoved S h j`: the first piece, moved by an
  isotopy.

## Main result

* `FarTopology.Excision.TorusExcision.StandardCobordism.exists_straight`
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open GaugeAnalysis.WebProductCylinder (atlas)

noncomputable section

namespace FarTopology.Excision.TorusExcision

variable {X X' : TwistedLink} {D : TorusExcision X X'} {A : BifoldAtlas 3 (𝓡 3) X.Y X.link}
  {A' : BifoldAtlas 3 (𝓡 3) X'.Y X'.link}

/-- The map `j` of the line times `Y` is the first piece of the standard cobordism, moved by the end
of an isotopy and by the family `h`, with a change of the time. -/
def StandardCobordism.IsMoved (S : D.StandardCobordism) (h : ℝ → X.Y → X.Y) (j : ℝ × X.Y → S.W) :
    Prop :=
  ∃ (ψ : ℝ → (ℝ × X.Y) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × X.Y)) (V : Set X.Y)
    (γ : ℝ → ℝ), Manifold.IsCompactlySupportedIsotopy (𝓘(ℝ, ℝ).prod (𝓡 3)) ψ ∧ IsOpen V ∧
      D.tori ⊆ V ∧ (∀ t q, q.2 ∈ X.link ∪ X.curve ∪ V → ψ t q = q) ∧ ContDiff ℝ ∞ γ ∧
      (∀ s, 0 < deriv γ s) ∧ (∀ s, 1 ≤ |s| → γ s = s) ∧
      ∀ q, q.2 ∉ D.tori → ∀ s, γ s = (ψ 1 q).1 → j (s, h (γ s) (ψ 1 q).2) = S.body q

/-- **The first piece of a standard cobordism** is a product, up to a diffeomorphism, which is the
end of an isotopy, followed by the isotopy `h`.  It is `h` at late times and the identity at early
times, near the tori and on the link and the curve. -/
theorem StandardCobordism.exists_straight (S : D.StandardCobordism)
    {B : BifoldAtlas 4 (𝓡 4) S.W S.surface} (hA : ∀ p ∈ X.link, A.IsConicalAt p)
    (hB : ∀ p ∈ S.surface, B.IsConicalAt p) {h : ℝ → X.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.Y} {U : Set X.Y}
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × X.Y => h q.1 q.2) (hU : IsOpen U)
    (hDU : D.tori ⊆ U) (hp : ∀ t, ∀ p ∈ X.link ∪ X.curve ∪ U, h t p = p)
    (h0 : ∀ t ≤ 0, ∀ p, h t p = p) (h1 : ∀ t, 1 ≤ t → h t = h 1)
    (hD : ∀ y ∉ D.symm.tori, A'.IsIsoAt A (fun y => h 1 (D.uncut y)) y)
    (hl : ∀ s < -1, ∀ y ∈ X.link, (atlas A).IsIsoAt B S.body (s, y))
    (hr : ∀ s, 1 < s → ∀ y ∈ X'.link,
      (atlas A').IsIsoAt B (fun q => S.body (q.1, D.uncut q.2)) (s, y)) :
    ∃ (G : (ℝ × X.Y) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × X.Y)) (V : Set X.Y)
      (ψ : ℝ → (ℝ × X.Y) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × X.Y)),
      IsOpen V ∧ D.tori ⊆ V ∧ Manifold.IsCompactlySupportedIsotopy (𝓘(ℝ, ℝ).prod (𝓡 3)) ψ ∧
        (∀ t q, q.2 ∈ X.link ∪ X.curve ∪ V → ψ t q = q) ∧
        (∀ q, G q = ((ψ 1 q).1, h (ψ 1 q).1 (ψ 1 q).2)) ∧
        (∀ q, q.2 ∈ X.link ∪ X.curve ∪ V → G q = q) ∧
        (∀ q, 2 ≤ |q.1| → G q = (q.1, h q.1 q.2)) ∧
          ∀ q, q.2 ∉ D.tori → (atlas A).IsIsoAt B (fun q => S.body (G.symm q)) q := by
  have hlink {y} (hy : y ∈ X.link) : y ∉ D.tori := D.isCollarPair.notMem_coreTori_of_mem_link hy
  have hO : IsOpen (univ ×ˢ D.toriᶜ : Set (ℝ × X.Y)) :=
    isOpen_univ.prod (isClosed_tori D).isOpen_compl
  have : Nonempty X.Y := ⟨D.collar 0 ((1, 1), 0)⟩
  -- the bifold over the first piece
  let f := Function.invFunOn S.body (univ ×ˢ D.toriᶜ)
  have hf {q : ℝ × X.Y} (hq : q.2 ∉ D.tori) : f (S.body q) = q :=
    S.injOn_body.leftInvOn_invFunOn ⟨trivial, hq⟩
  have hfl {q : ℝ × X.Y} (hq : q.2 ∉ D.tori) :
      IsLocalDiffeomorphAt (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f (S.body q) := by
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j' := id)
      (S.isLocalDiffeomorphOn_body ⟨q, trivial, hq⟩) ((Diffeomorph.refl _ _ _).isLocalDiffeomorph q)
      ?_
    filter_upwards [hO.mem_nhds ⟨trivial, hq⟩] with y hy using hf hy.2
  obtain ⟨B', hB'⟩ := FoamBifolds.exists_isIsoAt_of_injOn (atlas A) B (f := f)
    (S.isOpen_image_body hO subset_rfl) (fun _ ⟨x, hx, hxy⟩ _ ⟨y, hy, hyz⟩ e => by
      subst hxy hyz
      rw [hf hx.2, hf hy.2] at e
      rw [e]) (fun _ ⟨x, hx, hxy⟩ => hxy ▸ hfl hx.2) (fun _ ⟨x, hx, hxy⟩ => by
        subst hxy
        rw [hf hx.2]
        exact (and_iff_right trivial).trans (body_mem_surface_iff S hx.2).symm)
      fun q hq => ⟨_, ⟨q, ⟨trivial, hlink hq.2⟩, rfl⟩, hf (hlink hq.2)⟩
  have hSB {q : ℝ × X.Y} (hq : q.2 ∉ D.tori) : B'.IsIsoAt B S.body q := by
    refine hf hq ▸ (hB' _ ⟨q, ⟨trivial, hq⟩, rfl⟩).symm ?_
    filter_upwards [(S.isOpen_image_body hO subset_rfl).mem_nhds ⟨q, ⟨trivial, hq⟩, rfl⟩]
    rintro _ ⟨y, hy, rfl⟩
    exact congrArg S.body (hf hy.2)
  have hconic (q : ℝ × X.Y) (hq : q.2 ∈ X.link) : B'.IsConicalAt q := by
    have h2 := (body_mem_surface_iff S (t := q.1) (hlink hq)).2 hq
    exact hf (hlink hq) ▸ (hB' _ ⟨q, ⟨trivial, hlink hq⟩, rfl⟩).isConicalAt (hfl (hlink hq)) h2
      (hB _ h2)
  obtain ⟨V, hV, hDV, hVU⟩ := normal_exists_closure_subset (isClosed_tori D)
    (hU.inter (FurtherProofs.BifoldPart.regularPart A).isOpen)
    fun y hy => ⟨hDU hy, fun h2 => hlink h2 hy⟩
  have hend (q : ℝ × X.Y) (hq : 1 < |q.1|) (hqK : q.2 ∈ X.link) :
      B'.IsIsoAt (atlas A) (fun q => (q.1, h q.1 q.2)) q := by
    have hqT := hlink hqK
    rcases lt_abs.1 hq with hq | hq
    · have h2 : D.uncut (D.cut q.2) = q.2 := D.uncut_cut _ hqT
      have h3 : D.cut q.2 ∉ D.symm.tori := D.mapsTo_cut hqT
      have h4 := ((hr q.1 hq (D.cut q.2) (D.image_link ▸ mem_image_of_mem _ hqK)).trans (hB' _
        ⟨_, ⟨trivial, h2.symm ▸ hqT⟩, rfl⟩)).symm (g := fun y => (y.1, D.cut y.2)) ?_
      · rw [Function.comp_apply, hf (h2.symm ▸ hqT), h2] at h4
        refine (h4.trans (hD _ h3).prodMap).congr ?_
        filter_upwards [hO.mem_nhds ⟨trivial, hqT⟩,
          (isOpen_lt continuous_const continuous_fst).mem_nhds hq] with y hy hy'
        rw [h1 _ (le_of_lt hy')]
        exact Prod.ext rfl (congrArg (h 1) (D.uncut_cut _ hy.2).symm)
      · filter_upwards [(isOpen_univ.prod (isClosed_tori D.symm).isOpen_compl).mem_nhds
          ⟨trivial, h3⟩] with y hy
        rw [Function.comp_apply, hf (q := (y.1, D.uncut y.2)) (D.mapsTo_uncut hy.2)]
        exact Prod.ext rfl (D.cut_uncut _ hy.2)
    · have h2 := ((hl q.1 (by linarith) q.2 hqK).trans (hB' _ ⟨q, ⟨trivial, hqT⟩, rfl⟩)).symm
        (g := fun y => (y.1, h y.1 y.2)) ?_
      · rwa [Function.comp_apply, hf hqT] at h2
      · filter_upwards [hO.mem_nhds ⟨trivial, hqT⟩, (isOpen_lt continuous_fst
          continuous_const).mem_nhds (show q.1 < 0 by linarith)] with y hy hy'
        rw [Function.comp_apply, hf hy.2, h0 _ (le_of_lt hy')]
  obtain ⟨G, ψ, hψ, hψp, hG, hGA⟩ := FurtherProofs.ConicalBifolds.exists_isIsoAt_atlas (A := A)
    (B := B') (N := Vᶜ) (w := X.curve) hV.isClosed_compl.isCompact
    (by rw [interior_compl]; exact fun y hy h2 => (hVU h2).2 hy) (fun p hp => X.exists_equation hp)
    hA hconic hh (fun t p hp' => hp t p (.inl hp')) hend
  have hψ' (t : ℝ) (q : ℝ × X.Y) (hq : q.2 ∈ X.link ∪ X.curve ∪ V) : ψ t q = q :=
    hψp t q (.inr (hq.symm.imp_left not_not.2))
  have hGp (q : ℝ × X.Y) (hq : q.2 ∈ X.link ∪ X.curve ∪ V) : G q = q := by
    rw [hG, hψ' 1 q hq, hp _ _ (hq.imp_right fun h2 => (hVU (subset_closure h2)).1)]
  refine ⟨G, V, ψ, hV, hDV, hψ, hψ', hG, hGp, fun q hq => ?_, fun q hq => ?_⟩
  · rw [hG, hψp 1 q (.inl hq)]
  have h2 : (G.symm q).2 ∉ D.tori := fun h2 => by
    have h3 := hGp _ (.inr (hDV h2))
    rw [G.apply_symm_apply] at h3
    exact hq (h3 ▸ h2)
  have h3 := (hGA (G.symm q)).symm (.of_forall G.symm_apply_apply)
  rw [G.apply_symm_apply] at h3
  exact h3.trans (hSB h2)

end FarTopology.Excision.TorusExcision
