/-
The graph-like basis at a fork.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.BasisOfSum
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.LevelCollar
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkChoice
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkDisc
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.FusedVectors

/-!
# The graph-like basis at a fork

A lollipop tree with two coloured points or more has a fork.  The space of the surface is the direct
sum of those of the surface with one point instead of the two of the fork, over the colours
admissible with them.  So the graph-like bases of the contracted fork make up that of the tree.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_basis_of_wideInterval`: for a given fork.
* `FurtherTheorems.GraphLikeBasis.exists_basis_of_fork`: the induction step for the number of points.
-/

open scoped Manifold ContDiff
open BordismB WRT Set Function Skein FurtherNotions.PointAction
open Canon (TLCat)
open TuraevViro (Admissible)
open WRT.PointStateSpace (connectedLattice)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

section Disc

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {nV nE : ℕ}
  {G : StripGraph F nV nE} {h₁ h₂ h₃ : Fin nE × Bool} {ρ : F → ℝ} {c : ℝ → F} {B : Set F}

/-- An arc on the rim run backwards. -/
theorem IsRimArc.neg (h : IsRimArc ρ c) : IsRimArc ρ fun t => c (-t) where
  contMDiff := h.contMDiff.comp contDiff_neg.contMDiff
  mfderiv_ne_zero t h0 := by
    have h1 := ((h.contMDiff.mdifferentiable (by simp) (-t)).hasMFDerivAt.comp t
      (hasFDerivAt_id t).neg.hasMFDerivAt).mfderiv
    have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c (-t) (-(-1 : ℝ)) = 0 :=
      DFunLike.congr_fun (h1.symm.trans h0) (-1 : ℝ)
    rw [neg_neg] at h2
    exact h.mfderiv_ne_zero (-t) (ContinuousLinearMap.ext_ring h2)
  eq_zero t := h.eq_zero _
  injOn := h.injOn.comp neg_injective.injOn fun t ht => ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩

/-- The two edges of a fork disc may be exchanged. -/
theorem IsForkDisc.symm (hB : IsForkDisc G h₁ h₂ h₃ ρ c B) :
    IsForkDisc G h₂ h₁ h₃ ρ (fun t => c (-t)) B := by
  have hI : ∀ a b, (fun t => c (-t)) '' Icc a b = c '' Icc (-b) (-a) := fun a b => by
    rw [← image_neg_Icc, image_image]
  obtain ⟨a, b, ha, hab, hb, h1, h2⟩ := hB.ends
  exact
    { homeomorph := hB.homeomorph
      nonneg := hB.nonneg
      vertex := hB.vertex
      left := hB.right
      right := hB.left
      stick := hB.stick
      strips := fun e h2 h1 => hB.strips e h1 h2
      discs := hB.discs
      isRimArc := hB.isRimArc.neg
      rim := by rw [hI, neg_neg, hB.rim]
      ends := ⟨-b, -a, neg_lt_neg hb, neg_lt_neg hab, neg_lt.1 ha, by rw [hI, neg_neg, neg_neg, h2],
        by rw [hI, neg_neg, h1]⟩
      off := fun h hh h2 h1 => by
        rw [hI, neg_neg]
        exact hB.off h hh h1 h2
      mem_nhdsWithin := fun t ht => hB.mem_nhdsWithin _ ⟨neg_lt_neg ht.2, neg_lt.1 ht.1⟩ }

end Disc

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE g : ℕ} {S E : ExtendedSurface} {P : BandedPoints S}
  [IsEmpty E.surface.carrier] {H : ExtendedBordismB E S} {G : StripGraph F nV nE}
  {loop : Fin g → Fin nE} {h₁ h₂ h₃ : Fin nE × Bool} {κ : H.toBordismB.carrier → F × ℝ}
  {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {ρ : F → ℝ} {c : ℝ → F} {B : Set F}
  {i₁ i₂ : Fin P.count} {γ : ℝ → S.surface.carrier} {φ : ℝ → ℝ} {p : ℕ} {A : ℂˣ}

variable (hκ : IsFlatPresentation G o point P H κ) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
  (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1}) (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
  {d : ℝ} (hd : 0 < d)
  (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, Manifold.halfLineCoord q.1 < d →
    ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ))
  (hB : IsForkDisc G h₁ h₂ h₃ ρ c B) (hf : IsFork G h₁ h₂ h₃)
  (hw : (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1)
  (hi₁ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₁ 0)) =
    (G.strip h₁.1 (if !h₁.2 then 1 else 0, 0), 0))
  (hi₂ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₂ 0)) =
    (G.strip h₂.1 (if !h₂.2 then 1 else 0, 0), 0))
  (hc₁ : point (G.ends h₁.1 !h₁.2) = P.colour i₁) (hc₂ : point (G.ends h₂.1 !h₂.2) = P.colour i₂)

include hκ hρ hr h0 hd hlev hB hf hw hi₁ hi₂ hc₁ hc₂

/-- **The graph-like basis at a fork** whose two points lie in this order on a wide interval, if
the handlebody has graph-like bases for trees with one point less. -/
theorem exists_basis_of_wideInterval (hp : p.Prime) (hp₅ : 5 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hG : IsGraphLikeTree G loop)
    (hP : ∀ i, P.colour i + 2 ≤ p) (hs : Even (∑ i, P.colour i))
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ t, 0 < deriv φ t) (hφ₁ : φ (-(3 / 4)) = -1)
    (hφ₂ : φ (3 / 4) = 1) (hγ : IsWideInterval P i₁ i₂ γ)
    (hγc : ∀ t, κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, γ t)) = (c (φ t), 0))
    (ih : ∀ {nV' nE' : ℕ} (G' : StripGraph F nV' nE') (loop' : Fin g → Fin nE')
      (P' : BandedPoints S) (point' : Fin nV' → ℕ), IsGraphLikeTree G' loop' →
      P'.count + 1 = P.count → (∀ i, P'.colour i + 2 ≤ p) → Even (∑ i, P'.colour i) →
      IsFlatPresentation G' o point' P' H κ →
      ∃ b : Module.Basis (lollipopColourings G' loop' p point') (integralRing p A)
          (connectedLattice p A P'),
        ∀ (σ : lollipopColourings G' loop' p point') (v : PointStateSpace p A P'),
          IsFlatGraphVector G' loop' H κ σ v ↔ v = b σ) :
    ∃ b : Module.Basis (lollipopColourings G loop p point) (integralRing p A)
        (connectedLattice p A P),
      ∀ (σ : lollipopColourings G loop p point) (v : PointStateSpace p A P),
        IsFlatGraphVector G loop H κ σ v ↔ v = b σ := by
  have hp3 : 3 ≤ p := by omega
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨ψ, hψ⟩ := exists_isCableSlide (P.colour i₁) (P.colour i₂)
  obtain ⟨n, e, j, -, hj, he, hcol⟩ := exists_fusedPoints P hγ.ne
  obtain ⟨χ, hχ⟩ := hγ.exists_isWideEquiv hj he rfl hψ hp3 hA
  set δ : ℂ := -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 with hδ
  have hδ0 : δ ≠ 0 := by
    simpa using (isUnit_chebyshevS hp hodd hA hδ (j := 1) (by omega)).ne_zero
  have hV : ∀ m, ∃ x : TLCat.of δ m ⟶ TLCat.of δ (P.colour i₁ + P.colour i₂),
      Admissible p (P.colour i₁) (P.colour i₂) m → IsVertexDiagram (P.colour i₁) (P.colour i₂) x :=
    fun m => by
    by_cases hm : Admissible p (P.colour i₁) (P.colour i₂) m
    · obtain ⟨D, hD⟩ := exists_vertexMatching hm
      exact ⟨_, fun _ => ⟨D, rfl, hD⟩⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose V hV using hV
  obtain ⟨t, r, htr, hrt, hsum⟩ := hχ.exists_forkMaps hp3 hA hδ hp hodd (hP i₁) (hP i₂) hV
  obtain ⟨nV', nE', G', loop', f, k, hc⟩ := hf.exists_isContraction hG.ends_loop
  obtain ⟨x, hx⟩ := hc.exists_vertex hf
  have hn : n + 1 = P.count := by
    have h1 : Finset.univ.map e = Finset.univ.erase i₂ := Finset.ext fun i => by
      simpa [eq_comm] using he i
    have h2 := congrArg Finset.card h1
    rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h2
    have := i₂.pos
    omega
  have hκ' : ∀ m, IsFlatPresentation G' o (update (point ∘ f) x m) (fusedPoints P e j m) H κ :=
    fun m => hc.isFlatPresentation hf hw hκ hi₁ hi₂ (c := m)
      (Set.ext fun i => (he i).trans mem_compl_singleton_iff.symm) hx fun l => by
        by_cases hl : l = j
        · rw [hl, update_self, if_pos hj]
        · rw [update_of_ne hl, if_neg fun h => hl (e.injective (h.trans hj.symm))]
  -- the bases of the contracted tree
  set C : Finset ℕ := {m ∈ Finset.range p | Admissible p (P.colour i₁) (P.colour i₂) m} with hC
  have hadm : ∀ m : C, Admissible p (P.colour i₁) (P.colour i₂) m := fun m =>
    (Finset.mem_filter.1 m.2).2
  choose b hb using fun m : C => ih G' loop' (fusedPoints P e j m) _ (hc.isGraphLikeTree hf hG) hn
    (fun l => by
      rcases (hcol m).1 l with h | ⟨i, h⟩ <;> rw [h]
      exacts [(hadm m).2.2.1, hP i]) (by
      have h1 := (hcol m).2
      obtain ⟨a, ha⟩ := hs
      obtain ⟨a', ha'⟩ := (hadm m).2.2.2.2.2.2.1
      rw [Nat.even_iff]
      omega) (hκ' m)
  obtain ⟨b', hb'⟩ := exists_basis_of_sum (R := integralRing p A) (C := C)
    (fun m => ((t m).restrictScalars (integralRing p A)).restrict
      (p := connectedLattice p A (fusedPoints P e j m)) (q := connectedLattice p A P)
      (htr m (hadm m)).2.1)
    (fun m => ((r m).restrictScalars (integralRing p A)).restrict
      (p := connectedLattice p A P) (q := connectedLattice p A (fusedPoints P e j m))
      (htr m (hadm m)).2.2.1) (fun _ => 1)
    (fun m y => (Subtype.ext ((htr m (hadm m)).2.2.2.1 y)).trans (one_smul _ y).symm)
    (fun m m' hm y => Subtype.ext (hrt m m' (hadm m) (hadm m') (fun h => hm (Subtype.ext h)) y))
    (fun y => Subtype.ext (by
      simp only [inv_one, one_smul, Submodule.coe_sum]
      exact (Finset.sum_coe_sort C fun m => t m (r m y)).trans (hsum y))) b
  have hfork := hc.exists_equiv hf hG.ends_loop (p := p) (point := point) hx
  rw [hc₁, hc₂] at hfork
  obtain ⟨Φ, hΦ⟩ := hfork
  refine ⟨b'.reindex Φ, fun σ v => ?_⟩
  obtain ⟨⟨m, τ⟩, rfl⟩ := Φ.surjective σ
  rw [b'.reindex_apply, Φ.symm_apply_apply, hb']
  have hb'' : IsFlatGraphVector G loop H κ (Φ ⟨m, τ⟩ : Fin nE → ℕ) (t m (b m τ)) := by
    obtain ⟨D, hD, hD₁, hD₂⟩ := hV m (hadm m)
    have ht := (htr m (hadm m)).1
    rw [hD] at ht
    exact isGraphLikeVector_fork hκ hρ hr h0 hd hlev hB hf hi₁ hi₂ hφ hφ' hφ₁ hφ₂ hγ hγc hψ hχ hj he
      hp3 hA hδ hδ0 hG hc hw hx hc₁ hc₂
      (fun r hr => isUnit_chebyshevS hp hodd hA hδ (by have := (hadm m).2.2.1; omega)) hD₁ hD₂
      (hκ' m) ht (Φ ⟨m, τ⟩).2 (hΦ ⟨m, τ⟩).2 ((hΦ ⟨m, τ⟩).1 ▸ (hb m τ _).2 rfl)
  refine ⟨fun h => h.unique (hasUniqueValues hp3 hA) hG hκ (Φ ⟨m, τ⟩).2 hb'', ?_⟩
  rintro rfl
  exact hb''

omit hκ hρ hr h0 hd hlev hB hf hw hi₁ hi₂ hc₁ hc₂ in
/-- **The graph-like basis of a lollipop tree with two points or more**, and with four or more in
genus zero, if the trees with one point less have graph-like bases. -/
theorem exists_basis_of_fork (hp : p.Prime) (hp₅ : 5 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hG : IsGraphLikeTree G loop) (hP : ∀ i, P.colour i + 2 ≤ p) (hs : Even (∑ i, P.colour i))
    (hκ : IsFlatPresentation G o point P H κ) (h2 : 2 ≤ P.count) (h4 : g = 0 → 4 ≤ P.count)
    (ih : ∀ {nV' nE' : ℕ} (G' : StripGraph F nV' nE') (loop' : Fin g → Fin nE')
      (P' : BandedPoints S) (H' : ExtendedBordismB E S) (κ' : H'.toBordismB.carrier → F × ℝ)
      (point' : Fin nV' → ℕ), IsGraphLikeTree G' loop' → P'.count + 1 = P.count →
      (∀ i, P'.colour i + 2 ≤ p) → Even (∑ i, P'.colour i) →
      Nonempty (H'.toBordismB.carrier ≃ₜ H.toBordismB.carrier) →
      IsFlatPresentation G' o point' P' H' κ' →
      ∃ b : Module.Basis (lollipopColourings G' loop' p point') (integralRing p A)
          (connectedLattice p A P'),
        ∀ (σ : lollipopColourings G' loop' p point') (v : PointStateSpace p A P'),
          IsFlatGraphVector G' loop' H' κ' σ v ↔ v = b σ) :
    ∃ b : Module.Basis (lollipopColourings G loop p point) (integralRing p A)
        (connectedLattice p A P),
      ∀ (σ : lollipopColourings G loop p point) (v : PointStateSpace p A P),
        IsFlatGraphVector G loop H κ σ v ↔ v = b σ := by
  obtain ⟨h₁, h₂, h₃, hf, hw⟩ := hκ.exists_isFork hG h2 fun h => by
    have := h4 h.1
    omega
  obtain ⟨H', κ', hκ', hH', hlev', hflat⟩ := hκ.exists_levelCollar (g := g)
  obtain ⟨d, hd, hlev⟩ := exists_level_eq_zero_iff hκ'.contMDiff.continuous hlev'
  obtain ⟨ρ, hρ, hr, hc, h0⟩ := hκ'.range_eq
  obtain ⟨c, B, hB⟩ := hκ'.exists_isForkDisc hG hf hw hρ hr (hc 0) h0
  have hend : ∀ h : Fin nE × Bool, (G.halfEdges (G.ends h.1 !h.2)).card = 1 →
      ∃ i, point (G.ends h.1 !h.2) = P.colour i ∧
        κ' (H'.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
          (G.strip h.1 (if !h.2 then 1 else 0, 0), 0) := fun h hh => by
    obtain ⟨i, hi, ε, -, hε⟩ := hκ'.exists_interval_eq (h := (h.1, !h.2))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hh⟩)
    exact ⟨i, hi, by simpa using hε 0 (by simp)⟩
  obtain ⟨i₁, hc₁, hi₁⟩ := hend h₁ hf.left
  obtain ⟨i₂, hc₂, hi₂⟩ := hend h₂ hf.right
  obtain ⟨γ, φ, hφ, hφ', hφ₁, hφ₂, h⟩ := hB.exists_isWideInterval hf hκ' hρ hr h0 hd hlev hi₁ hi₂
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (lollipopColourings G loop p point) (integralRing p A)
      (connectedLattice p A P), ∀ (σ : lollipopColourings G loop p point)
        (v : PointStateSpace p A P), IsFlatGraphVector G loop H' κ' σ v ↔ v = b σ := by
    rcases h with ⟨hγ, hγc⟩ | ⟨hγ, hγc⟩
    · exact exists_basis_of_wideInterval hκ' hρ hr h0 hd hlev hB hf hw hi₁ hi₂ hc₁ hc₂ hp hp₅ hA hG
        hP hs hφ hφ' hφ₁ hφ₂ hγ hγc fun G' loop' P' point' h1 h2 h3 h4 h5 =>
          ih G' loop' P' H' κ' point' h1 h2 h3 h4 hH' h5
    · exact exists_basis_of_wideInterval hκ' hρ hr h0 hd hlev hB.symm hf.symm hw hi₂ hi₁ hc₂ hc₁ hp
        hp₅ hA hG hP hs hφ hφ' hφ₁ hφ₂ hγ hγc fun G' loop' P' point' h1 h2 h3 h4 h5 =>
          ih G' loop' P' H' κ' point' h1 h2 h3 h4 hH' h5
  refine ⟨b, fun σ v => (exists_congr fun w => and_congr_left' ?_).trans (hb σ v)⟩
  exact forall₂_congr fun D s => (hflat (hasUniqueValues (by omega) hA)).symm

end FurtherTheorems.GraphLikeBasis
