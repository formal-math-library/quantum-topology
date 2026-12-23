/-
Flat tangles for the banded points of a fork.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointAssembly
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatExists
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatFramings
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ContractionPoints
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.WidePoint

/-!
# Flat tangles for the points of a fork

When two edges of a fork end in banded points, one of them can take the colour of the third edge and
the other one the colour zero.  The states of the graph with these colours have flat tangles at the
banded points without the second one.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.recolour`: other colours of the banded points.
* `FurtherTheorems.GraphLikeBasis.exists_isCollaredState`.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ} {G : StripGraph F nV nE} {o : Manifold.Orientation (𝓡 2) F}
  {point : Fin nV → ℕ} {S E : ExtendedSurface} {P : BandedPoints S} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ}

/-- **The colours of the banded points of a planar handlebody are free**, as long as they are those
of the ends of the graph. -/
theorem IsFlatPresentation.recolour (hκ : IsFlatPresentation G o point P H κ)
    {colour : Fin P.count → ℕ} {point' : Fin nV → ℕ}
    (h : ∀ i, ∀ h ∈ G.pointEnds, point (G.ends h.1 h.2) = P.colour i →
      κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
        (G.strip h.1 (if h.2 then 1 else 0, 0), 0) → point' (G.ends h.1 h.2) = colour i) :
    IsFlatPresentation G o point' (P.recolour colour) H κ where
  contMDiff := hκ.contMDiff
  injective := hκ.injective
  preserves := hκ.preserves
  range_eq := hκ.range_eq
  inside := hκ.inside
  ends i := by
    obtain ⟨h', hh, hp, ε, hε, ht⟩ := hκ.ends i
    have h0 := ht 0 (by norm_num)
    rw [mul_zero] at h0
    exact ⟨h', hh, h i h' hh hp h0, ε, hε, ht⟩
  points := hκ.points
  level := hκ.level
  directed := hκ.directed

variable {i₁ i₂ : Fin P.count} {n m : ℕ} {e : Fin n ↪ Fin P.count} {j : Fin n}

/-- Without colour at the second point the strands are those of the others. -/
theorem isStrandMap_fusedPoints (hj : e j = i₁) (he : ∀ i, i ∈ range e ↔ i ≠ i₂)
    {colour : Fin P.count → ℕ} (h₁ : colour i₁ = m) (h₂ : colour i₂ = 0)
    (h : ∀ i, i ≠ i₁ → i ≠ i₂ → colour i = P.colour i) :
    (P.recolour colour).IsStrandMap (fusedPoints P e j m) (Diffeomorph.refl _ _ _) := by
  have hcol : ∀ l : Fin n, (fusedPoints P e j m).colour l = colour (e l) := fun l => by
    show update (fun l => P.colour (e l)) j m l = colour (e l)
    rcases eq_or_ne l j with rfl | hl
    · rw [update_self, hj, h₁]
    · rw [update_of_ne hl, h _ (fun h' => hl (e.injective (h'.trans hj.symm))) ((he _).1 ⟨l, rfl⟩)]
  refine .of_intervals (fun i N hN k => ?_) fun l N hN k => ⟨e l, N, (hcol l).symm.trans hN, k,
    fun _ _ => rfl⟩
  obtain ⟨l, rfl⟩ := (he i).2 fun hi => by
    have h1 : 0 < colour i := k.pos.trans_eq hN.symm
    exact h1.ne' (hi ▸ h₂)
  exact ⟨l, N, (hcol l).trans hN, k, fun _ _ => rfl⟩

/-- **The states of a fork have flat tangles** at the banded points without the second one, when the
edge of this point has the colour zero. -/
theorem exists_isCollaredState [T2Space F] [IsEmpty E.surface.carrier]
    (hκ : IsFlatPresentation G o point P H κ) {h₁ h₂ h₃ : Fin nE × Bool} (hf : IsFork G h₁ h₂ h₃)
    (hi₁ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₁ 0)) =
      (G.strip h₁.1 (if !h₁.2 then 1 else 0, 0), 0))
    (hi₂ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₂ 0)) =
      (G.strip h₂.1 (if !h₂.2 then 1 else 0, 0), 0))
    (hj : e j = i₁) (he : ∀ i, i ∈ range e ↔ i ≠ i₂) {σ : Fin nE → ℕ} (hσ₁ : σ h₁.1 = m)
    (hσ₂ : σ h₂.1 = 0)
    (hσ : ∀ h ∈ G.pointEnds, h.1 ≠ h₁.1 → h.1 ≠ h₂.1 → σ h.1 = point (G.ends h.1 h.2))
    (heven : ∀ v, (G.halfEdges v).card ≠ 1 → Even (∑ h ∈ G.halfEdges v, σ h.1))
    (hadm : ∀ v, (G.halfEdges v).card ≠ 1 → ∀ h ∈ G.halfEdges v,
      2 * σ h.1 ≤ ∑ h' ∈ G.halfEdges v, σ h'.1) {g : ℕ} {loop : Fin g → Fin nE}
    (hloop : ∀ i, G.ends (loop i) false = G.ends (loop i) true)
    (D : ∀ e, TemperleyLiebB.Diagram (σ e) (σ e)) {n' : Fin g → ℕ}
    (s : Finset (Σ i, Fin (n' i))) :
    ∃ T, (fusedPoints P e j m).IsTangle H.toBordismB.outCollar T ∧
      IsCollaredState G (fusedPoints P e j m) H κ (fun q => loop q.1) s σ D T := by
  classical
  let colour := update (update P.colour i₁ m) i₂ 0
  have hne : i₁ ≠ i₂ := (he _).1 ⟨j, hj⟩
  have hc₁ : colour i₁ = m := by simp [colour, hne]
  have hc₂ : colour i₂ = 0 := by simp [colour]
  have hc : ∀ i, i ≠ i₁ → i ≠ i₂ → colour i = P.colour i := fun i h1 h2 => by
    simp [colour, h1, h2]
  have hpt : ∀ h ∈ G.pointEnds, ∑ h' ∈ G.halfEdges (G.ends h.1 h.2), σ h'.1 = σ h.1 :=
    fun h hh => by
      obtain ⟨h', hh'⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hh).2
      have h1 : h ∈ G.halfEdges (G.ends h.1 h.2) := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      rw [hh', Finset.mem_singleton] at h1
      rw [hh', Finset.sum_singleton, h1]
  have hinj : ∀ {i i' : Fin P.count}, κ (H.toBordismB.outCollar (Manifold.halfLineMk 0,
      P.interval i 0)) = κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i' 0)) →
      i = i' := fun h => (P.interval_injective _ _ 0 (by norm_num) 0 (by norm_num)
        (congrArg Prod.snd (H.toBordismB.injective_outCollar (hκ.injective h)))).1
  have hκ' : IsFlatPresentation G o (fun v => ∑ h ∈ G.halfEdges v, σ h.1) (P.recolour colour) H
      κ := hκ.recolour fun i h hh hp hi => by
      have key : ∀ {h₀ : Fin nE × Bool} {i₀ : Fin P.count},
          κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₀ 0)) =
            (G.strip h₀.1 (if !h₀.2 then 1 else 0, 0), 0) → h₀ ∈ G.halfEdges (G.ends h₃.1 h₃.2) →
          (h.1 = h₀.1 ↔ i = i₀) := fun {h₀ i₀} hi₀ hh₀ => by
        constructor
        · intro h1
          have h2 : h = (h₀.1, !h₀.2) := by
            refine Prod.ext h1 ((Bool.eq_not).2 fun h2 => ?_)
            have h3 := (Finset.mem_filter.1 hh).2
            rw [show h = h₀ from Prod.ext h1 h2, (Finset.mem_filter.1 hh₀).2, hf.card] at h3
            exact absurd h3 (by norm_num)
          subst h2
          exact hinj (hi.trans hi₀.symm)
        · rintro rfl
          exact (Prod.ext_iff.1 (eq_of_strip_end_eq G (h := h) (h' := (h₀.1, !h₀.2)) (by norm_num)
            (by norm_num) (congrArg Prod.fst (hi.symm.trans hi₀))).1).1
      have k₁ := key hi₁ (hf.eq ▸ by simp)
      have k₂ := key hi₂ (hf.eq ▸ by simp)
      rw [hpt h hh]
      by_cases h1 : h.1 = h₁.1
      · rw [h1, hσ₁, k₁.1 h1, hc₁]
      by_cases h2 : h.1 = h₂.1
      · rw [h2, hσ₂, k₂.1 h2, hc₂]
      rw [hσ h hh h1 h2, hp, hc i (mt k₁.2 h1) (mt k₂.2 h2)]
  obtain ⟨C, Z, l, T, K, hT, hC, hZ, hl, hK⟩ :=
    hκ'.exists_collaredTangle hloop (fun h hh => (hpt h hh).symm) heven hadm D s
  have hT' := hT.image_diffeomorph (isStrandMap_fusedPoints hj he hc₁ hc₂ hc)
    (Diffeomorph.refl _ _ _) one_pos fun _ _ => rfl
  simp only [Diffeomorph.coe_refl, image_id] at hT'
  exact ⟨T, hT'.isTangle, C, Z, l, K, hC, hZ, hl, hT', hK.1, hK.2⟩

end FurtherTheorems.GraphLikeBasis
