/-
Admissible claspers in boxes as claspers over star charts.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.For
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Clasper.AEquivalence
import Canon.Lemmas.Links3.Proofs.Clasper.SqueezedLeaves

/-!
# Admissible claspers for a link over star charts

The proofs on claspers describe a clasper by boxes, the official definition by star charts. When a
link crosses the disk-leaves of a clasper in boxes close to their axes, the star charts are in
standard position with respect to the link, and they give an official clasper with the same framed
link.

## Main results

* `Published3.Links.ClasperSurgery.exists_starClasper`: the official clasper.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.ClasperSurgery

open Clasper Clasper.ModelBridge
open Canon.Clasper (Constituent slab)

/-- Close to the axis of a disk-leaf the maps between the two charts only stretch the second
coordinate. -/
theorem endBack_eq_iff {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (q : Canon.UnknotTube.V) :
    endBack q 0 = a ∧ endBack q 1 = b ↔ q 0 = a ∧ q 1 = breadth * b := by
  have ha' : a ≤ 79 / 50 := by linarith [(abs_le.1 ha).2]
  have e0 : endBack q 0 = axisRun (q 0) (q 0) := by simp [endBack, endSettle, endSolve]
  have r0 : axisRun a a = a := by rw [axisRun_bounds.1 ha', settle_eq_self ha]
  have i0 : endBack q 0 = a ↔ q 0 = a := by
    rw [e0]
    exact ⟨fun h => (strictMono_of_exists_hasDerivAt exists_hasDerivAt_endRun).injective
      (h.trans r0.symm), fun h => by rw [h, r0]⟩
  rw [i0]
  refine and_congr_right fun h0 => ?_
  have e1 : endBack q 1 = settle (q 1 / breadth) := by
    simp [endBack, endSettle, endSolve, h0, slotStep_eq_zero ha']
  have hb0 : breadth ≠ 0 := by norm_num [breadth]
  rw [e1, ← settle_eq_self hb, strictMono_settle.injective.eq_iff, settle_eq_self hb,
    div_eq_iff hb0, mul_comm]

open Classical in
/-- The points in the plane of a star chart of finitely many points of a disk-leaf in a box. -/
def crossings (P : Finset (ℝ × ℝ)) : Finset ℂ := P.image fun c => ⟨c.1, breadth * c.2⟩

/-- Points close to the axis of a disk-leaf in the two charts. -/
theorem mem_crossings_iff {P : Finset (ℝ × ℝ)} (hP : ∀ c ∈ P, |c.1| < 1 / 4 ∧ |c.2| < 1 / 4)
    (p : ℝ × ℂ) :
    (backModel.bodyMap .diskLeaf p 0, backModel.bodyMap .diskLeaf p 1) ∈ P ↔ p.2 ∈ crossings P := by
  have h : ∀ c ∈ P, (backModel.bodyMap .diskLeaf p 0 = c.1 ∧ backModel.bodyMap .diskLeaf p 1 = c.2 ↔
      (⟨c.1, breadth * c.2⟩ : ℂ) = p.2) := fun c hc => by
    obtain ⟨h0, h1⟩ := hP c hc
    refine (endBack_eq_iff (by linarith) (by linarith) (planeChart.symm p)).trans ?_
    rw [eq_comm (b := p.2), Complex.ext_iff]
    rfl
  rw [crossings, Finset.mem_image]
  refine ⟨fun hm => ⟨_, hm, (h _ hm).1 ⟨rfl, rfl⟩⟩, fun ⟨c, hc, he⟩ => ?_⟩
  rwa [((h c hc).2 he).1, ((h c hc).2 he).2]

/-- Points close to the axis of a disk-leaf in a box are close to its axis in the star chart. -/
theorem norm_lt_of_mem_crossings {P : Finset (ℝ × ℝ)}
    (hP : ∀ c ∈ P, |c.1| < 1 / 4 ∧ |c.2| < 1 / 4) {ζ : ℂ} (hζ : ζ ∈ crossings P) : ‖ζ‖ < 1 / 2 := by
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hζ
  obtain ⟨h0, h1⟩ := hP c hc
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  have h2 := sq_lt_sq' (abs_lt.1 h0).1 (abs_lt.1 h0).2
  have h3 := sq_lt_sq' (abs_lt.1 h1).1 (abs_lt.1 h1).2
  simp only [breadth]
  nlinarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}

section Atlas

variable {P : Canon.GraphClasper o.toOther} {F : Fin P.numConstituents → Finset (ℝ × ℝ)}
  {nl nd nn : ℕ} {f : Fin nl ⊕ Fin nd ⊕ Fin nn ≃ Fin P.numConstituents}

/-- The link meets the star charts of a clasper which it crosses close to its axes in vertical
segments over the disk-leaves. -/
theorem starChart_mem_iff (hf : ∀ c, P.kind (f c) = kindOf c) (hfor : P.IsFor γ)
    (hF : ∀ v, P.kind v = .diskLeaf → (∀ c ∈ F v, |c.1| < 1 / 4 ∧ |c.2| < 1 / 4) ∧
      P.DiskLeafMeets γ v (F v))
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) {p : ℝ × ℂ} (hp : p ∈ chartDomain c) :
    backModel.starChart P f c p ∈ γ ↔ kindOf c = .diskLeaf ∧ p.2 ∈ crossings (F (f c)) := by
  rw [← StarModel.starDomain_eq P f hf] at hp
  rw [← hf]
  rcases backModel.mem_body_or_box hp with hb | ⟨j, q, hq, rfl⟩
  · rw [StarModel.starChart, backModel.chart_of_mem hb]
    by_cases hk : P.kind (f c) = .diskLeaf
    · obtain ⟨h1, h2⟩ := hF _ hk
      rw [hk] at hb ⊢
      have hslab : backModel.bodyMap .diskLeaf p ∈ slab := backModel.mapsTo_bodyMap _ hb
      rw [h2.2 _ hslab, mem_crossings_iff h1]
      exact (and_iff_right rfl).symm
    · refine iff_of_false (fun hm => disjoint_left.1 ((hfor.2 _).2 hk) ?_ hm) fun h => hk h.1
      exact mem_image_of_mem _ (backModel.mapsTo_bodyMap _ hb)
  · rw [StarModel.starChart, backModel.chart_slotRot _ j hq]
    refine iff_of_false (fun hm => disjoint_left.1 (hfor.1 _)
      (mem_image_of_mem _ (backModel.mapsTo_endMap _ _ hq)) hm) fun ⟨hk, hm⟩ => ?_
    have h0 : ‖slotDir (endSlotOf (P.kind (f c)) j) * q.2‖ < 1 / 2 :=
      norm_lt_of_mem_crossings (hF _ hk).1 hm
    rw [norm_mul, norm_slotDir, one_mul] at h0
    linarith [(Complex.re_le_norm q.2), hq.2.1]

/-- The star charts of a clasper which a link crosses close to its axes form an atlas in standard
position with respect to the link. -/
theorem isAtlas_starChart (hf : ∀ c, P.kind (f c) = kindOf c) (hfor : P.IsFor γ)
    (hF : ∀ v, P.kind v = .diskLeaf → (∀ c ∈ F v, |c.1| < 1 / 4 ∧ |c.2| < 1 / 4) ∧
      P.DiskLeafMeets γ v (F v)) :
    IsAtlas o γ (backModel.clasper P f hf).leaf (backModel.clasper P f hf).diskLeaf
      (backModel.clasper P f hf).node (backModel.clasper P f hf).edge (StarModel.starEnds P f hf)
      (backModel.edgeTwist P) (backModel.starChart P f) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, -⟩ := backModel.isAtlas_starChart P f hf
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun l p hp hm => ?_, fun v p hp hm => ?_, fun d =>
    ⟨crossings (F (f (.inr (.inl d)))), fun ζ hζ => norm_lt_of_mem_crossings (hF _ (hf _)).1 hζ,
      fun p hp => ?_⟩⟩
  · exact Constituent.noConfusion ((starChart_mem_iff hf hfor hF (.inl l) hp).1 hm).1
  · exact Constituent.noConfusion ((starChart_mem_iff hf hfor hF (.inr (.inr v)) hp).1 hm).1
  · exact (starChart_mem_iff hf hfor hF (.inr (.inl d)) hp).trans (and_iff_right rfl)

/-- Adjacent constituents are those with a common edge in the star charts. -/
theorem adjacent_iff (hf : ∀ c, P.kind (f c) = kindOf c) (v w : Fin P.numConstituents) :
    P.Adjacent v w ↔ ∃ x y, endConstituent x = f.symm v ∧ endConstituent y = f.symm w ∧
      (StarModel.starEnds P f hf x).1 = (StarModel.starEnds P f hf y).1 := by
  have h : ∀ x v, endConstituent x = f.symm v ↔ (StarModel.endAt P f hf x).1 = v := fun x v => by
    rw [(StarModel.endAt_spec P f hf x).1, eq_comm, f.symm_apply_eq, eq_comm]
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨(StarModel.endAt P f hf).symm ⟨v, a⟩, (StarModel.endAt P f hf).symm ⟨w, b⟩,
      (h _ _).2 (by simp), (h _ _).2 (by simp), ?_⟩
    simpa [StarModel.starEnds] using hab
  · rintro ⟨x, y, hx, hy, hxy⟩
    rw [h] at hx hy
    subst hx hy
    exact ⟨_, _, hxy⟩

end Atlas

/-- **An admissible clasper in boxes for a link is one over star charts.**  It has the same
`A`-degree, its neighbourhood lies in the region, and an orientation-preserving diffeomorphism, the
identity off the region and on the link, carries its framed link onto that of the given clasper. -/
theorem exists_starClasper [T2Space M] (P : Canon.GraphClasper o.toOther) (hA : P.IsAdmissible)
    (hs : P.IsFor γ) :
    ∃ (G : Clasper.GraphClasper o γ) (U : Set M) (τ : Fin G.numEdges × Bool → Circle × ℂ → M)
      (D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (e : Fin G.numEdges × Bool ≃ Fin P.numEdges × Bool),
      G.IsAdmissible ∧ G.aDegree = P.aDegree ∧
        G.IsSurgeryTube U (fun i => Canon.solidTorusCover (τ i)) ∧ U ⊆ P.region ∧
        Canon.IsOrientationPreserving o.toOther o.toOther D ∧
        (∀ x ∉ P.region, D x = x) ∧ (∀ x ∈ γ, D x = x) ∧ P.IsCarriedLink D e τ := by
  obtain ⟨g, hg, hfor, hF⟩ := exists_squeezed hs
  choose! F hF using hF
  obtain ⟨ψ, hψ⟩ := exists_backModel_isCarrying
  obtain ⟨nl, nd, nn, f, hf⟩ := exists_kindEquiv hg.clasper.kind
  have hatlas := isAtlas_starChart hf hfor hF
  obtain ⟨τ, D, hD, hDout, hDsupp, hτ, -, hcar⟩ := backModel.exists_carriedLink hψ f hf
  let G : GraphClasper o γ :=
    { numLeaves := nl
      numDiskLeaves := nd
      numNodes := nn
      numEdges := P.numEdges
      leaf := (backModel.clasper hg.clasper f hf).leaf
      diskLeaf := (backModel.clasper hg.clasper f hf).diskLeaf
      node := (backModel.clasper hg.clasper f hf).node
      edge := (backModel.clasper hg.clasper f hf).edge
      exists_atlas' := ⟨_, _, _, hatlas⟩ }
  have hadj : ∀ v w, v ≠ w → _ := fun v w _ => adjacent_iff hf v w
  have hl : ∀ v, hg.clasper.kind v = .leaf ↔ ∃ l, f.symm v = Sum.inl l := fun v => by
    rw [← f.apply_symm_apply v, hf, f.symm_apply_apply]
    rcases f.symm v with l | d | u <;> simp [kindOf]
  have hd : ∀ v, hg.clasper.kind v = .diskLeaf ↔ ∃ d, f.symm v = Sum.inr (Sum.inl d) := fun v => by
    rw [← f.apply_symm_apply v, hf, f.symm_apply_apply]
    rcases f.symm v with l | d | u <;> simp [kindOf]
  refine ⟨G, ⋃ c, backModel.starChart hg.clasper f c '' chartDomain c, τ, D, Equiv.refl _,
    (G.isAdmissible_iff_other hg.clasper hatlas hd hadj).2 hA,
    G.aDegree_eq_other hg.clasper hatlas hl hadj, ⟨_, _, _, hatlas, rfl, hτ⟩,
    hg.region_clasper ▸ iUnion_subset (backModel.image_starChart_subset hg.clasper f hf), hD,
    fun x hx => hDout x (hg.region_clasper.symm ▸ hx), fun x hx => hDsupp x fun c p hp he =>
      hatlas.notMem_of_mem_supportRegion hp (he ▸ hx), hg.isCarriedLink D.continuous hcar⟩

end Published3.Links.ClasperSurgery
