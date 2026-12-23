/-
Triples of two-handles moved to another surface.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary
import Canon.Lemmas.FloerTheory.MirrorDegree.Proofs.Reparametrisation
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.SURG.FarTransport
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.FloerTheory.MirrorDegree.Proofs.MovedTriple.Basic

/-!
# Moved triples

An orientation preserving diffeomorphism carries the triple of a two-handle cobordism to one with
the same periodic domains, intersection numbers and signature, and so it does when the first
family is moreover numbered and parametrised anew, as the lower circles of two diagrams with the
same lower half are.

## Main definitions

* `FloerTheory.MirrorDegree.IsMovedTriple g a b c a' b' c'`: such a triple.

## Main results

* `FloerTheory.MirrorDegree.IsMovedTriple.isTwoHandleTriple`: it is a triple of two-handles;
* `FloerTheory.MirrorDegree.IsMovedTriple.isTriplyPeriodicDomain_iff`: the periodic domains;
* `FloerTheory.MirrorDegree.IsMovedTriple.hasIntersectionPairing`: their intersection numbers;
* `FloerTheory.MirrorDegree.IsMovedTriple.isTripleSignature`: the signature.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function HeegaardFloer FloerAnalysis Manifold3

noncomputable section

namespace FloerTheory.MirrorDegree

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {n : ℕ}

section Exact

variable (g : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')

omit [RiemannSurface S] [RiemannSurface S'] in
/-- The other circles of the moved family. -/
theorem otherCircles_moved (T : Set S) (i : Fin d) :
    otherCircles (fun j => g ∘ a j) (g '' T) i = g '' otherCircles a T i := by
  simp only [otherCircles, range_comp, image_union, image_iUnion]

omit [RiemannSurface S] [RiemannSurface S'] in
/-- The points off the moved triple. -/
theorem offTriple_moved :
    offTriple (fun j => g ∘ a j) (fun j => g ∘ b j) (fun j => g ∘ c j) =
      g '' offTriple a b c := by
  simp only [offTriple, HS.circleSet_diffeomorph_comp]
  rw [image_compl_eq (f := ⇑g) g.bijective, image_union, image_union]

variable {g} (hg : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x : ℂ →L[ℝ] ℂ).det)
include hg

omit [RiemannSurface S] [RiemannSurface S'] in
/-- Moved transverse families are transverse. -/
theorem isTransversePair_moved (ha : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i)) (h : IsTransversePair a b) :
    IsTransversePair (fun j => g ∘ a j) (fun j => g ∘ b j) := fun i j s t hst => by
  rw [crossingSign_moved hg (ha i) (hb j) (g.injective hst)]
  exact h i j s t (g.injective hst)

omit hg in
/-- A moved family of attaching circles is one. -/
theorem isAttachingFamily_moved (h : IsAttachingFamily a z) :
    IsAttachingFamily (fun j => g ∘ a j) (g z) := by
  obtain ⟨hemb, hdis, hcon, hz⟩ := h
  refine ⟨fun i => (hemb i).diffeomorph_comp g, fun i j hij => ?_, ?_, ?_⟩
  · simp only [onFun, comp_apply, range_comp]
    exact disjoint_image_of_injective g.injective (hdis hij)
  · rw [HS.circleSet_diffeomorph_comp, ← image_compl_eq (f := ⇑g) g.bijective]
    exact hcon.image _ g.continuous.continuousOn
  · rw [HS.circleSet_diffeomorph_comp, Injective.mem_set_image (f := ⇑g) g.injective]
    exact hz

/-- **The moved triple.** -/
theorem isTwoHandleTriple_moved (h : IsTwoHandleTriple a b c z n) :
    IsTwoHandleTriple (fun j => g ∘ a j) (fun j => g ∘ b j) (fun j => g ∘ c j) (g z) n := by
  obtain ⟨⟨htype, ha, hb, hc, hab, hac, hbc, hinter⟩, σ, L, hL, hdis, hone, htwo⟩ := h
  have hg' : Injective (⇑g) := g.injective
  refine ⟨⟨htype.of_homeomorph g.toHomeomorph, isAttachingFamily_moved ha,
    isAttachingFamily_moved hb, isAttachingFamily_moved hc,
    isTransversePair_moved hg (fun i => (ha.1 i).contMDiff) (fun i => (hb.1 i).contMDiff) hab,
    isTransversePair_moved hg (fun i => (ha.1 i).contMDiff) (fun i => (hc.1 i).contMDiff) hac,
    isTransversePair_moved hg (fun i => (hb.1 i).contMDiff) (fun i => (hc.1 i).contMDiff) hbc, ?_⟩,
    σ, L, hL, fun i j hij => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · simp only [HS.circleSet_diffeomorph_comp, ← image_inter hg', hinter, image_empty]
  · simp only [range_comp]
    exact disjoint_image_of_injective g.injective (hdis i j hij)
  · simp only [range_comp, ← image_inter hg', ncard_image_of_injective _ hg']
    exact hone i hi
  · obtain ⟨hcard, F, hF, hF0, hinj, hrF, havoid⟩ := htwo i hi
    refine ⟨?_, g ∘ F, g.continuous.comp hF, fun u => congrArg g (hF0 u), g.injective.comp hinj,
      ?_, fun p hp => havoid p ?_⟩
    · simp only [range_comp, ← image_inter hg', ncard_image_of_injective _ hg']
      exact hcard
    · rw [range_comp g (c (σ i)), ← hrF, ← range_comp]
      rfl
    · rw [← image_empty g, otherCircles_moved, otherCircles_moved, ← image_union,
        ← image_insert_eq, comp_apply, hg'.mem_set_image] at hp
      exact hp

omit hg in
/-- Near a point of a circle off the other ones the triple is the circle. -/
theorem eventually_mem_range {a b c : Fin d → Circle → S} (ha : ∀ i, Continuous (a i))
    (hb : ∀ i, Continuous (b i)) (hc : ∀ i, Continuous (c i)) {i : Fin d} {p : S}
    (hp : p ∉ otherCircles a (circleSet b ∪ circleSet c) i) :
    ∀ᶠ y in 𝓝 p, y ∈ circleSet a ∪ circleSet b ∪ circleSet c → y ∈ range (a i) := by
  have hcl : ∀ {f : Fin d → Circle → S}, (∀ i, Continuous (f i)) → IsClosed (circleSet f) :=
    fun hf => isClosed_iUnion_of_finite fun j => (isCompact_range (hf j)).isClosed
  have hoc : IsClosed (otherCircles a (circleSet b ∪ circleSet c) i) :=
    ((hcl hb).union (hcl hc)).union
      ((toFinite {j | j ≠ i}).isClosed_biUnion fun j _ => (isCompact_range (ha j)).isClosed)
  filter_upwards [hoc.isOpen_compl.mem_nhds hp] with y hy
  rintro ((h | h) | h)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    by_cases e : j = i
    · exact e ▸ hj
    · exact absurd (Or.inr (mem_iUnion₂.2 ⟨j, e, hj⟩)) hy
  · exact absurd (Or.inl (Or.inl h)) hy
  · exact absurd (Or.inl (Or.inr h)) hy

/-- Jumps are read back on the surface before the move. -/
theorem hasCircleJump_moved {C others : Set S} (hC : IsClosed C) {γ : Circle → S}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) (hv : ∀ s, velocity γ s ≠ 0)
    (hloc : ∀ p, p ∉ others → ∀ᶠ y in 𝓝 p, y ∈ C → y ∈ range γ) {P : S' → ℤ}
    (hP : ∀ u ∈ (g '' C)ᶜ, ∀ v ∈ connectedComponentIn (g '' C)ᶜ u, P v = P u) {k : ℤ}
    (h : HasCircleJump P (g '' others) (g ∘ γ) k) : HasCircleJump (P ∘ g) others γ k :=
  AbsoluteGrading.hasCircleJump_of_forall_hasJump fun _ hθ =>
    HS.hasJump_comp_diffeomorph g hC hP hγ hv (hg _) (hloc _ hθ)
      (Translates.hasJump_of_hasCircleJump h fun hm => hθ (g.injective.mem_set_image.1 hm))

/-- **Periodic domains are read back.** -/
theorem hasPeriodicBoundary_moved (hT : IsPointedTriple a b c z) {P : S' → ℤ}
    {ja jb jc : Fin d → ℤ}
    (hP : HasPeriodicBoundary (fun j => g ∘ a j) (fun j => g ∘ b j) (fun j => g ∘ c j) (g z) P
      ja jb jc) : HasPeriodicBoundary a b c z (P ∘ g) ja jb jc := by
  obtain ⟨-, ha₀, hb₀, hc₀, -, -, -, -⟩ := hT
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding ha₀.1 ha₀.2.1
  have hb := Diag.isCurveFamily_of_isSmoothEmbedding hb₀.1 hb₀.2.1
  have hc := Diag.isCurveFamily_of_isSmoothEmbedding hc₀.1 hc₀.2.1
  obtain ⟨hcon, hz, hja, hjb, hjc⟩ := hP
  rw [offTriple_moved] at hcon
  have hcl : ∀ {f : Fin d → Circle → S}, (∀ i, Continuous (f i)) → IsClosed (circleSet f) :=
    fun hf => isClosed_iUnion_of_finite fun j => (isCompact_range (hf j)).isClosed
  set C := circleSet a ∪ circleSet b ∪ circleSet c with hC
  have hCc : IsClosed C :=
    ((hcl ha.continuous).union (hcl hb.continuous)).union (hcl hc.continuous)
  have hcon' : ∀ u ∈ (g '' C)ᶜ, ∀ v ∈ connectedComponentIn (g '' C)ᶜ u, P v = P u := by
    rw [← image_compl_eq (f := ⇑g) g.bijective]
    exact hcon
  simp only [HS.circleSet_diffeomorph_comp, ← image_union, otherCircles_moved] at hja hjb hjc
  refine ⟨fun x hx y hy => hcon (g x) (mem_image_of_mem g hx) (g y) ?_, hz, fun i => ?_,
    fun i => ?_, fun i => ?_⟩
  · show g y ∈ connectedComponentIn (g.toHomeomorph '' offTriple a b c) (g.toHomeomorph x)
    rw [← g.toHomeomorph.image_connectedComponentIn hx]
    exact mem_image_of_mem _ hy
  · exact hasCircleJump_moved hg hCc (ha₀.1 i) (ha.velocity_ne_zero i)
      (fun p hp => eventually_mem_range ha.continuous hb.continuous hc.continuous hp) hcon' (hja i)
  · refine hasCircleJump_moved hg hCc (hb₀.1 i) (hb.velocity_ne_zero i) (fun p hp => ?_) hcon'
      (hjb i)
    rw [hC, union_comm (circleSet a)]
    exact eventually_mem_range hb.continuous ha.continuous hc.continuous hp
  · refine hasCircleJump_moved hg hCc (hc₀.1 i) (hc.velocity_ne_zero i) (fun p hp => ?_) hcon'
      (hjc i)
    rw [hC, union_comm, ← union_assoc]
    exact eventually_mem_range hc.continuous ha.continuous hb.continuous hp

end Exact

section Renumbered

variable {a' : Fin d → Circle → S} {σ : Equiv.Perm (Fin d)}
  (hr : ∀ i, range (a' i) = range (a (σ i)))
include hr

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The union of the circles numbered anew. -/
theorem circleSet_renumbered : circleSet a' = circleSet a := by
  rw [circleSet, circleSet]
  exact (iUnion_congr hr).trans (σ.surjective.iUnion_comp fun j => range (a j))

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The other circles, numbered anew. -/
theorem otherCircles_renumbered (T : Set S) (i : Fin d) :
    otherCircles a' T i = otherCircles a T (σ i) := by
  refine congrArg (T ∪ ·) (Set.ext fun y => ?_)
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop, hr]
  exact ⟨fun ⟨j, hj, hy⟩ => ⟨σ j, σ.injective.ne hj, hy⟩, fun ⟨j, hj, hy⟩ =>
    ⟨σ.symm j, fun e => hj (by simp [← e]), by rwa [σ.apply_symm_apply]⟩⟩

/-- A triple with the first family numbered and parametrised anew. -/
theorem isTwoHandleTriple_renumbered (h : IsTwoHandleTriple a b c z n)
    (ha' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a' i)) :
    IsTwoHandleTriple a' b c z n := by
  obtain ⟨⟨htype, ha, hb, hc, hab, hac, hbc, hinter⟩, hsub⟩ := h
  refine ⟨⟨htype, ⟨ha', fun i j hij => ?_, ?_, ?_⟩, hb, hc, fun i j s t hst => ?_,
    fun i j s t hst => ?_, hbc, ?_⟩, hsub⟩
  · simp only [onFun, comp_apply, hr]
    exact ha.2.1 (σ.injective.ne hij)
  · rw [circleSet_renumbered hr]
    exact ha.2.2.1
  · rw [circleSet_renumbered hr]
    exact ha.2.2.2
  · exact crossingSign_ne_zero_of_range_eq (ha.1 (σ i)) (ha' i) (hr i)
      (fun t u e => hab (σ i) j t u e) hst
  · exact crossingSign_ne_zero_of_range_eq (ha.1 (σ i)) (ha' i) (hr i)
      (fun t u e => hac (σ i) j t u e) hst
  · rw [circleSet_renumbered hr]
    exact hinter

/-- The periodic domains, with the first family numbered and parametrised anew. -/
theorem exists_hasPeriodicBoundary_renumbered
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (ha' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a' i)) {P : S → ℤ}
    {ja jb jc : Fin d → ℤ} (h : HasPeriodicBoundary a b c z P ja jb jc) :
    ∃ ja', HasPeriodicBoundary a' b c z P ja' jb jc := by
  obtain ⟨hcon, hz, hja, hjb, hjc⟩ := h
  have hs := circleSet_renumbered hr
  choose ja' hja' using fun i =>
    exists_hasCircleJump_of_range_eq (ha (σ i)) (ha' i) (hr i) (hja (σ i))
  refine ⟨ja', by rwa [offTriple, hs], hz, fun i => ?_, by rwa [hs], by rwa [hs]⟩
  rw [otherCircles_renumbered hr]
  exact hja' i

end Renumbered

/-- The triple `(a', b', c')` is `(a, b, c)` carried by the orientation preserving
diffeomorphism `g`, the first family numbered and parametrised anew. -/
structure IsMovedTriple (g : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') (a b c : Fin d → Circle → S)
    (a' b' c' : Fin d → Circle → S') : Prop where
  /-- The orientations agree. -/
  pos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x : ℂ →L[ℝ] ℂ).det
  /-- The first new family consists of embedded circles. -/
  embedded : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a' i)
  /-- They are the images of the circles of the first family, as sets. -/
  first : ∃ σ : Equiv.Perm (Fin d), ∀ i, range (a' i) = range (g ∘ a (σ i))
  /-- The second new family is the image of the second family. -/
  second : b' = fun i => g ∘ b i
  /-- The third new family is the image of the third family. -/
  third : c' = fun i => g ∘ c i

namespace IsMovedTriple

variable {g : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S'} {a' b' c' : Fin d → Circle → S'}
  (H : IsMovedTriple g a b c a' b' c')
include H

/-- It is a triple of two-handles. -/
theorem isTwoHandleTriple (h : IsTwoHandleTriple a b c z n) :
    IsTwoHandleTriple a' b' c' (g z) n := by
  obtain ⟨σ, hσ⟩ := H.first
  rw [H.second, H.third]
  exact isTwoHandleTriple_renumbered (a := fun i => g ∘ a i) hσ (isTwoHandleTriple_moved H.pos h)
    H.embedded

omit [RiemannSurface S] [RiemannSurface S'] in
/-- The points off the moved triple are the moved points. -/
theorem offTriple_eq : offTriple a' b' c' = g '' offTriple a b c := by
  obtain ⟨σ, hσ⟩ := H.first
  rw [← offTriple_moved, offTriple, offTriple, H.second, H.third,
    circleSet_renumbered (a := fun i => g ∘ a i) hσ]

variable (hT : IsTwoHandleTriple a b c z n)
include hT

/-- The boundaries of periodic domains, the first coefficients left open. -/
theorem exists_hasPeriodicBoundary_iff (P : S' → ℤ) (jb jc : Fin d → ℤ) :
    (∃ ja, HasPeriodicBoundary a' b' c' (g z) P ja jb jc) ↔
      ∃ ja, HasPeriodicBoundary a b c z (P ∘ g) ja jb jc := by
  obtain ⟨σ, hσ⟩ := H.first
  have hT' := isTwoHandleTriple_moved H.pos hT
  have hga := hT'.1.2.1.1
  rw [H.second, H.third]
  constructor
  · rintro ⟨ja, h⟩
    obtain ⟨ja', h'⟩ := exists_hasPeriodicBoundary_renumbered (a := a')
      (a' := fun i => g ∘ a i) (σ := σ.symm)
      (fun i => by rw [hσ, σ.apply_symm_apply]) H.embedded hga h
    exact ⟨ja', hasPeriodicBoundary_moved H.pos hT.1 h'⟩
  · rintro ⟨ja, h⟩
    have hs : HasPeriodicBoundary (fun i => g.symm ∘ (g ∘ a i)) (fun i => g.symm ∘ (g ∘ b i))
        (fun i => g.symm ∘ (g ∘ c i)) (g.symm (g z)) (P ∘ g) ja jb jc := by
      simpa only [← Function.comp_assoc, show (⇑g.symm ∘ ⇑g) = id from funext g.symm_apply_apply,
        Function.id_comp, g.symm_apply_apply] using h
    have hs' := hasPeriodicBoundary_moved (BP.det_mfderiv_symm_pos g H.pos) hT'.1 hs
    rw [Function.comp_assoc, show (⇑g ∘ ⇑g.symm) = id from funext g.apply_symm_apply,
      Function.comp_id] at hs'
    exact exists_hasPeriodicBoundary_renumbered (a := fun i => g ∘ a i) hσ hga H.embedded hs'

/-- **The periodic domains** are the moved ones. -/
theorem isTriplyPeriodicDomain_iff (P : S' → ℤ) :
    IsTriplyPeriodicDomain a' b' c' (g z) P ↔ IsTriplyPeriodicDomain a b c z (P ∘ g) := by
  constructor <;> rintro ⟨ja, jb, jc, h⟩
  · obtain ⟨ja', h'⟩ := (H.exists_hasPeriodicBoundary_iff hT P jb jc).1 ⟨ja, h⟩
    exact ⟨ja', jb, jc, h'⟩
  · obtain ⟨ja', h'⟩ := (H.exists_hasPeriodicBoundary_iff hT P jb jc).2 ⟨ja, h⟩
    exact ⟨ja', jb, jc, h'⟩

/-- **Their intersection numbers** are those before the move. -/
theorem hasIntersectionPairing {P P' : S' → ℤ} {q : ℤ}
    (h : HasIntersectionPairing a b c z (P ∘ g) (P' ∘ g) q) :
    HasIntersectionPairing a' b' c' (g z) P P' q := by
  obtain ⟨ja, jb, jc, ja', jb', jc', hP, hP', rfl⟩ := h
  obtain ⟨i, hi⟩ := (H.exists_hasPeriodicBoundary_iff hT P jb jc).2 ⟨ja, hP⟩
  obtain ⟨i', hi'⟩ := (H.exists_hasPeriodicBoundary_iff hT P' jb' jc').2 ⟨ja', hP'⟩
  refine ⟨i, jb, jc, i', jb', jc', hi, hi',
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_⟩
  rw [H.second, H.third,
    algebraicIntersection_moved H.pos (hT.1.2.2.1.1 k).contMDiff (hT.1.2.2.2.1.1 l).contMDiff]

/-- **The signature** is that before the move. -/
theorem isTripleSignature {σ' : ℤ} (h : IsTripleSignature a b c z σ') :
    IsTripleSignature a' b' c' (g z) σ' := by
  obtain ⟨N, P, M, hP, hspan, hM, rfl⟩ := h
  have he : ∀ i, (P i ∘ g.symm) ∘ g = P i := fun i =>
    funext fun u => congrArg (P i) (g.symm_apply_apply u)
  refine ⟨N, fun i => P i ∘ g.symm, M,
    fun i => (H.isTriplyPeriodicDomain_iff hT _).2 (by rw [he]; exact hP i), fun R hR => ?_,
    fun i j => H.hasIntersectionPairing hT (by rw [he, he]; exact hM i j), rfl⟩
  obtain ⟨m, r, hm, hmr⟩ := hspan _ ((H.isTriplyPeriodicDomain_iff hT R).1 hR)
  refine ⟨m, r, hm, ?_⟩
  rw [H.offTriple_eq]
  rintro _ ⟨p, hp, rfl⟩
  simpa using hmr p hp

end IsMovedTriple

end FloerTheory.MirrorDegree

end
