/-
The lattices of a sphere with two or three coloured points.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatUnique
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.FlatMaps
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.OpenCurves
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.SphereNoPoint
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.SphereOnePoint

/-!
# The lattices of a sphere with two or three points

Two coloured points on an arc of the rim of a planar handlebody are fused to one.  If only one of
the colours of the fused point has a lattice other than zero, and this lattice is spanned by a flat
tangle without closed bands, so is the lattice of the two points.  For a ball this determines the
lattices of two points, and then those of three.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.HasFlatGenerator`: the lattice is spanned by such a tangle.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsWideInterval.hasFlatGenerator`: from the fused point to the two
  points.
* `FurtherTheorems.GraphLikeBasis.IsWideInterval.hasFlatGenerator_two`: a sphere with two points.
* `FurtherTheorems.GraphLikeBasis.IsWideInterval.hasFlatGenerator_three`: a sphere with three points.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory Function Manifold FurtherNotions.PointAction Set Skein WRT
open Canon (PlanarMatching TLCat)
open Canon.TL (diagram)
open TuraevViro (Admissible)
open WRT.PointStateSpace (connectedLattice)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

open FlatLinks

variable {F : Type*} [TopologicalSpace F] {S E : ExtendedSurface} [IsEmpty E.surface.carrier]
  {P : BandedPoints S} {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ} {p : ℕ}
  {A : ℂˣ}

variable (P H κ p A) in
/-- The lattice of the connected 3-manifolds is spanned by the vector, other than zero, of the
handlebody `H` with flat bands without closed components. -/
def HasFlatGenerator : Prop :=
  ∃ (C : Set F) (T K : Set H.toBordismB.carrier) (hT : P.IsTangle H.toBordismB.outCollar T),
    IsFlatFraming P H κ (∅ : Finset Empty) (fun _ => ∅) 0 C T K ∧
    (∀ x ∈ K, (connectedComponentIn K x ∩ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier).Nonempty) ∧
    PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ ≠ 0 ∧
    connectedLattice p A P = Submodule.span (integralRing p A)
      {PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩}

section

variable [ConnectedSpace H.toBordismB.carrier] (hκ : Continuous κ) (hκi : Injective κ) {d₀ : ℝ}
  (hd₀ : 0 < d₀) (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord q.1 < d₀ →
    ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ))
  (hP0 : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t ∈ levelZero H κ) {i₁ i₂ : Fin P.count}
  {γ : ℝ → S.surface.carrier} (hγ : IsWideInterval P i₁ i₂ γ) (hγ0 : ∀ t, γ t ∈ levelZero H κ)
  (hp : p.Prime) (hp₅ : 5 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
  (hP : ∀ i, P.colour i + 2 ≤ p)
include hκ hκi hd₀ hlev hP0 hγ hγ0 hp hp₅ hA hP

/-- **From the fused point to the two points**: the lattice is spanned by a flat tangle without
closed bands, or zero, if only one colour of the fused point counts. -/
theorem IsWideInterval.hasFlatGenerator {n : ℕ} {e : Fin n ↪ Fin P.count} {j : Fin n}
    (hj : e j = i₁) (he : ∀ i, i ∈ range e ↔ i ≠ i₂) {m : ℕ}
    (h0 : ∀ c, Admissible p (P.colour i₁) (P.colour i₂) c → c ≠ m →
      connectedLattice p A (fusedPoints P e j c) = ⊥)
    (hm : Admissible p (P.colour i₁) (P.colour i₂) m →
      HasFlatGenerator (fusedPoints P e j m) H κ p A) :
    (Admissible p (P.colour i₁) (P.colour i₂) m → HasFlatGenerator P H κ p A) ∧
      (¬ Admissible p (P.colour i₁) (P.colour i₂) m → connectedLattice p A P = ⊥) := by
  have hp₃ : 3 ≤ p := by omega
  have hodd := hp.odd_of_ne_two (by omega)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := ⟨_, rfl⟩
  have hδ0 : δ ≠ 0 := by
    simpa using (isUnit_chebyshevS hp hodd hA hδ (j := 1) (by omega)).ne_zero
  obtain ⟨φ, hφ⟩ := exists_isCableSlide (P.colour i₁) (P.colour i₂)
  obtain ⟨χ, hχ⟩ := hγ.exists_isWideEquiv hj he rfl hφ hp₃ hA
  have hV : ∀ c, ∃ V : TLCat.of δ c ⟶ TLCat.of δ (P.colour i₁ + P.colour i₂),
      Admissible p (P.colour i₁) (P.colour i₂) c →
        IsVertexDiagram (P.colour i₁) (P.colour i₂) V := fun c => by
    by_cases hc : Admissible p (P.colour i₁) (P.colour i₂) c
    · obtain ⟨D, hD⟩ := exists_vertexMatching hc
      exact ⟨diagram δ D, fun _ => ⟨D, rfl, hD⟩⟩
    · exact ⟨0, fun h => (hc h).elim⟩
  choose V hV using hV
  obtain ⟨t, r, h1, -, h3⟩ := hχ.exists_forkMaps hp₃ hA hδ hp hodd (hP i₁) (hP i₂) hV
  have hr0 : ∀ x ∈ connectedLattice p A P, ∀ c, Admissible p (P.colour i₁) (P.colour i₂) c →
      c ≠ m → r c x = 0 := fun x hx c hc hcm => by
    simpa [h0 c hc hcm] using (h1 c hc).2.2.1 x hx
  refine ⟨fun hadm => ?_, fun hadm => ?_⟩
  · have hx : ∀ x ∈ connectedLattice p A P, t m (r m x) = x := fun x hx => by
      have hmp : m < p := by
        have := hadm.2.2.1
        omega
      refine (Finset.sum_eq_single_of_mem (f := fun c => t c (r c x)) m
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 hmp, hadm⟩) fun c hc hcm => ?_).symm.trans (h3 x)
      rw [hr0 x hx c (Finset.mem_filter.1 hc).2 hcm, map_zero]
    obtain ⟨C, T, K, hT, hflat, hc, hne, hspan⟩ := hm hadm
    obtain ⟨D, hD, hD1, -⟩ := hV m hadm
    obtain ⟨η, hη, hε⟩ := hχ.exists_isFlatFraming hp₃ hA hδ hδ0 hκi hP0 hd₀ hlev
      (fun q hq => absurd hq (Finset.notMem_empty q)) hγ (fun t _ => hγ0 t) hj he hφ D hT hflat
    obtain ⟨d, Y, C', T', K', hT', hd, hdd, hY, hYt, hdraw, hflat', hmk⟩ := hε d₀ hd₀
    have hcurves : ∀ {Q : BandedPoints S} {C : Set F} {T K : Set H.toBordismB.carrier},
        IsFlatFraming Q H κ (∅ : Finset Empty) (fun _ => ∅) 0 C T K → κ '' K = C ×ˢ {0} :=
      fun h => by simpa using h.curves
    have hfr := hflat'.framing.isRelFramingOf
    obtain ⟨W, hW, hKW⟩ := exists_finite_inter_component hfr
    have hrm : r m (PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T', hT'⟩) =
        PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ := by
      rw [← hmk, ← hD]
      exact (h1 m hadm).2.2.2.2 _
    have hmem : PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T', hT'⟩ ∈ connectedLattice p A P :=
      Submodule.subset_span ⟨_, ‹_›, rfl⟩
    refine ⟨C', T', K', hT', hflat', ?_, fun h => hne (by rw [← hrm, h, map_zero]),
      le_antisymm (fun x hxP => ?_) (Submodule.span_le.2 (singleton_subset_iff.2 hmem))⟩
    · exact hdraw.nonempty_inter_boundary hκ hκi hd hdd hlev (hcurves hflat) (hcurves hflat')
        hγ.contMDiff.continuous.continuousOn (fun t _ => hγ0 t)
        (fun z hz => abs_le.1 ((hY z hz).trans (by linarith))) hYt
        (fun i i' h => hD1 i i' (by simpa [PlanarMatching.reflect] using congrArg Sum.swap h))
        (isCompact_of_isRelFramingOf hfr).isClosed hW hKW hc
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hspan ▸ (h1 m hadm).2.2.1 x hxP)
      refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
      rw [← hx x hxP, ← ha, ← hrm, ← hx _ (Submodule.smul_mem _ a hmem)]
      exact congrArg (t m) ((r m).map_smul (a : ℂ) _)
  · refine (Submodule.eq_bot_iff _).2 fun x hx => (h3 x).symm.trans
      (Finset.sum_eq_zero fun c hc => ?_)
    have hc := (Finset.mem_filter.1 hc).2
    rw [hr0 x hx c hc fun h => hadm (h ▸ hc), map_zero]

end

variable [ConnectedSpace H.toBordismB.carrier] (hp : p.Prime) (hp₅ : 5 ≤ p)
  (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hS : Surface.IsOfType S.surface.carrier 0 0 0)
  (hgen : emptyVector p A H ≠ 0 ∧ ∀ v ∈ PointStateSpace.lattice p A (BandedPoints.empty S),
    ∃ c ∈ integralRing p A, v = c • emptyVector p A H)
include hp₅ hA hS hgen

omit [TopologicalSpace F] in
/-- **Points without strands** count for nothing. -/
theorem hasFlatGenerator_of_colour_eq_zero (hP : ∀ i, P.colour i = 0) :
    HasFlatGenerator P H κ p A := by
  have hp₃ : 3 ≤ p := by omega
  have := hS.connectedSpace
  have h0 : ∀ i, (BandedPoints.empty S).colour i = 0 := fun i => i.elim0
  have hE : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar ∅ :=
    (PointStateSpace.isTangle_empty_outCollar_iff H _).2 ⟨∅, FramedLink.coe_empty⟩
  have hT : P.IsTangle H.toBordismB.outCollar ∅ := (isTangle_iff_of_colour_eq_zero h0 hP).1 hE
  obtain ⟨U, hU⟩ := exists_linearMap_of_colour_eq_zero hp₃ hA hP h0
  obtain ⟨U', hU'⟩ := exists_linearMap_of_colour_eq_zero hp₃ hA h0 hP
  have hmk : U (PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, ∅, hT⟩) = emptyVector p A H :=
    (hU _).trans (mk_eq_emptyVector hE not_nonempty_empty)
  have hmk' : U' (emptyVector p A H) = PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, ∅, hT⟩ := by
    rw [← mk_eq_emptyVector hE not_nonempty_empty]
    exact hU' _
  have hi : IsEmpty (Fin P.strandCount) := by
    rw [BandedPoints.strandCount, Finset.sum_eq_zero fun i _ => hP i]
    infer_instance
  refine ⟨∅, ∅, ∅, hT, ⟨⟨0, 0, Fin.elim0, Fin.elim0, 1, ⟨⟨fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => hi.elim i⟩, (eq_empty_of_forall_notMem fun x hx => hx.elim (fun ⟨i, _⟩ => i.elim0)
      fun ⟨i, _⟩ => i.elim0).symm, (eq_empty_of_forall_notMem fun x hx =>
        hx.elim (fun ⟨i, _⟩ => i.elim0) fun ⟨i, _⟩ => i.elim0).symm, one_pos, fun i => i.elim0⟩,
    by simp, by simp⟩, fun x hx => hx.elim, fun h => hgen.1 (by rw [← hmk, h, map_zero]),
    le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 (singleton_subset_iff.2
      (Submodule.subset_span ⟨_, ‹_›, rfl⟩)))⟩
  rintro _ ⟨F, hF, rfl⟩
  obtain ⟨c, hc, h⟩ := hgen.2 (U (PointStateSpace.mk p A F))
    (connectedLattice_le_lattice inferInstance _ (by
      rw [hU]
      exact Submodule.subset_span ⟨_, hF, rfl⟩))
  refine Submodule.mem_span_singleton.2 ⟨⟨c, hc⟩, ?_⟩
  exact ((hU' _).symm.trans ((congrArg U' ((hU F).symm.trans h)).trans
    ((U'.map_smul c _).trans (congrArg (c • ·) hmk')))).symm

variable (hκ : Continuous κ) (hκi : Injective κ) {d₀ : ℝ} (hd₀ : 0 < d₀)
  (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord q.1 < d₀ →
    ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ))
include hp hκ hκi hd₀ hlev

/-- **A sphere with two coloured points** on an arc of the rim. -/
theorem IsWideInterval.hasFlatGenerator_two
    (hP0 : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t ∈ levelZero H κ) {i₁ i₂ : Fin P.count}
    {γ : ℝ → S.surface.carrier} (hγ : IsWideInterval P i₁ i₂ γ) (hγ0 : ∀ t, γ t ∈ levelZero H κ)
    (hP : ∀ i, P.colour i + 2 ≤ p) (h2 : P.count = 2) (hs : Even (P.colour i₁ + P.colour i₂)) :
    (P.colour i₁ = P.colour i₂ → HasFlatGenerator P H κ p A) ∧
      (P.colour i₁ ≠ P.colour i₂ → connectedLattice p A P = ⊥) := by
  obtain ⟨n, e, j, hn, hj, he, hc⟩ := exists_fusedPoints P hγ.ne
  obtain rfl : n = 1 := by
    have := j.2
    omega
  have hcol : ∀ c l, (fusedPoints P e j c).colour l = c := fun c l => by
    rw [show l = j from Subsingleton.elim (α := Fin 1) l j]
    exact update_self j c fun l => P.colour (e l)
  have hadm : Admissible p (P.colour i₁) (P.colour i₂) 0 ↔ P.colour i₁ = P.colour i₂ := by
    have h1 := hP i₁
    have h2 := hP i₂
    constructor
    · rintro ⟨-, -, -, h3, h4, h5, -⟩
      omega
    · intro h
      rw [h]
      refine ⟨h2, h2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | simp
  rw [← hadm, Ne, ← hadm]
  refine hγ.hasFlatGenerator hκ hκi hd₀ hlev hP0 hγ0 hp hp₅ hA hP hj he (fun c hc hc0 => ?_)
    fun _ => hasFlatGenerator_of_colour_eq_zero hp₅ hA hS hgen (hcol 0)
  have hsub := subsingleton_of_count_eq_one hp hp₅ hA hS (P := fusedPoints P e j c) rfl fun i => by
    rw [hcol]
    obtain ⟨-, -, h3, -, -, -, h4, -⟩ := hc
    exact ⟨(Nat.even_add.1 h4).1 hs, hc0, h3⟩
  exact Subsingleton.elim (h := inferInstance) _ _

/-- **A sphere with three coloured points**, two pairs of which lie on arcs of the rim. -/
theorem IsWideInterval.hasFlatGenerator_three
    (hP0 : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t ∈ levelZero H κ) {i₁ i₂ i₃ : Fin P.count}
    {γ γ' : ℝ → S.surface.carrier} (hγ : IsWideInterval P i₁ i₂ γ) (hγ0 : ∀ t, γ t ∈ levelZero H κ)
    (hγ' : IsWideInterval P i₁ i₃ γ' ∨ IsWideInterval P i₃ i₁ γ')
    (hγ0' : ∀ t, γ' t ∈ levelZero H κ) (h₂₃ : i₂ ≠ i₃) (hP : ∀ i, P.colour i + 2 ≤ p)
    (h3 : P.count = 3) (hs : Even (P.colour i₁ + P.colour i₂ + P.colour i₃)) :
    (Admissible p (P.colour i₁) (P.colour i₂) (P.colour i₃) → HasFlatGenerator P H κ p A) ∧
      (¬ Admissible p (P.colour i₁) (P.colour i₂) (P.colour i₃) →
        connectedLattice p A P = ⊥) := by
  obtain ⟨n, e, j, hn, hj, he, -⟩ := exists_fusedPoints P hγ.ne
  obtain ⟨l, hl⟩ := (he i₃).2 h₂₃.symm
  have h₁₃ : i₁ ≠ i₃ := hγ'.elim IsWideInterval.ne fun h => h.ne.symm
  have hjl : j ≠ l := fun h => h₁₃ (by rw [← hj, h, hl])
  obtain rfl : n = 2 := by
    have := Fin.val_ne_of_ne hjl
    omega
  have hcj : ∀ c, (fusedPoints P e j c).colour j = c := fun c =>
    update_self j c fun l => P.colour (e l)
  have hcl : ∀ c, (fusedPoints P e j c).colour l = P.colour i₃ := fun c =>
    (update_of_ne hjl.symm c fun l => P.colour (e l)).trans (by rw [hl])
  have key : ∀ c, Admissible p (P.colour i₁) (P.colour i₂) c →
      (c = P.colour i₃ → HasFlatGenerator (fusedPoints P e j c) H κ p A) ∧
        (c ≠ P.colour i₃ → connectedLattice p A (fusedPoints P e j c) = ⊥) := fun c hc => by
    have hP' : ∀ i, (fusedPoints P e j c).colour i + 2 ≤ p := fun i => by
      by_cases hi : i = j
      · rw [hi, hcj]
        exact hc.2.2.1
      · rw [show (fusedPoints P e j c).colour i = P.colour (e i) from
          update_of_ne hi c fun l => P.colour (e l)]
        exact hP _
    have hev : Even (c + P.colour i₃) := by
      obtain ⟨-, -, -, -, -, -, h, -⟩ := hc
      rw [Nat.even_add] at h hs ⊢
      exact h.symm.trans hs
    have hoff : ∀ i, i ≠ j → i ≠ l → ∀ t ∈ Icc (-1 : ℝ) 1,
        (fusedPoints P e j c).interval i t ∉ γ' '' Icc (-1) 1 := fun i hi hi' t ht => by
      have h₁ : e i ≠ i₁ := fun h => hi (e.injective (h.trans hj.symm))
      have h₃ : e i ≠ i₃ := fun h => hi' (e.injective (h.trans hl.symm))
      exact hγ'.elim (fun h => h.off (e i) h₁ h₃ t ht) fun h => h.off (e i) h₃ h₁ t ht
    rcases hγ' with h | h
    · have h' : IsWideInterval (fusedPoints P e j c) j l γ' :=
        ⟨h.contMDiff, h.mfderiv_ne_zero, h.injOn, fun t ht => by
          rw [← h.left t ht, ← hj]; rfl, fun t ht => by rw [← h.right t ht, ← hl]; rfl, hoff⟩
      have := h'.hasFlatGenerator_two hp hp₅ hA hS hgen hκ hκi hd₀ hlev (fun i => hP0 (e i)) hγ0'
        hP' rfl (by rwa [hcj, hcl])
      rwa [hcj, hcl] at this
    · have h' : IsWideInterval (fusedPoints P e j c) l j γ' :=
        ⟨h.contMDiff, h.mfderiv_ne_zero, h.injOn, fun t ht => by
          rw [← h.left t ht, ← hl]; rfl, fun t ht => by rw [← h.right t ht, ← hj]; rfl,
          fun i hi hi' => hoff i hi' hi⟩
      have := h'.hasFlatGenerator_two hp hp₅ hA hS hgen hκ hκi hd₀ hlev (fun i => hP0 (e i)) hγ0'
        hP' rfl (by rwa [hcj, hcl, add_comm])
      rwa [hcj, hcl, eq_comm, ne_comm] at this
  exact hγ.hasFlatGenerator hκ hκi hd₀ hlev hP0 hγ0 hp hp₅ hA hP hj he
    (fun c hc => (key c hc).2) fun hc => (key _ hc).1 rfl

end FurtherTheorems.GraphLikeBasis
