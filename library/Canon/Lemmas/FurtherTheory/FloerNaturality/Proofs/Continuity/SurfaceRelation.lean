/-
Relations between vertices and their images under isotopies that keep the surface.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Fragmentation
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.Continuity.SideIsotopy
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty

/-!
# Continuity along one surface

Consider a relation between the vertices of a based manifold and their images under
diffeomorphisms that holds for composites and passes from one vertex on a surface to all others.
When it holds for the isotopies of the surface off the circles of strongly admissible vertices, it
holds for all isotopies which keep the surface: the complements of the circles of these vertices
cover the surface, and an isotopy is a product of isotopies supported in them.

## Main definitions

* `FurtherTheory.FloerNaturality.IsSurfaceRelation`: such relations.

## Main results

* `FurtherTheory.FloerNaturality.exists_vertex_off`: vertices with circles off a point.
* `FurtherTheory.FloerNaturality.IsSurfaceRelation.of_isSideIsotopy`: all isotopies.
-/

open Function Set FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- **Vertices with circles off a point.**  On the surface of a vertex there is for every point a
strongly admissible vertex none of whose circles meets the point. -/
theorem exists_vertex_off (n : FloerVertex X f s) (hg : 0 < n.diagram.genus)
    (p : n.diagram.Surface) :
    ∃ m : FloerVertex X f s, 0 < m.diagram.genus ∧ m.diagram.IsAdmissibleFor .minus s ∧
      m.diagram.lowerBody = n.diagram.lowerBody ∧
      (∀ i, n.diagram.inclusion p ∉ range (m.diagram.inclusion ∘ m.diagram.lower i)) ∧
      ∀ i, n.diagram.inclusion p ∉ range (m.diagram.inclusion ∘ m.diagram.upper i) := by
  set A := n.stage hg with hA
  have hover := n.isOver_stage hg
  have hside := hover.isSide
  have hw : A.map '' range A.diagram.w = {X.basepoint} :=
    hover.basepoint_eq.trans (congrArg _ n.inclusion_basepoint)
  have hs := A.isSystemPair_self
  have hfw := finite_range A.diagram.w
  -- the lower system off the point
  obtain ⟨ε, hε, hεiso, hεp, hεw⟩ := MOV.Stage.exists_isWoundRound (A := A) hside hw hfw subset_rfl
    hs.lower (κ := Unit) (α := fun _ => A.diagram.lower) (fun _ => hs.lower) (P := {p})
    (finite_singleton p) f s
  obtain ⟨β, hβ, hβiso, hβp, hβw⟩ := MOV.Stage.exists_isWoundRound (A := A) hside hw hfw subset_rfl
    hs.upper (κ := Unit) (α := fun _ => ε) (fun _ => hε) (P := {p}) (finite_singleton p) f s
  have hmem : ε ∈ range fun _ : Unit => ε := ⟨(), rfl⟩
  let g : A.IsSystemPair ε β :=
    ⟨rfl, hε, hβ, hβw.crosses ε hmem,
      hs.lower_bounds.of_isotopy (fun x _ => (A.map_mem x).1) hεiso,
      hs.upper_bounds.of_isotopy (fun x _ => (A.map_mem x).2) hβiso⟩
  have hstrong : g.stage.IsStronglyAdmissibleFor X.orientation s :=
    ⟨hside, (hβw.admissible ε hmem).1, fun m => (hβw.strong ε hmem m).1⟩
  obtain ⟨m, hm, hadm⟩ := g.stage.exists_vertex_over hstrong hw f
    FloerTheory.GenericPaths.nonempty_genericPaths
  have hoff : ∀ {c : Fin A.diagram.d → Circle → A.diagram.Surface} {k : ℕ}
      {c' : Fin k → Circle → m.diagram.Surface}, Disjoint {p} (Manifold3.circleSet c) →
      (range fun i => range (m.diagram.inclusion ∘ c' i)) = (range fun i => range (A.map ∘ c i)) →
      ∀ i, n.diagram.inclusion p ∉ range (m.diagram.inclusion ∘ c' i) := by
    intro c k c' hc he i hp
    obtain ⟨j, hj⟩ := he.le (mem_range_self i)
    obtain ⟨u, hu⟩ := (show range (A.map ∘ c j) = _ from hj).ge hp
    refine disjoint_left.1 hc rfl (mem_iUnion.2 ⟨j, u, ?_⟩)
    exact A.placed.isEmbedding.injective hu
  exact ⟨m, hm.isDiagramOverStage.genus_pos, hadm .minus,
    hm.lowerBody_eq.trans hover.lowerBody_eq.symm, hoff hεp hm.lower_eq, hoff hβp hm.upper_eq⟩

/-- Images depend on a diffeomorphism that keeps the handlebodies only along the surface. -/
theorem isImage_congr {n n' : FloerVertex X f s} {d d' : BasedDiffeomorphism X X}
    (hd : d.toDiffeomorph '' n.diagram.lowerBody = n.diagram.lowerBody)
    (hd' : d'.toDiffeomorph '' n.diagram.lowerBody = n.diagram.lowerBody)
    (h : ∀ p, d (n.diagram.inclusion p) = d' (n.diagram.inclusion p)) (hn : n.IsImage d n') :
    n.IsImage d' n' := by
  obtain ⟨k, ⟨hg, hl, hu, hi, ha, hb, hz⟩, h1, h2, h3⟩ := hn
  have key : ∀ c : Circle → n.diagram.Surface, d.toDiffeomorph '' range (n.diagram.inclusion ∘ c) =
      d'.toDiffeomorph '' range (n.diagram.inclusion ∘ c) := fun c => by
    rw [← range_comp, ← range_comp]
    exact congrArg range (funext fun u => h (c u))
  refine ⟨k, ⟨hg, hd'.trans (hd.symm.trans hl), (image_upperBody_eq hd').trans
    ((image_upperBody_eq hd).symm.trans hu), hi.trans (funext h), ?_, ?_, hz⟩, h1, h2, h3⟩
  · simpa only [key] using ha
  · simpa only [key] using hb

/-- The relation `P d n n'` between vertices and their images under diffeomorphisms isotopic to the
identity holds for composites, depends on the diffeomorphism only along the surface and passes from
a vertex to every other one with the same handlebodies. -/
structure IsSurfaceRelation
    (P : BasedDiffeomorphism X X → FloerVertex X f s → FloerVertex X f s → Prop) : Prop where
  /-- It holds for composites. -/
  comp : ∀ {d e : BasedDiffeomorphism X X} {n : FloerVertex X f s} (hs : d.PushesForward s s)
    (hs' : e.PushesForward s s), P d n (n.push d hs) →
    P e (n.push d hs) ((n.push d hs).push e hs') → P (e.comp d) n ((n.push d hs).push e hs')
  /-- Only the values on the surface matter. -/
  congr : ∀ {d d' : BasedDiffeomorphism X X} {n n' : FloerVertex X f s}, d.IsIsotopicToId →
    d'.IsIsotopicToId → n.IsImage d n' → n.IsImage d' n' →
    (∀ p, d (n.diagram.inclusion p) = d' (n.diagram.inclusion p)) → P d n n' → P d' n n'
  /-- It passes to the other vertices on the surface. -/
  transfer : ∀ {d : BasedDiffeomorphism X X} {n n' m m' : FloerVertex X f s}, d.IsIsotopicToId →
    m.diagram.lowerBody = n.diagram.lowerBody →
    d.toDiffeomorph '' n.diagram.lowerBody = n.diagram.lowerBody → n.IsImage d n' →
    m.IsImage d m' → P d m m' → P d n n'

/-- **Continuity along one surface.**  A relation that holds for the isotopies off the circles of
strongly admissible vertices holds for all isotopies that keep the handlebodies. -/
theorem IsSurfaceRelation.of_isSideIsotopy
    {P : BasedDiffeomorphism X X → FloerVertex X f s → FloerVertex X f s → Prop}
    (hP : IsSurfaceRelation P)
    (hbase : ∀ (m : FloerVertex X f s) (Ψ : ℝ → BasedDiffeomorphism X X), 0 < m.diagram.genus →
      m.diagram.IsAdmissibleFor .minus s → IsSideIsotopy m.diagram.lowerBody Ψ →
      (∃ O, IsOpen O ∧ (∀ i, range (m.diagram.inclusion ∘ m.diagram.lower i) ⊆ O) ∧
        (∀ i, range (m.diagram.inclusion ∘ m.diagram.upper i) ⊆ O) ∧
        ∀ t p, m.diagram.inclusion p ∈ O → Ψ t (m.diagram.inclusion p) = m.diagram.inclusion p) →
      ∃ m', m.IsImage (Ψ 1) m' ∧ P (Ψ 1) m m')
    {n n' : FloerVertex X f s} (hg : 0 < n.diagram.genus) {Ψ : ℝ → BasedDiffeomorphism X X}
    (hΨ : IsSideIsotopy n.diagram.lowerBody Ψ) (hn' : n.IsImage (Ψ 1) n') : P (Ψ 1) n n' := by
  set L := n.diagram.lowerBody with hL
  set ι := n.diagram.inclusion with hι
  have hemb := isSmoothEmbedding_inclusion n.diagram
  have hinj : Injective ι := hemb.isEmbedding.injective
  have : T2Space n.diagram.Surface := hemb.isEmbedding.t2Space
  have hC := n.diagram.isDiagram.complexStructure
  have : CompactSpace n.diagram.Surface := (hC.isHeegaardSplitting.isOfType_inter.of_homeomorph
    ((hC.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hC.range_eq)).symm)).compactSpace
  have hrange : ∀ m : FloerVertex X f s, m.diagram.lowerBody = L →
      range m.diagram.inclusion = range ι := by
    intro m hm
    have h1 := MOV.interior_fst_eq m.diagram.isDiagram.complexStructure.isHeegaardSplitting
    have h2 := MOV.interior_fst_eq hC.isHeegaardSplitting
    rw [hm] at h1
    rw [m.diagram.isDiagram.complexStructure.range_eq, hC.range_eq, hm,
      compl_injective (h1.symm.trans h2)]
  -- what is proved by induction
  let Q : (n.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface) → Prop := fun g =>
    (∃ Θ, IsSideIsotopy L Θ ∧ ∀ p, Θ 1 (ι p) = ι (g p)) ∧
      ∀ (m m' : FloerVertex X f s) (d : BasedDiffeomorphism X X), d.IsIsotopicToId →
        m.diagram.lowerBody = L → d.toDiffeomorph '' L = L → (∀ p, d (ι p) = ι (g p)) →
          m.IsImage d m' → P d m m'
  -- from one vertex on the surface to all
  have hall : ∀ (g : n.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface)
      (Θ : ℝ → BasedDiffeomorphism X X), IsSideIsotopy L Θ → (∀ p, Θ 1 (ι p) = ι (g p)) →
      (∃ k k' : FloerVertex X f s, k.diagram.lowerBody = L ∧ k.IsImage (Θ 1) k' ∧ P (Θ 1) k k') →
      Q g := by
    rintro g Θ hΘ hΘg ⟨k, k', hk, hkk', hPk⟩
    refine ⟨⟨Θ, hΘ, hΘg⟩, fun m m' d hdi hm hd hdg hmm' => ?_⟩
    have hΘd : ∀ p, Θ 1 (m.diagram.inclusion p) = d (m.diagram.inclusion p) := fun p => by
      obtain ⟨q, hq⟩ := (hrange m hm).le (mem_range_self p)
      rw [← hq]
      exact (hΘg q).trans (hdg q).symm
    have him : m.IsImage (Θ 1) m' := isImage_congr (by rw [hm, hd]) (by rw [hm, hΘ.image_eq])
      (fun p => (hΘd p).symm) hmm'
    exact hP.congr hΘ.isIsotopicToId hdi him hmm' hΘd (hP.transfer hΘ.isIsotopicToId
      (hk.trans hm.symm) (by rw [hm, hΘ.image_eq]) him hkk' hPk)
  -- the cover by the complements of the circles
  choose v hvg hvs hvL hva hvb using exists_vertex_off n hg
  let U : n.diagram.Surface → Set n.diagram.Surface := fun p =>
    (ι ⁻¹' ((⋃ i, range ((v p).diagram.inclusion ∘ (v p).diagram.lower i)) ∪
      ⋃ i, range ((v p).diagram.inclusion ∘ (v p).diagram.upper i)))ᶜ
  have hU : ∀ p, IsOpen (U p) := fun p => by
    refine (IsClosed.preimage hemb.contMDiff.continuous (IsClosed.union ?_ ?_)).isOpen_compl
    · exact isClosed_iUnion_of_finite fun i => (isCompact_range
        ((v p).diagram.isDiagram.lower_isSmoothEmbedding i).isEmbedding.continuous).isClosed
    · exact isClosed_iUnion_of_finite fun i => (isCompact_range
        ((v p).diagram.isDiagram.upper_isSmoothEmbedding i).isEmbedding.continuous).isClosed
  have hcov : ⋃ p, U p = univ := eq_univ_of_forall fun p => mem_iUnion.2 ⟨p, fun hp => by
    rcases hp with hp | hp
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      exact hva p i hi
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      exact hvb p i hi⟩
  have hfrag : ∀ p, ∀ K ⊆ U p, IsCompact K → ∀ Φ, IsIsotopyOn K {n.diagram.basepoint} Φ →
      Q (Φ 1) := by
    intro p K hK hKc Φ hΦ
    obtain ⟨Θ, hΘ, hΘΦ⟩ := exists_isSideIsotopy n hg hΦ
    have hcirc : ∀ {c : Circle → (v p).diagram.Surface},
        range ((v p).diagram.inclusion ∘ c) ⊆
          (⋃ i, range ((v p).diagram.inclusion ∘ (v p).diagram.lower i)) ∪
            (⋃ i, range ((v p).diagram.inclusion ∘ (v p).diagram.upper i)) →
        range ((v p).diagram.inclusion ∘ c) ⊆ (ι '' K)ᶜ := by
      rintro c hc x hx ⟨q, hq, rfl⟩
      exact hK hq (hc hx)
    obtain ⟨k', hk', hPk⟩ := hbase (v p) Θ (hvg p) (hvs p) (by rw [hvL]; exact hΘ)
      ⟨(ι '' K)ᶜ, (hKc.image hemb.contMDiff.continuous).isClosed.isOpen_compl,
        fun i => hcirc fun x hx => .inl (mem_iUnion.2 ⟨i, hx⟩),
        fun i => hcirc fun x hx => .inr (mem_iUnion.2 ⟨i, hx⟩),
        fun t x hx => by
          obtain ⟨q, hq⟩ := (hrange _ (hvL p)).le (mem_range_self x)
          rw [← hq] at hx ⊢
          exact (hΘΦ t q).trans (congrArg ι (hΦ.eq_of_notMem t q fun h => hx ⟨q, h, rfl⟩))⟩
    exact hall _ Θ hΘ (hΘΦ 1) ⟨v p, k', hvL p, hk', hPk⟩
  have hQ : ∀ {Φ : ℝ → n.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface},
      IsIsotopyOn univ {n.diagram.basepoint} Φ → Q (Φ 1) := by
    intro Φ hΦ
    refine isotopy_induction hU hcov ?_ ?_ hfrag hΦ
    · exact hfrag n.diagram.basepoint ∅ (empty_subset _) isCompact_empty
        (fun _ => Diffeomorph.refl _ _ _) ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
          fun _ _ _ => rfl⟩
    · rintro g g' ⟨⟨Θ, hΘ, hΘg⟩, hg⟩ ⟨⟨Θ', hΘ', hΘg'⟩, hg'⟩
      have hcomp : ∀ p, (Θ' 1).comp (Θ 1) (ι p) = ι (g' (g p)) := fun p =>
        (congrArg (Θ' 1) (hΘg p)).trans (hΘg' _)
      refine hall _ _ (hΘ'.comp hΘ) hcomp ?_
      have hs := hΘ.pushesForward s
      have hs' := hΘ'.pushesForward s
      have him := n.isImage_push hs
      have him' := (n.push (Θ 1) hs).isImage_push hs'
      refine ⟨n, (n.push (Θ 1) hs).push (Θ' 1) hs', rfl, (FloerVertex.isImage_push_iff hs).1 him',
        hP.comp hs hs' (hg _ _ _ hΘ.isIsotopicToId rfl (hΘ.image_eq 1) hΘg him)
          (hg' _ _ _ hΘ'.isIsotopicToId (hΘ.image_eq 1) (hΘ'.image_eq 1) hΘg' him')⟩
  obtain ⟨Φ, hΦ, hΦΨ⟩ := hΨ.exists_restrict n.inclusion_basepoint
  exact (hQ hΦ).2 n n' (Ψ 1) hΨ.isIsotopicToId rfl (hΨ.image_eq 1) (fun p => (hΦΨ 1 p).symm) hn'

end FurtherTheory.FloerNaturality

end
