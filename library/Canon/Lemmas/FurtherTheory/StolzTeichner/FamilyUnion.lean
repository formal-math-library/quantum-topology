import Canon.Lemmas.FurtherTheory.StolzTeichner.Join
import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalInverse

/-!
# Families of super Euclidean surfaces glued from two open pieces

## Main results

* `FurtherTheory.EuclideanFamily.exists_isUnion`
-/

open TopologicalSpace Set Topology

noncomputable section

namespace FurtherTheory

open CSManifold

variable {S M N : CSManifold.{0}} {a : Hom N M} {U : Opens M.space}

theorem CSManifold.Hom.IsIsoOnto.exists_comap (ha : a.IsIsoOnto U) (V : Opens N.space) :
    ∃ V' ≤ U, Opens.comap a.toContinuousMap V' = V :=
  ⟨⟨a '' V, ha.isOpenEmbedding.1.isOpenMap _ V.2⟩, by
    rintro _ ⟨x, -, rfl⟩
    exact ha.1 x, Opens.ext (preimage_image_eq _ ha.isOpenEmbedding.1.injective)⟩

theorem CSManifold.hasValue_pullback_iff (f : Hom N M) {V : Opens M.space} {s : M.functions V}
    {x : N.space} (hx : f x ∈ V) {c : ℂ} :
    N.HasValue (f.pullback V s) x c ↔ M.HasValue s (f x) c := by
  refine ⟨fun h => ?_, fun h => h.pullback f⟩
  obtain ⟨d, hd⟩ := exists_hasValue hx s
  exact h.unique (U := Opens.comap f.toContinuousMap V) hx (hd.pullback f) ▸ hd

theorem PlanePoint.pullback_injective (ha : a.IsIsoOnto U) {V : Opens M.space} (hV : V ≤ U)
    {m m' : PlanePoint M V} (h : m.pullback a = m'.pullback a) : m = m' :=
  have hb := (ha.bijective_pullback hV).1
  PlanePoint.ext (hb (congrArg PlanePoint.z h)) (hb (congrArg PlanePoint.zbar h))
    (hb (congrArg PlanePoint.θ h))

namespace PlaneChart

/-- A chart on an open subset is a chart of the whole. -/
theorem exists_pullback_eq (ha : a.IsIsoOnto U) (c : PlaneChart N) :
    ∃ d : PlaneChart M, d.domain ≤ U ∧ d.pullback a = c := by
  obtain ⟨V, m⟩ := c
  obtain ⟨V', hV', rfl⟩ := ha.exists_comap V
  have hb := ha.bijective_pullback hV'
  obtain ⟨z, hz⟩ := hb.2 m.z
  obtain ⟨zbar, hzbar⟩ := hb.2 m.zbar
  obtain ⟨θ, hθ⟩ := hb.2 m.θ
  refine ⟨⟨V', {
    z := z
    zbar := zbar
    θ := θ
    parity_z := hb.1 (((a.pullback V').map_parity z).trans (by rw [hz, m.parity_z]))
    parity_zbar := hb.1 (((a.pullback V').map_parity zbar).trans (by rw [hzbar, m.parity_zbar]))
    parity_θ := hb.1 (((a.pullback V').map_parity θ).trans (by rw [map_neg, hθ, m.parity_θ]))
    conj := fun y hy => ?_ }⟩, hV', Sigma.ext rfl (heq_of_eq (PlanePoint.ext hz hzbar hθ))⟩
  obtain ⟨x, rfl⟩ := ha.isOpenEmbedding.2.symm.subset (hV' hy)
  obtain ⟨c, hc, hc'⟩ := m.conj x hy
  exact ⟨c, (hasValue_pullback_iff a hy).1 (hz ▸ hc), (hasValue_pullback_iff a hy).1 (hzbar ▸ hc')⟩

variable {p : Hom M S} {d d' : PlaneChart M}

theorem IsOpenEmbedding.of_pullback (ha : a.IsIsoOnto U) (hd : d.domain ≤ U)
    (h : (d.pullback a).IsOpenEmbedding (p.comp a)) : d.IsOpenEmbedding p := by
  obtain ⟨O, hO, hdO, hu⟩ := h
  refine ⟨O, hO, fun y hy => ?_, fun T f m hm => ?_⟩
  · obtain ⟨x, rfl⟩ := ha.isOpenEmbedding.2.symm.subset (hd hy)
    exact (hdO x hy).imp fun w hw => ⟨(hasValue_pullback_iff a hy).1 hw.1, hw.2⟩
  · obtain ⟨g, ⟨hg, hg', hg''⟩, hgu⟩ := hu T f m hm
    refine ⟨a.comp g, ⟨hg, hg', hg''⟩, fun k hk => ?_⟩
    obtain ⟨l, rfl, -⟩ := ha.2 T k fun t => hd (hk.1 t)
    exact congrArg a.comp (hgu l hk)

theorem IsometricAt.of_pullback (ha : a.IsIsoOnto U) {x : N.space}
    (h : IsometricAt (p.comp a) (d.pullback a) (d'.pullback a) x) : IsometricAt p d d' (a x) := by
  obtain ⟨V, g, W, hW, hW', hV, hx, e⟩ := h
  obtain ⟨W, hWU, rfl⟩ := ha.exists_comap W
  have hs : ∀ {y}, y ∈ W → ∃ x, a x = y := fun hy => ha.isOpenEmbedding.2.symm.subset (hWU hy)
  have h₁ : W ≤ d.domain := fun y hy => by
    obtain ⟨x, rfl⟩ := hs hy
    exact hW hy
  have h₂ : W ≤ d'.domain := fun y hy => by
    obtain ⟨x, rfl⟩ := hs hy
    exact hW' hy
  have h₃ : W ≤ Opens.comap p.toContinuousMap V := fun y hy => by
    obtain ⟨x, rfl⟩ := hs hy
    exact hV hy
  refine ⟨V, g, W, h₁, h₂, h₃, hx, PlaneIsometry.sends_iff.2
    (PlanePoint.pullback_injective ha hWU ?_)⟩
  have e' := PlaneIsometry.sends_iff.1
    ((PlaneIsometry.sends_iff.2 rfl : g.Sends p h₃ (d.coords.restrict h₁) _).pullback a le_rfl)
  rw [PlanePoint.restrict_pullback, PlanePoint.restrict_refl] at e'
  refine Eq.trans ?_ ((PlaneIsometry.sends_iff.1 e).trans e'.symm)
  exact (PlanePoint.restrict_refl _).symm.trans (PlanePoint.restrict_pullback h₂ le_rfl _)

end PlaneChart

namespace EuclideanFamily

/-- The total space of a family has two even and one odd dimension more than the parameters. -/
theorem exists_trivialization (Y : EuclideanFamily S) (y : Y.total.space) :
    ∃ t : Y.total.Trivialization (S.evenDim + 2) (S.oddDim + 1), y ∈ t.domain := by
  obtain ⟨c, hc, hyc⟩ := Y.exists_chart y
  obtain ⟨t, ht⟩ := S.locallyTrivial (Y.proj y)
  obtain ⟨D, hD, g, hg, -, -⟩ := (Y.isOpenEmbedding c hc).exists_model t
  obtain ⟨x, rfl⟩ := hg.isOpenEmbedding.2.symm.subset
    (show y ∈ c.domain ⊓ Opens.comap Y.proj.toContinuousMap t.domain from ⟨hyc, ht⟩)
  exact hg.exists_trivialization x

/-- An injective isometry over the identity of the parameters is an isomorphism onto an open
subset. -/
theorem Isometry.isIsoOnto {Y' Y : EuclideanFamily S} (φ : Isometry (.id S) Y' Y)
    (h : Function.Injective φ.map) : ∃ U, φ.map.IsIsoOnto U :=
  φ.map.isIsoOnto_of_injective h φ.exists_isIsoOnto

/-- Two families with isomorphic open subsets are glued to a family in which they intersect in this
subset, if its points form a closed subset of the product. -/
theorem exists_isUnion {W A B : EuclideanFamily S} (i : Isometry (.id S) W A)
    (j : Isometry (.id S) W B) (hi : Function.Injective i.map) (hj : Function.Injective j.map)
    (h : IsClosed (range fun w => (i.map w, j.map w))) :
    ∃ (M : EuclideanFamily S) (a : Isometry (.id S) A M) (b : Isometry (.id S) B M),
      IsUnion a.map b.map i.map j.map ∧ ∀ c ∈ M.atlas,
        c.pullback a.map ∈ A.atlas ∧ (c.domain : Set M.total.space) ⊆ range a.map ∨
          c.pullback b.map ∈ B.atlas ∧ (c.domain : Set M.total.space) ⊆ range b.map := by
  obtain ⟨U, hU⟩ := i.isIsoOnto hi
  obtain ⟨V, hV⟩ := j.isIsoOnto hj
  obtain ⟨M, a, b, -, hM⟩ := CSManifold.exists_isUnion hU hV h A.exists_trivialization
    B.exists_trivialization
  obtain ⟨p, ⟨hpa, hpb⟩, -⟩ := hM.existsUnique_hom (f := A.proj) (g := B.proj)
    (i.proj_comp.trans j.proj_comp.symm)
  obtain ⟨Ua, ha⟩ := hM.exists_left
  obtain ⟨Ub, hb⟩ := hM.exists_right
  have hmix : ∀ c : PlaneChart M, c.pullback a ∈ A.atlas → ∀ c' : PlaneChart M, c'.domain ≤ Ub →
      c'.pullback b ∈ B.atlas → ∀ x, a x ∈ c.domain → a x ∈ c'.domain →
        PlaneChart.IsometricAt p c c' (a x) := fun c hc c' hcb hc' x hx hx' => by
    obtain ⟨w, hw⟩ := hM.inter ⟨⟨x, rfl⟩, hb.isOpenEmbedding.2.symm.subset (hcb hx')⟩
    obtain ⟨e, he, hwe⟩ := W.exists_chart w
    have hw' : b (j.map w) = a x := (congrArg (fun k : Hom _ _ => k w) hM.comm).symm.trans hw
    have h₁ := i.isometricAt e he _ hc w hwe (show (a.comp i.map) w ∈ c.domain from hw ▸ hx)
    have h₂ := j.isometricAt e he _ hc' w hwe (show b (j.map w) ∈ c'.domain from hw' ▸ hx')
    have hp : p.comp (a.comp i.map) = W.proj := (congrArg (Hom.comp · i.map) hpa).trans i.proj_comp
    rw [← hw]
    refine .of_pullback (ha.comp hU) ?_
    rw [hp]
    exact h₁.symm.trans ((congrArg (fun k => PlaneChart.IsometricAt W.proj e (c'.pullback k) w)
      hM.comm).mpr h₂)
  let F : EuclideanFamily S :=
    { total := M
      proj := p
      atlas := {d | d.domain ≤ Ua ∧ d.pullback a ∈ A.atlas} ∪
        {d | d.domain ≤ Ub ∧ d.pullback b ∈ B.atlas}
      isOpenEmbedding := by
        rintro d (⟨hd, hd'⟩ | ⟨hd, hd'⟩)
        · exact .of_pullback ha hd (hpa ▸ A.isOpenEmbedding _ hd')
        · exact .of_pullback hb hd (hpb ▸ B.isOpenEmbedding _ hd')
      exists_chart := fun y => by
        rcases hM.cover.ge (mem_univ y) with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · obtain ⟨c, hc, hx⟩ := A.exists_chart x
          obtain ⟨d, hd, rfl⟩ := PlaneChart.exists_pullback_eq ha c
          exact ⟨d, .inl ⟨hd, hc⟩, hx⟩
        · obtain ⟨c, hc, hx⟩ := B.exists_chart x
          obtain ⟨d, hd, rfl⟩ := PlaneChart.exists_pullback_eq hb c
          exact ⟨d, .inr ⟨hd, hc⟩, hx⟩
      isometricAt := by
        rintro c (⟨hc, hc'⟩ | ⟨hc, hc'⟩) d (⟨hd, hd'⟩ | ⟨hd, hd'⟩) y hy hy'
        · obtain ⟨x, rfl⟩ := ha.isOpenEmbedding.2.symm.subset (hc hy)
          exact .of_pullback ha (hpa ▸ A.isometricAt _ hc' _ hd' x hy hy')
        · obtain ⟨x, rfl⟩ := ha.isOpenEmbedding.2.symm.subset (hc hy)
          exact hmix c hc' d hd hd' x hy hy'
        · obtain ⟨x, rfl⟩ := ha.isOpenEmbedding.2.symm.subset (hd hy')
          exact (hmix d hd' c hc hc' x hy' hy).symm
        · obtain ⟨x, rfl⟩ := hb.isOpenEmbedding.2.symm.subset (hc hy)
          exact .of_pullback hb (hpb ▸ B.isometricAt _ hc' _ hd' x hy hy') }
  refine ⟨F, ⟨a, hpa, fun c hc d hd x hx hx' => ?_⟩, ⟨b, hpb, fun c hc d hd x hx hx' => ?_⟩, hM,
    fun c => .imp (fun h => ⟨h.2, fun _ hx => ha.isOpenEmbedding.2.ge (h.1 hx)⟩) fun h =>
      ⟨h.2, fun _ hx => hb.isOpenEmbedding.2.ge (h.1 hx)⟩⟩
  · obtain ⟨c, hc', rfl⟩ := PlaneChart.exists_pullback_eq ha c
    exact (F.isometricAt c (.inl ⟨hc', hc⟩) d hd (a x) hx hx').pullback (f := .id S) hpa
  · obtain ⟨c, hc', rfl⟩ := PlaneChart.exists_pullback_eq hb c
    exact (F.isometricAt c (.inr ⟨hc', hc⟩) d hd (b x) hx hx').pullback (f := .id S) hpb

/-- A morphism is isometric at the points of an open subset if its restriction is an isometry. -/
theorem Isometry.isometricAt_of_comp {P M N : EuclideanFamily S} (p : Isometry (.id S) P M)
    (q : Isometry (.id S) P N) (hp : Function.Injective p.map) {s : Hom M.total N.total}
    (hq : s.comp p.map = q.map) {c : PlaneChart M.total} (hc : c ∈ M.atlas) {d : PlaneChart N.total}
    (hd : d ∈ N.atlas) {x : P.total.space} (hx : p.map x ∈ c.domain)
    (hx' : s (p.map x) ∈ d.domain) : PlaneChart.IsometricAt M.proj c (d.pullback s) (p.map x) := by
  obtain ⟨U, hU⟩ := p.isIsoOnto hp
  obtain ⟨e, he, hxe⟩ := P.exists_chart x
  refine .of_pullback hU ?_
  have hp : M.proj.comp p.map = P.proj := p.proj_comp
  rw [hp]
  refine (p.isometricAt e he c hc x hxe hx).symm.trans ?_
  exact (congrArg (fun k => PlaneChart.IsometricAt P.proj e (d.pullback k) x) hq).mpr
    (q.isometricAt e he d hd x hxe (hq ▸ hx'))

/-- A family that is covered by two open subsets is their pushout. -/
theorem existsUnique_isometry {W A B M N : EuclideanFamily S} {i : Isometry (.id S) W A}
    {j : Isometry (.id S) W B} {a : Isometry (.id S) A M} {b : Isometry (.id S) B M}
    (h : IsUnion a.map b.map i.map j.map) (f : Isometry (.id S) A N) (g : Isometry (.id S) B N)
    (hfg : f.map.comp i.map = g.map.comp j.map) :
    ∃! s : Isometry (.id S) M N, s.map.comp a.map = f.map ∧ s.map.comp b.map = g.map := by
  obtain ⟨s, ⟨hsa, hsb⟩, hs⟩ := h.existsUnique_hom hfg
  refine ⟨⟨s, ?_, fun c hc d hd y hy hy' => ?_⟩, ⟨hsa, hsb⟩, fun t ht =>
    Isometry.ext (hs t.map ht)⟩
  · have hM : M.proj.comp a.map = A.proj := a.proj_comp
    have hM' : M.proj.comp b.map = B.proj := b.proj_comp
    refine (h.existsUnique_hom (f := A.proj) (g := B.proj)
      (i.proj_comp.trans j.proj_comp.symm)).unique ⟨?_, ?_⟩ ⟨hM, hM'⟩
    · exact (congrArg N.proj.comp hsa).trans f.proj_comp
    · exact (congrArg N.proj.comp hsb).trans g.proj_comp
  · rcases h.cover.ge (mem_univ y) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact a.isometricAt_of_comp f h.exists_left.choose_spec.isOpenEmbedding.1.injective hsa hc hd
        hy hy'
    · exact b.isometricAt_of_comp g h.exists_right.choose_spec.isOpenEmbedding.1.injective hsb hc hd
        hy hy'

end EuclideanFamily

end FurtherTheory

end
