/-
Surgery on circle closures of links.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CircleClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SurgeryEmbedding

/-!
# Surgery on circle closures

A surgery on a 3-manifold off a link, carried out in a circle closure of the link as well, gives a
circle closure of the image of the link.

## Main results

* `InstantonKnot.IsCircleClosure.exists_surgery`
-/

open scoped Manifold ContDiff Topology
open Set Knot FurtherTheory.NullMove

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Surgery on circle closures.**  If a surgery along a solid torus off a link is carried out in a
circle closure of the link as well, then the result is a circle closure of the image of the link. -/
theorem IsCircleClosure.exists_surgery {M N : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {n : ℕ}
    {L : Link (𝓡 3) M n} {T : Tube L} {o : Manifold.Orientation (𝓡 3) M}
    {oN : Manifold.Orientation (𝓡 3) N} {A B : Marked} {incl : M → A.Y}
    {act : Circle → A.Y → A.Y} (h : IsCircleClosure o T A incl act) {κ : ℝ × ℂ → M} {g : M → N}
    {μ : ℝ × ℂ → N} (hg : Clasper.IsFramedSurgery o (fun _ : Unit => κ) oN g fun _ => μ)
    (hκ : ∀ q : ℝ × ℂ, ‖q.2‖ ≤ 1 → ∀ j p, κ q ≠ T j p) {f : A.Y → B.Y} {ν : ℝ × ℂ → B.Y}
    (hf : A.IsSurgery B (fun q => incl (κ q)) f ν)
    (hsurface : ∀ y, (∀ t : ℝ, incl (κ (t, 0)) ≠ y) → B.surface (f y) = A.surface y)
    (hcore : ∀ s : ℝ, B.surface (ν (s, 0)) = -1) (hgenus : B.genus = A.genus)
    {L' : Link (𝓡 3) N n} (T' : Tube L') (hT' : ∀ j p, T' j p = g (T j p)) :
    ∃ (incl' : N → B.Y) (act' : Circle → B.Y → B.Y), IsCircleClosure oN T' B incl' act' := by
  have hf' := hf.isFramedSurgery
  have hLT : ∀ {x}, x ∈ L.carrier ↔ ∃ j t, T j (t, 0) = x := fun {x} => by
    simp only [Knot.Link.carrier, mem_iUnion, mem_range, T.core]
  have hL' : L'.carrier = g '' L.carrier := by
    ext y
    simp only [Knot.Link.carrier, mem_image, mem_iUnion, mem_range, ← T.core, ← T'.core, hT']
    constructor
    · rintro ⟨j, t, rfl⟩
      exact ⟨_, ⟨j, t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, t, rfl⟩, rfl⟩
      exact ⟨j, t, rfl⟩
  have hκL : ∀ _ : Unit, ∀ q : ℝ × ℂ, ‖q.2‖ ≤ 1 → κ q ∉ L.carrier := fun _ q hq hm => by
    obtain ⟨j, t, e⟩ := hLT.1 hm
    exact hκ q hq j _ e.symm
  obtain ⟨incl', h1, h2, h3, h4, h5⟩ := exists_surgeryEmbedding hg L.isCompact_carrier h.injOn
    (fun x hx => (h.isLocalDiffeomorphAt x hx).contMDiffAt) h.preservesAt hκL hf'
  -- the cores
  set C : Set M := Clasper.GraphClasper.tubeCores fun _ : Unit => κ with hC
  set D : Set A.Y := Clasper.GraphClasper.tubeCores fun _ : Unit => fun q => incl (κ q) with hD
  have hCmem : ∀ {p}, p ∈ C ↔ ∃ t : ℝ, κ (t, 0) = p := fun {p} => by
    simp only [hC, Clasper.GraphClasper.tubeCores, mem_iUnion, mem_range, exists_const]
  have hDmem : ∀ {y}, y ∈ D ↔ ∃ t : ℝ, incl (κ (t, 0)) = y := fun {y} => by
    simp only [hD, Clasper.GraphClasper.tubeCores, mem_iUnion, mem_range, exists_const]
  have hTC : ∀ j p, T j p ∉ C := fun j p hp => by
    obtain ⟨t, e⟩ := hCmem.1 hp
    exact hκ _ (by simp) j p e
  have hκext : ∀ q : ℝ × ℂ, ‖q.2‖ ≤ 1 → κ q ∈ T.exterior := fun q hq hm => by
    obtain ⟨j, p, -, e⟩ := mem_iUnion.1 hm
    exact hκ q hq j p e.symm
  have hextL : ∀ {p}, p ∈ T.exterior → p ∉ L.carrier := fun {p} hp hm => by
    obtain ⟨j, t, rfl⟩ := hLT.1 hm
    exact hp (mem_iUnion.2 ⟨j, _, ⟨mem_univ _, by simp⟩, rfl⟩)
  have hinclD : ∀ {p}, p ∉ L.carrier → p ∉ C → incl p ∉ D := fun {p} hp hpC hm => by
    obtain ⟨t, e⟩ := hDmem.1 hm
    exact hpC (hCmem.2 ⟨t, h.injOn (hκL () _ (by simp)) hp e⟩)
  set P : Set A.Y := (incl '' T.exterior)ᶜ
  have hPD : P ⊆ Dᶜ := fun y hy hm => by
    obtain ⟨t, rfl⟩ := hDmem.1 hm
    exact hy ⟨_, hκext _ (by simp), rfl⟩
  have hDc : IsClosed D := hf'.1.isCompact_tubeCores.isClosed
  -- the points of the exterior of the new tube
  have hext : ∀ x ∈ T'.exterior, (∃ p ∈ T.exterior, p ∉ C ∧ g p = x) ∨ ∃ s : ℝ, μ (s, 0) = x := by
    intro x hx
    have key : ∀ p, p ∉ C → g p = x → p ∈ T.exterior := by
      rintro p - rfl hp
      obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact hx (mem_iUnion.2 ⟨j, q, hq, hT' j q⟩)
    rcases mem_or_mem_of_isFramedSurgery hg x with ⟨p, hp, rfl⟩ | ⟨-, ⟨s, w⟩, hq, rfl⟩
    · exact Or.inl ⟨p, key p hp rfl, hp, rfl⟩
    · rcases eq_or_ne w 0 with rfl | hw0
      · exact Or.inr ⟨s, rfl⟩
      · obtain ⟨-, hp, e⟩ := apply_tube_of_isFramedSurgery hg () s hw0 (by simpa using hq.2)
        exact Or.inl ⟨_, key _ hp e, hp, e⟩
  have hballs : ∀ s : ℝ, (s, (0 : ℂ)) ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 := fun s => by simp
  have hgext : ∀ p ∈ T.exterior, p ∉ C → g p ∈ T'.exterior := by
    intro p hp hpC hm
    obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 hm
    rw [hT'] at e
    exact hp (mem_iUnion.2 ⟨j, q, hq, hg.2.2.1 (hTC j q) hpC e⟩)
  have hμext : ∀ s : ℝ, μ (s, 0) ∈ T'.exterior := by
    intro s hm
    obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 hm
    exact hg.2.2.2.2.2.2.2.1 () s ⟨T j q, hTC j q, (hT' j q).symm.trans e⟩
  -- the part with the action
  have hPB : (incl' '' T'.exterior)ᶜ = f '' P := by
    ext z
    constructor
    · intro hz
      have key : ∀ y, y ∉ D → f y = z → z ∈ f '' P := by
        rintro y hy rfl
        refine ⟨y, fun hm => ?_, rfl⟩
        obtain ⟨p, hp, rfl⟩ := hm
        have hpC : p ∉ C := fun hc => by
          obtain ⟨t, rfl⟩ := hCmem.1 hc
          exact hy (hDmem.2 ⟨t, rfl⟩)
        exact hz ⟨g p, hgext p hp hpC, h1 p (hextL hp) hpC⟩
      rcases mem_or_mem_of_isFramedSurgery hf' z with ⟨y, hy, e⟩ | ⟨-, ⟨s, w⟩, hq, e⟩
      · exact key y hy e
      · rcases eq_or_ne w 0 with rfl | hw0
        · exact absurd ⟨_, hμext s, (h2 () _ (hballs s)).trans e⟩ hz
        · obtain ⟨-, hp, e'⟩ := apply_tube_of_isFramedSurgery hf' () s hw0 (by simpa using hq.2)
          exact key _ hp (e'.trans e)
    · rintro ⟨y, hy, rfl⟩ ⟨x, hx, e⟩
      rcases hext x hx with ⟨p, hp, hpC, rfl⟩ | ⟨s, rfl⟩
      · rw [h1 p (hextL hp) hpC] at e
        exact hy ⟨p, hp, hf'.2.2.1 (hinclD (hextL hp) hpC) (hPD hy) e⟩
      · rw [h2 () _ (hballs s)] at e
        exact hf'.2.2.2.2.2.2.2.1 () s ⟨y, hPD hy, e.symm⟩
  -- the inverse of the map of the surgery
  set r : B.Y → A.Y := Function.invFunOn f Dᶜ
  have hrf : ∀ y ∉ D, r (f y) = y := fun y hy => hf'.2.2.1.leftInvOn_invFunOn hy
  have hfD : ∀ y ∉ D, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f y := fun y hy =>
    hf'.2.1.contMDiffAt (hDc.isOpen_compl.mem_nhds hy)
  have hrs : ∀ y ∉ D, ContMDiffAt (𝓡 3) (𝓡 3) ∞ r (f y) := fun y hy =>
    Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (hfD y hy)
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hf'.2.2.2.1 y hy)) contMDiffAt_id
      (Filter.eventually_of_mem (hDc.isOpen_compl.mem_nhds hy) hrf)
  have ha := h.isFreeCircleAction
  refine ⟨incl', fun c z => f (act c (r z)), ?_⟩
  have hact : ∀ c, ∀ y ∈ P, f (act c (r (f y))) = f (act c y) := fun c y hy => by
    rw [hrf y (hPD hy)]
  have hrP : ∀ y ∈ P, r (f y) ∈ P := fun y hy => (hrf y (hPD hy)).symm ▸ hy
  have hinclf : ∀ j t (w : ℂ), w ≠ 0 → incl' (T' j (t, w)) = f (incl (T j (t, w))) ∧
      incl (T j (t, w)) ∉ D := fun j t w hw => by
    have hL : T j (t, w) ∉ L.carrier := fun hm => by
      obtain ⟨i, s, e⟩ := hLT.1 hm
      exact hw (T.injective e).2.1.symm
    rw [hT']
    exact ⟨h1 _ hL (hTC _ _), hinclD hL (hTC _ _)⟩
  have hsP : ∀ y ∈ P, B.surface (f y) = A.surface y := fun y hy =>
    hsurface y fun t e => hPD hy (hDmem.2 ⟨t, e⟩)
  have hsi : ∀ x ∈ T'.exterior, B.surface (incl' x) = -1 := by
    intro x hx
    rcases hext x hx with ⟨p, hp, hpC, rfl⟩ | ⟨s, rfl⟩
    · rw [h1 p (hextL hp) hpC, hsurface _ fun t e => hinclD (hextL hp) hpC (hDmem.2 ⟨t, e⟩),
        h.surface_incl p hp]
    · rw [h2 () _ (hballs s), hcore]
  constructor
  · rw [hL']
    exact h3
  · rw [hL']
    exact h4
  · rw [hL']
    exact h5
  · rw [hPB]
    constructor
    · rintro c _ ⟨y, hy, rfl⟩
      exact ⟨act c y, ha.mapsTo c hy, (hact c y hy).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      rw [hact 1 y hy, ha.one y hy]
    · rintro b c _ ⟨y, hy, rfl⟩
      rw [hact _ y hy, hact c y hy, hact b _ (ha.mapsTo c hy), ha.mul b c y hy]
    · rintro c _ ⟨y, hy, rfl⟩ e
      rw [hact c y hy] at e
      exact ha.free c y hy (hf'.2.2.1 (hPD (ha.mapsTo c hy)) (hPD hy) e)
    · rintro ⟨c, _⟩ ⟨-, y, hy, rfl⟩
      have h6 : ContMDiffWithinAt ((𝓡 1).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3)) ∞
          (fun p : Circle × B.Y => (p.1, r p.2)) (univ ×ˢ (f '' P)) (c, f y) :=
        (contMDiffAt_fst.prodMk ((hrs y (hPD hy)).comp (c, f y) contMDiffAt_snd)).contMDiffWithinAt
      have h7 : MapsTo (fun p : Circle × B.Y => (p.1, r p.2)) (univ ×ˢ (f '' P)) (univ ×ˢ P) := by
        rintro ⟨b, _⟩ ⟨-, z, hz, rfl⟩
        exact ⟨mem_univ _, hrP z hz⟩
      have h8 := ContMDiffWithinAt.comp (c, f y) (g := fun p : Circle × A.Y => act p.1 p.2)
        (ha.contMDiffOn _ ⟨mem_univ _, hrP y hy⟩) h6 h7
      refine ContMDiffAt.comp_contMDiffWithinAt _ (hfD _ ?_) h8
      rw [hrf y (hPD hy)]
      exact hPD (ha.mapsTo c hy)
  · have e : f '' P \ {z | B.surface z = 1} = f '' (P \ {y | A.surface y = 1}) := by
      ext z
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, h1⟩
        exact ⟨y, ⟨hy, fun h2 => h1 ((hsP y hy).trans h2)⟩, rfl⟩
      · rintro ⟨y, ⟨hy, h1⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, fun h2 => h1 ((hsP y hy).symm.trans h2)⟩
    rw [hPB, e]
    exact h.isConnected_diff.image f fun y hy => (hfD y (hPD hy.1)).continuousAt.continuousWithinAt
  · intro c j t w hw0 hw1
    obtain ⟨e, hD⟩ := hinclf j t w hw0
    rw [e, hrf _ hD, h.act_incl c j t w hw0 hw1, (hinclf j t _ (mul_ne_zero c.coe_ne_zero hw0)).1]
  · exact hsi
  · rw [hPB]
    rintro c _ ⟨y, hy, rfl⟩
    rw [hact c y hy, hsP _ (ha.mapsTo c hy), hsP y hy, h.surface_act c y hy]
  · have hne : (-1 : ℂ) ≠ 1 := by norm_num
    have hsub : {y | A.surface y = 1} ⊆ P := by
      rintro _ hy ⟨p, hp, rfl⟩
      exact hne ((h.surface_incl p hp).symm.trans hy)
    have hsurf : {z | B.surface z = 1} = f '' {y | A.surface y = 1} := by
      ext z
      constructor
      · intro hz
        obtain ⟨y, hy, rfl⟩ : z ∈ f '' P := by
          rw [← hPB]
          rintro ⟨x, hx, rfl⟩
          exact hne ((hsi x hx).symm.trans hz)
        exact ⟨y, (hsP y hy).symm.trans hz, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact (hsP y (hsub hy)).trans hy
    rw [hsurf]
    exact h.isConnected_surface.image f fun y hy =>
      (hfD y (hPD (hsub hy))).continuousAt.continuousWithinAt
  · rw [hgenus, h.genus]
  · intro j
    obtain ⟨a, ha, ha'⟩ := hf.grading
    obtain ⟨b, hb, hb'⟩ := h.grading_incl j
    have hc : ∀ c : Circle, (c / 2 : ℂ) ≠ 0 := fun c => div_ne_zero c.coe_ne_zero two_ne_zero
    have hL : ∀ c : Circle, T j (0, (c / 2 : ℂ)) ∉ L.carrier := fun c hm => by
      obtain ⟨i, s, e⟩ := hLT.1 hm
      exact hc c (T.injective e).2.1.symm
    have hκT : ∀ c : Circle, incl (T j (0, (c / 2 : ℂ))) ∈ (solidTorus fun q => incl (κ q))ᶜ := by
      rintro c ⟨q, hq, e⟩
      have hq1 : ‖q.2‖ ≤ 1 := by simpa using hq.2
      exact hκ q hq1 j _ (h.injOn (hκL () q hq1) (hL c) e)
    refine ⟨fun c => b c + a (incl (T j (0, (c / 2 : ℂ)))), hb.add ?_, fun c _ => ?_⟩
    · refine ha.comp (fun c _ => ?_) fun c _ => hκT c
      refine ((h.isLocalDiffeomorphAt _ (hL c)).contMDiffAt.continuousAt.comp
        (f := fun c : Circle => T j (0, (c / 2 : ℂ))) ?_).continuousWithinAt
      exact ((T.contMDiff j).continuous.comp (by fun_prop)).continuousAt
    · simp only [(hinclf j 0 _ (hc c)).1]
      rw [← Function.comp_apply (f := B.grading), ha' _ (hκT c), show A.grading _ = _ from
        hb' c (mem_univ c), mul_assoc, ← Complex.exp_add, ← add_mul, Complex.ofReal_add]

end FurtherProofs.InstantonKnot
