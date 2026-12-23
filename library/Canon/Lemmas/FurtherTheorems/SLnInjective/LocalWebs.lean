/-
Webs from sets that are webs near each of their points.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.StarNet

/-!
# Webs are local objects

A set of oriented framed points of a thickened surface which has a compact set of points and is a
web near each of them is a web.

## Main definitions

* `FurtherTheorems.SLnInjective.IsWebAt`: the data of a web are near a point those of a web.

## Main results

* `FurtherTheorems.SLnInjective.exists_framedWeb`: the web.
-/

open Set Filter Skein
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ} {A : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))} {V : Set (S × ℝ)}
  {T : Fin n → Set (S × ℝ)}

/-- The star is an end on a wall: one arc with upward vertical framing there. -/
structure Star.IsWallEnd {p : S × ℝ} (s : Star A p) : Prop where
  /-- There is one arc. -/
  num_eq : s.num = 1
  /-- Its framing is vertical. -/
  vertical : ∀ k, ∃ r : ℝ, 0 < r ∧ @Eq (E × ℝ) (s.framing k) (0, r)

variable (A V T) in
/-- Near the point `p` the data `A`, `V` and `T` are the oriented framed points, the vertices and the
end points with each state of a stated `n`-web. -/
def IsWebAt (p : S × ℝ) : Prop :=
  (p.1 ∈ I.interior S ∧ (∀ k, p ∉ T k) ∧ IsInnerWebAt A n V p) ∨
    (p.1 ∈ I.boundary S ∧ p ∉ V ∧ (∃! k, p ∈ T k) ∧ ∃ s : Star A p, s.IsWallEnd)

theorem IsWebAt.exists_star {p : S × ℝ} (h : IsWebAt A V T p) : ∃ s : Star A p,
    (p.1 ∈ I.interior S ∧ (∀ k, p ∉ T k) ∧ ((p ∉ V ∧ s.IsJoint) ∨ (p ∈ V ∧ s.IsVertex n))) ∨
      (p.1 ∈ I.boundary S ∧ p ∉ V ∧ (∃! k, p ∈ T k) ∧ s.IsWallEnd) := by
  rcases h with ⟨h1, h2, s, h3⟩ | ⟨h1, h2, h3, s, h4⟩
  · exact ⟨s, Or.inl ⟨h1, h2, h3⟩⟩
  · exact ⟨s, Or.inr ⟨h1, h2, h3, h4⟩⟩

/-- **A set which is a web near each of its points is a web.** -/
theorem exists_framedWeb [T2Space S] (hA : IsCompact (Sigma.fst '' A))
    (h : ∀ p ∈ Sigma.fst '' A, IsWebAt A V T p) (hV : V.Finite) (hT : ∀ k, (T k).Finite)
    (hVA : V ⊆ Sigma.fst '' A) (hTA : ∀ k, T k ⊆ Sigma.fst '' A)
    (hheight : ∀ p ∈ ⋃ k, T k, ∀ q ∈ ⋃ k, T k, connectedComponentIn (I.boundary S) p.1 =
      connectedComponentIn (I.boundary S) q.1 → p.2 = q.2 → p = q) :
    ∃ W : FramedWeb I S n, W.frames = A ∧ W.vertices = V ∧ W.states = T := by
  choose s hs using fun p : Sigma.fst '' A => (h p.1 p.2).exists_star
  set V' : Set (S × ℝ) := V ∪ ⋃ k, T k with hV'
  have hfin : V'.Finite := hV.union (finite_iUnion hT)
  have hsub : V' ⊆ Sigma.fst '' A := union_subset hVA (iUnion_subset hTA)
  obtain ⟨nC, nE, c, e, σ, hnet, hfr, hσ⟩ := exists_isNet_of_star hA s hfin hsub fun p hp => by
    rcases hs p with ⟨-, -, h1 | h1⟩ | ⟨-, -, ⟨k, hk, -⟩, -⟩
    · exact h1.2
    · exact absurd (Or.inl h1.1) hp
    · exact absurd (Or.inr (mem_iUnion.2 ⟨k, hk⟩)) hp
  have hdis : ∀ p : S, p ∈ I.interior S → p ∉ I.boundary S := fun p hp hp' =>
    disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hp hp'
  -- the ends of the edges are the points of `V'`
  have hproj : ∀ x, (endFrame e x).proj = (σ x).1.1.1 := fun x => by
    rw [(hσ x).2.1]
    have := (s (σ x).1.1).proj_end (σ x).2
    rwa [(hσ x).1] at this
  have hmemV : ∀ x, (endFrame e x).proj ∈ V' := fun x => hproj x ▸ (σ x).1.2
  have harm : ∀ p : Sigma.fst '' A, Nonempty (Fin (s p).num) := by
    rintro ⟨_, x, hx, rfl⟩
    obtain ⟨k, -⟩ := mem_iUnion.1 (((s ⟨x.1, x, hx, rfl⟩).near.self_of_nhds x rfl).1 hx)
    exact ⟨k⟩
  have hex : ∀ p ∈ V', ∃ x, (endFrame e x).proj = p := by
    intro p hp
    obtain ⟨k⟩ := harm ⟨p, hsub hp⟩
    refine ⟨σ.symm ⟨⟨⟨p, hsub hp⟩, hp⟩, k⟩, ?_⟩
    rw [hproj, σ.apply_symm_apply]
  have hint : ∀ p ∈ Sigma.fst '' A, p ∉ V' → p.1 ∈ I.interior S := by
    intro p hp hpV
    rcases h p hp with h1 | ⟨-, -, ⟨k, hk, -⟩, -⟩
    · exact h1.1
    · exact absurd (Or.inr (mem_iUnion.2 ⟨k, hk⟩)) hpV
  -- two ends at one point of a wall are equal
  have hwall : ∀ x y, (endFrame e x).proj = (endFrame e y).proj →
      (endFrame e x).proj.1 ∈ I.boundary S → x = y := by
    intro x y hxy hx
    have h1 : (σ x).1 = (σ y).1 :=
      Subtype.ext (Subtype.ext ((hproj x).symm.trans (hxy.trans (hproj y))))
    refine σ.injective ?_
    have h2 : (s (σ x).1.1).num = 1 := by
      rcases hs (σ x).1.1 with h2 | h2
      · exact absurd (hproj x ▸ hx) (hdis _ h2.1)
      · exact h2.2.2.2.num_eq
    generalize σ x = g at h1 h2 ⊢
    generalize σ y = g' at h1 h2 ⊢
    obtain ⟨q, k⟩ := g
    obtain ⟨q', k'⟩ := g'
    obtain rfl : q = q' := h1
    have : Subsingleton (Fin (s q.1).num) := by
      rw [h2]
      infer_instance
    exact congrArg (Sigma.mk q) (Subsingleton.elim _ _)
  -- the ends at a vertex
  have hvert : ∀ x, (endFrame e x).proj.1 ∈ I.interior S →
      (endFrame e x).proj ∈ V ∧ (s (σ x).1.1).IsVertex n := by
    intro x hx
    rw [hproj x] at hx ⊢
    rcases hs (σ x).1.1 with ⟨-, h1, h2 | h2⟩ | h2
    · rcases (σ x).1.2 with h3 | h3
      · exact absurd h3 h2.1
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h3
        exact absurd hk (h1 k)
    · exact h2
    · exact absurd h2.1 (hdis _ hx)
  have hstate : ∀ x, ∃ k, (endFrame e x).proj.1 ∈ I.boundary S → (endFrame e x).proj ∈ T k := by
    intro x
    rcases hs (σ x).1.1 with h1 | ⟨-, -, ⟨k, hk, -⟩, -⟩
    · have hx : (endFrame e x).proj.1 ∈ I.interior S := hproj x ▸ h1.1
      have h2 := (hvert x hx).2.num_eq
      exact ⟨Fin.cast h2 (σ x).2, fun h3 => absurd h3 (hdis _ hx)⟩
    · exact ⟨k, fun _ => hproj x ▸ hk⟩
  choose st hst using hstate
  have hcA : ∀ i t, (c i t).proj ∈ Sigma.fst '' A := fun i t =>
    ⟨_, hfr.subset (circle_mem_webFrames i t), rfl⟩
  have heA : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∈ Sigma.fst '' A := fun j t ht =>
    ⟨_, hfr.subset (edge_mem_webFrames j ht), rfl⟩
  have hparam : IsWebParam n c e := by
    refine ⟨fun i => ⟨(hnet.circle i).1, (hnet.circle i).2, fun t => hint _ (hcA i t) fun hV => ?_⟩,
      fun j => ⟨hnet.edge j, fun t ht => hint _ (heA j t (Ioo_subset_Icc_self ht)) fun hV => ?_⟩,
      hnet.circle_circle, hnet.circle_edge, fun j j' t ht t' ht' he => ?_, fun x hx => ?_,
      fun x y hx hy hxy hh => ?_, fun x hx => ?_⟩
    · obtain ⟨x, hx⟩ := hex _ hV
      exact hnet.circle_edge i x.1 t _ (endTime_mem_Icc x.2) hx.symm
    · obtain ⟨x, hx⟩ := hex _ hV
      rcases hnet.edge_edge j x.1 t (Ioo_subset_Icc_self ht) _ (endTime_mem_Icc x.2) hx.symm
        with h1 | h1
      · have := h1.2
        cases h2 : x.2 <;> rw [h2] at this <;> simp only [endTime] at this <;>
          linarith [ht.1, ht.2]
      · rcases h1.1 with h2 | h2 <;> linarith [ht.1, ht.2]
    · rcases hnet.edge_edge j j' t ht t' ht' he with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      obtain ⟨b, rfl⟩ : ∃ b, endTime b = t := by
        rcases h1 with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      obtain ⟨b', rfl⟩ : ∃ b', endTime b' = t' := by
        rcases h2 with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      by_cases hx : (endFrame e (j, b)).proj.1 ∈ I.boundary S
      · have h3 := hwall (j, b) (j', b') he hx
        exact Or.inl ⟨congrArg Prod.fst h3, congrArg (fun x : _ × Bool => endTime x.2) h3⟩
      · refine Or.inr ⟨h1, h2, ?_⟩
        have h3 := ModelWithCorners.compl_boundary (I := I) (M := S)
        exact h3.subset hx
    · rcases hs (σ x).1.1 with h1 | ⟨-, -, -, h1⟩
      · exact absurd (hproj x ▸ hx) (hdis _ h1.1)
      · obtain ⟨r, hr, h2⟩ := h1.vertical (σ x).2
        refine ⟨r, hr, Eq.trans ?_ h2⟩
        unfold endFraming Star.framing
        rw [(hσ x).1]
        exact congrArg (fun x : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (show E × ℝ from x.2))
          (hσ x).2.1
    · exact hwall x y (hheight _ (mem_iUnion.2 ⟨_, hst x hx⟩) _ (mem_iUnion.2 ⟨_, hst y hy⟩) hxy hh)
        hx
    · obtain ⟨hxV, hv⟩ := hvert x hx
      set q := (σ x).1 with hq
      have hsame : ∀ y, (endFrame e y).proj = (endFrame e x).proj ↔ (σ y).1 = q := fun y => by
        rw [hproj, hproj]
        exact ⟨fun h1 => Subtype.ext (Subtype.ext h1), fun h1 => by rw [h1]⟩
      refine ⟨?_, fun y hy => ?_⟩
      · have h1 : {y | (endFrame e y).proj = (endFrame e x).proj} =
            (fun k => σ.symm ⟨q, k⟩) '' (univ : Set (Fin (s q.1).num)) := by
          ext y
          rw [mem_ofPred_eq, hsame]
          constructor
          · intro h2
            obtain ⟨g, rfl⟩ := σ.symm.surjective y
            rw [σ.apply_symm_apply] at h2
            obtain ⟨q', k⟩ := g
            obtain rfl : q' = q := h2
            exact ⟨k, mem_univ _, rfl⟩
          · rintro ⟨k, -, rfl⟩
            rw [σ.apply_symm_apply]
        have h2 : Function.Injective fun k : Fin (s q.1).num => σ.symm ⟨q, k⟩ :=
          σ.symm.injective.comp sigma_mk_injective
        rw [h1, ncard_image_of_injective _ h2, ncard_univ, Nat.card_fin, hv.num_eq]
      · have hσx := hσ x
        have hσy := hσ y
        have hy' := (hsame y).1 hy
        have hyx : (σ y).2 ≍ (σ x).2 → y = x := fun h1 => σ.injective (Sigma.ext (hy'.trans hq) h1)
        have hq' : (σ x).1 = q := rfl
        clear_value q
        generalize σ x = g at hσx hyx hq'
        generalize σ y = g' at hσy hyx hy'
        obtain ⟨q₁, k⟩ := g
        obtain ⟨q₂, k'⟩ := g'
        obtain rfl : q₁ = q := hq'
        obtain rfl : q₂ = q₁ := hy'
        have hside : y.2 = x.2 := hσy.1.symm.trans ((hv.side_eq k' k).trans hσx.1)
        have harm := (s q₂.1).arm_end k' k
        have hdir := hv.direction k' k
        unfold Star.velocity Star.framing at hdir
        simp only at hσx hσy hyx
        rw [hσy.1, hσx.1] at harm hdir
        refine ⟨hside, hσy.2.1.trans (harm.trans hσx.2.1.symm), ?_⟩
        by_cases hk : k' = k
        · exact Or.inl (hyx (heq_of_eq hk))
        refine Or.inr fun a r ha h1 => ?_
        obtain ⟨rx, hrx, h2⟩ := hσx.2.2
        obtain ⟨ry, hry, h3⟩ := hσy.2.2
        have h4 : @Eq (E × ℝ) (endFraming e x) ((s q₂.1).arm k (endTime x.2)).2 :=
          congrArg (fun x : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (show E × ℝ from x.2))
            hσx.2.1
        have key : ∀ vy vx f' uy ux f : E × ℝ, vy = ry • uy → vx = rx • ux → f' = f →
            vy = a • vx + r • f' → uy = (a * rx / ry) • ux + (r / ry) • f := by
          rintro _ _ _ uy ux f rfl rfl rfl h5
          rw [← inv_smul_smul₀ hry.ne' uy, h5, smul_add, smul_smul, smul_smul, smul_smul]
          congr 2 <;> ring
        exact hdir hk _ _ (div_pos (mul_pos ha hrx) hry) (key _ _ _ _ _ _ h3 h2 h4 h1)
  refine ⟨⟨A, V, T, nC, nE, c, e, fun j b => st (j, b), hparam, hfr.symm, ?_, ?_⟩, rfl, rfl, rfl⟩
  · ext p
    constructor
    · intro hp
      obtain ⟨x, hx⟩ := hex p (Or.inl hp)
      rcases h p (hVA hp) with h1 | h1
      · exact ⟨h1.1, x, hx⟩
      · exact absurd hp h1.2.1
    · rintro ⟨hp, x, rfl⟩
      exact (hvert x hp).1
  · funext k
    ext p
    constructor
    · intro hp
      obtain ⟨x, rfl⟩ := hex p (Or.inr (mem_iUnion.2 ⟨k, hp⟩))
      rcases h _ (hTA k hp) with h1 | ⟨h1, -, h2, -⟩
      · exact absurd hp (h1.2.1 k)
      · exact ⟨h1, x, rfl, h2.unique (hst x h1) hp⟩
    · rintro ⟨hp, x, rfl, rfl⟩
      exact hst x hp

end FurtherTheorems.SLnInjective
