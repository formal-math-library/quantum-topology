/-
Link cobordisms whose surface joins each component of the first link to one component of the last.
-/
import Canon.Knot.Movie
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.Cobordism.StepReverse

/-!
# Link cobordisms that match the components of two links

An isotopy of the plane carries each component of the first link to a component of the last one, and
the surface that it sweeps out has one connected piece for each of them.  So it can be read off the
isotopy class of a link cobordism which component becomes which.

## Main definitions and results

* `Knot.LinkCobordism.Matches`: the surface has one piece for every component of the first link, and
  it ends at one component of the last link.
* `Knot.LinkCobordism.Matches.unique`: the bijection of the components is determined.
* `Knot.MovieStep.IsPiece.exists_matches`: isotopies of the plane.
-/

open scoped Manifold ContDiff

open Set Function

namespace Knot

namespace LinkCobordism

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}
  {S S' : LinkCobordism L₀ L₁} {e e' : Fin n₀ ≃ Fin n₁}

/-- The surface of the link cobordism `S` consists of connected pieces without common points, one
for each component of the first link, and the piece at the component `i` ends at the component `e i`
of the last link. -/
def Matches (S : LinkCobordism L₀ L₁) (e : Fin n₀ ≃ Fin n₁) : Prop :=
  ∃ C : Fin n₀ → Set (EuclideanSpace ℝ (Fin 3) × ℝ), (∀ i, IsConnected (C i)) ∧
    (∀ i, IsCompact (C i)) ∧ Pairwise (Disjoint on C) ∧ ⋃ i, C i = S.surface ∧
    ∀ i s, (L₀ i s, (0 : ℝ)) ∈ C i ∧ (L₁ (e i) s, (1 : ℝ)) ∈ C i

/-- The bijection between the components is determined by the surface. -/
theorem Matches.unique (h : S.Matches e) (h' : S.Matches e') : e = e' := by
  obtain ⟨C, hC, -, -, hU, hE⟩ := h
  obtain ⟨C', -, hc', hd', hU', hE'⟩ := h'
  refine Equiv.ext fun i => ?_
  have h1 : C i ⊆ C' i := FinitePieces.subset_of_inter_nonempty (fun j => (hc' j).isClosed) hd'
    (hC i).isPreconnected ((subset_iUnion C i).trans (hU.trans hU'.symm).subset)
    ⟨(L₀ i 0, 0), (hE i 0).1, (hE' i 0).1⟩
  have h2 := (hE' (e'.symm (e i)) 0).2
  rw [e'.apply_symm_apply] at h2
  by_contra hne
  refine (hd' (i := i) (j := e'.symm (e i)) fun h => hne ?_).le_bot ⟨h1 (hE i 0).2, h2⟩
  exact ((Equiv.eq_symm_apply e').1 h).symm

/-- Isotopies of link cobordisms keep the bijection. -/
theorem Matches.of_isotopicB (h : S.Matches e) (hS : S.IsotopicB S') : S'.Matches e := by
  obtain ⟨C, hC, hc, hd, hU, hE⟩ := h
  obtain ⟨ψ, -, -, hfix, him, -⟩ := hS
  have hpre : (ψ 1) ⁻¹' {p | 0 ≤ p.2 ∧ p.2 ≤ 1} = {p | 0 ≤ p.2 ∧ p.2 ≤ 1} := by
    ext p
    show 0 ≤ (ψ 1 p).2 ∧ (ψ 1 p).2 ≤ 1 ↔ 0 ≤ p.2 ∧ p.2 ≤ 1
    by_cases hp : p.2 ≤ 0 ∨ 1 ≤ p.2
    · rw [hfix 1 p hp]
    · have hq : ¬((ψ 1 p).2 ≤ 0 ∨ 1 ≤ (ψ 1 p).2) := fun hq =>
        hp (by rwa [(ψ 1).injective (hfix 1 (ψ 1 p) hq)] at hq)
      push Not at hp hq
      exact iff_of_true ⟨hq.1.le, hq.2.le⟩ ⟨hp.1.le, hp.2.le⟩
  refine ⟨fun i => ψ 1 '' C i, fun i => (hC i).image _ (ψ 1).continuous.continuousOn,
    fun i => (hc i).image (ψ 1).continuous, fun i j hij => ?_, ?_, fun i s => ?_⟩
  · exact (disjoint_image_iff (ψ 1).injective).2 (hd hij)
  · rw [← image_iUnion, hU]
    show ψ 1 '' (S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) = _
    conv_lhs => rw [← hpre]
    rw [image_inter_preimage, him]
    rfl
  · exact ⟨⟨_, (hE i s).1, hfix 1 _ (Or.inl le_rfl)⟩, ⟨_, (hE i s).2, hfix 1 _ (Or.inr le_rfl)⟩⟩

/-- The surface that a family of links sweeps out matches a component with the one that it
becomes. -/
theorem matches_of_family
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀)
    (hΦ : ∀ i, Continuous fun p : ℝ × ℝ => Φ p.1 i p.2) (h₀ : Φ 0 = L₀)
    (h₁ : ∀ i θ, Φ 1 i θ = L₁ (e i) θ)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier) : S.Matches e := by
  subst h₀
  let g : Fin n₀ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun i p => (Φ p.1 i p.2, p.1)
  have hg : ∀ i, Continuous (g i) := fun i => (hΦ i).prodMk continuous_fst
  have hc : ∀ i, IsCompact (g i '' Icc 0 1 ×ˢ univ) := fun i => by
    convert (isCompact_Icc.prod (isCompact_Icc (a := 0) (b := 0 + 2 * Real.pi))).image (hg i)
      using 1
    refine Subset.antisymm ?_ (image_mono (prod_mono subset_rfl (subset_univ _)))
    rintro _ ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
    obtain ⟨θ', hθ', h⟩ := ((Φ t).periodic i).image_Icc Real.two_pi_pos 0 ▸ mem_range_self θ
    exact ⟨(t, θ'), ⟨ht, hθ'⟩, Prod.ext h rfl⟩
  refine ⟨fun i => g i '' Icc 0 1 ×ˢ univ, fun i => ?_, hc, fun i j hij => disjoint_left.2 ?_, ?_,
    fun i s => ⟨⟨(0, s), ⟨⟨le_rfl, zero_le_one⟩, mem_univ s⟩, rfl⟩,
      (1, s), ⟨⟨zero_le_one, le_rfl⟩, mem_univ s⟩, Prod.ext (h₁ i s) rfl⟩⟩
  · exact ((isConnected_Icc zero_le_one).prod isConnected_univ).image _ (hg i).continuousOn
  · rintro _ ⟨⟨t, θ⟩, -, rfl⟩ ⟨⟨t', θ'⟩, -, h⟩
    obtain rfl : t' = t := congrArg Prod.snd h
    exact hij ((Φ t').injective (congrArg Prod.fst h)).1.symm
  · ext ⟨x, t⟩
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, ⟨t', θ⟩, ⟨ht, -⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨(hS t' ht _).2 (mem_iUnion.2 ⟨i, θ, rfl⟩), ht⟩
    · rintro ⟨h, ht⟩
      obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 ((hS t ht x).1 h)
      exact ⟨i, (t, θ), ⟨ht, mem_univ θ⟩, rfl⟩

/-- The product cobordism of a link matches each component with itself. -/
theorem matches_cylinder (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀) :
    (cylinder L).Matches (Equiv.refl _) :=
  matches_of_family (fun _ => L) (fun i => (L.contMDiff i).continuous.comp continuous_snd) rfl
    (fun _ _ => rfl) fun _ _ _ => Iff.rfl

/-- Stacked link cobordisms compose the bijections. -/
theorem Matches.stack {T : LinkCobordism L₁ L₂} {f : Fin n₁ ≃ Fin n₂} (h : S.Matches e)
    (h' : T.Matches f) : (S.stack T).Matches (e.trans f) := by
  obtain ⟨C, hC, hc, hd, hU, hE⟩ := h
  obtain ⟨C', hC', hc', hd', hU', hE'⟩ := h'
  let a : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun p => (p.1, p.2 / 2)
  let b : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun p =>
    (p.1, (p.2 + 1) / 2)
  have ha : Continuous a := continuous_fst.prodMk (continuous_snd.div_const 2)
  have hb : Continuous b := continuous_fst.prodMk ((continuous_snd.add_const 1).div_const 2)
  have ha' : Injective a := fun p q h =>
    Prod.ext (congrArg Prod.fst h :) (by linarith [show p.2 / 2 = q.2 / 2 from congrArg Prod.snd h])
  have hb' : Injective b := fun p q h => Prod.ext (congrArg Prod.fst h :)
    (by linarith [show (p.2 + 1) / 2 = (q.2 + 1) / 2 from congrArg Prod.snd h])
  have hm : ∀ i q, q ∈ C i → q ∈ S.surface := fun i q hq => hU.subset (mem_iUnion.2 ⟨i, hq⟩)
  have hm' : ∀ i q, q ∈ C' i → q ∈ T.surface := fun i q hq => hU'.subset (mem_iUnion.2 ⟨i, hq⟩)
  have key : ∀ i j, i ≠ j → Disjoint (a '' C i) (b '' C' (e j)) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨x, t⟩, hp, rfl⟩ ⟨⟨y, u⟩, hq, h⟩
    obtain rfl : y = x := congrArg Prod.fst h
    have h1 : (u + 1) / 2 = t / 2 := congrArg Prod.snd h
    have h2 : t ≤ 1 := (hm i _ hp).2.2
    have h3 : 0 ≤ u := (hm' _ _ hq).2.1
    obtain rfl : t = 1 := by linarith
    obtain rfl : u = 0 := by linarith
    obtain ⟨k, s, rfl⟩ := mem_iUnion.1 ((S.mem_carrier_one y).1 (hm i _ hp).1)
    obtain ⟨k, rfl⟩ := e.surjective k
    obtain rfl : i = k := by
      by_contra hne
      exact (hd hne).le_bot ⟨hp, (hE k s).2⟩
    exact (hd' (e.injective.ne hij)).le_bot ⟨(hE' (e i) s).1, hq⟩
  refine ⟨fun i => a '' C i ∪ b '' C' (e i), fun i => ?_,
    fun i => ((hc i).image ha).union ((hc' _).image hb), fun i j hij => ?_, ?_, fun i s => ⟨?_, ?_⟩⟩
  · refine IsConnected.union ⟨a (L₁ (e i) 0, 1), ⟨_, (hE i 0).2, rfl⟩, _, (hE' (e i) 0).1, ?_⟩
      ((hC i).image _ ha.continuousOn) ((hC' _).image _ hb.continuousOn)
    exact Prod.ext rfl (by norm_num)
  · exact (((disjoint_image_iff ha').2 (hd hij)).union_right (key i j hij)).union_left
      ((key j i hij.symm).symm.union_right ((disjoint_image_iff hb').2 (hd' (e.injective.ne hij))))
  · ext ⟨x, t⟩
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, ⟨⟨y, u⟩, hq, h⟩ | ⟨⟨y, u⟩, hq, h⟩⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · obtain ⟨h1, h2 : 0 ≤ u, h3 : u ≤ 1⟩ := hm i _ hq
        refine ⟨Or.inl ⟨?_, ?_⟩, ?_, ?_⟩
        · show u / 2 ≤ 1 / 2
          linarith
        · show (y, 2 * (u / 2)) ∈ S.carrier
          rwa [mul_div_cancel₀ u two_ne_zero]
        · show 0 ≤ u / 2
          linarith
        · show u / 2 ≤ 1
          linarith
      · obtain ⟨h1, h2 : 0 ≤ u, h3 : u ≤ 1⟩ := hm' _ _ hq
        refine ⟨Or.inr ⟨?_, ?_⟩, ?_, ?_⟩
        · show 1 / 2 ≤ (u + 1) / 2
          linarith
        · show (y, 2 * ((u + 1) / 2) - 1) ∈ T.carrier
          rwa [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right]
        · show 0 ≤ (u + 1) / 2
          linarith
        · show (u + 1) / 2 ≤ 1
          linarith
    · rintro ⟨⟨h : t ≤ 1 / 2, hx⟩ | ⟨h : 1 / 2 ≤ t, hx⟩, h0 : 0 ≤ t, h1 : t ≤ 1⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.superset ⟨hx, show 0 ≤ 2 * t by linarith,
          show 2 * t ≤ 1 by linarith⟩)
        exact ⟨i, Or.inl ⟨_, hi, Prod.ext rfl (mul_div_cancel_left₀ t two_ne_zero)⟩⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (hU'.superset ⟨hx, show 0 ≤ 2 * t - 1 by linarith,
          show 2 * t - 1 ≤ 1 by linarith⟩)
        obtain ⟨i, rfl⟩ := e.surjective i
        exact ⟨i, Or.inr ⟨_, hi, Prod.ext rfl (by
          show (2 * t - 1 + 1) / 2 = t
          ring)⟩⟩
  · exact Or.inl ⟨_, (hE i s).1, Prod.ext rfl (zero_div 2)⟩
  · exact Or.inr ⟨_, (hE' (e i) s).2, Prod.ext rfl (by norm_num)⟩

end LinkCobordism

section Steps

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- An isotopy of the plane matches the component of a free loop with the component that the loop
becomes. -/
theorem IsIsotopyStep.exists_matches (h : IsIsotopyStep F G E s) : ∃ e, E.Matches e ∧
    ∀ j j', s.loop j j' ↔ (G.loop j' : Fin G.n) = e (F.loop j) := by
  obtain ⟨Φ, e, ⟨hΦ, h₀, h₁, hE⟩, -, -, hs, -⟩ := h
  exact ⟨e, LinkCobordism.matches_of_family Φ (fun i => (hΦ i).continuous) h₀ h₁ hE, hs⟩

/-- A piece of a movie without an event matches the component of a free loop with the component that
the loop becomes. -/
theorem MovieStep.IsPiece.exists_matches (hs : s.kind = .isotopy) (h : s.IsPiece F G E) :
    ∃ e, E.Matches e ∧ ∀ j j', s.loop j j' ↔ (G.loop j' : Fin G.n) = e (F.loop j) := by
  obtain ⟨F', G', I, E', I', hI, hE, hI', rfl⟩ := h
  obtain ⟨e, he, hl⟩ := hI.exists_matches
  obtain ⟨f, hf, hl'⟩ := hI'.exists_matches
  obtain ⟨g, hg, hs'⟩ : ∃ g, E'.Matches g ∧
      ∀ j j', s.loop j j' ↔ (G'.loop j' : Fin G'.n) = g (F'.loop j) := by
    unfold MovieStep.IsRealizedBy at hE
    rw [hs] at hE
    exact hE.exists_matches
  refine ⟨_, (he.stack hg).stack hf, fun j j' => ?_⟩
  rw [hs', show (G.loop j' : Fin G.n) = f (G'.loop j') from (hl' j' j').1 rfl]
  show _ ↔ f (G'.loop j') = f (g (e (F.loop j)))
  rw [f.apply_eq_iff_eq, show (F'.loop j : Fin F'.n) = e (F.loop j) from (hl j j).1 rfl]

end Steps

end Knot
