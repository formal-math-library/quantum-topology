/-
Manifolds with one Seifert fibred piece and trees behind its ends are made of the pieces of a tree.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.BaseMap
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.PlanarAssembly

/-!
# One step up the tree

The base map of a Seifert fibred piece and the planar assembly show: if what lies behind all ends of
the piece but one is made of the pieces of trees, then so is the near side of the last end.  A
Seifert fibred manifold without boundary is made of the pieces of a closed tree.

## Main results

* `GraphManifold.Code.RealisesOn.absorb`: a collar is added.
* `GraphManifold.exists_realisesOn_of_hasEnds`: a piece with ends.
* `GraphManifold.exists_realises_of_seifertFibration`: a closed piece.
-/

open Topology Manifold3 Metric Set unitInterval Function
open scoped Manifold OnePoint

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

/-- A collar may be added to a part of a space that is made of the pieces of a tree. -/
theorem Code.RealisesOn.absorb {Y : Type u} [TopologicalSpace Y] {s : Code} {K M : Set Y}
    {f : Circle × Circle → Y} (hs : s.RealisesOn K f) (hK : IsClosed K)
    {C : (Circle × Circle) × I → Y} (hC : IsClosedEmbedding C)
    (h0 : (range fun x => C (x, 0)) = range f) (hi : K ∩ range C = range f) (hM : K ∪ range C = M) :
    ∃ f', s.RealisesOn M f' ∧ range f' = range fun x => C (x, 1) := by
  obtain ⟨φ, hφ, hφf⟩ := hs
  obtain rfl : (fun x => (φ x : Y)) = f := funext hφf
  subst hM
  have hc : IsClosedEmbedding fun x : Circle × Circle => ((x, 0) : (Circle × Circle) × I) :=
    Continuous.isClosedEmbedding (by fun_prop) fun x y h => congrArg Prod.fst h
  obtain ⟨θ, hθ⟩ :=
    exists_homeomorph_of_range_eq hφ.isEmbedding_val (hC.comp hc).isEmbedding h0.symm
  have hv := (hK.union hC.isClosed_range).isClosedEmbedding_subtypeVal
  have hglue : IsGluedAlong (inclusion (subset_union_left (s := K) (t := range C)))
      (fun p : (Circle × Circle) × I =>
        (⟨C (θ p.1, p.2), .inr ⟨_, rfl⟩⟩ : ↥(K ∪ range C))) φ fun x => (x, 0) := by
    refine ⟨hv.of_comp_iff.1 hK.isClosedEmbedding_subtypeVal, hv.of_comp_iff.1
      (hC.comp (θ.prodCongr (.refl I)).isClosedEmbedding), ?_, fun k p => ?_⟩
    · refine eq_univ_of_forall fun ⟨y, hy⟩ => ?_
      rcases hy with hy | ⟨p, rfl⟩
      · exact .inl ⟨⟨y, hy⟩, rfl⟩
      · exact .inr ⟨(θ.symm p.1, p.2), Subtype.ext (by simp)⟩
    · refine Subtype.ext_iff.trans ⟨fun h => ?_, ?_⟩
      · obtain ⟨x, hx⟩ := hi.subset ⟨k.2, ⟨_, h.symm⟩⟩
        have h1 : (x, 0) = p := (θ.prodCongr (.refl I)).injective
          (hC.injective ((hθ x).trans (hx.trans h)))
        exact ⟨x, Subtype.ext hx.symm, h1.symm⟩
      · rintro ⟨x, rfl, rfl⟩
        exact (hθ x).symm
  exact ⟨fun x => C (θ x, 1), ⟨_, hφ.absorb hglue, fun _ => rfl⟩,
    θ.surjective.range_comp fun x => C (x, 1)⟩

/-- A finite type with a given first element. -/
theorem exists_equiv_fin {α : Type*} [Finite α] {n : ℕ} (h : Nat.card α = n + 2) (a : α) :
    ∃ e : Fin (n + 2) ≃ α, e 0 = a := by
  classical
  let e := (Finite.equivFinOfCardEq h).symm
  exact ⟨e.trans (Equiv.swap (e 0) a), Equiv.swap_apply_left _ _⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y]

/-- **One step up the tree.**  Let a closed oriented 3-manifold whose maps to the circle have
logarithms be the union of a Seifert fibred piece and of the sets behind its ends.  If all of these
but one are made of the pieces of reduced trees, not only of a solid torus, then so is the
complement of the last one. -/
theorem exists_realisesOn_of_hasEnds (o : Manifold.Orientation (𝓡 3) Y)
    (hlog : ∀ Θ : C(Y, Circle), ∃ f : C(Y, ℝ), ∀ x, Circle.exp (f x) = Θ x)
    {J : Type} [Finite J] {P : Set Y} {c : J → (Circle × Circle) × ℝ → Y} {W : J → Set Y}
    (h : HasEnds P c W) (S : SeifertFibration ↥(⋃ j, interior (W j))ᶜ) (j₀ : J)
    (hs : ∀ j, j ≠ j₀ → ∃ (s : Code) (f : Circle × Circle → Y), s.IsReduced ∧ s ≠ .solid ∧
      s.RealisesOn (W j) f ∧ range f = range fun x => c j (x, 0)) :
    ∃ (t : Code) (f : Circle × Circle → Y), t.IsReduced ∧
      t.RealisesOn (interior (W j₀))ᶜ f ∧ range f = range fun x => c j₀ (x, 0) := by
  obtain ⟨q, ι, _, D, s, m, hq, hD, hDd, hloc, h2, hm, hl, -, hC⟩ := exists_baseMap o hlog h S
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h2
  obtain ⟨e, he⟩ := exists_equiv_fin hn (.inl j₀)
  have hleg : ∀ i, i ≠ .inl j₀ → ∃ s, IsLeg q (D i) m s := by
    rintro (j | i) hj
    · obtain ⟨s, f, hr, hne, hf, hfr⟩ := hs j fun h => hj (congrArg _ h)
      obtain ⟨C, hC⟩ := hC j
      obtain ⟨f', hf', hfr'⟩ := hf.absorb (h.isClosed j) hC.isClosedEmbedding
        (hC.range_zero.trans hfr.symm) (hC.inter_eq.trans hfr.symm) hC.union_eq
      exact ⟨s, hr, f', hf', hfr'.trans hC.range_one, fun h => (hne h).elim⟩
    · exact ⟨s i, hl i⟩
  have : Nonempty Code := ⟨.solid⟩
  choose! s' hs' using hleg
  obtain ⟨t, f, ht, hf, hfr, -⟩ := exists_realisesOn_compl o hq (fun i => hD (e i))
    (fun i j hij => hDd (e.injective.ne hij))
    (fun x hx => hloc x fun i => by simpa using hx (e.symm i)) (m := m)
    (fun hn0 => hm (by omega)) fun i hi => hs' (e i) fun h => hi (e.injective (h.trans he.symm))
  rw [he] at hf hfr
  obtain ⟨C, hC⟩ := hC j₀
  have hb : D (.inl j₀) '' closedBall 0 1 \ D (.inl j₀) '' ball 0 1 =
      D (.inl j₀) '' sphere 0 1 := by
    rw [← image_sdiff (hD _).injective, closedBall_sdiff_ball]
  -- the collar, upside down
  let R := (Homeomorph.refl (Circle × Circle)).prodCongr unitInterval.symmHomeomorph
  have hR0 : ∀ x, (C ∘ R) (x, 0) = C (x, 1) := fun x => by simp [R]
  have hR1 : ∀ x, (C ∘ R) (x, 1) = C (x, 0) := fun x => by simp [R]
  have hsC : q ⁻¹' (D (.inl j₀) '' sphere 0 1) ⊆ range C := by
    rw [← hC.range_one]
    exact range_subset_iff.2 fun x => mem_range_self _
  have hint : (q ⁻¹' (D (.inl j₀) '' ball 0 1))ᶜ ∩ range (C ∘ R) = range f := by
    rw [R.surjective.range_comp, hfr, ← hb]
    exact Subset.antisymm (fun y hy => ⟨hC.union_eq.subset (.inr hy.2), hy.1⟩) fun y hy =>
      ⟨hy.2, hsC (hb.subset hy)⟩
  have hun : (q ⁻¹' (D (.inl j₀) '' ball 0 1))ᶜ ∪ range (C ∘ R) = (interior (W j₀))ᶜ := by
    rw [h.interior_eq, ← hC.inter_eq, sdiff_self_inter, compl_sdiff, R.surjective.range_comp,
      union_comm]
    ext y
    refine or_congr_right' fun hy => not_congr ⟨fun h1 => ?_, fun h1 => ?_⟩
    · exact (hC.union_eq.symm.subset (image_mono ball_subset_closedBall h1)).resolve_right hy
    · by_contra h2
      exact hy (hsC (hb.subset ⟨hC.union_eq.subset (.inl h1), h2⟩))
  obtain ⟨f', hf', hfr'⟩ := hf.absorb (((hD _).isOpenMap _ isOpen_ball).preimage hq).isClosed_compl
    (hC.isClosedEmbedding.comp R.isClosedEmbedding) (by simp only [hR0, hC.range_one, hfr]) hint hun
  exact ⟨t, f', ht, hf', hfr'.trans (by simp only [hR1, hC.range_zero])⟩

/-- **Seifert fibred manifolds.**  A Seifert fibred closed oriented 3-manifold whose maps to the
circle have logarithms is made of the pieces of a closed tree.  The tree is reduced, except perhaps
if the base is a projective plane with at most one exceptional fibre: then a solid torus is glued to
a node with two solid tori. -/
theorem exists_realises_of_seifertFibration (o : Manifold.Orientation (𝓡 3) Y)
    (hlog : ∀ Θ : C(Y, Circle), ∃ f : C(Y, ℝ), ∀ x, Circle.exp (f x) = Θ x)
    (S : SeifertFibration Y) :
    ∃ c : ClosedCode, c.Realises Y ∧ (c.IsReduced ∨ ∃ A B G : Gluing, A.1 0 0 = 2 ∧ B.1 0 0 = 2 ∧
      |G.1 0 0| ≤ 1 ∧ c = ⟨.node A .solid B .solid, G, .solid⟩) := by
  let W : Empty → Set Y := fun j => j.elim
  have hE : HasEnds (univ : Set Y) (fun (j : Empty) (_ : (Circle × Circle) × ℝ) => j.elim) W := by
    constructor <;> simp
  obtain ⟨q, ι, _, D, s, m, hq, hD, hDd, hloc, h2, hm, hl, hsol, -⟩ := exists_baseMap o hlog hE
    (S.map ((Homeomorph.Set.univ Y).symm.trans (Homeomorph.setCongr (by simp))))
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h2
  obtain ⟨i₁, hi₁⟩ : ∃ i, s i = .solid := by
    by_contra! h
    have : Nontrivial ι := Finite.one_lt_card_iff_nontrivial.1
      (show 2 ≤ Nat.card ι by simpa using h2)
    obtain ⟨i, i', hi⟩ := exists_pair_ne ι
    exact hi ((hsol i' (h i')).1 i (h i))
  obtain ⟨e, he⟩ := exists_equiv_fin hn (.inr i₁)
  have hleg : ∀ i, IsLeg q (D i) m (Sum.elim Empty.elim s i) := by
    rintro (j | i)
    exacts [j.elim, hl i]
  obtain ⟨t, f, ht, hf, hfr, h0, h1⟩ := exists_realisesOn_compl o hq (fun i => hD (e i))
    (fun i j hij => hDd (e.injective.ne hij))
    (fun x hx => hloc x fun i => by simpa using hx (e.symm i)) (m := m)
    (fun hn0 => hm (by omega)) fun i _ => hleg (e i)
  rw [he] at hf hfr
  obtain ⟨φ, hφ, hφf⟩ := hf
  obtain rfl : (fun x => (φ x : Y)) = f := funext hφf
  have hK : IsClosed (q ⁻¹' (D (.inr i₁) '' ball 0 1))ᶜ :=
    (((hD _).isOpenMap _ isOpen_ball).preimage hq).isClosed_compl
  have hL : IsClosed (q ⁻¹' (D (.inr i₁) '' closedBall 0 1)) :=
    ((isCompact_closedBall 0 1).image (hD _).continuous).isClosed.preimage hq
  have hKL : (q ⁻¹' (D (.inr i₁) '' ball 0 1))ᶜ ∪ q ⁻¹' (D (.inr i₁) '' closedBall 0 1) = univ :=
    eq_univ_of_forall fun y => or_iff_not_imp_left.2 fun h =>
      image_mono ball_subset_closedBall (not_not.1 h)
  have hKi : (q ⁻¹' (D (.inr i₁) '' ball 0 1))ᶜ ∩ q ⁻¹' (D (.inr i₁) '' closedBall 0 1) =
      q ⁻¹' (D (.inr i₁) '' sphere 0 1) := by
    rw [← closedBall_sdiff_ball, image_sdiff (hD _).injective, inter_comm]
    rfl
  by_cases hn0 : n = 0
  · obtain ⟨f₀, ⟨g, hg, hgf⟩, hfr₀, -⟩ := (hl i₁).exists_realisesOn
    obtain rfl : (fun x => (g x : Y)) = f₀ := funext hgf
    obtain ⟨G, t', ht', hG⟩ := ClosedCode.exists_realises_of_union hK hL hKL hφ hg
      (hfr.trans hKi.symm) (hfr₀.trans hKi.symm)
    obtain rfl : t' = .solid := by
      rw [hi₁] at ht'
      exact ht'.elim id id
    refine ⟨_, hG, ?_⟩
    by_cases hts : t = .solid
    · exact .inl (.inl ⟨hts, rfl⟩)
    by_cases hG2 : 2 ≤ |G.1 0 0|
    · exact .inl (.inr ⟨hts, ht, fun _ => hG2, trivial⟩)
    obtain rfl := h0 hn0
    generalize e 1 = a at hts ⊢
    rcases a with i | i
    · exact i.elim
    · obtain ⟨-, A, B, hA, hB, hAB⟩ := hsol i hts
      exact .inr ⟨A, B, G, hA, hB, by omega, congrArg (fun t => (⟨t, G, .solid⟩ : ClosedCode)) hAB⟩
  · obtain ⟨hts, β, hβ, hβi, hβq⟩ := h1 hn0
    have hβr : range β = D (.inr i₁) '' sphere 0 1 := by
      refine Subset.antisymm ?_ fun a ha => ?_
      · rintro _ ⟨u, rfl⟩
        rw [← hβq u 1]
        exact hfr.subset (mem_range_self (u, (1 : Circle)))
      · obtain ⟨A, hA, Φ, Ψ, hΦ⟩ := hloc a fun i hi => by
          by_cases h : i = .inr i₁
          · subst h
            exact disjoint_left.1 ((disjoint_image_iff (hD _).injective).2 sphere_disjoint_ball)
              ha hi
          · exact disjoint_left.1 (hDd h) (image_mono ball_subset_closedBall hi)
              (image_mono sphere_subset_closedBall ha)
        have h3 : q (Ψ (a, 1)) = a := hΦ.proj_param a (mem_of_mem_nhds hA) 1
        obtain ⟨x, hx⟩ := hfr.symm.subset (by rwa [mem_preimage, h3] : Ψ (a, 1) ∈ q ⁻¹' _)
        exact ⟨x.1, (hβq x.1 x.2).symm.trans ((congrArg q hx).trans h3)⟩
    obtain ⟨G, s', g, hG, hs', hg, hgφ⟩ := (hl i₁).exists_gluing (hm (by omega)) hφ.isEmbedding_val
      hfr hβ hβi hβr hβq
    exact ⟨⟨t, G, s'⟩, ⟨_, _, φ, g, hK, hL, hφ, hg, hKL, hKi.trans hfr.symm, hgφ⟩,
      .inl (.inr ⟨hts, ht, hG, hs'⟩)⟩

end FurtherProofs.GraphManifold
