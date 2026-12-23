/-
Moving one family of spheres onto another.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Complement
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Defs

/-!
# Chains of exchanges

If a group of diffeomorphisms holds the isotopies, the permutations and the single exchanges of
a family of spheres, then it carries the family onto its image under any diffeomorphism.  The
spheres are placed one after the other, each in the complement of those already placed.

## Main results

* `HandleCalculus.Calculus.exists_mem_image_core_eq`
* `HandleCalculus.Calculus.exists_mem_forall_image_core_eq`
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {N : Type} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] {k : ℕ}
  {c : Fin k → S2 × ℝ → N}

omit [IsManifold (𝓡 3) ∞ N] in
/-- Different spheres of a family are disjoint. -/
theorem IsSphereFamily.disjoint_core (hc : IsSphereFamily c) {l l' : Fin k} (h : l ≠ l') :
    Disjoint (core (c l)) (core (c l')) :=
  (hc.disjoint h).mono (range_comp_subset_range _ (c l)) (range_comp_subset_range _ (c l'))

omit [IsManifold (𝓡 3) ∞ N] in
/-- A part of a family is closed. -/
theorem IsSphereFamily.isClosed_iUnion_core [T2Space N] (hc : IsSphereFamily c)
    (S : Set (Fin k)) : IsClosed (⋃ l ∈ S, core (c l)) :=
  S.toFinite.isClosed_biUnion fun l _ => (hc.isSphereChart l).isCompact_core.isClosed

omit [IsManifold (𝓡 3) ∞ N] in
/-- A part of a family does not separate. -/
theorem IsSphereFamily.isPreconnected_compl_iUnion_core (hc : IsSphereFamily c)
    (S : Set (Fin k)) : IsPreconnected (⋃ l ∈ S, core (c l))ᶜ := by
  refine hc.isPreconnected_compl.subset_closure (compl_subset_compl.2 fun x hx => ?_) fun x _ => ?_
  · obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion.2 ⟨l, hl⟩
  by_cases hx : x ∈ ⋃ l, core (c l)
  · obtain ⟨l, v, rfl⟩ := mem_iUnion.1 hx
    refine mem_closure_of_tendsto (f := fun t : ℝ => c l (v, t)) (b := 𝓝[≠] 0)
      ((((hc.isSphereChart l).isOpenEmbedding.continuous.comp
        (continuous_const.prodMk continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht h
    obtain ⟨l', hl'⟩ := mem_iUnion.1 h
    by_cases hll : l = l'
    · subst hll
      exact notMem_core (hc.isSphereChart l).injective ht hl'
    · exact disjoint_left.1 (hc.disjoint hll) (mem_range_self _)
        (range_comp_subset_range _ (c l') hl')
  · exact subset_closure hx

variable [T2Space N] [CompactSpace N] {o : Canon.ManifoldOrientation (𝓡 3) N}
  {G : Set (N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)}

/-- **One sphere more.**  With the spheres in `S` in place, the sphere `i` is carried to any
sphere which is off them and separates nothing together with them. -/
theorem exists_mem_image_core_eq (hG : IsMoveGroup o G) (hc : IsSphereFamily c)
    (hswap : ∀ i j : Fin k, ∃ g ∈ G, ∀ l, g '' core (c l) = core (c (Equiv.swap i j l)))
    (hexch : ∀ (i : Fin k) (cX : S2 × ℝ → N), IsSphereChart cX →
      (∀ l, Disjoint (core cX) (core (c l))) →
      IsPreconnected (core cX ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin k)), core (c l))ᶜ →
      ∃ g ∈ G, g '' core (c i) = core cX ∧ ∀ l, l ≠ i → g '' core (c l) = core (c l))
    {S : Set (Fin k)} {i : Fin k} (hi : i ∉ S) {cZ : S2 × ℝ → N} (hZ : IsSphereChart cZ)
    (hZS : ∀ l ∈ S, Disjoint (core cZ) (core (c l)))
    (hZc : IsPreconnected ((⋃ l ∈ S, core (c l)) ∪ core cZ)ᶜ) :
    ∃ g ∈ G, (∀ l ∈ S, g '' core (c l) = core (c l)) ∧ g '' core (c i) = core cZ := by
  induction hn : Sᶜ.ncard using Nat.strong_induction_on generalizing S i cZ with
  | _ n ih =>
    subst hn
    set K := ⋃ l ∈ S, core (c l)
    have hKd : ∀ {A : Set N}, (∀ l ∈ S, Disjoint A (core (c l))) → Disjoint A K := fun h =>
      disjoint_iUnion₂_right.2 h
    have hKl : ∀ {A : Set N}, Disjoint A K → ∀ l ∈ S, Disjoint A (core (c l)) := fun h =>
      disjoint_iUnion₂_right.1 h
    have htrans : ∀ (g g' : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (A : Set N),
        g.trans g' '' A = g' '' (g '' A) := fun g g' A => by
      rw [image_image]
      rfl
    have hgK : ∀ g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ l ∈ S, g '' core (c l) = core (c l)) → g '' K = K :=
      fun g hg => by
        rw [image_iUnion₂]
        exact iUnion₂_congr hg
    have hinv : ∀ g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ l ∈ S, g '' core (c l) = core (c l)) →
        ∀ l ∈ S, g.symm '' core (c l) = core (c l) := fun g hg l hl => by
      conv_lhs => rw [← hg l hl]
      exact symm_image_image_diffeomorph g _
    have hfix : ∀ h : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ x ∈ K, h x = x) →
        ∀ l ∈ S, h '' core (c l) = core (c l) := fun h hh l hl =>
      (image_congr fun x hx => hh x (mem_biUnion hl hx)).trans (image_id' _)
    have hiK : Disjoint (core (c i)) K :=
      hKd fun l hl => hc.disjoint_core fun h : i = l => hi (h ▸ hl)
    have hiKc : IsPreconnected (K ∪ core (c i))ᶜ := by
      have h := hc.isPreconnected_compl_iUnion_core (insert i S)
      rwa [biUnion_insert, union_comm] at h
    let P : Set N → Prop := fun Z =>
      ∃ g ∈ G, (∀ l ∈ S, g '' core (c l) = core (c l)) ∧ g '' core (c i) = Z
    have htransfer : ∀ (g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N), g ∈ G → (∀ l ∈ S, g '' core (c l) = core (c l)) →
        ∀ Z, P (g.symm '' Z) → P Z := by
      rintro g hgG hg Z ⟨g', hg'G, hg', hg'i⟩
      refine ⟨g'.trans g, hG.trans g' hg'G g hgG,
        fun l hl => by rw [htrans, hg' l hl, hg l hl], ?_⟩
      rw [htrans, hg'i]
      simp [image_image]
    -- the spheres off the sphere `i`
    have key : ∀ cX : S2 × ℝ → N, IsSphereChart cX → Disjoint (core cX) K →
        Disjoint (core cX) (core (c i)) → IsPreconnected (K ∪ core cX)ᶜ → P (core cX) := by
      intro cX hX hXK hXi hXc
      by_cases hlast : ∃ i', i' ∉ insert i S
      · obtain ⟨i', hi'⟩ := hlast
        obtain ⟨hii, hi'S⟩ : i' ≠ i ∧ i' ∉ S :=
          ⟨fun h => hi' (.inl h), fun h => hi' (.inr h)⟩
        have joint : ∀ cY : S2 × ℝ → N, IsSphereChart cY → Disjoint (core cY) K →
            Disjoint (core cY) (core (c i)) → IsPreconnected (K ∪ core (c i) ∪ core cY)ᶜ →
            P (core cY) := by
          intro cY hY hYK hYi hYc
          have hlt : (insert i S)ᶜ.ncard < Sᶜ.ncard :=
            ncard_lt_ncard (compl_lt_compl_iff_lt.2 (ssubset_insert hi))
          obtain ⟨g, hgG, hg, hgi⟩ := ih _ hlt hi' hY
            (forall_mem_insert.2 ⟨hYi, hKl hYK⟩)
            (by rwa [biUnion_insert, union_comm (core (c i))]) rfl
          obtain ⟨s, hsG, hs⟩ := hswap i i'
          refine ⟨s.trans g, hG.trans s hsG g hgG, fun l hl => ?_, ?_⟩
          · rw [htrans, hs, Equiv.swap_apply_of_ne_of_ne (fun h : l = i => hi (h ▸ hl))
              (fun h : l = i' => hi'S (h ▸ hl)), hg l (.inr hl)]
          · rw [htrans, hs, Equiv.swap_apply_left, hgi]
        set K' := K ∪ core (c i)
        have hK' : IsClosed K' :=
          (hc.isClosed_iUnion_core S).union (hc.isSphereChart i).isCompact_core.isClosed
        have hseed : IsPreconnected (K' ∪ core (c i'))ᶜ := by
          have h := hc.isPreconnected_compl_iUnion_core (insert i' (insert i S))
          rwa [biUnion_insert, biUnion_insert, union_comm, union_comm (core (c i))] at h
        have hi'K' : Disjoint (core (c i')) K' := disjoint_union_right.2
          ⟨hKd fun l hl => hc.disjoint_core fun h : i' = l => hi'S (h ▸ hl), hc.disjoint_core hii⟩
        obtain ⟨h, cY, hh, hhfix, hY, hYK', hY𝒪, hYX⟩ :=
          exists_replacement_compl (𝒪 := {A : Set N | IsPreconnected (K' ∪ A)ᶜ}) o hK' hiKc
            (fun _ _ _ _ _ _ _ _ h => h) (fun _ _ _ h => h) (hc.isSphereChart i') hi'K' hseed hX
            (disjoint_union_right.2 ⟨hXK, hXi⟩)
        obtain ⟨hYK, hYi⟩ := disjoint_union_right.1 hYK'
        have hhS : ∀ l ∈ S, h '' core (c l) = core (c l) :=
          hfix h fun x hx => hhfix x (.inl hx)
        have hhi : h '' core (c i) = core (c i) :=
          (image_congr fun x hx => hhfix x (.inr hx)).trans (image_id' _)
        refine htransfer h.symm (hG.symm h (hG.of_isotopic h hh)) (hinv h hhS) _ ?_
        show P (h '' core cX)
        rw [← core_comp]
        rw [← core_comp] at hYX
        have hX' := hX.comp_diffeomorph h
        have hX'K : Disjoint (core (h ∘ cX)) K := by
          rw [core_comp, ← hgK h hhS]
          exact disjoint_image_of_injective h.injective hXK
        have hX'i : Disjoint (core (h ∘ cX)) (core (c i)) := by
          rw [core_comp, ← hhi]
          exact disjoint_image_of_injective h.injective hXi
        have hX'c : IsPreconnected (K ∪ core (h ∘ cX))ᶜ := by
          rw [core_comp, ← hgK h hhS, ← image_union]
          exact isPreconnected_compl_image h hXc
        by_cases hjoint : IsPreconnected (K' ∪ core (h ∘ cX))ᶜ
        · exact joint _ hX' hX'K hX'i hjoint
        have hpair := isPreconnected_compl_of_separated (hc.isClosed_iUnion_core S)
          (hc.isSphereChart i) hX' hY hiK hX'K hYK hX'i hYi hYX hiKc hX'c hjoint hY𝒪
        obtain ⟨g, hgG, hg, hgi⟩ := joint _ hY hYK hYi hY𝒪
        refine htransfer g hgG hg _ ?_
        rw [← core_comp]
        have hgs := hinv g hg
        have hgY : g.symm '' core cY = core (c i) := by
          rw [← hgi, symm_image_image_diffeomorph]
        refine joint _ (hX'.comp_diffeomorph g.symm) ?_ ?_ ?_
        · rw [core_comp, ← hgK g.symm hgs]
          exact disjoint_image_of_injective g.symm.injective hX'K
        · rw [core_comp, ← hgY]
          exact disjoint_image_of_injective g.symm.injective hYX.symm
        · show IsPreconnected (K ∪ core (c i) ∪ core (g.symm ∘ (h ∘ cX)))ᶜ
          rw [core_comp, ← hgK g.symm hgs, ← hgY, ← image_union, ← image_union]
          exact isPreconnected_compl_image g.symm hpair
      · push Not at hlast
        have hS : S = {i}ᶜ := Subset.antisymm (fun l hl (h : l = i) => hi (h ▸ hl))
          fun l hl => (hlast l).resolve_left hl
        obtain ⟨g, hgG, hgi, hg⟩ := hexch i cX hX
          (fun l => (hlast l).elim (fun h => h ▸ hXi) (hKl hXK l))
          (by rw [← hS, union_comm]; exact hXc)
        exact ⟨g, hgG, fun l hl => hg l fun h => hi (h ▸ hl), hgi⟩
    have hclosed : ∀ a b : S2 × ℝ → N, IsSphereChart a → IsSphereChart b →
        Disjoint (core a) K → Disjoint (core b) K → core a ∈ {A | P A} →
        Disjoint (core a) (core b) → IsPreconnected (K ∪ core b)ᶜ → core b ∈ {A | P A} := by
      rintro a b - hb - hbK ⟨g, hgG, hg, hgi⟩ hab hbc
      refine htransfer g hgG hg _ ?_
      rw [← core_comp]
      have hgs := hinv g hg
      refine key _ (hb.comp_diffeomorph g.symm) ?_ ?_ ?_
      · rw [core_comp, ← hgK g.symm hgs]
        exact disjoint_image_of_injective g.symm.injective hbK
      · rw [core_comp, ← symm_image_image_diffeomorph g (core (c i)), hgi]
        exact disjoint_image_of_injective g.symm.injective hab.symm
      · rw [core_comp, ← hgK g.symm hgs, ← image_union]
        exact isPreconnected_compl_image g.symm hbc
    obtain ⟨h, cY, hh, hhfix, hY, hYK, hY𝒪, hYX⟩ :=
      exists_replacement_compl (𝒪 := {A | P A}) o (hc.isClosed_iUnion_core S)
        (hc.isPreconnected_compl_iUnion_core S) hclosed
        (fun a _ _ ⟨g, _, hg, hgi⟩ => by
          show IsPreconnected (K ∪ core a)ᶜ
          rw [← hgK g hg, ← hgi, ← image_union]
          exact isPreconnected_compl_image g hiKc)
        (hc.isSphereChart i) hiK
        ⟨Diffeomorph.refl (𝓡 3) N ∞, hG.of_isotopic _ Canon.IsIsotopicToIdIn.id,
          fun l _ => image_id _, image_id _⟩
        hZ (hKd hZS)
    have hhS := hfix h hhfix
    rw [← core_comp] at hYX
    refine htransfer h.symm (hG.symm h (hG.of_isotopic h hh)) (hinv h hhS) _ ?_
    show P (h '' core cZ)
    rw [← core_comp]
    refine hclosed cY _ hY (hZ.comp_diffeomorph h) hYK ?_ hY𝒪 hYX ?_
    · rw [core_comp, ← hgK h hhS]
      exact disjoint_image_of_injective h.injective (hKd hZS)
    · rw [core_comp, ← hgK h hhS, ← image_union]
      exact isPreconnected_compl_image h hZc

/-- **Chains of exchanges.**  A move group with the permutations and the single exchanges of a
family carries it onto its image under any diffeomorphism. -/
theorem exists_mem_forall_image_core_eq (hG : IsMoveGroup o G) (hc : IsSphereFamily c)
    (hswap : ∀ i j : Fin k, ∃ g ∈ G, ∀ l, g '' core (c l) = core (c (Equiv.swap i j l)))
    (hexch : ∀ (i : Fin k) (cX : S2 × ℝ → N), IsSphereChart cX →
      (∀ l, Disjoint (core cX) (core (c l))) →
      IsPreconnected (core cX ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin k)), core (c l))ᶜ →
      ∃ g ∈ G, g '' core (c i) = core cX ∧ ∀ l, l ≠ i → g '' core (c l) = core (c l))
    (φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : ∃ g ∈ G, ∀ l, g '' core (c l) = φ '' core (c l) := by
  suffices h : ∀ S : Set (Fin k), ∃ g ∈ G, ∀ l ∈ S, g '' core (c l) = φ '' core (c l) by
    obtain ⟨g, hgG, hg⟩ := h univ
    exact ⟨g, hgG, fun l => hg l (mem_univ l)⟩
  intro S
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty =>
    exact ⟨Diffeomorph.refl (𝓡 3) N ∞, hG.of_isotopic _ Canon.IsIsotopicToIdIn.id,
      fun l hl => hl.elim⟩
  | @insert i S hi _ ih =>
    obtain ⟨g, hgG, hg⟩ := ih
    let ψ := φ.trans g.symm
    have hψ : ∀ l ∈ S, ψ '' core (c l) = core (c l) := fun l hl => by
      rw [show ⇑ψ = g.symm ∘ φ from rfl, image_comp, ← hg l hl, symm_image_image_diffeomorph]
    obtain ⟨f, hfG, hf, hfi⟩ := exists_mem_image_core_eq hG hc hswap hexch hi
      ((hc.isSphereChart i).comp_diffeomorph ψ)
      (fun l hl => by
        rw [core_comp, ← hψ l hl]
        exact disjoint_image_of_injective ψ.injective
          (hc.disjoint_core fun h : i = l => hi (h ▸ hl)))
      (by
        rw [core_comp, ← iUnion₂_congr hψ, ← image_iUnion₂, ← image_union, union_comm,
          ← biUnion_insert i S fun l => core (c l)]
        exact isPreconnected_compl_image ψ (hc.isPreconnected_compl_iUnion_core _))
    refine ⟨f.trans g, hG.trans f hfG g hgG, forall_mem_insert.2 ⟨?_, fun l hl => ?_⟩⟩
    · rw [show ⇑(f.trans g) = g ∘ f from rfl, image_comp, hfi, core_comp,
        show ⇑ψ = g.symm ∘ φ from rfl, image_comp]
      simp [image_image]
    · rw [show ⇑(f.trans g) = g ∘ f from rfl, image_comp, hf l hl, hg l hl]

end HandleCalculus.Calculus

end
