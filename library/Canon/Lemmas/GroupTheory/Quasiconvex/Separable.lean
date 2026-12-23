/-
Groups all of whose quasiconvex subgroups are separable.
-/
import Canon.Lemmas.GroupTheory.Quasiconvex.DoubleCoset
import Canon.Lemmas.GroupTheory.Quasiconvex.Subgroups
import Canon.Lemmas.GroupTheory.SubgroupSeparable.Basic
import Canon.Lemmas.GroupTheory.WordHyperbolicCriteria

/-!
# Separable quasiconvex subgroups

For word-hyperbolic groups the property that all quasiconvex subgroups are separable is invariant
under isomorphism and passes to quasiconvex subgroups and to overgroups of finite index. It
implies residual finiteness and, by Minasyan, closedness of products of two quasiconvex
subgroups. By Haglund–Wise it is the form in which virtual specialness is carried through the
proof of Agol's theorem.

## Main definitions

* `Group.HasSeparableQuasiconvexSubgroups G`

## Main results

* `Group.HasSeparableQuasiconvexSubgroups.residuallyFinite`
* `Group.HasSeparableQuasiconvexSubgroups.subgroup`
* `Group.HasSeparableQuasiconvexSubgroups.of_finiteIndex`
* `Group.HasSeparableQuasiconvexSubgroups.exists_normal_forall_mul_ne`
-/

open SimpleGraph

/-- Every subgroup that is quasiconvex for some finite generating set is separable. -/
def Group.HasSeparableQuasiconvexSubgroups (G : Type*) [Group G] : Prop :=
  ∀ S : Set G, S.Finite → Subgroup.closure S = ⊤ → ∀ H : Subgroup G, H.IsQuasiconvex S →
    H.IsSeparable

namespace Subgroup

variable {G : Type*} [Group G] {S : Set G}

/-- A Cayley graph of a word-hyperbolic group has centred triangles. -/
theorem exists_isCentredHyperbolic_mulCayley (hG : Group.IsWordHyperbolic G) (hfin : S.Finite)
    (hS : closure S = ⊤) : ∃ k : ℝ, (mulCayley S).IsCentredHyperbolic k := by
  obtain ⟨δ, hδ⟩ := hG.exists_isSlimHyperbolic hfin hS
  exact ⟨_, MetricGraph.isCentredHyperbolic_of_isSlimHyperbolic (connected_mulCayley hS)
    (le_max_right δ 0) ⟨hδ.1, fun x y z α β γ a b c hα hβ hγ s hs => by
      obtain ⟨q, hq, hd⟩ := hδ.2 x y z α β γ a b c hα hβ hγ s hs
      exact ⟨q, hq, hd.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩⟩⟩

/-- The trivial subgroup is quasiconvex. -/
theorem isQuasiconvex_bot (hS : closure S = ⊤) {k : ℝ}
    (hk : (mulCayley S).IsCentredHyperbolic k) : (⊥ : Subgroup G).IsQuasiconvex S := by
  refine isQuasiconvex_of_walk_bound hk 0 fun a ha b hb => ?_
  rw [mem_bot] at ha hb
  subst ha hb
  exact ⟨Walk.nil, by simp, fun v hv => ⟨1, one_mem _, by simp_all⟩⟩

/-- Quasiconvexity is transitive. -/
theorem IsQuasiconvex.map_subtype (hG : Group.IsWordHyperbolic G) (hfin : S.Finite)
    (hS : closure S = ⊤) {K : Subgroup G} (hK : K.IsQuasiconvex S) {T : Set K} (hT : T.Finite)
    (hTg : closure T = ⊤) {J : Subgroup K} (hJ : J.IsQuasiconvex T) :
    (J.map K.subtype).IsQuasiconvex S := by
  obtain ⟨k, hk⟩ := exists_isCentredHyperbolic_mulCayley hG hfin hS
  obtain ⟨T', hT', hTg', L, hL⟩ := hK.exists_comparison hS hfin
  have hK' := hK.isWordHyperbolic hG hS hfin
  obtain ⟨κ, hκ⟩ := hK.exists_walk_bound hS
  obtain ⟨μ, hμ⟩ := (hJ.of_generators hK' hT hTg hT' hTg').exists_near_image hK' hT' hTg'
    (connected_mulCayley hS) Subtype.val (L := L) (C := 0) (D := κ) (fun a b => (hL a b).1)
    (fun a b => (hL a b).2) fun a b p hp v hv => by
      obtain ⟨x, hx, h⟩ := hκ a a.2 b b.2 p hp v hv
      exact ⟨⟨x, hx⟩, h⟩
  refine isQuasiconvex_of_walk_bound hk μ ?_
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨p, hp⟩ := (connected_mulCayley hS).exists_walk_length_eq_dist (a : G) b
  refine ⟨p, hp, fun v hv => ?_⟩
  obtain ⟨h, hh, hd⟩ := hμ a ha b hb p hp v hv
  exact ⟨h, mem_map_of_mem K.subtype hh, hd⟩

/-- Isomorphisms carry quasiconvex subgroups to quasiconvex subgroups. -/
theorem IsQuasiconvex.map_equiv {G' : Type*} [Group G'] (e : G ≃* G')
    (hG : Group.IsWordHyperbolic G) (hfin : S.Finite) (hS : closure S = ⊤) {H : Subgroup G}
    (hH : H.IsQuasiconvex S) : (H.map (e : G →* G')).IsQuasiconvex (e '' S) := by
  have hS' : closure (e '' S) = ⊤ := by
    have h := MonoidHom.map_closure (e : G →* G') S
    rw [hS, map_top_of_surjective (e : G →* G') e.surjective] at h
    exact h.symm
  let φ : mulCayley S ≃g mulCayley (e '' S) :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {a b} => by
        change (mulCayley (e '' S)).Adj (e a) (e b) ↔ _
        simp only [mulCayley_adj, ne_eq, e.injective.eq_iff, ← map_inv,
          ← map_mul, e.injective.mem_set_image] }
  obtain ⟨k, hk⟩ := exists_isCentredHyperbolic_mulCayley hG hfin hS
  obtain ⟨κ, hκ⟩ := hH.exists_walk_bound hS
  refine isQuasiconvex_of_walk_bound (hk.of_iso φ) κ ?_
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨p, hp⟩ := hk.1.exists_walk_length_eq_dist a b
  refine ⟨(p.map φ.toHom : (mulCayley (e '' S)).Walk (φ a) (φ b)),
    (Walk.length_map φ.toHom p).trans (hp.trans (Iso.dist_apply φ hk.1 a b).symm), ?_⟩
  intro v hv
  have hv' : v ∈ p.support.map φ.toHom := Walk.support_map φ.toHom p ▸ hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv'
  obtain ⟨x, hx, hd⟩ := hκ a ha b hb p hp u hu
  exact ⟨e x, mem_map_of_mem (e : G →* G') hx, le_of_eq_of_le (Iso.dist_apply φ hk.1 u x) hd⟩

end Subgroup

namespace Group.HasSeparableQuasiconvexSubgroups

variable {G : Type*} [Group G]

/-- One finite generating set suffices. -/
theorem of_generatingSet (hG : Group.IsWordHyperbolic G) {S : Set G} (hfin : S.Finite)
    (hS : Subgroup.closure S = ⊤) (h : ∀ H : Subgroup G, H.IsQuasiconvex S → H.IsSeparable) :
    HasSeparableQuasiconvexSubgroups G :=
  fun _ hT hTg H hH => h H (hH.of_generators hG hT hTg hfin hS)

/-- A word-hyperbolic group with separable quasiconvex subgroups is residually finite. -/
theorem residuallyFinite (h : HasSeparableQuasiconvexSubgroups G)
    (hG : Group.IsWordHyperbolic G) : Group.ResiduallyFinite G := by
  have hG' := hG
  obtain ⟨S, hfin, hS, -⟩ := hG'
  obtain ⟨k, hk⟩ := Subgroup.exists_isCentredHyperbolic_mulCayley hG hfin hS
  refine Group.residuallyFinite_iff_exists_finiteIndex.2 fun g hg => ?_
  obtain ⟨K, hK, -, hgK⟩ :=
    h S hfin hS ⊥ (Subgroup.isQuasiconvex_bot hS hk) g (fun hb => hg (Subgroup.mem_bot.1 hb))
  exact ⟨K, hK, hgK⟩

/-- The property is invariant under isomorphism. -/
theorem of_mulEquiv {G' : Type*} [Group G'] (h : HasSeparableQuasiconvexSubgroups G)
    (hG : Group.IsWordHyperbolic G) (e : G ≃* G') : HasSeparableQuasiconvexSubgroups G' := by
  intro S hfin hS H hH
  have hS' : Subgroup.closure (e.symm '' S) = ⊤ := by
    have h' := MonoidHom.map_closure (e.symm : G' →* G) S
    rw [hS, Subgroup.map_top_of_surjective (e.symm : G' →* G) e.symm.surjective] at h'
    exact h'.symm
  have hsep := h _ (hfin.image _) hS' _
    (hH.map_equiv e.symm (Group.IsWordHyperbolic.of_mulEquiv e hG) hfin hS)
  rw [Subgroup.map_equiv_eq_comap_symm, MulEquiv.symm_symm] at hsep
  have h2 := hsep.map_equiv e
  rwa [Subgroup.map_comap_eq_self_of_surjective e.surjective] at h2

/-- The property passes to quasiconvex subgroups. -/
theorem subgroup (h : HasSeparableQuasiconvexSubgroups G) (hG : Group.IsWordHyperbolic G)
    {S : Set G} (hfin : S.Finite) (hS : Subgroup.closure S = ⊤) {K : Subgroup G}
    (hK : K.IsQuasiconvex S) : HasSeparableQuasiconvexSubgroups K := by
  intro T hT hTg J hJ
  have := (h S hfin hS _ (Subgroup.IsQuasiconvex.map_subtype hG hfin hS hK hT hTg hJ)).comap
    K.subtype
  rwa [Subgroup.comap_map_eq_self_of_injective K.subtype_injective] at this

/-- The property passes to overgroups of finite index. -/
theorem of_finiteIndex {L : Subgroup G} [L.FiniteIndex] (h : HasSeparableQuasiconvexSubgroups L)
    (hG : Group.IsWordHyperbolic G) : HasSeparableQuasiconvexSubgroups G := by
  intro S hfin hS H hH
  obtain ⟨k, hk⟩ := Subgroup.exists_isCentredHyperbolic_mulCayley hG hfin hS
  have hL : L.IsQuasiconvex S := by
    refine Subgroup.IsQuasiconvex.of_relIndex_ne_zero hS hk
      (H := ⊤) (Subgroup.isQuasiconvex_of_walk_bound hk 0 fun a _ b _ =>
        (hk.1.exists_walk_length_eq_dist a b).imp fun p hp => ⟨hp, fun v _ => ⟨v, trivial, by simp⟩⟩)
      le_top ?_
    rw [Subgroup.relIndex_top_right]
    exact Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨T, hT, hTg, -⟩ := hL.exists_comparison hS hfin
  have hsep := h T hT hTg _
    ((hH.inf hS hfin hk hL).subgroupOf hG hS hfin hL inf_le_right hT hTg)
  rw [Subgroup.inf_subgroupOf_right] at hsep
  exact hsep.of_subgroupOf_finiteIndex

/-- Products of two quasiconvex subgroups are closed in the profinite topology. -/
theorem exists_normal_forall_mul_ne (h : HasSeparableQuasiconvexSubgroups G)
    (hG : Group.IsWordHyperbolic G) {S : Set G} (hfin : S.Finite)
    (hS : Subgroup.closure S = ⊤) {H K : Subgroup G} (hH : H.IsQuasiconvex S)
    (hK : K.IsQuasiconvex S) (x : G) (hx : ∀ a ∈ H, ∀ b ∈ K, a * b ≠ x) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ a ∈ H, ∀ b ∈ K, ∀ n ∈ N, a * b * n ≠ x :=
  hH.exists_normal_forall_mul_ne hG hS hfin (h S hfin hS) hK x hx

end Group.HasSeparableQuasiconvexSubgroups
