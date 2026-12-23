/-
The alternating count of the simplices of a union of open simplices is a topological invariant.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.SupportSegment
import Canon.Lemmas.SimplicialComplex.EulerCharacteristicSpace
import Canon.Lemmas.Topology.SpineModels.Realisation

/-!
# The Euler characteristic of a stratum

A homeomorphism of the realisations of two complexes that carries the open simplices of a set `F` to
those of a set `G` shows that `F` and `G` have the same alternating count of simplices: their
closures have the same Euler characteristic, and what the closures add has smaller dimension.

## Main results

* `FurtherNotions.RTDefect.eulerCharacteristic_support`: a subcomplex has the alternating count of its
  simplices as Euler characteristic.
* `FurtherNotions.RTDefect.sum_eq_of_homeomorph`: the count of a union of open simplices is topological.
* `FurtherNotions.RTDefect.sum_eq_of_homeomorph_prod`: a contractible factor does not change it.
-/

noncomputable section

open Finset Topology AlgebraicTopology

universe u v

namespace FurtherNotions.RTDefect

open DefectTQFT StratifiedComplex

variable {n m c d : ℕ} {L : Fin (n + 1) → Type u} {L' : Fin (m + 1) → Type v}

/-- The points of a subcomplex form a space whose Euler characteristic is the alternating count of
its simplices. -/
theorem eulerCharacteristic_support (P : StratifiedComplex L c) {F : Finset (Finset ℕ)}
    (hF : ∀ s ∈ F, s ∈ P.faces) (hd : ∀ s ∈ F, ∀ t ⊆ s, t.Nonempty → t ∈ F) :
    eulerCharacteristic {x : P.Space // P.support x.1 ∈ F} = ∑ s ∈ F, (-1 : ℤ) ^ (s.card + 1) := by
  classical
  let K : PreAbstractSimplicialComplex P.vertexFinset :=
    { faces := {a | a.map (Function.Embedding.subtype _) ∈ F}
      isRelLowerSet_faces := fun a ha => ⟨by
        have := nonempty_of_mem_faces (hF _ ha)
        simpa using this, fun b hb hne => hd _ ha _ (map_subset_map.2 hb) (hne.map)⟩ }
  have hsup : ∀ w : ℕ → ℝ, (univ.filter fun i : P.vertexFinset => w i ≠ 0).map
      (Function.Embedding.subtype _) = P.support w := fun w => by
    ext v
    simp [support, and_comm]
  have hval : ∀ y : P.vertexFinset → ℝ, ∀ i : P.vertexFinset,
      (fun v : ℕ => if h : v ∈ P.vertexFinset then y ⟨v, h⟩ else 0) i = y i := fun y i => by simp
  have hmem : ∀ y ∈ (SpineModels.realise K).space,
      P.support (fun v => if h : v ∈ P.vertexFinset then y ⟨v, h⟩ else 0) ∈ F := fun y hy => by
    have h := (SpineModels.mem_space_realise_iff.1 hy).2.2
    change Finset.map _ _ ∈ F at h
    rw [← hsup]
    simpa only [hval] using h
  let e : {x : P.Space // P.support x.1 ∈ F} ≃ₜ (SpineModels.realise K).space :=
    { toFun := fun x => ⟨fun i => x.1.1 i, SpineModels.mem_space_realise_iff.2
        ⟨fun i => x.1.2.1 i, (sum_coe_sort P.vertexFinset x.1.1).trans x.1.2.2.2.2, by
          change Finset.map _ _ ∈ F
          rw [hsup]
          exact x.2⟩⟩
      invFun := fun y => ⟨⟨fun v => if h : v ∈ P.vertexFinset then y.1 ⟨v, h⟩ else 0,
        fun v => by
          dsimp only
          split_ifs with h
          exacts [(SpineModels.mem_space_realise_iff.1 y.2).1 _, le_rfl],
        fun v hv => dif_neg hv, hF _ (hmem _ y.2), by
          rw [← sum_coe_sort]
          simp only [hval]
          exact (SpineModels.mem_space_realise_iff.1 y.2).2.1⟩, hmem _ y.2⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (funext fun v => by
        by_cases h : v ∈ P.vertexFinset
        · simp [h]
        · simp [h, x.1.2.2.1 v h]))
      right_inv := fun y => Subtype.ext (funext fun i => by simp)
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        exact (continuous_apply i.1).comp (continuous_subtype_val.comp continuous_subtype_val)
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun v => ?_) _) _
        by_cases h : v ∈ P.vertexFinset
        · simp only [h, dite_true]
          exact (continuous_apply _).comp continuous_subtype_val
        · simp only [h, dite_false]
          exact continuous_const }
  obtain ⟨-, -, h⟩ := (SpineModels.realise K).exists_isHomologyFinite_and_eulerCharacteristic_space
    (SpineModels.finite_faces_realise K)
  rw [eulerCharacteristic_eq_of_homeomorph e, h]
  have hmap : ∀ s ∈ F, (s.subtype (· ∈ P.vertexFinset)).map (Function.Embedding.subtype _) = s :=
    fun s hs => by
      rw [subtype_map, filter_true_of_mem fun v hv => subset_vertexFinset (hF s hs) hv]
  symm
  refine sum_bij (fun s _ => (s.subtype (· ∈ P.vertexFinset)).image SpineModels.corner)
    (fun s hs => ?_) (fun s hs t ht hst => ?_) (fun t ht => ?_) fun s hs => ?_
  · refine (Set.Finite.mem_toFinset _).2 (SpineModels.image_corner_mem_faces_iff.2 ?_)
    change Finset.map _ _ ∈ F
    rwa [hmap s hs]
  · rw [← hmap s hs, ← hmap t ht, image_injective SpineModels.corner_injective hst]
  · obtain ⟨a, ha, rfl⟩ := SpineModels.mem_faces_realise_iff.1 ((Set.Finite.mem_toFinset _).1 ht)
    exact ⟨_, ha, congrArg _ (map_injective (Function.Embedding.subtype _) (hmap _ ha))⟩
  · rw [card_image_of_injective _ SpineModels.corner_injective]
    conv_lhs => rw [← hmap s hs, card_map]

/-- The set `F` of simplices with all their faces. -/
def lowerFaces (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (F.biUnion powerset).filter (·.Nonempty)

/-- The lower faces are the nonempty subsets of members of the family. -/
theorem mem_lowerFaces {F : Finset (Finset ℕ)} {t : Finset ℕ} :
    t ∈ lowerFaces F ↔ t.Nonempty ∧ ∃ s ∈ F, t ⊆ s := by
  simp [lowerFaces, and_comm]

/-- The points of the open simplices of a set of simplices are dense in those of their faces. -/
theorem closure_setOf_support {P : StratifiedComplex L c} {F : Finset (Finset ℕ)}
    (hF : ∀ s ∈ F, s ∈ P.faces) :
    closure {x : P.Space | P.support x.1 ∈ F} = {x | P.support x.1 ∈ lowerFaces F} := by
  refine subset_antisymm (closure_minimal (fun x hx => mem_lowerFaces.2
    ⟨nonempty_of_mem_faces x.2.2.2.1, _, hx, subset_rfl⟩) ?_) fun x hx => ?_
  · have h : {x : P.Space | P.support x.1 ∈ lowerFaces F} =
        ⋃ s ∈ F, ⋂ v ∈ (s : Set ℕ)ᶜ, {x : P.Space | x.1 v = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_lowerFaces, Set.mem_iUnion, Set.mem_iInter, exists_prop]
      refine ⟨fun ⟨_, s, hs, hxs⟩ => ⟨s, hs, fun v hv => eq_zero_of_support_subset x hxs hv⟩,
        fun ⟨s, hs, h⟩ => ⟨nonempty_of_mem_faces x.2.2.2.1, s, hs, fun v hv => ?_⟩⟩
      by_contra hvs
      exact (mem_filter.1 hv).2 (h v hvs)
    rw [h]
    exact isClosed_biUnion_finset fun s _ => isClosed_biInter fun v _ =>
      isClosed_eq ((continuous_apply v).comp continuous_subtype_val) continuous_const
  · obtain ⟨-, s, hs, hxs⟩ := mem_lowerFaces.1 hx
    obtain ⟨w, hw⟩ := exists_support_eq (hF s hs)
    obtain ⟨γ, hγ, h0, -, h⟩ :=
      exists_segment_of_support_subset (K := P) (z := x) (w := w) (hw ▸ hxs)
    have h1 : γ 0 ∈ closure (γ '' {0}ᶜ) := hγ.range_subset_closure_image_dense
      (dense_compl_singleton 0) ⟨0, rfl⟩
    rw [← h0]
    refine closure_mono ?_ h1
    rintro _ ⟨τ, hτ, rfl⟩
    exact (congrArg (· ∈ F) ((h τ hτ).trans hw)).mpr hs

/-- The alternating count of the simplices of a union of open simplices is that of another one if
the union is homeomorphic to the product of the other with a contractible space. -/
theorem sum_eq_of_homeomorph_prod {Y : Type} [TopologicalSpace Y] [ContractibleSpace Y]
    {P : StratifiedComplex L c} {Q : StratifiedComplex L' d}
    (e : P.Space ≃ₜ Q.Space × Y) {F G : Finset (Finset ℕ)} (hF : ∀ s ∈ F, s ∈ P.faces)
    (hG : ∀ s ∈ G, s ∈ Q.faces) (h : ∀ x, Q.support (e x).1.1 ∈ G ↔ P.support x.1 ∈ F) :
    ∑ s ∈ F, (-1 : ℤ) ^ (s.card + 1) = ∑ s ∈ G, (-1 : ℤ) ^ (s.card + 1) := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ s ∈ F, s.card ≤ N := ⟨F.sup card, fun s hs => le_sup hs⟩
  induction N generalizing F G with
  | zero =>
    have hF0 : F = ∅ := eq_empty_of_forall_notMem fun s hs =>
      (nonempty_of_mem_faces (hF s hs)).ne_empty (card_eq_zero.1 (Nat.le_zero.1 (hN s hs)))
    have hG0 : G = ∅ := eq_empty_of_forall_notMem fun s hs => by
      obtain ⟨w, hw⟩ := exists_support_eq (hG s hs)
      obtain ⟨y⟩ := (inferInstance : PathConnectedSpace Y).nonempty
      have := (h (e.symm (w, y))).1 (by rw [e.apply_symm_apply, hw]; exact hs)
      simp [hF0] at this
    rw [hF0, hG0]
  | succ N ih =>
    have hc : ∀ x, Q.support (e x).1.1 ∈ lowerFaces G ↔ P.support x.1 ∈ lowerFaces F := fun x => by
      have h1 : e ⁻¹' (Prod.fst ⁻¹' {y | Q.support y.1 ∈ G}) = {x | P.support x.1 ∈ F} := Set.ext h
      have h2 := e.preimage_closure (Prod.fst ⁻¹' {y | Q.support y.1 ∈ G})
      rw [h1, closure_setOf_support hF, ← isOpenMap_fst.preimage_closure_eq_closure_preimage
        continuous_fst, closure_setOf_support hG] at h2
      exact Set.ext_iff.1 h2 x
    have hsub : ∀ {F : Finset (Finset ℕ)} {s}, (∀ t ∈ F, t.Nonempty) → s ∈ F → s ∈ lowerFaces F :=
      fun hne hs => mem_lowerFaces.2 ⟨hne _ hs, _, hs, subset_rfl⟩
    have hdown : ∀ {F : Finset (Finset ℕ)}, ∀ s ∈ lowerFaces F, ∀ t ⊆ s, t.Nonempty →
        t ∈ lowerFaces F := fun s hs t hts ht =>
      let ⟨_, u, hu, hsu⟩ := mem_lowerFaces.1 hs
      mem_lowerFaces.2 ⟨ht, u, hu, hts.trans hsu⟩
    have hF' : ∀ s ∈ lowerFaces F, s ∈ P.faces := fun s hs =>
      let ⟨hne, t, ht, hst⟩ := mem_lowerFaces.1 hs
      P.isSome_of_subset (hF t ht) hst hne
    have hG' : ∀ s ∈ lowerFaces G, s ∈ Q.faces := fun s hs =>
      let ⟨hne, t, ht, hst⟩ := mem_lowerFaces.1 hs
      Q.isSome_of_subset (hG t ht) hst hne
    have h1 : ∑ s ∈ lowerFaces F, (-1 : ℤ) ^ (s.card + 1) =
        ∑ s ∈ lowerFaces G, (-1 : ℤ) ^ (s.card + 1) := by
      rw [← eulerCharacteristic_support P hF' hdown, ← eulerCharacteristic_support Q hG' hdown]
      let g : {x : P.Space // P.support x.1 ∈ lowerFaces F} ≃ₜ
          {y : Q.Space // Q.support y.1 ∈ lowerFaces G} × Y :=
        (e.subtype (p := fun x => P.support x.1 ∈ lowerFaces F)
          (q := fun z => Q.support z.1.1 ∈ lowerFaces G) fun x => (hc x).symm).trans
          { toFun := fun z => (⟨z.1.1, z.2⟩, z.1.2)
            invFun := fun z => ⟨(z.1.1, z.2), z.1.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }
      exact eulerCharacteristic_eq_of_homotopyEquiv (g.toHomotopyEquiv.trans
        (((ContinuousMap.HomotopyEquiv.refl _).prodCongr
          (ContractibleSpace.hequiv_unit Y).some).trans
            (Homeomorph.prodPUnit _).toHomotopyEquiv))
    have h2 := ih (F := lowerFaces F \ F) (G := lowerFaces G \ G)
      (fun s hs => hF' s (mem_sdiff.1 hs).1) (fun s hs => hG' s (mem_sdiff.1 hs).1)
      (fun x => by rw [mem_sdiff, mem_sdiff, hc, h]) fun s hs => by
        obtain ⟨h3, h4⟩ := mem_sdiff.1 hs
        obtain ⟨-, t, ht, hst⟩ := mem_lowerFaces.1 h3
        exact Nat.lt_succ_iff.1 ((card_lt_card (hst.ssubset_of_ne fun h5 => h4 (h5 ▸ ht))).trans_le
          (hN t ht))
    have h3 := sum_sdiff (f := fun s : Finset ℕ => (-1 : ℤ) ^ (s.card + 1))
      fun s hs => hsub (fun t ht => nonempty_of_mem_faces (hF t ht)) hs
    have h4 := sum_sdiff (f := fun s : Finset ℕ => (-1 : ℤ) ^ (s.card + 1))
      fun s hs => hsub (fun t ht => nonempty_of_mem_faces (hG t ht)) hs
    linarith

/-- **The alternating count of the simplices of a union of open simplices** depends only on the
topology of this union in the realisation. -/
theorem sum_eq_of_homeomorph {P : StratifiedComplex L c} {Q : StratifiedComplex L' d}
    (e : P.Space ≃ₜ Q.Space) {F G : Finset (Finset ℕ)} (hF : ∀ s ∈ F, s ∈ P.faces)
    (hG : ∀ s ∈ G, s ∈ Q.faces) (h : ∀ x, Q.support (e x).1 ∈ G ↔ P.support x.1 ∈ F) :
    ∑ s ∈ F, (-1 : ℤ) ^ (s.card + 1) = ∑ s ∈ G, (-1 : ℤ) ^ (s.card + 1) :=
  sum_eq_of_homeomorph_prod (e.trans (Homeomorph.prodPUnit _).symm) hF hG h

end FurtherNotions.RTDefect

end
