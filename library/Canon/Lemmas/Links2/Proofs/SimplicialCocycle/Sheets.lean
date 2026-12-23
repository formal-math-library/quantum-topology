/-
Complexes of tetrahedra over others in two sheets as covering complexes.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CompressingDisc.Sheets
import Canon.Lemmas.Links2.Proofs.NormalPattern.Complex
import Canon.Published2.SimplicialCocycle

/-!
# Two sheets over a complex of tetrahedra

The proof on compressing discs takes a complex of tetrahedra that lies over another one in two
sheets, numbered by the integers modulo two.  It is the covering complex of the cocycle that tells
how the sheet changes along the edges, with its deck transformation.

## Main results

* `Published2.Links.SimplicialCocycle.isSheeted_iff`
-/

open Finset LowDimensionalTopology.Tower Published2.Links.NormalPattern

namespace Published2.Links.SimplicialCocycle

variable {V' V : Type*} [LinearOrder V'] [LinearOrder V] {K' : Canon.TetraComplex V'}
  {K : Canon.TetraComplex V} {σ : Equiv.Perm V'} {b : V' → V} {sheet : V' → ZMod 2}
  {c : V → V → ZMod 2}

/-- **Two sheets.** Let `L` be the complex of the faces of the tetrahedra of `K` and of all single
vertices.  The complex of tetrahedra `K'` lies over `K` in two sheets, in the sense of the proof,
exactly when the projection is increasing on its tetrahedra and the function `c` is, on the edges of
`K`, an official cocycle on `L` with values in the group of order two, such that `K'` with the
involution `σ` is its official covering complex with the deck transformation: a vertex stands for
its sheet and the vertex below it, and the tetrahedra are the simplices with four vertices. -/
theorem isSheeted_iff {L : AbstractSimplicialComplex V}
    (hL : ∀ s : Finset V, s ∈ L ↔ s.card = 1 ∨ s ∈ toComplex K) :
    IsSheeted K' K σ b sheet c ↔ (∀ s ∈ K'.tets, StrictMonoOn b s) ∧
      ∃ z : Published2.SimplicialCocycle L (Multiplicative (ZMod 2)),
        (∀ t ∈ K.tets, ∀ i ∈ t, ∀ j ∈ t, z i j = .ofAdd (c i j)) ∧
        let φ : V' → Multiplicative (ZMod 2) × V := fun i => (.ofAdd (sheet i), b i)
        φ.Injective ∧ (∀ i, φ (σ i) = (.ofAdd 1 * (φ i).1, (φ i).2)) ∧
          Finset.image φ '' K'.tets = {s | s ∈ z.cover ∧ s.card = 4} := by
  have hK : ∀ t : Finset V, t ∈ K.tets ↔ t ∈ L ∧ t.card = 4 := fun t => by
    rw [mem_tets_iff, hL]
    exact ⟨fun h => ⟨.inr h.1, h.2⟩, fun h => ⟨h.1.resolve_left (by omega), h.2⟩⟩
  have hsub : ∀ t ∈ K.tets, ∀ s ⊆ t, s.Nonempty → s ∈ L := fun t ht s hst hs =>
    (L.isRelLowerSet_faces ((hK t).1 ht).1).2 hst hs
  constructor
  · intro h
    refine ⟨h.strictMonoOn, ?_⟩
    -- on a tetrahedron the values of `c` are the differences of the sheets of a lift
    have hc : ∀ t ∈ K.tets, ∃ f : V → ZMod 2, ∀ i ∈ t, ∀ j ∈ t, c i j = f i + f j := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := h.exists_lift t ht
      have : Nonempty V' := (card_pos.1 (by rw [K'.card_of_mem s hs]; norm_num)).to_type
      choose! g hgs hgb using fun i (hi : i ∈ s.image b) => mem_image.1 hi
      refine ⟨fun i => sheet (g i), fun i hi j hj => ?_⟩
      rw [h.sheet_add s hs _ (hgs i hi) _ (hgs j hj), hgb i hi, hgb j hj]
    classical
    let w (i j : V) : ZMod 2 := if ∃ t ∈ K.tets, i ∈ t ∧ j ∈ t then c i j else 0
    have hw : ∀ t ∈ K.tets, ∀ i ∈ t, ∀ j ∈ t, w i j = c i j := fun t ht i hi j hj =>
      if_pos ⟨t, ht, hi, hj⟩
    have hself : ∀ i, w i i = 0 := fun i => ite_eq_right_iff.2 fun ⟨t, ht, hi, _⟩ => by
      obtain ⟨f, hf⟩ := hc t ht
      rw [hf i hi i hi, CharTwo.add_self_eq_zero]
    have hsymm : ∀ i j, w j i = w i j := fun i j => by
      by_cases hij : ∃ t ∈ K.tets, i ∈ t ∧ j ∈ t
      · obtain ⟨t, ht, hi, hj⟩ := hij
        obtain ⟨f, hf⟩ := hc t ht
        rw [hw t ht i hi j hj, hw t ht j hj i hi, hf i hi j hj, hf j hj i hi, add_comm]
      · exact (if_neg fun ⟨t, ht, hj, hi⟩ => hij ⟨t, ht, hi, hj⟩).trans (if_neg hij).symm
    have hadd : ∀ i j k, ({i, j, k} : Finset V) ∈ L → w i j + w j k + w k i = 0 := by
      intro i j k hijk
      rcases (hL _).1 hijk with h1 | ⟨-, t, ht, hs⟩
      · obtain ⟨v, hv⟩ := card_eq_one.1 h1
        have hv' : ∀ x ∈ ({i, j, k} : Finset V), x = v := fun x hx => mem_singleton.1 (hv ▸ hx)
        rw [hv' i (by simp), hv' j (by simp), hv' k (by simp), hself, add_zero, add_zero]
      · obtain ⟨f, hf⟩ := hc t ht
        have hi := hs (show i ∈ {i, j, k} by simp)
        have hj := hs (show j ∈ {i, j, k} by simp)
        have hk := hs (show k ∈ {i, j, k} by simp)
        rw [hw t ht i hi j hj, hw t ht j hj k hk, hw t ht k hk i hi, hf i hi j hj, hf j hj k hk,
          hf k hk i hi]
        linear_combination (f i + f j + f k) * (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)
    let z : Published2.SimplicialCocycle L (Multiplicative (ZMod 2)) :=
      { toFun := fun i j => .ofAdd (w i j)
        map_self := fun i => congrArg Multiplicative.ofAdd (hself i)
        map_swap := fun i j => congrArg Multiplicative.ofAdd <|
          (hsymm i j).trans (CharTwo.neg_eq (w i j)).symm
        map_of_notMem := fun i j hij => congrArg Multiplicative.ofAdd <|
          if_neg fun ⟨t, ht, hi, hj⟩ => hij <|
            hsub t ht _ (by simp [insert_subset_iff, hi, hj]) (by simp)
        isFlat := fun i j k hijk => congrArg Multiplicative.ofAdd (hadd i j k hijk) }
    refine ⟨z, fun t ht i hi j hj => congrArg Multiplicative.ofAdd (hw t ht i hi j hj), ?_⟩
    intro φ
    have hφ : φ.Injective := fun i j hij =>
      h.ext i j (congrArg Prod.snd hij) (congrArg (fun x => Multiplicative.toAdd x.1) hij)
    refine ⟨hφ, fun i => ?_, Set.ext fun s => ⟨?_, fun hs => ?_⟩⟩
    · refine Prod.ext (congrArg Multiplicative.ofAdd ?_) (h.base_apply i)
      exact (h.sheet_apply i).trans (add_comm _ _)
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨?_, ?_⟩, by rw [card_image_of_injective _ hφ, K'.card_of_mem s hs]⟩
      · rw [image_image]
        exact ((hK _).1 (h.image_mem s hs)).1
      · intro x hx y hy
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
        refine congrArg Multiplicative.ofAdd (?_ : sheet j = sheet i + w (b i) (b j))
        rw [hw _ (h.image_mem s hs) _ (mem_image_of_mem b hi) _ (mem_image_of_mem b hj),
          ← h.sheet_add s hs i hi j hj, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · obtain ⟨⟨hsL, hrel⟩, hs4⟩ := hs
      have hinj : Set.InjOn Prod.snd (s : Set (Multiplicative (ZMod 2) × V)) := fun x hx y hy e =>
        Prod.ext (by rw [hrel x hx y hy, e, z.map_self, mul_one]) e
      have ht : s.image Prod.snd ∈ K.tets := (hK _).2 ⟨hsL, by rw [card_image_of_injOn hinj, hs4]⟩
      -- a lift of the tetrahedron below that has a vertex in common with `s` is `s`
      have hlift : ∀ r ∈ K'.tets, r.image b = s.image Prod.snd → ∀ u ∈ r, φ u ∈ s →
          r.image φ = s := fun r hr hrs u hu hus => by
        refine (eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
        · obtain ⟨v, hv, hvx⟩ := mem_image.1 (hrs ▸ mem_image_of_mem Prod.snd hx)
          refine mem_image.2 ⟨v, hv, Prod.ext ?_ hvx⟩
          rw [hrel _ hus x hx, ← hvx]
          refine congrArg Multiplicative.ofAdd (?_ : sheet v = sheet u + w (b u) (b v))
          rw [hw _ (h.image_mem r hr) _ (mem_image_of_mem b hu) _ (mem_image_of_mem b hv),
            ← h.sheet_add r hr u hu v hv, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        · rw [card_image_of_injective _ hφ, K'.card_of_mem r hr, hs4]
      obtain ⟨r, hr, hrs⟩ := h.exists_lift _ ht
      obtain ⟨u, hu⟩ := card_pos.1 (by rw [K'.card_of_mem r hr]; norm_num : 0 < r.card)
      obtain ⟨x, hx, hxu⟩ := mem_image.1 (hrs ▸ mem_image_of_mem b hu)
      rcases (by decide : ∀ p q : ZMod 2, q = p ∨ q = p + 1) (sheet u) x.1.toAdd with e | e
      · refine ⟨r, hr, hlift r hr hrs u hu ?_⟩
        rwa [show φ u = x from Prod.ext (congrArg Multiplicative.ofAdd e.symm) hxu.symm]
      · refine ⟨r.image σ, h.simplicial.map_mem r hr, hlift _ (h.simplicial.map_mem r hr) ?_ (σ u)
          (mem_image_of_mem σ hu) ?_⟩
        · rw [image_image, ← hrs]
          exact image_congr fun i _ => h.base_apply i
        · rwa [show φ (σ u) = x from Prod.ext (congrArg Multiplicative.ofAdd
            ((h.sheet_apply u).trans e.symm)) ((h.base_apply u).trans hxu.symm)]
  · rintro ⟨hb, z, hz, hφ, hσ, himg⟩
    set φ : V' → Multiplicative (ZMod 2) × V := fun i => (.ofAdd (sheet i), b i)
    have hmem : ∀ s ∈ K'.tets, s.image φ ∈ z.cover := fun s hs =>
      (himg.subset (Set.mem_image_of_mem _ hs)).1
    have hbase : ∀ i, b (σ i) = b i := fun i => congrArg Prod.snd (hσ i)
    have hbK : ∀ s ∈ K'.tets, s.image b ∈ K.tets := fun s hs => by
      refine (hK _).2 ⟨?_, by rw [card_image_of_injOn (hb s hs).injOn, K'.card_of_mem s hs]⟩
      have := (hmem s hs).1
      rwa [image_image] at this
    have hσK : ∀ s ∈ K'.tets, s.image σ ∈ K'.tets := fun s hs => by
      have hmem' : (s.image σ).image φ ∈ {s | s ∈ z.cover ∧ s.card = 4} := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [image_image, image_image]
          exact (image_congr fun i _ => (hbase i).symm : s.image b = _) ▸ ((hK _).1 (hbK s hs)).1
        · simp only [image_image, mem_image, forall_exists_index, and_imp, Function.comp_apply]
          rintro _ i hi rfl _ j hj rfl
          rw [hσ, hσ, (hmem s hs).2 _ (mem_image_of_mem φ hi) _ (mem_image_of_mem φ hj), mul_assoc]
        · rw [card_image_of_injective _ hφ, card_image_of_injective _ σ.injective,
            K'.card_of_mem s hs]
      obtain ⟨r, hr, e⟩ := himg.superset hmem'
      rwa [← image_injective hφ e]
    refine ⟨fun i j e₁ e₂ => hφ (Prod.ext (congrArg Multiplicative.ofAdd e₂) e₁), hbase,
      fun i => (congrArg (fun x => Multiplicative.toAdd x.1) (hσ i)).trans (add_comm _ _),
      fun s hs i hi j hj => ?_, hbK, fun t ht => ?_, hb, hσK, fun s hs i hi j hj hij => ?_⟩
    · have h1 : sheet j = sheet i + (z (b i) (b j)).toAdd := congrArg Multiplicative.toAdd
        ((hmem s hs).2 _ (mem_image_of_mem φ hi) _ (mem_image_of_mem φ hj))
      rw [hz _ (hbK s hs) _ (mem_image_of_mem b hi) _ (mem_image_of_mem b hj), toAdd_ofAdd] at h1
      rw [h1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · obtain ⟨i, hi⟩ := card_pos.1 (by rw [K.card_of_mem t ht]; norm_num : 0 < t.card)
      have hs : t.image (fun j => (z i j, j)) ∈ {s | s ∈ z.cover ∧ s.card = 4} := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [image_image]
          simpa [Function.comp_def] using ((hK t).1 ht).1
        · simp only [mem_image, forall_exists_index, and_imp]
          rintro _ j hj rfl _ k hk rfl
          have h1 := z.isFlat i j k
            (hsub t ht _ (by simp [insert_subset_iff, hi, hj, hk]) (by simp))
          exact (z.map_swap k i).trans (eq_inv_of_mul_eq_one_left h1).symm
        · rw [card_image_of_injective _ fun j k e => congrArg Prod.snd e, K.card_of_mem t ht]
      obtain ⟨s, hs, e⟩ := himg.superset hs
      refine ⟨s, hs, ?_⟩
      have := congrArg (image Prod.snd) e
      rw [image_image, image_image] at this
      exact this.trans (image_id' (s := t))
    · refine ((hb _ (hσK s hs)).lt_iff_lt (mem_image_of_mem σ hi) (mem_image_of_mem σ hj)).1 ?_
      rw [hbase, hbase]
      exact hb s hs hi hj hij

end Published2.Links.SimplicialCocycle
