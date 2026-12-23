/-
The boundary sides at a boundary vertex of a surface.
-/
import Canon.Lemmas.HandleCalculus.LineField.GraphParity
import Canon.Lemmas.HandleCalculus.LineField.Proofs.FineTriangulation
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SurfaceBoundary

/-!
# Two sides of the boundary at each of its vertices

The link of a vertex of a surface is connected and has at each of its vertices one or two edges,
so at most two ends; a boundary vertex has exactly two, the sides of the boundary at it.

## Main results

* `HandleCalculus.LineField.ncard_boundary_edges`: the number is two.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon

namespace HandleCalculus.LineField

variable {k : ℕ} {K : SimplicialComplex ℝ (Fin k → ℝ)} {v : Fin k → ℝ}

/-- **Two boundary sides at a boundary vertex.** -/
theorem ncard_boundary_edges (hK : K.IsCombinatorialManifoldWithBoundary 2) (hv : {v} ∈ K.faces)
    (hvB : v ∈ (K.boundary 2).space) :
    {e | e ∈ (K.boundary 2).faces ∧ v ∈ e ∧ e.card = 2}.ncard = 2 := by
  classical
  set T : Finset (Finset (Fin k → ℝ)) := hK.1.toFinset.filter fun t => t.card = 3 ∧ v ∈ t
  have hT : ∀ t, t ∈ T ↔ t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t := fun t => by simp [T]
  set A : Finset (Fin k → ℝ) := T.biUnion fun t => t.erase v
  set d : (Fin k → ℝ) → ℕ := fun w => (T.filter fun t => w ∈ t).card
  have hA : ∀ w, w ∈ A ↔ w ≠ v ∧ ({v, w} : Finset (Fin k → ℝ)) ∈ K.faces := fun w => by
    simp only [A, Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro ⟨t, ht, hwv, hwt⟩
      exact ⟨hwv, K.down_closed ((hT t).1 ht).1
        (by simp [Finset.insert_subset_iff, hwt, ((hT t).1 ht).2.2]) (Finset.insert_nonempty _ _)⟩
    · rintro ⟨hwv, he⟩
      obtain ⟨t, ht, het, htc⟩ := exists_topFace (m := 1) hK he
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at het
      exact ⟨t, (hT t).2 ⟨ht, htc, het.1⟩, hwv, het.2⟩
  -- the sides at `v` lie in one or two triangles, the boundary sides in one
  have hcount : ∀ w ∈ A, (d w = 1 ∧ ({v, w} : Finset (Fin k → ℝ)) ∈ (K.boundary 2).faces) ∨
      (d w = 2 ∧ ({v, w} : Finset (Fin k → ℝ)) ∉ (K.boundary 2).faces) := fun w hw => by
    obtain ⟨hwv, he⟩ := (hA w).1 hw
    have hset : {t | t ∈ K.faces ∧ ({v, w} : Finset (Fin k → ℝ)) ⊆ t ∧ t.card = 3} =
        ↑(T.filter fun t => w ∈ t) := by
      ext t
      simp [hT, Finset.insert_subset_iff]
      tauto
    by_cases hb : ({v, w} : Finset (Fin k → ℝ)) ∈ (K.boundary 2).faces
    · have h := ncard_triangles_boundary (Finset.card_pair hwv.symm) hb
      rw [hset, ncard_coe_finset] at h
      exact Or.inl ⟨h, hb⟩
    · have h := ncard_triangles_interior hK he (Finset.card_pair hwv.symm) hb
      rw [hset, ncard_coe_finset] at h
      exact Or.inr ⟨h, hb⟩
  have hsum : ∑ w ∈ A, d w = 2 * T.card := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T) (t := A)
      fun t w => w ∈ t
    rw [Finset.sum_congr rfl fun t ht => show (A.bipartiteAbove (fun t w => w ∈ t) t).card = 2 by
      have e : A.bipartiteAbove (fun t w => w ∈ t) t = t.erase v := by
        ext w
        simp only [Finset.mem_bipartiteAbove, Finset.mem_erase, hA]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, K.down_closed ((hT t).1 ht).1
          (by simp [Finset.insert_subset_iff, h.2, ((hT t).1 ht).2.2])
            (Finset.insert_nonempty _ _)⟩, h.2⟩⟩
      rw [e, Finset.card_erase_of_mem ((hT t).1 ht).2.2, ((hT t).1 ht).2.1],
      Finset.sum_const, smul_eq_mul] at h
    simp only [d, Finset.bipartiteBelow] at h ⊢
    omega
  -- the link is connected
  have hle : A.card ≤ T.card + 1 := by
    have hpair : ∀ t : T, ∃ p q, p ≠ q ∧ (t : Finset (Fin k → ℝ)).erase v = {p, q} := fun t =>
      Finset.card_eq_two.1 (by
        rw [Finset.card_erase_of_mem ((hT t).1 t.2).2.2, ((hT t).1 t.2).2.1])
    choose p q hpq he using hpair
    have hmA : ∀ t : T, ∀ z ∈ (t : Finset (Fin k → ℝ)).erase v, z ∈ A := fun t z hz =>
      Finset.mem_biUnion.2 ⟨t, t.2, hz⟩
    let a : T → A := fun t => ⟨p t, hmA t _ (he t ▸ Finset.mem_insert_self _ _)⟩
    let b : T → A := fun t => ⟨q t, hmA t _ (he t ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _))⟩
    have h := card_le_card_edges_add_one (a := a) (b := b) fun U ⟨u, hu⟩ hU => by
      by_contra hne
      obtain ⟨u', hu'⟩ := (ne_univ_iff_exists_notMem U).1 hne
      -- the parts of the link over `U` and over the rest
      let inU : Finset (Fin k → ℝ) → Prop := fun r => ∃ z ∈ r, ∃ hz : z ∈ A, (⟨z, hz⟩ : A) ∈ U
      let outU : Finset (Fin k → ℝ) → Prop := fun r => ∃ z ∈ r, ∃ hz : z ∈ A, (⟨z, hz⟩ : A) ∉ U
      let part : (Finset (Fin k → ℝ) → Prop) → Set (Fin k → ℝ) := fun Q =>
        ⋃ r ∈ {r ∈ (K.link {v}).faces | Q r}, convexHull ℝ (r : Set (Fin k → ℝ))
      have hclosed : ∀ Q, IsClosed (part Q) := fun Q =>
        (hK.1.subset fun _ h => h.1.1).isClosed_biUnion fun r _ =>
          (r.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
      have hlink : ∀ z (hz : z ∈ A), ({z} : Finset (Fin k → ℝ)) ∈ (K.link {v}).faces :=
        fun z hz => by
          obtain ⟨hzv, hf⟩ := (hA z).1 hz
          exact ⟨K.down_closed hf (by simp) (Finset.singleton_nonempty z),
            Finset.disjoint_singleton.2 hzv.symm, by rwa [← Finset.insert_eq]⟩
      have hvert : ∀ r ∈ (K.link {v}).faces, ∀ z ∈ r, z ∈ A := fun r hr z hz => by
        refine (hA z).2 ⟨fun e => Finset.disjoint_left.1 hr.2.1 (Finset.mem_singleton_self v)
          (e ▸ hz), K.down_closed hr.2.2 ?_ (Finset.insert_nonempty _ _)⟩
        simp [Finset.insert_subset_iff, hz]
      -- a link face lies on one side
      have hone : ∀ r ∈ (K.link {v}).faces, inU r → outU r → False := by
        rintro r hr ⟨z, hz, hzA, hzU⟩ ⟨z', hz', hz'A, hz'U⟩
        obtain ⟨hrK, hdisj, hrv⟩ := hr
        rw [← Finset.insert_eq] at hrv
        have hvr : v ∉ r := fun h => Finset.disjoint_left.1 hdisj (Finset.mem_singleton_self v) h
        have hne' : z ≠ z' := fun e => by subst e; exact hz'U hzU
        have hsub : ({v, z, z'} : Finset (Fin k → ℝ)) ⊆ insert v r := by
          simp [Finset.insert_subset_iff, hz, hz']
        have ht : ({v, z, z'} : Finset (Fin k → ℝ)) ∈ T := (hT _).2
          ⟨K.down_closed hrv hsub (Finset.insert_nonempty _ _), Finset.card_eq_three.2
            ⟨v, z, z', fun e => hvr (e ▸ hz), fun e => hvr (e ▸ hz'), hne', rfl⟩, by simp⟩
        have hm : ∀ y ∈ ({v, z, z'} : Finset (Fin k → ℝ)), y ≠ v →
            y = p ⟨_, ht⟩ ∨ y = q ⟨_, ht⟩ := fun y hy hyv => by
          have h' : y ∈ ({v, z, z'} : Finset (Fin k → ℝ)).erase v := Finset.mem_erase.2 ⟨hyv, hy⟩
          rw [he ⟨_, ht⟩] at h'
          simpa using h'
        have hUt : ∀ y (hy : y ∈ A), y = p ⟨_, ht⟩ ∨ y = q ⟨_, ht⟩ →
            ((⟨y, hy⟩ : A) ∈ U ↔ a ⟨_, ht⟩ ∈ U) := by
          rintro y hy (rfl | rfl)
          · exact Iff.rfl
          · exact (hU ⟨_, ht⟩).symm
        exact hz'U ((hUt z' hz'A (hm z' (by simp) fun e => hvr (e ▸ hz'))).2
          ((hUt z hzA (hm z (by simp) fun e => hvr (e ▸ hz))).1 hzU))
      obtain ⟨z, -, hz₁, hz₂⟩ := isPreconnected_closed_iff.1 (isPreconnected_space_link hK hv)
        (part inU) (part outU) (hclosed _) (hclosed _) (fun z hz => by
          obtain ⟨r, hr, hzr⟩ := mem_space_iff.1 hz
          obtain ⟨y, hy⟩ := (K.link {v}).nonempty_of_mem_faces hr
          by_cases hyU : (⟨y, hvert r hr y hy⟩ : A) ∈ U
          · exact Or.inl (mem_biUnion (show r ∈ {r ∈ (K.link {v}).faces | inU r} from
              ⟨hr, y, hy, _, hyU⟩) hzr)
          · exact Or.inr (mem_biUnion (show r ∈ {r ∈ (K.link {v}).faces | outU r} from
              ⟨hr, y, hy, _, hyU⟩) hzr))
        ⟨u, mem_space_iff.2 ⟨_, hlink u u.2, subset_convexHull ℝ _ (by simp)⟩,
          mem_biUnion (show {(u : Fin k → ℝ)} ∈ {r ∈ (K.link {v}).faces | inU r} from
            ⟨hlink u u.2, u, Finset.mem_singleton_self _, u.2, hu⟩)
            (subset_convexHull ℝ _ (by simp))⟩
        ⟨u', mem_space_iff.2 ⟨_, hlink u' u'.2, subset_convexHull ℝ _ (by simp)⟩,
          mem_biUnion (show {(u' : Fin k → ℝ)} ∈ {r ∈ (K.link {v}).faces | outU r} from
            ⟨hlink u' u'.2, u', Finset.mem_singleton_self _, u'.2, hu'⟩)
            (subset_convexHull ℝ _ (by simp))⟩
      obtain ⟨r₁, ⟨hr₁, h₁⟩, hzr₁⟩ := mem_iUnion₂.1 hz₁
      obtain ⟨r₂, ⟨hr₂, h₂⟩, hzr₂⟩ := mem_iUnion₂.1 hz₂
      obtain ⟨y, hy₁, hy₂⟩ := convexHull_nonempty_iff.1
        ⟨z, (K.link {v}).inter_subset_convexHull hr₁ hr₂ ⟨hzr₁, hzr₂⟩⟩
      by_cases hyU : (⟨y, hvert r₁ hr₁ y hy₁⟩ : A) ∈ U
      · exact hone r₂ hr₂ ⟨y, hy₂, hvert r₁ hr₁ y hy₁, hyU⟩ h₂
      · exact hone r₁ hr₁ h₁ ⟨y, hy₁, hvert r₁ hr₁ y hy₁, hyU⟩
    simpa using h
  -- the ends of the link are the boundary sides
  set D := A.filter fun w => ({v, w} : Finset (Fin k → ℝ)) ∈ (K.boundary 2).faces
  have hset : {e | e ∈ (K.boundary 2).faces ∧ v ∈ e ∧ e.card = 2} =
      (fun w => ({v, w} : Finset (Fin k → ℝ))) '' ↑D := by
    ext e
    simp only [mem_ofPred_eq, mem_image, D, Finset.coe_filter, hA]
    constructor
    · rintro ⟨he, hve, he2⟩
      obtain ⟨w, hw⟩ := Finset.card_eq_one.1
        (by rw [Finset.card_erase_of_mem hve, he2] : (e.erase v).card = 1)
      have hwm : w ∈ e.erase v := hw ▸ Finset.mem_singleton_self w
      have ee : e = {v, w} := by rw [← Finset.insert_erase hve, hw]
      exact ⟨w, ⟨⟨Finset.ne_of_mem_erase hwm, ee ▸ he.1⟩, ee ▸ he⟩, ee.symm⟩
    · rintro ⟨w, ⟨⟨hwv, -⟩, hb⟩, rfl⟩
      exact ⟨hb, by simp, Finset.card_pair hwv.symm⟩
  have hinj : InjOn (fun w => ({v, w} : Finset (Fin k → ℝ))) ↑D := fun w hw w' _ e => by
    have h' : w ∈ ({v, w'} : Finset (Fin k → ℝ)) :=
      (show ({v, w} : Finset (Fin k → ℝ)) = {v, w'} from e) ▸ by simp
    simpa [((hA w).1 (Finset.mem_filter.1 hw).1).1] using h'
  rw [hset, hinj.ncard_image, ncard_coe_finset]
  have hDpos : 0 < D.card := by
    have hb : ({v} : Finset (Fin k → ℝ)) ∈ (K.boundary 2).faces :=
      (mem_space_boundary_iff_of_mem_openFace hv
        ⟨fun _ => 1, by simp, by simp, by simp⟩).1 hvB
    obtain ⟨-, u, hu, hvu, hu2, huniq⟩ := hb
    rw [Finset.singleton_subset_iff] at hvu
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1
      (by rw [Finset.card_erase_of_mem hvu, hu2] : (u.erase v).card = 1)
    have hwm : w ∈ u.erase v := hw ▸ Finset.mem_singleton_self w
    have ee : u = {v, w} := by rw [← Finset.insert_erase hvu, hw]
    exact Finset.card_pos.2 ⟨w, Finset.mem_filter.2
      ⟨(hA w).2 ⟨Finset.ne_of_mem_erase hwm, ee ▸ hu⟩,
        ee ▸ ⟨hu, u, hu, subset_rfl, hu2, huniq⟩⟩⟩
  have h2 : ∑ w ∈ A, d w + D.card = 2 * A.card := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun w hw => ?_,
      Finset.sum_const, smul_eq_mul, mul_comm]
    rcases hcount w hw with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2]
  omega

end HandleCalculus.LineField

end
