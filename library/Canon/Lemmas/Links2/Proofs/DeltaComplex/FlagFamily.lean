/-
The triangulation of a family of simplices is a barycentric subdivision.
-/
import Canon.Lemmas.Links2.BarycentricSubdivision.Coordinate
import Canon.Lemmas.Links2.Proofs.Triangulation.Simplex
import Canon.Other.Proofs.Lemmas.Manifold.FlagTriangulation
import Canon.Published2.DeltaComplex.Subdivision

/-!
# Triangulations of flag families

A flag family, `Canon.IsFlagFamily`, consists of finitely many simplices in a space, with vertices
numbered by the same set, that agree on every face where they meet. So its simplices form a
Δ-complex. The triangulation of the union of the simplices by chains of faces is the official
barycentric subdivision of this Δ-complex.

## Main results

* `Published2.Links.DeltaComplex.exists_deltaComplexStructure`: the Δ-complex of a flag family.
* `Published2.Links.DeltaComplex.isBarycentricSubdivision_triangulation`: its subdivision.
-/

open Set Function Topology Canon
open Published2.BarycentricSubdivision Published2.Triangulation
open Published2.DeltaComplex (IsBarycentricSubdivision)

namespace Published2.Links.DeltaComplex

universe u

variable {κ ι : Type*} [Fintype κ]

/-- The coordinates of the image of a point under the inclusion of a face. -/
theorem coe_map_eq_extend {α : Type*} [Fintype α] (e : α ↪ κ) (t : stdSimplex ℝ α) :
    (stdSimplex.map e t : κ → ℝ) = extend e t 0 := by
  classical
  funext k
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  by_cases hk : k ∈ range e
  · obtain ⟨a, rfl⟩ := hk
    rw [e.injective.extend_apply]
    simp [Finset.sum_filter]
  · rw [extend_apply' _ _ _ fun ⟨a, ha⟩ => hk ⟨a, ha⟩]
    exact Finset.sum_eq_zero fun a ha => absurd ⟨a, (Finset.mem_filter.1 ha).2⟩ hk

/-- The coordinates of a point of a standard simplex with respect to its barycentric
subdivision. -/
theorem exists_weights {n : ℕ} (t : stdSimplex ℝ (Fin (n + 1))) :
    ∃ c : Finset (Fin (n + 1)) →₀ ℝ, IsCoordinates ⊤ (Finsupp.equivFunOnFinite.symm t) c ∧
      ∑ s, c s • simplexBarycentre s = t := by
  obtain ⟨c, hc⟩ := exists_isCoordinates_iff.2 ((Geometry.SimplicialComplex.mem_space_onFinsupp
    ⊤ (Finsupp.equivFunOnFinite.symm (t : Fin (n + 1) → ℝ))).2
      ⟨Finset.univ, Finset.univ_nonempty, t.2.1, t.2.2, fun i hi => absurd (Finset.mem_univ i) hi⟩)
  refine ⟨c, hc, funext fun k => ?_⟩
  rw [sum_smul_simplexBarycentre_apply]
  refine Eq.trans ?_ (hc.apply_eq k).symm
  refine (Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
    fun s hs hs' => ?_).symm
  rw [Finsupp.notMem_support_iff.1 fun h =>
    hs' (Finset.mem_filter.2 ⟨h, (Finset.mem_filter.1 hs).2⟩), zero_div]

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [Finite ι] {Φ : ι → (κ → ℝ) → Y} {K : Set Y}

/-- The union of the simplices of a flag family has a Δ-complex structure whose simplices are the
faces of these simplices. -/
theorem exists_deltaComplexStructure (h : IsFlagFamily Φ) (hK : ⋃ i, Φ i '' stdSimplex ℝ κ = K) :
    ∃ D : DeltaComplexStructure K, ∀ (n : ℕ) (α : D.simplex n), ∃ (i : ι) (e : Fin (n + 1) ↪ κ),
      ∀ t, (D.charMap n α t : Y) = Φ i (stdSimplex.map e t) := by
  classical
  let _ : LinearOrder κ := LinearOrder.lift' (Fintype.equivFin κ) (Fintype.equivFin κ).injective
  let S (n : ℕ) : Type u := ULift.{u} {w : Fin (numFlagFaces Φ) // (faceOf Φ w).labels.card = n + 1}
  let emb {n : ℕ} (w : S n) : Fin (n + 1) ↪ κ :=
    ((faceOf Φ w.down.1).labels.orderEmbOfFin w.down.2).toEmbedding
  have hemb {n : ℕ} (w : S n) : Finset.univ.map (emb w) = (faceOf Φ w.down.1).labels :=
    Finset.map_orderEmbOfFin_univ _ _
  have hmem {i : ι} (z : stdSimplex ℝ κ) : Φ i z ∈ K :=
    hK ▸ mem_iUnion.2 ⟨i, mem_image_of_mem _ z.2⟩
  let char (n : ℕ) (w : S n) : C(stdSimplex ℝ (Fin (n + 1)), K) :=
    ⟨fun t => ⟨Φ (faceOf Φ w.down.1).owner (stdSimplex.map (emb w) t), hmem _⟩,
      ((h.continuousOn _).comp_continuous
        (continuous_subtype_val.comp (stdSimplex.continuous_map (emb w)))
          fun t => (stdSimplex.map (emb w) t).2).subtype_mk _⟩
  have hpos {n : ℕ} (w : S n) (t : stdSimplex ℝ (Fin (n + 1))) (a : Fin (n + 1)) :
      stdSimplex.map (emb w) t (emb w a) = t a := by
    rw [coe_map_eq_extend, (emb w).injective.extend_apply]
  have hopen {n : ℕ} (w : S n) (t : stdSimplex ℝ (Fin (n + 1))) (ht : ∀ i, 0 < t i) :
      (stdSimplex.map (emb w) t : κ → ℝ) ∈ openSimplex (faceOf Φ w.down.1).labels := by
    refine ⟨?_, fun k hk => ?_⟩
    · rw [← hemb w, coe_map_eq_extend]
      exact extend_mem_closedSimplex _ ⟨t.2, fun i hi => absurd (Finset.mem_univ i) hi⟩
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 ((hemb w).symm ▸ hk)
      exact (ht a).trans_eq (hpos w t a).symm
  have hlift {n : ℕ} (w : S n) {z : κ → ℝ} (hz : z ∈ openSimplex (faceOf Φ w.down.1).labels) :
      ∃ t : stdSimplex ℝ (Fin (n + 1)), (∀ i, 0 < t i) ∧
        (stdSimplex.map (emb w) t : κ → ℝ) = z := by
    rw [← hemb w] at hz
    obtain ⟨t, ht, rfl⟩ := exists_extend_eq (emb w) hz.1
    refine ⟨⟨t, ht.1⟩, fun a => ?_, coe_map_eq_extend _ _⟩
    exact (hz.2 _ (Finset.mem_map_of_mem _ (Finset.mem_univ a))).trans_eq
      ((emb w).injective.extend_apply _ _ a)
  have hcov (x : K) : ∃! p : Σ n, S n, x ∈ char p.1 p.2 '' {t | ∀ i, 0 < t i} := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (hK.symm ▸ hx)
    let s := Finset.univ.filter fun k => z k ≠ 0
    have hzs : z ∈ openSimplex s := ⟨⟨hz, fun k hk => by simpa [s] using hk⟩,
      fun k hk => (hz.1 k).lt_of_ne' (by simpa [s] using hk)⟩
    have hs : s.Nonempty := by
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hz.2.trans_ne one_ne_zero)
      exact ⟨k, by simpa [s] using hk⟩
    have hl : (faceOf Φ ((faceOf Φ).symm (.mk Φ i s hs))).labels = s := by
      rw [Equiv.apply_symm_apply, FlagFace.labels_mk]
    have hc : s.card - 1 + 1 = s.card := Nat.sub_add_cancel hs.card_pos
    let w : S (s.card - 1) := ⟨_, (congrArg Finset.card hl).trans hc.symm⟩
    obtain ⟨t, ht, htz⟩ := hlift w (hl.symm ▸ hzs)
    refine ⟨⟨_, w⟩, ⟨t, ht, Subtype.ext ?_⟩, ?_⟩
    · change Φ (faceOf Φ ((faceOf Φ).symm (.mk Φ i s hs))).owner _ = _
      rw [htz, Equiv.apply_symm_apply]
      exact FlagFace.eqOn_owner i s hs hzs.1
    · rintro ⟨n', w'⟩ ⟨t', ht', he⟩
      have he' : Φ (faceOf Φ w'.down.1).owner (stdSimplex.map (emb w') t') = Φ i z :=
        congrArg Subtype.val he
      have hz' := h.coord_eq _ _ _ (stdSimplex.map (emb w') t').2 _ hz he'
      have hzw : z ∈ openSimplex (faceOf Φ w'.down.1).labels := hz' ▸ hopen w' t' ht'
      have hl' : (faceOf Φ w'.down.1).labels = s := eq_of_mem_openSimplex hzw hzs
      obtain rfl : n' = s.card - 1 := by
        have := w'.down.2
        rw [hl'] at this
        omega
      refine congrArg (Sigma.mk _) (ULift.ext _ _ (Subtype.ext ?_))
      rw [← Equiv.symm_apply_apply (faceOf Φ) w'.down.1, ← FlagFace.mk_owner (faceOf Φ w'.down.1)]
      exact congrArg _ (Quotient.sound ⟨Subtype.ext hl', h.eqOn _ _ _ _ hzw (hz' ▸ he')⟩)
  refine ⟨⟨S, char, fun n w t _ t' _ he => ?_, hcov, fun n w i => ?_, fun A => ?_⟩,
    fun n w => ⟨_, emb w, fun t => rfl⟩⟩
  · have := h.coord_eq _ _ _ (stdSimplex.map (emb w) t).2 _ (stdSimplex.map (emb w) t').2
      (congrArg Subtype.val he)
    exact Subtype.ext (funext fun a =>
      (hpos w t a).symm.trans ((congrFun this _).trans (hpos w t' a)))
  · let e := (Fin.succAboveEmb i).trans (emb w)
    let s := Finset.univ.map e
    have hs : s.Nonempty := Finset.univ_nonempty.map
    let j := (faceOf Φ w.down.1).owner
    have hl : (faceOf Φ ((faceOf Φ).symm (.mk Φ j s hs))).labels = s := by
      rw [Equiv.apply_symm_apply, FlagFace.labels_mk]
    let w' : S n := ⟨_, (congrArg Finset.card hl).trans (by simp [s])⟩
    have he : e = emb w' := DFunLike.coe_injective (Finset.orderEmbOfFin_unique w'.down.2
      (fun a => hl.symm ▸ Finset.mem_map_of_mem e (Finset.mem_univ a))
      ((Finset.orderEmbOfFin _ w.down.2).strictMono.comp (Fin.strictMono_succAbove i)))
    refine ⟨w', fun t => Subtype.ext ?_⟩
    change Φ j _ = Φ (faceOf Φ ((faceOf Φ).symm (.mk Φ j s hs))).owner _
    rw [stdSimplex.map_comp_apply, ← he, Equiv.apply_symm_apply]
    refine (FlagFace.eqOn_owner j s hs ?_).symm
    change (stdSimplex.map e t : κ → ℝ) ∈ closedSimplex s
    rw [coe_map_eq_extend]
    exact extend_mem_closedSimplex e ⟨t.2, fun a ha => absurd (Finset.mem_univ a) ha⟩
  · have : Finite (Σ n, S n) := .of_injective (fun p => p.2.down.1) fun
      | ⟨n, ⟨w, hw⟩⟩, ⟨m, ⟨_, hw'⟩⟩, rfl => by
        obtain rfl : n = m := by simpa using hw.symm.trans hw'
        rfl
    refine ⟨fun hA n w => hA.preimage (char n w).continuous, fun hA => ?_⟩
    have hA' : Aᶜ = ⋃ p : Σ n, S n, char p.1 p.2 '' (char p.1 p.2 ⁻¹' Aᶜ) := by
      refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun p => image_preimage_subset _ _)
      obtain ⟨p, ⟨t, -, rfl⟩, -⟩ := hcov x
      exact mem_iUnion.2 ⟨p, t, hx, rfl⟩
    rw [← isClosed_compl_iff, hA']
    exact isClosed_iUnion_of_finite fun p =>
      ((hA p.1 p.2).isClosed_compl.isCompact.image (char p.1 p.2).continuous).isClosed

/-- **The triangulation of a flag family is the barycentric subdivision** of every Δ-complex
structure whose simplices are faces of the simplices of the family. -/
theorem isBarycentricSubdivision_triangulation [DecidableEq κ] (h : IsFlagFamily Φ)
    (hK : ⋃ i, Φ i '' stdSimplex ℝ κ = K) {D : DeltaComplexStructure K}
    (hD : ∀ (n : ℕ) (α : D.simplex n), ∃ (i : ι) (e : Fin (n + 1) ↪ κ),
      ∀ t, (D.charMap n α t : Y) = Φ i (stdSimplex.map e t)) :
    IsBarycentricSubdivision D (Triangulation.equiv (h.triangulation hK)) := by
  intro n α
  obtain ⟨i, e, he⟩ := hD n α
  let face (s : Finset (Fin (n + 1))) (hs : s.Nonempty) : FlagFace Φ := .mk Φ i (s.map e) hs.map
  let v (s : Finset (Fin (n + 1))) : Fin (numFlagFaces Φ) :=
    if hs : s.Nonempty then (faceOf Φ).symm (face s hs) else
      (faceOf Φ).symm (face Finset.univ Finset.univ_nonempty)
  refine ⟨v, fun t j => ?_⟩
  obtain ⟨c, hc, hct⟩ := exists_weights t
  simp only [hc.coordinate_eq]
  have hne {s} (hs : c s ≠ 0) : s.Nonempty := hc.support_mem.2.1 s (Finsupp.mem_support_iff.2 hs)
  have hv {s} (hs : s.Nonempty) : faceOf Φ (v s) = face s hs := by
    simp only [v, dif_pos hs, Equiv.apply_symm_apply]
  let x (j : Fin (numFlagFaces Φ)) : ℝ := ∑ s with v s = j, c s
  have hx {j} (hj : x j ≠ 0) : ∃ s, c s ≠ 0 ∧ v s = j := by
    obtain ⟨s, hs, hs0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    exact ⟨s, hs0, (Finset.mem_filter.1 hs).2⟩
  have hx1 : ∑ j, x j = 1 := by
    rw [Finset.sum_fiberwise, ← hc.sum_eq_one]
    exact (Finset.sum_subset (Finset.subset_univ _) fun s _ hs =>
      Finsupp.notMem_support_iff.1 hs).symm
  have hxR : x ∈ geometricRealization (flagComplex Φ) := by
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx1.trans_ne one_ne_zero)
    refine mem_iUnion₂.2 ⟨Finset.univ.filter fun j => x j ≠ 0, ⟨⟨j, by simpa using hj⟩, ?_⟩,
      ⟨fun j => Finset.sum_nonneg fun s _ => hc.nonneg s, hx1⟩, fun j hj => by simpa using hj⟩
    rintro _ ⟨j, hj, rfl⟩ _ ⟨j', hj', rfl⟩ -
    obtain ⟨s, hs, rfl⟩ := hx (Finset.mem_filter.1 hj).2
    obtain ⟨s', hs', rfl⟩ := hx (Finset.mem_filter.1 hj').2
    rw [hv (hne hs), hv (hne hs')]
    exact (hc.support_mem.2.2.total (Finsupp.mem_support_iff.2 hs)
      (Finsupp.mem_support_iff.2 hs')).imp
        (fun h => FlagFace.mk_le_mk i _ _ (Finset.map_subset_map.2 h))
        fun h => FlagFace.mk_le_mk i _ _ (Finset.map_subset_map.2 h)
  have hval : flagRealise Φ ⟨x, hxR⟩ = Φ i (stdSimplex.map e t) := by
    rw [flagRealise_eq Φ ⟨x, hxR⟩ (i := i) (t := Finset.univ.map e) Finset.univ_nonempty.map
      fun j hj => ?_]
    · refine congrArg (Φ i) (funext fun k => ?_)
      have hk : flagCoord Φ x k = ∑ s, c s * simplexBarycentre (s.map e) k := by
        rw [flagCoord, Finset.sum_apply, ← Finset.sum_fiberwise Finset.univ v]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s hs => ?_
        rcases eq_or_ne (c s) 0 with h0 | h0
        · rw [h0, zero_mul, zero_mul]
        · rw [← (Finset.mem_filter.1 hs).2, hv (hne h0), FlagFace.labels_mk]
      rw [hk, coe_map_eq_extend]
      by_cases hke : k ∈ range e
      · obtain ⟨a, rfl⟩ := hke
        rw [e.injective.extend_apply, ← hct, Finset.sum_apply]
        exact Finset.sum_congr rfl fun s _ => by simp [simplexBarycentre]
      · rw [extend_apply' _ _ _ fun ⟨a, ha⟩ => hke ⟨a, ha⟩]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [simplexBarycentre, if_neg, mul_zero]
        exact fun hks => hke ((Finset.mem_map.1 hks).imp fun _ => And.right)
    · obtain ⟨s, hs, rfl⟩ := hx hj
      rw [hv (hne hs)]
      exact FlagFace.mk_le_mk i _ _ (Finset.map_subset_map.2 (Finset.subset_univ s))
  have key : (Triangulation.equiv (h.triangulation hK)).toHomeomorph ⟨x, hxR⟩ = D.charMap n α t :=
    Subtype.ext (hval.trans (he t).symm)
  rw [barycentricCoord, ← key, Homeomorph.symm_apply_apply]
  rfl

end Published2.Links.DeltaComplex
