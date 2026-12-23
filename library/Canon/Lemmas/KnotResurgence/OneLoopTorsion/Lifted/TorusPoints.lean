/-
Points of the chambers in the interior of triangles of a triangulation.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.TorusChambers
import Canon.Torsion.Adjoint

/-!
# Points in the interiors of triangles

Let the cusp tori be subcomplexes of a triangulation and let a chamber be chosen in each of them.
By invariance of dimension a chamber has no open set in an edge and no simplex of dimension three
in a torus, so some weights give in every chosen chamber a point inside a triangle of its torus.

* `TriangulationB.Simplex.coe_symm_toSingular`: the coordinates of a point of a simplex.
* `TuraevViro.GluedTetrahedra.exists_generic_weights`: the weights.
-/

noncomputable section

open Equiv Set Module
open scoped Classical

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {d : ℕ}

/-- **The coordinates of a point of a singular simplex of a triangulation.** -/
theorem Simplex.coe_symm_toSingular (s : T.Simplex d) (x : stdSimplex ℝ (Fin (d + 1))) :
    (∀ i, (T.toHomeomorph.symm (s.toSingular x) : Fin T.numVertices → ℝ) (s.vertex i) = x i) ∧
      ∀ v ∉ s.1, (T.toHomeomorph.symm (s.toSingular x) : Fin T.numVertices → ℝ) v = 0 := by
  have h : (T.toHomeomorph.symm (s.toSingular x) : Fin T.numVertices → ℝ) =
      stdSimplex.map s.vertex x := congrArg Subtype.val (T.toHomeomorph.symm_apply_apply _)
  rw [h, stdSimplex.map_coe]
  refine ⟨fun i => ?_, fun v hv => ?_⟩
  · simp [FunOnFinite.linearMap_apply_apply, Finset.filter_eq']
  · rw [FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun i hi =>
      absurd ((Finset.mem_filter.1 hi).2 ▸ Finset.orderEmbOfFin_mem s.1 s.2.2 i) hv

/-- A singular simplex of a triangulation is injective. -/
theorem Simplex.toSingular_injective (s : T.Simplex d) : Function.Injective s.toSingular :=
  fun x y e => stdSimplex.ext <| funext fun i => by
    rw [← (Simplex.coe_symm_toSingular T s x).1 i, ← (Simplex.coe_symm_toSingular T s y).1 i, e]

/-- A singular simplex of a triangulation runs in its carrier. -/
theorem Simplex.toSingular_mem_carrier (s : T.Simplex d) (x : stdSimplex ℝ (Fin (d + 1))) :
    s.toSingular x ∈ T.carrier s.1 :=
  ⟨T.toHomeomorph.symm (s.toSingular x),
    ⟨T.complex.realization_subset_stdSimplex (T.toHomeomorph.symm (s.toSingular x)).2,
      (Simplex.coe_symm_toSingular T s x).2⟩, T.toHomeomorph.apply_symm_apply _⟩

end TriangulationB

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] [T2Space M] (T : GluedTetrahedra M)

/-- **Weights whose points in given chambers lie inside triangles of their tori.** -/
theorem exists_generic_weights (hI : ∀ t a, T.ideal t a) (K : TriangulationB M)
    (hK : ∀ c, ∀ y ∈ T.cuspTorus c, ∃ s ∈ K.faces, K.carrier s ⊆ T.cuspTorus c ∧ y ∈ K.carrier s)
    (z : T.Cusp → T.Tet × Perm (Fin 4)) (hz : ∀ c, T.cuspAt (z c).1 ((z c).2 0) = c) :
    ∃ a : chamberTriangle, 0 < a.1.1 ∧ 0 < a.1.2 ∧ a.1.1 + 2 * a.1.2 < 1 / 3 ∧
      ∀ c, ∃ (s₀ : K.Simplex 2) (u₀ : stdSimplex ℝ (Fin 3)), K.carrier s₀.1 ⊆ T.cuspTorus c ∧
        (∀ i, 0 < u₀ i) ∧ s₀.toSingular u₀ = T.chamberPoint (z c).1 (z c).2 a ∧
          ∀ (s : K.Simplex 2) x, s.toSingular x = T.chamberPoint (z c).1 (z c).2 a →
            s = s₀ ∧ x = u₀ := by
  let g : T.Cusp → chamberTriangle → Fin K.numVertices → ℝ := fun c a =>
    K.toHomeomorph.symm (T.chamberPoint (z c).1 (z c).2 a)
  have hg : ∀ c, Continuous (g c) := fun c =>
    continuous_subtype_val.comp (K.toHomeomorph.symm.continuous.comp (map_continuous _))
  have hginj : ∀ c, Function.Injective (g c) := fun c =>
    Subtype.val_injective.comp (K.toHomeomorph.symm.injective.comp (chamberPoint_injective _ _))
  have hgmem : ∀ c a, g c a ∈ stdSimplex ℝ (Fin K.numVertices) := fun c a =>
    K.complex.realization_subset_stdSimplex (K.toHomeomorph.symm _).2
  let B : T.Cusp × Finset (Fin K.numVertices) → Set (ℝ × ℝ) := fun i =>
    if i.2.card ≤ 2 then Subtype.val '' {a | ∀ v ∉ i.2, g i.1 a v = 0} else ∅
  have hBc : ∀ i, IsClosed (B i) := fun i => by
    by_cases hi : i.2.card ≤ 2
    · simp only [B, if_pos hi]
      refine IsClosed.isClosedMap_subtype_val ?_ _ ?_
      · simp only [chamberTriangle, Set.ofPred_and]
        exact (isClosed_le continuous_const continuous_fst).inter
          ((isClosed_le continuous_const continuous_snd).inter
            (isClosed_le (by fun_prop) continuous_const))
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun v => isClosed_iInter fun _ =>
          isClosed_eq ((continuous_apply v).comp (hg i.1)) continuous_const
    · simp only [B, if_neg hi, isClosed_empty]
  have hBi : ∀ i, interior (B i) = ∅ := fun i => by
    by_contra hne
    by_cases hi : i.2.card ≤ 2
    swap; · exact hne (by simp [B, hi])
    obtain ⟨c, e⟩ := i
    replace hi : e.card ≤ 2 := hi
    simp only [B, if_pos hi] at hne
    set S := Subtype.val '' {a : chamberTriangle | ∀ v ∉ e, g c a v = 0}
    obtain ⟨b₀, hb₀⟩ := Set.nonempty_iff_ne_empty.2 hne
    obtain ⟨a₀, ha₀, rfl⟩ := interior_subset hb₀
    obtain ⟨v, hv⟩ : e.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      have h1 := (hgmem c a₀).2
      rw [Finset.sum_eq_zero fun v _ => ha₀ v (by simp [he])] at h1
      exact zero_ne_one h1
    let F : ℝ × ℝ → ℝ := fun b => if hb : b ∈ chamberTriangle then g c ⟨b, hb⟩ v else 0
    have hmem : ∀ {b}, b ∈ interior S → ∃ a : chamberTriangle,
        a.1 = b ∧ (∀ u ∉ e, g c a u = 0) ∧ F b = g c a v := fun {b} hb => by
      obtain ⟨a, ha, rfl⟩ := interior_subset hb
      exact ⟨a, rfl, ha, dif_pos a.2⟩
    have hFc : ContinuousOn F (interior S) := by
      refine ContinuousOn.mono ?_ fun b hb => (hmem hb).choose_spec.1 ▸ (hmem hb).choose.2
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((continuous_apply v).comp (hg c)).congr fun a => by
        simp [F, a.2]
    have hFi : InjOn F (interior S) := fun b hb b' hb' he => by
      obtain ⟨a, rfl, ha, hF⟩ := hmem hb
      obtain ⟨a', rfl, ha', hF'⟩ := hmem hb'
      rw [hF, hF'] at he
      refine congrArg Subtype.val (hginj c (funext fun u => ?_))
      by_cases hu : u ∈ e
      · rcases eq_or_ne u v with rfl | huv
        · exact he
        · have hpair : ∀ a : chamberTriangle, (∀ u ∉ e, g c a u = 0) →
              g c a v + g c a u = 1 := fun a ha => by
            rw [← (hgmem c a).2]
            refine (Finset.sum_pair huv.symm).symm.trans
              (Finset.sum_subset (by simp) fun w _ hw => ?_)
            refine ha w fun hwe => ?_
            have hle : ({v, u, w} : Finset _).card ≤ e.card :=
              Finset.card_le_card (by simp [Finset.insert_subset_iff, hv, hu, hwe])
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
            rw [Finset.card_eq_three.2 ⟨v, u, w, huv.symm, Ne.symm hw.1, Ne.symm hw.2, rfl⟩] at hle
            omega
          linarith [hpair a ha, hpair a' ha']
      · rw [ha u hu, ha' u hu]
    have := Brouwer.finrank_le_of_continuousOn_injOn isOpen_interior ⟨_, hb₀⟩ hFc hFi
    simp [finrank_prod] at this
  have hunion : ∀ S : Finset (T.Cusp × Finset (Fin K.numVertices)),
      interior (⋃ i ∈ S, B i) = ∅ := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S _ ih =>
      rw [Finset.set_biUnion_insert, union_comm, interior_union_isClosed_of_interior_empty
        (isClosed_biUnion_finset fun i _ => hBc i) (hBi i), ih]
  let U : Set (ℝ × ℝ) := {b | 0 < b.1 ∧ 0 < b.2 ∧ b.1 + 2 * b.2 < 1 / 3}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_and]
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt (by fun_prop) continuous_const))
  obtain ⟨b, ⟨hb1, hb2, hb3⟩, hbB⟩ : ∃ b ∈ U, b ∉ ⋃ i ∈ Finset.univ, B i := by
    by_contra hne
    push Not at hne
    have h0 : ((1 / 12 : ℝ), (1 / 24 : ℝ)) ∈ U := ⟨by norm_num, by norm_num, by norm_num⟩
    have := interior_maximal hne hU h0
    rw [hunion] at this
    exact this
  let a : chamberTriangle := ⟨b, hb1.le, hb2.le, hb3.le⟩
  refine ⟨a, hb1, hb2, hb3, fun c => ?_⟩
  set y := T.chamberPoint (z c).1 (z c).2 a with hy
  have hyc : y ∈ T.cuspTorus c := by
    have := chamberPoint_mem_cuspTorus hI (z c).1 (z c).2 a
    rwa [hz c] at this
  obtain ⟨s, hs, hsc, p, ⟨-, hps⟩, hpy⟩ := hK c y hyc
  have hgp : g c a = p := congrArg Subtype.val
    ((congrArg K.toHomeomorph.symm hpy.symm).trans (K.toHomeomorph.symm_apply_apply p))
  set e : Finset (Fin K.numVertices) := {v | g c a v ≠ 0} with he
  have hes : e ⊆ s := fun v hv => by
    by_contra hvs
    exact (Finset.mem_filter.1 hv).2 (by rw [hgp]; exact hps v hvs)
  have hout : ∀ v ∉ e, g c a v = 0 := fun v hv => by simpa [he] using hv
  have hne : e.Nonempty := by
    by_contra hne
    have h1 := (hgmem c a).2
    rw [Finset.sum_eq_zero fun v _ => hout v fun hv => hne ⟨v, hv⟩] at h1
    exact zero_ne_one h1
  have hef : e ∈ K.faces := K.down_closed s hs e hes hne
  have hec : K.carrier e ⊆ T.cuspTorus c := by
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    exact hsc ⟨q, ⟨hq1, fun v hv => hq2 v fun hve => hv (hes hve)⟩, rfl⟩
  have hlow : ¬e.card ≤ 2 := fun hle => hbB <| mem_iUnion₂.2
    ⟨(c, e), Finset.mem_univ _, by simp only [B, if_pos hle]; exact ⟨a, hout, rfl⟩⟩
  have hhigh : ¬4 ≤ e.card := fun hle => by
    obtain ⟨k, hk⟩ : ∃ k : Fin 4 → Fin K.numVertices, Function.Injective k ∧ ∀ i, k i ∈ e := by
      obtain ⟨e', he', hcard⟩ := Finset.exists_subset_card_eq hle
      exact ⟨e'.orderEmbOfFin hcard, (e'.orderEmbOfFin hcard).injective,
        fun i => he' (Finset.orderEmbOfFin_mem e' hcard i)⟩
    let q : (Fin 3 → ℝ) → Fin K.numVertices → ℝ := fun w => g c a +
      ∑ i, w i • (Pi.single (k i.castSucc) 1 - Pi.single (k 3) 1 : Fin K.numVertices → ℝ)
    have hq : Continuous q := by fun_prop
    have hqk : ∀ w (i : Fin 3), q w (k i.castSucc) = g c a (k i.castSucc) + w i := fun w i => by
      have h3 : k i.castSucc ≠ k 3 := hk.1.ne (Fin.castSucc_ne_last i)
      simp only [q, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
        Pi.single_eq_of_ne h3, sub_zero, smul_eq_mul, add_right_inj]
      rw [Finset.sum_eq_single i (fun j _ hj => by
        rw [Pi.single_eq_of_ne (hk.1.ne (by simpa using Ne.symm hj)), mul_zero]) (by simp)]
      simp
    have hqe : ∀ w, ∀ v ∉ e, q w v = 0 := fun w v hv => by
      have hv' : ∀ i, v ≠ k i := fun i e' => hv (e' ▸ hk.2 i)
      simp [q, hout v hv, Pi.single_eq_of_ne (hv' _)]
    let Z : Set (Fin 3 → ℝ) := {w | ∀ i, 0 < q w (k i)}
    have hZ : IsOpen Z := by
      simp only [Z, Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const ((continuous_apply _).comp hq)
    have hq0 : q 0 = g c a := by simp [q]
    have h0Z : (0 : Fin 3 → ℝ) ∈ Z := fun i => by
      rw [hq0]
      exact lt_of_le_of_ne ((hgmem c a).1 _) (Ne.symm (Finset.mem_filter.1 (hk.2 i)).2)
    have hqF : ∀ w ∈ Z, q w ∈ AbstractSimplicialComplex.closedFace e := fun w hw => by
      refine ⟨⟨fun v => ?_, ?_⟩, hqe w⟩
      · by_cases hvk : ∃ i, k i = v
        · obtain ⟨i, rfl⟩ := hvk
          exact (hw i).le
        · push Not at hvk
          simp [q, (hgmem c a).1 v, Pi.single_eq_of_ne (Ne.symm (hvk _))]
      · simp only [q, Pi.add_apply, Finset.sum_add_distrib, (hgmem c a).2, Finset.sum_apply,
          Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        simp [← Finset.mul_sum, Finset.sum_sub_distrib]
    let σ : C(Z, M) := ⟨fun w => K.toHomeomorph ⟨q w, mem_iUnion₂.2 ⟨e, hef, hqF w.1 w.2⟩⟩,
      K.toHomeomorph.continuous.comp
        ((hq.comp continuous_subtype_val).subtype_mk _)⟩
    have hσc : ∀ w, σ w ∈ T.cuspTorus c := fun w => hec ⟨_, hqF w.1 w.2, rfl⟩
    have hσ0 : σ ⟨0, h0Z⟩ = y := by
      refine (congrArg K.toHomeomorph (Subtype.ext ?_)).trans
        (K.toHomeomorph.apply_symm_apply y)
      exact hq0
    let W : Set (Fin 3 → ℝ) := Subtype.val '' (σ ⁻¹' T.openChamber (z c).1 (z c).2)
    have hW : IsOpen W := hZ.isOpenMap_subtype_val _
      (isOpen_preimage_openChamber hI σ hσc _ _).1
    have hWne : W.Nonempty := ⟨0, ⟨0, h0Z⟩, by
      show σ ⟨0, h0Z⟩ ∈ T.openChamber _ _
      rw [hσ0, hy]
      refine ⟨fun j => ?_, _, isSorted_shapePoint a.2 _, rfl⟩
      rw [cellWeight_chamberPoint]
      fin_cases j <;> simp [a] <;> linarith, rfl⟩
    let F : (Fin 3 → ℝ) → ℝ × ℝ := fun w => if hw : w ∈ Z then T.chamberCoord (σ ⟨w, hw⟩) else 0
    have hFc : ContinuousOn F W := by
      refine ContinuousOn.mono ?_ (fun w ⟨w', _, e'⟩ => e' ▸ w'.2 : W ⊆ Z)
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((T.continuous_chamberCoord).comp σ.continuous).congr fun w => by
        simp [F, w.2]
    have hFi : InjOn F W := by
      rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ hF
      simp only [F, dif_pos w.2, dif_pos w'.2] at hF
      obtain ⟨b, hb, hby⟩ := chamberPoint_chamberCoord hI (hσc w) hw
      obtain ⟨b', hb', hby'⟩ := chamberPoint_chamberCoord hI (hσc w') hw'
      obtain rfl : b = b' := Subtype.ext (hb.trans (hF.trans hb'.symm))
      have hqq := congrArg Subtype.val (K.toHomeomorph.injective (hby.symm.trans hby'))
      funext i
      have := congrFun hqq (k i.castSucc)
      simp only [hqk] at this
      linarith
    have := Brouwer.finrank_le_of_continuousOn_injOn hW hWne hFc hFi
    simp [finrank_prod] at this
  have hcard : e.card = 2 + 1 := by omega
  let s₀ : K.Simplex 2 := ⟨e, hef, hcard⟩
  let u₀ : stdSimplex ℝ (Fin 3) := ⟨fun i => g c a (s₀.vertex i), fun i => (hgmem c a).1 _, by
    rw [← (hgmem c a).2, ← Finset.sum_subset (Finset.subset_univ e) fun v _ hv => hout v hv]
    exact Finset.sum_bij (fun i _ => s₀.vertex i) (fun i _ => Finset.orderEmbOfFin_mem _ _ i)
      (fun i _ j _ h => s₀.vertex.injective h)
      (fun v hv => by
        obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin e hcard).symm.subset hv
        exact ⟨i, Finset.mem_univ _, hi⟩) fun i _ => rfl⟩
  have hsing : s₀.toSingular u₀ = y := by
    refine K.toHomeomorph.symm.injective (Subtype.ext (funext fun v => ?_))
    by_cases hv : v ∈ e
    · obtain ⟨i, rfl⟩ := (Finset.range_orderEmbOfFin e hcard).symm.subset hv
      exact (TriangulationB.Simplex.coe_symm_toSingular K s₀ u₀).1 i
    · exact ((TriangulationB.Simplex.coe_symm_toSingular K s₀ u₀).2 v hv).trans (hout v hv).symm
  refine ⟨s₀, u₀, hec, fun i => lt_of_le_of_ne ((hgmem c a).1 _)
    (Ne.symm (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem e hcard i)).2), hsing,
    fun s' x hx => ?_⟩
  obtain rfl : s' = s₀ := by
    refine Subtype.ext (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_).symm
    · by_contra hvs
      refine (Finset.mem_filter.1 hv).2 ?_
      show (K.toHomeomorph.symm y : Fin K.numVertices → ℝ) v = 0
      rw [← hx]
      exact (TriangulationB.Simplex.coe_symm_toSingular K s' x).2 v hvs
    · rw [s'.2.2]
      exact hcard.ge
  exact ⟨rfl, TriangulationB.Simplex.toSingular_injective K _ (hx.trans hsing.symm)⟩

end TuraevViro.GluedTetrahedra

end
