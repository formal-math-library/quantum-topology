import Canon.Lemmas.GarsideBaxter.Polyhedron.Components

/-!
# Pushing a complex off a vertex

If the link of a vertex `v` of a finite subcomplex lies in a finitely null complex `D` all of
whose faces stay faces when `v` is added, then the subcomplex can be pushed off `v` into the
faces without `v` and finitely many faces of `D`.

* `GarsideBaxter.Polyhedron.Contracts`: a subcomplex contracts in a larger finite one.
* `GarsideBaxter.Polyhedron.isFinitelyNull_of_contracts`: finite nullity from it.
* `GarsideBaxter.Polyhedron.contracts_of_link`: the step of an induction on vertices.
-/

open Set Topology

namespace GarsideBaxter.Polyhedron

variable {V : Type*} {K L : PreAbstractSimplicialComplex V}

/-- The faces of `L` avoiding the vertex `v`. -/
def deletion (L : PreAbstractSimplicialComplex V) (v : V) : PreAbstractSimplicialComplex V where
  faces := {σ | σ ∈ L.faces ∧ v ∉ σ}
  isRelLowerSet_faces := fun _ ⟨hσ, hv⟩ => ⟨(L.isRelLowerSet_faces hσ).1, fun _ hτ hne =>
    ⟨(L.isRelLowerSet_faces hσ).2 hτ hne, fun h => hv (hτ h)⟩⟩

/-- The faces avoiding `v` that span a face with it. -/
def linkAt [DecidableEq V] (L : PreAbstractSimplicialComplex V) (v : V) :
    PreAbstractSimplicialComplex V where
  faces := {σ | σ.Nonempty ∧ v ∉ σ ∧ insert v σ ∈ L.faces}
  isRelLowerSet_faces := fun _ ⟨hne, hv, hσ⟩ => ⟨hne, fun _ hτ hne' =>
    ⟨hne', fun h => hv (hτ h), (L.isRelLowerSet_faces hσ).2 (Finset.insert_subset_insert _ hτ)
      (Finset.insert_nonempty _ _)⟩⟩

/-- The link consists of faces. -/
theorem linkAt_le [DecidableEq V] (L : PreAbstractSimplicialComplex V) (v : V) : linkAt L v ≤ L :=
  fun _ h => (L.isRelLowerSet_faces h.2.2).2 (Finset.subset_insert _ _) h.1

/-- The finite subcomplex `L` contracts inside a larger finite subcomplex of `K`. -/
def Contracts (K L : PreAbstractSimplicialComplex V) : Prop :=
  ∃ (L' : PreAbstractSimplicialComplex V) (h : L ≤ L'),
    L'.faces.Finite ∧ L' ≤ K ∧ (inclusion h).Nullhomotopic

/-- A complex with a face in which every finite subcomplex contracts is finitely null. -/
theorem isFinitelyNull_of_contracts (hne : K.faces.Nonempty)
    (h : ∀ L : PreAbstractSimplicialComplex V, L.faces.Finite → L ≤ K → Contracts K L) :
    IsFinitelyNull K := by
  refine ⟨hne, fun Z _ _ _ L hL hLK f => ?_⟩
  obtain ⟨L', hle, hfin, hL'K, hnull⟩ := h L hL hLK
  exact ⟨L', hle, hfin, hL'K, hnull.comp_left f⟩

/-- A finite subcomplex of a finitely null complex contracts in any larger complex. -/
theorem IsFinitelyNull.contracts {D : PreAbstractSimplicialComplex V} (hD : IsFinitelyNull D)
    (hDK : D ≤ K) (hL : L.faces.Finite) (hLD : L ≤ D) : Contracts K L := by
  obtain ⟨L', h, hfin, hL', hnull⟩ := hD.exists_nullhomotopic hL hLD
  exact ⟨L', h, hfin, hL'.trans hDK, hnull⟩

open scoped Classical in
/-- The point of the link under `z`: its weight at `v` dropped and the others scaled to total
one. -/
noncomputable def project (v : V) (z : V → ℝ) : V → ℝ :=
  fun w => if w = v then 0 else (1 - z v)⁻¹ * z w

/-- A point with no weight at `v` is its own projection. -/
theorem project_of_eq_zero {v : V} {z : V → ℝ} (h : z v = 0) : project v z = z := by
  funext w
  by_cases hw : w = v <;> simp [project, hw, h]

/-- Projection is continuous away from the vertex. -/
theorem continuousOn_project (v : V) : ContinuousOn (project v) {z | z v ≠ 1} := by
  refine continuousOn_pi.2 fun w => ?_
  by_cases hw : w = v <;> simp only [project, hw, ↓reduceIte]
  · exact continuousOn_const
  · exact ((continuousOn_const.sub (continuous_apply v).continuousOn).inv₀
      fun z (hz : z v ≠ 1) h => hz (sub_eq_zero.1 h).symm).mul (continuous_apply w).continuousOn

/-- The projection of a point of a simplex other than the vertex lies in the face opposite. -/
theorem project_mem_simplex [DecidableEq V] {σ : Finset V} {v : V} {z : V → ℝ}
    (hz : z ∈ simplex σ) (h : z v ≠ 1) :
    project v z ∈ simplex (σ.erase v) ∧ (σ.erase v).Nonempty := by
  have hle : z v ≤ 1 := by
    rcases em (v ∈ σ) with hv | hv
    · exact (Finset.single_le_sum (fun w _ => hz.1 w) hv).trans hz.2.2.le
    · simp [hz.2.1 v hv]
  have hlt : 0 < 1 - z v := sub_pos.2 (hle.lt_of_ne h)
  have hsum : ∑ w ∈ σ.erase v, z w = 1 - z v := by
    rcases em (v ∈ σ) with hv | hv
    · rw [Finset.sum_erase_eq_sub hv, hz.2.2]
    · rw [Finset.erase_eq_of_notMem hv, hz.2.2, hz.2.1 v hv, sub_zero]
  refine ⟨⟨fun w => ?_, fun w hw => ?_, ?_⟩, Finset.nonempty_of_sum_ne_zero (hsum ▸ hlt.ne')⟩
  · by_cases hw : w = v <;> simp only [project, hw, ↓reduceIte, le_refl]
    exact mul_nonneg (inv_nonneg.2 hlt.le) (hz.1 w)
  · by_cases hwv : w = v <;> simp only [project, hwv, ↓reduceIte]
    rw [hz.2.1 w fun h' => hw (Finset.mem_erase.2 ⟨hwv, h'⟩), mul_zero]
  · calc ∑ w ∈ σ.erase v, project v z w = ∑ w ∈ σ.erase v, (1 - z v)⁻¹ * z w :=
          Finset.sum_congr rfl fun w hw => by simp [project, (Finset.mem_erase.1 hw).1]
      _ = 1 := by rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hlt.ne']

open scoped Classical in
/-- The weight function of the slide along `Φ`: fixed away from the star of `v`, `e y` near `v`,
and `Φ` at twice the weight of `v` in between. -/
noncomputable def slideFun (v : V) {Y : Type*} (Φ : Y → ℝ → (V → ℝ) → V → ℝ) (e : Y → V → ℝ)
    (p : Y × (V → ℝ)) : V → ℝ :=
  if p.2 v = 0 then p.2 else if 1 / 2 ≤ p.2 v then e p.1 else Φ p.1 (2 * p.2 v) (project v p.2)

/-- The slide is a continuous map of the polyhedra. -/
theorem exists_slide [DecidableEq V] {L T : PreAbstractSimplicialComplex V} (hL : L.faces.Finite)
    (v : V) {Y : Type*} [TopologicalSpace Y] (hdel : deletion L v ≤ T)
    {Φ : Y → ℝ → (V → ℝ) → V → ℝ}
    (hΦ : ContinuousOn (fun q : Y × ℝ × (V → ℝ) => Φ q.1 q.2.1 q.2.2)
      {q | q.2.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.2 ∈ carrier (linkAt L v)})
    (hΦmem : ∀ y, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ carrier (linkAt L v), Φ y s p ∈ carrier T)
    (hΦ0 : ∀ y, ∀ p ∈ carrier (linkAt L v), Φ y 0 p = p)
    {e : Y → V → ℝ} (he : Continuous e) (hemem : ∀ y, e y ∈ carrier T)
    (hΦ1 : ∀ y, ∀ p ∈ carrier (linkAt L v), Φ y 1 p = e y) :
    ∃ F : C(Y × carrier L, carrier T),
      ∀ q, (F q : V → ℝ) = slideFun v Φ e (q.1, (q.2 : V → ℝ)) := by
  have hproj : ∀ z ∈ carrier L, 0 < z v → z v ≠ 1 → project v z ∈ carrier (linkAt L v) := by
    intro z hz h0 h1
    obtain ⟨σ, hσ, hzσ⟩ := mem_carrier.1 hz
    obtain ⟨hp, hne⟩ := project_mem_simplex hzσ h1
    refine mem_carrier.2 ⟨σ.erase v, ⟨hne, Finset.notMem_erase v σ, ?_⟩, hp⟩
    rwa [Finset.insert_erase (mem_of_pos hzσ h0)]
  have hmem : ∀ q : Y × carrier L, slideFun v Φ e (q.1, (q.2 : V → ℝ)) ∈ carrier T := by
    rintro ⟨y, z, hz⟩
    unfold slideFun
    split_ifs with h0 h1
    · obtain ⟨σ, hσ, hzσ, hpos⟩ := exists_support hz
      exact carrier_mono hdel
        (mem_carrier.2 ⟨σ, ⟨hσ, fun hv => (hpos v hv).ne' h0⟩, hzσ⟩)
    · exact hemem y
    · obtain ⟨σ, hσ, hzσ⟩ := mem_carrier.1 hz
      have hpos : 0 < z v := (hzσ.1 v).lt_of_ne (Ne.symm h0)
      simp only at h1
      exact hΦmem y _ ⟨by positivity, by linarith [not_le.1 h1]⟩ _
        (hproj z hz hpos (by linarith [not_le.1 h1]))
  refine ⟨⟨fun q => ⟨_, hmem q⟩, Continuous.subtype_mk ?_ _⟩, fun _ => rfl⟩
  have := hL.to_subtype
  let val : Y × carrier L → V → ℝ := fun q => (q.2 : V → ℝ)
  have hval : Continuous val := continuous_subtype_val.comp continuous_snd
  have hwt : Continuous fun q => val q v := (continuous_apply v).comp hval
  let S : Option L.faces → Set (Y × carrier L) := fun o => o.elim {q | 1 / 2 ≤ val q v}
    fun σ => {q | val q v ≤ 1 / 2} ∩ val ⁻¹' simplex (σ : Finset V)
  refine (locallyFinite_of_finite S).continuous (eq_univ_of_forall fun q => ?_) (fun o => ?_)
    fun o => ?_
  · rcases le_total (1 / 2) (val q v) with h | h
    · exact mem_iUnion.2 ⟨none, h⟩
    · obtain ⟨σ, hσ, hz⟩ := mem_carrier.1 q.2.2
      exact mem_iUnion.2 ⟨some ⟨σ, hσ⟩, h, hz⟩
  · cases o with
    | none => exact isClosed_le continuous_const hwt
    | some σ =>
      exact (isClosed_le hwt continuous_const).inter ((isCompact_simplex _).isClosed.preimage hval)
  cases o with
  | none =>
    refine (he.comp continuous_fst).continuousOn.congr fun q hq => ?_
    have hq' : 1 / 2 ≤ val q v := hq
    simp only [Function.comp_apply, slideFun]
    rw [if_neg (by linarith), if_pos hq']
  | some σ =>
    by_cases hv : v ∈ (σ : Finset V)
    · have hmaps : MapsTo (fun q => (q.1, 2 * val q v, project v (val q))) (S (some σ))
          {q : Y × ℝ × (V → ℝ) | q.2.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.2 ∈ carrier (linkAt L v)} := by
        rintro q ⟨hle, hz⟩
        have hle' : val q v ≤ 1 / 2 := hle
        have h0 : 0 ≤ val q v := hz.1 v
        obtain ⟨hp, hne⟩ := project_mem_simplex (v := v) hz (by linarith)
        exact ⟨⟨by positivity, by linarith⟩, mem_carrier.2
          ⟨_, ⟨hne, Finset.notMem_erase v _, by rw [Finset.insert_erase hv]; exact σ.2⟩, hp⟩⟩
      have hcont : ContinuousOn (fun q => (q.1, 2 * val q v, project v (val q))) (S (some σ)) :=
        continuous_fst.continuousOn.prodMk ((continuous_const.mul hwt).continuousOn.prodMk
          ((continuousOn_project v).comp hval.continuousOn fun q hq => by
            have : val q v ≤ 1 / 2 := hq.1
            change val q v ≠ 1
            linarith))
      refine (hΦ.comp hcont hmaps).congr fun q hq => ?_
      have hpl : project v (val q) ∈ carrier (linkAt L v) := (hmaps hq).2
      simp only [Function.comp_apply, slideFun]
      change (if val q v = 0 then val q else _) = _
      split_ifs with h0 h1
      · rw [show val q v = 0 from h0, mul_zero, hΦ0 _ _ hpl, project_of_eq_zero h0]
      · rw [show 2 * val q v = 1 by
          have : val q v ≤ 1 / 2 := hq.1
          have h1' : 1 / 2 ≤ val q v := h1
          linarith, hΦ1 _ _ hpl]
      · rfl
    · refine hval.continuousOn.congr fun q hq => ?_
      simp only [slideFun]
      rw [if_pos (hq.2.2.1 v hv)]

/-- One step of an induction on vertices: if the link of `v` in `L` lies in a finitely null `D`
whose faces span faces of `K` with `v`, and the faces avoiding `v` contract together with every
finite subcomplex of `D`, then `L` contracts. -/
theorem contracts_of_link [DecidableEq V] {D : PreAbstractSimplicialComplex V}
    (hL : L.faces.Finite) (hLK : L ≤ K) (v : V) (hv : {v} ∈ K.faces) (hD : IsFinitelyNull D)
    (hcone : ∀ σ ∈ D.faces, insert v σ ∈ K.faces) (hlink : linkAt L v ≤ D)
    (ih : ∀ N : PreAbstractSimplicialComplex V, N.faces.Finite → N ≤ D → N.faces.Nonempty →
      Contracts K (deletion L v ⊔ N)) : Contracts K L := by
  classical
  obtain ⟨N, hN, hNfin, hND, c, ⟨H⟩⟩ := hD.exists_nullhomotopic (hL.subset (linkAt_le L v)) hlink
  obtain ⟨σc, hσc, hc⟩ := mem_carrier.1 c.2
  let L₁ := deletion L v ⊔ N
  obtain ⟨L₂, hL₁₂, hL₂fin, hL₂K, hnull⟩ := ih N hNfin hND ⟨σc, hσc⟩
  let C := generated (insert {v} (insert v '' N.faces))
  let T := L ⊔ L₂ ⊔ C
  have hLT : L ≤ T := le_sup_of_le_left le_sup_left
  have h₂T : L₂ ≤ T := le_sup_of_le_left le_sup_right
  have hNT : N ≤ T := (le_sup_right.trans hL₁₂).trans h₂T
  have hdelT : deletion L v ≤ T := (le_sup_left.trans hL₁₂).trans h₂T
  have hins : ∀ σ ∈ N.faces, insert v σ ∈ T.faces := fun σ hσ =>
    (le_sup_right : C ≤ T) (mem_generated (mem_insert_of_mem _ ⟨σ, hσ, rfl⟩)
      (Finset.insert_nonempty _ _))
  have hev : Pi.single v 1 ∈ carrier T := carrier_mono (le_sup_right : C ≤ T) <|
    mem_carrier.2 ⟨_, mem_generated (mem_insert _ _) (Finset.singleton_nonempty v),
      single_mem_simplex (Finset.mem_singleton_self v)⟩
  refine ⟨T, hLT, (hL.union hL₂fin).union (finite_generated ((hNfin.image _).insert _)),
    sup_le (sup_le hLK hL₂K) (generated_le (insert_subset hv ?_)), ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact hcone σ (hND hσ)
  -- the homotopy of the link, extended to all parameters
  let h : ℝ → (V → ℝ) → V → ℝ := fun s p =>
    if hp : p ∈ carrier (linkAt L v) then
      ((H (projIcc 0 1 zero_le_one s, ⟨p, hp⟩) : carrier N) : V → ℝ) else 0
  have hh : ContinuousOn (fun q : ℝ × (V → ℝ) => h q.1 q.2) {q | q.2 ∈ carrier (linkAt L v)} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun q : {q : ℝ × (V → ℝ) | q.2 ∈ carrier (linkAt L v)} =>
        ((H (projIcc 0 1 zero_le_one q.1.1, ⟨q.1.2, q.2⟩) : carrier N) : V → ℝ) :=
      continuous_subtype_val.comp <| H.continuous.comp <|
        (continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    convert this using 1
    funext q
    exact dif_pos q.2
  have hh0 : ∀ p ∈ carrier (linkAt L v), h 0 p = p := fun p hp => by
    simp only [h, dif_pos hp]
    rw [show projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) from projIcc_left _,
      H.apply_zero]
    rfl
  have hh1 : ∀ p ∈ carrier (linkAt L v), h 1 p = c := fun p hp => by
    simp only [h, dif_pos hp]
    rw [show projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) from projIcc_right _,
      H.apply_one]
    rfl
  have hhmem : ∀ s, ∀ p ∈ carrier (linkAt L v), h s p ∈ carrier N := fun s p hp => by
    simp only [h, dif_pos hp]
    exact Subtype.mem _
  -- the map off `v`, and the homotopy on the star of `v`
  obtain ⟨g, hg⟩ := exists_slide (T := L₁) hL v le_sup_left (Y := Unit)
    (Φ := fun _ s p => h s p) (e := fun _ => (c : V → ℝ))
    (hh.comp continuous_snd.continuousOn fun q hq => hq.2)
    (fun _ s _ p hp => carrier_mono le_sup_right (hhmem s p hp)) (fun _ p hp => hh0 p hp)
    continuous_const (fun _ => carrier_mono le_sup_right c.2) (fun _ p hp => hh1 p hp)
  have hmix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s', ∀ p ∈ carrier (linkAt L v),
      ∃ σ ∈ T.faces, s • Pi.single v 1 + (1 - s) • h s' p ∈ simplex σ ∧ h s' p ∈ simplex σ := by
    intro s hs s' p hp
    obtain ⟨τ, hτ, hpτ⟩ := mem_carrier.1 (hhmem s' p hp)
    exact ⟨insert v τ, hins τ hτ, convex_simplex _ (single_mem_simplex (Finset.mem_insert_self v τ))
      (simplex_mono (Finset.subset_insert v τ) hpτ) hs.1 (sub_nonneg.2 hs.2)
      (add_sub_cancel _ _), simplex_mono (Finset.subset_insert v τ) hpτ⟩
  obtain ⟨F, hF⟩ := exists_slide (T := T) hL v hdelT (Y := unitInterval)
    (Φ := fun τ s p => s • Pi.single v (1 : ℝ) + (1 - s) • h (s * τ) p)
    (e := fun _ => Pi.single v (1 : ℝ))
    ((continuous_fst.comp continuous_snd).continuousOn.smul continuousOn_const |>.add
      ((continuousOn_const.sub (continuous_fst.comp continuous_snd).continuousOn).smul
        (hh.comp ((((continuous_fst.comp continuous_snd).mul
          (continuous_subtype_val.comp continuous_fst)).prodMk
            (continuous_snd.comp continuous_snd)).continuousOn) fun q hq => hq.2)))
    (fun τ s hs p hp => by
      obtain ⟨σ, hσ, h1, -⟩ := hmix s hs (s * τ) p hp
      exact mem_carrier.2 ⟨σ, hσ, h1⟩)
    (fun τ p hp => by simp [hh0 p hp]) continuous_const (fun _ => hev) (fun τ p _ => by simp)
  let at' : unitInterval → C(carrier L, carrier L) → C(carrier L, carrier T) := fun τ i =>
    F.comp ((ContinuousMap.const _ τ).prodMk i)
  have hslide : (at' 0 (ContinuousMap.id _)).Homotopic (at' 1 (ContinuousMap.id _)) :=
    ⟨⟨F, fun _ => rfl, fun _ => rfl⟩⟩
  have hhalf : ∀ z : carrier L, ¬ 1 / 2 ≤ (z : V → ℝ) v → (z : V → ℝ) v ≠ 0 →
      2 * (z : V → ℝ) v ∈ Icc (0 : ℝ) 1 ∧ (z : V → ℝ) v ≠ 1 ∧
        ∃ σ ∈ L.faces, (z : V → ℝ) ∈ simplex σ ∧ v ∈ σ ∧
          project v (z : V → ℝ) ∈ carrier (linkAt L v) := by
    intro z h1 h0
    obtain ⟨σ, hσ, hz⟩ := mem_carrier.1 z.2
    have hpos : 0 < (z : V → ℝ) v := (hz.1 v).lt_of_ne (Ne.symm h0)
    have h1' := not_le.1 h1
    obtain ⟨hp, hne⟩ := project_mem_simplex (v := v) hz (by linarith)
    have hvσ := mem_of_pos hz hpos
    exact ⟨⟨by positivity, by linarith⟩, by linarith, σ, hσ, hz, hvσ, mem_carrier.2
      ⟨_, ⟨hne, Finset.notMem_erase v σ, by rwa [Finset.insert_erase hvσ]⟩, hp⟩⟩
  have hstart : (inclusion hLT).Homotopic (at' 0 (ContinuousMap.id _)) := by
    refine homotopic_of_face _ _ fun z => ?_
    obtain ⟨σ, hσ, hz⟩ := mem_carrier.1 z.2
    refine ⟨σ, hLT hσ, hz, ?_⟩
    change (F (0, z) : V → ℝ) ∈ simplex σ
    rw [hF, slideFun]
    split_ifs with h0 h1
    · exact hz
    · exact single_mem_simplex
        (mem_of_pos hz ((hz.1 v).lt_of_ne (Ne.symm h0)))
    · obtain ⟨hs, hne1, -, -, -, -, hp⟩ := hhalf z h1 h0
      simp only [mul_zero, Set.Icc.coe_zero, hh0 _ hp]
      exact convex_simplex σ
        (single_mem_simplex (mem_of_pos hz ((hz.1 v).lt_of_ne (Ne.symm h0))))
        (simplex_mono (Finset.erase_subset v σ) (project_mem_simplex hz hne1).1)
        hs.1 (sub_nonneg.2 hs.2) (add_sub_cancel _ _)
  have hend : (at' 1 (ContinuousMap.id _)).Homotopic
      ((inclusion (hL₁₂.trans h₂T)).comp (g.comp ((ContinuousMap.const _ ()).prodMk
        (ContinuousMap.id _)))) := by
    refine homotopic_of_face _ _ fun z => ?_
    change ∃ σ ∈ T.faces, (F (1, z) : V → ℝ) ∈ simplex σ ∧ (g ((), z) : V → ℝ) ∈ simplex σ
    rw [hF, hg, slideFun, slideFun]
    split_ifs with h0 h1
    · obtain ⟨σ, hσ, hz⟩ := mem_carrier.1 z.2
      exact ⟨σ, hLT hσ, hz, hz⟩
    · exact ⟨insert v σc, hins σc hσc, single_mem_simplex (Finset.mem_insert_self v σc),
        simplex_mono (Finset.subset_insert v σc) hc⟩
    · obtain ⟨hs, -, -, -, -, -, hp⟩ := hhalf z h1 h0
      simpa using hmix _ hs (2 * (z : V → ℝ) v) _ hp
  obtain ⟨d, hd⟩ := hnull
  refine ⟨inclusion h₂T d, ((hstart.trans hslide).trans hend).trans ?_⟩
  exact (ContinuousMap.Homotopic.refl (inclusion h₂T)).comp
    (hd.comp (ContinuousMap.Homotopic.refl (g.comp ((ContinuousMap.const _ ()).prodMk
      (ContinuousMap.id _)))))

end GarsideBaxter.Polyhedron
