/-
Surfaces which move inside a neck only, over all links which are the same there.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Tubes.OuterNumbers
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Letters

/-!
# Common coefficients

All links on a ground are the same over its region.  A surface which moves inside a neck over the
region only acts by a combination of the maps of the neck.  The coefficients are the same for all
links on the ground.

## Main result

* `FurtherProofs.Orbifold.Ground.LinkSlice.exists_common_coefficients`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.Ground.LinkSlice

open OrbifoldSpace SkeinTriangle

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {G : Ground Y}

section

variable {E₀ E₁ E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)} {w : ℝ × Y → ℝ}

/-- A surface which is the same as `E₀` where `w` is small has equations which are those of `E₀`
there. -/
private theorem exists_agreeSet (hw : Continuous w)
    (h0 : ∀ p, w p < 1 → (p ∈ E₁.zeros ↔ p ∈ E₀.zeros))
    (h1 : ∀ p, -(1 / 4) < w p → w p < 1 → p ∈ E₁.agreeSet E₀) :
    ∃ E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y), E.zeros = E₁.zeros ∧
      {p | 0 ≤ w p} ⊆ E₁.agreeSet E ∧ {p | w p ≤ 1 / 2} ⊆ E₀.agreeSet E := by
  obtain ⟨E, hE, h2⟩ := ConeStructure.exists_agreeSet E₁.isSubmanifoldAt (κ := Bool)
    (C := fun b => cond b E₁ E₀) (A := fun b => cond b {p | 0 ≤ w p} {p | w p ≤ 1 / 2})
    (O := fun b => cond b {p | -(1 / 4) < w p} {p | w p < 1})
    (Bool.rec (isClosed_le hw continuous_const) (isClosed_le continuous_const hw))
    (Bool.rec (isOpen_lt hw continuous_const) (isOpen_lt continuous_const hw))
    (Bool.rec (fun p (hp : w p ≤ 1 / 2) => show w p < 1 by linarith)
      fun p (hp : 0 ≤ w p) => show -(1 / 4) < w p by linarith)
    (Bool.rec h0 fun _ _ => .rfl)
    (by
      rintro (_ | _) (_ | _) h p hp
      exacts [(h rfl).elim, ConeStructure.agreeSet_comm.le (h1 p hp.2 hp.1), h1 p hp.1 hp.2,
        (h rfl).elim])
    (by
      have h3 : ⋃ b, cond b {p | 0 ≤ w p} {p | w p ≤ 1 / 2} = univ := eq_univ_of_forall fun p => by
        rcases le_or_gt 0 (w p) with h3 | h3
        exacts [mem_iUnion.2 ⟨true, h3⟩, mem_iUnion.2 ⟨false, show w p ≤ 1 / 2 by linarith⟩]
      rw [h3, interior_univ, compl_univ]
      exact isCompact_empty)
  exact ⟨E, hE, h2 true, h2 false⟩

variable {T₀ : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold E₀) 4}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold E) 4}
  {F₀ : QuaternionBundle T₀} {F : QuaternionBundle T} {N J : FloerSlice}
  {L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J)}
  {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space)}
  {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The part of a surface inside a neck** is the same for another surface which is the same there.
Near the neck the metrics are the same. -/
private theorem isCore_of_agreesAt (hF₀ : G.IsTotal F₀) (hF : G.IsTotal F) (hw : Continuous w)
    (hE : {p | w p < 1 / 2} ⊆ E₀.agreeSet E)
    (hT : ∀ p, w p < 1 / 2 → 0 < w p → T₀.AgreesAt T (ConeManifold.change E₀ E) p)
    {g : ℝ × N.Space → ℝ × Y} (hg : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y, w (g (c (t, y))) = t)
    (hL : L.IsCore F₀ {p | w p < 1 / 2} g c n) : L.IsCore F {p | w p < 1 / 2} g c n := by
  let q : ConeManifold E₀ ≃ₜ ℝ × Y := Homeomorph.refl (ℝ × Y)
  have hU : IsOpen {p | w p < 1 / 2} := isOpen_lt hw continuous_const
  let j : OpenPartialHomeomorph (ConeManifold E₀) (ConeManifold E) := E.part q hU
  have hj : j.source = {p | w p < 1 / 2} := univ_inter _
  have h0 (y : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold E₀)) (hy : y ∈ regular) :
      0 < (T₀.cover.derivMatrix G.base.cylinder (q ∘ proj) y).det := hF₀.isPositiveOver y hy
  have h1 : T₀.IsPositive T j := hF.isPositiveOver.isPositive_part h0 hU
    fun x hx => ConeManifold.isLocalDiffeomorphAt_change (hE hx)
  have h2 : G.KeepsCore j := ⟨fun _ h => h, fun _ _ => ⟨id, contDiff_id, fun t => by
    rw [deriv_id]
    exact one_pos, .of_forall fun _ => rfl⟩⟩
  have h3 : T₀.IsIdentification T (j.restrOpen {p | 0 < w p} (isOpen_lt continuous_const hw)) :=
    .of_forall fun x hx => hT x (hj.le hx.1) hx.2
  obtain ⟨V, hV, hVj, -, hVO⟩ := hF₀.exists_isCovered hF h1 h2 (Q := Empty) (N := fun q => q.elim)
    (c := fun q => q.elim) (d := fun q => q.elim) (fun q => q.elim) (fun q => q.elim)
    (fun q => q.elim) (fun q => q.elim) (O := {p | 0 < w p}) (fun x hx hxj => by
      obtain ⟨e, he⟩ := h3 x ⟨hxj, hx⟩
      exact ⟨e, he.toIsLift.congr fun y hy => ⟨(he.proj_mem_source hy).1, rfl⟩,
        he.derivMatrix_eq_one ▸ .one⟩) fun q => q.elim
  have h4 : j '' {p | w p < 1 / 2} = {p | w p < 1 / 2} := image_id _
  have h5 {t : ℝ} (ht : 1 < t) (y : J.Space) :
      V (g (c (1 / 2 + -(1 + t)⁻¹ / 8, y))) = .refl ℝ ℍ[ℝ] := by
    have h5 := hg _ (mem_lateHalf ht) y
    have h6 := inv_pos.2 (show 0 < 1 + t by linarith)
    have h7 := inv_lt_one_of_one_lt₀ (show 1 < 1 + t by linarith)
    exact hVO _ (show 0 < w _ by rw [h5]; linarith) (hj.ge (show w _ < 1 / 2 by rw [h5]; linarith))
  obtain ⟨a, S, hL⟩ := hL
  exact ⟨_, _, (h4 ▸ hL.trans h1 hV hVj hj.ge).of_eqOn (Sum.rec (fun k => k.elim) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ _ _ => rfl) (Sum.rec (fun k => k.elim) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ p _ hp => congrArg (LinearIsometryEquiv.trans _) (h5 hp _))⟩

end

variable {K₀ : G.LinkSlice FloerSlice} {J : FloerSlice}
  {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × K₀.slice.Space)}
  {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ × K₀.slice.Space → ℝ} {β δ : ℝ}
  {A : Set K₀.slice.Space} {W : Set Y} {hW : IsOpen W} {hGW : G.core ⊆ W}

section

variable {K : (K₀.ground hW hGW).LinkSlice FloerSlice}

/-- The copy of a neck in the cylinder over another link. -/
private theorem copyLevel_eq (hAW : A ⊆ K₀.point ⁻¹' W) (hf : ∀ t, ∀ z ∉ A, 1 ≤ f (t, z))
    (p : ℝ × Y) : copyLevel ((K₀.self hW hGW).toSlice K) f (p.1, K.point.symm p.2) =
      min (f (p.1, K₀.point.symm p.2)) 1 := by
  have h1 := K₀.point.apply_symm_apply p.2
  by_cases hp : p.2 ∈ W
  · have h2 : (K₀.self hW hGW).toSlice K (K₀.point.symm p.2) = K.point.symm p.2 :=
      congrArg K.point.symm h1
    rw [← h2]
    exact copyLevel_apply (κ := (K₀.self hW hGW).toSlice K)
      ⟨trivial, (congrArg (· ∈ W) h1).mpr hp⟩ p.1
  · rw [min_eq_right (hf _ _ fun h2 => hp ((congrArg (· ∈ W) h1).mp (hAW h2)))]
    refine if_neg fun h2 => hp ?_
    have h3 := ((K₀.self hW hGW).toSlice K).right_inv h2
    exact K.point.symm.injective h3 ▸ (((K₀.self hW hGW).toSlice K).map_target h2).2

variable {w : ℝ × Y → ℝ} {E₀ E₁ E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}

/-- Equations of a surface over another link, which are the same inside a neck. -/
private theorem exists_stillSet (hw : Continuous w) (hwW : ∀ p, w p < 1 → p.2 ∈ W)
    (hE₀ : univ ×ˢ closure G.region ⊆ G.link.stillSet E₀)
    (hE₁ : univ ×ˢ closure G.region ⊆ G.link.stillSet E₁)
    (hKE₀ : ∀ p, -(1 / 4) ≤ w p → p ∈ K₀.link.stillSet E₀)
    (hKE₁ : ∀ p, -(1 / 4) ≤ w p → p ∈ K.link.stillSet E₁)
    (h0 : ∀ p, w p < 1 → (p ∈ E₁.zeros ↔ p ∈ E₀.zeros)) :
    ∃ E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y), E.zeros = E₁.zeros ∧
      univ ×ˢ closure G.region ⊆ G.link.stillSet E ∧ {p | 0 ≤ w p} ⊆ K.link.stillSet E ∧
        {p | w p ≤ 1 / 2} ⊆ E₀.agreeSet E := by
  obtain ⟨E, hE, h1, h2⟩ := exists_agreeSet hw h0 fun p hp hp' => by
    obtain ⟨k, l, hk, hl, h2⟩ := K.subset_agreeSet (subset_closure (hwW p hp'))
    have h3 : p ∈ E₁.agreeSet (K.link.comap contMDiff_snd surjective_mfderiv_snd) :=
      ConeStructure.agreeSet_comm.le (hKE₁ p hp.le)
    exact ConeStructure.mem_agreeSet_trans h3 (ConeStructure.mem_agreeSet_trans
      (C' := K₀.link.comap contMDiff_snd surjective_mfderiv_snd)
      ⟨l, k, hl, hk, h2.symm.comp (φ := (Prod.snd : ℝ × Y → Y)) contMDiff_snd⟩ (hKE₀ p hp.le))
  refine ⟨E, hE, fun p hp => ?_, fun p (hp : 0 ≤ w p) =>
    ConeStructure.mem_stillSet_trans (hKE₁ p (by linarith)) (h1 hp), h2⟩
  rcases le_total 0 (w p) with h3 | h3
  exacts [ConeStructure.mem_stillSet_trans (hE₁ hp) (h1 h3),
    ConeStructure.mem_stillSet_trans (hE₀ hp) (h2 (show w p ≤ 1 / 2 by linarith))]

/-- The metrics of two surfaces are the same where both are those of the links. -/
private theorem agreesAt_change
    {T₀ : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold E₀) 4}
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold E) 4} {p : ℝ × Y}
    (hp : p.2 ∈ W) (h₀ : K₀.slice.frame.cylinder.AgreesAt T₀ (Prod.map id K₀.point)
      (p.1, K₀.point.symm p.2)) (h : K.slice.frame.cylinder.AgreesAt T (Prod.map id K.point)
        (p.1, K.point.symm p.2)) : T₀.AgreesAt T (ConeManifold.change E₀ E) p := by
  have h1 := K₀.point.apply_symm_apply p.2
  let q : ℝ × K₀.slice.Space ≃ₜ ConeManifold E₀ := (Homeomorph.refl ℝ).prodCongr K₀.point
  have hq : q (p.1, K₀.point.symm p.2) = p := Prod.ext rfl h1
  have h2 : T₀.AgreesAt K₀.slice.frame.cylinder q.symm p :=
    hq ▸ MetricFrame.AgreesAt.symm (q := q) h₀
  have h3 : K₀.slice.frame.cylinder.AgreesAt K.slice.frame.cylinder
      (Prod.map id fun z => K.point.symm (K₀.point z)) (q.symm p) :=
    (K.agreesAt (x := K₀.point.symm p.2) ((congrArg (· ∈ W) h1).mpr hp)).1.prodMap p.1
  have h4 : Prod.map id (fun z => K.point.symm (K₀.point z)) (q.symm p) =
      (p.1, K.point.symm p.2) := congrArg (fun y => (p.1, K.point.symm y)) h1
  have h5 : K₀.slice.frame.cylinder.AgreesAt T
      (Prod.map id K.point ∘ Prod.map id fun z => K.point.symm (K₀.point z)) (q.symm p) :=
    MetricFrame.AgreesAt.comp (h4.symm ▸ h) h3
  exact (h5.comp (T'' := T₀) h2).congr (.of_forall fun x => Prod.ext rfl
    ((K.point.apply_symm_apply _).trans (K₀.point.apply_symm_apply _)).symm)

/-- **A surface over another link** which is the same inside a neck acts by the same combination. -/
private theorem givesMap_toGround [ConnectedSpace Y] (hR : G.region ⊆ W)
    (h : IsInnerNeck K₀.slice J c n f β δ) (hJ : J.IsEven) (hA : IsCompact A)
    (hAW : A ⊆ K₀.point ⁻¹' W) (hf : ∀ t, ∀ z ∉ A, 1 ≤ f (t, z)) {a b : ℝ} (ha : a ≤ -β)
    (hb : β ≤ b) {D₀ D : Set (ℝ × Y)} (hD₀ : ∀ t ∈ Icc a b, ∀ y, -(1 / 2) < f (t, y) →
      ((t, K₀.point y) ∈ D₀ ↔ K₀.point y ∈ K₀.link.zeros))
    (hED₀ : ∀ p, p.1 ∈ Icc a b → (p ∈ E₀.zeros ↔ p ∈ D₀))
    (hE₀ : univ ×ˢ closure G.region ⊆ G.link.stillSet E₀)
    (hKE₀ : {p | -(1 / 4) ≤ f (p.1, K₀.point.symm p.2)} ⊆ K₀.link.stillSet E₀)
    {T₀ : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold E₀) 4}
    {F₀ : QuaternionBundle T₀} (hF₀ : G.IsTotal F₀)
    (hT₀ : ∀ p, 0 ≤ f p → K₀.slice.frame.cylinder.AgreesAt T₀ (Prod.map id K₀.point) p)
    {L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J)}
    (hL : L.IsCore F₀ ({p | f (p.1, K₀.point.symm p.2) < 1 / 2} : Set (ℝ × Y))
      (Prod.map id K₀.point) c n) {m} (hm : (toGround hR K).IsMap (toGround hR K) D a b m)
    (hDD₀ : ∀ t ∈ Icc a b, ∀ y ∈ W, (t, y) ∈ D ↔ (t, y) ∈ D₀)
    (hDK : ∀ t ∈ Icc a b, ∀ y ∉ W, (t, y) ∈ D ↔ y ∈ K.link.zeros) :
    L.GivesMap (c.trans ((OpenPartialHomeomorph.refl ℝ).prod ((K₀.self hW hGW).toSlice K))) n
      (copyLevel ((K₀.self hW hGW).toSlice K) f) β m := by
  let w (p : ℝ × Y) : ℝ := f (p.1, K₀.point.symm p.2)
  have hw : Continuous w :=
    h.continuous.comp (continuous_fst.prodMk (K₀.point.symm.continuous.comp continuous_snd))
  have hwW (p : ℝ × Y) (hp : w p < 1) : p.2 ∈ W := by
    by_contra h1
    refine (hf p.1 (K₀.point.symm p.2) fun h2 => h1 ?_).not_gt hp
    simpa using hAW h2
  have hwβ {p : ℝ × Y} (hp : w p < 1) : p.1 ∈ Icc a b := by
    have h1 := abs_lt.1 (h.abs_fst_lt (p.1, K₀.point.symm p.2) hp)
    exact ⟨by linarith, by linarith⟩
  let κ := (K₀.self hW hGW).toSlice K
  have h1 := h.copy hA ((K₀.self hW hGW).isCopy K hAW) hf
  have hwκ (p : ℝ × Y) : copyLevel κ f (p.1, K.point.symm p.2) = min (w p) 1 :=
    copyLevel_eq hAW hf p
  have hwK (p : ℝ × K.slice.Space) : copyLevel κ f p = min (w (p.1, K.point p.2)) 1 :=
    (congrArg (fun z => copyLevel κ f (p.1, z)) (K.point.symm_apply_apply p.2)).symm.trans
      (hwκ (p.1, K.point p.2))
  obtain ⟨E₁, hED₁, hE₁, hKE₁⟩ := h1.exists_coneStructure (K := toGround hR K) hm
    fun t ht y hy => by
      by_cases hyW : K.point y ∈ W
      · have h3 := hD₀ t ht (K₀.point.symm (K.point y)) (lt_min_iff.1 (hwK (t, y) ▸ hy)).1
        rw [K₀.point.apply_symm_apply] at h3
        exact (hDD₀ t ht _ hyW).trans (h3.trans
          (ConeStructure.mem_zeros_iff_of_mem_agreeSet (K.subset_agreeSet (subset_closure hyW))))
      · exact hDK t ht _ hyW
  obtain ⟨E, hEE₁, hE, hKE, hE₀E⟩ := exists_stillSet hw hwW hE₀ hE₁ (fun p hp => hKE₀ hp)
    (fun p hp => hKE₁ (show -(1 / 4) ≤ copyLevel κ f (p.1, K.point.symm p.2) by
      rw [hwκ]
      exact le_min hp (by norm_num)))
    fun p hp => (hED₁ p (hwβ hp)).trans
      ((hDD₀ _ (hwβ hp) _ (hwW p hp)).trans (hED₀ p (hwβ hp)).symm)
  obtain ⟨T, F, hF, hTF⟩ := (toGround hR K).exists_isTotal hE (isClosed_le continuous_const hw) hKE
  obtain ⟨L', hL', hLm⟩ := h1.exists_isCore (K := toGround hR K) hJ hm ha hb
    (fun p hp => hEE₁ ▸ hED₁ p hp) hE (fun p hp => hKE (le_min_iff.1
      (LE.le.trans_eq hp (hwκ p))).1) hF fun p hp => hTF p (le_min_iff.1 (hp.trans_eq (hwK p))).1
  obtain ⟨a₁, S₁, hL₁⟩ := isCore_of_agreesAt hF₀ hF hw (fun p (hp : w p < 1 / 2) => hE₀E hp.le)
    (fun p hp hp' => agreesAt_change (hwW p (by linarith)) (hT₀ _ hp'.le)
      (hTF (p.1, K.point.symm p.2) (hp'.le.trans_eq
        (congrArg (fun y => w (p.1, y)) (K.point.apply_symm_apply p.2)).symm)).1)
    (fun t ht y => (congrArg (fun z => f ((c (t, y)).1, z)) (K₀.point.symm_apply_apply _)).trans
      (h.apply_neck t y ht)) hL
  have h2 : {p : ℝ × Y | copyLevel κ f (p.1, K.point.symm p.2) < 1 / 2} = {p | w p < 1 / 2} :=
    ext fun p => by
      rw [mem_ofPred, mem_ofPred, hwκ, min_lt_iff]
      exact or_iff_left (by norm_num)
  intro R r r' e
  exact hLm.of_isCore hJ hL' ⟨a₁, S₁, (h2 ▸ hL₁).of_eqOn (Sum.rec (fun k => k.elim) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ _ _ => Prod.ext rfl (K.point.apply_symm_apply _).symm)
    (Sum.rec (fun k => k.elim) fun k => k.elim) (Sum.rec (fun k => k.elim) fun _ _ _ _ => rfl)⟩

end

/-- **Common coefficients of surfaces** which move inside a neck only.  The link may be changed
outside the region `W`, over which the neck lies. -/
theorem exists_common_coefficients [ConnectedSpace Y] (hR : G.region ⊆ W)
    (h : IsInnerNeck K₀.slice J c n f β δ) (hJ : J.IsEven) (hA : IsCompact A)
    (hAW : A ⊆ K₀.point ⁻¹' W) (hf : ∀ t, ∀ z ∉ A, 1 ≤ f (t, z)) {a b : ℝ} (ha : a ≤ -β)
    (hb : β ≤ b) {D₀ : Set (ℝ × Y)} {m₀} (hm₀ : K₀.IsMap K₀ D₀ a b m₀)
    (hD₀ : ∀ t ∈ Icc a b, ∀ y, -(1 / 2) < f (t, y) →
      ((t, K₀.point y) ∈ D₀ ↔ K₀.point y ∈ K₀.link.zeros)) :
    ∃ x : J.Generator → ℤ,
      (∀ d : J.Generator → ZMod 4, J.datum.IsIndexDegree d → ∃ k, ∀ θ, x θ ≠ 0 → d θ = k) ∧
      ∀ {K : (K₀.ground hW hGW).LinkSlice FloerSlice} {e},
        (K₀.self hW hGW).IsOuterCount K c n f β e → ∀ {D : Set (ℝ × Y)} {m},
        (toGround hR K).IsMap (toGround hR K) D a b m →
        (∀ t ∈ Icc a b, ∀ y ∈ W, (t, y) ∈ D ↔ (t, y) ∈ D₀) →
        (∀ t ∈ Icc a b, ∀ y ∉ W, (t, y) ∈ D ↔ y ∈ K.link.zeros) →
        ∃ s : ℤˣ, ∀ z, m z = s • FloerSlice.homologyMap (∑ θ, x θ • outsideMatrix e θ) z := by
  obtain ⟨E₀, hED₀, hE₀, hKE₀⟩ := h.exists_coneStructure hm₀ hD₀
  have hKE : {p : ℝ × Y | 0 ≤ f (p.1, K₀.point.symm p.2)} ⊆ K₀.link.stillSet E₀ :=
    fun p (hp : 0 ≤ f (p.1, K₀.point.symm p.2)) =>
      hKE₀ (show -(1 / 4) ≤ f (p.1, K₀.point.symm p.2) by linarith)
  obtain ⟨T₀, F₀, hF₀, hT₀⟩ := K₀.exists_isTotal hE₀ (isClosed_le continuous_const
    (h.continuous.comp (continuous_fst.prodMk (K₀.point.symm.continuous.comp continuous_snd)))) hKE
  have hT₀ (p) (hp : 0 ≤ f p) := hT₀ p
    (hp.trans_eq (congrArg (fun z => f (p.1, z)) (K₀.point.symm_apply_apply p.2)).symm)
  obtain ⟨L, hL, -⟩ := h.exists_isCore hJ hm₀ ha hb hED₀ hE₀ hKE hF₀ hT₀
  obtain ⟨q, hq⟩ := Countable.exists_injective_nat (Empty ⊕ Empty)
  obtain ⟨q', hq'⟩ := Countable.exists_injective_nat (Empty ⊕ Unit)
  obtain ⟨u, hu⟩ := L.exists_isCount hq hq'
  refine ⟨fun θ => u (Sum.rec isEmptyElim isEmptyElim) (Sum.rec isEmptyElim fun _ => θ),
    fun d hd => ?_, fun {K e} ⟨R, r, r', hRo, he⟩ {D m} hm hDD₀ hDK => ?_⟩
  · obtain ⟨k, hk⟩ := hu.exists_indexDegree (δ := Sum.rec isEmptyElim isEmptyElim)
      (δ' := Sum.rec isEmptyElim fun _ => d) (Sum.rec isEmptyElim isEmptyElim)
      (Sum.rec isEmptyElim fun _ => hd)
    exact ⟨k, fun θ hθ => by simpa using hk _ _ hθ⟩
  · obtain ⟨s, rfl⟩ := givesMap_toGround hR h hJ hA hAW hf ha hb hD₀ hED₀ hE₀ hKE₀ hF₀
      (fun p hp => (hT₀ p hp).1) hL hm hDD₀ hDK hRo he hu
    exact ⟨s, fun z => rfl⟩

end FurtherProofs.Orbifold.Ground.LinkSlice
