import Canon.DefectTQFT.TrivialRT.PointStates
import Canon.Lemmas.DefectTQFT.TrivialRT.EndPoint
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.EndCollar
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.PlainRegion

/-!
# Bordisms around the end of a line without sheets

## Main results

* `FurtherTheory.EulerRT.reflTransGen_of_iso_prism`: the simplices of a line that crosses a cylinder
  are linked.
* `FurtherTheory.EulerRT.value_endSphere`: the value of a shell around the end of a line without
  sheets is the identity.
-/

universe u

open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Ribbonisation

noncomputable section

namespace FurtherTheory.EulerRT

section Stratum

variable {D : DefectTQFT.DefectData.{u} 3} {K : StratifiedComplex D.Label 0} {x : Σ i, D.Label i}

/-- In a cylinder on a surface on which a stratum is a vertex, this stratum is connected. -/
theorem isPreconnected_prism {M : StratifiedComplex D.Label 1} {v : ℕ}
    (hv : ∀ s, M.label s = some x ↔ s = {v}) :
    IsPreconnected {y : (Prebordism.prism M).Space | (Prebordism.prism M).labelAt y = some x} := by
  let P := Prebordism.prism M
  let t (j : ℕ) : Finset ℕ := {3 * v + j, 3 * v + (j + 1)}
  have ht (j p : ℕ) : p ∈ t j ↔ p = 3 * v + j ∨ p = 3 * v + (j + 1) := by simp [t]
  have hf (j : ℕ) (hj : j ≤ 1) (s : Finset ℕ) (hs : s ⊆ t j) (hs' : s.Nonempty) :
      P.label s = some x := by
    have hp (p : ℕ) (hp : p ∈ s) := (ht j p).1 (hs hp)
    have h (p : ℕ) (hp' : p ∈ s) (q : ℕ) (hq : q ∈ s) : p % 3 ≤ q % 3 + 1 ∧ p / 3 = v := by
      have := hp p hp'
      have := hp q hq
      omega
    refine (if_pos ⟨fun p h₁ q h₂ => (h p h₁ q h₂).1, fun p h₁ q h₂ _ =>
      ((h p h₁ q h₂).2.trans (h q h₂ p h₁).2.symm).le⟩).trans ((hv _).2 ?_)
    exact Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hs'.image _, fun w hw =>
      (Finset.mem_image.1 hw).elim fun p hp => hp.2.symm.trans (h p hp.1 p hp.1).2⟩
  have hne (j : ℕ) : 3 * v + j ≠ 3 * v + (j + 1) := by omega
  have hf' (j : ℕ) (hj : j ≤ 1) : t j ∈ P.faces :=
    mem_faces.2 (Option.isSome_of_eq_some (hf j hj _ subset_rfl ⟨_, Finset.mem_insert_self _ _⟩))
  let C (j : ℕ) (hj : j ≤ 1) : Set P.Space := edgePoint (hne j) (hf' j hj) '' Set.Icc 0 1
  have hC (j : ℕ) (hj : j ≤ 1) : IsPreconnected (C j hj) :=
    isPreconnected_Icc.image _ continuous_edgePoint.continuousOn
  have hC' (j : ℕ) (hj : j ≤ 1) (y : P.Space) : y ∈ C j hj ↔ P.support y.1 ⊆ t j := by
    constructor
    · rintro ⟨τ, hτ, rfl⟩ p hp
      rw [← P.ne_zero_iff_mem_support, edgePoint_val hτ.1 hτ.2] at hp
      by_contra h
      rw [ht, not_or] at h
      exact hp (by simp [h.1, h.2])
    · intro h
      refine ⟨_, ⟨y.2.1 (3 * v + (j + 1)), ?_⟩, (eq_edgePoint y h).symm⟩
      have := sum_eq_one P y (subset_vertexFinset (hf' j hj)) h
      rw [Finset.sum_pair (hne j)] at this
      linarith [y.2.1 (3 * v + j)]
  have key : {y : P.Space | P.labelAt y = some x} = C 0 zero_le_one ∪ C 1 le_rfl := by
    ext y
    rw [Set.mem_union, hC' 0 zero_le_one, hC' 1 le_rfl]
    constructor
    · intro hy
      obtain ⟨⟨h, -⟩, hM⟩ := label_prism hy
      have h' (p : ℕ) (hp : p ∈ P.support y.1) : p / 3 = v :=
        Finset.mem_singleton.1 ((hv _).1 hM ▸ Finset.mem_image_of_mem _ hp)
      by_contra hn
      rw [not_or] at hn
      obtain ⟨p, hp, hp'⟩ := Finset.not_subset.1 hn.1
      obtain ⟨q, hq, hq'⟩ := Finset.not_subset.1 hn.2
      rw [ht] at hp' hq'
      have := h p hp q hq
      have := h' p hp
      have := h' q hq
      omega
    · exact fun h => h.elim (fun h => hf 0 zero_le_one _ h (nonempty_of_mem_faces y.2.2.2.1))
        fun h => hf 1 le_rfl _ h (nonempty_of_mem_faces y.2.2.2.1)
  rw [key]
  refine (hC 0 zero_le_one).union (edgePoint (hne 1) (hf' 1 le_rfl) 0) ⟨1, by simp, ?_⟩
    ⟨0, by simp, rfl⟩ (hC 1 le_rfl)
  exact Subtype.ext (edgePoint_one.trans edgePoint_zero.symm)

/-- The simplices of such a stratum are linked. -/
theorem reflTransGen_of_iso_prism {M : StratifiedComplex D.Label 1} (Φ : Iso K (Prebordism.prism M))
    {v : ℕ} (hv : ∀ s, M.label s = some x ↔ s = {v}) {s t : Finset ℕ} (hs : K.label s = some x)
    (ht : K.label t = some x) : Relation.ReflTransGen (IsStratumStep K x) s t := by
  obtain ⟨y, rfl⟩ := exists_support_eq (mem_faces.2 (Option.isSome_of_eq_some hs))
  obtain ⟨z, rfl⟩ := exists_support_eq (mem_faces.2 (Option.isSome_of_eq_some ht))
  refine reflTransGen_support ((isPreconnected_prism hv).image Φ.toHomeomorph.symm
    Φ.toHomeomorph.symm.continuous.continuousOn) ?_
    ⟨_, (Φ.labelAt_eq y).trans hs, Φ.toHomeomorph.symm_apply_apply y⟩
    ⟨_, (Φ.labelAt_eq z).trans ht, Φ.toHomeomorph.symm_apply_apply z⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [← Φ.labelAt_eq, Φ.toHomeomorph.apply_symm_apply]
  exact hw

/-- An isomorphism keeps the property of a stratum to be a vertex. -/
theorem exists_vertex_of_iso {M M' : StratifiedComplex D.Label 1} (Φ : Iso M' M) {v : ℕ}
    (hv : ∀ s, M.label s = some x ↔ s = {v}) (hx : x.1 = 1) :
    ∃ v', ∀ s, M'.label s = some x ↔ s = {v'} := by
  have key {s t : Finset ℕ} (hs : M'.label s = some x) (ht : M'.label t = some x) : s = t := by
    obtain ⟨y, rfl⟩ := exists_support_eq (mem_faces.2 (Option.isSome_of_eq_some hs))
    obtain ⟨z, rfl⟩ := exists_support_eq (mem_faces.2 (Option.isSome_of_eq_some ht))
    have h {y : M'.Space} (hy : M'.labelAt y = some x) : (Φ.toHomeomorph y).1 = Pi.single v 1 :=
      eq_single_of_support_subset_singleton _ ((hv _).1 ((Φ.labelAt_eq y).trans hy)).le
    rw [Φ.toHomeomorph.injective (Subtype.ext ((h hs).trans (h ht).symm))]
  obtain ⟨t, ht⟩ := Φ.symm.exists_label_eq ((hv _).2 rfl)
  have h₁ := M'.card_le ht
  have h₂ := Finset.card_pos.2 (nonempty_of_mem_faces (mem_faces.2 (Option.isSome_of_eq_some ht)))
  rw [hx] at h₁
  obtain ⟨v', rfl⟩ := Finset.card_eq_one.1 (show t.card = 1 by simp at h₁; omega)
  exact ⟨v', fun s => ⟨fun hs => key hs ht, fun h => h ▸ ht⟩⟩

end Stratum

variable {k : Type u} [Field k] {l : LineMultimodule k} {c : ℕ}
  {K K' : StratifiedComplex (eulerRTData k).Label c}

/-- The complex lies in the region of weight one, in which there are lines with the label `l`. -/
def IsLined (l : LineMultimodule k) (K : StratifiedComplex (eulerRTData k).Label c) : Prop :=
  ∀ s x, K.label s = some x → x = ⟨3, plainRegion k⟩ ∨ x = ⟨1, l⟩

theorem IsLined.of_iso (h : IsLined l K) (e : Iso K' K) : IsLined l K' := fun _ _ hx =>
  let ⟨t, ht⟩ := e.exists_label_eq hx
  h t _ ht

theorem IsLined.prism {M : StratifiedComplex (eulerRTData k).Label 1} (h : IsLined l M) :
    IsLined l (Prebordism.prism M) := fun _ x hx => h _ x (label_prism hx).2

theorem IsLined.isEmpty_surfaceCell (h : IsLined l K) : IsEmpty (SurfaceCell K) :=
  ⟨fun t => by
    rcases h _ _ t.label_eq with h | h <;>
      exact absurd (Fin.val_eq_of_eq (congrArg Sigma.fst h)) (by simp)⟩

theorem IsLined.label_eq (h : IsLined l K) (e : LineCell K) : e.label = l := by
  rcases h _ _ e.label_eq with h | h
  · exact absurd (Fin.val_eq_of_eq (congrArg Sigma.fst h)) (by simp)
  · exact eq_of_heq (Sigma.mk.inj_iff.1 h).2

/-- The matrix of an edge of a line without sheets is the unit matrix. -/
theorem coord_rotation_of_size_eq_zero (hl : l.size = 0) (r : ℕ) (hr : l.IsSymmetry r)
    (g : Fin l.size → Module.End k l.carrier) (i j : Fin l.rank) :
    l.coord i (l.rotation r hr ((List.ofFn g).prod (l.vec j))) = if i = j then 1 else 0 := by
  have h₁ : finRotate l.size ^ r = 1 := Equiv.ext fun i => absurd i.2 (by omega)
  have h₂ : List.ofFn g = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
  rw [l.rotation_eq_refl r hr h₁, h₂, List.prod_nil, LineMultimodule.coord, LineMultimodule.vec,
    dif_pos i.2, dif_pos j.2]
  simp [Finsupp.single_apply, eq_comm]

theorem exists_vertex_of_mem {K : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 0}
    (e : LineCell K) {v : ℕ} (hv : v ∈ e.cell) : ∃ s, vertex e s = v := by
  obtain ⟨s, hs⟩ := (Finset.range_orderEmbOfFin e.cell e.card_eq).ge hv
  by_cases h : K.orient e.cell = 1
  · exact ⟨s, (congrArg _ (if_pos h)).trans hs⟩
  · exact ⟨s.rev, (congrArg _ ((if_neg h).trans (Fin.rev_rev s))).trans hs⟩

theorem finite_lineCell (K : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 0) :
    Finite (LineCell K) :=
  inferInstance

section Value

variable {S' S : DefectObj (eulerRTData k)} {W : DefectBordism S' S} {v v' : ℕ}
  {a : EndColouring S'.complex} {b : EndColouring S.complex}

/-- Basis indices that are constant on every edge of a line are constant on the line. -/
theorem eq_of_forall_eq (hW : IsLined l W.complex) (Φ : Iso W.complex (Prebordism.prism S.complex))
    (hv : ∀ s, S.complex.label s = some ⟨1, l⟩ ↔ s = {v})
    (hv' : S'.complex.label {v'} = some ⟨1, l⟩)
    (c : Colouring W.complex W.inMap W.outMap a b)
    (hc : ∀ e : LineCell W.complex, (c.1.2 e 0 : ℕ) = c.1.2 e 1)
    (p : LineCell S.complex) (p' : LineCell S'.complex) (hp : p.cell = {v}) (hp' : p'.cell = {v'}) :
    (∀ e j, (c.1.2 e j : ℕ) = b.2 p) ∧ (a.2 p' : ℕ) = b.2 p := by
  have hcard {s : Finset ℕ} (hs : W.complex.label s = some ⟨1, l⟩) : s.card = 1 ∨ s.card = 2 := by
    have h₁ : s.card + 0 ≤ 1 + 1 := W.complex.card_le hs
    have h₂ := Finset.card_pos.2 (nonempty_of_mem_faces (mem_faces.2 (Option.isSome_of_eq_some hs)))
    omega
  have hcell (e : LineCell W.complex) : W.complex.label e.cell = some ⟨1, l⟩ :=
    hW.label_eq e ▸ e.label_eq
  have hcell' {s : Finset ℕ} (hs : W.complex.label s = some ⟨1, l⟩) (h : s.card = 2) :
      ∃ e : LineCell W.complex, e.cell = s := ⟨.mk s l hs h, rfl⟩
  have hout : W.complex.label {W.outMap v} = some ⟨1, l⟩ := by
    rw [← Finset.image_singleton, W.label_out _ (mem_faces.2 (Option.isSome_of_eq_some
      ((hv _).2 rfl)))]
    exact (hv _).2 rfl
  have hin : W.complex.label {W.inMap v'} = some ⟨1, l⟩ := by
    rw [← Finset.image_singleton, W.label_in _ (mem_faces.2 (Option.isSome_of_eq_some hv'))]
    exact hv'
  have hstep {s t : Finset ℕ} (hs : W.complex.label s = some ⟨1, l⟩)
      (hst : IsStratumStep W.complex ⟨1, l⟩ s t) : s = t ∨ (∃ e : LineCell W.complex, e.cell = t ∧
        ∃ j, s = {vertex e j}) ∨ ∃ e : LineCell W.complex, e.cell = s ∧ ∃ j, t = {vertex e j} := by
    have key {s t : Finset ℕ} (hs : W.complex.label s = some ⟨1, l⟩)
        (ht : W.complex.label t = some ⟨1, l⟩) (h : s ⊆ t) : s = t ∨
          ∃ e : LineCell W.complex, e.cell = t ∧ ∃ j, s = {vertex e j} := by
      rcases hcard hs with h₁ | h₁ <;> rcases hcard ht with h₂ | h₂
      · exact .inl (Finset.eq_of_subset_of_card_le h (by omega))
      · obtain ⟨e, he⟩ := hcell' ht h₂
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 h₁
        obtain ⟨j, rfl⟩ := exists_vertex_of_mem e (he ▸ h (Finset.mem_singleton_self u))
        exact .inr ⟨e, he, j, rfl⟩
      · exact .inl (Finset.eq_of_subset_of_card_le h (by omega))
      · exact .inl (Finset.eq_of_subset_of_card_le h (by omega))
    rcases hst.2 with h | h
    · exact (key hs hst.1 h).imp_right .inl
    · exact (key hst.1 hs h).imp Eq.symm .inr
  have h₀ (e : LineCell W.complex) (j : Fin 2) (w : ℕ) : e.cell ≠ {w} := fun h =>
    absurd (e.card_eq.symm.trans (congrArg (fun s => Finset.card s + 0) h)) (by simp)
  have h₁ (t : Finset ℕ) (ht : W.complex.label t = some ⟨1, l⟩) :
      W.complex.label t = some ⟨1, l⟩ ∧ (∀ (e : LineCell W.complex) (j : Fin 2),
        e.cell = t ∨ t = {vertex e j} → (c.1.2 e j : ℕ) = b.2 p) ∧
          (t = {W.outMap v} ∨ ∃ e : LineCell W.complex, t ⊆ e.cell) := by
    have hch := reflTransGen_of_iso_prism Φ hv hout ht
    clear ht
    induction hch with
    | refl =>
      refine ⟨hout, fun e j h => ?_, .inl rfl⟩
      exact c.2.2.2.1 e j p (by rw [hp, Finset.image_singleton, h.resolve_left (h₀ e j _)])
    | @tail s t _ hst ih =>
      obtain ⟨hs, ih, ih'⟩ := ih
      obtain rfl | ⟨e', he', i, hi⟩ | ⟨e', he', i, hi⟩ := hstep hs hst
      · exact ⟨hs, ih, ih'⟩
      · refine ⟨hst.1, fun e j h => ?_, .inr ⟨e', he'.ge⟩⟩
        have h : e.cell = t := h.resolve_right fun h => h₀ e' j _ (he'.trans h)
        obtain ⟨i', hi'⟩ := exists_vertex_of_mem e (v := vertex e' i)
          (h.trans he'.symm ▸ Finset.orderEmbOfFin_mem _ _ _)
        have h₁ := ih e i' (.inr (hi.trans (by rw [hi'])))
        have h₂ := hc e
        fin_cases i' <;> fin_cases j <;>
          first | exact h₁ | exact h₂.trans h₁ | exact h₂.symm.trans h₁
      · refine ⟨hst.1, fun e j h => ?_, .inr ⟨e', hi ▸ Finset.singleton_subset_iff.2
          (Finset.orderEmbOfFin_mem _ _ _)⟩⟩
        have h : t = {vertex e j} := h.resolve_left fun h => h₀ e j _ (h.trans hi)
        exact (c.2.2.2.2 e e' j i (Finset.singleton_injective (h.symm.trans hi))).trans
          (ih e' i (.inl he'))
  refine ⟨fun e j => (h₁ e.cell (hcell e)).2.1 e j (.inl rfl), ?_⟩
  obtain h | ⟨e, he⟩ := (h₁ _ hin).2.2
  · exact (Set.disjoint_left.1 W.disjoint_ends ⟨v', mem_faces.2 (Option.isSome_of_eq_some hv'), rfl⟩
      ⟨v, mem_faces.2 (Option.isSome_of_eq_some ((hv _).2 rfl)),
        (Finset.singleton_injective h).symm⟩).elim
  · obtain ⟨j, hj⟩ := exists_vertex_of_mem e (Finset.singleton_subset_iff.1 he)
    exact (c.2.2.1 e j p' (by rw [hp', Finset.image_singleton, hj])).symm.trans
      ((h₁ e.cell (hcell e)).2.1 e j (.inl rfl))

/-- The value of a bordism between points of one line without sheets is the identity. -/
theorem IsLined.value_apply (hl : l.size = 0) (hW : IsLined l W.complex)
    (Φ : Iso W.complex (Prebordism.prism S.complex))
    (hv : ∀ s, S.complex.label s = some ⟨1, l⟩ ↔ s = {v})
    (hv' : ∀ s, S'.complex.label s = some ⟨1, l⟩ ↔ s = {v'}) {μ ν}
    (d : Framing W.complex W.inMap W.outMap μ ν) (f : EndColouring S'.complex → k)
    (h : ∀ p p', (a.2 p' : ℕ) = b.2 p) : value d f b = f a := by
  have hM : IsLined l S'.complex := fun s x hx =>
    hW _ x ((W.label_in s (mem_faces.2 (Option.isSome_of_eq_some hx))).trans hx)
  have hN : IsLined l S.complex := fun s x hx =>
    hW _ x ((W.label_out s (mem_faces.2 (Option.isSome_of_eq_some hx))).trans hx)
  have := hW.isEmpty_surfaceCell
  have := hM.isEmpty_surfaceCell
  have := hN.isEmpty_surfaceCell
  have := finite_endColouring S'.complex
  let _ := Fintype.ofFinite (EndColouring S'.complex)
  let p : LineCell S.complex := .mk {v} l ((hv _).2 rfl) rfl
  let p' : LineCell S'.complex := .mk {v'} l ((hv' _).2 rfl) rfl
  have hq (q : LineCell S'.complex) : q = p' := Subtype.ext (Prod.ext
    ((hv' _).1 (hM.label_eq q ▸ q.label_eq)) (hM.label_eq q))
  have hq' (q : LineCell S.complex) : q = p := Subtype.ext (Prod.ext
    ((hv _).1 (hN.label_eq q ▸ q.label_eq)) (hN.label_eq q))
  have : Finite (LineCell W.complex) := finite_lineCell _
  have hl' (e : LineCell W.complex) : e.label.size = 0 := hW.label_eq e ▸ hl
  -- the factor of the lines vanishes unless the basis indices are constant on every edge
  have hne (a' : EndColouring S'.complex) (c : Colouring W.complex W.inMap W.outMap a' b)
      (h : ¬ ∀ e : LineCell W.complex, (c.1.2 e 0 : ℕ) = c.1.2 e 1) :
      ∏ᶠ e : LineCell W.complex, e.label.coord (c.1.2 e 1) (e.label.rotation (d.1 e).2 (d.2.1 e)
        ((List.ofFn fun i => e.label.act i ((e.label.sheet i).surface.copairingVec (c.1.1
          ⟨((d.1 e).1.number.symm i).1, e.cell, ((d.1 e).1.number.symm i).2, e.card_eq⟩))).prod
            (e.label.vec (c.1.2 e 0)))) = 0 := by
    push Not at h
    obtain ⟨e, he⟩ := h
    exact finprod_eq_zero _ e ((coord_rotation_of_size_eq_zero (hl' e) _ _ _ _ _).trans
      (if_neg fun h => he (congrArg Fin.val h.symm))) (Set.toFinite _)
  refine (Finset.sum_eq_single a (fun a' _ ha => mul_eq_zero_of_left (mul_eq_zero_of_right _
    (finsum_eq_zero_of_forall_eq_zero fun c =>
      mul_eq_zero_of_right _ (hne a' c fun hc => ha ?_))) _)
    fun h => absurd (Finset.mem_univ a) h).trans ?_
  · refine Prod.ext (funext fun s => isEmptyElim s) (funext fun q => Fin.ext ?_)
    obtain rfl := hq q
    exact (eq_of_forall_eq hW Φ hv ((hv' _).2 rfl) c hc p p' rfl rfl).2.trans (h p p').symm
  have hr (e : LineCell W.complex) : (b.2 p : ℕ) < e.label.rank :=
    (hW.label_eq e).symm ▸ (b.2 p).2
  let c : Colouring W.complex W.inMap W.outMap a b :=
    ⟨(fun q => isEmptyElim q.1, fun e _ => ⟨b.2 p, hr e⟩), fun s => isEmptyElim s,
      fun _ _ q _ => hq q ▸ (h p p').symm, fun _ _ q _ => by rw [hq' q], fun _ _ _ _ _ => rfl⟩
  refine (congrArg (· * f a) (congrArg₂ (· * ·) (finprod_eq_one_of_forall_eq_one fun s => ?_)
    ((finsum_eq_single _ c fun c' hc' => mul_eq_zero_of_right _ (hne a c' fun hc => hc' ?_)).trans
      ?_))).trans ((congrArg (· * f a) (mul_one (1 : k))).trans (one_mul _))
  · have h₁ : s.1.2 = 1 := (hW _ _ s.2).elim
      (fun h => ULift.up_injective (eq_of_heq (Sigma.mk.inj_iff.1 h).2)) fun h =>
        absurd (Fin.val_eq_of_eq (congrArg Sigma.fst h)) (by simp [regionLabel])
    exact (congrArg (fun u : kˣ => ((u ^ _ : kˣ) : k)) h₁).trans (by rw [one_zpow, Units.val_one])
  · exact Subtype.ext (Prod.ext (funext fun q => (IsEmpty.false q.1).elim) (funext₂ fun e j =>
      Fin.ext ((eq_of_forall_eq hW Φ hv ((hv' _).2 rfl) c' hc p p' rfl rfl).1 e j)))
  · refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (finprod_of_isEmpty _) ?_) ?_)
      ?_).trans (by rw [mul_one, mul_one, mul_one])
    · exact finprod_eq_one_of_forall_eq_one fun q => (IsEmpty.false q.1.1.1).elim
    · exact finprod_eq_one_of_forall_eq_one fun q => (IsEmpty.false q.1.2.1).elim
    · exact finprod_eq_one_of_forall_eq_one fun e =>
        (coord_rotation_of_size_eq_zero (hl' e) _ _ _ _ _).trans (if_pos rfl)

end Value

theorem isLined_endSphere : IsLined l (EndPoint.endSphere (plainRegion k) l) := fun s x hx => by
  by_cases h : s = {0}
  · exact .inr (Option.some_injective _ (hx.symm.trans (h ▸ EndPoint.label_zero _ _)))
  · exact .inl (EndPoint.eq_region _ _ h hx)

theorem label_endSphere_iff (s : Finset ℕ) :
    (EndPoint.endSphere (plainRegion k) l).label s = some ⟨1, l⟩ ↔ s = {0} := by
  refine ⟨fun h => by_contra fun hs => ?_, fun h => h ▸ EndPoint.label_zero _ _⟩
  exact absurd (Fin.val_eq_of_eq (congrArg Sigma.fst (EndPoint.eq_region _ _ hs h))) (by simp)

/-- The value of a shell around the end of a line without sheets is the identity. -/
theorem value_endSphere (hl : l.size = 0) {S' S : DefectObj (eulerRTData k)}
    (hS' : Class.mk S'.complex = .mk (EndPoint.endSphere (plainRegion k) l))
    {W : DefectBordism S' S} (hW : IsShell W) {μ ν} (d : Framing W.complex W.inMap W.outMap μ ν)
    (f : EndColouring S'.complex → k) {a : EndColouring S'.complex} {b : EndColouring S.complex}
    (h : ∀ p p', (a.2 p' : ℕ) = b.2 p) : value d f b = f a := by
  obtain ⟨e, Φ, -⟩ := hW
  obtain ⟨e'⟩ := class_mk_eq_mk_iff.1 hS'
  obtain ⟨v', hv'⟩ := exists_vertex_of_iso e' label_endSphere_iff rfl
  obtain ⟨v, hv⟩ := exists_vertex_of_iso e.symm hv' rfl
  exact ((isLined_endSphere.of_iso (e.symm.trans e')).prism.of_iso Φ).value_apply hl Φ hv hv' d f h

end FurtherTheory.EulerRT
