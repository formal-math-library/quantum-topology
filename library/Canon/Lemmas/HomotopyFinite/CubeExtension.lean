/-
Homotopy classes of maps on a grid complex relative to a subcomplex.
-/
import Canon.Lemmas.HomotopyFinite.GridComplex
import Canon.Topology.Category.DeltaGenerated.Quillen.Box
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Extensions over grid complexes up to homotopy

Maps on subsets of `ι → ℝ` are written as functions on the whole space that are continuous on the
subset.  A map on the boundary of a cell has, up to homotopy relative to the boundary, no more
extensions over the cell than the homotopy group of the target in the dimension of the cell has
elements.  Induction over the cells then bounds the extensions over a complex.

## Main results

* `HomotopyFinite.exists_homotopy_extension`: homotopies extend from a subcomplex.
* `HomotopyFinite.exists_finite_classes`: extensions fall into finitely many classes relative to
  the subcomplex when the homotopy groups in the dimensions of the new cells are finite.
* `HomotopyFinite.homotopicOn_of_subsingleton`: there is at most one class when they are trivial.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace HomotopyFinite

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- The functions `f` and `f'` are homotopic on `P` by a homotopy that does not move the values
on `Q`. -/
def HomotopicOn (P Q : Set E) (f f' : E → X) : Prop :=
  ∃ F : ℝ × E → X, ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ P) ∧ (∀ x ∈ P, F (0, x) = f x) ∧
    (∀ x ∈ P, F (1, x) = f' x) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Q, F (t, x) = f x

/-- A map is homotopic to itself. -/
theorem HomotopicOn.refl {P Q : Set E} {f : E → X} (hf : ContinuousOn f P) :
    HomotopicOn P Q f f :=
  ⟨fun z => f z.2, hf.comp continuousOn_snd fun _ hz => hz.2, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ => rfl⟩

/-- Functions that agree on `P` are homotopic on it. -/
theorem HomotopicOn.of_eqOn {P Q : Set E} {f f' : E → X} (hf : ContinuousOn f P)
    (h : EqOn f f' P) : HomotopicOn P Q f f' :=
  ⟨fun z => f z.2, hf.comp continuousOn_snd fun _ hz => hz.2, fun _ _ => rfl, fun _ hx => h hx,
    fun _ _ _ _ => rfl⟩

/-- The two ends of a homotopy relative to `Q` agree on `Q`. -/
theorem HomotopicOn.eqOn {P Q : Set E} {f f' : E → X} (h : HomotopicOn P Q f f') (hQ : Q ⊆ P) :
    EqOn f' f Q := by
  obtain ⟨F, -, -, h1, hrel⟩ := h
  exact fun x hx => (h1 x (hQ hx)).symm.trans (hrel 1 ⟨zero_le_one, le_rfl⟩ x hx)

/-- Being homotopic relative to `Q` is symmetric. -/
theorem HomotopicOn.symm {P Q : Set E} {f f' : E → X} (h : HomotopicOn P Q f f') (hQ : Q ⊆ P) :
    HomotopicOn P Q f' f := by
  have hff' := h.eqOn hQ
  obtain ⟨F, hF, h0, h1, hrel⟩ := h
  refine ⟨fun z => F (1 - z.1, z.2), hF.comp (by fun_prop) ?_, fun x hx => by simpa using h1 x hx,
    fun x hx => by simpa using h0 x hx, fun t ht x hx => ?_⟩
  · rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, hx⟩
  · rw [hff' hx]
    exact hrel _ ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩ x hx

/-- Being homotopic relative to `Q` is transitive. -/
theorem HomotopicOn.trans {P Q : Set E} {f f' f'' : E → X} (hP : IsClosed P)
    (h : HomotopicOn P Q f f') (h' : HomotopicOn P Q f' f'') (hQ : Q ⊆ P) :
    HomotopicOn P Q f f'' := by
  have hff' := h.eqOn hQ
  obtain ⟨F, hF, h0, h1, hrel⟩ := h
  obtain ⟨G, hG, g0, g1, grel⟩ := h'
  classical
  refine ⟨fun z => if z.1 ≤ 1 / 2 then F (2 * z.1, z.2) else G (2 * z.1 - 1, z.2), ?_, ?_, ?_, ?_⟩
  · have hsub : Icc (0 : ℝ) 1 ×ˢ P =
        Icc (0 : ℝ) (1 / 2) ×ˢ P ∪ Icc (1 / 2 : ℝ) 1 ×ˢ P := by
      rw [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [hsub]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod hP) (isClosed_Icc.prod hP)
    · refine (hF.comp (f := fun z : ℝ × E => (2 * z.1, z.2)) (by fun_prop) ?_).congr ?_
      · rintro ⟨t, x⟩ ⟨ht, hx⟩
        exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hx⟩
      · rintro ⟨t, x⟩ ⟨ht, hx⟩
        exact if_pos ht.2
    · refine (hG.comp (f := fun z : ℝ × E => (2 * z.1 - 1, z.2)) (by fun_prop) ?_).congr ?_
      · rintro ⟨t, x⟩ ⟨ht, hx⟩
        exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hx⟩
      · rintro ⟨t, x⟩ ⟨ht, hx⟩
        rcases eq_or_lt_of_le ht.1 with h | h
        · simp only at h ⊢
          subst h
          norm_num [h1 x hx, g0 x hx]
        · exact if_neg (not_le.2 h)
  · intro x hx; simp [h0 x hx]
  · intro x hx; norm_num [g1 x hx]
  · intro t ht x hx
    by_cases htt : t ≤ 1 / 2
    · exact (if_pos htt).trans (hrel (2 * t) ⟨by linarith [ht.1], by linarith⟩ x hx)
    · exact (if_neg htt).trans
        ((grel (2 * t - 1) ⟨by linarith [not_le.1 htt], by linarith [ht.2]⟩ x hx).trans (hff' hx))

variable {ι : Type*} [DecidableEq ι]

/-- A function on a closed union is continuous when it is continuous on both pieces. -/
theorem continuousOn_piecewise {Y : Type*} [TopologicalSpace Y] {A B : Set Y}
    [DecidablePred (· ∈ A)] {f g : Y → X} (hA : IsClosed A) (hB : IsClosed B)
    (hf : ContinuousOn f A) (hg : ContinuousOn g B) (h : EqOn f g (A ∩ B)) :
    ContinuousOn (A.piecewise f g) (A ∪ B) := by
  refine ContinuousOn.union_of_isClosed (hf.congr (piecewise_eqOn _ _ _)) (hg.congr ?_) hA hB
  intro y hy
  by_cases hyA : y ∈ A
  · rw [piecewise_eq_of_mem _ _ _ hyA, h ⟨hyA, hy⟩]
  · rw [piecewise_eq_of_notMem _ _ _ hyA]

/-- The boundary of a cell is closed. -/
theorem GridCell.isClosed_boundary [Fintype ι] (c : GridCell ι) : IsClosed c.boundary := by
  classical
  rw [← support_properFaces c]
  exact isClosed_support _

/-- **Extension of homotopies from the boundary of a cell.** -/
theorem exists_homotopy_extension_cell (c : GridCell ι) (f : (ι → ℝ) → X)
    (F : ℝ × (ι → ℝ) → X) (hf : ContinuousOn f c.carrier)
    (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ c.boundary)) (h0 : ∀ x ∈ c.boundary, F (0, x) = f x) :
    ∃ G : ℝ × (ι → ℝ) → X, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ c.carrier) ∧
      (∀ x ∈ c.carrier, G (0, x) = f x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ c.boundary, G (t, x) = F (t, x) := by
  classical
  obtain ⟨φ, hφ, hrange, hbd⟩ := c.exists_param
  let h : (I^(Fin c.free.card)) × I → X := fun z => if z.2 = 0 then f (φ z.1) else F ((z.2 : ℝ), φ z.1)
  have hmem : ∀ a, φ a ∈ c.carrier := fun a => hrange.subset (mem_range_self a)
  have hh : ContinuousOn h (DeltaGeneratedQuillen.openBox c.free.card) := by
    have hsplit : DeltaGeneratedQuillen.openBox c.free.card =
        {z | z.2 = 0} ∪ {z : (I^(Fin c.free.card)) × I | z.1 ∈ Cube.boundary (Fin c.free.card)} := rfl
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq continuous_snd continuous_const)
      ((DeltaGeneratedQuillen.isClosed_boundary c.free.card).preimage continuous_fst)
    · refine (hf.comp (φ.continuous.comp continuous_fst).continuousOn fun z _ => hmem z.1).congr
        fun z hz => ?_
      simp [h, show z.2 = 0 from hz]
    · refine (hF.comp (f := fun z : (I^(Fin c.free.card)) × I => ((z.2 : ℝ), φ z.1)) (by fun_prop)
        fun z hz => ⟨z.2.2, (hbd z.1).2 hz⟩).congr fun z hz => ?_
      by_cases hz2 : z.2 = 0
      · simp [h, hz2, h0 _ ((hbd z.1).2 hz)]
      · simp [h, hz2]
  have hk : Continuous (h ∘ DeltaGeneratedQuillen.boxProj c.free.card) :=
    hh.comp_continuous (DeltaGeneratedQuillen.boxProj c.free.card).continuous
      fun z => DeltaGeneratedQuillen.boxProj_mem z
  let j : (I^(Fin c.free.card)) × I → ℝ × (ι → ℝ) := fun z => ((z.2 : ℝ), φ z.1)
  have hj : Function.Injective j := fun z w hzw =>
    Prod.ext (hφ (congrArg Prod.snd hzw)) (Subtype.ext (congrArg Prod.fst hzw))
  let G : ℝ × (ι → ℝ) → X := Function.extend j (h ∘ DeltaGeneratedQuillen.boxProj c.free.card) F
  have hGj : ∀ z, G (j z) = h (DeltaGeneratedQuillen.boxProj c.free.card z) := fun z => hj.extend_apply _ _ z
  have hjc : Continuous j := by fun_prop
  have hjrange : range j = Icc (0 : ℝ) 1 ×ˢ c.carrier := by
    ext ⟨t, x⟩
    constructor
    · rintro ⟨z, hz⟩
      rw [← hz]
      exact ⟨z.2.2, hmem z.1⟩
    · rintro ⟨ht, hx⟩
      obtain ⟨a, ha⟩ := hrange.symm.subset hx
      exact ⟨(a, ⟨t, ht⟩), Prod.ext rfl ha⟩
  have hGz : ∀ (a : I^(Fin c.free.card)) (t : I), (t = 0 ∨ a ∈ Cube.boundary (Fin c.free.card)) →
      G ((t : ℝ), φ a) = h (a, t) := fun a t hz => by
    have := hGj (a, t)
    rwa [DeltaGeneratedQuillen.boxProj_of_mem hz] at this
  refine ⟨G, ?_, fun x hx => ?_, fun t ht x hx => ?_⟩
  · rw [← hjrange]
    have hemb := (hjc.isClosedEmbedding hj).isEmbedding
    rw [continuousOn_iff_continuous_domRestrict, ← hemb.toHomeomorph.comp_continuous_iff']
    exact hk.congr fun z => (hGj z).symm
  · obtain ⟨a, rfl⟩ := hrange.symm.subset hx
    exact (hGz a 0 (Or.inl rfl)).trans (if_pos rfl)
  · obtain ⟨a, rfl⟩ := hrange.symm.subset (c.boundary_subset hx)
    refine (hGz a ⟨t, ht⟩ (Or.inr ((hbd a).1 hx))).trans ?_
    by_cases ht0 : (⟨t, ht⟩ : I) = 0
    · obtain rfl : t = 0 := congrArg Subtype.val ht0
      simp [h, h0 _ hx]
    · simp [h, ht0]

/-- **The extensions over a cell are counted by a homotopy group.**  If a map on the boundary of
a cell extends, the classes of its extensions relative to the boundary embed in the homotopy
group of the dimension of the cell at some base point. -/
theorem exists_difference_class [Fintype ι] (c : GridCell ι) (f₀ : (ι → ℝ) → X)
    (hf₀ : ContinuousOn f₀ c.carrier) :
    ∃ (x : X) (Ψ : {f : (ι → ℝ) → X // ContinuousOn f c.carrier ∧ EqOn f f₀ c.boundary} →
        π_ c.free.card X x),
      ∀ f f', Ψ f = Ψ f' → HomotopicOn c.carrier c.boundary f.1 f'.1 := by
  classical
  set p : ι → ℝ := fun i => (c.corner i : ℝ)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ c.carrier, (1 - t) • x + t • p ∈ c.carrier :=
    fun t ht x hx => c.convex_carrier hx c.corner_mem_carrier (sub_nonneg.2 ht.2) ht.1 (by ring)
  let C : ℝ × (ι → ℝ) → X := fun z => f₀ ((1 - z.1) • z.2 + z.1 • p)
  have hC : ContinuousOn C (Icc (0 : ℝ) 1 ×ˢ c.carrier) :=
    hf₀.comp (f := fun z : ℝ × (ι → ℝ) => (1 - z.1) • z.2 + z.1 • p) (by fun_prop)
      fun z hz => hseg z.1 hz.1 z.2 hz.2
  have hext := fun f : {f : (ι → ℝ) → X // ContinuousOn f c.carrier ∧ EqOn f f₀ c.boundary} =>
    exists_homotopy_extension_cell c f.1 C f.2.1 (hC.mono (prod_mono_right c.boundary_subset))
      fun x hx => by simp [C, f.2.2 hx]
  choose G hG hG0 hGb using hext
  obtain ⟨φ, hφ, hrange, hbd⟩ := c.exists_param
  have hmem : ∀ a, φ a ∈ c.carrier := fun a => hrange.subset (mem_range_self a)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let loop : ∀ f, GenLoop (Fin c.free.card) X (f₀ p) := fun f =>
    ⟨⟨fun a => G f (1, φ a), (hG f).comp_continuous (by fun_prop) fun a => ⟨h1, hmem a⟩⟩,
      fun a ha => by
        change G f (1, φ a) = _
        rw [hGb f 1 h1 _ ((hbd a).2 ha)]
        simp [C]⟩
  refine ⟨f₀ p, fun f => ⟦loop f⟧, fun f f' h => ?_⟩
  obtain ⟨H⟩ : GenLoop.Homotopic (loop f) (loop f') := Quotient.exact h
  -- the homotopy as a function on the cell
  let jH : I × (I^(Fin c.free.card)) → ℝ × (ι → ℝ) := fun z => ((z.1 : ℝ), φ z.2)
  have hjH : Function.Injective jH := fun z w hzw =>
    Prod.ext (Subtype.ext (congrArg Prod.fst hzw)) (hφ (congrArg Prod.snd hzw))
  let H' : ℝ × (ι → ℝ) → X := Function.extend jH H C
  have hH'j : ∀ z, H' (jH z) = H z := fun z => hjH.extend_apply _ _ z
  have hH' : ContinuousOn H' (Icc (0 : ℝ) 1 ×ˢ c.carrier) := by
    have hrangeH : range jH = Icc (0 : ℝ) 1 ×ˢ c.carrier := by
      ext ⟨t, x⟩
      constructor
      · rintro ⟨z, hz⟩
        rw [← hz]
        exact ⟨z.1.2, hmem z.2⟩
      · rintro ⟨ht, hx⟩
        obtain ⟨a, ha⟩ := hrange.symm.subset hx
        exact ⟨(⟨t, ht⟩, a), Prod.ext rfl ha⟩
    rw [← hrangeH]
    have hemb := ((show Continuous jH by fun_prop).isClosedEmbedding hjH).isEmbedding
    rw [continuousOn_iff_continuous_domRestrict, ← hemb.toHomeomorph.comp_continuous_iff']
    exact H.continuous.congr fun z => (hH'j z).symm
  have hH0 : ∀ x ∈ c.carrier, H' (0, x) = G f (1, x) := fun x hx => by
    obtain ⟨a, rfl⟩ := hrange.symm.subset hx
    have := hH'j (0, a)
    simp only [jH, Icc.coe_zero] at this
    rw [this]
    exact H.apply_zero a
  have hH1 : ∀ x ∈ c.carrier, H' (1, x) = G f' (1, x) := fun x hx => by
    obtain ⟨a, rfl⟩ := hrange.symm.subset hx
    have := hH'j (1, a)
    simp only [jH, Icc.coe_one] at this
    rw [this]
    exact H.apply_one a
  have hHb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ c.boundary, H' (t, x) = C (1, x) := fun t ht x hx => by
    obtain ⟨a, rfl⟩ := hrange.symm.subset (c.boundary_subset hx)
    have := hH'j (⟨t, ht⟩, a)
    simp only [jH] at this
    rw [this]
    exact (H.eq_fst ⟨t, ht⟩ ((hbd a).1 hx)).trans (hGb f 1 h1 _ hx)
  -- the cell times the interval, and the homotopy of its boundary
  let d : GridCell (ι ⊕ Fin 1) := c.prod (unitCell (Fin 1))
  let tt : ((ι ⊕ Fin 1) → ℝ) → ℝ := fun y => y (Sum.inr 0)
  let xx : ((ι ⊕ Fin 1) → ℝ) → (ι → ℝ) := fun y i => y (Sum.inl i)
  have hd : ∀ y ∈ d.carrier, xx y ∈ c.carrier ∧ tt y ∈ Icc (0 : ℝ) 1 := fun y hy =>
    ⟨(GridCell.mem_carrier_prod.1 hy).1,
      mem_carrier_unitCell.1 (GridCell.mem_carrier_prod.1 hy).2 0⟩
  have hdb : ∀ y ∈ d.boundary, xx y ∈ c.boundary ∨ tt y = 0 ∨ tt y = 1 := by
    rintro y ⟨hy, i, hi, hyi⟩
    rcases i with i | i
    · refine Or.inl ⟨(hd y hy).1, i, by simpa [d, GridCell.prod] using hi, ?_⟩
      simpa [d, GridCell.prod, GridCell.top, xx] using hyi
    · rw [Subsingleton.elim i 0] at hyi
      simpa [d, GridCell.prod, GridCell.top, unitCell, tt] using Or.inr (a := xx y ∈ c.boundary) hyi
  let K : ℝ × ((ι ⊕ Fin 1) → ℝ) → X := fun z =>
    if tt z.2 = 0 then G f (1 - z.1, xx z.2)
    else if tt z.2 = 1 then G f' (1 - z.1, xx z.2)
    else C (1 - z.1, xx z.2)
  have hdK : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ d.boundary, xx z.2 ∈ c.carrier ∧ (1 - z.1) ∈ Icc (0 : ℝ) 1 :=
    fun z hz => ⟨(hd _ hz.2.1).1, sub_nonneg.2 hz.1.2, sub_le_self _ hz.1.1⟩
  have hK : ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ d.boundary) := by
    let S := Icc (0 : ℝ) 1 ×ˢ d.boundary
    have hS : IsClosed S := isClosed_Icc.prod d.isClosed_boundary
    have hsplit : S = (S ∩ {z | tt z.2 = 0}) ∪ ((S ∩ {z | tt z.2 = 1}) ∪
        (S ∩ {z | xx z.2 ∈ c.boundary})) := by
      ext z
      refine ⟨fun hz => ?_, fun hz => hz.elim (·.1) fun hz => hz.elim (·.1) (·.1)⟩
      rcases hdb _ hz.2 with h | h | h
      exacts [Or.inr (Or.inr ⟨hz, h⟩), Or.inl ⟨hz, h⟩, Or.inr (Or.inl ⟨hz, h⟩)]
    have hmap : Continuous fun z : ℝ × ((ι ⊕ Fin 1) → ℝ) => (1 - z.1, xx z.2) := by fun_prop
    have hA : IsClosed (S ∩ {z | tt z.2 = 0}) :=
      hS.inter (isClosed_eq (by fun_prop) continuous_const)
    have hB : IsClosed (S ∩ {z | tt z.2 = 1}) :=
      hS.inter (isClosed_eq (by fun_prop) continuous_const)
    have hD : IsClosed (S ∩ {z | xx z.2 ∈ c.boundary}) :=
      hS.inter (c.isClosed_boundary.preimage (by fun_prop))
    change ContinuousOn K S
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hB hD)
      hA (hB.union hD)
    · refine ((hG f).comp hmap.continuousOn fun z hz => ?_).congr fun z hz => if_pos hz.2
      exact ⟨(hdK z hz.1).2, (hdK z hz.1).1⟩
    · refine ((hG f').comp hmap.continuousOn fun z hz => ?_).congr fun z hz => ?_
      · exact ⟨(hdK z hz.1).2, (hdK z hz.1).1⟩
      · simp [K, show tt z.2 = 1 from hz.2]
    · refine (hC.comp hmap.continuousOn fun z hz => ?_).congr fun z hz => ?_
      · exact ⟨(hdK z hz.1).2, (hdK z hz.1).1⟩
      · simp only [K, Function.comp_apply]
        split_ifs
        · exact hGb f _ (hdK z hz.1).2 _ hz.2
        · exact hGb f' _ (hdK z hz.1).2 _ hz.2
        · rfl
  obtain ⟨L, hL, hL0, hLb⟩ := exists_homotopy_extension_cell d (fun y => H' (tt y, xx y)) K
    (hH'.comp (by fun_prop) fun y hy => ⟨(hd y hy).2, (hd y hy).1⟩) hK fun y hy => by
      have hy' := (hd y hy.1).1
      simp only [K, sub_zero]
      split_ifs with ht ht'
      · rw [ht, hH0 _ hy']
      · rw [ht', hH1 _ hy']
      · exact (hHb _ (hd y hy.1).2 _
          ((hdb y hy).resolve_right fun h => h.elim ht ht')).symm
  let J : ℝ × (ι → ℝ) → (ι ⊕ Fin 1) → ℝ := fun z => Sum.elim z.2 fun _ => z.1
  have hJ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ c.carrier, J z ∈ d.carrier := fun z hz =>
    GridCell.mem_carrier_prod.2 ⟨by simpa [J] using hz.2,
      mem_carrier_unitCell.2 fun i => by simpa [J] using hz.1⟩
  have hJb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ c.carrier, (t = 0 ∨ t = 1 ∨ x ∈ c.boundary) →
      J (t, x) ∈ d.boundary := by
    intro t ht x hx h
    refine ⟨hJ (t, x) ⟨ht, hx⟩, ?_⟩
    rcases h with rfl | rfl | ⟨-, i, hi, hxi⟩
    · exact ⟨Sum.inr 0, by simp [d, GridCell.prod, unitCell],
        Or.inl (by simp [J, d, GridCell.prod, unitCell])⟩
    · exact ⟨Sum.inr 0, by simp [d, GridCell.prod, unitCell],
        Or.inr (by simp [J, d, GridCell.prod, GridCell.top, unitCell])⟩
    · exact ⟨Sum.inl i, by simpa [d, GridCell.prod] using hi,
        by simpa [J, d, GridCell.prod, GridCell.top] using hxi⟩
  have hJc : Continuous J := continuous_pi fun s => by rcases s with i | i <;> simp [J] <;> fun_prop
  refine ⟨fun z => L (1, J z), hL.comp (by fun_prop) fun z hz => ⟨h1, hJ z hz⟩, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [hLb 1 h1 _ (hJb 0 ⟨le_rfl, zero_le_one⟩ x hx (Or.inl rfl))]
    simp [K, J, tt, xx, hG0 f x hx]
  · intro x hx
    dsimp only
    rw [hLb 1 h1 _ (hJb 1 h1 x hx (Or.inr (Or.inl rfl)))]
    simp [K, J, tt, xx, hG0 f' x hx]
  · intro t ht x hx
    dsimp only
    rw [hLb 1 h1 _ (hJb t ht x (c.boundary_subset hx) (Or.inr (Or.inr hx)))]
    simp only [K, J, tt, xx, Sum.elim_inl, Sum.elim_inr, sub_self]
    split_ifs
    · rw [hGb f 0 ⟨le_rfl, zero_le_one⟩ x hx]; simp [C, f.2.2 hx]
    · rw [hGb f' 0 ⟨le_rfl, zero_le_one⟩ x hx]; simp [C, f.2.2 hx]
    · simp [C, f.2.2 hx]

variable [Fintype ι]

omit [Fintype ι] in
/-- **Homotopy extension on complexes.**  A homotopy of the restriction of a map to a subcomplex
extends to the complex. -/
theorem exists_homotopy_extension {L K : Finset (GridCell ι)} (hL : IsComplex L) (hK : IsComplex K)
    (hLK : L ⊆ K) (f : (ι → ℝ) → X) (F : ℝ × (ι → ℝ) → X) (hf : ContinuousOn f (support K))
    (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ support L))
    (h0 : ∀ x ∈ support L, F (0, x) = f x) :
    ∃ G : ℝ × (ι → ℝ) → X, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ support K) ∧
      (∀ x ∈ support K, G (0, x) = f x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ support L, G (t, x) = F (t, x) := by
  classical
  refine induction_on_cells hL hK hLK (fun S => ∃ G : ℝ × (ι → ℝ) → X,
    ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ support S) ∧ (∀ x ∈ support S, G (0, x) = f x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ support L, G (t, x) = F (t, x))
    ⟨F, hF, h0, fun _ _ _ _ => rfl⟩ ?_
  rintro S c hLS - - hcK - hSK hmeet ⟨G, hG, hG0, hGF⟩
  obtain ⟨G', hG', hG'0, hG'b⟩ := exists_homotopy_extension_cell c f G
    (hf.mono (carrier_subset_support hcK))
    (hG.mono (prod_mono_right (hmeet.symm.subset.trans inter_subset_right)))
    fun x hx => hG0 x (hmeet.symm.subset hx).2
  refine ⟨(Icc (0 : ℝ) 1 ×ˢ support S).piecewise G G', ?_, fun x hx => ?_, fun t ht x hx => ?_⟩
  · rw [support_insert, prod_union, union_comm]
    refine continuousOn_piecewise (isClosed_Icc.prod (isClosed_support S))
      (isClosed_Icc.prod c.isClosed_carrier) hG hG' fun z hz => ?_
    exact (hG'b z.1 hz.1.1 z.2 (hmeet.subset (mem_inter hz.2.2 hz.1.2))).symm
  · by_cases hxS : x ∈ support S
    · rw [piecewise_eq_of_mem _ _ _ (show ((0 : ℝ), x) ∈ Icc (0 : ℝ) 1 ×ˢ support S from
        ⟨⟨le_rfl, zero_le_one⟩, hxS⟩)]
      exact hG0 x hxS
    · rw [piecewise_eq_of_notMem _ _ _ fun h => hxS h.2]
      rw [support_insert] at hx
      exact hG'0 x (hx.resolve_right hxS)
  · rw [piecewise_eq_of_mem _ _ _
      (show (t, x) ∈ Icc (0 : ℝ) 1 ×ˢ support S from ⟨ht, support_mono hLS hx⟩)]
    exact hGF t ht x hx

omit [Fintype ι] in
/-- Two maps on a complex that agree outside a cell, and are homotopic on the cell relative to
its boundary, are homotopic relative to the rest. -/
theorem HomotopicOn.insert_cell [DecidableEq (GridCell ι)] {S : Finset (GridCell ι)}
    {c : GridCell ι} {f f' : (ι → ℝ) → X} (hmeet : c.carrier ∩ support S = c.boundary)
    (hf : ContinuousOn f (support S)) (heq : EqOn f' f (support S))
    (h : HomotopicOn c.carrier c.boundary f f') :
    HomotopicOn (support (insert c S)) (support S) f f' := by
  classical
  obtain ⟨F, hF, h0, h1, hrel⟩ := h
  refine ⟨(Icc (0 : ℝ) 1 ×ˢ support S).piecewise (fun z => f z.2) F, ?_, fun x hx => ?_,
    fun x hx => ?_, fun t ht x hx => piecewise_eq_of_mem _ _ _ ⟨ht, hx⟩⟩
  · rw [support_insert, prod_union, union_comm]
    refine continuousOn_piecewise (isClosed_Icc.prod (isClosed_support S))
      (isClosed_Icc.prod c.isClosed_carrier) (hf.comp continuousOn_snd fun _ hz => hz.2) hF
      fun z hz => ?_
    exact (hrel z.1 hz.1.1 z.2 (hmeet.subset (mem_inter hz.2.2 hz.1.2))).symm
  all_goals
    rw [support_insert] at hx
    by_cases hxS : x ∈ support S
  · exact piecewise_eq_of_mem _ _ _ ⟨⟨le_rfl, zero_le_one⟩, hxS⟩
  · rw [piecewise_eq_of_notMem _ _ _ fun h => hxS h.2]
    exact h0 x (hx.resolve_right hxS)
  · rw [piecewise_eq_of_mem _ _ _ (show ((1 : ℝ), x) ∈ Icc (0 : ℝ) 1 ×ˢ support S from
        ⟨⟨zero_le_one, le_rfl⟩, hxS⟩)]
    exact (heq hxS).symm
  · rw [piecewise_eq_of_notMem _ _ _ fun h => hxS h.2]
    exact h1 x (hx.resolve_right hxS)

/-- A homotopy relative to a larger set is one relative to a smaller set. -/
theorem HomotopicOn.mono_rel {P Q Q' : Set E} {f f' : E → X} (h : HomotopicOn P Q f f')
    (hQ : Q' ⊆ Q) : HomotopicOn P Q' f f' := by
  obtain ⟨F, hF, h0, h1, hrel⟩ := h
  exact ⟨F, hF, h0, h1, fun t ht x hx => hrel t ht x (hQ hx)⟩

/-- Moving a map along a homotopy of its restriction to a subcomplex. -/
theorem exists_homotopicOn_eqOn {L S K : Finset (GridCell ι)} (hS : IsComplex S)
    (hK : IsComplex K) (hLS : L ⊆ S) (hSK : S ⊆ K) {f t : (ι → ℝ) → X}
    (hf : ContinuousOn f (support K)) (h : HomotopicOn (support S) (support L) f t) :
    ∃ f' : (ι → ℝ) → X, ContinuousOn f' (support K) ∧ EqOn f' t (support S) ∧
      HomotopicOn (support K) (support L) f f' := by
  obtain ⟨F, hF, h0, h1, hrel⟩ := h
  obtain ⟨G, hG, hG0, hGF⟩ := exists_homotopy_extension hS hK hSK f F hf hF h0
  have one_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun x => G (1, x), hG.comp (by fun_prop) fun x hx => ⟨one_mem, hx⟩, fun x hx => ?_,
    G, hG, hG0, fun _ _ => rfl, fun s hs x hx => ?_⟩
  · exact (hGF 1 one_mem x hx).trans (h1 x hx)
  · exact (hGF s hs x (support_mono hLS hx)).trans (hrel s hs x hx)

/-- **Finitely many classes of extensions.**  If the homotopy groups of `X` in the dimensions of
the cells of `K` outside `L` are finite, the maps on `K` with given values on `L` fall into
finitely many classes under homotopy relative to `L`. -/
theorem exists_finite_classes {L K : Finset (GridCell ι)} (hL : IsComplex L) (hK : IsComplex K)
    (hLK : L ⊆ K) (g : (ι → ℝ) → X)
    (hfin : ∀ c ∈ K, c ∉ L → ∀ x : X, Finite (π_ c.free.card X x)) :
    ∃ T : Set ((ι → ℝ) → X), T.Finite ∧
      (∀ t ∈ T, ContinuousOn t (support K) ∧ EqOn t g (support L)) ∧
      ∀ f : (ι → ℝ) → X, ContinuousOn f (support K) → EqOn f g (support L) →
        ∃ t ∈ T, HomotopicOn (support K) (support L) f t := by
  classical
  refine induction_on_cells hL hK hLK (fun S => ∃ T : Set ((ι → ℝ) → X), T.Finite ∧
    (∀ t ∈ T, ContinuousOn t (support S) ∧ EqOn t g (support L)) ∧
    ∀ f : (ι → ℝ) → X, ContinuousOn f (support S) → EqOn f g (support L) →
      ∃ t ∈ T, HomotopicOn (support S) (support L) f t) ?_ ?_
  · by_cases hg : ContinuousOn g (support L)
    · exact ⟨{g}, finite_singleton g, by rintro t rfl; exact ⟨hg, eqOn_refl _ _⟩,
        fun f hf hfg => ⟨g, rfl, HomotopicOn.of_eqOn hf hfg⟩⟩
    · exact ⟨∅, finite_empty, by simp, fun f hf hfg => (hg (hf.congr hfg.symm)).elim⟩
  rintro S c hLS hS hins hcK hcS hSK hmeet ⟨T', hT', -, hcl⟩
  let Ext : ((ι → ℝ) → X) → Set ((ι → ℝ) → X) := fun t =>
    {f | ContinuousOn f (support (insert c S)) ∧ EqOn f t (support S) ∧ EqOn f g (support L)}
  have hcS' : c.carrier ⊆ support (insert c S) :=
    carrier_subset_support (Finset.mem_insert_self c S)
  -- for each map on `S`, finitely many extensions up to homotopy
  have key : ∀ t, ∃ R ⊆ Ext t, R.Finite ∧
      ∀ f ∈ Ext t, ∃ r ∈ R, HomotopicOn (support (insert c S)) (support L) f r := by
    intro t
    rcases (Ext t).eq_empty_or_nonempty with h | ⟨f₀, hf₀, hf₀t, hf₀g⟩
    · exact ⟨∅, empty_subset _, finite_empty, by simp [h]⟩
    obtain ⟨x, Ψ, hΨ⟩ := exists_difference_class c f₀ (hf₀.mono hcS')
    have := hfin c hcK (fun h => hcS (hLS h)) x
    let res : Ext t → π_ c.free.card X x := fun f => Ψ ⟨f.1, f.2.1.mono hcS', fun y hy =>
      (f.2.2.1 (hmeet.symm.subset hy).2).trans
        (hf₀t (hmeet.symm.subset hy).2).symm⟩
    let sect : range res → Ext t := fun v => v.2.choose
    refine ⟨range fun v => (sect v).1, range_subset_iff.2 fun v => (sect v).2, finite_range _,
      fun f hf => ?_⟩
    let v : range res := ⟨res ⟨f, hf⟩, ⟨f, hf⟩, rfl⟩
    refine ⟨_, ⟨v, rfl⟩, ?_⟩
    have hc := hΨ _ _ (v.2.choose_spec : res (sect v) = res ⟨f, hf⟩).symm
    refine HomotopicOn.mono_rel (HomotopicOn.insert_cell hmeet ?_ ?_ hc) (support_mono hLS)
    · exact hf.1.mono (support_mono (Finset.subset_insert c S))
    · exact (sect v).2.2.1.trans hf.2.1.symm
  choose R hRE hRfin hR using key
  refine ⟨⋃ t ∈ T', R t, hT'.biUnion fun t _ => hRfin t, fun r hr => ?_, fun f hf hfg => ?_⟩
  · obtain ⟨t, -, hrt⟩ := mem_iUnion₂.1 hr
    exact ⟨(hRE t hrt).1, (hRE t hrt).2.2⟩
  · obtain ⟨t, ht, hft⟩ := hcl f (hf.mono (support_mono (Finset.subset_insert c S))) hfg
    obtain ⟨f', hf', hf't, hff'⟩ :=
      exists_homotopicOn_eqOn hS hins hLS (Finset.subset_insert c S) hf hft
    have hLins : support L ⊆ support (insert c S) :=
      support_mono (hLS.trans (Finset.subset_insert c S))
    have hf'g : EqOn f' g (support L) := (hff'.eqOn hLins).trans hfg
    obtain ⟨r, hr, hf'r⟩ := hR t f' ⟨hf', hf't, hf'g⟩
    exact ⟨r, mem_iUnion₂.2 ⟨t, ht, hr⟩, hff'.trans (isClosed_support _) hf'r hLins⟩

/-- **At most one class of extensions.**  If the homotopy groups of `X` in the dimensions of the
cells of `K` outside `L` are trivial, two maps on `K` with the same values on `L` are homotopic
relative to `L`. -/
theorem homotopicOn_of_subsingleton {L K : Finset (GridCell ι)} (hL : IsComplex L)
    (hK : IsComplex K) (hLK : L ⊆ K) {f f' : (ι → ℝ) → X} (hf : ContinuousOn f (support K))
    (hf' : ContinuousOn f' (support K)) (h : EqOn f f' (support L))
    (hsub : ∀ c ∈ K, c ∉ L → ∀ x : X, Subsingleton (π_ c.free.card X x)) :
    HomotopicOn (support K) (support L) f f' := by
  classical
  refine induction_on_cells hL hK hLK (fun S => S ⊆ K → HomotopicOn (support S) (support L) f f')
    (fun _ => HomotopicOn.of_eqOn (hf.mono (support_mono hLK)) h) ?_ subset_rfl
  rintro S c hLS hS hins hcK hcS hSK hmeet ih -
  have hS' : S ⊆ insert c S := Finset.subset_insert c S
  obtain ⟨f₁, hf₁, hf₁f, hff₁⟩ := exists_homotopicOn_eqOn hS hins hLS hS'
    (hf.mono (support_mono hSK)) (ih (hS'.trans hSK))
  have hcS' : c.carrier ⊆ support (insert c S) :=
    carrier_subset_support (Finset.mem_insert_self c S)
  obtain ⟨x, Ψ, hΨ⟩ := exists_difference_class c f₁ (hf₁.mono hcS')
  have := hsub c hcK (fun hc => hcS (hLS hc)) x
  have hbd : EqOn f' f₁ c.boundary := fun y hy =>
    (hf₁f (hmeet.symm.subset hy).2).symm
  have hc := hΨ ⟨f₁, hf₁.mono hcS', eqOn_refl _ _⟩
    ⟨f', hf'.mono ((carrier_subset_support hcK)), hbd⟩ (Subsingleton.elim _ _)
  exact hff₁.trans (isClosed_support _) ((HomotopicOn.insert_cell hmeet
    (hf₁.mono (support_mono hS')) hf₁f.symm hc).mono_rel (support_mono hLS))
    (support_mono (hLS.trans hS'))

end HomotopyFinite
