/-
Charts of the homotopy quotient of an orbibundle.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Borel
import Canon.Lemmas.GromovWitten.Orbibundle.Slice

/-!
# Charts of the homotopy quotient of an orbibundle

A chart of an orbibundle times a slice of the homotopy quotient is a chart of the homotopy quotient
of the orbibundle: the finite group acts on it linearly, and two charts differ on a fibre by a
linear map.

## Main definitions

* `GromovWitten.Orbibundle.baseSlice`, `GromovWitten.Orbibundle.totalSlice`: the charts.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.Orbibundle

attribute [local instance] nonzeroSeqAction

variable {D v : ℕ} {B : Type} [TopologicalSpace B] {chart : B → OrbifoldChart D B}
  {w : Fin v → ℕ} (E : Orbibundle chart w) (b : B) (k : ℕ)

variable (chart) in
/-- A chart of the base times a slice. -/
def baseSlice (q : (Fin D → ℂ) × Hyperplane k) : HomotopyQuotient Unit (Still B) :=
  sliceMap (Still B) k ((chart b).toFun q.1, q.2)

variable (chart) in
/-- The charts of the base are continuous. -/
theorem continuousOn_baseSlice :
    ContinuousOn (baseSlice chart b k) ((chart b).source ×ˢ univ) :=
  (sliceMap (Still B) k).continuous.comp_continuousOn
    (((chart b).continuousOn.comp continuousOn_fst fun _ hq => hq.1).prodMk continuousOn_snd)

variable (chart) in
/-- The charts of the base are open. -/
theorem isOpen_image_baseSlice {O : Set ((Fin D → ℂ) × Hyperplane k)} (hO : IsOpen O)
    (h : O ⊆ (chart b).source ×ˢ univ) : IsOpen (baseSlice chart b k '' O) := by
  have hS : IsOpenMap fun u : ↥(chart b).source => ((chart b).toFun u.1 : Still B) := fun V hV => by
    rw [← image_image (chart b).toFun]
    exact (chart b).isOpen_image _ (Subtype.coe_image_subset _ _)
      ((chart b).isOpen_source.isOpenMap_subtype_val _ hV)
  have h1 : baseSlice chart b k '' O = sliceMap (Still B) k ''
      (Prod.map (fun u : ↥(chart b).source => ((chart b).toFun u.1 : Still B)) id ''
        ((fun p : ↥(chart b).source × Hyperplane k => (p.1.1, p.2)) ⁻¹' O)) := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ⟨(⟨q.1, (h hq).1⟩, q.2), hq, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨_, hp, rfl⟩
  rw [h1]
  exact isOpenMap_sliceMap k _ ((hS.prodMap IsOpenMap.id) _ (hO.preimage (by fun_prop)))

variable {b k} in
/-- Two points of a chart of the base are equal when the finite group moves one to the other. -/
theorem baseSlice_eq_iff {q q' : (Fin D → ℂ) × Hyperplane k} (hq : q.1 ∈ (chart b).source)
    (hq' : q'.1 ∈ (chart b).source) : baseSlice chart b k q = baseSlice chart b k q' ↔
      ∃ γ, ((chart b).act γ q.1, q.2) = q' := by
  refine (injective_sliceMap k).eq_iff.trans (Prod.ext_iff.trans ?_)
  refine (and_congr_left fun _ => (chart b).eq_iff _ hq _ hq').trans ?_
  exact ⟨fun ⟨⟨γ, h1⟩, h2⟩ => ⟨γ, Prod.ext h1 h2⟩,
    fun ⟨γ, h⟩ => ⟨⟨γ, congrArg Prod.fst h⟩, (Prod.ext_iff.1 h).2⟩⟩

/-- A chart of the total space times a slice. -/
def totalSlice (q : ((Fin D → ℂ) × Hyperplane k) × (Fin v → ℂ)) : HomotopyQuotient Unit E.Total :=
  sliceMap E.Total k ((E.chartAt b).toFun (q.1.1, q.2), q.1.2)

/-- The charts are continuous. -/
theorem continuousOn_totalSlice :
    ContinuousOn (E.totalSlice b k) (((E.chartAt b).source ×ˢ univ) ×ˢ univ) :=
  (sliceMap E.Total k).continuous.comp_continuousOn
    (((E.chartAt b).continuousOn.comp (by fun_prop) fun q hq => ⟨hq.1.1, mem_univ _⟩).prodMk
      (by fun_prop))

/-- The charts are open. -/
theorem isOpen_image_totalSlice {O : Set (((Fin D → ℂ) × Hyperplane k) × (Fin v → ℂ))}
    (hO : IsOpen O) (h : O ⊆ ((E.chartAt b).source ×ˢ univ) ×ˢ univ) :
    IsOpen (E.totalSlice b k '' O) := by
  let S : Set ((Fin D → ℂ) × (Fin v → ℂ)) := (E.chartAt b).source ×ˢ univ
  have hS : IsOpenMap fun q : ↥S => (E.chartAt b).toFun q.1 := fun V hV => by
    rw [← image_image (E.chartAt b).toFun]
    exact (E.chartAt b).isOpen_image _ (Subtype.coe_image_subset _ _)
      (((E.chartAt b).isOpen_source.prod isOpen_univ).isOpenMap_subtype_val _ hV)
  have h1 : E.totalSlice b k '' O = sliceMap E.Total k ''
      (Prod.map (fun q : ↥S => (E.chartAt b).toFun q.1) id ''
        ((fun p : ↥S × Hyperplane k => ((p.1.1.1, p.2), p.1.1.2)) ⁻¹' O)) := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ⟨(⟨(q.1.1, q.2), (h hq).1.1, mem_univ _⟩, q.1.2), hq, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨_, hp, rfl⟩
  rw [h1]
  exact isOpenMap_sliceMap k _ ((hS.prodMap IsOpenMap.id) _ (hO.preimage (by fun_prop)))

/-- Two points of a chart are equal when the finite group moves one to the other. -/
theorem totalSlice_eq_iff {q q' : ((Fin D → ℂ) × Hyperplane k) × (Fin v → ℂ)}
    (hq : q.1.1 ∈ (E.chartAt b).source) (hq' : q'.1.1 ∈ (E.chartAt b).source) :
    E.totalSlice b k q = E.totalSlice b k q' ↔ ∃ γ, (chart b).act γ q.1.1 = q'.1.1 ∧
      q.1.2 = q'.1.2 ∧ (E.chartAt b).rep γ q.2 = q'.2 := by
  refine (injective_sliceMap k).eq_iff.trans (Prod.ext_iff.trans ?_)
  refine (and_congr_left fun _ => (E.chartAt b).eq_iff _ hq _ hq' _ _).trans ?_
  exact ⟨fun ⟨⟨γ, h1, h2⟩, h3⟩ => ⟨γ, h1, h3, h2⟩, fun ⟨γ, h1, h3, h2⟩ => ⟨⟨γ, h1, h2⟩, h3⟩⟩

/-- The charts lie over those of the base. -/
theorem borelProj_totalSlice {q : (Fin D → ℂ) × Hyperplane k} (hq : q.1 ∈ (E.chartAt b).source)
    (y : Fin v → ℂ) : E.borelProj (E.totalSlice b k (q, y)) = baseSlice chart b k q :=
  congrArg (fun c : B => sliceMap (Still B) k (c, q.2)) ((E.chartAt b).proj_apply _ hq y)

/-- A chart contains all vectors over its part of the base. -/
theorem exists_totalSlice_eq {q : (Fin D → ℂ) × Hyperplane k} (hq : q.1 ∈ (E.chartAt b).source)
    {z : HomotopyQuotient Unit E.Total} (hz : E.borelProj z = baseSlice chart b k q) :
    ∃ y, E.totalSlice b k (q, y) = z := by
  obtain ⟨⟨x, e⟩, rfl⟩ := Quotient.mk_surjective z
  obtain ⟨t, ht⟩ := toOrbitSpace_eq_iff.1 hz.symm
  have h1 : E.proj (t.1 • x) = (chart b).toFun q.1 :=
    (E.proj_scale _ x).trans (congrArg Prod.fst ht)
  obtain ⟨y, hy⟩ := E.exists_toFun_eq hq h1
  refine ⟨y, toOrbitSpace_eq_iff.2 ⟨t, Prod.ext hy.symm ?_⟩⟩
  have h2 := congrArg Prod.snd ht
  exact h2

/-- Two charts differ on a fibre by a linear map. -/
theorem exists_linear_totalSlice {b b' : B} {k k' : ℕ} {q : (Fin D → ℂ) × Hyperplane k}
    {q' : (Fin D → ℂ) × Hyperplane k'} (hq : q.1 ∈ (E.chartAt b).source)
    (hq' : q'.1 ∈ (E.chartAt b').source) (h : baseSlice chart b k q = baseSlice chart b' k' q') :
    ∃ A : (Fin v → ℂ) ≃L[ℂ] (Fin v → ℂ), ∀ y,
      E.totalSlice b k (q, y) = E.totalSlice b' k' (q', A y) := by
  obtain ⟨t, h1, h2⟩ := sliceMap_eq_iff.1 h
  obtain ⟨A, hA⟩ := E.exists_linear b b' q.1 hq q'.1 hq' h1
  refine ⟨(ContinuousLinearEquiv.piCongrRight fun i =>
    ContinuousLinearEquiv.unitsEquivAut ℂ (t ^ w i)).trans A, fun y => ?_⟩
  refine sliceMap_eq_iff.2 ⟨t, ?_, h2⟩
  refine (E.scale_apply b q.1 hq t y).trans ((hA _).trans ?_)
  refine congrArg (fun z => (E.chartAt b').toFun (q'.1, A z)) (funext fun i => ?_)
  simp [weightScale, mul_comm]

/-- A vector of a chart lies on the zero section only when it vanishes. -/
theorem totalSlice_mem_range_borelZero {q : (Fin D → ℂ) × Hyperplane k}
    (hq : q.1 ∈ (E.chartAt b).source) {y : Fin v → ℂ} :
    E.totalSlice b k (q, y) ∈ range E.borelZero ↔ y = 0 := by
  rw [← E.toFun_mem_range_zero hq]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨⟨c, e⟩, rfl⟩ := Quotient.mk_surjective z
    obtain ⟨t, ht⟩ := toOrbitSpace_eq_iff.1 hz.symm
    have h1 : E.scale (t.1 ()) (E.zero c) = (E.chartAt b).toFun (q.1, y) := congrArg Prod.fst ht
    exact ⟨c, (E.scale_zero _ c).symm.trans h1⟩
  · rintro ⟨c, hc⟩
    exact ⟨sliceMap (Still B) k (c, q.2),
      congrArg (fun x => sliceMap E.Total k (x, q.2)) hc⟩

end GromovWitten.Orbibundle
