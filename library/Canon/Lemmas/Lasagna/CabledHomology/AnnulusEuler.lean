/-
The Euler characteristic of the surfaces of braid and annulus cobordisms.
-/
import Canon.Lasagna.Cable
import Canon.Lemmas.Bordism.EulerCharExamples
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Arc
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.SingularHomology.EulerUnion
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Euler characteristics of the cobordisms between cables

Finitely many paths in the product of a radius and the disc, no two meeting on one component of a
link, sweep out disjoint annuli in a tube of the link.  Their union has Euler characteristic `0`.
The surface of a braid cobordism is of this kind, and the surface of a dotted annulus cobordism
is of this kind after filling in the flat disc, so it has Euler characteristic `-1`.

## Main results

* `Lasagna.Diagram.IsBraid.eulerCharacteristic_eq`: it is `0`.
* `Lasagna.Diagram.IsDottedAnnulus.eulerCharacteristic_eq`: it is `-1`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function AlgebraicTopology

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

private instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The set swept out by finitely many paths `r ↦ (ρ j r, w j r)` in the product of a radius and
the disc of a component, turned once around the component. -/
def tubeSheets (T : Knot.Tube L) {ι : Type} (c : ι → Fin m) (ρ : ι → ℝ → ℝ) (w : ι → ℝ → ℂ)
    (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∃ (j : ι) (t : ℝ), ∃ r ∈ Icc a b,
    x = ρ j r • (T (c j) (t, w j r) : EuclideanSpace ℝ (Fin 4))}

/-- The set swept out by paths which do not meet is compact, and is of finite homology type with
Euler characteristic `0`. -/
theorem tubeSheets_euler (T : Knot.Tube L) {ι : Type} [Finite ι] (c : ι → Fin m)
    (ρ : ι → ℝ → ℝ) (w : ι → ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) (hρ : ∀ j, Continuous (ρ j))
    (hw : ∀ j, Continuous (w j)) (hpos : ∀ j, ∀ r ∈ Icc a b, 0 < ρ j r)
    (hinj : ∀ j j', ∀ r ∈ Icc a b, ∀ r' ∈ Icc a b, ρ j r = ρ j' r' → c j = c j' →
      w j r = w j' r' → j = j' ∧ r = r') :
    IsCompact (tubeSheets T c ρ w a b) ∧
      (∃ N, IsHomologyFinite (tubeSheets T c ρ w a b) N) ∧
      eulerCharacteristic (tubeSheets T c ρ w a b) = 0 := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let J := Icc a b
  have : ContractibleSpace J := (convex_Icc a b).contractibleSpace (nonempty_Icc.2 hab)
  have : CompactSpace J := isCompact_iff_compactSpace.1 isCompact_Icc
  let F : Fin n × J → ℝ → EuclideanSpace ℝ (Fin 4) := fun q t =>
    ρ (e.symm q.1) q.2 • (T (c (e.symm q.1)) (t, w (e.symm q.1) q.2) : EuclideanSpace ℝ (Fin 4))
  have hper : ∀ q, Periodic (F q) (2 * Real.pi) := fun q t => by simp only [F, T.periodic]
  let g : (Fin n × J) × AddCircle (2 * Real.pi) → EuclideanSpace ℝ (Fin 4) := fun p =>
    (hper p.1).lift p.2
  have hgc : Continuous g := by
    have hq : IsOpenQuotientMap (fun p : (Fin n × J) × ℝ =>
        ((p.1, (p.2 : AddCircle (2 * Real.pi))) : (Fin n × J) × AddCircle (2 * Real.pi))) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    rw [hq.isQuotientMap.continuous_iff]
    change Continuous fun p : (Fin n × J) × ℝ => F p.1 p.2
    have h1 : Continuous fun p : (Fin n × J) × ℝ => ((p.1.2 : ℝ), p.2) :=
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd
    refine (continuous_prod_of_discrete_left
      (f := fun p : Fin n × (J × ℝ) => F (p.1, p.2.1) p.2.2)).2
      (fun i => ?_) |>.comp (Homeomorph.prodAssoc (Fin n) J ℝ).continuous
    have hr : Continuous fun p : J × ℝ => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact ((hρ (e.symm i)).comp hr).smul (continuous_subtype_val.comp
      ((T.contMDiff (c (e.symm i))).continuous.comp
        (continuous_snd.prodMk ((hw (e.symm i)).comp hr))))
  have hgi : Injective g := by
    rintro ⟨q, x⟩ ⟨q', x'⟩ h
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective x'
    replace h : F q t = F q' t' := h
    have hn : ρ (e.symm q.1) q.2 = ρ (e.symm q'.1) q'.2 := by
      have := congrArg norm h
      simpa [F, norm_smul, abs_of_pos (hpos _ _ q.2.2), abs_of_pos (hpos _ _ q'.2.2)] using this
    simp only [F, hn] at h
    obtain ⟨hc, hwe, k, hk⟩ := T.injective
      (Subtype.ext (smul_right_injective _ (hpos _ _ q'.2.2).ne' h))
    obtain ⟨hj, hr⟩ := hinj _ _ _ q.2.2 _ q'.2.2 hn hc hwe
    refine Prod.ext (Prod.ext (e.symm.injective hj) (Subtype.ext hr)) ?_
    refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-k, ?_⟩)
    rw [zsmul_eq_mul]
    push_cast
    linarith
  have hr : range g = tubeSheets T c ρ w a b := by
    ext y
    constructor
    · rintro ⟨⟨q, x⟩, rfl⟩
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact ⟨_, t, _, q.2.2, rfl⟩
    · rintro ⟨j, t, r, hr, rfl⟩
      exact ⟨((e j, ⟨r, hr⟩), (t : AddCircle (2 * Real.pi))), by simp [g, F]⟩
  let Ψ : Circle × (Fin n × J) ≃ₜ tubeSheets T c ρ w a b :=
    ((Homeomorph.prodComm _ _).trans ((Homeomorph.refl _).prodCongr
      (AddCircle.homeomorphCircle (by positivity : (2 * Real.pi) ≠ 0)).symm)).trans
      ((hgc.isClosedEmbedding hgi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr))
  obtain ⟨h1, h2⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    ((isHomologyFinite_of_contractibleSpace (X := J)).fin_prod n).1
  exact ⟨hr ▸ isCompact_range hgc, ⟨_, h1.of_homeomorph Ψ⟩,
    (eulerCharacteristic_eq_of_homeomorph Ψ).symm.trans h2⟩

variable {k : (Fin m → ℕ) × (Fin m → ℕ)} {T : Knot.Tube L}

/-- The surface of a braid cobordism has Euler characteristic `0`. -/
theorem Diagram.IsBraid.eulerCharacteristic_eq {β : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T β) :
    eulerCharacteristic E.surface.carrier = 0 := by
  obtain ⟨hsm, -, -, hne⟩ := β.isBraidPath
  have h : tubeSheets T (fun a : Strand k => a.1) (fun _ r => r) β.path (1 / 2) 1 =
      E.surface.carrier := hE.2.1.symm
  rw [← h]
  refine (tubeSheets_euler T _ _ _ (by norm_num) (fun _ => continuous_id)
    (fun a => (hsm a).continuous) (fun _ r hr => show 0 < r by linarith [hr.1]) ?_).2.2
  intro a a' r hr r' _ he hc hw
  subst he
  exact ⟨hne a a' r hr hc hw, rfl⟩

/-- The arc of the born pair is injective. -/
theorem bornArc_injOn (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    InjOn (bornArc k i) (Icc 0 1) := by
  obtain ⟨δ, η, h⟩ := BornSphere.exists_arcBox k i
  intro s hs s' hs' e
  rw [← BornSphere.arcTube_ofReal, ← BornSphere.arcTube_ofReal] at e
  have hbox : ∀ u ∈ Icc (0 : ℝ) 1, (u : ℂ) ∈ BornSphere.arcBox δ η := fun u hu =>
    ⟨⟨by simp; linarith [h.pos, hu.1], by simp; linarith [h.pos, hu.2]⟩,
      ⟨by simp [h.thick_pos], by simp [h.thick_pos]⟩⟩
  exact Complex.ofReal_injective (h.injOn (hbox s hs) (hbox s' hs') e)

/-- With the flat disc of the dot filled in, the surface of a dotted annulus cobordism is a
union of annuli. -/
theorem annuli_euler (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    let X := strandCylinders T (fun (a : Strand k) _ => a.point) ∪
      {x : EuclideanSpace ℝ (Fin 4) | ∃ t : ℝ, ∃ s ∈ Icc (0 : ℝ) 1,
        x = bornRadius s • (T i (t, bornArc k i s) : EuclideanSpace ℝ (Fin 4))}
    IsCompact X ∧ (∃ N, IsHomologyFinite X N) ∧ eulerCharacteristic X = 0 := by
  intro X
  let ρ : Strand k ⊕ Unit → ℝ → ℝ :=
    Sum.elim (fun _ r => 1 / 2 + r / 2) fun _ => bornRadius
  let w : Strand k ⊕ Unit → ℝ → ℂ := Sum.elim (fun a _ => a.point) fun _ => bornArc k i
  let c : Strand k ⊕ Unit → Fin m := Sum.elim (fun a => a.1) fun _ => i
  have hU : tubeSheets T c ρ w 0 1 = X := by
    ext x
    constructor
    · rintro ⟨a | u, t, r, hr, rfl⟩
      · exact Or.inl ⟨a, t, 1 / 2 + r / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, rfl⟩
      · exact Or.inr ⟨t, r, hr, rfl⟩
    · rintro (⟨a, t, r, hr, rfl⟩ | ⟨t, r, hr, rfl⟩)
      · refine ⟨Sum.inl a, t, 2 * r - 1, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
        simp only [ρ, w, c, Sum.elim_inl]
        congr 1
        ring
      · exact ⟨Sum.inr (), t, r, hr, rfl⟩
  rw [← hU]
  refine tubeSheets_euler T c ρ w zero_le_one ?_ ?_ ?_ ?_
  · rintro (a | u) <;> simp only [ρ, Sum.elim_inl, Sum.elim_inr]
    · fun_prop
    · unfold bornRadius
      fun_prop
  · rintro (a | u) <;> simp only [w, Sum.elim_inl, Sum.elim_inr]
    · fun_prop
    · unfold bornArc
      fun_prop
  · rintro (a | u) r hr <;> simp only [ρ, Sum.elim_inl, Sum.elim_inr]
    · linarith [hr.1]
    · unfold bornRadius
      linarith [Real.sin_le_one (Real.pi * r)]
  · rintro (a | u) (a' | u') r hr r' hr' he hc hw <;>
      simp only [ρ, w, c, Sum.elim_inl, Sum.elim_inr] at he hc hw
    · exact ⟨congrArg Sum.inl (Strand.point_injective hc hw), by linarith⟩
    · exact absurd hw.symm (BornSphere.bornArc_ne_point k i hr' hc)
    · exact absurd hw (BornSphere.bornArc_ne_point k i hr hc.symm)
    · exact ⟨rfl, bornArc_injOn k i hr hr' hw⟩

/-- Removing an open flat disc of a ball from a compact set of finite homology type lowers the
Euler characteristic by `1`. -/
theorem eulerCharacteristic_sdiff_flatDisc (φ : Ball (Manifold.Orientation.euclidean 4))
    {S C : Set (EuclideanSpace ℝ (Fin 4))} (hS : IsCompact S) (hC : IsClosed C)
    (hfin : ∃ N, IsHomologyFinite S N) (hmeet : φ.toFun '' closedBall 0 1 ∩ S = φ.toFun '' flatDisc)
    (hflat : φ.toFun '' flatDisc ⊆ S) (hcar : C = S \ φ.toFun '' Metric.ball 0 1) :
    eulerCharacteristic C = eulerCharacteristic S - 1 := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  obtain ⟨V, -, hV, hs, hVi, -⟩ := φ.exists_open'
  let disc : ℂ → EuclideanSpace ℝ (Fin 4) := fun z => !₂[z.re, z.im, 0, 0]
  have hdc : Continuous disc := by simp only [disc]; fun_prop
  have hnorm : ∀ z, ‖disc z‖ = ‖z‖ := fun z => by
    simp [disc, EuclideanSpace.norm_eq, Fin.sum_univ_four, Complex.norm_def, Complex.normSq_apply,
      sq]
  have hdisc : ∀ z : closedBall (0 : ℂ) 1, disc z ∈ flatDisc := fun z =>
    ⟨(hnorm z).le.trans (mem_closedBall_zero_iff.1 z.2), by simp [disc], by simp [disc]⟩
  have hcb : ∀ z : closedBall (0 : ℂ) 1, disc z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun z => mem_closedBall_zero_iff.2 (hdisc z).1
  let h : Fin 1 → closedBall (0 : ℂ) 1 × PUnit.{1} → S := fun _ p =>
    ⟨φ.toFun (disc p.1), hflat ⟨_, hdisc p.1, rfl⟩⟩
  let A : Set S := Subtype.val ⁻¹' C
  have hc : Continuous (h 0) := ((hs.continuousOn.mono hV).comp_continuous
    (hdc.comp (continuous_subtype_val.comp continuous_fst)) fun p => hcb p.1).subtype_mk _
  have hi : ∀ a a' p q, h a p = h a' q → a = a' ∧ p = q := by
    intro a a' p q hpq
    refine ⟨Subsingleton.elim _ _, Prod.ext (Subtype.ext ?_) rfl⟩
    have h' : disc p.1 = disc q.1 := hVi (hV (hcb p.1)) (hV (hcb q.1)) (congrArg Subtype.val hpq)
    exact Complex.ext (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h')
      (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h')
  have hcov : ∀ x, x ∈ A ∨ ∃ a p, h a p = x := by
    intro x
    by_cases hx : (x : EuclideanSpace ℝ (Fin 4)) ∈ φ.toFun '' Metric.ball 0 1
    · obtain ⟨y, hy, hyx⟩ := hx
      obtain ⟨z, ⟨hz1, hz2, hz3⟩, hzx⟩ :=
        hmeet.subset ⟨⟨y, ball_subset_closedBall hy, hyx⟩, x.2⟩
      have hd : disc ⟨z 0, z 1⟩ = z := by
        ext j; fin_cases j <;> simp [disc, hz2, hz3]
      refine Or.inr ⟨0, (⟨⟨z 0, z 1⟩, ?_⟩, PUnit.unit), Subtype.ext ?_⟩
      · exact mem_closedBall_zero_iff.2 (by rw [← hnorm, hd]; exact hz1)
      · exact (congrArg φ.toFun hd).trans hzx
    · exact Or.inl (hcar.symm.subset ⟨x.2, hx⟩)
  have hbd : ∀ a p, h a p ∈ A ↔ ‖(p.1 : ℂ)‖ = 1 := by
    intro a p
    constructor
    · intro hp
      refine le_antisymm (mem_closedBall_zero_iff.1 p.1.2) (not_lt.1 fun hlt => ?_)
      exact (hcar.subset hp).2 ⟨_, mem_ball_zero_iff.2 ((hnorm p.1).trans_lt hlt), rfl⟩
    · intro hp
      refine hcar.symm.subset ⟨(h a p).2, fun ⟨y, hy, hyx⟩ => ?_⟩
      have hy' : y = disc p.1 := hVi (hV (ball_subset_closedBall hy)) (hV (hcb p.1)) hyx
      rw [mem_ball_zero_iff, hy', hnorm, hp] at hy
      exact lt_irrefl _ hy
  obtain ⟨hiff, hform⟩ := eulerCharacteristic_of_handles (hC.preimage continuous_subtype_val) h
    (fun a => Subsingleton.elim 0 a ▸ hc) hi hcov hbd
    (isHomologyFinite_of_contractibleSpace (X := PUnit.{1}))
  let heA : A ≃ₜ C :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun y => ⟨⟨y, (hcar.subset y.2).1⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hχ := hform (hiff.2 hfin)
  rw [eulerCharacteristic_eq_of_homeomorph heA,
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace PUnit.{1}] at hχ
  simp only [Nat.cast_one, mul_one] at hχ
  exact eq_sub_of_add_eq hχ.symm

/-- The surface of a dotted annulus cobordism has Euler characteristic `-1`: with the flat disc
of the dot it is a union of annuli. -/
theorem Diagram.IsDottedAnnulus.eulerCharacteristic_eq {i : Fin m}
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i))} (hE : E.IsDottedAnnulus T i) :
    eulerCharacteristic E.surface.carrier = -1 := by
  obtain ⟨-, hmeet, hflat, hcar, -⟩ := hE
  obtain ⟨hX, hfin, hχ⟩ := annuli_euler T k i
  obtain ⟨S, _, _, _, _, _, _, f, _, hf, -, -, -, -, -, hc, -⟩ :=
    E.surface.exists_parametrization'
  rw [eulerCharacteristic_sdiff_flatDisc (E.ball none) hX
    (hc ▸ (isCompact_range hf.continuous).isClosed) hfin hmeet
    (hflat.trans subset_union_right) hcar, hχ]
  rfl

end Lasagna

end
