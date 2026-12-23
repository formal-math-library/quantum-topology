import Canon.Bridge.Proofs.Knot.Link
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Sheets
import Canon.Published3.Braid.ClosedBraidLink

/-!
# Strand systems and closed braids

A strand system is a motion of `n` distinct points in a plane which returns after one unit of time,
up to a permutation of the points.  It is an official closed braid, the time being measured in
turns instead of radians, and the links that the two sweep out in space are the same.

## Main results

* `Published3.Links.StrandSystems.systemEquiv`: strand systems are closed braids.
* `Published3.Links.StrandSystems.sweptCurve_eq`: the closed curves are the same.
* `Published3.Links.StrandSystems.exists_toLink_curve_eq`: the links are the same, up to the
  numbering of the components and the points at which these start.
* `Published3.Links.StrandSystems.isBraidOf_iff`: the strand system of a link around the axis is the
  closed braid that the link is.
-/

noncomputable section

open Real Function
open scoped Manifold ContDiff

namespace Published3.Links.StrandSystems

variable {n : ℕ}

/-- Strand systems are closed braids: the place of a point at the angle `s` is its place at the time
`s / 2π`. -/
def systemEquiv : Canon.StrandSystem n ≃ ClosedBraid n where
  toFun P :=
    { perm := P.perm
      strand := fun k s => Complex.equivRealProdCLM.symm (P.point k (s / (2 * π)))
      contDiff_strand := fun k =>
        Complex.equivRealProdCLM.symm.contDiff.comp ((P.contDiff k).comp (contDiff_id.div_const _))
      injective_strand := fun s => Complex.equivRealProdCLM.symm.injective.comp (P.injective _)
      strand_add_two_pi := fun k s => by
        rw [add_div, div_self (by positivity), P.point_add_one] }
  invFun B :=
    { perm := B.perm
      point := fun k t => Complex.equivRealProdCLM (B.strand k (2 * π * t))
      contDiff := fun k => Complex.equivRealProdCLM.contDiff.comp
        ((B.contDiff_strand k).comp (contDiff_const.mul contDiff_id))
      point_add_one := fun k t => by rw [mul_add, mul_one, B.strand_add_two_pi]
      injective := fun t => Complex.equivRealProdCLM.injective.comp (B.injective_strand _) }
  left_inv P := by
    obtain ⟨σ, f, h₁, h₂, h₃⟩ := P
    have : ∀ t : ℝ, 2 * π * t / (2 * π) = t := fun t => by field_simp
    simp [this]
  right_inv B := by
    obtain ⟨σ, f, h₁, h₂, h₃⟩ := B
    have : ∀ t : ℝ, 2 * π * (t / (2 * π)) = t := fun t => by field_simp
    simp only [this, ContinuousLinearEquiv.symm_apply_apply]

variable (P : Canon.StrandSystem n)

theorem cyl_page (k : Fin n) (t : ℝ) :
    Braid.ClosedBraid.cyl ((systemEquiv P).page k (2 * π * t)) (2 * π * t) =
      Canon.StrandSystem.sweep t (P.point k t) := by
  have : 2 * π * t / (2 * π) = t := by field_simp
  simp [systemEquiv, ClosedBraid.page, Braid.ClosedBraid.cyl, Canon.StrandSystem.sweep, this]

/-- The closed curve of a component of a strand system is the closed curve of the closed braid
through the same point. -/
theorem sweptCurve_eq (c : P.Component) (t : ℝ) :
    P.sweptCurve c t = (systemEquiv P).curve c.out (2 * π * t) := by
  rw [Canon.StrandSystem.sweptCurve, ← cyl_page, ClosedBraid.curve]
  have : ∀ d : ℝ, 2 * π * (d * t) = d * (2 * π * t) := fun d => by ring
  rw [this]
  rfl

/-- **The links agree.**  The official link of the closed braid is the link of the strand system, up
to the numbering of the components and the points at which they start. -/
theorem exists_toLink_curve_eq :
    ∃ e : Fin (Braid.ClosedBraid.numCycles P.perm) ≃ Fin P.toLink.numComponents,
      ∀ i, ∃ a : ℝ, ∀ t, (systemEquiv P).link i (2 * π * t) = P.toLink.curve (e i) (t + a) := by
  let f := Braid.ClosedBraid.cycleMin P.perm
  have hf := Braid.ClosedBraid.existsUnique_sameCycle_cycleMin P.perm
  have hbij : Bijective fun i => (Quotient.mk _ (f i) : P.Component) := by
    refine ⟨fun i j h => (hf (f j)).unique (Quotient.exact h) (.refl _ _), fun c => ?_⟩
    obtain ⟨i, hi, -⟩ := hf c.out
    exact ⟨i, (Quotient.sound hi).trans (Quotient.out_eq c)⟩
  refine ⟨(Equiv.ofBijective _ hbij).trans P.componentEquiv, fun i => ?_⟩
  set c : P.Component := Quotient.mk _ (f i)
  obtain ⟨k, hk⟩ : P.perm.SameCycle c.out (f i) := Quotient.exact (Quotient.out_eq c)
  have hd : minimalPeriod P.perm (f i) = P.turnCount c :=
    Braid.ClosedBraid.minimalPeriod_eq_of_sameCycle (Quotient.exact (Quotient.out_eq c)).symm
  have hd0 : (P.turnCount c : ℝ) ≠ 0 := by exact_mod_cast (P.turnCount_pos c).ne'
  refine ⟨k / P.turnCount c, fun t => ?_⟩
  refine Eq.trans ?_ (congrFun (P.curve_componentEquiv c) _).symm
  have e : (systemEquiv P).link i (2 * π * t) = (systemEquiv P).curve (f i) (2 * π * t) := rfl
  rw [e, ClosedBraid.curve, show minimalPeriod (systemEquiv P).perm (f i) = P.turnCount c from hd,
    show (P.turnCount c : ℝ) * (2 * π * t) = 2 * π * (P.turnCount c * t) by ring, cyl_page,
    Canon.StrandSystem.sweptCurve, mul_add, mul_div_cancel₀ _ hd0, P.point_add_intCast, hk,
    Canon.StrandSystem.sweep_add_int]

/-- Two closed braids with the same points in space are the same, up to the numbering of the
points. -/
theorem exists_equiv_strand_eq {m : ℕ} {B : ClosedBraid n} {B' : ClosedBraid m}
    (h : {x | ∃ (k : Fin n) (s : ℝ), x = Braid.ClosedBraid.cyl (B.page k s) s} =
      {x | ∃ (k : Fin m) (s : ℝ), x = Braid.ClosedBraid.cyl (B'.page k s) s}) :
    ∃ e : Fin n ≃ Fin m, ∀ k s, B.strand k s = B'.strand (e k) s := by
  have key : ∀ {a b : ℕ} {C : ClosedBraid a} {D : ClosedBraid b},
      {x | ∃ (k : Fin a) (s : ℝ), x = Braid.ClosedBraid.cyl (C.page k s) s} =
        {x | ∃ (k : Fin b) (s : ℝ), x = Braid.ClosedBraid.cyl (D.page k s) s} →
      ∀ k, ∃ j, ∀ s, C.strand k s = D.strand j s := by
    intro a b C D h k
    have hex : ∀ s, ∃ j, C.strand k s = D.strand j s := fun s => by
      obtain ⟨j, s', hj⟩ := h.subset ⟨k, s, rfl⟩
      obtain ⟨hp, l, hl⟩ := Braid.ClosedBraid.cyl_eq_cyl (C.page_fst_pos k s)
        (D.page_fst_pos j s') hj
      obtain ⟨j', rfl⟩ := (D.perm ^ l).surjective j
      rw [← Braid.ClosedBraid.apply_add_int_mul_two_pi D.perm D.page D.page_add_two_pi, ← hl,
        add_sub_cancel] at hp
      exact ⟨j', Complex.ext (neg_injective (exp_injective (congrArg Prod.fst hp)))
        (congrArg Prod.snd hp)⟩
    have hclosed : ∀ j, IsClosed {s | C.strand k s = D.strand j s} := fun j =>
      isClosed_eq (C.contDiff_strand k).continuous (D.contDiff_strand j).continuous
    obtain ⟨j, hj⟩ := hex 0
    have hcompl : {s | C.strand k s = D.strand j s}ᶜ =
        ⋃ i ∈ {i | i ≠ j}, {s | C.strand k s = D.strand i s} := by
      ext s
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · intro hs
        obtain ⟨i, hi⟩ := hex s
        exact ⟨i, fun e => hs (e ▸ hi), hi⟩
      · rintro ⟨i, hij, hi⟩ hs
        exact hij (D.injective_strand s (hi.symm.trans hs))
    have hclopen : IsClopen {s | C.strand k s = D.strand j s} :=
      ⟨hclosed j, isClosed_compl_iff.1 <| by
        rw [hcompl]
        exact (Set.toFinite _).isClosed_biUnion fun i _ => hclosed i⟩
    exact ⟨j, fun s => (hclopen.eq_univ ⟨0, hj⟩).symm.subset trivial⟩
  choose f hf using key h
  refine ⟨Equiv.ofBijective f ⟨fun k k' hk => B.injective_strand 0 ?_, fun j => ?_⟩, hf⟩
  · exact (hf k 0).trans (hk ▸ (hf k' 0).symm)
  · obtain ⟨k, hk⟩ := key h.symm j
    exact ⟨k, B'.injective_strand 0 ((hf k 0).symm.trans (hk 0).symm)⟩

/-- A link is braided about the vertical axis in one version exactly when it is in the other. -/
theorem isBraided_toPeriodOne_iff {m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    L.toPeriodOne.IsBraided ↔ L.IsClosedBraidAboutAxis := by
  have key : ∀ i t, Canon.Link.planeCross (L.toPeriodOne.shadow i t)
      (deriv (L.toPeriodOne.shadow i) t) = 2 * π * (L i (2 * π * t) 0 * deriv (L i) (2 * π * t) 1 -
        L i (2 * π * t) 1 * deriv (L i) (2 * π * t) 0) := fun i t => by
    have hd : HasDerivAt (fun s => L i (2 * π * s)) ((2 * π) • deriv (L i) (2 * π * t)) t := by
      have h := (((L.contDiff i).differentiable (by simp) (2 * π * t)).hasDerivAt).scomp t
        ((hasDerivAt_id t).const_mul (2 * π))
      rw [mul_one] at h
      exact h
    have hk (k : Fin 3) : HasDerivAt (fun s => L i (2 * π * s) k)
        (2 * π * deriv (L i) (2 * π * t) k) t := by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hd
    have hs : HasDerivAt (L.toPeriodOne.shadow i) _ t := (hk 0).prodMk (hk 1)
    rw [hs.deriv]
    simp only [Canon.Link.planeCross, Canon.Link.shadow, Knot.Link.toPeriodOne]
    ring
  have hpi : 0 < 2 * π := by positivity
  constructor
  · intro h i t
    have := (h i (t / (2 * π))).trans_eq (key i _)
    rw [mul_div_cancel₀ _ hpi.ne'] at this
    exact pos_of_mul_pos_right this hpi.le
  · exact fun h i t => (mul_pos hpi (h i _)).trans_eq (key i t).symm

/-- The point of a sheet of a braided link on the half-plane at an angle. -/
theorem sweep_sheetCoord {L : Canon.Link} (hb : L.IsBraided) (a : hb.Sheet) (φ : ℝ) :
    Canon.StrandSystem.sweep φ (hb.sheetCoord a φ) =
      L.curve a.1 (hb.paramAt a.1 (φ + (a.2 : ℕ))) := by
  set t := hb.paramAt a.1 (φ + (a.2 : ℕ)) with ht
  have h0 : L.planePoint a.1 t = Complex.exp (L.logShadow a.1 t) := (hb.exp_logShadow _ t).symm
  have hang : 2 * π * φ = (L.logShadow a.1 t).im - ((a.2 : ℕ) : ℤ) * (2 * π) := by
    have h := hb.turns_paramAt a.1 (φ + (a.2 : ℕ))
    rw [← ht, Canon.Link.turns, div_eq_iff (by positivity)] at h
    rw [h]
    push_cast
    ring
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp [Canon.Link.planePoint, Canon.Link.shadow, Complex.exp_re, Complex.exp_im] at hre him
  ext j
  fin_cases j
  · simp [Canon.StrandSystem.sweep, Canon.Link.IsBraided.sheetCoord, hang, hre, ← ht]
  · simp [Canon.StrandSystem.sweep, Canon.Link.IsBraided.sheetCoord, hang, him, ← ht]
  · simp [Canon.StrandSystem.sweep, Canon.Link.IsBraided.sheetCoord, ← ht]

variable {m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

theorem carrier_eq (hb : L.toPeriodOne.IsBraided) : L.carrier =
    {x | ∃ (k : Fin (Fintype.card hb.Sheet)) (s : ℝ),
      x = Braid.ClosedBraid.cyl ((systemEquiv hb.sheetSystem).page k s) s} := by
  have hpi : 2 * π ≠ 0 := by positivity
  have key : ∀ k φ, Braid.ClosedBraid.cyl ((systemEquiv hb.sheetSystem).page k (2 * π * φ))
      (2 * π * φ) = L.toPeriodOne.curve (hb.sheetOf k).1
        (hb.paramAt (hb.sheetOf k).1 (φ + ((hb.sheetOf k).2 : ℕ))) := fun k φ =>
    (cyl_page _ k φ).trans (sweep_sheetCoord hb _ φ)
  ext x
  simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, s, rfl⟩
    refine ⟨hb.sheetOf.symm (hb.selfSheet i), 2 * π * L.toPeriodOne.turns i (s / (2 * π)), ?_⟩
    rw [key, Equiv.apply_symm_apply]
    simp only [Canon.Link.IsBraided.selfSheet, Nat.cast_zero, add_zero]
    exact congrArg (L i) ((congrArg (2 * π * ·) (hb.paramAt_turns i _)).trans
      (mul_div_cancel₀ s hpi)).symm
  · rintro ⟨k, s, rfl⟩
    rw [← mul_div_cancel₀ s hpi, key]
    exact ⟨_, _, rfl⟩

/-- **The closed braid of a braided link.**  The closed braids that a link around the vertical axis
is are the strand system of its sheets, with any numbering of the points. -/
theorem isBraidOf_iff (hb : L.toPeriodOne.IsBraided) (B : ClosedBraid n) :
    B.IsBraidOf L ↔ ∃ e : Fin n ≃ Fin (Fintype.card hb.Sheet),
      ∀ k s, B.strand k s = (systemEquiv hb.sheetSystem).strand (e k) s := by
  constructor
  · exact fun h => exists_equiv_strand_eq (h.2.symm.trans (carrier_eq hb))
  · rintro ⟨e, he⟩
    refine ⟨(isBraided_toPeriodOne_iff L).1 hb, (carrier_eq hb).trans (Set.ext fun x => ?_)⟩
    have hp : ∀ k s, B.page k s = (systemEquiv hb.sheetSystem).page (e k) s := fun k s => by
      rw [ClosedBraid.page, he, ClosedBraid.page]
    simp only [Set.mem_ofPred_eq, hp]
    exact (e.exists_congr fun k => Iff.rfl).symm

end Published3.Links.StrandSystems
