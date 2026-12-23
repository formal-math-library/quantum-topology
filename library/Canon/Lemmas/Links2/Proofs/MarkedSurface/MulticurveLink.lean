/-
The links of the proofs on a marked surface, and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.TransverseMulticurve
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.StrandDirections
import Canon.Skein.MulticurveLinkRelations
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Links on a marked surface

A link of the proofs (`Canon.MarkedSurface.Link`) is a transverse multicurve with a height along
each curve, of which only the comparisons at common points of two strands matter.  An official link
(`Skein.MulticurveLink`) records these comparisons.  Forgetting the heights gives exactly the
official links whose curves are inner curves, and two links of the proofs give the same official
link exactly if they have the same curves, up to their numbering, with the same comparisons.  The
points, the directions of the strands and the layering are the same for both versions.

## Main definitions and results

* `Published2.Links.MarkedSurface.toMulticurveLink`: the official link of a link of the proofs.
* `Published2.Links.MarkedSurface.exists_toMulticurveLink_eq_iff`: the official links that occur.
* `Published2.Links.MarkedSurface.toMulticurveLink_eq_iff`: the links with the same official link.
* `Published2.Links.MarkedSurface.agreeOff_toMulticurveLink_iff`: the crossing data.
-/

noncomputable section

open Set Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface (CurveDiagram Link paramDomain innerDomain endParam endVelocity
  curveVelocityWithin)
open MulticurveLink (normParam)

variable {S : Canon.MarkedSurface}

/-! ### The curves of a diagram -/

/-- The velocity of a curve depends on its values at its parameters. -/
theorem curveVelocityWithin_congr {isArc : Bool} {c c' : ℝ → S.carrier}
    (h : EqOn c' c (paramDomain isArc)) :
    ∀ t ∈ paramDomain isArc, curveVelocityWithin S isArc c' t = curveVelocityWithin S isArc c t :=
  fun t ht => by
    rw [curveVelocityWithin, mfderivWithin_congr h (h ht)]
    rfl

/-- The conditions on a transverse multicurve concern the values of arcs on the unit interval
only. -/
theorem isTransverseMulticurve_congr {n : ℕ} {a : Fin n → Bool} {c c' : Fin n → ℝ → S.carrier}
    (h : Canon.MarkedSurface.IsTransverseMulticurve S a c)
    (hp : ∀ i, a i = false → Function.Periodic (c' i) 1)
    (he : ∀ i, EqOn (c' i) (c i) (paramDomain (a i))) :
    Canon.MarkedSurface.IsTransverseMulticurve S a c' := by
  have hv := fun i => curveVelocityWithin_congr (he i)
  have hi := fun i => Canon.MarkedSurface.innerDomain_subset (a i)
  have hend : ∀ {i}, a i = true → ∀ b, endParam b ∈ paramDomain (a i) := fun hi b =>
    hi ▸ Canon.MarkedSurface.endParam_mem_paramDomain b
  have hw : ∀ {i}, a i = true → ∀ b, endVelocity S (c' i) b = endVelocity S (c i) b :=
    fun {i} hi b => by
      have h1 := hv i _ (hend hi b)
      rw [hi] at h1
      rw [endVelocity, h1, endVelocity]
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨hp, fun i => (h2 i).congr (he i), fun i t ht => hv i t ht ▸ h3 i t ht, fun i hi b => ?_,
    fun i t ht => he i (hi i ht) ▸ h5 i t ht, fun i j s hs t ht e hne => ?_,
    fun i j k r hr s hs t ht e e' => ?_, fun i j hi hj a b e hne r hr => ?_⟩
  · rw [he i (hend hi b), hw hi]
    exact h4 i hi b
  · rw [he i (hi i hs), he j (hi j ht)] at e
    rw [hv i s (hi i hs), hv j t (hi j ht)]
    exact h6 i j s hs t ht e hne
  · rw [he i (hi i hr), he j (hi j hs)] at e
    rw [he j (hi j hs), he k (hi k ht)] at e'
    exact h7 i j k r hr s hs t ht e e'
  · rw [he i (hend hi a), he j (hend hj b)] at e
    rw [hw hi, hw hj]
    exact h8 i j hi hj a b e hne r hr

/-- The official parametrisation of a curve: an arc is continued by its end points. -/
def officialCurve (isArc : Bool) (c : ℝ → S.carrier) (t : ℝ) : S.carrier :=
  bif isArc then c (projIcc 0 1 zero_le_one t) else c t

/-- On its parameters a curve agrees with its official parametrisation. -/
theorem eqOn_officialCurve (isArc : Bool) (c : ℝ → S.carrier) :
    EqOn (officialCurve isArc c) c (paramDomain isArc) := by
  cases isArc
  · exact fun t _ => rfl
  · exact fun t ht => congrArg (fun s : Icc (0 : ℝ) 1 => c s) (projIcc_of_mem zero_le_one ht)

/-- The official parametrisations of the curves of a diagram. -/
theorem isTransverseMulticurve_officialCurve (D : CurveDiagram S) :
    Canon.MarkedSurface.IsTransverseMulticurve S D.isArc
      fun i => officialCurve (D.isArc i) (D.curve i) :=
  isTransverseMulticurve_congr D.isTransverse (fun i hi t => by
    simp only [officialCurve, hi, cond_false]
    exact D.isTransverse.periodic hi t) fun i => eqOn_officialCurve (D.isArc i) (D.curve i)

/-- The counted parameters are parameters. -/
theorem params_subset (isArc : Bool) : MarkedCurve.params (!isArc) ⊆ paramDomain isArc := by
  cases isArc
  · exact subset_univ _
  · exact subset_rfl

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- The curves of a diagram as official curves. -/
def toMarkedCurve (D : CurveDiagram S) (i : Fin D.numCurves) :
    MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier) :=
  ⟨(!D.isArc i, officialCurve (D.isArc i) (D.curve i)), by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := isTransverseMulticurve_officialCurve D
    have hd : paramDomain (D.isArc i) = MarkedCurve.domain (!D.isArc i) := by
      rw [← Export.paramDomain_eq_domain, Bool.not_not]
    refine ⟨fun hi => h1 i (by simpa using hi), fun hi t => ?_, hd ▸ h2 i, fun t ht h0 => ?_,
      fun hi => ?_, fun t ht => (h5 i t ?_).2⟩
    · obtain hi : D.isArc i = true := by simpa using hi
      simp only [officialCurve, hi, cond_true, projIcc_val]
    · refine h3 i t (hd ▸ ht) ?_
      rw [curveVelocityWithin, hd]
      exact DFunLike.congr_fun h0 1
    · obtain hi : D.isArc i = true := by simpa using hi
      exact ⟨(h4 i hi false).1, (h4 i hi true).1⟩
    · rw [← Bool.not_not (D.isArc i)]
      exact Export.mem_innerDomain_iff.2 ht⟩

/-- A finite family of official curves which is transverse in the sense of the proofs is the family
of official curves of a diagram. -/
theorem toMarkedCurve_mk {n : ℕ}
    {c : Fin n → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}
    (h : Canon.MarkedSurface.IsTransverseMulticurve S (fun i => !(c i).loop)
      fun i => (c i).toFun) : toMarkedCurve (⟨n, _, _, h⟩ : CurveDiagram S) = c := by
  refine funext fun i => Subtype.ext (Prod.ext (Bool.not_not _) (funext fun t => ?_))
  show officialCurve (!(c i).loop) (c i).toFun t = (c i).toFun t
  cases hi : (c i).loop
  exacts [((c i).2.2.1 hi t).symm, rfl]

open Classical in
/-- The strands of the curves of a diagram. -/
theorem mem_strands_toMarkedCurve_iff {D : CurveDiagram S} {i : Fin D.numCurves} {t : ℝ}
    {p : S.carrier} : (memberEquiv (toMarkedCurve D) i, t) ∈
        multicurveStrands (Finset.univ.val.map (toMarkedCurve D)) p ↔
      t ∈ MarkedCurve.params (!D.isArc i) ∧ D.curve i t = p :=
  (mem_multicurveStrands_iff _).trans (and_congr_right fun ht => by
    rw [← eqOn_officialCurve (D.isArc i) (D.curve i) (params_subset _ ht)]
    rfl)

/-- The curves of a diagram form an official transverse multicurve of inner curves. -/
theorem isTransverseMulticurve_toMarkedCurve (D : CurveDiagram S) :
    Skein.IsTransverseMulticurve (Finset.univ.val.map (toMarkedCurve D)) ∧
      ∀ i, IsInnerCurve (toMarkedCurve D i) := by
  refine (isTransverseMulticurve_iff (toMarkedCurve D)).1 ?_
  have h := isTransverseMulticurve_officialCurve D
  have he : (fun i => !(toMarkedCurve D i).loop) = D.isArc := funext fun i => Bool.not_not _
  rw [he]
  exact h

/-! ### The official link -/

open Classical in
/-- The official link with the given curves in which strands are compared by heights. -/
def ofHeights {n : ℕ} (c : Fin n → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier))
    (hc : Skein.IsTransverseMulticurve (Finset.univ.val.map c)) (height : Fin n → ℝ → ℝ)
    (hh : ∀ p ∉ S.marked, ∀ i j s t,
      (memberEquiv c i, s) ∈ multicurveStrands (Finset.univ.val.map c) p →
      (memberEquiv c j, t) ∈ multicurveStrands (Finset.univ.val.map c) p →
      height i s = height j t → i = j ∧ s = t) :
    MulticurveLink (𝓡∂ 2) (S.marked : Set S.carrier) where
  curves := Finset.univ.val.map c
  transverse := hc
  Over a b := ∃ p, a ∈ multicurveStrands (Finset.univ.val.map c) p ∧
    b ∈ multicurveStrands (Finset.univ.val.map c) p ∧
    height ((memberEquiv c).symm b.1) b.2 ≤ height ((memberEquiv c).symm a.1) a.2
  mem_of_over a b := fun ⟨p, ha, hb, _⟩ => ⟨p, ha, hb⟩
  over_total p a ha b hb := (le_total _ _).elim (fun h => .inr ⟨p, hb, ha, h⟩)
    fun h => .inl ⟨p, ha, hb, h⟩
  over_trans a b d := fun ⟨p, ha, hb, h⟩ ⟨q, hb', hd, h'⟩ =>
    ⟨p, ha, (hb'.2.symm.trans hb.2 : q = p) ▸ hd, h'.trans h⟩
  over_antisymm p hp a ha b hb := fun ⟨_, _, _, h⟩ ⟨_, _, _, h'⟩ => by
    obtain ⟨x, s⟩ := a
    obtain ⟨y, t⟩ := b
    obtain ⟨i, rfl⟩ := (memberEquiv c).surjective x
    obtain ⟨j, rfl⟩ := (memberEquiv c).surjective y
    simp only [Equiv.symm_apply_apply] at h h'
    obtain ⟨rfl, rfl⟩ := hh p hp i j s t ha hb (le_antisymm h' h)
    rfl

/-- **The official link of a link of the proofs**: the same curves, each strand being at or above
those which are not higher. -/
def toMulticurveLink (L : Link S) : MulticurveLink (𝓡∂ 2) (S.marked : Set S.carrier) :=
  ofHeights (toMarkedCurve L.toCurveDiagram) (isTransverseMulticurve_toMarkedCurve _).1 L.height
    fun p hp i j s t hs ht e => by
      have hs' := (mem_multicurveStrands_iff _).1 hs
      have ht' := (mem_multicurveStrands_iff _).1 ht
      obtain ⟨hsi, hs1⟩ := mem_innerDomain_of_notMem _ hs'.1 fun h => hp (hs'.2 ▸ h)
      obtain ⟨hti, ht1⟩ := mem_innerDomain_of_notMem _ ht'.1 fun h => hp (ht'.2 ▸ h)
      have hloop : ∀ i, (!(toMarkedCurve L.toCurveDiagram i).loop) = L.isArc i :=
        fun i => Bool.not_not _
      rw [hloop] at hsi hti
      by_contra hne
      refine L.height_ne i j s hsi t hti ((mem_strands_toMarkedCurve_iff.1 hs).2.trans
        (mem_strands_toMarkedCurve_iff.1 ht).2.symm) ?_ e
      rintro ⟨rfl, k, hk⟩
      exact hne ⟨rfl, (eq_of_eq_add_intCast hs'.1 hs1 ht'.1 ht1 hk).symm⟩

/-! ### The official links that occur -/

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- Values at finitely many counted parameters of a curve are those of a continuous function, which
for a loop has period one. -/
theorem exists_continuous_eqOn (loop : Bool) {T : Set ℝ} (hT : T.Finite)
    (hTp : T ⊆ MarkedCurve.params loop) (r : ℝ → ℝ) :
    ∃ h : ℝ → ℝ, Continuous h ∧ (loop = true → Function.Periodic h 1) ∧ EqOn h r T := by
  classical
  set s : Finset ℝ := insert 0 (insert 1 hT.toFinset)
  set v : ℝ → ℝ := fun t => if loop = true ∧ t = 1 then r 0 else r t with hv
  set P := Lagrange.interpolate s id v
  have hP : ∀ t ∈ s, P.eval t = v t := fun t ht =>
    Lagrange.eval_interpolate_at_node v (injOn_id _) ht
  have hTs : ∀ t ∈ T, t ∈ s := fun t ht => by simp [s, ht]
  cases loop
  · exact ⟨fun t => P.eval t, P.continuous, by simp, fun t ht => by simp [hP t (hTs t ht), hv]⟩
  · refine ⟨(fun t => P.eval t) ∘ Int.fract, ContinuousOn.comp_fract'' P.continuous.continuousOn ?_,
      fun _ t => by simp, fun t ht => ?_⟩
    · simp [hP 0 (by simp [s]), hP 1 (by simp [s]), hv]
    · have h1 := hTp ht
      simp only [MarkedCurve.params, if_true] at h1
      simp [Int.fract_eq_self.2 h1, hP t (hTs t ht), hv, h1.2.ne]

/-- **Links.**  An official link comes from a link of the proofs exactly if its curves are inner
curves. -/
theorem exists_toMulticurveLink_eq_iff
    {X : MulticurveLink (𝓡∂ 2) (S.marked : Set S.carrier)} :
    (∃ L : Link S, toMulticurveLink L = X) ↔ ∀ c ∈ X.curves, IsInnerCurve c := by
  classical
  constructor
  · rintro ⟨L, rfl⟩ c hc
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1
      (show c ∈ Finset.univ.val.map (toMarkedCurve L.toCurveDiagram) from hc)
    exact (isTransverseMulticurve_toMarkedCurve L.toCurveDiagram).2 i
  · intro hX
    obtain ⟨X, tr, Over, h1, h2, h3, h4⟩ := X
    obtain ⟨n, c, rfl⟩ : ∃ (n : ℕ) (c : Fin n → _), Finset.univ.val.map c = X := by
      refine ⟨X.toList.length, X.toList.get, ?_⟩
      rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
    have hc : ∀ i, IsInnerCurve (c i) := fun i =>
      hX _ (Multiset.mem_map_of_mem c (Finset.mem_univ_val i))
    let D : CurveDiagram S := ⟨n, fun i => !(c i).loop, fun i => (c i).toFun,
      (isTransverseMulticurve_iff c).2 ⟨tr, hc⟩⟩
    -- finitely many strands run through a point, and their comparison is that of the numbers of
    -- strands below them
    have hfin : ∀ p, (multicurveStrands (Finset.univ.val.map c) p).Finite := by
      intro p
      by_cases hp : p ∈ S.marked
      · refine (finite_univ.prod ((finite_singleton (1 : ℝ)).insert 0)).subset ?_
        rintro ⟨x, t⟩ ⟨ht, rfl⟩
        obtain ⟨-, b, rfl⟩ := exists_eq_endParam x.1 ht hp
        exact ⟨mem_univ _, by cases b <;> simp [endParam]⟩
      · exact finite_of_encard_le_coe ((tr p).2 hp)
    let r : Multiset.ToType (Finset.univ.val.map c) × ℝ → ℕ := fun a => {b | Over a b}.ncard
    have hr : ∀ p, ∀ a ∈ multicurveStrands (Finset.univ.val.map c) p,
        ∀ b ∈ multicurveStrands (Finset.univ.val.map c) p, (Over a b ↔ r b ≤ r a) := by
      intro p a ha b hb
      have hf : ∀ {a}, a ∈ multicurveStrands (Finset.univ.val.map c) p → {b | Over a b}.Finite :=
        fun {a} ha => (hfin p).subset fun b hb => by
          obtain ⟨q, hq, hq'⟩ := h1 a b hb
          exact (hq.2.symm.trans ha.2 : q = p) ▸ hq'
      refine ⟨fun h => ncard_le_ncard (fun d hd => h3 a b d h hd) (hf ha), fun h => ?_⟩
      by_contra hab
      have hba := (h2 p a ha b hb).resolve_left hab
      refine h.not_gt (ncard_lt_ncard ⟨fun d hd => h3 b a d hba hd, fun hs => hab (hs ?_)⟩ (hf hb))
      exact (h2 p b hb b hb).elim id id
    -- heights with these values at the common points
    have hcross : ∀ p ∉ S.marked, ∀ i s j t,
        (memberEquiv c i, s) ∈ multicurveStrands (Finset.univ.val.map c) p →
        (memberEquiv c j, t) ∈ multicurveStrands (Finset.univ.val.map c) p →
        ¬(i = j ∧ s = t) → p ∈ D.crossingPoints := by
      intro p hp i s j t hs ht hne
      rw [mem_multicurveStrands_iff] at hs ht
      obtain ⟨hsi, hs1⟩ := mem_innerDomain_of_notMem _ hs.1 fun h => hp (hs.2 ▸ h)
      obtain ⟨hti, ht1⟩ := mem_innerDomain_of_notMem _ ht.1 fun h => hp (ht.2 ▸ h)
      refine ⟨i, j, s, hsi, t, hti, hs.2, ht.2, ?_⟩
      rintro ⟨rfl, k, hk⟩
      exact hne ⟨rfl, (eq_of_eq_add_intCast hs.1 hs1 ht.1 ht1 hk).symm⟩
    let T : Fin n → Set ℝ := fun i => {t | t ∈ MarkedCurve.params (c i).loop ∧
      (c i).toFun t ∈ (S.marked : Set S.carrier) ∪ D.crossingPoints}
    have hT : ∀ i, (T i).Finite := fun i => by
      refine ((S.marked.finite_toSet.union D.finite_crossingPoints).biUnion fun p _ =>
        (hfin p).preimage (f := fun t => (memberEquiv c i, t))
          fun _ _ _ _ h => congrArg Prod.snd h).subset fun t ht => ?_
      exact mem_biUnion ht.2 ((mem_multicurveStrands_iff c).2 ⟨ht.1, rfl⟩)
    choose height hcont hper hheight using fun i => exists_continuous_eqOn (c i).loop (hT i)
      (fun t ht => ht.1) fun t => (r (memberEquiv c i, t) : ℝ)
    have hle : ∀ p i s j t, (memberEquiv c i, s) ∈ multicurveStrands (Finset.univ.val.map c) p →
        (memberEquiv c j, t) ∈ multicurveStrands (Finset.univ.val.map c) p →
        (Over (memberEquiv c i, s) (memberEquiv c j, t) ↔ height j t ≤ height i s) := by
      intro p i s j t hs ht
      by_cases hst : i = j ∧ s = t
      · obtain ⟨rfl, rfl⟩ := hst
        exact iff_of_true ((h2 p _ hs _ hs).elim id id) le_rfl
      · have hp : p ∈ (S.marked : Set S.carrier) ∪ D.crossingPoints := by
          by_cases hp : p ∈ S.marked
          exacts [.inl hp, .inr (hcross p hp i s j t hs ht hst)]
        have h5 := (mem_multicurveStrands_iff c).1 hs
        have h6 := (mem_multicurveStrands_iff c).1 ht
        rw [hheight i (show s ∈ T i from ⟨h5.1, h5.2.symm ▸ hp⟩),
          hheight j (show t ∈ T j from ⟨h6.1, h6.2.symm ▸ hp⟩), Nat.cast_le]
        exact hr p _ hs _ ht
    have hne : ∀ p ∉ S.marked, ∀ i j s t,
        (memberEquiv c i, s) ∈ multicurveStrands (Finset.univ.val.map c) p →
        (memberEquiv c j, t) ∈ multicurveStrands (Finset.univ.val.map c) p →
        height i s = height j t → i = j ∧ s = t := by
      intro p hp i j s t hs ht h
      have h5 := h4 p hp _ hs _ ht ((hle p i s j t hs ht).2 h.ge) ((hle p j t i s ht hs).2 h.le)
      exact ⟨(memberEquiv c).injective (congrArg Prod.fst h5), congrArg Prod.snd h5⟩
    have hnorm : ∀ i t, height i (normParam (c i).loop t) = height i t := fun i t => by
      cases hi : (c i).loop
      · rfl
      · have h5 := (hper i hi).sub_int_mul_eq ⌊t⌋ (x := t)
        rwa [mul_one] at h5
    refine ⟨⟨D, height, hcont, fun i hi => hper i (by simpa [D] using hi),
      fun i j s hs t ht e hst h => hst ?_⟩, ?_⟩
    · have hstr : ∀ {i t p}, t ∈ innerDomain (!(c i).loop) → (c i).toFun t = p →
          (memberEquiv c i, normParam (c i).loop t) ∈
            multicurveStrands (Finset.univ.val.map c) p := fun {i t p} ht hp =>
        (mem_multicurveStrands_iff c).2
          ⟨(normParam_mem (c i) ht).1, (toFun_normParam (c i) t).trans hp⟩
      obtain ⟨rfl, h5⟩ := hne _ (D.isTransverse.notMem_marked hs) i j _ _ (hstr hs rfl)
        (hstr ht e.symm) (by rw [hnorm, hnorm, h])
      exact ⟨rfl, exists_eq_add_of_normParam_eq h5⟩
    · have key : ∀ (c' : Fin n → _), c' = c → ∀ tr' hh', ofHeights c' tr' height hh' =
          ⟨Finset.univ.val.map c, tr, Over, h1, h2, h3, h4⟩ := by
        rintro c' rfl tr' hh'
        simp only [ofHeights, MulticurveLink.mk.injEq, heq_eq_eq, true_and]
        funext ⟨x, s⟩ ⟨y, t⟩
        obtain ⟨i, rfl⟩ := (memberEquiv c').surjective x
        obtain ⟨j, rfl⟩ := (memberEquiv c').surjective y
        simp only [Equiv.symm_apply_apply]
        refine propext ⟨fun ⟨p, hs, ht, h⟩ => (hle p i s j t hs ht).2 h, fun h => ?_⟩
        obtain ⟨p, hs, ht⟩ := h1 _ _ h
        exact ⟨p, hs, ht, (hle p i s j t hs ht).1 h⟩
      exact key _ (toMarkedCurve_mk D.isTransverse) _ _

/-! ### Points, directions and layering -/

variable {L L' : Link S} {p : S.carrier} {v w : EuclideanSpace ℝ (Fin 2)}

open Classical in
/-- The strands of the official link are compared by the heights. -/
theorem over_toMulticurveLink_iff {i j : Fin L.numCurves} {s t : ℝ} :
    (toMulticurveLink L).Over (memberEquiv (toMarkedCurve L.toCurveDiagram) i, s)
        (memberEquiv (toMarkedCurve L.toCurveDiagram) j, t) ↔
      s ∈ MarkedCurve.params (!L.isArc i) ∧ t ∈ MarkedCurve.params (!L.isArc j) ∧
        L.curve i s = L.curve j t ∧ L.height j t ≤ L.height i s := by
  show (∃ p, _ ∧ _ ∧ _) ↔ _
  simp only [Equiv.symm_apply_apply]
  constructor
  · rintro ⟨p, hs, ht, h⟩
    obtain ⟨hs, hp⟩ := mem_strands_toMarkedCurve_iff.1 hs
    obtain ⟨ht, hp'⟩ := mem_strands_toMarkedCurve_iff.1 ht
    exact ⟨hs, ht, hp.trans hp'.symm, h⟩
  · rintro ⟨hs, ht, e, h⟩
    exact ⟨_, mem_strands_toMarkedCurve_iff.2 ⟨hs, rfl⟩,
      mem_strands_toMarkedCurve_iff.2 ⟨ht, e.symm⟩, h⟩

/-- The official curves have the same points. -/
theorem range_toMarkedCurve (D : CurveDiagram S) (i : Fin D.numCurves) :
    range (toMarkedCurve D i).toFun = D.component i := by
  show range (officialCurve (D.isArc i) (D.curve i)) = D.curve i '' paramDomain (D.isArc i)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    cases hi : D.isArc i
    · exact ⟨t, trivial, rfl⟩
    · exact ⟨_, (projIcc (0 : ℝ) 1 zero_le_one t).2, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, eqOn_officialCurve _ _ ht⟩

/-- The official link has the same points. -/
theorem carrier_toMulticurveLink (L : Link S) : (toMulticurveLink L).carrier = L.image := by
  ext x
  simp only [MulticurveLink.carrier, mem_iUnion]
  constructor
  · rintro ⟨c, hc, hx⟩
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1
      (show c ∈ Finset.univ.val.map (toMarkedCurve L.toCurveDiagram) from hc)
    exact mem_iUnion.2 ⟨i, range_toMarkedCurve _ i ▸ hx⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨_, Multiset.mem_map_of_mem _ (Finset.mem_univ_val i),
      (range_toMarkedCurve _ i).symm ▸ hi⟩

/-- A curve of a diagram leaves its points along its velocity, at the final end of an arc along the
opposite vector. -/
theorem outward_toMarkedCurve {D : CurveDiagram S} {i : Fin D.numCurves} {t : ℝ}
    (ht : t ∈ paramDomain (D.isArc i)) : (toMarkedCurve D i).outward t =
      (if t = 1 then (-1 : ℝ) else 1) • curveVelocityWithin S (D.isArc i) (D.curve i) t := by
  have h := curveVelocityWithin_toFun (toMarkedCurve D i) t
  rw [show (!(toMarkedCurve D i).loop) = D.isArc i from Bool.not_not _] at h
  have h' : curveVelocityWithin S (D.isArc i) (toMarkedCurve D i).toFun t = _ :=
    curveVelocityWithin_congr (eqOn_officialCurve (D.isArc i) (D.curve i)) t ht
  rw [← h', h]
  by_cases h1 : t = 1
  · rw [if_pos h1]
    exact (if_pos h1).trans (neg_one_smul ℝ (_ : EuclideanSpace ℝ (Fin 2))).symm
  · rw [if_neg h1]
    exact (if_neg h1).trans (one_smul ℝ (_ : EuclideanSpace ℝ (Fin 2))).symm

open Classical in
/-- The official link has the same directions of strands. -/
theorem hasDirection_toMulticurveLink_iff {i : Fin L.numCurves} {t : ℝ} :
    (toMulticurveLink L).HasDirection p (memberEquiv (toMarkedCurve L.toCurveDiagram) i, t) v ↔
      t ∈ MarkedCurve.params (!L.isArc i) ∧ L.curve i t = p ∧ L.IsStrandDirection i t v := by
  refine (and_congr_left' (mem_strands_toMarkedCurve_iff (D := L.toCurveDiagram))).trans ?_
  rw [and_assoc]
  refine and_congr_right fun ht => and_congr_right fun hp => ?_
  have ht' := params_subset _ ht
  have hv : curveVelocityWithin S (L.isArc i) (L.curve i) t ≠ 0 := L.isTransverse.2.2.1 i t ht'
  have hM := L.isTransverse.mem_marked_iff ht'
  rw [hp] at hM
  rw [memberEquiv_fst, outward_toMarkedCurve ht']
  unfold CurveDiagram.IsStrandDirection
  set u := curveVelocityWithin S (L.isArc i) (L.curve i) t
  set ε : ℝ := if t = 1 then -1 else 1 with hε
  have hε2 : ε * ε = 1 := by rw [hε]; split_ifs <;> norm_num
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε2
  have hu : ∀ r : ℝ, r • u = (r * ε) • ε • u := fun r => by
    rw [smul_smul, mul_assoc, hε2, mul_one]
  constructor
  · rintro ⟨hv0, h | ⟨hpM, h⟩⟩
    · obtain ⟨r, hr, rfl⟩ := h.exists_pos_right hv0 (smul_ne_zero hε0 hv)
      refine ⟨r * ε, mul_ne_zero hr.ne' hε0, fun _ => ⟨fun h0 => ?_, fun h1 => ?_⟩,
        (mul_smul _ _ _).symm⟩
      · rwa [hε, if_neg (by rw [h0]; exact zero_ne_one), mul_one]
      · rw [hε, if_pos h1]
        linarith
    · obtain ⟨r, hr, rfl⟩ := h.exists_pos_right hv0 (neg_ne_zero.2 (smul_ne_zero hε0 hv))
      have hend : L.isArc i = true → ∀ b, t ≠ endParam b := fun hi b hb =>
        hpM (hM.2 ⟨hi, b, hb⟩)
      exact ⟨-(r * ε), neg_ne_zero.2 (mul_ne_zero hr.ne' hε0), fun hi =>
        ⟨fun h0 => (hend hi false h0).elim, fun h1 => (hend hi true h1).elim⟩,
        by rw [smul_neg, neg_smul, mul_smul]⟩
  · rintro ⟨r, hr, hri, rfl⟩
    refine ⟨smul_ne_zero hr hv, ?_⟩
    have hpos : 0 < r * ε → SameRay ℝ (r • u) (ε • u) := fun h => by
      rw [hu]
      exact SameRay.sameRay_pos_smul_left _ h
    by_cases hpM : p ∈ S.marked
    · obtain ⟨hi, b, hb⟩ := hM.1 hpM
      refine .inl (hpos ?_)
      cases b
      · rw [hε, if_neg (by rw [hb]; exact zero_ne_one), mul_one]
        exact (hri hi).1 hb
      · rw [hε, if_pos (show t = 1 from hb)]
        linarith [(hri hi).2 hb]
    · rcases (mul_ne_zero hr hε0).lt_or_gt with h | h
      · refine .inr ⟨hpM, ?_⟩
        rw [hu, ← neg_neg (r * ε), neg_smul, ← smul_neg]
        exact SameRay.sameRay_pos_smul_left _ (neg_pos.2 h)
      · exact .inl (hpos h)

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- A strand passes through its counted parameter, with the same directions and the same height. -/
theorem exists_params {i : Fin L.numCurves} {t : ℝ} (ht : t ∈ paramDomain (L.isArc i)) :
    ∃ s ∈ MarkedCurve.params (!L.isArc i), L.curve i s = L.curve i t ∧
      L.height i s = L.height i t ∧
      ∀ v, L.IsStrandDirection i t v → L.IsStrandDirection i s v := by
  cases hi : L.isArc i
  · refine ⟨Int.fract t, by simp [MarkedCurve.params, Int.fract_nonneg, Int.fract_lt_one], ?_, ?_,
      ?_⟩
    · have h := (L.isTransverse.periodic hi).sub_int_mul_eq ⌊t⌋ (x := t)
      rwa [mul_one] at h
    · have h := (L.periodic_height i hi).sub_int_mul_eq ⌊t⌋ (x := t)
      rwa [mul_one] at h
    · rintro v ⟨r, hr, hri, rfl⟩
      refine ⟨r, hr, fun h => absurd (hi ▸ h) (by simp), ?_⟩
      have h := L.isTransverse.contMDiffOn i
      rw [hi] at h ⊢
      have h1 := Canon.MarkedSurface.curveVelocityWithin_add_intCast h
        (L.isTransverse.periodic hi) t (-⌊t⌋)
      rw [Int.cast_neg, ← sub_eq_add_neg] at h1
      exact congrArg (r • ·) h1.symm
  · rw [hi] at ht
    exact ⟨t, ht, rfl, rfl, fun _ => id⟩

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- A direction at a point determines the counted parameter of its strand. -/
theorem strand_unique {i j : Fin L.numCurves} {s t : ℝ} (hs : s ∈ MarkedCurve.params (!L.isArc i))
    (ht : t ∈ MarkedCurve.params (!L.isArc j)) (he : L.curve i s = L.curve j t)
    (hv : L.IsStrandDirection i s v) (hv' : L.IsStrandDirection j t v) : i = j ∧ t = s := by
  obtain ⟨rfl, ⟨k, hk⟩, h⟩ := hv.unique hv' (params_subset _ hs) (params_subset _ ht) he
  refine ⟨rfl, ?_⟩
  cases hi : L.isArc i
  · rw [hi] at hs ht
    exact eq_of_eq_add_intCast hs (ne_of_lt hs.2) ht (ne_of_lt ht.2) hk
  · exact h hi

/-- The official link is layered as the link of the proofs: a strand is at or above another exactly
if the other is not over it. -/
theorem above_toMulticurveLink_iff : (toMulticurveLink L).Above p v w ↔
    v ∈ L.directions p ∧ w ∈ L.directions p ∧ ¬L.IsOver p w v := by
  classical
  constructor
  · rintro ⟨⟨x, s⟩, ⟨y, t⟩, hv, hw, h⟩
    obtain ⟨i, rfl⟩ := (memberEquiv (toMarkedCurve L.toCurveDiagram)).surjective x
    obtain ⟨j, rfl⟩ := (memberEquiv (toMarkedCurve L.toCurveDiagram)).surjective y
    obtain ⟨hs, hsp, hv⟩ := hasDirection_toMulticurveLink_iff.1 hv
    obtain ⟨ht, htp, hw⟩ := hasDirection_toMulticurveLink_iff.1 hw
    refine ⟨⟨i, s, params_subset _ hs, hsp, hv⟩, ⟨j, t, params_subset _ ht, htp, hw⟩, ?_⟩
    rintro ⟨j', t', ht', i', s', hs', htp', hsp', hlt, hw', hv'⟩
    obtain ⟨t₁, ht₁, e₁, h₁, hw₁⟩ := exists_params ht'
    obtain ⟨s₁, hs₁, e₂, h₂, hv₁⟩ := exists_params hs'
    obtain ⟨rfl, rfl⟩ := strand_unique ht ht₁ (by rw [e₁, htp, htp']) hw (hw₁ _ hw')
    obtain ⟨rfl, rfl⟩ := strand_unique hs hs₁ (by rw [e₂, hsp, hsp']) hv (hv₁ _ hv')
    rw [← h₁, ← h₂] at hlt
    exact hlt.not_ge (over_toMulticurveLink_iff.1 h).2.2.2
  · rintro ⟨⟨i, s, hs, hsp, hv⟩, ⟨j, t, ht, htp, hw⟩, h⟩
    obtain ⟨s₁, hs₁, e₁, -, hv₁⟩ := exists_params hs
    obtain ⟨t₁, ht₁, e₂, -, hw₁⟩ := exists_params ht
    refine ⟨_, _, hasDirection_toMulticurveLink_iff.2 ⟨hs₁, e₁.trans hsp, hv₁ _ hv⟩,
      hasDirection_toMulticurveLink_iff.2 ⟨ht₁, e₂.trans htp, hw₁ _ hw⟩,
      over_toMulticurveLink_iff.2 ⟨hs₁, ht₁, by rw [e₁, e₂, hsp, htp], not_lt.1 fun hlt => h ?_⟩⟩
    exact ⟨j, t₁, params_subset _ ht₁, i, s₁, params_subset _ hs₁, e₂.trans htp, e₁.trans hsp, hlt,
      hw₁ _ hw, hv₁ _ hv⟩

/-- A strand is over another in the sense of the proofs exactly if it is officially at or above it,
and not conversely. -/
theorem isOver_iff : L.IsOver p v w ↔
    (toMulticurveLink L).Above p v w ∧ ¬(toMulticurveLink L).Above p w v := by
  rw [above_toMulticurveLink_iff, above_toMulticurveLink_iff]
  have hd : L.IsOver p v w → v ∈ L.directions p ∧ w ∈ L.directions p :=
    fun ⟨i, s, hs, j, t, ht, e, e', _, hv, hw⟩ => ⟨⟨i, s, hs, e, hv⟩, j, t, ht, e', hw⟩
  refine ⟨fun h => ⟨⟨(hd h).1, (hd h).2, h.asymm⟩, fun h' => h'.2.2 h⟩, fun ⟨h, h'⟩ => ?_⟩
  by_contra hn
  exact h' ⟨h.2.1, h.1, hn⟩

/-- **The crossing data.**  Two links of the proofs have the same points with the same crossing data
exactly if their official links have the same points with the same layering. -/
theorem agreeOff_toMulticurveLink_iff :
    (toMulticurveLink L).AgreeOff (toMulticurveLink L') ∅ ↔
      L.image = L'.image ∧ L.IsOver = L'.IsOver := by
  rw [MulticurveLink.AgreeOff, carrier_toMulticurveLink, carrier_toMulticurveLink, sdiff_empty,
    sdiff_empty]
  refine and_congr_right fun he => ⟨fun h => ?_, fun h p _ v w => ?_⟩
  · funext p v w
    exact propext (by rw [isOver_iff, isOver_iff, h p (notMem_empty p), h p (notMem_empty p)])
  · have hd : ∀ {D D' : CurveDiagram S}, D.image = D'.image → D.directions p ⊆ D'.directions p :=
      fun he => CurveDiagram.directions_subset_of_inter_subset isOpen_univ (mem_univ p)
        (inter_subset_left.trans he.subset)
    rw [above_toMulticurveLink_iff, above_toMulticurveLink_iff, h,
      Subset.antisymm (hd he) (hd he.symm)]

/-! ### Links with the same official link -/

/-- A diagram does not repeat a curve. -/
theorem toMarkedCurve_injective (D : CurveDiagram S) : Function.Injective (toMarkedCurve D) := by
  intro i j h
  by_contra hij
  have hA : D.isArc i = D.isArc j := Bool.not_inj (congrArg MarkedCurve.loop h)
  have hin : ∀ a, (1 / 2 : ℝ) ∈ innerDomain a := fun a => by
    cases a
    · trivial
    · exact ⟨by norm_num, by norm_num⟩
  have hp : ∀ i, (1 / 2 : ℝ) ∈ paramDomain (D.isArc i) := fun i =>
    Canon.MarkedSurface.innerDomain_subset _ (hin _)
  refine D.isTransverse.not_eqOn hij (hin _) (hin _) ?_ ?_
  · have hv := fun i => outward_toMarkedCurve (hp i)
    simp only [show (1 / 2 : ℝ) ≠ 1 by norm_num, if_false, one_smul] at hv
    rw [← hv, ← hv, h]
  · rw [← eqOn_officialCurve (D.isArc i) (D.curve i) (hp i),
      ← eqOn_officialCurve (D.isArc j) (D.curve j) (hp j)]
    exact congrFun (congrArg MarkedCurve.toFun h) _

open Classical in
/-- Official links with the same curves in which the same strands are compared are equal. -/
theorem multicurveLink_ext {X Y : MulticurveLink (𝓡∂ 2) (S.marked : Set S.carrier)}
    (h : X.curves = Y.curves) (hO : ∀ a b, X.Over a b ↔
      Y.Over (Multiset.cast h a.1, a.2) (Multiset.cast h b.1, b.2)) : X = Y := by
  obtain ⟨X, _, O, _⟩ := X
  obtain ⟨Y, _, O', _⟩ := Y
  obtain rfl : X = Y := h
  obtain rfl : O = O' := funext₂ fun a b => propext (hO a b)
  rfl

/-- **Links with the same official link.**  Two links of the proofs give the same official link
exactly if, after a change of the numbering, their curves are the same and their heights compare in
the same way at all common points of two strands. -/
theorem toMulticurveLink_eq_iff : toMulticurveLink L = toMulticurveLink L' ↔
    ∃ e : Fin L.numCurves ≃ Fin L'.numCurves,
      (∀ i, toMarkedCurve L'.toCurveDiagram (e i) = toMarkedCurve L.toCurveDiagram i) ∧
      ∀ i, ∀ s ∈ MarkedCurve.params (!L.isArc i), ∀ j, ∀ t ∈ MarkedCurve.params (!L.isArc j),
        L.curve i s = L.curve j t →
          (L'.height (e j) t ≤ L'.height (e i) s ↔ L.height j t ≤ L.height i s) := by
  classical
  have hstr : ∀ (e : Fin L.numCurves ≃ Fin L'.numCurves),
      (∀ i, toMarkedCurve L'.toCurveDiagram (e i) = toMarkedCurve L.toCurveDiagram i) →
      ∀ i t p, (t ∈ MarkedCurve.params (!L'.isArc (e i)) ∧ L'.curve (e i) t = p) ↔
        t ∈ MarkedCurve.params (!L.isArc i) ∧ L.curve i t = p := by
    intro e he i t p
    rw [← mem_strands_toMarkedCurve_iff, ← mem_strands_toMarkedCurve_iff, mem_multicurveStrands_iff,
      mem_multicurveStrands_iff, he]
  constructor
  · intro h
    have key : ∀ {L : Link S} {X : MulticurveLink (𝓡∂ 2) (S.marked : Set S.carrier)},
        toMulticurveLink L = X → ∃ e : Fin L.numCurves ≃ Multiset.ToType X.curves,
          (∀ i, (e i).1 = toMarkedCurve L.toCurveDiagram i) ∧
          ∀ i s j t, X.Over (e i, s) (e j, t) ↔ s ∈ MarkedCurve.params (!L.isArc i) ∧
            t ∈ MarkedCurve.params (!L.isArc j) ∧ L.curve i s = L.curve j t ∧
              L.height j t ≤ L.height i s := by
      rintro L _ rfl
      exact ⟨memberEquiv _, memberEquiv_fst _, fun i s j t => over_toMulticurveLink_iff⟩
    obtain ⟨e₁, h₁, o₁⟩ := key h
    obtain ⟨e₂, h₂, o₂⟩ := key (rfl : toMulticurveLink L' = _)
    have he : ∀ i, e₂ ((e₁.trans e₂.symm) i) = e₁ i := fun i => e₂.apply_symm_apply _
    have he' : ∀ i, toMarkedCurve L'.toCurveDiagram ((e₁.trans e₂.symm) i) =
        toMarkedCurve L.toCurveDiagram i := fun i => by rw [← h₂, he, h₁]
    refine ⟨e₁.trans e₂.symm, he', fun i s hs j t ht hst => ?_⟩
    obtain ⟨hs', e3⟩ := (hstr _ he' i s _).2 ⟨hs, rfl⟩
    obtain ⟨ht', e4⟩ := (hstr _ he' j t _).2 ⟨ht, hst.symm⟩
    have h1 := o₁ i s j t
    rw [← he, ← he, o₂] at h1
    simpa only [hs, ht, hst, hs', ht', e3, e4, true_and] using h1
  · rintro ⟨e, he, hh⟩
    have hc : toMarkedCurve L.toCurveDiagram = toMarkedCurve L'.toCurveDiagram ∘ e :=
      funext fun i => (he i).symm
    have hcurves : (toMulticurveLink L).curves = (toMulticurveLink L').curves := by
      show Finset.univ.val.map (toMarkedCurve L.toCurveDiagram) =
        Finset.univ.val.map (toMarkedCurve L'.toCurveDiagram)
      rw [hc, ← Multiset.map_map, Multiset.map_univ_val_equiv e]
    have hmem : ∀ i, Multiset.cast hcurves (memberEquiv (toMarkedCurve L.toCurveDiagram) i) =
        memberEquiv (toMarkedCurve L'.toCurveDiagram) (e i) := fun i => by
      obtain ⟨j, hj⟩ := (memberEquiv (toMarkedCurve L'.toCurveDiagram)).surjective
        (Multiset.cast hcurves (memberEquiv (toMarkedCurve L.toCurveDiagram) i))
      rw [← hj]
      congr 1
      refine toMarkedCurve_injective _ ?_
      rw [he, ← memberEquiv_fst (toMarkedCurve L'.toCurveDiagram) j, hj,
        ← memberEquiv_fst (toMarkedCurve L.toCurveDiagram) i]
      rfl
    refine multicurveLink_ext hcurves fun ⟨x, s⟩ ⟨y, t⟩ => ?_
    obtain ⟨i, rfl⟩ := (memberEquiv (toMarkedCurve L.toCurveDiagram)).surjective x
    obtain ⟨j, rfl⟩ := (memberEquiv (toMarkedCurve L.toCurveDiagram)).surjective y
    rw [hmem, hmem, over_toMulticurveLink_iff, over_toMulticurveLink_iff]
    constructor
    · rintro ⟨hs, ht, hst, h⟩
      obtain ⟨hs', e3⟩ := (hstr _ he i s _).2 ⟨hs, rfl⟩
      obtain ⟨ht', e4⟩ := (hstr _ he j t _).2 ⟨ht, hst.symm⟩
      exact ⟨hs', ht', e3.trans e4.symm, (hh i s hs j t ht hst).2 h⟩
    · rintro ⟨hs, ht, hst, h⟩
      obtain ⟨hs', e3⟩ := (hstr _ he i s _).1 ⟨hs, rfl⟩
      obtain ⟨ht', e4⟩ := (hstr _ he j t _).1 ⟨ht, hst.symm⟩
      exact ⟨hs', ht', e3.trans e4.symm, (hh i s hs' j t ht' (e3.trans e4.symm)).1 h⟩

end Published2.Links.MarkedSurface
