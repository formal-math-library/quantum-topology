import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Lemmas.Links3.Knot.ArcMeridian
import Canon.Lemmas.Links3.Proofs.Knot.AngleHom
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Meridian

/-!
# Meridians of the arcs of a link

Some proofs describe the meridians of the arcs of a link of period one by boxes: a small box below
a single strand is cut in two by it, and a loop that crosses the box from right to left, and
otherwise is seen from above, is the meridian. The official meridians pass under the strand along a
straight arrow. The change of parameter `t ↦ 2πt` (`Knot.Link.toPeriodOne`) identifies the two
notions.

## Main results

* `Published3.Links.ArcMeridian.isMeridianLoop_iff`: the loops through a box are the meridian.
* `Published3.Links.ArcMeridian.isArcMeridian_iff`: the meridians of a link in general position
  agree.
-/

open scoped Manifold unitInterval
open Real Diagram

noncomputable section

namespace Published3.Links.ArcMeridian

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Two points lie on one vertical line exactly if their ground points agree. -/
theorem groundPoint_eq_iff {p q : EuclideanSpace ℝ (Fin 3)} :
    Canon.groundPoint p = Canon.groundPoint q ↔ vertProj p = vertProj q :=
  coordPairL_injective.eq_iff (a := vertProj p) (b := vertProj q)

/-- The strands over a point, in both parameters. -/
theorem overlies_iff (i : Fin n) (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    L.toPeriodOne.Overlies i (t / (2 * π)) q ↔ vertProj (L i t) = vertProj q ∧ q 2 ≤ L i t 2 := by
  have h : 2 * π * (t / (2 * π)) = t := mul_div_cancel₀ t (by positivity)
  change Canon.groundPoint (L i (2 * π * (t / (2 * π)))) = _ ∧
    _ ≤ L i (2 * π * (t / (2 * π))) 2 ↔ _
  rw [h, groundPoint_eq_iff]

/-- The group of a link is the group of its form of period one. -/
def groupPeriodOne (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (x : L.complement) :
    FundamentalGroup L.complement x ≃*
      FundamentalGroup L.toPeriodOne.complement (complementPeriodOne L x) :=
  { FundamentalGroup.map (complementPeriodOne L : C(L.complement, L.toPeriodOne.complement)) x with
    invFun := FundamentalGroup.map
      ((complementPeriodOne L).symm : C(L.toPeriodOne.complement, L.complement))
      (complementPeriodOne L x)
    left_inv := fun g => by induction g using Path.Homotopic.Quotient.ind with | mk γ => rfl
    right_inv := fun g => by induction g using Path.Homotopic.Quotient.ind with | mk γ => rfl }

/-- The points with no strand over them are those that are seen from above. -/
theorem mem_upperRegion_iff (x : L.complement) :
    complementPeriodOne L x ∈ L.toPeriodOne.upperRegion ↔ IsSeenFromAbove L x := by
  refine forall_congr' fun (i : Fin n) => ⟨fun h t ht => not_le.1 fun hle =>
    h _ ((overlies_iff i t x).2 ⟨ht, hle⟩), fun h t ht => ?_⟩
  obtain ⟨h1, h2⟩ := (overlies_iff i (2 * π * t) x).1
    (by rwa [mul_div_cancel_left₀ _ (by positivity)])
  exact (h _ h1).not_ge h2

/-- The velocity of the shadow of a link of period one. -/
theorem deriv_shadow (i : Fin n) (t : ℝ) : deriv (L.toPeriodOne.shadow i) t =
    (2 * π) • coordPairL (vertProj (deriv (L i) (2 * π * t))) := by
  have h : L.toPeriodOne.shadow i = fun s => (fun r => coordPairL (vertProj (L i r))) (2 * π * s) :=
    rfl
  rw [h, Knot.Link.deriv_curve_comp_const_mul (fun r => coordPairL (vertProj (L i r)))]
  let φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
  have := (φ.hasFDerivAt.comp_hasDerivAt (2 * π * t) (hasDerivAt_link (L := L) i _)).deriv
  exact congrArg _ this

/-- In a box under a strand there is a short arrow that passes under the strand from right to left.
The loop along it is a meridian in both senses. -/
theorem exists_arrow {i : Fin n} (S : L.toPeriodOne.SimpleBox i) {p : L.toPeriodOne.complement}
    (hp : p ∈ S.carrier) (hs : S.side p = 0) {x : L.complement} (hx : IsSeenFromAbove L x) :
    ∃ g : FundamentalGroup L.complement x, IsArcMeridian L i (2 * π * S.param p) g ∧
      S.IsMeridianLoop (groupPeriodOne L x g) := by
  obtain ⟨u, hu, h⟩ := S.exists_left_right hp hs Filter.univ_mem
  set P : ℝ → EuclideanSpace ℝ (Fin 3) := fun v => L.toPeriodOne.push i (S.param p) v p
  have hP0 : P 0 = p := L.toPeriodOne.push_zero i _ _
  have hline (s : ℝ) : AffineMap.lineMap (P (-u)) (P u) s = P ((2 * s - 1) * u) := by
    ext k
    fin_cases k <;>
      simp [P, Canon.Link.push, Canon.planeHeightHomeomorph, AffineMap.lineMap_apply] <;> ring
  have hmem (v : ℝ) (hv : |v| ≤ u) : ∃ h : P v ∈ L.toPeriodOne.complement,
      (⟨P v, h⟩ : L.toPeriodOne.complement) ∈ S.carrier ∧
        (v ≠ 0 → 0 < v * S.side ⟨P v, h⟩) := by
    by_cases h0 : v = 0
    · subst h0
      have h0 : P 0 ∈ L.toPeriodOne.complement := hP0 ▸ p.2
      exact ⟨h0, (Subtype.ext hP0 : (⟨P 0, h0⟩ : L.toPeriodOne.complement) = p) ▸ hp,
        fun h => (h rfl).elim⟩
    · obtain ⟨h1, h2, h3⟩ := h v hv h0
      exact ⟨h1, h2.1, fun _ => h3⟩
  choose hc hS hside using hmem
  have hup (v : ℝ) (hv : |v| ≤ u) (h0 : v ≠ 0) :
      (⟨P v, hc v hv⟩ : L.toPeriodOne.complement) ∈ L.toPeriodOne.upperRegion :=
    (S.mem_upperRegion_iff (hS v hv)).2 (right_ne_zero_of_mul (hside v hv h0).ne')
  have hu1 : |-u| ≤ u := by rw [abs_neg, abs_of_pos hu]
  have hu2 : |u| ≤ u := by rw [abs_of_pos hu]
  have hus (s : I) : |(2 * (s : ℝ) - 1) * u| ≤ u := by
    rw [abs_mul, abs_of_pos hu]
    exact mul_le_of_le_one_left hu.le (abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)
  let e := complementPeriodOne L
  let A : L.complement := e.symm ⟨P (-u), hc _ hu1⟩
  let B : L.complement := e.symm ⟨P u, hc _ hu2⟩
  have hA : IsSeenFromAbove L A := (mem_upperRegion_iff A).1 (hup (-u) hu1 (by linarith))
  have hB : IsSeenFromAbove L B := (mem_upperRegion_iff B).1 (hup u hu2 (by linarith))
  obtain ⟨a, ha⟩ := exists_path_isSeenFromAbove hx hA
  obtain ⟨c, hc'⟩ := exists_path_isSeenFromAbove hB hx
  let b : Path A B :=
    { toFun := fun s => e.symm ⟨P ((2 * s - 1) * u), hc _ (hus s)⟩
      continuous_toFun := by
        refine e.symm.continuous.comp (Continuous.subtype_mk ?_ _)
        exact (L.toPeriodOne.continuous_push i _ _).comp (by fun_prop)
      source' := by simp [A]
      target' := congrArg e.symm (Subtype.ext (congrArg P (by norm_num))) }
  have hover := S.onlyUnder hp hs
  refine ⟨_, ⟨A, B, a, b, c, ha, hc', fun s => (hline s).symm,
    ⟨⟨1 / 2, by norm_num, ?_⟩, fun s hs j r h1 h2 => ?_, ?_⟩, rfl⟩, ?_⟩
  · have hmid : AffineMap.lineMap (P (-u)) (P u) (1 / 2 : ℝ) = p := by
      rw [hline, ← hP0]
      norm_num
    exact hmid ▸ ⟨(groundPoint_eq_iff.1 hover.1.1).symm, hover.1.lt p.2⟩
  · have ho := (overlies_iff j r _).2 ⟨h1, h2⟩
    have hl : AffineMap.lineMap (A : EuclideanSpace ℝ (Fin 3)) B s = _ := hline s
    rw [hl] at ho
    by_cases hv : (2 * s - 1) * u = 0
    · rw [hv, hP0] at ho
      obtain ⟨rfl, k, hk⟩ := hover.2 j _ ho
      rw [div_eq_iff (by positivity)] at hk
      rw [hk, show (S.param p + k) * (2 * π) = 2 * π * S.param p + k * (2 * π) by ring]
      exact (L.periodic j).int_mul k _
    · exact absurd ho (hup _ (hus ⟨s, hs⟩) hv j _)
  · have hd : deriv (L.toPeriodOne.shadow i) (S.param p) ≠ 0 := fun hd => by
      have h1 := hside u hu2 hu.ne'
      have h2 : (⟨P u, hc u hu2⟩ : L.toPeriodOne.complement) = p := Subtype.ext (by
        rw [← hP0]
        simp [P, Canon.Link.push, hd, Canon.Link.turnLeft])
      rw [h2, hs, mul_zero] at h1
      exact h1.false
    have h1 : coordPairL (vertProj ((B : EuclideanSpace ℝ (Fin 3)) - A)) =
        (2 * u) • Canon.Link.turnLeft (deriv (L.toPeriodOne.shadow i) (S.param p)) := by
      change Canon.groundPoint (P u - P (-u)) = _
      ext <;> simp [P, Canon.Link.push, Canon.planeHeightHomeomorph, Canon.groundPoint] <;> ring
    have h2 := planeCross_smul_coordPairL (2 * π) 1 (vertProj (deriv (L i) (2 * π * S.param p)))
      (vertProj ((B : EuclideanSpace ℝ (Fin 3)) - A))
    rw [← deriv_shadow, one_smul, h1] at h2
    have h3 := mul_pos hu (Canon.Link.planeCross_turnLeft_pos hd)
    refine pos_of_mul_pos_right ?_ pi_pos.le
    simp only [Canon.Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2 h3
    linarith
  · refine ⟨⟨P (-u), hc _ hu1⟩, ⟨P u, hc _ hu2⟩, ?_, ?_, a.map e.continuous, b.map e.continuous,
      c.map e.continuous, ?_, ?_, ?_, ?_⟩
    · have := hside (-u) hu1 (by linarith)
      nlinarith
    · have := hside u hu2 hu.ne'
      nlinarith
    · rintro _ ⟨s, rfl⟩
      exact (mem_upperRegion_iff _).2 (ha s)
    · rintro _ ⟨s, rfl⟩
      exact hS _ (hus s)
    · rintro _ ⟨s, rfl⟩
      exact (mem_upperRegion_iff _).2 (hc' s)
    · change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((a.trans (b.trans c)).map e.continuous)) = _
      rw [Path.map_trans, Path.map_trans]
      exact congrArg FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩)

/-- **Loops through a box.** An element of the group of a link is the class of the loops that cross
a box under a strand from right to left exactly if it is the meridian of the arc of this strand. -/
theorem isMeridianLoop_iff {i : Fin n} (S : L.toPeriodOne.SimpleBox i)
    {p : L.toPeriodOne.complement} (hp : p ∈ S.carrier) (hs : S.side p = 0) {x : L.complement}
    (g : FundamentalGroup L.complement x) :
    S.IsMeridianLoop (groupPeriodOne L x g) ↔ IsArcMeridian L i (2 * π * S.param p) g := by
  constructor
  · intro h
    have hx : IsSeenFromAbove L x := by
      obtain ⟨_, _, -, -, a, -, -, ha, -⟩ := h
      exact (mem_upperRegion_iff x).1 (ha ⟨0, a.source⟩)
    obtain ⟨g', h1, h2⟩ := exists_arrow S hp hs hx
    exact (groupPeriodOne L x).injective (h.unique h2) ▸ h1
  · intro h
    have hx : IsSeenFromAbove L x := by
      obtain ⟨_, _, a, -, -, ha, -⟩ := h
      exact a.source ▸ ha 0
    obtain ⟨g', h1, h2⟩ := exists_arrow S hp hs hx
    exact h.unique h1 ▸ h2

/-- **Meridians.** At a point of a link in general position that is not on the lower strand of a
crossing, an element of the group is the official meridian exactly if it is the meridian of the link
of period one. On a lower strand, where no point is below this strand alone, there is no official
meridian. -/
theorem isArcMeridian_iff (hL : L.toPeriodOne.IsGeneric) {x : L.complement}
    (hx : complementPeriodOne L x ∈ L.toPeriodOne.upperRegion) (i : Fin n) (t : ℝ)
    (g : FundamentalGroup L.complement x) :
    IsArcMeridian L i (2 * π * t) g ↔
      (∃ q : L.toPeriodOne.complement, L.toPeriodOne.OnlyUnder i t q) ∧
        groupPeriodOne L x g = L.toPeriodOne.meridian hx hL i t := by
  have key {q : L.toPeriodOne.complement} (hq : L.toPeriodOne.OnlyUnder i t q) :
      IsArcMeridian L i (2 * π * t) g ↔
        groupPeriodOne L x g = L.toPeriodOne.meridian hx hL i t := by
    obtain ⟨S, hqS, -, rfl, hqs⟩ := Canon.Link.exists_simpleBox hL hq Filter.univ_mem
    rw [Canon.Link.meridian_eq hx hL S hqS hqs, ← isMeridianLoop_iff S hqS hqs]
    exact ⟨fun h => h.unique (S.isMeridianLoop_meridian hx),
      fun h => h ▸ S.isMeridianLoop_meridian hx⟩
  refine ⟨fun h => ?_, fun ⟨⟨q, hq⟩, h⟩ => (key hq).2 h⟩
  obtain ⟨q, hq⟩ : ∃ q : L.toPeriodOne.complement, L.toPeriodOne.OnlyUnder i t q := by
    obtain ⟨A, B, a, b, c, -, -, hb, ⟨⟨s, hs, h1, h2⟩, h3, -⟩, -⟩ := h
    have hs' := Set.Ioo_subset_Icc_self hs
    refine ⟨complementPeriodOne L (b ⟨s, hs'⟩), ?_⟩
    change L.toPeriodOne.OnlyUnder i t (b ⟨s, hs'⟩)
    rw [hb]
    refine ⟨⟨groundPoint_eq_iff.2 h1.symm, h2.le⟩, fun j u hu => ?_⟩
    exact (L.toPeriodOne.eq_imp i j t u
      (h3 s hs' j _ (groundPoint_eq_iff.1 hu.1) hu.2).symm).imp_left Eq.symm
  exact ⟨⟨q, hq⟩, (key hq).1 h⟩

end Published3.Links.ArcMeridian
