/-
A handle in a ball on a cylinder over a cable is a dot.
-/
import Canon.Lemmas.FurtherNotions.Models.CableDots.Relations.Sheets
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.FurtherNotions.Models.Twist.Handle.DotCylinder
import Canon.Lemmas.FurtherNotions.Models.Twist.Handle.DotExtension
import Canon.Lemmas.Lasagna.Twist.Shells.Collar

/-!
# A handle in a ball is a dot

A diagram which is the cylinder over a framed cable outside a ball, and in the ball the standard
handle on the flat disc, is cut at the sphere of the ball.  The part outside is a dotted cylinder,
whose map does not depend on the framing, so the map of the diagram is that of a dot on the
parallel, with the value of the handle.

## Main definitions and results

* `FoamCat.KirbyColour.flatHandle`: the standard handle in the coordinates of `ℝ⁴`.
* `FoamCat.KirbyColour.carrier_straight`: the straight picture of depth `1` is a cylinder.
* `FoamCat.KirbyColour.totalMap_eq_parallelDot_of_ball`: the map.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

attribute [local instance] Lasagna.optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The standard handle in the coordinates of `ℝ⁴`. -/
def flatHandle : Set E4 :=
  (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => (!₂[q.1 0, q.1 1, q.1 2, q.2] : E4)) '' standardHandle

theorem flatHandle_subset : flatHandle ⊆ closedBall (0 : E4) 1 := by
  rintro _ ⟨_, ⟨y, ⟨-, hy⟩, rfl⟩, rfl⟩
  have hd : 0 < ‖y - flatSpot‖ := lt_of_lt_of_le (by norm_num) hy
  have hn : ∀ z : EuclideanSpace ℝ (Fin 3), ‖(!₂[z 0, z 1, z 2, (0 : ℝ)] : E4)‖ = ‖z‖ := fun z => by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_three]
  rw [mem_closedBall_zero_iff, hn, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
  nlinarith

theorem levelRadius_one_zero : levelRadius 1 0 = 1 / 2 := by
  rw [levelRadius, zero_sub, neg_one_mul, Real.exp_neg, Real.exp_log two_pos]
  norm_num

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {m : Fin n → ℕ}

/-- **The straight picture of depth `1` is a cylinder.** -/
theorem carrier_straight {I : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m)}
    (hD : I.surface.HasShape T.toSphere (planarShape 1 Sigma.fst (straightCurve (m := m) 1))) :
    I.surface.carrier = (framedCable T m).cone (1 / 2) := by
  have hcar : ∀ p, p ∈ (framedCable T m).carrier ↔
      ∃ (a : Parallel m) (t : ℝ), p = T.toSphere a.1 (t, (copyRadius a.2 : ℂ)) := by
    intro p
    constructor
    · rintro ⟨v, ⟨i, t, c', -, rfl⟩, rfl⟩
      exact ⟨_, _, rfl⟩
    · rintro ⟨a, t, rfl⟩
      refine ⟨_, ⟨Fintype.equivFin _ a, parallelSign a.2 * t, 1, one_pos, rfl⟩, ?_⟩
      change T.toSphere ((Fintype.equivFin _).symm (Fintype.equivFin _ a)).1 _ = _
      rw [Equiv.symm_apply_apply, ← mul_assoc, parallelSign_mul_self, one_mul]
  have hmono := (levelRadius_strictMono 1).monotone
  have hIcc : Icc (1 / 2 : ℝ) 1 = Icc (levelRadius 1 0) (levelRadius 1 1) := by
    rw [levelRadius_one_zero, levelRadius_self]
  ext x
  rw [hD.carrier_eq, mem_carrier_planarShape]
  constructor
  · rintro ⟨a, u, hu, t, rfl⟩
    refine ⟨_, (hcar _).2 ⟨a, t, rfl⟩, levelRadius 1 (1 * orient a.2 u), ?_, rfl⟩
    rw [one_mul, hIcc]
    exact ⟨hmono (orient_mem _ hu).1, hmono (orient_mem _ hu).2⟩
  · rintro ⟨p, hp, ρ, hρ, rfl⟩
    obtain ⟨a, t, rfl⟩ := (hcar p).1 hp
    rw [hIcc] at hρ
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc zero_le_one (continuous_iff_continuousAt.2
      fun z => (hasDerivAt_levelRadius 1 z).continuousAt).continuousOn hρ
    refine ⟨a, orient a.2 y, orient_mem _ hy, t, ?_⟩
    show _ = levelRadius 1 (1 * orient a.2 (orient a.2 y)) • _
    rw [orient_orient, one_mul]
    rfl

variable {k : Type} [CommRing k] {N : ℕ} {p : ℤ × ℤ}

/-- The map of a dotted diagram is linear in the label of the dot. -/
theorem _root_.Lasagna.Theory.dotMap_smul (A : Lasagna.Theory.{0} k N)
    {K K' : Lasagna.SphereLink}
    (F : Lasagna.Diagram (fun b : Option Unit => b.elim Lasagna.roundUnknot fun _ => K) K')
    (c : k) (x : A.space Lasagna.roundUnknot p) : A.dotMap F (c • x) = c • A.dotMap F x := by
  refine DirectSum.linearMap_ext k fun d => LinearMap.ext fun w => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, DirectSum.lof_eq_of,
    Lasagna.Theory.dotMap_of, ← DirectSum.of_smul]
  refine congrArg _ ?_
  set v : ∀ b : Option Unit, A.space (b.elim Lasagna.roundUnknot fun _ => K)
      (b.elim p fun _ => d) := fun b => match b with
    | none => x
    | some () => w
  refine Eq.trans ?_ (((A.evaluate F fun b : Option Unit => b.elim p fun _ => d).map_update_smul
    v none c x).trans ?_)
  · refine congrArg (A.evaluate F _) (funext fun b => ?_)
    rcases b with _ | ⟨⟩
    · refine Eq.symm ?_
      exact update_self _ _ _
    · refine Eq.symm ?_
      exact update_of_ne (by simp) _ _
  · refine congrArg (fun z => c • A.evaluate F _ z) (funext fun b => ?_)
    rcases b with _ | ⟨⟩
    · exact update_self _ _ _
    · exact update_of_ne (by simp) _ _

/-- **A handle in a ball is a dot.**  If an algebra ignores the framing of the cable and gives
every diagram of the standard handle the value `c • x`, then a diagram over the cable which is the
cylinder outside a ball on the sheet of the parallel `a`, and the standard handle in it, has the map
`c` times that of the dot `x` on `a`. -/
theorem totalMap_eq_parallelDot_of_ball (A : Lasagna.Theory.{0} k N)
    (hI : A.IgnoresFraming (framedCable T m)) {a : Parallel m}
    (x : A.space Lasagna.roundUnknot p) (c : k)
    (hcap : ∀ U : Lasagna.Diagram (fun e : Empty => (e.elim : Lasagna.SphereLink))
        Lasagna.roundUnknot, U.surface.carrier = flatHandle →
      DirectSum.of (fun q => A.space Lasagna.roundUnknot q)
          (U.surface.degree N fun e : Empty => e.elim)
          (A.evaluate U (fun e : Empty => e.elim) fun e => e.elim) =
        c • DirectSum.of (fun q => A.space Lasagna.roundUnknot q) p x)
    {E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m)}
    (hE : ∀ q ∈ closedBall (0 : E4) 1, (E.ball ()).toFun q = (1 / 2 : ℝ) • q)
    (b : Lasagna.Ball (Manifold.Orientation.euclidean 4)) (hb : b.image ⊆ Metric.ball 0 1)
    (hdis : Disjoint (E.ball ()).image b.image)
    (hcross : E.surface.Crosses b Lasagna.roundUnknot)
    (hin : E.surface.carrier ∩ b.image = b.toFun '' flatHandle)
    (hdisc : (framedCable T m).cone (1 / 2) ∩ b.image = b.toFun '' Lasagna.flatDisc)
    (hout : (framedCable T m).cone (1 / 2) \ b.toFun '' Metric.ball 0 1 =
      E.surface.carrier \ b.toFun '' Metric.ball 0 1)
    (hsheet : b.toFun 0 ∈ curveSheet T 1 a.1 (straightCurve 1 a)) :
    A.totalMap E = c • parallelDot T A a x := by
  -- the cut
  obtain ⟨D₁, D₂, hins, hD₂b, hD₂s, hD₂c, -, -, hD₁, -, -⟩ :=
    E.exists_insertion_of_crosses_outer b Lasagna.roundUnknot hb (fun _ => hdis) hcross
  obtain ⟨U, -, hUb, -, hinj, -, -⟩ := b.exists_open'
  have hD₁c : D₁.surface.carrier = flatHandle :=
    ((hinj.mono hUb).image_eq_image_iff D₁.carrier_subset' flatHandle_subset).1 (hD₁.trans hin)
  -- the outer part is a dotted cylinder
  have h := isPlanar_straight (m := m) (one_pos (α := ℝ))
  obtain ⟨F₀, I, hIb, hI', hF₀, -⟩ := exists_parallelDotting T a
  have hIb' : ∀ q ∈ closedBall (0 : E4) 1, (I.ball ()).toFun q = (1 / 2 : ℝ) • q := fun q _ => by
    rw [hIb q, levelRadius_one_zero]
  have hIc := carrier_straight hI'
  have hbd : ∀ y ∈ I.surface.boundary, ∃ q ∈ (framedCable T m).carrier, ∃ t : ℝ,
      (t = 1 ∨ t = 1 / 2) ∧ y = t • (q : E4) := by
    intro y hy
    rw [I.boundary_eq'] at hy
    rcases hy with ⟨q, hq, rfl⟩ | hy
    · exact ⟨q, hq, 1, .inl rfl, (one_smul ℝ _).symm⟩
    · obtain ⟨⟨⟩, q, hq, rfl⟩ := mem_iUnion.1 hy
      exact ⟨q, hq, 1 / 2, .inr rfl, hIb' q (sphere_subset_closedBall q.2)⟩
  obtain ⟨O, u, hO, hu, huK⟩ := (framedCable T m).exists_rayField
  have hstd : ∀ q ∈ closedBall (0 : E4) 1,
      Lasagna.Ball.standard.toFun q = (1 : ℝ) • q := fun q _ => (one_smul ℝ q).symm
  obtain ⟨C, F, hCb, hCc, hCbd, -, hCF, hFb, hiso⟩ := I.exists_dotted_of_points D₂
    (fun _ q hq => by rw [hD₂s, hE q hq, hIb' q hq])
    (by rw [hD₂b, hIc, inter_comm]; exact hdisc)
    (by rw [hD₂b, hD₂c, hIc, hout])
    (fun y hy => by
      rw [hIc] at hy ⊢
      obtain ⟨q, hq, t, ht, rfl⟩ := hy
      refine ⟨(q : E4), ?_, ?_⟩
      · refine (isPreconnected_Icc.image (fun s : ℝ => s • (q : E4))
          (continuous_id.smul continuous_const).continuousOn).subset_connectedComponentIn
          (mem_image_of_mem _ ht) ?_ ⟨1, ⟨by norm_num, le_rfl⟩, one_smul ℝ _⟩
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨q, hq, s, hs, rfl⟩
      · rw [I.boundary_eq']
        exact .inl ⟨q, hq, rfl⟩)
    hO (fun y hy => by
      obtain ⟨q, hq, t, ht, rfl⟩ := hbd y hy
      exact (huK q hq t (by rcases ht with rfl | rfl <;> norm_num)).1)
    hu (fun y hy => by
      obtain ⟨q, hq, t, ht, rfl⟩ := hbd y hy
      obtain ⟨-, v, hv, rfl, huv⟩ :=
        huK q hq t (by rcases ht with rfl | rfl <;> norm_num)
      rw [huv]
      rcases ht with rfl | rfl
      · exact ⟨(I.crosses_standard'.exists_centred one_pos hstd).2 v hv,
          (D₂.crosses_standard'.exists_centred one_pos hstd).2 v hv⟩
      · exact ⟨((I.crosses' ()).exists_centred (by norm_num) hIb').2 v hv,
          ((D₂.crosses' (some ())).exists_centred (by norm_num)
            (fun q hq => by rw [hD₂s, hE q hq])).2 v hv⟩)
  have hdot : ∀ {p' : ℤ × ℤ} (y : A.space Lasagna.roundUnknot p'),
      A.dotMap D₂ y = parallelDot T A a y := fun {p'} y => by
    have hsame : A.dotMap D₂ y = A.dotMap F y :=
      DirectSum.linearMap_ext k fun d => LinearMap.ext fun w => by
        simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Lasagna.Theory.dotMap_of]
        exact A.evaluate_isotopic' F D₂ hiso _ _
    have hsub : curveSheet T 1 a.1 (straightCurve 1 a) ⊆
        C.surface.carrier \ C.surface.boundary := by
      rw [hCc, hCbd]
      exact h.sheet_subset hIb hI' a
    obtain ⟨F₁, I₁, hI₁b, hI₁, hF₁, hF₁a⟩ := exists_parallelDotting T a
    rw [hsame, ← dotMap_eq_parallelDot A hI₁b hI₁ hF₁ hF₁a y]
    exact A.dotMap_eq_of_cylinder hI (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (fun q hq => by rw [hCb, hIb' q hq]) (fun q _ => by rw [hI₁b q, levelRadius_one_zero])
      (hCc.trans hIc) (carrier_straight hI₁) hCF hF₁ (h.isPreconnected_sheet a) hsub
      (by rw [hFb, hD₂b]; exact hsheet) hF₁a
      (Set.nontrivial_of_mem_mem_ne
        (mem_image_of_mem (sweptPoint T 1 a.1 (straightCurve 1 a))
          (mk_mem_prod (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) (mem_univ (0 : ℝ))))
        (mem_image_of_mem (sweptPoint T 1 a.1 (straightCurve 1 a))
          (mk_mem_prod (show (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) (mem_univ (0 : ℝ))))
        fun e => by
          have := (h.sweptPoint_inj (α := a) (β := a) (q := (1 / 2, 0)) (q' := (1 / 4, 0))
            (by norm_num) (by norm_num) e).2.1
          norm_num at this)
      y
  refine DirectSum.linearMap_ext k fun d => LinearMap.ext fun w => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, LinearMap.smul_apply,
    Lasagna.Theory.totalMap_of]
  have key := A.of_evaluate_eq_of_insertion_outer D₁ D₂ E hins (fun _ => d) fun _ => w
  refine key.trans ?_
  -- the label of the new ball is the value of the handle
  have hval := hcap D₁ hD₁c
  rw [← DirectSum.of_smul] at hval
  have hlabel : ∀ (q : ℤ × ℤ) (y : A.space Lasagna.roundUnknot q),
      DirectSum.of (fun r => A.space Lasagna.roundUnknot r) q y =
        DirectSum.of (fun r => A.space Lasagna.roundUnknot r) p (c • x) →
      A.dotMap D₂ y = A.dotMap D₂ (c • x) := fun q y hqy => by
    rcases (DFinsupp.single_eq_single_iff _ _ _ _).1 hqy with ⟨rfl, hyx⟩ | ⟨hy₀, hx₀⟩
    · rw [eq_of_heq hyx]
    · refine DirectSum.linearMap_ext k fun d => LinearMap.ext fun w => ?_
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Lasagna.Theory.dotMap_of]
      rw [MultilinearMap.map_coord_zero _ none hy₀, MultilinearMap.map_coord_zero _ none hx₀,
        map_zero, map_zero]
  have hval' := congrFun (congrArg DFunLike.coe (hlabel _ _ hval))
    (DirectSum.of (fun r => A.space (framedCable T m) r) d w)
  rw [Lasagna.Theory.dotMap_of] at hval'
  refine Eq.trans ?_ (hval'.trans ?_)
  · congr 2
    funext b
    rcases b with _ | ⟨⟩ <;> rfl
  rw [A.dotMap_smul, hdot x]
  rfl

end FoamCat.KirbyColour

end
