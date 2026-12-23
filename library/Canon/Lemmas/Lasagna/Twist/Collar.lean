/-
Framings turned inside collars of the input balls of a diagram.
-/
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.Twist.Basic
import Canon.Lemmas.Lasagna.Twist.Turn
import Canon.Lemmas.Lasagna.UnitBall.Straight

/-!
# Collars of input balls

A collar of an input ball of a diagram is a larger ball in which the ball is concentric and the
surface is the product of the link with an interval.  If an algebra ignores the framing of the
link, then the value of the diagram does not depend on the framing of its surface inside the
collar.

## Main definitions

* `Lasagna.Diagram.IsCollar D i B r`: the collars.

## Main results

* `Lasagna.Theory.of_evaluate_eq_of_collar`: two framings that agree outside a collar.
* `Lasagna.Theory.exists_turned_of_collars`: framings turned inside collars of all balls.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A surface with the carrier and the positive bases of `S` which has the framing of `S` over a
sphere crosses it as `S` does. -/
theorem Surface.Crosses.congr_normal {S S' : Surface (𝓡 4) E4}
    {φ : Ball (Manifold.Orientation.euclidean 4)} {K : SphereLink} (h : S.Crosses φ K)
    (hc : S'.carrier = S.carrier) (hf : S'.frames = S.frames)
    (hn : ∀ v ∈ S.normal, v.proj ∈ range φ.sphereMap → v ∈ S'.normal) : S'.Crosses φ K := by
  refine ⟨hc.symm ▸ h.1, hf.symm ▸ h.2.1, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hn _ (h.2.2 (mem_image_of_mem _ hv)) ⟨v.proj, rfl⟩

variable {ι : Type} {L : ι → SphereLink} {T : SphereLink}

/-- The ball `B` is a collar of radius `r` of the `i`-th ball of the diagram `D`: the `i`-th ball
is the concentric one of radius `r` in it, the surface crosses its sphere along the link and
meets it in the product of the link with `[r, 1]`. -/
structure Diagram.IsCollar [Finite ι] (D : Diagram L T) (i : ι)
    (B : Ball (Manifold.Orientation.euclidean 4)) (r : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < r
  /-- The radius is less than one. -/
  lt_one : r < 1
  /-- The collar lies in the open unit ball. -/
  image_subset : B.image ⊆ Metric.ball 0 1
  /-- The ball is the concentric one of radius `r`. -/
  ball_eq : ∀ p ∈ closedBall (0 : E4) 1, (D.ball i).toFun p = B.toFun (r • p)
  /-- The surface crosses the sphere of the collar along the link. -/
  crosses : D.surface.Crosses B (L i)
  /-- The surface in the collar is the product. -/
  carrier_inter : D.surface.carrier ∩ B.image = B.toFun '' (L i).cone r

/-- The ball lies in the interior of its collar. -/
theorem Diagram.IsCollar.image_ball_subset [Finite ι] {D : Diagram L T} {i : ι}
    {B : Ball (Manifold.Orientation.euclidean 4)} {r : ℝ} (h : D.IsCollar i B r) :
    (D.ball i).image ⊆ B.toFun '' Metric.ball 0 1 := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨r • p, mem_ball_zero_iff.2 ?_, (h.ball_eq p hp).symm⟩
  rw [norm_smul, Real.norm_of_nonneg h.pos.le]
  exact (mul_le_of_le_one_right h.pos.le (mem_closedBall_zero_iff.1 hp)).trans_lt h.lt_one

/-- A diagram with the carrier, the balls and the framing outside the other collars of a diagram
has its collar. -/
theorem Diagram.IsCollar.congr [Finite ι] {D D' : Diagram L T} {i : ι}
    {B : Ball (Manifold.Orientation.euclidean 4)} {r : ℝ} (h : D.IsCollar i B r)
    (hb : D'.ball i = D.ball i) (hc : D'.surface.carrier = D.surface.carrier)
    (hf : D'.surface.frames = D.surface.frames)
    (hn : ∀ v ∈ D.surface.normal, v.proj ∈ range B.sphereMap → v ∈ D'.surface.normal) :
    D'.IsCollar i B r :=
  ⟨h.pos, h.lt_one, h.image_subset, hb.symm ▸ h.ball_eq, h.crosses.congr_normal hc hf hn,
    hc.symm ▸ h.carrier_inter⟩

namespace Theory

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)

/-- Two diagrams which agree outside a collar of the first ball. -/
private theorem of_evaluate_eq_of_collar_sum {κ : Type} [Fintype κ] [LinearOrder κ]
    {L' : Unit ⊕ κ → SphereLink} (D D' : Diagram L' T)
    {B : Ball (Manifold.Orientation.euclidean 4)} {r : ℝ} (h : D.IsCollar (.inl ()) B r)
    (hout : ∀ j, Disjoint (D.ball (.inr j)).image B.image) (hball : D'.ball = D.ball)
    (hc : D'.surface.carrier = D.surface.carrier) (hf : D'.surface.frames = D.surface.frames)
    (hn : {v | v ∈ D'.surface.normal ∧ v.proj ∉ B.toFun '' Metric.ball 0 1} =
      {v | v ∈ D.surface.normal ∧ v.proj ∉ B.toFun '' Metric.ball 0 1})
    (hA : A.IgnoresFraming (L' (.inl ()))) (d : Unit ⊕ κ → ℤ × ℤ)
    (v : ∀ i, A.space (L' i) (d i)) :
    letI := sumOrder Unit κ
    DirectSum.of (fun p => A.space T p) (D'.surface.degree N d) (A.evaluate D' d v) =
      DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  let _ := sumOrder Unit κ
  let _ := optionOrder κ
  obtain ⟨L₁, L₂, rfl⟩ : ∃ L₁ L₂, L' = Sum.elim L₁ L₂ :=
    ⟨_, _, (Sum.elim_comp_inl_inr L').symm⟩
  obtain ⟨d₁, d₂, rfl⟩ : ∃ d₁ d₂, d = Sum.elim d₁ d₂ := ⟨_, _, (Sum.elim_comp_inl_inr d).symm⟩
  obtain ⟨U, hU, hsub, hsmooth, hinj, -⟩ := B.exists_open'
  have hinjB : InjOn B.toFun (closedBall 0 1) := hinj.mono hsub
  have h' : D'.IsCollar (.inl ()) B r := h.congr (congrFun hball _) hc hf fun v hv hvp => by
    have hv' : v.proj ∉ B.toFun '' Metric.ball 0 1 := by
      obtain ⟨p, hp⟩ := hvp
      exact hp ▸ B.sphereMap_notMem_image_ball p
    exact ((Set.ext_iff.1 hn v).2 ⟨hv, hv'⟩).1
  have hin : ∀ (F : Diagram (Sum.elim L₁ L₂) T), F.IsCollar (.inl ()) B r →
      ∀ j : Unit, (F.ball (.inl j)).image ⊆ B.toFun '' Metric.ball 0 1 :=
    fun F hF _ => hF.image_ball_subset
  -- the parts inside are cylinders, which give the identity
  have key : ∀ (F : Diagram (Sum.elim L₁ L₂) T), F.IsCollar (.inl ()) B r →
      ∀ (E : Diagram L₁ (L₁ ())) (F₂ : Diagram (fun i : Option κ => i.elim (L₁ ()) L₂) T),
      IsInsertion E F₂.ball F₂.surface F.ball F.surface → F₂.ball none = B →
      B.toFun '' E.surface.carrier = F.surface.carrier ∩ B.image →
      ∀ x : A.space (L₁ ()) (d₁ ()),
        DirectSum.of (fun q => A.space (L₁ ()) q) (E.surface.degree N d₁)
            (A.evaluate E d₁ fun _ => x) =
          DirectSum.of (fun q => A.space (L₁ ()) q) (d₁ ()) x := by
    intro F hF E F₂ hins hnone hcar x
    refine hA E ⟨r, hF.pos, hF.lt_one, fun p hp => ?_, ?_⟩ (d₁ ()) x
    · have hrp : r • p ∈ closedBall (0 : E4) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hF.pos.le]
        exact (mul_le_of_le_one_right hF.pos.le (mem_closedBall_zero_iff.1 hp)).trans hF.lt_one.le
      refine (hinjB hrp ?_ ?_).symm
      · exact ball_subset_closedBall (E.image_subset' () (mem_image_of_mem _ hp))
      · rw [← hF.ball_eq p hp, hins.1 () p hp, hnone]
    · refine (hinjB.image_eq_image_iff E.carrier_subset' ?_).1
        (hcar.trans hF.carrier_inter)
      rintro _ ⟨p, -, t, ht, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (hF.pos.le.trans ht.1)]
      exact ht.2
  obtain ⟨E, F, hins, hnone, hsome, hFc, hFf, hFn, hEc, -, -⟩ :=
    D.exists_insertion_of_crosses B (L₁ ()) h.image_subset (hin D h) hout h.crosses
  obtain ⟨E', F', hins', hnone', hsome', hFc', hFf', hFn', hEc', -, -⟩ :=
    D'.exists_insertion_of_crosses B (L₁ ()) h'.image_subset (hin D' h') (hball ▸ hout) h'.crosses
  set v₁ : ∀ j, A.space (L₁ j) (d₁ j) := fun j => v (.inl j)
  set v₂ : ∀ j, A.space (L₂ j) (d₂ j) := fun j => v (.inr j)
  refine Eq.trans ?_ ((A.evaluate_comp' E' F' D' hins' d₁ d₂ v₁ v₂).trans
    ((Eq.trans ?_ (A.evaluate_comp' E F D hins d₁ d₂ v₁ v₂).symm).trans ?_))
  · exact congrArg _ (congrArg _ (funext fun i => by cases i <;> rfl))
  rotate_left
  · exact congrArg _ (congrArg _ (funext fun i => by cases i <;> rfl))
  have h₁ := key D h E F hins hnone hEc (v₁ ())
  have h₂ := key D' h' E' F' hins' hnone' hEc' (v₁ ())
  -- the labels of the first ball are those of the link
  have hlabel : ∀ (G : Diagram (fun i : Option κ => i.elim (L₁ ()) L₂) T) (q : ℤ × ℤ)
      (y : A.space (L₁ ()) q),
      DirectSum.of (fun q => A.space (L₁ ()) q) q y =
        DirectSum.of (fun q => A.space (L₁ ()) q) (d₁ ()) (v₁ ()) →
      DirectSum.of (fun p => A.space T p) (G.surface.degree N fun i : Option κ => i.elim q d₂)
          (A.evaluate G (fun i : Option κ => i.elim q d₂) fun i => match i with
            | none => y
            | some j => v₂ j) =
        DirectSum.of (fun p => A.space T p)
          (G.surface.degree N fun i : Option κ => i.elim (d₁ ()) d₂)
          (A.evaluate G (fun i : Option κ => i.elim (d₁ ()) d₂) fun i => match i with
            | none => v₁ ()
            | some j => v₂ j) := by
    intro G q y hy
    rcases (DFinsupp.single_eq_single_iff _ _ _ _).1 hy with ⟨rfl, hyx⟩ | ⟨hy₀, hx₀⟩
    · obtain rfl := eq_of_heq hyx
      rfl
    · rw [MultilinearMap.map_coord_zero _ none hy₀, MultilinearMap.map_coord_zero _ none hx₀,
        map_zero, map_zero]
  refine (hlabel F' _ _ h₂).trans ((A.of_evaluate_eq_of_eqOn F F' (fun i => ?_) ?_ ?_ ?_ _ _).trans
    (hlabel F _ _ h₁).symm)
  · match i with
    | none => rw [hnone, hnone']; exact fun _ _ => rfl
    | some j => rw [hsome, hsome', hball]; exact fun _ _ => rfl
  · rw [hFc, hFc', hc]
  · rw [hFf, hFf', hf]
  · rw [hFn, hFn', hn]

/-- **Framings which agree outside a collar.**  If the algebra ignores the framing of the link of
a ball, then two diagrams with the same balls, carrier and bases whose framings agree outside a
collar of the ball have the same values. -/
theorem of_evaluate_eq_of_collar [Fintype ι] [LinearOrder ι] (D D' : Diagram L T) {i : ι}
    {B : Ball (Manifold.Orientation.euclidean 4)} {r : ℝ} (h : D.IsCollar i B r)
    (hout : ∀ j, j ≠ i → Disjoint (D.ball j).image B.image) (hball : D'.ball = D.ball)
    (hc : D'.surface.carrier = D.surface.carrier) (hf : D'.surface.frames = D.surface.frames)
    (hn : {v | v ∈ D'.surface.normal ∧ v.proj ∉ B.toFun '' Metric.ball 0 1} =
      {v | v ∈ D.surface.normal ∧ v.proj ∉ B.toFun '' Metric.ball 0 1})
    (hA : A.IgnoresFraming (L i)) (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)) :
    DirectSum.of (fun p => A.space T p) (D'.surface.degree N d) (A.evaluate D' d v) =
      DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  let e : Unit ⊕ {j // j ≠ i} ≃ ι :=
    { toFun := Sum.elim (fun _ => i) Subtype.val
      invFun := fun j => if hj : j = i then .inl () else .inr ⟨j, hj⟩
      left_inv := fun
        | .inl _ => dif_pos rfl
        | .inr j => dif_neg j.2
      right_inv := fun j => by by_cases hj : j = i <;> simp [hj] }
  let _ := sumOrder Unit {j // j ≠ i}
  rw [A.of_evaluate_eq_reindex D e, A.of_evaluate_eq_reindex D' e]
  refine congrArg _ (A.of_evaluate_eq_of_collar_sum (D.reindex e) (D'.reindex e) (B := B)
    (r := r) ⟨h.pos, h.lt_one, h.image_subset, h.ball_eq, h.crosses, h.carrier_inter⟩
    (fun j => hout j.1 j.2) (funext fun j => congrFun hball (e j)) hc hf hn hA _ _)

/-- **Framings turned inside collars.**  A diagram with collars of all its balls, the framing of
its surface turned inside each of them by an angle which is a multiple of `2π` at the boundary
of the surface and outside the collar, has the same values, if the algebra ignores the framings
of the links of its balls. -/
theorem exists_turned_of_collars [Fintype ι] [LinearOrder ι] (D : Diagram L T) {n m : E4 → E4}
    (hm : D.surface.IsPartner n m) (hms : ContDiff ℝ ∞ m)
    (hn : D.surface.normal = (fun x => (⟨x, n x⟩ : TangentBundle (𝓡 4) E4)) '' D.surface.carrier)
    {B : ι → Ball (Manifold.Orientation.euclidean 4)} {r : ι → ℝ}
    (hB : ∀ i, D.IsCollar i (B i) (r i))
    (hdisj : Pairwise fun i j => Disjoint (B i).image (B j).image)
    (hA : ∀ i, A.IgnoresFraming (L i)) {θ : ι → E4 → ℝ} (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hcos : ∀ i, ∀ x ∈ D.surface.carrier,
      x ∈ D.surface.boundary ∨ x ∉ (B i).toFun '' Metric.ball 0 1 → Real.cos (θ i x) = 1) :
    ∃ D' : Diagram L T, D'.ball = D.ball ∧ D'.surface.carrier = D.surface.carrier ∧
      D'.surface.frames = D.surface.frames ∧
      D'.surface.normal = (fun x => (⟨x, Surface.turnField n m (fun y => ∑ i, θ i y) x⟩ :
        TangentBundle (𝓡 4) E4)) '' D.surface.carrier ∧
      ∀ d v, DirectSum.of (fun p => A.space T p) (D'.surface.degree N d) (A.evaluate D' d v) =
        DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  suffices ∀ s : Finset ι, ∃ D' : Diagram L T, D'.ball = D.ball ∧
      D'.surface.carrier = D.surface.carrier ∧ D'.surface.frames = D.surface.frames ∧
      D'.surface.normal = (fun x => (⟨x, Surface.turnField n m (fun y => ∑ i ∈ s, θ i y) x⟩ :
        TangentBundle (𝓡 4) E4)) '' D.surface.carrier ∧
      ∀ d v, DirectSum.of (fun p => A.space T p) (D'.surface.degree N d) (A.evaluate D' d v) =
        DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨D, rfl, rfl, rfl, hn.trans (image_congr fun x _ => ?_), fun _ _ => rfl⟩
    simp [Surface.turnField]
  | @insert j s hjs ih =>
    obtain ⟨E, hEb, hEc, hEf, hEn, hEv⟩ := ih
    have hsin : ∀ i, ∀ x ∈ D.surface.carrier,
        x ∈ D.surface.boundary ∨ x ∉ (B i).toFun '' Metric.ball 0 1 → Real.sin (θ i x) = 0 :=
      fun i x hx hxi => Real.sin_eq_zero_iff_cos_eq.2 (.inl (hcos i x hx hxi))
    -- turns vanish off their collars
    have hoff : ∀ (t : Finset ι) x, x ∈ D.surface.carrier →
        (∀ i ∈ t, x ∈ D.surface.boundary ∨ x ∉ (B i).toFun '' Metric.ball 0 1) →
        Surface.turnField n m (fun y => ∑ i ∈ t, θ i y) x = n x := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro x _ _; simp [Surface.turnField]
      | @insert a t hat iht =>
        intro x hx h
        rw [← iht x hx fun i hi => h i (Finset.mem_insert_of_mem hi)]
        simp [Surface.turnField, Finset.sum_insert hat, Real.cos_add, Real.sin_add,
          hcos a x hx (h a (Finset.mem_insert_self a t)),
          hsin a x hx (h a (Finset.mem_insert_self a t))]
    have hbd : D.surface.boundary ⊆ D.surface.carrier := by
      obtain ⟨P, _, _, _, _, _, oP, e, ν, -, -, -, -, -, -, hPc, hPb, -⟩ :=
        D.surface.exists_parametrization'
      exact hPb.trans_subset ((image_subset_range _ _).trans hPc.symm.subset)
    obtain ⟨F, hFb, hFc, -, hFf, hFn⟩ := D.exists_turned (θ := fun y => ∑ i ∈ insert j s, θ i y)
      hm hms hn (ContDiff.sum fun i _ => hθ i) fun x hx =>
      hoff _ x (hbd hx) fun i _ => .inl hx
    refine ⟨F, hFb, hFc, hFf, hFn, fun d v => (Eq.trans ?_ (hEv d v))⟩
    refine A.of_evaluate_eq_of_collar E F (B := B j) (r := r j)
      ((hB j).congr (congrFun hEb j) hEc hEf fun u hu hup => ?_) (fun k hk => ?_)
      (hFb.trans hEb.symm) (hFc.trans hEc.symm) (hFf.trans hEf.symm) ?_ (hA j) d v
    · rw [hn] at hu
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨p, hp⟩ := hup
      have hxj : x ∈ (B j).image := ⟨p, sphere_subset_closedBall p.2, hp⟩
      rw [hEn]
      refine ⟨x, hx, congrArg (fun w : E4 => (⟨x, w⟩ : TangentBundle (𝓡 4) E4))
        (hoff _ x hx fun i hi => .inr fun hxi => ?_)⟩
      exact disjoint_left.1 (hdisj (i := i) (j := j) fun h => hjs (h ▸ hi))
        (image_mono ball_subset_closedBall hxi) hxj
    · rw [congrFun hEb k]
      exact (hdisj hk).mono_left
        ((hB k).image_ball_subset.trans (image_mono ball_subset_closedBall))
    · rw [hFn, hEn]
      ext u
      refine and_congr_left fun hu => ?_
      constructor <;> rintro ⟨x, hx, rfl⟩ <;>
        refine ⟨x, hx, congrArg (fun w : E4 => (⟨x, w⟩ : TangentBundle (𝓡 4) E4)) ?_⟩ <;>
        simp [Surface.turnField, Finset.sum_insert hjs, Real.cos_add, Real.sin_add,
          hcos j x hx (.inr hu), hsin j x hx (.inr hu)]

end Theory

end Lasagna

end
