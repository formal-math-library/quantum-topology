/-
The parameters of the arcs of a move made into nodes of polygons.
-/
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.FloerLinks.MoveStep.MovedLink
import Canon.Lemmas.FloerLinks.Picture.Reparam
import Canon.Lemmas.FloerLinks.Picture.Separation
import Canon.Lemmas.Knot.Reparam

/-!
# Nodal arcs

After a change of the parameters the ends of the arcs of a move are nodes of all polygons with a
suitable number of edges, while no double point is one.

## Main definitions

* `FloerLinks.MoveStep.reparamDiagram`: a diagram with other parameters.
* `FloerLinks.MoveStep.reparamLink`: a link with other parameters.
* `FloerLinks.MoveStep.IsNodalFor`: the ends are nodes and no double point is one.

## Main results

* `FloerLinks.MoveStep.IsMoveArcs.exists_nodal`.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff RealInnerProductSpace

open Diagram (SameParam PlaneDiagram planeDet IsCircleReparam polygonAngle sameParam_reparam_iff)
open Diagram.PlaneDiagram (OnArc InArc onArc_of_mem)

namespace FloerLinks.MoveStep

variable {n : ℕ}

/-- A circle reparametrisation moves curves with their velocities. -/
theorem deriv_comp_reparam {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : Differentiable ℝ γ)
    {φ : ℝ → ℝ} (hφ : IsCircleReparam φ) (t : ℝ) :
    deriv (fun s => γ (φ s)) t = deriv φ t • deriv γ (φ t) :=
  ((hγ _).hasDerivAt.scomp t (hφ.1.differentiable (by simp) t).hasDerivAt).deriv

/-- The diagram with other parameters. -/
def reparamDiagram (D : PlaneDiagram n) (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, IsCircleReparam (φ i)) :
    PlaneDiagram n where
  toFun i t := D i (φ i t)
  contDiff' i := (D.contDiff i).comp (hφ i).1
  periodic' i t := by
    show D i (φ i (t + 2 * Real.pi)) = _
    rw [(hφ i).2.1]
    exact D.periodic _ _
  deriv_ne_zero' i t := by
    rw [deriv_comp_reparam ((D.contDiff i).differentiable (by simp)) (hφ i)]
    exact smul_ne_zero ((hφ i).2.2 t).ne' (D.deriv_ne_zero i _)
  transversal' i j s t h hne := by
    rw [deriv_comp_reparam ((D.contDiff i).differentiable (by simp)) (hφ i),
      deriv_comp_reparam ((D.contDiff j).differentiable (by simp)) (hφ j)]
    have hli := (D.transversal h fun h' => hne ((sameParam_reparam_iff hφ).1 h')).units_smul
      ![Units.mk0 _ ((hφ i).2.2 s).ne', Units.mk0 _ ((hφ j).2.2 t).ne']
    convert hli using 1
    funext l
    fin_cases l <;> rfl
  no_triple' i j l s t u h h' :=
    (D.no_triple h h').imp (sameParam_reparam_iff hφ).1
      (Or.imp (sameParam_reparam_iff hφ).1 (sameParam_reparam_iff hφ).1)
  IsOver i t := D.IsOver i (φ i t)
  isOver_periodic' i t := by
    rw [(hφ i).2.1]
    exact D.isOver_periodic _ _
  isOver_crossing' i s h := by
    obtain ⟨j, t, h1, h2⟩ := D.isOver_crossing h
    obtain ⟨u, rfl⟩ := (hφ j).surjective t
    exact ⟨j, u, h1, fun hs => h2 ((sameParam_reparam_iff hφ).2 hs)⟩
  isOver_xor' i j s t h hne :=
    D.isOver_xor h fun h' => hne ((sameParam_reparam_iff hφ).1 h')

/-- The link with other parameters. -/
def reparamLink (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, IsCircleReparam (φ i)) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  L.reparam φ (fun i => (hφ i).1) (fun i => (hφ i).2.2) fun i => (hφ i).2.1

/-- The reparametrised link projects to the reparametrised diagram. -/
theorem isProjectionOf_reparamLink {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L) (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, IsCircleReparam (φ i)) :
    (reparamDiagram D φ hφ).IsProjectionOf (reparamLink L φ hφ) :=
  ⟨fun i t => hD.1 i (φ i t), fun i j _ _ h hne =>
    hD.2 i j _ _ h fun h' => hne ((sameParam_reparam_iff hφ).1 h')⟩

variable {a : ℕ}

/-- All polygons with a multiple of `K` edges have nodes at the ends of the arcs and none at a
double point. -/
def IsNodalFor (D : Fin 2 → PlaneDiagram n) (lo hi : Fin a → ℝ) (K : ℕ) :
    Prop :=
  0 < K ∧ ∀ N : ℕ, K ∣ N + 1 →
    (∀ q, (∃ z : ℤ, polygonAngle N z = lo q) ∧ ∃ z : ℤ, polygonAngle N z = hi q) ∧
    ∀ e i j s t, D e i s = D e j t → ¬ SameParam i j s t → ∀ z : ℤ, s ≠ polygonAngle N z

variable {D : Fin 2 → PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
  {I : Fin a → Fin n} {lo hi : Fin a → ℝ}

/-- The arcs of a move after a change of the parameters. -/
theorem IsMoveArcs.reparam (h : IsMoveArcs D c r I lo hi) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, IsCircleReparam (φ i)) {lo' hi' : Fin a → ℝ} (hlo : ∀ q, φ (I q) (lo' q) = lo q)
    (hhi : ∀ q, φ (I q) (hi' q) = hi q) :
    IsMoveArcs (fun e => reparamDiagram (D e) φ hφ) c r I lo' hi' ∧
      ∀ e q, (EntersTransversally (D e (I q)) c (lo q) →
          EntersTransversally (reparamDiagram (D e) φ hφ (I q)) c (lo' q)) ∧
        (LeavesTransversally (D e (I q)) c (hi q) →
          LeavesTransversally (reparamDiagram (D e) φ hφ (I q)) c (hi' q)) := by
  have hm : ∀ i, StrictMono (φ i) := fun i => (hφ i).strictMono
  have hs : ∀ {i j : Fin n} {s t : ℝ}, SameParam i j (φ i s) (φ j t) ↔ SameParam i j s t :=
    sameParam_reparam_iff hφ
  have hon : ∀ q j u, OnArc (I q) (lo' q) (hi' q) j u ↔
      OnArc (I q) (lo q) (hi q) j (φ j u) := fun q j u => by
    refine and_congr_right fun hj => exists_congr fun z => ?_
    subst hj
    rw [← (hφ _).add_int_mul, mem_Icc, mem_Icc, ← hlo, ← hhi, (hm _).le_iff_le, (hm _).le_iff_le]
  have hin : ∀ q j u, InArc (I q) (lo' q) (hi' q) j u ↔
      InArc (I q) (lo q) (hi q) j (φ j u) := fun q j u => by
    refine and_congr_right fun hj => exists_congr fun z => ?_
    subst hj
    rw [← (hφ _).add_int_mul, mem_Ioo, mem_Ioo, ← hlo, ← hhi, (hm _).lt_iff_lt, (hm _).lt_iff_lt]
  set R : Fin 2 → PlaneDiagram n := fun e => reparamDiagram (D e) φ hφ
  set P : (Fin a × ℝ) × Fin a × ℝ → (Fin a × ℝ) × Fin a × ℝ := fun y =>
    ((y.1.1, φ (I y.1.1) y.1.2), y.2.1, φ (I y.2.1) y.2.2) with hP
  have hcr : ∀ e y, y ∈ arcCrossings (R e) I lo' hi' ↔ P y ∈ arcCrossings (D e) I lo hi := by
    intro e y
    simp only [arcCrossings, mem_ofPred_eq, P, mem_Icc, ← hlo, ← hhi, (hm _).le_iff_le, hs]
    rfl
  have hPi : Function.Injective P := fun y y' he => by
    simp only [P, Prod.mk.injEq] at he
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := he
    exact Prod.ext (Prod.ext h1 ((hm (I y.1.1)).injective (h2.trans (by rw [h1]))))
      (Prod.ext h3 ((hm (I y.2.1)).injective (h4.trans (by rw [h3]))))
  have hPs : Function.Surjective P := fun y => by
    obtain ⟨u, hu⟩ := (hφ (I y.1.1)).surjective y.1.2
    obtain ⟨w, hw⟩ := (hφ (I y.2.1)).surjective y.2.2
    exact ⟨((y.1.1, u), y.2.1, w), by simp only [P, hu, hw, Prod.mk.eta]⟩
  have hset : ∀ e, arcCrossings (R e) I lo' hi' = P ⁻¹' arcCrossings (D e) I lo hi := fun e =>
    Set.ext fun y => hcr e y
  have hcard : ∀ e, (arcCrossings (R e) I lo' hi').ncard = (arcCrossings (D e) I lo hi).ncard :=
    fun e => by rw [hset, ncard_preimage_of_injective_subset_range hPi
      (by rw [hPs.range_eq]; exact subset_univ _)]
  have hd : ∀ e i t, deriv (R e i) t = deriv (φ i) t • deriv (D e i) (φ i t) := fun e i t =>
    deriv_comp_reparam (((D e).contDiff i).differentiable (by simp)) (hφ i) t
  refine ⟨⟨⟨fun e => (R e).contDiff, fun e => (R e).periodic, fun e => (R e).deriv_ne_zero,
    h.pair.pos, fun q => (hm (I q)).lt_iff_lt.1 (by rw [hlo, hhi]; exact h.pair.lt q),
    fun q => (hm (I q)).lt_iff_lt.1 (by
      rw [(hφ _).2.1, hlo, hhi]
      exact h.pair.short q),
    fun e j u => (h.pair.closed_iff e j _).trans (exists_congr fun q => (hon q j u).symm),
    fun e j u => (h.pair.open_iff e j _).trans (exists_congr fun q => (hin q j u).symm),
    fun j u hu => h.pair.agree j _ fun ⟨q, hq⟩ => hu ⟨q, (hin q j u).2 hq⟩,
    fun q e j u hu => hs.1 ?_, fun q e j u hu => hs.1 ?_,
    fun q q' j u h1 h2 => h.pair.disjoint q q' j _ ((hon q j u).1 h1) ((hon q' j u).1 h2)⟩,
    fun j u hu => h.over_agree j _ fun ⟨q, hq⟩ => hu ⟨q, (hin q j u).2 hq⟩,
    fun e => by rw [hset]; exact (h.finite e).preimage hPi.injOn,
    by rw [hcard, hcard]; exact h.kind,
    fun ha e y hy => h.apart ha e (P y) ((hcr e y).1 hy),
    fun ha e y hy y' hy' => h.second ha e (P y) ((hcr e y).1 hy) (P y') ((hcr e y').1 hy'),
    fun ha => ?_⟩, fun e q => ⟨fun he => ?_, fun he => ?_⟩⟩
  · rw [hlo]
    refine h.pair.lo_simple q e j _ (hu.trans ?_)
    show D e (I q) (φ (I q) (lo' q)) = _
    rw [hlo]
  · rw [hhi]
    refine h.pair.hi_simple q e j _ (hu.trans ?_)
    show D e (I q) (φ (I q) (hi' q)) = _
    rw [hhi]
  · obtain ⟨T, M, B, X, Y, Z, n1, n2, n3, hsT, hsign, o1, o2, o3⟩ := h.third ha
    choose XT hXT using fun e => (hφ (I T)).surjective (X e).1
    choose XM hXM using fun e => (hφ (I M)).surjective (X e).2
    choose YT hYT using fun e => (hφ (I T)).surjective (Y e).1
    choose YB hYB using fun e => (hφ (I B)).surjective (Y e).2
    choose ZM hZM using fun e => (hφ (I M)).surjective (Z e).1
    choose ZB hZB using fun e => (hφ (I B)).surjective (Z e).2
    refine ⟨T, M, B, fun e => (XT e, XM e), fun e => (YT e, YB e), fun e => (ZM e, ZB e),
      n1, n2, n3, fun e => Set.ext fun y => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcr, hsT]
      simp only [mem_insert_iff, mem_singleton_iff]
      rw [← hXT e, ← hXM e, ← hYT e, ← hYB e, ← hZM e, ← hZB e]
      exact or_congr (hPi.eq_iff (b := ((T, XT e), M, XM e)))
        (or_congr (hPi.eq_iff (b := ((T, YT e), B, YB e)))
          (hPi.eq_iff (b := ((M, ZM e), B, ZB e))))
    · have hdet : ∀ i j s t, 0 < planeDet (deriv (R 0 i) s) (deriv (R 0 j) t) ↔
          0 < planeDet (deriv (D 0 i) (φ i s)) (deriv (D 0 j) (φ j t)) := fun i j s t => by
        rw [hd, hd]
        simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
        rw [show ∀ x y p q r u : ℝ, x * p * (y * q) - x * r * (y * u) =
          x * y * (p * q - r * u) from fun x y p q r u => by ring]
        exact mul_pos_iff_of_pos_left (mul_pos ((hφ i).2.2 s) ((hφ j).2.2 t))
      simp only [CyclicThird.IsPositiveSigns, hdet, hXT, hXM, hYT, hYB, hZM, hZB] at hsign ⊢
      exact hsign
    · simpa only [← hXT, ← hYT, (hm _).lt_iff_lt] using o1
    · simpa only [← hXM, ← hZM, (hm _).lt_iff_lt] using o2
    · simpa only [← hYB, ← hZB, (hm _).lt_iff_lt] using o3
  · show ⟪R e (I q) (lo' q) - c, deriv (R e (I q)) (lo' q)⟫ < 0
    rw [hd, real_inner_smul_right, hlo, show R e (I q) (lo' q) = D e (I q) (lo q) by
      rw [← hlo]; rfl]
    exact mul_neg_of_pos_of_neg ((hφ _).2.2 _) he
  · show 0 < ⟪R e (I q) (hi' q) - c, deriv (R e (I q)) (hi' q)⟫
    rw [hd, real_inner_smul_right, hhi, show R e (I q) (hi' q) = D e (I q) (hi q) by
      rw [← hhi]; rfl]
    exact mul_pos ((hφ _).2.2 _) he

/-- Different ends of arcs are different points of the circles. -/
theorem IsMoveArcs.end_injective (h : IsMoveArcs D c r I lo hi) {q q' : Fin a} {x x' : Bool}
    (hx : SameParam (I q) (I q') (bif x then hi q else lo q) (bif x' then hi q' else lo q')) :
    q = q' ∧ x = x' := by
  have hmem : ∀ p y, OnArc (I p) (lo p) (hi p) (I p) (bif y then hi p else lo p) := fun p y =>
    onArc_of_mem (by cases y <;> simp [(h.pair.lt p).le])
  have hq : q = q' := by
    obtain ⟨hI, z, hz⟩ := hx
    obtain ⟨-, w, hw⟩ := hmem q' x'
    refine h.pair.disjoint q q' (I q) _ (hmem q x) ⟨hI, w - z, ?_⟩
    push_cast
    convert hw using 1
    linarith
  subst hq
  refine ⟨rfl, ?_⟩
  have := PlaneDiagram.eq_of_sameParam_of_mem_Icc (h.pair.short q)
    (by cases x <;> simp [(h.pair.lt q).le]) (by cases x' <;> simp [(h.pair.lt q).le]) hx
  have hne := (h.pair.lt q).ne
  cases x <;> cases x' <;> simp_all

/-- **Nodal arcs.**  A change of the parameters makes the ends of the arcs nodes. -/
theorem IsMoveArcs.exists_nodal (h : IsMoveArcs D c r I lo hi) :
    ∃ (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, IsCircleReparam (φ i)) (K : ℕ) (lo' hi' : Fin a → ℝ),
      IsMoveArcs (fun e => reparamDiagram (D e) φ hφ) c r I lo' hi' ∧
      IsNodalFor (fun e => reparamDiagram (D e) φ hφ) lo' hi' K ∧
      ∀ e q, (EntersTransversally (D e (I q)) c (lo q) →
          EntersTransversally (reparamDiagram (D e) φ hφ (I q)) c (lo' q)) ∧
        (LeavesTransversally (D e (I q)) c (hi q) →
          LeavesTransversally (reparamDiagram (D e) φ hφ (I q)) c (hi' q)) := by
  classical
  set P : Fin a × Bool → ℝ := fun l => bif l.2 then hi l.1 else lo l.1
  have hsimple : ∀ l : Fin a × Bool, IsSimpleAt (fun e => ⇑(D e)) (I l.1) (P l) := by
    rintro ⟨q, _ | _⟩
    exacts [h.pair.lo_simple q, h.pair.hi_simple q]
  have hone : ∀ i : Fin n, ∃ φ : ℝ → ℝ, IsCircleReparam φ ∧ ∃ K : ℕ, 0 < K ∧
      ∀ N : ℕ, K ∣ N + 1 → (∀ l : {l : Fin a × Bool // I l.1 = i},
        ∃ z : ℤ, φ (polygonAngle N z) = P l.1) ∧
      ∀ e j s t, D e i s = D e j t → ¬ SameParam i j s t → ∀ z : ℤ, φ (polygonAngle N z) ≠ s := by
    intro i
    have hDc : {s | ∃ e, D e i s ∈ (D e).crossings}.Countable := by
      have : {s | ∃ e, D e i s ∈ (D e).crossings} ⊆
          ⋃ e, {s | ∃ j t, Picture.IsDoublePair (D e).toFun i j s t} := by
        rintro s ⟨e, j, l, u, w, hu, hw, hne⟩
        refine mem_iUnion.2 ⟨e, ?_⟩
        by_cases hj : SameParam j i u s
        · exact ⟨l, w, hw.symm, fun hl => hne (hj.trans hl)⟩
        · exact ⟨j, u, hu.symm, fun hl => hj hl.symm⟩
      refine Countable.mono this (countable_iUnion fun e => ?_)
      refine Countable.mono ?_ (Picture.countable_doubleParams (f := (D e).toFun)
        ⟨fun k => ((D e).contDiff k).of_le (by simp), (D e).periodic', (D e).deriv_ne_zero',
          fun p q s t hp => (D e).transversal hp.1 hp.2, (D e).no_triple'⟩)
      exact fun s ⟨j, t, hst⟩ => ⟨i, j, t, hst⟩
    obtain ⟨φ, h1, h2, h3, ⟨K, hK, hK'⟩, h4⟩ := Picture.exists_nodeParam
      (a := fun l : {l : Fin a × Bool // I l.1 = i} => P l.1)
      (fun l l' hne z he => hne <| by
        obtain ⟨e1, e2⟩ := h.end_injective (q := l.1.1) (q' := l'.1.1) (x := l.1.2) (x' := l'.1.2)
          ⟨l.2.trans l'.2.symm, z, by simp only [P] at he; exact sub_eq_iff_eq_add'.2 he⟩
        exact Subtype.ext (Prod.ext e1 e2))
      hDc (by
        rintro x ⟨e, he⟩ l z rfl
        have heq : D e i (P l.1 + z * (2 * Real.pi)) = D e i (P l.1) :=
          ((D e).periodic i).int_mul z _
        rw [heq] at he
        obtain ⟨j, k, u, w, hu, hw, hne⟩ := he
        have hl := l.2
        refine hne ((hsimple l.1 e j u ?_).trans (hsimple l.1 e k w ?_).symm) <;> rw [hl]
        exacts [hu, hw])
    refine ⟨φ, ⟨h1, h3, h2⟩, K, hK, fun N hN => ⟨hK' N hN, fun e j s t he hne z hz =>
      h4 s ⟨e, i, j, s, t, rfl, he.symm, hne⟩ N z hz⟩⟩
  choose φ hφ K hK hK' using hone
  choose lo' hlo using fun q => (hφ (I q)).surjective (lo q)
  choose hi' hhi using fun q => (hφ (I q)).surjective (hi q)
  obtain ⟨h', htr⟩ := h.reparam hφ hlo hhi
  refine ⟨φ, hφ, ∏ i, K i, lo', hi', h', ⟨Finset.prod_pos fun i _ => hK i, fun N hN => ?_⟩, htr⟩
  have hdvd : ∀ i, K i ∣ N + 1 := fun i => (Finset.dvd_prod_of_mem K (Finset.mem_univ i)).trans hN
  refine ⟨fun q => ⟨?_, ?_⟩, fun e i j s t he hne z hz => ?_⟩
  · obtain ⟨z, hz⟩ := (hK' (I q) N (hdvd _)).1 ⟨(q, false), rfl⟩
    exact ⟨z, (hφ _).strictMono.injective (hz.trans (hlo q).symm)⟩
  · obtain ⟨z, hz⟩ := (hK' (I q) N (hdvd _)).1 ⟨(q, true), rfl⟩
    exact ⟨z, (hφ _).strictMono.injective (hz.trans (hhi q).symm)⟩
  · exact (hK' i N (hdvd _)).2 e j _ _ he (fun hs => hne ((sameParam_reparam_iff hφ).1 hs)) z
      (by rw [hz])

end FloerLinks.MoveStep

end
