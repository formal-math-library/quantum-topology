/-
The filtration of bordisms by the index of critical points, in the proofs and officially.
-/
import Canon.CobordismGeneral.Generation.Proofs.Classes.Isolated
import Canon.CobordismGeneral.Generation.Proofs.Classes.OpenClasses
import Canon.Lemmas.Links2.Proofs.CobordismGeneral.FrameChart
import Canon.Lemmas.Links2.Proofs.CobordismGeneral.FramedCriticalPoint
import Canon.Lemmas.Links2.Proofs.HigherBordism.Members
import Canon.Published2.IndexFiltration.Stage

/-!
# The filtration of bordisms by the index

The proofs on cobordisms of general dimension filter the families of bordisms with frames and labels
by the indices of the critical points of the last time.  Officially, a stage of the index filtration
consists of bordisms with a `k`-typical framed function.  The steps of the proofs are those families
whose members lie in a stage with the last time as function, and whose labels frame the critical
points as this framed function does.

## Main definitions

* `Published2.Links.CobordismGeneral.IsFramedBy`: the labels frame a critical point by some vectors.

## Main results

* `Published2.Links.CobordismGeneral.mem_filtration_iff`: the steps of the filtration.
* `Published2.Links.CobordismGeneral.mem_framedSub_iff`: bordisms with a framed function.
-/

open CategoryTheory Canon.Bordism Filter HigherBord Opposite
open _root_.CobordismGeneral
open _root_.CobordismGeneral.Generation (Coord filtration framedSub isOpenCondition_isInFiltration)
open CobordismLow.Opens (fieldBord value)
open scoped ContDiff Manifold Topology

namespace Published2.Links.CobordismGeneral

open FramedFunction HigherBordism IndexFiltration

variable {n : ℕ}

/-- The data of the proofs in a chart `c` with labels `a` are those of the last time. -/
theorem isDataOf_criticalData {c : Coord (n + 1) → Canon.Bordism.Ambient (n + 1)}
    {a : Fin (n + 1) → Coord (n + 1)}
    (hc : ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ (fun ξ => (c ξ).2 (Fin.last n)) ξ)
    (h0 : fderiv ℝ (fun ξ => (c ξ).2 (Fin.last n)) 0 = 0) :
    IsDataOf (criticalData c a) fun ξ => (c ξ).2 (Fin.last n) where
  smooth := hc
  critical := h0
  hessian_eq x y := by
    rw [Manifold.chartHessian_eq_fderiv_fderiv]
    have h := ((hc.self_of_nhds.fderiv_right (m := 1) (by norm_cast)).differentiableAt
      (by simp)).hasFDerivAt
    exact (DFunLike.congr_fun (h.clm_apply (hasFDerivAt_const y 0)).fderiv x).trans (by simp)
  cubic_eq x := by
    simp only [FramedFunction.thirdDerivative, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, id, zero_add]
    rfl

/-- At a critical point of a member the data in two charts meet the same conditions, if these read
the cubic term only on the kernel of the Hessian. -/
theorem criticalData_congr {L : Type} [TopologicalSpace L] {m : ℕ} {r : Fin (n + 1) → ℕ}
    {a : SimplexCategory} (σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m r a)
    (p : σ.family.total) {c c' : Coord (n + 1) → Canon.Bordism.Ambient (n + 1)}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hc' : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c')
    (h0 : fderiv ℝ (fun ξ => (c ξ).2 (Fin.last n)) 0 = 0) {Q : CriticalData (n + 1) L → Prop}
    (hQ : IsKernelDetermined Q) :
    Q (criticalData c (value σ p).2) ↔ Q (criticalData c' (value σ p).2) := by
  obtain ⟨X, d, -, hp, -, -, -, hd⟩ := exists_frameCharts σ p
  have h1 {c : Coord (n + 1) → Canon.Bordism.Ambient (n + 1)}
      (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
      (h0 : fderiv ℝ (fun ξ => (c ξ).2 (Fin.last n)) 0 = 0) :
      Q (criticalData (d ⟨p, hp⟩) (value σ p).2) ↔ Q (criticalData c (value σ p).2) :=
    ⟨(hd ⟨p, hp⟩ c hc h0 hQ).2, fun h => by_contra fun h' => (hd ⟨p, hp⟩ c hc h0 hQ.not).2 h' h⟩
  exact (h1 hc h0).symm.trans
    (h1 hc' ((fderiv_time_eq_zero_iff hc' _).2 ((fderiv_time_eq_zero_iff hc _).1 h0)))

/-- Whether labels frame a critical point depends on the cubic term only on the kernel. -/
theorem isKernelDetermined_labelsFrame {j : ℕ} (u : Fin j → Coord n) :
    IsKernelDetermined fun J => LabelsFrame J u := by
  rintro ⟨A, B, C⟩ ⟨A', B', C'⟩ hs hA hC hB h
  obtain rfl : A' = A := hA
  obtain rfl : C' = C := hC
  exact ⟨h.1, fun w hw hw0 => h.2 w hw (hw0.trans_eq (hB w (ContinuousLinearMap.ext hw)))⟩

/-- The vectors of a frame are not zero. -/
theorem ne_zero_of_isFramed {f : Coord n → ℝ} {j : ℕ} {u : Fin j → Coord n}
    (h : IsFramedMorsePoint 𝓘(ℝ, Coord n) f 0 u ∨ ∃ w,
      IsFramedBirthDeathPoint 𝓘(ℝ, Coord n) f 0 (Fin.snoc u w : Fin (j + 1) → Coord n))
    (i : Fin j) : u i ≠ 0 := by
  obtain h | ⟨w, h⟩ := h
  · exact (linearIndependent_of_frame h.2.2).ne_zero i
  · have h1 := h.2.1
    simp only [Fin.snoc_castSucc] at h1
    exact (linearIndependent_of_frame h1).ne_zero i

/-- The union of a tuple of disjoint bordisms lies in some `ℝ^r × ℝ^d` and is a family of manifolds
there. -/
theorem exists_total_eq {d m l : ℕ} {K : Fin d → ℕ} (q : StablePBordTuple n d m K l) :
    ∃ (r : ℕ) (M : Set (Total r d l)), Total.toInf '' M = total q ∧ ∀ x ∈ M,
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj r d l) (simplexDirection l)
        x.toAmbient := by
  obtain ⟨⟨r, h⟩, hd⟩ := q.2
  choose σ hI hM using h
  obtain ⟨τ, -, hτ⟩ := PBordSimplex.exists_iUnion q.1.1 σ hI fun β γ hβγ =>
    Disjoint.of_image (f := Total.toInf) (by rw [hM, hM]; exact hd hβγ)
  exact ⟨r, τ.M, by rw [hτ, Set.image_iUnion]; exact Set.iUnion_congr hM, τ.submersion⟩

/-- The points of a member. -/
theorem mem_total_iff {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {σ : BordismFamily n m K a.len}
    {s : Canon.TopologicalSimplex a.len} {q : StablePBordTuple n n m K 0} (hq : IsMember σ s q)
    {x : TotalInf n 0} : x ∈ total q ↔ ((x.1, x.2.1), s) ∈ σ.total := by
  obtain ⟨x, t, u⟩ := x
  obtain rfl := ExtSimplex.eq_vertex_zero u
  simp only [total, BordismFamily.total, Set.mem_iUnion]
  exact exists_congr fun β => hq.2 (x, t) β

section Family

variable {k m : ℕ} {K : Fin (n + 1) → ℕ} {a : SimplexCategory}
  (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m K a)

/-- The labels of `σ` **frame** the point `p` by the vectors `v 0, v 1, …` if this holds in the
frame charts at `p` whenever it is a critical point of the last time.  The vectors are zero with the
exception of the first ones. -/
def IsFramedBy (p : σ.family.total) (v : ℕ → Canon.Bordism.Ambient (n + 1)) : Prop :=
  ∀ c, IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c →
    fderiv ℝ (fun ξ => (c ξ).2 (Fin.last n)) 0 = 0 →
      ∃ (j : ℕ) (u : Fin j → Coord (n + 1)), LabelsFrame (criticalData c (value σ p).2) u ∧
        (∀ i : Fin j, v i = frameMap (value σ p).1 (u i)) ∧ ∀ i, j ≤ i ↔ v i = 0

/-- The bordism `p` with a typical framed function is the member of `σ` at the parameter `s`, with
its last time as function and with vectors by which its labels frame the critical points. -/
structure IsTypicalMember (s : Canon.TopologicalSimplex a.len) {k : ℤ}
    (p : TypicalTuple (n + 1) n k m K 0) : Prop where
  isMember : IsMember σ.family s p.bordisms
  eq_last : ∀ x ∈ total p.bordisms, p.f x = x.2.1 (Fin.last n)
  isFramedBy : ∀ q : σ.family.total, q.1.2 = s →
    IsFramedBy σ q (p.v (q.1.1.1, q.1.1.2, ExtSimplex.vertex 0))

variable {σ}

/-- Each point has a frame chart that is smooth near the centre. -/
theorem exists_smoothChart (p : σ.family.total) :
    ∃ c, IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c ∧
      (∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ (fun η => (c η).2 (Fin.last n)) ξ) ∧
      ∀ r, ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ (fun η => projLinear (n + 1) r (c η)) ξ := by
  obtain ⟨N, hN, hfam⟩ := σ.family.isBordismFamily_total.exists_chart
  obtain ⟨D, ψ, hD, h0D, hψ, -, -, -, hc⟩ := exists_smooth_isFrameChart σ hN hfam p
  have h (r : ℕ) : ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ (fun η => projLinear (n + 1) r
      (inclLinear (n + 1) N (ψ η))) ξ := by
    filter_upwards [hD.mem_nhds h0D] with ξ hξ
    exact ((projLinear (n + 1) r).comp (inclLinear (n + 1) N)).contDiff.contDiffAt.comp ξ
      (hψ.contDiffAt (hD.mem_nhds hξ))
  exact ⟨_, hc, (h 0).mono fun ξ hξ => contDiffAt_pi.1 hξ.snd _, h⟩

/-- The vectors of a frame are independent. -/
theorem linearIndependent_value (p : σ.family.total) : LinearIndependent ℝ (value σ p).1 :=
  ((σ.str : TangentField (labelType (n + 1)) σ.family.total).isAdmissible p).1

/-- The points of a member, in some `ℝ^r × ℝ^(n+1)`. -/
theorem exists_mem_eq {r : ℕ} {M : Set (Total r (n + 1) 0)} {s : Canon.TopologicalSimplex a.len}
    {q : StablePBordTuple (n + 1) (n + 1) m K 0} (hq : IsMember σ.family s q)
    (hM : Total.toInf '' M = total q) :
    ∀ e ∈ fibre σ.family.total s, ∃ y ∈ M, (extendZero r y.1, y.2.1) = e := by
  intro e he
  obtain ⟨y, hy, hye⟩ := hM.symm.subset
    ((mem_total_iff hq (x := (e.1, e.2, ExtSimplex.vertex 0))).2 he)
  exact ⟨y, hy, Prod.ext (congrArg Prod.fst hye :) (congrArg (fun y => y.2.1) hye :)⟩

/-- If a member of `σ` is a bordism with a typical framed function, then its critical points meet
the conditions of the filtration. -/
theorem IsTypicalMember.isInFiltration {p : σ.family.total}
    {t : TypicalTuple (n + 1) n (k - 1) m K 0} (ht : IsTypicalMember σ p.1.2 t)
    {c : Coord (n + 1) → Canon.Bordism.Ambient (n + 1)}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hs : ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ (fun η => (c η).2 (Fin.last n)) ξ)
    (hs' : ∀ r, ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ (fun η => projLinear (n + 1) r (c η)) ξ)
    (h0 : fderiv ℝ (fun ξ => (c ξ).2 (Fin.last n)) 0 = 0) :
    CriticalData.IsInFiltration k (criticalData c (value σ p).2) := by
  obtain ⟨j, u, hu, hv, hv0⟩ := ht.isFramedBy p rfl c hc h0
  obtain ⟨r, M, w, hM, hw, htyp⟩ := t.isTypicalFamily
  obtain ⟨x, hxM, hx⟩ := hM.symm.subset
    ((mem_total_iff ht.isMember (x := (p.1.1.1, p.1.1.2, ExtSimplex.vertex 0))).2 p.2)
  have hS := exists_mem_eq ht.isMember hM
  have hL := injective_projLinear_frameMap hc hS (linearIndependent_value p)
  have hpx : p.1.1 = (extendZero r x.1, x.2.1) :=
    Prod.ext (congrArg Prod.fst hx).symm (congrArg (fun y => y.2.1) hx).symm
  have hpar := isParametrization_toParametrization (hpx ▸ hc) hS (linearIndependent_value p) (hs' r)
  obtain ⟨j', u', hu', h1, h2⟩ := (isTypicalPoint_toParametrization_iff hc hpar fun y hy =>
    ht.eq_last _ (hM.subset ⟨y, hy, rfl⟩)).1 (htyp.isTypicalPoint_of hpar)
  replace h2 := h2.resolve_left fun h => h.1 h0
  have hwx := hw x hxM
  rw [hx] at hwx
  have hwv (i) : w x i = projLinear (n + 1) r
      (t.v (p.1.1.1, p.1.1.2, ExtSimplex.vertex 0) i) := by
    rw [hwx]
    exact Prod.ext (funext fun j => by simp [projLinear, extendZero]) rfl
  obtain rfl : j' = j := eq_of_forall_ge_iff fun i => by
    rw [hv0]
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · rw [hwx, h1 i hi]
      exact Prod.ext (funext fun j => by simp [extendZero]) rfl
    · by_contra! hi'
      refine ne_zero_of_isFramed (h2.imp And.left fun ⟨w, h⟩ => ⟨w, h.1⟩) ⟨i, hi'⟩ (hL ?_)
      simp only [map_zero]
      rw [← hu' ⟨i, hi'⟩, hwv, hi, map_zero]
  obtain rfl : u' = u := funext fun i => hL ((hu' i).symm.trans ((hwv i).trans (by rw [hv])))
  exact (isDataOf_criticalData hs h0).isInFiltration_iff.2 ⟨j', u', hu,
    h2.imp_right fun ⟨w, h⟩ => ⟨w, h.1, h.2.1⟩⟩

/-- At each point of a family in a step of the filtration there are vectors as in a typical framed
function, with which the labels frame the point. -/
theorem exists_vectors (h : HasCriticalPointsIn (CriticalData.IsInFiltration k) σ)
    (p : σ.family.total) : ∃ (v : ℕ → Canon.Bordism.Ambient (n + 1))
      (c : Coord (n + 1) → Canon.Bordism.Ambient (n + 1)) (j : ℕ) (u : Fin j → Coord (n + 1)),
      IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c ∧
      (∀ r, ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ (fun η => projLinear (n + 1) r (c η)) ξ) ∧
      (∀ i : Fin j, v i = frameMap (value σ p).1 (u i)) ∧ (∀ i, j ≤ i ↔ v i = 0) ∧
      ((fderiv ℝ (fun ξ => (c ξ).2 (Fin.last n)) 0 ≠ 0 ∧ j = 0) ∨
        fderiv ℝ (fun ξ => (c ξ).2 (Fin.last n)) 0 = 0 ∧
        LabelsFrame (criticalData c (value σ p).2) u ∧
        (IsFramedMorsePoint 𝓘(ℝ, Coord (n + 1)) (fun ξ => (c ξ).2 (Fin.last n)) 0 u ∧
            (j : ℤ) ≤ k - 1 ∨
          ∃ w, IsFramedBirthDeathPoint 𝓘(ℝ, Coord (n + 1)) (fun ξ => (c ξ).2 (Fin.last n)) 0
            (Fin.snoc u w : Fin (j + 1) → Coord (n + 1)) ∧ (j : ℤ) < k - 1)) := by
  obtain ⟨c, hc, hs, hs'⟩ := exists_smoothChart p
  by_cases h0 : fderiv ℝ (fun ξ => (c ξ).2 (Fin.last n)) 0 = 0
  · obtain ⟨j, u, hu, hj⟩ := (isDataOf_criticalData hs h0).isInFiltration_iff.1 (h p c hc h0)
    refine ⟨fun i => if h : i < j then frameMap (value σ p).1 (u ⟨i, h⟩) else 0, c, j, u, hc, hs',
      fun i => dif_pos i.2, fun i => ⟨fun hi => dif_neg (not_lt.2 hi), fun hi => ?_⟩,
      .inr ⟨h0, hu, hj⟩⟩
    by_contra! hij
    have h1 := (dif_pos hij).symm.trans hi
    rw [frameMap_apply] at h1
    exact ne_zero_of_isFramed (hj.imp And.left fun ⟨w, h⟩ => ⟨w, h.1⟩) _
      (funext (Fintype.linearIndependent_iff.1 (linearIndependent_value p) _ h1))
  · exact ⟨0, c, 0, Fin.elim0, hc, hs', fun i => i.elim0, fun i => by simp, .inl ⟨h0, rfl⟩⟩

/-- The members of a family in a step of the filtration are bordisms with a typical framed
function. -/
theorem exists_isTypicalMember (h : HasCriticalPointsIn (CriticalData.IsInFiltration k) σ)
    (s : Canon.TopologicalSimplex a.len) :
    ∃ p : TypicalTuple (n + 1) n (k - 1) m K 0, IsTypicalMember σ s p := by
  classical
  obtain ⟨q, hq, -⟩ := existsUnique_isMember σ.family s
  obtain ⟨r, M, hM, hsub⟩ := exists_total_eq q
  have hS := exists_mem_eq hq hM
  choose v c j u hc hs hv hv0 hj using exists_vectors h
  let V (x : TotalInf (n + 1) 0) : ℕ → Canon.Bordism.Ambient (n + 1) :=
    if h : ((x.1, x.2.1), s) ∈ σ.family.total then v ⟨_, h⟩ else 0
  let W (x : Total r (n + 1) 0) (i : ℕ) := projLinear (n + 1) r (V x.toInf i)
  have hx {x : Total r (n + 1) 0} (hx : x ∈ M) : ((extendZero r x.1, x.2.1), s) ∈ σ.family.total :=
    (mem_total_iff hq).1 (hM.subset ⟨x, hx, rfl⟩)
  have hV {x : Total r (n + 1) 0} (hxM : x ∈ M) : V x.toInf = v ⟨_, hx hxM⟩ := dif_pos (hx hxM)
  have hf {x : TotalInf (n + 1) 0} (hx : x ∈ total q) :
      (total q).indicator (fun x => x.2.1 (Fin.last n)) x = x.2.1 (Fin.last n) :=
    Set.indicator_of_mem hx _
  have hW {x : Total r (n + 1) 0} (hxM : x ∈ M) (i : ℕ) :
      V x.toInf i = (extendZero r (W x i).1, (W x i).2) := by
    have h1 : V x.toInf i = inclLinear (n + 1) r (W x i) := by
      simp only [W, hV hxM]
      by_cases hi : i < j ⟨_, hx hxM⟩
      · rw [hv _ ⟨i, hi⟩]
        exact (inclLinear_projLinear_frameMap (hc _) hS _).symm
      · rw [(hv0 _ i).1 (not_lt.1 hi), map_zero, map_zero]
    rw [h1]
    exact Prod.ext (funext fun j => by
      by_cases hj : j < r <;> simp [inclLinear, extendZero, hj]) rfl
  have hfin (i : ℕ) : {y ∈ M | W y i ≠ 0}.Finite := by
    have h1 := Generation.finite_criticalPoints (l := k)
      (h.mono fun J hJ => (J.isInFiltration_succ).1 (hJ.succ J)) s
    refine (h1.preimage (f := fun y : Total r (n + 1) 0 => ((extendZero r y.1, y.2.1), s))
      fun y _ z _ hyz => ?_).subset fun y hy => ⟨?_, rfl⟩
    · exact Prod.ext (extendZero_injective r (congrArg (fun e => e.1.1) hyz)) (Prod.ext
        (congrArg (fun e => e.1.2) hyz) (Subsingleton.elim _ _))
    · refine (mem_criticalPoints_iff ⟨_, hx hy.1⟩).2 ((fderiv_time_eq_zero_iff (hc _) _).1 ?_)
      by_contra h0
      have h2 := ((hj ⟨_, hx hy.1⟩).resolve_right fun h => h0 h.1).2
      refine hy.2 ?_
      simp only [W, hV hy.1]
      rw [(hv0 _ i).1 (h2.trans_le i.zero_le), map_zero]
  have hT : IsTypicalFamily (n + 1) (k - 1) M
      ((total q).indicator (fun x => x.2.1 (Fin.last n)) ∘ Total.toInf) W :=
    { submersion := hsub
      exists_contDiff := fun x hxM => ⟨fun y => y.2.1 (Fin.last n), by fun_prop, by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact hf (hM.subset ⟨y, hy, rfl⟩)⟩
      isTypicalPoint := fun x hxM => by
        have hpar := isParametrization_toParametrization (hc ⟨_, hx hxM⟩) hS
          (linearIndependent_value _) (hs _ r)
        refine ⟨_, hpar, (isTypicalPoint_toParametrization_iff (hc ⟨_, hx hxM⟩) hpar fun y hy =>
          hf (hM.subset ⟨y, hy, rfl⟩)).2 ⟨_, u ⟨_, hx hxM⟩, fun i => ?_, fun i hi => ?_,
            (hj ⟨_, hx hxM⟩).imp_right fun h => h.2.2.imp_right fun ⟨w, hw, hjk⟩ =>
              ⟨w, hw, hjk, ?_⟩⟩⟩
        · simp only [W, hV hxM, hv]
        · simp only [W, hV hxM, (hv0 _ i).1 hi, map_zero]
        · have h1 : 𝓝[{y ∈ M | W y (j ⟨_, hx hxM⟩) ≠ 0}] x = ⊥ := by
            rw [← notMem_closure_iff_nhdsWithin_eq_bot, (hfin _).isClosed.closure_eq]
            exact fun h => h.2 (by simp only [W, hV hxM, (hv0 _ _).1 le_rfl, map_zero])
          rw [h1]
          exact tendsto_bot
      continuousOn := fun i => (hfin i).continuousOn _ }
  refine ⟨⟨q, (total q).indicator fun x => x.2.1 (Fin.last n), V, Set.support_indicator_subset,
    fun x hx => (mem_total_iff hq).2 (by_contra fun h => hx (dif_neg h)),
    ⟨r, M, W, hM, fun x hx => hW hx, hT⟩, fun x hx i j _ _ => hf hx,
    fun x hx j h => (hf hx).trans_lt h, fun x hx j h => h.trans_eq (hf hx).symm⟩, hq,
    fun x hx => hf hx, ?_⟩
  rintro ⟨⟨⟨y, t⟩, s⟩, hp⟩ rfl c' hc' h0
  change ∃ (j : ℕ) (u : Fin j → Coord (n + 1)), _ ∧ (∀ i : Fin j, V _ i = _) ∧ ∀ i, _ ↔ V _ i = 0
  rw [show V (y, t, ExtSimplex.vertex 0) = v ⟨_, hp⟩ from dif_pos hp]
  have h1 := (fderiv_time_eq_zero_iff (hc _) _).2 ((fderiv_time_eq_zero_iff hc' _).1 h0)
  exact ⟨_, _, (criticalData_congr σ _ (hc _) hc' h1 (isKernelDetermined_labelsFrame _)).1
    ((hj _).resolve_left fun h => h.1 h1).2.1, hv _, hv0 _⟩

end Family

variable {m : HigherCat.SegalGamma} {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (σ : ((fieldBord (labelType (n + 1))).obj (m, K)).obj L)

/-- **The filtration by the index.** A family `σ` of bordisms with frames and labels lies in the
step `k` of the filtration of the proofs exactly if each of its members, with the last time as
function, lies in the stage `k - 1` of the official index filtration, with vectors by which the
labels frame the critical points. -/
theorem mem_filtration_iff (k : ℕ) : (filtration n k).Mem σ ↔ ∀ s,
    ∃ p : (((stage (n + 1) n (k - 1)).obj m).obj K).obj (op (.mk 0)), IsTypicalMember σ s p := by
  refine ⟨fun h s => exists_isTypicalMember h s, fun h p c hc h0 => ?_⟩
  obtain ⟨c', hc', hs, hs'⟩ := exists_smoothChart p
  have h1 := (fderiv_time_eq_zero_iff hc' _).2 ((fderiv_time_eq_zero_iff hc _).1 h0)
  obtain ⟨t, ht⟩ := h p.1.2
  exact (criticalData_congr σ p hc' hc h1 (isOpenCondition_isInFiltration k).isKernelDetermined).1
    (ht.isInFiltration hc' hs hs' h1)

/-- **Bordisms with a framed function.** A family `σ` of bordisms with frames and labels lies in the
class `framedSub` of the proofs exactly if every critical point of the last time on a member has an
official frame, `FramedFunction.IsFramedPoint`, with which the labels agree. -/
theorem mem_framedSub_iff :
    (framedSub n).Mem σ ↔ ∀ (p : (StructuredFamily.family σ).total)
      (c : Coord (n + 1) → Canon.Bordism.Ambient (n + 1)),
      IsFrameChart (fibre (StructuredFamily.family σ).total p.1.2) p.1.1 (value σ p).1 c →
      (∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ (fun ξ => (c ξ).2 (Fin.last n)) ξ) →
      fderiv ℝ (fun ξ => (c ξ).2 (Fin.last n)) 0 = 0 →
        ∃ (j : ℕ) (v : Fin j → Coord (n + 1)), FramedFunction.IsFramedPoint 𝓘(ℝ, Coord (n + 1))
            (fun ξ => (c ξ).2 (Fin.last n)) 0 v ∧
          LabelsAgree (criticalData c (value σ p).2) v := by
  have h {p : (StructuredFamily.family σ).total} {c : Coord (n + 1) → Canon.Bordism.Ambient (n + 1)}
      (hs : ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ (fun ξ => (c ξ).2 (Fin.last n)) ξ)
      (h0 : fderiv ℝ (fun ξ => (c ξ).2 (Fin.last n)) 0 = 0) :=
    (CriticalData.isInFiltration_succ (criticalData c (value σ p).2)).trans
      (isDataOf_criticalData hs h0).isFramedPoint_iff
  refine ⟨fun h' p c hc hs h0 => (h hs h0).1 (h' p c hc h0), fun h' p c hc h0 => ?_⟩
  obtain ⟨c', hc', hs, -⟩ := exists_smoothChart p
  have h1 := (fderiv_time_eq_zero_iff hc' _).2 ((fderiv_time_eq_zero_iff hc _).1 h0)
  exact (criticalData_congr σ p hc' hc h1 (isOpenCondition_isInFiltration _).isKernelDetermined).1
    ((h hs h1).2 (h' p c' hc' hs h1))

end Published2.Links.CobordismGeneral
