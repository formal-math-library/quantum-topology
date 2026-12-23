/-
Where the handles of the trace of a framed link meet the ends and the cylinder.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.Handle
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Manifold.SurgeryTrace.Link

/-!
# The handles of the trace of a framed link
-/

open Set Metric Filter Topology
open FloerTheory.NegativeDefinite.TraceSquare (Plane openHandle fullHandle openHandle_subset)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.CobordismDegree

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N} {n : ℕ}
  {S : Fin n → Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Fin n → Plane × Plane → W.carrier}

/-- The exterior of a framed link. -/
def linkExterior (S : Fin n → Manifold.FramedSphere.Embedding M.orientation 1 2) : Set M.carrier :=
  (⋃ a, (S a).toFun '' {p | ‖(p.2 : Plane)‖ < 1})ᶜ

/-- The trace of a framed link as a bordism. -/
abbrev IsLinkBordism (S : Fin n → Manifold.FramedSphere.Embedding M.orientation 1 2)
    (W : BordismB M N) (c : M.carrier × unitInterval → W.carrier)
    (h : Fin n → Plane × Plane → W.carrier) : Prop :=
  Manifold.FramedSphere.IsLinkTraceWith S N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h

namespace IsLinkBordism

/-- A framed circle on pairs of a unit vector and a vector of norm at most one. -/
theorem apply_attach (hS : IsLinkBordism S W c h) (a : Fin n) (u : sphere (0 : Plane) 1)
    (w : closedBall (0 : Plane) 1) : h a (u, w) = c ((S a).toFun (u, w), 1) :=
  hS.2.2.2.2.2.1 a (u, w)

/-- The incoming end is in the cylinder. -/
theorem inEnd_eq (hS : IsLinkBordism S W c h) (x : M.carrier) : W.inEnd x = c (x, 0) :=
  hS.2.2.2.2.2.2.2.2.2.1 x

/-- The handles are disjointly embedded. -/
theorem eq_of_eq (hS : IsLinkBordism S W c h) (a b : Fin n) (p : Plane × Plane)
    (hp : p ∈ fullHandle) (q : Plane × Plane) (hq : q ∈ fullHandle) (e : h a p = h b q) :
    a = b ∧ p = q := by
  have hab : a = b := by
    by_contra hab
    exact (disjoint_left.1 (hS.2.2.2.1 hab) ⟨p, hp, rfl⟩) ⟨q, hq, e.symm⟩
  subst hab
  exact ⟨rfl, hS.2.2.1 a hp hq e⟩

/-- A point of an open handle is not in the cylinder. -/
theorem handle_notMem_range (hS : IsLinkBordism S W c h) (a : Fin n) {q : Plane × Plane}
    (hq : q ∈ openHandle) : h a q ∉ range c := by
  rintro ⟨z, hz⟩
  exact (mem_ball_zero_iff.1 hq.1).ne (hS.2.2.2.2.2.2.1 a z q (openHandle_subset hq) hz)

/-- The open handles are the complement of the cylinder. -/
theorem compl_range (hS : IsLinkBordism S W c h) : (range c)ᶜ = ⋃ a, h a '' openHandle := by
  refine Subset.antisymm (fun w hw => ?_) (iUnion_subset fun a =>
    image_subset_iff.2 fun q hq => hS.handle_notMem_range a hq)
  obtain ⟨a, q, hq, rfl⟩ := mem_iUnion.1 ((hS.2.2.2.2.1.symm ▸ mem_univ w :
    w ∈ range c ∪ ⋃ a, h a '' fullHandle).resolve_left hw)
  refine mem_iUnion.2 ⟨a, q, ⟨mem_ball_zero_iff.2
    (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hq.1) fun h1 => hw ?_), hq.2⟩, rfl⟩
  exact ⟨_, (hS.apply_attach a ⟨q.1, mem_sphere_zero_iff_norm.2 h1⟩ ⟨q.2, hq.2⟩).symm⟩

/-- The framed circles are disjoint. -/
theorem eq_of_toFun_eq (hS : IsLinkBordism S W c h) {a b : Fin n}
    {p q : sphere (0 : Plane) 1 × closedBall (0 : Plane) 1}
    (e : (S a).toFun p = (S b).toFun q) : a = b :=
  (hS.eq_of_eq a b (p.1, p.2) ⟨sphere_subset_closedBall p.1.2, p.2.2⟩ (q.1, q.2)
    ⟨sphere_subset_closedBall q.1.2, q.2.2⟩
    ((hS.apply_attach a p.1 p.2).trans ((congrArg (fun x => c (x, 1)) e).trans
      (hS.apply_attach b q.1 q.2).symm))).1

end IsLinkBordism

/-- Open sets in the closures of disjoint open sets are disjoint. -/
theorem disjoint_of_subset_closure {X : Type*} [TopologicalSpace X] {G G' V V' : Set X}
    (hG : IsOpen G) (hV : IsOpen V) (hV' : IsOpen V') (h : V ⊆ closure G) (h' : V' ⊆ closure G')
    (hd : Disjoint G G') : Disjoint V V' := by
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  rintro ⟨y, hy, hy'⟩
  obtain ⟨x, ⟨-, hx⟩, hxG⟩ := mem_closure_iff.1 (h hy) _ (hV.inter hV') ⟨hy, hy'⟩
  obtain ⟨w, ⟨hw, -⟩, hwG⟩ := mem_closure_iff.1 (h' hx) _ (hG.inter hV') ⟨hxG, hx⟩
  exact disjoint_left.1 hd hw hwG

/-- The parts `int D² × S¹` of the outgoing end are disjoint when the framed circles are. -/
private theorem disjoint_belts {g : Fin n → Plane × sphere (0 : Plane) 1 → N.carrier}
    {i : N.carrier → M.carrier}
    (hgs : ∀ a, ContMDiffOn ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (g a) (ball 0 1 ×ˢ univ))
    (hgb : ∀ a, ∀ q ∈ ball (0 : Plane) 1 ×ˢ (univ : Set (sphere (0 : Plane) 1)),
      Function.Bijective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) (g a) q))
    (hdis : ∀ a b p q, (S a).toFun p = (S b).toFun q → a = b)
    (hpolar : ∀ a, ∀ z ∈ ball (0 : Plane) 1, z ≠ 0 → ∀ v : sphere (0 : Plane) 1,
      i (g a (z, v)) ∈ range (S a).toFun) (a b : Fin n) (hab : a ≠ b) :
    Disjoint (g a '' (ball 0 1 ×ˢ univ)) (g b '' (ball 0 1 ×ˢ univ)) := by
  have hopen : ∀ a, ∀ V : Set (Plane × sphere (0 : Plane) 1), IsOpen V → V ⊆ ball 0 1 ×ˢ univ →
      IsOpen (g a '' V) := fun a V hV hVs => isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨q, hq, rfl⟩
    rw [← Manifold.map_nhds_eq_of_surjective_mfderiv (((hgs a).contMDiffAt
      ((isOpen_ball.prod isOpen_univ).mem_nhds (hVs hq))).of_le (by simp)) (hgb a q (hVs hq)).2
        BoundarylessManifold.isInteriorPoint]
    exact image_mem_map (hV.mem_nhds hq)
  have hpunct : IsOpen ((ball (0 : Plane) 1 \ {0}) ×ˢ (univ : Set (sphere (0 : Plane) 1))) :=
    (isOpen_ball.sdiff isClosed_singleton).prod isOpen_univ
  have hcl : ∀ a, g a '' (ball 0 1 ×ˢ univ) ⊆ closure (g a '' ((ball 0 1 \ {0}) ×ˢ univ)) := by
    rintro a _ ⟨q, hq, rfl⟩
    refine ((hgs a).continuousOn.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds hq)
      ).continuousWithinAt.mem_closure_image ?_
    rw [closure_prod_eq, closure_univ]
    refine ⟨?_, mem_univ _⟩
    have h1 : Dense ({0}ᶜ : Set Plane) := dense_compl_singleton 0
    exact (h1.open_subset_closure_inter isOpen_ball) hq.1
  refine disjoint_of_subset_closure (hopen a _ hpunct (prod_mono sdiff_subset subset_rfl))
    (hopen a _ (isOpen_ball.prod isOpen_univ) subset_rfl)
    (hopen b _ (isOpen_ball.prod isOpen_univ) subset_rfl) (hcl a) (hcl b) ?_
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  obtain ⟨p', hp'⟩ := hpolar a p.1 hp.1.1 hp.1.2 p.2
  obtain ⟨q', hq'⟩ := hpolar b q.1 hq.1.1 hq.1.2 q.2
  exact hab (hdis _ _ _ _ (hp'.trans ((congrArg i e).symm.trans hq'.symm)))

/-- The belt charts before they are compared with the handles. -/
private theorem IsLinkBordism.exists_beltCharts_aux (hS : IsLinkBordism S W c h) :
    ∃ (g : Fin n → Plane × sphere (0 : Plane) 1 → N.carrier) (i : N.carrier → M.carrier)
      (U : Set N.carrier),
      (∀ a, ∀ z ∈ ball (0 : Plane) 1, ∀ v : sphere (0 : Plane) 1,
        ContMDiffAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (g a) (z, v) ∧
        Function.Bijective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) (g a) (z, v))) ∧
      (∀ a, ∀ (u v : sphere (0 : Plane) 1) (w : closedBall (0 : Plane) 1) (θ : ℝ),
        θ ∈ Ioo (0 : ℝ) 1 → (w : Plane) = θ • (v : Plane) →
          g a (θ • (u : Plane), v) ∈ U ∧ i (g a (θ • (u : Plane), v)) = (S a).toFun (u, w)) ∧
      IsOpen U ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ i U ∧
      (∀ y ∈ U, N.orientation.PreservesAt M.orientation i y) ∧
      (∀ y ∉ U, ∃ (a : Fin n) (v : sphere (0 : Plane) 1), y = g a (0, v)) ∧
      (∀ y ∈ U, ∀ a, i y ∉ (S a).core) ∧ (∀ x, (∀ a, x ∉ (S a).core) → ∃ y ∈ U, i y = x) ∧
      (∀ y ∈ U, (∀ a, i y ∉ range (S a).toFun) → W.outEnd y = c (i y, 1)) ∧
      ∀ a, ∀ y ∈ U, ∀ p : sphere (0 : Plane) 1 × closedBall (0 : Plane) 1, (S a).toFun p = i y →
        W.outEnd y = h a (‖(p.2 : Plane)‖ • (p.1 : Plane),
          ‖(p.2 : Plane)‖⁻¹ • (p.2 : Plane)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, i, B, hB, his, -, hio, hir, hout, houtS⟩ := id hS
  choose g hgi hgs hgb hBg hgS using hB
  -- the belts are in disjoint open sets
  have hpolar : ∀ a, ∀ z ∈ ball (0 : Plane) 1, z ≠ 0 → ∀ v : sphere (0 : Plane) 1,
      i (g a (z, v)) ∈ range (S a).toFun := fun a z hz hz0 v => by
    have hθ : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hz1 := (mem_ball_zero_iff.1 hz).le
    refine ⟨_, (hgS a ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hθ.ne'])⟩ v
        ⟨‖z‖ • (v : Plane), mem_closedBall_zero_iff.2 (by
          rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]; exact hz1)⟩ ‖z‖
            ⟨hθ, hz1⟩ rfl).symm.trans ?_⟩
    show i (g a (‖z‖ • ‖z‖⁻¹ • z, v)) = _
    rw [smul_inv_smul₀ hθ.ne']
  have hdisj := disjoint_belts hgs hgb (fun a b p q e => hS.eq_of_toFun_eq e) hpolar
  have hBc : IsClosed (⋃ a, B a) := isClosed_iUnion_of_finite fun a => by
    rw [hBg a]
    exact ((isCompact_singleton.prod isCompact_univ).image_of_continuousOn
      ((hgs a).continuousOn.mono (prod_mono (singleton_subset_iff.2 (mem_ball_self one_pos))
        subset_rfl))).isClosed
  have hmem : ∀ a (u v : sphere (0 : Plane) 1) (w : closedBall (0 : Plane) 1) (θ : ℝ),
      θ ∈ Ioo (0 : ℝ) 1 → (w : Plane) = θ • (v : Plane) →
        g a (θ • (u : Plane), v) ∈ (⋃ a, B a)ᶜ ∧
          i (g a (θ • (u : Plane), v)) = (S a).toFun (u, w) := fun a u v w θ hθ hw => by
    refine ⟨fun hn => ?_, hgS a u v w θ ⟨hθ.1, hθ.2.le⟩ hw⟩
    have hb : θ • (u : Plane) ∈ ball (0 : Plane) 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg hθ.1.le]
      exact hθ.2
    obtain ⟨b, hn⟩ := mem_iUnion.1 hn
    rw [hBg b] at hn
    obtain ⟨⟨x, y⟩, ⟨hx, -⟩, hxy⟩ := hn
    rw [mem_singleton_iff] at hx
    subst hx
    by_cases hab : a = b
    · subst hab
      have h1 : ((0 : Plane), y) = (θ • (u : Plane), v) := hgi a
        (mk_mem_prod (mem_closedBall_self zero_le_one) (mem_univ y))
        (mk_mem_prod (ball_subset_closedBall hb) (mem_univ v)) hxy
      exact ne_zero_of_mem_unit_sphere u
        ((smul_eq_zero.1 (congrArg Prod.fst h1).symm).resolve_left hθ.1.ne')
    · refine disjoint_left.1 (hdisj a b hab)
        (mem_image_of_mem (g a) (mk_mem_prod hb (mem_univ v))) ?_
      rw [← hxy]
      exact mem_image_of_mem (g b) (mk_mem_prod (mem_ball_self one_pos) (mem_univ y))
  refine ⟨g, i, _, fun a z hz v => ⟨(hgs a (z, v) ⟨hz, mem_univ _⟩).contMDiffAt
    ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩), hgb a _ ⟨hz, mem_univ _⟩⟩, hmem,
    hBc.isOpen_compl, his, hio, ?_, ?_, ?_, hout, houtS⟩
  · intro y hy
    obtain ⟨a, hy⟩ := mem_iUnion.1 (not_not.1 hy)
    rw [hBg a] at hy
    obtain ⟨⟨x, v⟩, ⟨hx, -⟩, rfl⟩ := hy
    obtain rfl : x = 0 := hx
    exact ⟨a, v, rfl⟩
  · intro y hy a ha
    exact (hir ▸ mem_image_of_mem i hy : i y ∈ (⋃ a, (S a).core)ᶜ) (mem_iUnion.2 ⟨a, ha⟩)
  · intro x hx
    have hx' : x ∈ (⋃ a, (S a).core)ᶜ := fun hn => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 hn
      exact hx a ha
    rw [← hir] at hx'
    exact hx'

/-- **The belt charts.**  On `int D² × S¹` each handle is the outgoing end, read through a map with
bijective differentials, which is carried by the identification to the framed circle. -/
theorem IsLinkBordism.exists_beltCharts (hS : IsLinkBordism S W c h) :
    ∃ (g : Fin n → Plane × sphere (0 : Plane) 1 → N.carrier) (i : N.carrier → M.carrier)
      (U : Set N.carrier),
      (∀ a, ∀ z ∈ ball (0 : Plane) 1, ∀ v : sphere (0 : Plane) 1,
        W.outEnd (g a (z, v)) = h a (z, v) ∧
        ContMDiffAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (g a) (z, v) ∧
        Function.Bijective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) (g a) (z, v))) ∧
      (∀ a, ∀ (u v : sphere (0 : Plane) 1) (w : closedBall (0 : Plane) 1) (θ : ℝ),
        θ ∈ Ioo (0 : ℝ) 1 → (w : Plane) = θ • (v : Plane) →
          g a (θ • (u : Plane), v) ∈ U ∧ i (g a (θ • (u : Plane), v)) = (S a).toFun (u, w)) ∧
      IsOpen U ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ i U ∧
      (∀ y ∈ U, N.orientation.PreservesAt M.orientation i y) ∧
      (∀ y ∉ U, ∃ (a : Fin n) (v : sphere (0 : Plane) 1), y = g a (0, v)) ∧
      (∀ y ∈ U, ∀ a, i y ∉ (S a).core) ∧ (∀ x, (∀ a, x ∉ (S a).core) → ∃ y ∈ U, i y = x) ∧
      (∀ y ∈ U, (∀ a, i y ∉ range (S a).toFun) → W.outEnd y = c (i y, 1)) ∧
      ∀ a, ∀ y ∈ U, ∀ p : sphere (0 : Plane) 1 × closedBall (0 : Plane) 1, (S a).toFun p = i y →
        W.outEnd y = h a (‖(p.2 : Plane)‖ • (p.1 : Plane),
          ‖(p.2 : Plane)‖⁻¹ • (p.2 : Plane)) := by
  obtain ⟨g, i, U, hg, hmem, hU, his, hio, hUc, hcore, hsurj, hout, houtS⟩ :=
    hS.exists_beltCharts_aux
  have hformula : ∀ a, ∀ z ∈ ball (0 : Plane) 1, z ≠ 0 → ∀ v : sphere (0 : Plane) 1,
      W.outEnd (g a (z, v)) = h a (z, v) := fun a z hz hz0 v => by
    have hθ : ‖z‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz⟩
    let u : sphere (0 : Plane) 1 := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hθ.1.ne'])⟩
    let w : closedBall (0 : Plane) 1 := ⟨‖z‖ • (v : Plane), mem_closedBall_zero_iff.2 (by
      rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]; exact hθ.2.le)⟩
    have hu : ‖z‖ • (u : Plane) = z := by
      show ‖z‖ • ‖z‖⁻¹ • z = z
      rw [smul_inv_smul₀ hθ.1.ne']
    obtain ⟨hnot, hval⟩ := hmem a u v w ‖z‖ hθ rfl
    rw [hu] at hnot hval
    have hwn : ‖(w : Plane)‖ = ‖z‖ := by
      show ‖‖z‖ • (v : Plane)‖ = ‖z‖
      rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]
    refine (houtS a _ hnot (u, w) hval.symm).trans ?_
    rw [hwn, hu, inv_smul_smul₀ hθ.1.ne']
  refine ⟨g, i, U, fun a z hz v => ⟨?_, hg a z hz v⟩, hmem, hU, his, hio, hUc, hcore, hsurj, hout,
    houtS⟩
  -- the formula extends to the middle of the handle
  rcases eq_or_ne z 0 with rfl | hz0
  swap
  · exact hformula a z hz hz0 v
  have h1 : Tendsto (fun x : Plane => W.outEnd (g a (x, v))) (𝓝[≠] 0)
      (𝓝 (W.outEnd (g a (0, v)))) := by
    refine (W.outEnd.continuous.continuousAt.comp ?_).tendsto.mono_left nhdsWithin_le_nhds
    exact (hg a 0 hz v).1.continuousAt.comp (f := fun x : Plane => (x, v))
      (continuous_id.prodMk continuous_const).continuousAt
  have h2 : Tendsto (fun x : Plane => h a (x, v)) (𝓝[ball 0 1] 0) (𝓝 (h a (0, v))) := by
    refine ((hS.2.1 a (0, v) ⟨mem_closedBall_self zero_le_one,
      sphere_subset_closedBall v.2⟩).tendsto).comp (tendsto_nhdsWithin_iff.2
        ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun x hx =>
            ⟨ball_subset_closedBall hx, sphere_subset_closedBall v.2⟩⟩)
  have hne : (𝓝[≠] (0 : Plane)).NeBot := inferInstance
  refine tendsto_nhds_unique (h1.congr' ?_) (h2.mono_left ?_)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 one_pos)]
      with x hx hx'
    exact hformula a x hx' hx v
  · rw [nhdsWithin_eq_nhds.2 (ball_mem_nhds 0 one_pos)]
    exact nhdsWithin_le_nhds

namespace IsLinkBordism

/-- The part `D² × S¹` of the boundary of a handle lies in the outgoing end. -/
theorem handle_mem_range_outEnd (hS : IsLinkBordism S W c h) (a : Fin n) {z v : Plane}
    (hz : z ∈ closedBall (0 : Plane) 1) (hv : v ∈ sphere (0 : Plane) 1) :
    h a (z, v) ∈ range W.outEnd := by
  obtain ⟨g, i, U, hg, -⟩ := hS.exists_beltCharts
  have hcl : z ∈ closure (ball (0 : Plane) 1) := by rwa [closure_ball 0 one_ne_zero]
  have hc : ContinuousWithinAt (fun x => h a (x, v)) (ball (0 : Plane) 1) z :=
    ContinuousWithinAt.comp (f := fun x : Plane => (x, v))
      (hS.2.1 a (z, v) ⟨hz, sphere_subset_closedBall hv⟩)
      (continuous_id.prodMk continuous_const).continuousWithinAt fun x hx =>
        ⟨ball_subset_closedBall hx, sphere_subset_closedBall hv⟩
  refine W.isClosedEmbedding_outCollar_zero.isClosed_range.closure_subset
    (hc.mem_closure hcl fun x hx => ?_)
  exact ⟨g a (x, ⟨v, hv⟩), (hg a x hx ⟨v, hv⟩).1⟩

/-- The points of a handle with both coordinates of norm less than one are interior. -/
theorem isInteriorPoint_handle (hS : IsLinkBordism S W c h) (a : Fin n) {q : Plane × Plane}
    (hq : q ∈ ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1) : (𝓡∂ 4).IsInteriorPoint (h a q) := by
  obtain ⟨g, i, U, hg, -, -, -, -, hU, hcore, -, hout, houtS⟩ := hS.exists_beltCharts
  have hq' : q ∈ openHandle := ⟨hq.1, ball_subset_closedBall hq.2⟩
  refine ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => ?_
  have hqn : ∀ (b : Fin n) (z v : Plane), z ∈ closedBall (0 : Plane) 1 → ‖v‖ = 1 →
      h a q ≠ h b (z, v) := fun b z v hz hv heq => by
    have := (hS.eq_of_eq a b q (openHandle_subset hq') (z, v)
      ⟨hz, mem_closedBall_zero_iff.2 hv.le⟩ heq).2
    exact (mem_ball_zero_iff.1 hq.2).ne (this ▸ hv)
  obtain ⟨x | y, hxy⟩ : h a q ∈ range (Sum.elim W.inEnd W.outEnd) := by
    rw [W.range_sumElim_ends]; exact hb
  · exact hS.handle_notMem_range a hq' ⟨(x, 0), (hS.inEnd_eq x).symm.trans hxy⟩
  · by_cases hy : y ∈ U
    · by_cases hS' : ∃ b, i y ∈ range (S b).toFun
      · obtain ⟨b, ⟨u, w⟩, hp⟩ := hS'
        have hw : (w : Plane) ≠ 0 := fun h0 => hcore y hy b
          ⟨u, (congrArg (fun w => (S b).toFun (u, w)) (Subtype.ext h0.symm)).trans hp⟩
        refine hqn b _ _ ?_ ?_ (hxy.symm.trans (houtS b y hy _ hp))
        · rw [mem_closedBall_zero_iff, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]
          exact mem_closedBall_zero_iff.1 w.2
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
      · exact hS.handle_notMem_range a hq'
          ⟨_, (hout y hy fun b hb => hS' ⟨b, hb⟩).symm.trans hxy⟩
    · obtain ⟨b, v, rfl⟩ := hU y hy
      exact hqn b 0 v (mem_closedBall_self zero_le_one) (norm_eq_of_mem_sphere v)
        (hxy.symm.trans (hg b 0 (mem_ball_self one_pos) v).1)

/-- **The exterior in the outgoing end**, at the top of the cylinder. -/
theorem exists_exteriorMap (hS : IsLinkBordism S W c h) :
    ∃ f : C(↥(linkExterior S), N.carrier), ∀ x, W.outEnd (f x) = c ((x : M.carrier), 1) := by
  obtain ⟨g, i, U, -, -, -, -, -, -, -, hsurj, hout, houtS⟩ := hS.exists_beltCharts
  have key : ∀ x : ↥(linkExterior S), ∃ y, W.outEnd y = c ((x : M.carrier), 1) := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, rfl⟩ := hsurj x fun a ⟨u, hu⟩ => hx (mem_iUnion.2 ⟨a, _, by simp, hu⟩)
    by_cases hS' : ∃ b, i y ∈ range (S b).toFun
    · obtain ⟨b, ⟨u, w⟩, hp⟩ := hS'
      have hw : ‖(w : Plane)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 w.2)
        (not_lt.1 fun hlt => hx (mem_iUnion.2 ⟨b, (u, w), hlt, hp⟩))
      refine ⟨y, (houtS b y hy _ hp).trans ?_⟩
      rw [hw, one_smul, inv_one, one_smul, hS.apply_attach b u w, hp]
    · exact ⟨y, hout y hy fun b hb => hS' ⟨b, hb⟩⟩
  choose f hf using key
  have hc : Continuous fun x : ↥(linkExterior S) => W.outEnd (f x) := by
    simp only [hf]
    exact hS.1.continuous.comp (continuous_subtype_val.prodMk continuous_const)
  exact ⟨⟨f, W.isClosedEmbedding_outCollar_zero.isEmbedding.isInducing.continuous_iff.2 hc⟩, hf⟩

end IsLinkBordism

end FloerTheory.CobordismDegree

end
