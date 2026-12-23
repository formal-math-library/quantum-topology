/-
The domain between the two new circles of a one-handle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Carrier
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TranslateCrossing
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TranslateRegions
import Canon.Lemmas.Topology.CircleDegree

/-!
# The domain between the new circles of a one-handle

Let a carrier leave out two points and let the piece be connected.  The piece with two punctured
neighbourhoods of the points, its ends, is a connected open set.  A circle `a` of the piece off
which no component stays in the piece separates it with one end on each side, if loops off a
system containing `a` have degree zero for maps to the circle that have degree zero on the system:
a loop through both ends would wind once along a step round the first end.  For two such circles
the difference of the indicators of the sides at the second end is a function with values `-1`,
`0`, `1` that vanishes off the piece and jumps by one across each circle.

## Main results

* `FloerTheory.AbsoluteGrading.exists_loop_degree`: the degree along the loop of a path.
* `FloerTheory.AbsoluteGrading.IsCarrier.exists_side`: the side of a circle at the second end.
* `FloerTheory.AbsoluteGrading.IsCarrier.exists_pieceFunction`: the function.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer FloerAnalysis
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- **The loop of a closed path**, along which the degree of a map to the circle is read from any
lift along the path. -/
theorem exists_loop_degree {X : Type*} [TopologicalSpace X] {x : X} (l : Path x x) :
    ∃ γ : C(Circle, X), range γ ⊆ range l ∧ ∀ (u : C(X, Circle)) (H : C(unitInterval, ℝ)),
      (∀ t, Circle.exp (H t) = u (l t)) →
        (Circle.degree (u.comp γ) : ℝ) * (2 * π) = H 1 - H 0 := by
  set F : ℝ → X := fun θ => l.extend (Int.fract (θ / (2 * π)))
  have hF : Continuous F :=
    (ContinuousOn.comp_fract'' l.continuous_extend.continuousOn
      (by rw [l.extend_zero, l.extend_one])).comp (continuous_id.div_const _)
  have hper : Periodic F (2 * π) := fun θ => by
    simp only [F, add_div, div_self Real.two_pi_pos.ne', Int.fract_add_one]
  have hγ : Continuous (Manifold.circleDescent F) :=
    (IsOpenQuotientMap.isQuotientMap ⟨Circle.exp_surjective, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩).continuous_iff.2
      (hF.congr fun θ => (Manifold.circleDescent_exp hper θ).symm)
  refine ⟨⟨_, hγ⟩, ?_, fun u H hH => ?_⟩
  · rintro _ ⟨w, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    refine ⟨⟨Int.fract (θ / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    rw [ContinuousMap.coe_mk, Manifold.circleDescent_exp hper]
    exact (l.extend_apply _).symm
  obtain ⟨L, hL⟩ := Circle.exists_lift (u.comp ⟨_, hγ⟩)
  have key : ∀ t : unitInterval, Circle.exp (L (2 * π * t)) = u (l t) := fun t => by
    rw [hL]
    show u (Manifold.circleDescent F (Circle.exp (2 * π * t))) = u (l t)
    rw [Manifold.circleDescent_exp hper]
    simp only [F, mul_comm (2 * π) (t : ℝ), mul_div_cancel_right₀ _
      Real.two_pi_pos.ne']
    rcases t.2.2.lt_or_eq with h | h
    · rw [Int.fract_eq_self.2 ⟨t.2.1, h⟩, l.extend_apply t.2]
    · obtain rfl : t = 1 := Subtype.ext h
      simp
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun t : unitInterval => L (2 * π * t))
    (G := H) (by fun_prop) H.continuous fun t => (key t).trans (hH t).symm
  have h2 := Circle.lift_add_two_pi L.continuous hL 0
  have e0 := hm 0
  have e1 := hm 1
  simp only [Icc.coe_zero, Icc.coe_one, mul_zero, mul_one, zero_add] at e0 e1 h2
  linarith

namespace IsCarrier

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] {f : OpenPartialHomeomorph S S'} {p q : S} {K : Set S'}
  (hf : IsCarrier f {p, q} K)
include hf

/-- The points outside the piece are carried ones. -/
theorem exists_apply_eq {y : S'} (hy : y ∉ K) : ∃ x ∉ ({p, q} : Set S), f x = y := by
  have hy' : y ∈ f.target := hf.target_eq ▸ hy
  have h := f.map_target hy'
  rw [hf.source_eq] at h
  exact ⟨_, h, f.right_inv hy'⟩

variable [CompactSpace S] [T2Space S']

/-- The piece with carried punctured neighbourhoods of the points is open. -/
theorem isOpen_union_image {U : Set S} (hU : IsOpen U) (hpU : {p, q} ⊆ U) :
    IsOpen (K ∪ f '' (U \ {p, q})) := by
  have e : (K ∪ f '' (U \ {p, q}))ᶜ = f '' Uᶜ := by
    ext y
    refine ⟨fun hy => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hf.exists_apply_eq fun h => hy (Or.inl h)
      exact ⟨x, fun hxU => hy (Or.inr ⟨x, ⟨hxU, hx⟩, rfl⟩), rfl⟩
    · rintro ⟨x, hx, rfl⟩ (h | ⟨x', hx', e⟩)
      · exact hf.apply_notMem (fun h' => hx (hpU h')) h
      · exact hx (hf.injOn hx'.2 (fun h' => hx (hpU h')) e ▸ hx'.1)
  rw [← isClosed_compl_iff, e]
  exact (hU.isClosed_compl.isCompact.image_of_continuousOn (f.continuousOn.mono
    fun x hx => hf.source_eq ▸ fun h' => hx (hpU h'))).isClosed

variable [T2Space S] [CompactSpace S']

omit [CompactSpace S] [T2Space S'] in
/-- Carried punctured neighbourhoods of a point left out come up to the piece. -/
theorem nonempty_inter_closure_image {U : Set S} (hU : IsOpen U) {r : S}
    (hr : r ∈ ({p, q} : Set S)) (hrU : r ∈ U) :
    (K ∩ closure (f '' (U \ {p, q}))).Nonempty := by
  by_contra hne
  set T := closure (f '' (U \ {p, q}))
  have hT : T ⊆ f.target := fun y hy => hf.target_eq ▸ fun h => hne ⟨y, h, hy⟩
  have hc : IsClosed (f.symm '' T) :=
    (isClosed_closure.isCompact.image_of_continuousOn (f.continuousOn_symm.mono hT)).isClosed
  have hsub : U \ {p, q} ⊆ f.symm '' T := fun x hx =>
    ⟨f x, subset_closure (mem_image_of_mem f hx), f.left_inv (hf.source_eq ▸ hx.2)⟩
  have hmem : r ∈ f.symm '' T := by
    refine hc.closure_subset_iff.2 hsub (mem_closure_iff_nhds.2 fun M hM => ?_)
    have hinf : (M ∩ U).Infinite := by
      have : (𝓝[≠] r).NeBot := neBot_iff.2 fun h => by
        have h' := (chartAt ℂ r).isOpen_image_of_subset_source
          ((isOpen_singleton_iff_punctured_nhds r).2 h)
          (singleton_subset_iff.2 (mem_chart_source _ _))
        rw [image_singleton] at h'
        exact not_isOpen_singleton _ h'
      exact infinite_of_mem_nhds r (inter_mem hM (hU.mem_nhds hrU))
    obtain ⟨x, ⟨hxM, hxU⟩, hxP⟩ := (hinf.sdiff ((finite_singleton q).insert p)).nonempty
    exact ⟨x, hxM, hxU, hxP⟩
  obtain ⟨y, hy, e⟩ := hmem
  have h := f.map_target (hT hy)
  rw [e, hf.source_eq] at h
  exact h hr

variable {Bp Bq : Set S} (hBp : IsOpen Bp) (hBq : IsOpen Bq) (hBpc : IsPreconnected Bp)
  (hBqc : IsPreconnected Bq) (hp : p ∈ Bp) (hq : q ∈ Bq)

omit [CompactSpace S] [T2Space S'] in
include hBp hBq hBpc hBqc hp hq in
/-- The piece with its two ends is connected when the piece is. -/
theorem isPreconnected_union_image (hK : IsPreconnected K) :
    IsPreconnected (K ∪ f '' ((Bp ∪ Bq) \ {p, q})) := by
  have key : ∀ {B : Set S} {r}, IsOpen B → IsPreconnected B → r ∈ ({p, q} : Set S) → r ∈ B →
      IsPreconnected (K ∪ f '' (B \ {p, q})) ∧ K.Nonempty := by
    intro B r hB hBc hr hrB
    obtain ⟨y, hyK, hy⟩ := hf.nonempty_inter_closure_image hB hr hrB
    have h1 : IsPreconnected (insert y (f '' (B \ {p, q}))) :=
      (hf.isPreconnected_image hB hBc).subset_closure (subset_insert _ _)
        (insert_subset hy subset_closure)
    refine ⟨?_, y, hyK⟩
    have h2 := hK.union y hyK (mem_insert _ _) h1
    rwa [union_insert, insert_eq_of_mem (mem_union_left _ hyK)] at h2
  obtain ⟨h1, y, hy⟩ := key hBp hBpc (mem_insert _ _) hp
  have h2 := h1.union y (Or.inl hy) (Or.inl hy)
    (key hBq hBqc (mem_insert_of_mem _ rfl) hq).1
  rwa [union_union_union_comm, union_self, ← image_union, ← union_sdiff_distrib] at h2

variable (hd : Disjoint (closure Bp) (closure Bq)) {d : ℕ} {g : Fin d → Circle → S}
  (hg : ∀ i, Continuous (g i)) (hgB : Disjoint (Manifold3.circleSet g) (closure (Bp ∪ Bq)))
  {a : Circle → S'} (ha : Continuous a) (haK : range a ⊆ K)

omit [CompactSpace S'] in
include hBp hBq hp hq hd hg hgB ha haK in
/-- **The ends are not joined off the circle.** -/
theorem not_subset_of_meets_ends (hconn : IsPreconnected (Manifold3.circleSet g)ᶜ)
    (hdeg : ∀ u : C(S', Circle), Circle.degree (u.comp ⟨a, ha⟩) = 0 →
      (∀ i (h : Continuous (f ∘ g i)), Circle.degree (u.comp ⟨f ∘ g i, h⟩) = 0) →
      ∀ γ : C(Circle, S'), Disjoint (range γ) (f '' Manifold3.circleSet g ∪ range a) →
        Circle.degree (u.comp γ) = 0)
    {C : Set S'} (hC : IsPreconnected C) (hCo : IsOpen C)
    (hCV : C ⊆ (K ∪ f '' ((Bp ∪ Bq) \ {p, q})) \ range a) {p₀ q₀ : S}
    (hp₀ : p₀ ∈ Bp \ {p, q}) (hq₀ : q₀ ∈ Bq \ {p, q}) (hpC : f p₀ ∈ C) : f q₀ ∉ C := by
  classical
  intro hqC
  obtain ⟨G, hG0, hG1, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    isClosed_closure hd
  set U := Bp ∪ Bq
  have hU : IsOpen U := hBp.union hBq
  have hpU : {p, q} ⊆ U := insert_subset (Or.inl hp) (singleton_subset_iff.2 (Or.inr hq))
  set N := K ∪ f '' (U \ {p, q})
  have hN : IsOpen N := hf.isOpen_union_image hU hpU
  set φ : S' → Circle := fun y => if y ∈ K then 1 else Circle.exp (2 * π * G (f.symm y))
  have hφN : ∀ y ∈ N, φ y = 1 := by
    intro y hy
    by_cases hyK : y ∈ K
    · exact if_pos hyK
    obtain ⟨x, ⟨hxU, hxP⟩, rfl⟩ := hy.resolve_left hyK
    simp only [φ, if_neg hyK, f.left_inv (show x ∈ f.source by rw [hf.source_eq]; exact hxP)]
    rcases hxU with h | h
    · simp [hG0 (subset_closure h)]
    · simp [hG1 (subset_closure h)]
  have hφf : ∀ x ∉ ({p, q} : Set S), φ (f x) = Circle.exp (2 * π * G x) := fun x hx => by
    simp only [φ, if_neg (hf.apply_notMem hx),
      f.left_inv (show x ∈ f.source by rw [hf.source_eq]; exact hx)]
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun y => by
    by_cases hyK : y ∈ K
    · exact continuousAt_const.congr ((hN.eventually_mem (Or.inl hyK)).mono
        fun y' hy' => (hφN y' hy').symm)
    · have hy' : y ∈ f.target := hf.target_eq ▸ hyK
      refine (Circle.exp.continuous.continuousAt.comp ((G.continuous.continuousAt.comp
        (f.continuousAt_symm hy')).const_mul (2 * π))).congr ?_
      filter_upwards [f.open_target.mem_nhds hy'] with y' hy''
      exact (if_neg (by rw [hf.target_eq] at hy''; exact hy'')).symm
  set u : C(S', Circle) := ⟨φ, hφc⟩
  have hgs : ∀ i w, g i w ∉ ({p, q} : Set S) := fun i w hw =>
    disjoint_left.1 hgB (mem_iUnion.2 ⟨i, w, rfl⟩) (subset_closure (hpU hw))
  have hua : Circle.degree (u.comp ⟨a, ha⟩) = 0 := by
    rw [show u.comp ⟨a, ha⟩ = ContinuousMap.const _ 1 from
      ContinuousMap.ext fun w => if_pos (haK (mem_range_self w)), Circle.degree_const]
  have hug : ∀ i (h : Continuous (f ∘ g i)), Circle.degree (u.comp ⟨f ∘ g i, h⟩) = 0 := by
    intro i h
    obtain ⟨L, hL⟩ : ∃ L : C(Circle, ℝ), ∀ w, φ (f (g i w)) = Circle.exp (L w) :=
      ⟨⟨fun w => 2 * π * G (g i w), by fun_prop (disch := exact hg i)⟩,
        fun w => hφf _ (hgs i w)⟩
    refine Circle.degree_eq_of_lift (F := fun θ => L (Circle.exp θ)) (by fun_prop)
      (fun θ => (hL _).symm) (t := 0) ?_
    simp [Circle.exp_two_pi]
  -- a path off the circle in the piece and a path back outside
  have : LocallyPathConnectedSpace S' := ChartedSpace.locallyPathConnectedSpace ℂ S'
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hW : IsOpen (Manifold3.circleSet g)ᶜ :=
    (isClosed_iUnion_of_finite fun i => (isCompact_range (hg i)).isClosed).isOpen_compl
  have hout : ∀ {B : Set S} {x}, x ∈ B \ {p, q} → B ⊆ U →
      x ∈ (Manifold3.circleSet g)ᶜ \ {p, q} := fun hx hB =>
    ⟨fun h => disjoint_left.1 hgB h (subset_closure (hB hx.1)), hx.2⟩
  have hW' : IsPreconnected ((Manifold3.circleSet g)ᶜ \ {p, q}) := by
    have h1 := RiemannSurface.Trap.isPreconnected_sdiff_singleton hW hconn p
    have h2 := RiemannSurface.Trap.isPreconnected_sdiff_singleton
      (hW.sdiff isClosed_singleton) h1 q
    rwa [sdiff_sdiff, singleton_union] at h2
  have hWo := hW.sdiff ((finite_singleton q).insert p).isClosed
  obtain ⟨γ₁, hγ₁⟩ := ((hCo.isConnected_iff_isPathConnected).1
    ⟨⟨_, hpC⟩, hC⟩).joinedIn _ hpC _ hqC
  obtain ⟨γ₂, hγ₂⟩ := ((hWo.isConnected_iff_isPathConnected).1
    ⟨⟨_, hout hq₀ subset_union_right⟩, hW'⟩).joinedIn _ (hout hq₀ subset_union_right) _
      (hout hp₀ subset_union_left)
  have hγ₂' : ContinuousOn f (range γ₂) :=
    f.continuousOn.mono (range_subset_iff.2 fun t => hf.source_eq ▸ (hγ₂ t).2)
  obtain ⟨γ, hγr, hγd⟩ := exists_loop_degree (γ₁.trans (γ₂.map' hγ₂'))
  have havoid : Disjoint (range γ) (f '' Manifold3.circleSet g ∪ range a) := by
    refine Disjoint.mono_left hγr ?_
    rw [Path.trans_range, disjoint_union_left]
    refine ⟨disjoint_left.2 ?_, disjoint_left.2 ?_⟩
    · rintro _ ⟨t, rfl⟩ (⟨x, hx, e⟩ | h)
      · rcases (hCV (hγ₁ t)).1 with h | ⟨x', hx', e'⟩
        · exact hf.apply_notMem (fun h' => disjoint_left.1 hgB hx (subset_closure (hpU h')))
            (e ▸ h)
        · rw [← e] at e'
          exact disjoint_left.1 hgB hx (subset_closure
            (hf.injOn hx'.2 (fun h' => disjoint_left.1 hgB hx (subset_closure (hpU h'))) e' ▸
              hx'.1))
      · exact (hCV (hγ₁ t)).2 h
    · rintro _ ⟨t, rfl⟩ (⟨x, hx, e⟩ | h)
      · exact (hγ₂ t).1 (hf.injOn (fun h' => disjoint_left.1 hgB hx (subset_closure (hpU h')))
          (hγ₂ t).2 e ▸ hx)
      · exact hf.apply_notMem (hγ₂ t).2 (haK h)
  set c : ℝ := 2 * π
  let H : Path c 0 := (Path.refl c).trans ((γ₂.map (f := fun x => 2 * π * G x) (by fun_prop)).cast
    (by simp [c, hG1 (subset_closure hq₀.1)]) (by simp [hG0 (subset_closure hp₀.1)]))
  have hH : ∀ t, Circle.exp (H t) = u ((γ₁.trans (γ₂.map' hγ₂')) t) := by
    intro t
    simp only [H, Path.trans_apply]
    split_ifs with ht
    · show Circle.exp c = φ (γ₁ _)
      rw [hφN _ (hCV (hγ₁ _)).1]
      exact Circle.exp_two_pi
    · exact (hφf _ (hγ₂ _).2).symm
  have h := hγd u ⟨H, H.continuous⟩ hH
  rw [hdeg u hua hug γ havoid] at h
  have h' : H 1 - H 0 = 0 := by simpa using h.symm
  rw [H.source, H.target] at h'
  simp [c] at h'

include hBp hBq hBpc hBqc hp hq hd hg hgB ha haK in
/-- **The side at the second end.**  The circle separates the piece with its ends, with one end
on each side, and the sides lie on the two sides of every band about it. -/
theorem exists_side (hK : IsPreconnected K) (hconn : IsPreconnected (Manifold3.circleSet g)ᶜ)
    (hdeg : ∀ u : C(S', Circle), Circle.degree (u.comp ⟨a, ha⟩) = 0 →
      (∀ i (h : Continuous (f ∘ g i)), Circle.degree (u.comp ⟨f ∘ g i, h⟩) = 0) →
      ∀ γ : C(Circle, S'), Disjoint (range γ) (f '' Manifold3.circleSet g ∪ range a) →
        Circle.degree (u.comp γ) = 0)
    (hcomp : ∀ x ∈ K \ range a, ¬ connectedComponentIn (range a)ᶜ x ⊆ K) :
    ∃ A, A ⊆ (K ∪ f '' ((Bp ∪ Bq) \ {p, q})) \ range a ∧
      f '' (Bq \ {p, q}) ⊆ A ∧ Disjoint (f '' (Bp \ {p, q})) A ∧
      (∀ x ∈ (K ∪ f '' ((Bp ∪ Bq) \ {p, q})) \ range a, ∀ᶠ y in 𝓝 x, y ∈ A ↔ x ∈ A) ∧
      ∀ G : ℝ × ℝ → S', IsBand G → (range fun s => G (s, 0)) = range a →
        G '' {z | |z.2| < 1} ⊆ K ∪ f '' ((Bp ∪ Bq) \ {p, q}) →
        ∃ σ : ℝ, σ ≠ 0 ∧ ∀ z : ℝ × ℝ, |z.2| < 1 → (G z ∈ A ↔ 0 < σ * z.2) := by
  classical
  set U := Bp ∪ Bq
  have hU : IsOpen U := hBp.union hBq
  have hpU : {p, q} ⊆ U := insert_subset (Or.inl hp) (singleton_subset_iff.2 (Or.inr hq))
  set N := K ∪ f '' (U \ {p, q})
  have hN : IsOpen N := hf.isOpen_union_image hU hpU
  set V := N \ range a
  have hV : IsOpen V := hN.sdiff (isCompact_range ha).isClosed
  have : LocallyConnectedSpace S' := ChartedSpace.locallyConnectedSpace ℂ S'
  set C := fun x => connectedComponentIn V x
  have hmem : ∀ {x y}, C x = C y → x ∈ V → x ∈ C y := fun {x y} e hx => by
    rw [← e]
    exact mem_connectedComponentIn hx
  have hCeq : ∀ {x y}, y ∈ closure (C x) → y ∈ V → C y = C x := fun {x y} hy hyV => by
    obtain ⟨z, hzy, hzx⟩ := mem_closure_iff.1 hy _ hV.connectedComponentIn
      (mem_connectedComponentIn hyV)
    exact (connectedComponentIn_eq hzy).trans (connectedComponentIn_eq hzx).symm
  have hend : ∀ {B : Set S}, B ⊆ U → f '' (B \ {p, q}) ⊆ V := by
    rintro B hB _ ⟨x, hx, rfl⟩
    exact ⟨Or.inr ⟨x, ⟨hB hx.1, hx.2⟩, rfl⟩, fun h => hf.apply_notMem hx.2 (haK h)⟩
  obtain ⟨_, _, ⟨_, ⟨p₀, hp₀, rfl⟩⟩⟩ : ∃ y ∈ K, (f '' (Bp \ {p, q})).Nonempty := by
    obtain ⟨y, hy, hy'⟩ := hf.nonempty_inter_closure_image hBp (mem_insert _ _) hp
    exact ⟨y, hy, closure_nonempty_iff.1 ⟨y, hy'⟩⟩
  obtain ⟨_, _, ⟨_, ⟨q₀, hq₀, rfl⟩⟩⟩ : ∃ y ∈ K, (f '' (Bq \ {p, q})).Nonempty := by
    obtain ⟨y, hy, hy'⟩ := hf.nonempty_inter_closure_image hBq (mem_insert_of_mem _ rfl) hq
    exact ⟨y, hy, closure_nonempty_iff.1 ⟨y, hy'⟩⟩
  have hEp : f '' (Bp \ {p, q}) ⊆ C (f p₀) := (hf.isPreconnected_image hBp hBpc)
    |>.subset_connectedComponentIn ⟨_, hp₀, rfl⟩ (hend subset_union_left)
  have hEq : f '' (Bq \ {p, q}) ⊆ C (f q₀) := (hf.isPreconnected_image hBq hBqc)
    |>.subset_connectedComponentIn ⟨_, hq₀, rfl⟩ (hend subset_union_right)
  -- every point is joined to an end off the circle
  have hcover : ∀ x ∈ V, x ∈ C (f p₀) ∨ x ∈ C (f q₀) := by
    intro x hx
    by_cases hCK : C x ⊆ K
    · refine absurd ?_ (hcomp x ⟨hCK (mem_connectedComponentIn hx), hx.2⟩)
      refine (isPreconnected_connectedComponentIn.subset_left_of_subset_union
        hV.connectedComponentIn isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) (fun y hy => ?_)
        ⟨x, mem_connectedComponentIn hx.2, mem_connectedComponentIn hx⟩).trans hCK
      by_cases hyc : y ∈ closure (C x)
      · have hyV : y ∈ V := ⟨Or.inl (closure_minimal hCK hf.isCompact.isClosed hyc),
          connectedComponentIn_subset _ _ hy⟩
        exact Or.inl (hmem (hCeq hyc hyV) hyV)
      · exact Or.inr hyc
    · obtain ⟨y, hy, hyK⟩ := not_subset.1 hCK
      obtain ⟨r, ⟨hrU, hr⟩, rfl⟩ := (connectedComponentIn_subset _ _ hy).1.resolve_left hyK
      rcases hrU with h | h
      · exact Or.inl (hmem ((connectedComponentIn_eq hy).trans
          (connectedComponentIn_eq (hEp ⟨r, ⟨h, hr⟩, rfl⟩)).symm) hx)
      · exact Or.inr (hmem ((connectedComponentIn_eq hy).trans
          (connectedComponentIn_eq (hEq ⟨r, ⟨h, hr⟩, rfl⟩)).symm) hx)
  have hne : f q₀ ∉ C (f p₀) :=
    hf.not_subset_of_meets_ends hBp hBq hp hq hd hg hgB ha haK hconn hdeg
      isPreconnected_connectedComponentIn hV.connectedComponentIn (connectedComponentIn_subset _ _)
      hp₀ hq₀ (mem_connectedComponentIn (hend subset_union_left ⟨_, hp₀, rfl⟩))
  have hdis : Disjoint (C (f p₀)) (C (f q₀)) := disjoint_left.2 fun y h h' => hne <| by
    rw [show C (f p₀) = C (f q₀) from
      (connectedComponentIn_eq h).trans (connectedComponentIn_eq h').symm]
    exact mem_connectedComponentIn (hend subset_union_right ⟨_, hq₀, rfl⟩)
  refine ⟨C (f q₀), connectedComponentIn_subset _ _, hEq, hdis.mono_left hEp,
    fun x hx => ?_, fun G hG hcore hGN => ?_⟩
  · filter_upwards [hV.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx)] with y hy
    have e : C y = C x := (connectedComponentIn_eq hy).symm
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact hmem ((connectedComponentIn_eq h).trans e).symm hx
    · exact hmem ((connectedComponentIn_eq h).trans e.symm).symm
        (connectedComponentIn_subset _ _ hy)
  set up : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.2 < 1}
  set dn : Set (ℝ × ℝ) := {z | -1 < z.2 ∧ z.2 < 0}
  have hlin := (LinearMap.snd ℝ ℝ ℝ).isLinear
  have hup : IsPreconnected (G '' up) := ((convex_halfSpace_gt hlin 0).inter
    (convex_halfSpace_lt hlin 1)).isPreconnected.image _ hG.contMDiff.continuous.continuousOn
  have hdn : IsPreconnected (G '' dn) := ((convex_halfSpace_gt hlin (-1)).inter
    (convex_halfSpace_lt hlin 0)).isPreconnected.image _ hG.contMDiff.continuous.continuousOn
  have hoff : ∀ z : ℝ × ℝ, |z.2| < 1 → z.2 ≠ 0 → G z ∈ V := fun z hz h0 =>
    ⟨hGN ⟨z, hz, rfl⟩, fun h => by
      obtain ⟨s, hs⟩ := hcore.symm.subset h
      exact h0 (hG.injective (s, 0) z (by simp) hz hs).1.symm⟩
  have hupV : G '' up ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact hoff z (abs_lt.2 ⟨by linarith [hz.1], hz.2⟩) hz.1.ne'
  have hdnV : G '' dn ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact hoff z (abs_lt.2 ⟨hz.1, by linarith [hz.2]⟩) hz.2.ne
  have hpick : ∀ {W : Set S'}, IsPreconnected W → W.Nonempty → W ⊆ V →
      W ⊆ C (f q₀) ∨ W ⊆ C (f p₀) := fun {W} hW ⟨w, hw⟩ hWV => (hcover w (hWV hw)).symm.imp
    (fun h => (hW.subset_connectedComponentIn hw hWV).trans (connectedComponentIn_eq h).symm.le)
    fun h => (hW.subset_connectedComponentIn hw hWV).trans (connectedComponentIn_eq h).symm.le
  -- a component that touches neither side would be a whole component of the piece with its ends
  have hmiss : ∀ x, x ∈ V → ¬ (Disjoint (G '' up) (C x) ∧ Disjoint (G '' dn) (C x)) := by
    rintro x hx ⟨h₁, h₂⟩
    have hfar : ∀ y ∈ closure (C x), y ∉ range a := by
      intro y hy hya
      obtain ⟨s, rfl⟩ := hcore.symm.subset hya
      obtain ⟨w, ⟨z, hz, rfl⟩, hw⟩ := mem_closure_iff.1 hy _
        (isOpen_image_band hG isOpen_strip fun z hz => hz) ⟨(s, 0), by simp, rfl⟩
      rcases lt_trichotomy z.2 0 with h | h | h
      · exact disjoint_left.1 h₂ ⟨z, ⟨(abs_lt.1 hz).1, h⟩, rfl⟩ hw
      · exact (connectedComponentIn_subset _ _ hw).2 (hcore.subset ⟨z.1, by rw [← h]⟩)
      · exact disjoint_left.1 h₁ ⟨z, ⟨h, (abs_lt.1 hz).2⟩, rfl⟩ hw
    have hsub : N ⊆ C x := by
      refine (hf.isPreconnected_union_image hBp hBq hBpc hBqc hp hq hK).subset_left_of_subset_union
        hV.connectedComponentIn isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) (fun y hy => ?_)
        ⟨x, hx.1, mem_connectedComponentIn hx⟩
      by_cases hyc : y ∈ closure (C x)
      · exact Or.inl (hCeq hyc ⟨hy, hfar y hyc⟩ ▸ mem_connectedComponentIn ⟨hy, hfar y hyc⟩)
      · exact Or.inr hyc
    exact (connectedComponentIn_subset _ _ (hsub (Or.inl (haK (mem_range_self 1))))).2
      (mem_range_self 1)
  have hq' : f q₀ ∈ V := hend subset_union_right ⟨_, hq₀, rfl⟩
  have hp' : f p₀ ∈ V := hend subset_union_left ⟨_, hp₀, rfl⟩
  have hcase : ∀ z : ℝ × ℝ, |z.2| < 1 → z ∈ up ∨ z ∈ dn ∨ z.2 = 0 := fun z hz => by
    rcases lt_trichotomy z.2 0 with h | h | h
    · exact Or.inr (Or.inl ⟨(abs_lt.1 hz).1, h⟩)
    · exact Or.inr (Or.inr h)
    · exact Or.inl ⟨h, (abs_lt.1 hz).2⟩
  have hzero : ∀ z : ℝ × ℝ, z.2 = 0 → G z ∉ C (f q₀) := fun z h hm =>
    (connectedComponentIn_subset _ _ hm).2 (hcore.subset ⟨z.1, by rw [← h]⟩)
  rcases hpick hup ⟨G (0, 1 / 2), _, ⟨by norm_num, by norm_num⟩, rfl⟩ hupV with h₁ | h₁ <;>
    rcases hpick hdn ⟨G (0, -1 / 2), _, ⟨by norm_num, by norm_num⟩, rfl⟩ hdnV with h₂ | h₂
  · exact absurd ⟨(hdis.mono_right h₁).symm, (hdis.mono_right h₂).symm⟩ (hmiss _ hp')
  · refine ⟨1, one_ne_zero, fun z hz => ⟨fun hm => ?_, fun h => ?_⟩⟩
    · rcases hcase z hz with h | h | h
      · simpa using h.1
      · exact absurd hm (disjoint_left.1 hdis (h₂ ⟨z, h, rfl⟩))
      · exact absurd hm (hzero z h)
    · exact h₁ ⟨z, ⟨by simpa using h, (abs_lt.1 hz).2⟩, rfl⟩
  · refine ⟨-1, by norm_num, fun z hz => ⟨fun hm => ?_, fun h => ?_⟩⟩
    · rcases hcase z hz with h | h | h
      · exact absurd hm (disjoint_left.1 hdis (h₁ ⟨z, h, rfl⟩))
      · simpa using h.2
      · exact absurd hm (hzero z h)
    · exact h₂ ⟨z, ⟨(abs_lt.1 hz).1, by simpa using h⟩, rfl⟩
  · exact absurd ⟨hdis.mono_left h₁, hdis.mono_left h₂⟩ (hmiss _ hq')

omit hg hgB ha haK [T2Space S] [CompactSpace S'] in
include hBp hBq hp hq in
/-- **The function between two circles.**  Given their sides, the difference of the indicators
vanishes off the piece, takes only the values `-1`, `0`, `1`, jumps by one across either circle,
and takes both `1` and `-1` at every transverse crossing. -/
theorem exists_pieceFunction {a b : Circle → S'}
    (haK : range a ⊆ K) (hbK : range b ⊆ K) {A B : Set S'}
    (hA : A ⊆ (K ∪ f '' ((Bp ∪ Bq) \ {p, q})) \ range a)
    (hB : B ⊆ (K ∪ f '' ((Bp ∪ Bq) \ {p, q})) \ range b)
    (hAq : f '' (Bq \ {p, q}) ⊆ A) (hBq' : f '' (Bq \ {p, q}) ⊆ B)
    (hAp : Disjoint (f '' (Bp \ {p, q})) A) (hBp' : Disjoint (f '' (Bp \ {p, q})) B)
    (hAl : ∀ x ∈ (K ∪ f '' ((Bp ∪ Bq) \ {p, q})) \ range a, ∀ᶠ y in 𝓝 x, y ∈ A ↔ x ∈ A)
    (hBl : ∀ x ∈ (K ∪ f '' ((Bp ∪ Bq) \ {p, q})) \ range b, ∀ᶠ y in 𝓝 x, y ∈ B ↔ x ∈ B)
    {G H : ℝ × ℝ → S'} (hG : IsBand G) (hH : IsBand H)
    (hGa : (range fun s => G (s, 0)) = range a) (hHb : (range fun s => H (s, 0)) = range b)
    {σ τ : ℝ} (hσ : σ ≠ 0) (hτ : τ ≠ 0)
    (hGA : ∀ z : ℝ × ℝ, |z.2| < 1 → (G z ∈ A ↔ 0 < σ * z.2))
    (hHB : ∀ z : ℝ × ℝ, |z.2| < 1 → (H z ∈ B ↔ 0 < τ * z.2))
    {g h : S' → ℝ} (hg : ∀ z : ℝ × ℝ, |z.2| < 1 → g (G z) = z.2)
    (hh : ∀ z : ℝ × ℝ, |z.2| < 1 → h (H z) = z.2)
    (hhs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h (H '' {z | |z.2| < 1})) :
    ∃ P : S' → ℤ, (∀ x ∉ range a ∪ range b, ∀ᶠ y in 𝓝 x, P y = P x) ∧ (∀ x ∉ K, P x = 0) ∧
      HasUnitJump (range a) (range b) g P ∧ HasUnitJump (range b) (range a) h P ∧
      ∀ s t, G (s, 0) = H (t, 0) →
        signedArea (bandDeriv G (s, 0) (1, 0)) (bandDeriv H (t, 0) (1, 0)) ≠ 0 →
        G (s, 0) ∈ closure ((range a ∪ range b)ᶜ ∩ {y | P y = 1}) ∧
          G (s, 0) ∈ closure ((range a ∪ range b)ᶜ ∩ {y | P y = -1}) := by
  classical
  set U := Bp ∪ Bq
  have hpU : {p, q} ⊆ U := insert_subset (Or.inl hp) (singleton_subset_iff.2 (Or.inr hq))
  set N := K ∪ f '' (U \ {p, q})
  have hN : IsOpen N := hf.isOpen_union_image (hBp.union hBq) hpU
  set P : S' → ℤ := fun x => (if x ∈ A then 1 else 0) - if x ∈ B then 1 else 0
  have hoff : ∀ x ∉ K, P x = 0 := by
    intro x hx
    by_cases hxN : x ∈ N
    · obtain ⟨r, ⟨hrU, hr⟩, rfl⟩ := hxN.resolve_left hx
      rcases hrU with h | h
      · simp [P, disjoint_left.1 hAp ⟨r, ⟨h, hr⟩, rfl⟩, disjoint_left.1 hBp' ⟨r, ⟨h, hr⟩, rfl⟩]
      · simp [P, hAq ⟨r, ⟨h, hr⟩, rfl⟩, hBq' ⟨r, ⟨h, hr⟩, rfl⟩]
    · simp [P, show x ∉ A from fun h => hxN (hA h).1, show x ∉ B from fun h => hxN (hB h).1]
  have hloc : ∀ x ∉ range a ∪ range b, ∀ᶠ y in 𝓝 x, P y = P x := by
    intro x hx
    by_cases hxK : x ∈ K
    · filter_upwards [hAl x ⟨Or.inl hxK, fun h => hx (Or.inl h)⟩,
        hBl x ⟨Or.inl hxK, fun h => hx (Or.inr h)⟩] with y h₁ h₂
      simp only [P, h₁, h₂]
    · filter_upwards [hf.isCompact.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      rw [hoff y hy, hoff x hxK]
  -- the jump across one circle
  have hjump : ∀ {A B : Set S'} {a b : Circle → S'} {G : ℝ × ℝ → S'} {g : S' → ℝ} {σ : ℝ},
      IsBand G → (range fun s => G (s, 0)) = range a → range a ⊆ K → σ ≠ 0 →
      (∀ z : ℝ × ℝ, |z.2| < 1 → (G z ∈ A ↔ 0 < σ * z.2)) →
      (∀ z : ℝ × ℝ, |z.2| < 1 → g (G z) = z.2) →
      (∀ x ∈ N \ range b, ∀ᶠ y in 𝓝 x, y ∈ B ↔ x ∈ B) →
      ∀ x ∈ range a, x ∉ range b → ∀ M ∈ 𝓝 x, ∃ y₁ ∈ M, ∃ y₂ ∈ M, 0 < g y₁ ∧ g y₂ < 0 ∧
        (y₁ ∈ A ↔ 0 < σ) ∧ (y₂ ∈ A ↔ σ < 0) ∧ (y₁ ∈ B ↔ x ∈ B) ∧ (y₂ ∈ B ↔ x ∈ B) := by
    intro A B a b G g σ hG hGa haK hσ hGA hg hBl x hxa hxb M hM
    obtain ⟨s, rfl⟩ := hGa.symm.subset hxa
    have hev : ∀ᶠ z in 𝓝 ((s, 0) : ℝ × ℝ), G z ∈ M ∧ (G z ∈ B ↔ G (s, 0) ∈ B) ∧ |z.2| < 1 :=
      (hG.contMDiff.continuous.continuousAt.eventually (eventually_mem_set.2 hM)).and
        ((hG.contMDiff.continuous.continuousAt.eventually
          (hBl _ ⟨Or.inl (haK hxa), hxb⟩)).and (isOpen_strip.eventually_mem (by simp)))
    have hev' := ((Continuous.prodMk_right s).tendsto (0 : ℝ)).eventually hev
    obtain ⟨r₁, ⟨h₁, h₁', h₁''⟩, hr₁⟩ := ((hev'.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    obtain ⟨r₂, ⟨h₂, h₂', h₂''⟩, hr₂⟩ := ((hev'.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    refine ⟨_, h₁, _, h₂, by rw [hg _ h₁'']; exact hr₁, by rw [hg _ h₂'']; exact hr₂, ?_, ?_,
      h₁', h₂'⟩
    · rw [hGA _ h₁'']
      exact mul_pos_iff_of_pos_right hr₁
    · rw [hGA _ h₂'']
      exact ⟨fun h => (mul_pos_iff.1 h).elim (fun h => absurd h.2 (not_lt.2 (le_of_lt hr₂)))
        And.left, fun h => mul_pos_of_neg_of_neg h hr₂⟩
  refine ⟨P, hloc, hoff, fun x hxa hxb M hM v w hv hw => ?_, fun x hxb hxa M hM v w hv hw => ?_,
    fun s t e hst => ?_⟩
  · obtain ⟨y₁, h₁, y₂, h₂, g₁, g₂, a₁, a₂, b₁, b₂⟩ :=
      hjump hG hGa haK hσ hGA hg hBl x hxa hxb M hM
    rw [← hv y₁ h₁ g₁, ← hw y₂ h₂ g₂]
    simp only [P, a₁, a₂, b₁, b₂]
    rcases hσ.lt_or_gt with h | h <;> by_cases x ∈ B <;> simp [*, h.not_gt]
  · obtain ⟨y₁, h₁, y₂, h₂, g₁, g₂, a₁, a₂, b₁, b₂⟩ :=
      hjump hH hHb hbK hτ hHB hh hAl x hxb hxa M hM
    rw [← hv y₁ h₁ g₁, ← hw y₂ h₂ g₂]
    simp only [P, a₁, a₂, b₁, b₂]
    rcases hτ.lt_or_gt with h | h <;> by_cases x ∈ A <;> simp [*, h.not_gt]
  obtain ⟨E, ε, -, hε, -, -, hEc, -, hE0, hE⟩ :=
    exists_crossing_coordinates hG hH hg hh hhs e.symm hst
  -- the quarters on the positive side of one circle and the negative side of the other
  have hquarter : ∀ c₁ c₂ : ℝ, c₁ ≠ 0 → c₂ ≠ 0 → ∀ v : ℤ, (∀ u ∈ Metric.ball (0 : ℝ × ℝ) ε,
      0 < c₁ * u.1 → 0 < c₂ * u.2 → P (E u) = v) →
      G (s, 0) ∈ closure ((range a ∪ range b)ᶜ ∩ {y | P y = v}) := by
    intro c₁ c₂ hc₁ hc₂ v hv
    have hlim : Tendsto (fun r : ℝ => E (r * c₁, r * c₂)) (𝓝[>] 0) (𝓝 (G (s, 0))) := by
      rw [← hE0]
      refine ((hEc.continuousAt (Metric.ball_mem_nhds 0 hε)).tendsto.comp ?_)
      exact ((by fun_prop : Continuous fun r : ℝ => (r * c₁, r * c₂)).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds
    have hball : ∀ᶠ r : ℝ in 𝓝[>] 0, (r * c₁, r * c₂) ∈ Metric.ball (0 : ℝ × ℝ) ε :=
      (((by fun_prop : Continuous fun r : ℝ => (r * c₁, r * c₂)).tendsto' 0 0
        (by simp)).eventually (Metric.ball_mem_nhds 0 hε)).filter_mono nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hball, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    obtain ⟨hG', hH', e₁, e₂⟩ := hE _ hr
    refine ⟨?_, hv _ hr ?_ ?_⟩
    · rintro (hm | hm)
      · rw [← hGa] at hm
        exact mul_ne_zero hr0.ne' hc₂ (e₂.symm.trans ((height_eq_zero_iff hG hg hG').2 hm))
      · rw [← hHb] at hm
        exact mul_ne_zero hr0.ne' hc₁ (e₁.symm.trans ((height_eq_zero_iff hH hh hH').2 hm))
    · show 0 < c₁ * (r * c₁)
      nlinarith [mul_self_pos.2 hc₁]
    · show 0 < c₂ * (r * c₂)
      nlinarith [mul_self_pos.2 hc₂]
  have hval : ∀ u ∈ Metric.ball (0 : ℝ × ℝ) ε,
      (E u ∈ A ↔ 0 < σ * u.2) ∧ (E u ∈ B ↔ 0 < τ * u.1) := fun u hu => by
    obtain ⟨⟨z, hz, hze⟩, ⟨z', hz', hze'⟩, e₁, e₂⟩ := hE u hu
    rw [← e₁, ← e₂]
    refine ⟨?_, ?_⟩
    · rw [← hze, hg z hz]
      exact hGA z hz
    · rw [← hze', hh z' hz']
      exact hHB z' hz'
  refine ⟨hquarter (-τ) σ (neg_ne_zero.2 hτ) hσ 1 fun u hu h₁ h₂ => ?_,
    hquarter τ (-σ) hτ (neg_ne_zero.2 hσ) (-1) fun u hu h₁ h₂ => ?_⟩
  · rw [neg_mul] at h₁
    simp [P, (hval u hu).1, (hval u hu).2, h₂, not_lt.2 (by linarith : τ * u.1 ≤ 0)]
  · rw [neg_mul] at h₂
    simp [P, (hval u hu).1, (hval u hu).2, h₁, not_lt.2 (by linarith : σ * u.2 ≤ 0)]

end IsCarrier

end FloerTheory.AbsoluteGrading

end
