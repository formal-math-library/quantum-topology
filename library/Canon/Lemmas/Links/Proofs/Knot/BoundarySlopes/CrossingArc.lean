import Canon.Lemmas.Skein.Homotopy.TraceSimpleLoops
import Canon.Lemmas.Topology.ArcInPath
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Product

/-!
# Simple arcs across a cylinder that covers a surface

Let a cylinder be a component of a double cover of a surface.  The surface contains a simple arc
with a lift that crosses the cylinder from one end to the other, also if the two ends cover one
boundary circle of the surface, which is then a Möbius band.

## Main results

* `exists_arc_of_swap`: the Möbius band.
* `exists_crossing_arc`
* `exists_homotopic_trans`: two paths across a cylinder differ by paths in its ends.
* `exists_arc_of_cylinder`: simple arcs that move as any paths across the cylinder do.
-/

open Set Function Topology unitInterval

noncomputable section

namespace Published.Links.BoundarySlope

/-- A continuous function on a connected space with the values `0` and `1` is constant. -/
theorem eq_of_forall_eq_zero_or_one {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {f : Y → I} (hf : Continuous f) (h : ∀ y, f y = 0 ∨ f y = 1) (x y : Y) : f x = f y :=
  isPreconnected_univ.constant_of_mapsTo (T := {0, 1}) (Set.toFinite _).isDiscrete
    hf.continuousOn (fun y _ => h y) trivial trivial

/-- **A simple arc across a Möbius band**, the quotient of a cylinder by a free involution that
exchanges the two ends. -/
theorem exists_arc_of_swap {S : Type*} [TopologicalSpace S] {P : Circle × I → S} (hP : Continuous P)
    {τ : Circle × I → Circle × I} (hτ : Continuous τ) (hfix : ∀ y, τ y ≠ y)
    (hPτ : ∀ x y, P x = P y ↔ y = x ∨ y = τ x) (hswap : ∀ z, (τ (z, 0)).2 = 1) :
    ∃ γ : C(I, Circle × I), (γ 0).2 = 0 ∧ (γ 1).2 = 1 ∧ Injective (P ∘ γ) := by
  have hinv : ∀ y, τ (τ y) = y := fun y => by
    rcases (hPτ (τ y) y).1 ((hPτ y (τ y)).2 (.inr rfl)).symm with h | h
    · exact absurd h.symm (hfix y)
    · exact h.symm
  -- a pair of points exchanged by the involution with the least height
  obtain ⟨z, w, t, hzw, hzt, hmin⟩ : ∃ (z w : Circle) (t : I), z ≠ w ∧ τ (z, t) = (w, t) ∧
      ∀ y, t ≤ max y.2 (τ y).2 := by
    obtain ⟨y₁, -, hy₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (f := fun y : Circle × I => max y.2 (τ y).2) (by fun_prop)
    obtain ⟨⟨z, t⟩, hy, hle⟩ : ∃ y, (∀ x, max y.2 (τ y).2 ≤ max x.2 (τ x).2) ∧ (τ y).2 ≤ y.2 := by
      rcases le_total (τ y₁).2 y₁.2 with h | h
      · exact ⟨y₁, fun x => hy₁ (mem_univ x), h⟩
      · refine ⟨τ y₁, fun x => ?_, by rwa [hinv]⟩
        rw [hinv, max_comm]
        exact hy₁ (mem_univ x)
    have hmax : max t (τ (z, t)).2 = t := max_eq_left hle
    have heq : (τ (z, t)).2 = t := by
      refine hle.eq_of_not_lt fun hlt => ?_
      have hU : {s | (τ (z, s)).2 < t} ∈ 𝓝 t :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds hlt
      obtain ⟨l, hl, hlU⟩ := exists_Ioc_subset_of_mem_nhds hU ⟨_, hlt⟩
      obtain ⟨s, hls, hst⟩ := exists_between hl
      have := hy (z, s)
      rw [hmax] at this
      exact absurd this (not_le.2 (max_lt hst (hlU ⟨hls, hst.le⟩)))
    refine ⟨z, (τ (z, t)).1, t, fun h => hfix (z, t) (Prod.ext h.symm heq), Prod.ext rfl heq,
      fun y => hmax ▸ hy y⟩
  have hwt : τ (w, t) = (z, t) := by rw [← hzt, hinv]
  have ht : (t : ℝ) ≠ 0 := fun h => by
    have h0 : t = 0 := Subtype.ext h
    have := hswap z
    rw [← h0, hzt] at this
    exact zero_ne_one (h0.symm.trans this)
  have hcancel : ∀ {r s : I}, r * t = s * t → r = s := fun h =>
    Subtype.ext (mul_right_cancel₀ ht (congrArg Subtype.val h))
  have hone : ∀ {r : I}, t ≤ r * t → r = 1 := fun h =>
    hcancel ((unitInterval.mul_le_right.antisymm h).trans (one_mul t).symm)
  -- below this height the two vertical segments have different images
  have key : ∀ {x x' : Circle} {r s : I}, (x = z ∨ x = w) → (x' = z ∨ x' = w) →
      P (x, r * t) = P (x', s * t) → x = x' ∧ r = s ∨ r = 1 ∧ s = 1 := by
    have htop : ∀ {x}, x = z ∨ x = w → (τ (x, 1 * t)).2 = t := by
      rintro _ (rfl | rfl)
      · rw [one_mul, hzt]
      · rw [one_mul, hwt]
    intro x x' r s hx hx' h
    rcases (hPτ _ _).1 h with h | h
    · exact .inl ⟨congrArg Prod.fst h.symm, hcancel (congrArg Prod.snd h.symm)⟩
    · have h' : τ (x', s * t) = (x, r * t) := by rw [h, hinv]
      rcases le_max_iff.1 (h ▸ hmin (x, r * t)) with h1 | h1
      · obtain rfl := hone h1
        exact .inr ⟨rfl, hone ((htop hx).symm.trans (congrArg Prod.snd h).symm).le⟩
      · obtain rfl := hone h1
        exact .inr ⟨hone ((htop hx').symm.trans (congrArg Prod.snd h')).le, rfl⟩
  have hP' : ∀ y, P (τ y) = P y := fun y => ((hPτ y _).2 (.inr rfl)).symm
  let γ₁ : Path (z, (0 : I)) (z, t) :=
    { toFun := fun s => (z, s * t)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let γ₂ : Path (z, t) (τ (w, 0)) :=
    { toFun := fun s => τ (w, σ s * t)
      continuous_toFun := by fun_prop
      source' := by simp [hwt]
      target' := by simp }
  refine ⟨(γ₁.trans γ₂).toContinuousMap, by simp, by simp [hswap], ?_⟩
  have h : Injective ((γ₁.map hP).trans (γ₂.map hP)) := by
    refine Path.injective_trans (fun r s h => ?_) (fun r s h => ?_) fun r s h => ?_
    · exact (key (.inl rfl) (.inl rfl) h).elim And.right fun h => h.1.trans h.2.symm
    · exact unitInterval.symm_bijective.injective ((key (.inr rfl) (.inr rfl)
        ((hP' _).symm.trans (h.trans (hP' _)))).elim And.right fun h => h.1.trans h.2.symm)
    · have h := (key (.inl rfl) (.inr rfl) (h.trans (hP' _))).resolve_left fun h => hzw h.1
      exact ⟨h.1, unitInterval.symm_eq_one.1 h.2⟩
  rw [← Path.map_trans] at h
  exact h

/-- **A simple arc across a cylinder that covers a surface.**  Let a cylinder be a component of a
double cover of a surface, the two ends being over the boundary.  Some path from one end of the
cylinder to the other is carried to a simple arc. -/
theorem exists_crossing_arc {D S : Type*} [TopologicalSpace D] [TopologicalSpace S] [T2Space S]
    {p : D → S} (hp : IsCoveringMap p) {τ : D → D} (hτ : Continuous τ) (hfix : ∀ x, τ x ≠ x)
    (hpτ : ∀ {x y}, p x = p y ↔ y = x ∨ y = τ x) {j : Circle × I → D} (hj : IsEmbedding j)
    (hjo : IsClopen (range j))
    (hend : ∀ x y, p (j x) = p (j y) → (x.2 = 0 ∨ x.2 = 1) → y.2 = 0 ∨ y.2 = 1) :
    ∃ γ : C(I, Circle × I), (γ 0).2 = 0 ∧ (γ 1).2 = 1 ∧ Injective (p ∘ j ∘ γ) := by
  by_cases hsw : ∃ z w : Circle, τ (j (z, 0)) = j (w, 1)
  · obtain ⟨z, w, hzw⟩ := hsw
    have hmem : ∀ y, τ (j y) ∈ range j := fun y =>
      (isPreconnected_range (hτ.comp hj.continuous)).subset_isClopen hjo
        ⟨_, ⟨(z, 0), rfl⟩, ⟨(w, 1), hzw.symm⟩⟩ ⟨y, rfl⟩
    choose ι hι using hmem
    have hιc : Continuous ι := by
      rw [hj.continuous_iff, show j ∘ ι = τ ∘ j from funext hι]
      exact hτ.comp hj.continuous
    have hP : ∀ x y, (p ∘ j) x = (p ∘ j) y ↔ y = x ∨ y = ι x := fun x y => by
      rw [comp_apply, comp_apply, hpτ, hj.injective.eq_iff, ← hι, hj.injective.eq_iff]
    refine exists_arc_of_swap (hp.continuous.comp hj.continuous) hιc
      (fun y h => hfix (j y) (by rw [← hι, h])) hP fun v => ?_
    have hw : (ι (z, 0)).2 = 1 := by rw [hj.injective ((hι _).trans hzw)]
    rw [← hw]
    exact eq_of_forall_eq_zero_or_one (f := fun v => (ι (v, 0)).2) (by fun_prop)
      (fun v => hend (v, 0) _ ((hP _ _).2 (.inr rfl)) (.inl rfl)) v z
  · push Not at hsw
    -- lift a simple arc between the images of the two ends
    have hne : p (j (1, 0)) ≠ p (j (1, 1)) := fun h => by
      rcases hpτ.1 h with h | h
      · simpa using hj.injective h
      · exact hsw 1 1 h.symm
    let v : Path ((1 : Circle), (0 : I)) (1, 1) :=
      { toFun := fun s => (1, s)
        continuous_toFun := by fun_prop
        source' := rfl
        target' := rfl }
    obtain ⟨δ, hδ, -⟩ :=
      (v.map (hp.continuous.comp hj.continuous)).exists_injective_range_subset hne
    let Γ := hp.liftPath δ.toContinuousMap (j (1, 0)) δ.source
    have hΓp : ∀ t, p (Γ t) = δ t := fun t => congrFun (hp.liftPath_lifts _ _ δ.source) t
    have hΓ0 : Γ 0 = j (1, 0) := hp.liftPath_zero _ _ δ.source
    have hmem : ∀ t, Γ t ∈ range j := fun t =>
      (isPreconnected_range Γ.continuous).subset_isClopen hjo ⟨_, ⟨0, rfl⟩, ⟨(1, 0), hΓ0.symm⟩⟩
        ⟨t, rfl⟩
    choose γ hγ using hmem
    have hγc : Continuous γ := by
      rw [hj.continuous_iff, show j ∘ γ = Γ from funext hγ]
      exact Γ.continuous
    have hγ1 : p (j (1, 1)) = p (j (γ 1)) := by rw [hγ, hΓp, δ.target]; rfl
    refine ⟨⟨γ, hγc⟩, by rw [ContinuousMap.coe_mk, hj.injective ((hγ 0).trans hΓ0)], ?_, ?_⟩
    · refine (hend _ _ hγ1 (.inr rfl)).resolve_left fun h0 => ?_
      have hγ' : γ 1 = ((γ 1).1, 0) := Prod.ext rfl h0
      rcases hpτ.1 hγ1.symm with h | h
      · have := congrArg Prod.snd (hj.injective h)
        rw [h0] at this
        exact one_ne_zero this
      · rw [hγ'] at h
        exact hsw _ _ h.symm
    · have h : p ∘ j ∘ γ = δ := funext fun t => (congrArg p (hγ t)).trans (hΓp t)
      exact h ▸ hδ

/-- **Any two paths across a cylinder differ by paths in its ends.** -/
theorem exists_homotopic_trans {z w z' w' : Circle} (α : Path (z, (0 : I)) (w, (1 : I)))
    (γ : Path (z', (0 : I)) (w', (1 : I))) : ∃ (θ : Path z' z) (θ' : Path w w'),
      γ.Homotopic ((θ.map (Continuous.prodMk_left 0)).trans
        (α.trans (θ'.map (Continuous.prodMk_left 1)))) := by
  let θ' := PathConnectedSpace.somePath w w'
  have h : ∀ θ : Path z' z, ((θ.map (Continuous.prodMk_left (0 : I))).trans
      (α.trans (θ'.map (Continuous.prodMk_left 1)))).map continuous_fst =
        θ.trans ((α.map continuous_fst).trans θ') := fun θ => by
    rw [Path.map_trans, Path.map_trans]
    rfl
  refine ⟨(γ.map continuous_fst).trans ((α.map continuous_fst).trans θ').symm, θ',
    Path.Homotopic.Quotient.eq.1 ?_⟩
  rw [← Path.Homotopic.prod_projLeft_projRight (.mk γ),
    ← Path.Homotopic.prod_projLeft_projRight (.mk (Path.trans _ _))]
  congr 1
  · refine Eq.trans ?_ (congrArg Path.Homotopic.Quotient.mk (h _)).symm
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
    rfl
  · have : ContractibleSpace I :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
    exact Subsingleton.elim _ _

/-- **Simple arcs from any paths across a cylinder.**  Let a cylinder be a component of a double
cover of a surface `S` in a space, the ends being the part over the boundary `b` of `S`.  If some
path across the cylinder can be moved in the space into a set that contains `b`, then so can a
simple arc of `S` with ends on `b` that does not move into `b` in `S`. -/
theorem exists_arc_of_cylinder {D S M : Type*} [TopologicalSpace D] [TopologicalSpace S] [T2Space S]
    [TopologicalSpace M] {p : D → S} (hp : IsCoveringMap p) {τ : D → D} (hτ : Continuous τ)
    (hfix : ∀ x, τ x ≠ x) (hpτ : ∀ {x y}, p x = p y ↔ y = x ∨ y = τ x) {j : Circle × I → D}
    (hj : IsEmbedding j) (hjo : IsClopen (range j)) {b : Set S}
    (hb : ∀ y, p (j y) ∈ b ↔ y.2 = 0 ∨ y.2 = 1) {f : S → M} (hf : Continuous f) {B : Set M}
    (hfB : ∀ s ∈ b, f s ∈ B) {z w : Circle} (α : Path (z, (0 : I)) (w, (1 : I)))
    {β : Path (f (p (j (z, 0)))) (f (p (j (w, 1))))} (hβ : ∀ t, β t ∈ B)
    (h : (α.map (hf.comp (hp.continuous.comp hj.continuous))).Homotopic β) :
    ∃ (u v : S) (c : Path u v), u ∈ b ∧ v ∈ b ∧ Injective c ∧
      (∃ β' : Path (f u) (f v), (∀ t, β' t ∈ B) ∧ (c.map hf).Homotopic β') ∧
        ¬ ∃ η : Path u v, (∀ t, η t ∈ b) ∧ c.Homotopic η := by
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := exists_crossing_arc hp hτ hfix hpτ hj hjo fun x y hxy hx => by
    rwa [← hb, ← hxy, hb]
  let γ' : Path ((γ 0).1, (0 : I)) ((γ 1).1, (1 : I)) := ⟨γ, Prod.ext rfl hγ0, Prod.ext rfl hγ1⟩
  have hpj := hp.continuous.comp hj.continuous
  obtain ⟨θ, θ', hθ⟩ := exists_homotopic_trans α γ'
  refine ⟨_, _, γ'.map hpj, (hb _).2 (.inl rfl), (hb _).2 (.inr rfl), hγ, ?_, ?_⟩
  · have hend : ∀ y : Circle × I, y.2 = 0 ∨ y.2 = 1 → f (p (j y)) ∈ B := fun y hy =>
      hfB _ ((hb y).2 hy)
    refine ⟨((θ.map (Continuous.prodMk_left 0)).map (hf.comp hpj)).trans (β.trans
      ((θ'.map (Continuous.prodMk_left 1)).map (hf.comp hpj))), range_subset_iff.1 ?_, ?_⟩
    · simp only [Path.trans_range, union_subset_iff, range_subset_iff]
      exact ⟨fun t => hend _ (.inl rfl), hβ, fun t => hend _ (.inr rfl)⟩
    · refine (hθ.map ⟨_, hf.comp hpj⟩).trans ?_
      rw [Path.map_trans, Path.map_trans]
      exact (Path.Homotopic.refl _).hcomp (h.hcomp (.refl _))
  · rintro ⟨η, hη, hγη⟩
    -- the lift of a path on the boundary stays at one end
    have h₀ : η.toContinuousMap 0 = p (j ((γ 0).1, 0)) := η.source
    set Γ := hp.liftPath η.toContinuousMap (j ((γ 0).1, 0)) h₀ with hΓ
    have hΓp : ∀ t, p (Γ t) = η t := fun t => congrFun (hp.liftPath_lifts _ _ h₀) t
    have hΓ0 : Γ 0 = j ((γ 0).1, 0) := hp.liftPath_zero _ _ h₀
    have hΓ1 : Γ 1 = j ((γ 1).1, 1) := by
      have h₁ : (γ'.map hpj).toContinuousMap 0 = p (j ((γ 0).1, 0)) := (γ'.map hpj).source
      have hlift : hp.liftPath _ _ h₁ = ⟨j ∘ γ', hj.continuous.comp γ'.continuous⟩ :=
        ((hp.eq_liftPath_iff' h₁).2 ⟨rfl, congrArg j γ'.source⟩).symm
      rw [hΓ, ← hp.liftPath_apply_one_eq_of_homotopicRel hγη _ h₁ h₀, hlift]
      exact congrArg j γ'.target
    have hmem : ∀ t, Γ t ∈ range j := fun t =>
      (isPreconnected_range Γ.continuous).subset_isClopen hjo ⟨_, ⟨0, rfl⟩, ⟨_, hΓ0.symm⟩⟩ ⟨t, rfl⟩
    choose g hg using hmem
    have hgc : Continuous g := by
      rw [hj.continuous_iff, show j ∘ g = Γ from funext hg]
      exact Γ.continuous
    have := eq_of_forall_eq_zero_or_one (f := fun t => (g t).2) (by fun_prop)
      (fun t => (hb _).1 (by rw [hg, hΓp]; exact hη t)) 0 1
    rw [hj.injective ((hg 0).trans hΓ0), hj.injective ((hg 1).trans hΓ1)] at this
    exact zero_ne_one this

end Published.Links.BoundarySlope
