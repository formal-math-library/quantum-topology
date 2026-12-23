/-
Spaces of maps of retracts of grid complexes into aspherical spaces.
-/
import Canon.Lemmas.Covering.GaugeGroup
import Canon.Lemmas.HomotopyFinite.CylinderExtension
import Mathlib.Topology.CompactOpen

/-!
# Maps into a space with one non-trivial homotopy group

Let `M` be a retract of the points of a grid complex, `U` a path transport that identifies the
fundamental groupoid of `X` with the group `G`, and let the higher homotopy groups of `X` vanish.

* every path transport on `M` is, up to a gauge transformation, pulled back by a map
  (`HomotopyFinite.exists_map_transport_eq_gauge`);
* maps with gauge equivalent pull-backs are homotopic, through a homotopy whose tracks have the
  given transports (`HomotopyFinite.exists_homotopy_evalAt`), and two such homotopies are
  homotopic with fixed ends (`HomotopyFinite.exists_square_of_evalAt_eq`);
* the higher homotopy groups of the space of maps vanish
  (`HomotopyFinite.subsingleton_homotopyGroup_continuousMap`), and the first is in bijection with
  the gauge transformations that fix the pull-back
  (`HomotopyFinite.nonempty_pi_one_equiv_stabilizer`).
-/

open Set Topology
open scoped unitInterval Topology.Homotopy

noncomputable section

universe u v w z

namespace HomotopyFinite

section Paths

/-- The straight path from `0` to a point of the interval. -/
def rayPath (s : I) : Path (0 : I) s where
  toFun t := t * s
  continuous_toFun := by fun_prop
  source' := zero_mul s
  target' := one_mul s

/-- The straight path from the origin to a point of the cube. -/
def cubeRay {d : ℕ} (v : I^(Fin d)) : Path (fun _ => 0 : I^(Fin d)) v where
  toFun t i := t * v i
  continuous_toFun := continuous_pi fun i => by fun_prop
  source' := funext fun i => zero_mul (v i)
  target' := funext fun i => one_mul (v i)

/-- The cube is simply connected. -/
theorem simplyConnectedSpace_cube (d : ℕ) : SimplyConnectedSpace (I^(Fin d)) := by
  have : ContractibleSpace (I^(Fin d)) := (contractible_iff_id_nullhomotopic _).2
    ⟨fun _ => 0, ⟨{ toFun := fun y i => σ y.1 * y.2 i
                    continuous_toFun := continuous_pi fun i => by fun_prop
                    map_zero_left := fun v => funext fun i => by simp
                    map_one_left := fun v => funext fun i => by simp }⟩⟩
  exact inferInstance

/-- A coordinate of a point of the boundary of the cube, in a product, is continuous. -/
theorem continuous_boundaryCoord {Y : Type*} [TopologicalSpace Y] {d : ℕ} (i : Fin d) :
    Continuous fun y : Y × Cube.boundary (Fin d) => y.2.1 i :=
  (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)

/-- In a cube of dimension at least two a point of the boundary is joined to the origin by a path
of the boundary. -/
theorem exists_path_boundary {d : ℕ} (hd : 2 ≤ d) {v : I^(Fin d)}
    (hv : v ∈ Cube.boundary (Fin d)) :
    ∃ p : Path (fun _ => 0 : I^(Fin d)) v, ∀ t, p t ∈ Cube.boundary (Fin d) := by
  obtain ⟨i, hi⟩ := hv
  obtain ⟨j, -, hji⟩ : ∃ j ∈ (Finset.univ : Finset (Fin d)), j ≠ i :=
    Finset.exists_mem_ne (by simp; omega) i
  let z : I^(Fin d) := Function.update v j 0
  let q : Path z v :=
    { toFun := fun t => Function.update v j (t * v j)
      continuous_toFun := continuous_pi fun k => by
        rcases eq_or_ne k j with rfl | h
        · simp only [Function.update_self]; fun_prop
        · simp only [Function.update_of_ne h]; fun_prop
      source' := by simp [z]
      target' := by simp }
  refine ⟨(cubeRay z).trans q, fun t => ?_⟩
  rw [Path.trans_apply]
  split_ifs
  · refine ⟨j, Or.inl ?_⟩
    change _ * z j = 0
    simp [z]
  · refine ⟨i, ?_⟩
    change Function.update v j _ i = 0 ∨ Function.update v j _ i = 1
    rwa [Function.update_of_ne hji.symm]

end Paths

variable {X : Type v} [TopologicalSpace X] {G : Type w} [Group G] {M : Type z} [TopologicalSpace M]

/-- The pull-backs of a path transport along homotopic maps differ by the gauge transformation
whose value at a point is the transport of its track. -/
theorem pullTransport_eq_gauge_of_homotopy (U : PathTransport X G) {f₀ f₁ : C(M, X)}
    (H : f₀.Homotopy f₁) :
    pullTransport U f₁ = (pullTransport U f₀).gauge fun m => U.toFun (H.evalAt m) := by
  refine PathTransport.ext' fun {a b} γ => ?_
  let F : C(M × I, X) := H.toContinuousMap.comp ContinuousMap.prodSwap
  have hI : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  have h := toFun_map_eq_of_simplyConnected_snd U F 0 rayPath (γ.prod (Path.refl (1 : I)))
  rw [U.toFun_congr ((γ.prod (Path.refl (1 : I))).map F.continuous) (γ.map f₁.continuous)
      fun t => H.apply_one (γ t),
    U.toFun_congr (((Path.refl (a, (1 : I)).1).prod (rayPath (a, (1 : I)).2)).map F.continuous)
      (H.evalAt a) fun t => congrArg (fun s => H (s, a)) (mul_one t),
    U.toFun_congr (((Path.refl (b, (1 : I)).1).prod (rayPath (b, (1 : I)).2)).map F.continuous)
      (H.evalAt b) fun t => congrArg (fun s => H (s, b)) (mul_one t),
    U.toFun_congr ((((γ.prod (Path.refl (1 : I))).map continuous_fst).prod
      (Path.refl (0 : I))).map F.continuous) (γ.map f₀.continuous)
      fun t => H.apply_zero (γ t)] at h
  exact h

section Retract

variable {ι : Type u} [DecidableEq ι] {K : Finset (GridCell ι)} {U : PathTransport X G}
  (hsurj : ∀ (x y : X) (a : G), ∃ γ : Path x y, U.toFun γ = a)
  (hinj : ∀ ⦃x y : X⦄ (γ γ' : Path x y), U.toFun γ = U.toFun γ' → γ.Homotopic γ')
  (hπ : ∀ (x : X) (k : ℕ), 2 ≤ k → Subsingleton (HomotopyGroup (Fin k) X x))
  (hK : IsComplex K) (e : C(M, support K)) (r : C(support K, M)) (hre : ∀ m, r (e m) = m)

include hsurj hinj hπ hK hre

/-- **Existence of maps.**  Every path transport is, up to a gauge transformation, the pull-back
along a map into the aspherical space. -/
theorem exists_map_transport_eq_gauge [Nonempty X] (τ : PathTransport M G) :
    ∃ (f : C(M, X)) (k : M → G), pullTransport U f = τ.gauge k := by
  have hemp : IsEmpty (M × Cube.boundary (Fin 0)) := ⟨fun y => y.2.2.choose.elim0⟩
  obtain ⟨F', g', -, -, h⟩ := exists_extension_cylinder hsurj hinj hπ hK e r hre 0 τ
    ⟨isEmptyElim, continuous_of_discreteTopology⟩ isEmptyElim fun i => i.elim0
  refine ⟨F'.comp ⟨fun m => (m, fun i => i.elim0), by fun_prop⟩, fun m => g' (m, fun i => i.elim0),
    PathTransport.ext' fun {a b} γ => ?_⟩
  have hb := h (γ.prod (Path.refl (fun i => i.elim0 : I^(Fin 0))))
  rw [τ.toFun_congr ((γ.prod (Path.refl (fun i => i.elim0 : I^(Fin 0)))).map continuous_fst) γ
    fun t => rfl] at hb
  exact (U.toFun_congr _ _ fun t => rfl).trans hb

/-- **Homotopies with prescribed tracks.**  Maps with gauge equivalent pull-backs are homotopic
by a homotopy whose tracks have the values of the gauge transformation as transports. -/
theorem exists_homotopy_evalAt (f₀ f₁ : C(M, X)) (k : M → G)
    (h : pullTransport U f₁ = (pullTransport U f₀).gauge k) :
    ∃ H : f₀.Homotopy f₁, ∀ m, U.toFun (H.evalAt m) = k m := by
  classical
  cases isEmpty_or_nonempty M with
  | inl hM =>
    exact ⟨⟨⟨fun y => isEmptyElim y.2, continuous_of_discreteTopology⟩, isEmptyElim, isEmptyElim⟩,
      isEmptyElim⟩
  | inr hM =>
  have : Nonempty X := hM.map f₀
  let A : Set (Cube.boundary (Fin 1)) := {v | v.1 0 = 0}
  have hdisc : ∀ v : Cube.boundary (Fin 1), v.1 0 = 0 ∨ v.1 0 = 1 := fun v => by
    obtain ⟨i, hi⟩ := v.2
    rwa [Subsingleton.elim i 0] at hi
  have hA : IsClopen A := by
    have hc : Continuous fun v : Cube.boundary (Fin 1) => v.1 0 :=
      (continuous_apply 0).comp continuous_subtype_val
    refine ⟨isClosed_eq hc continuous_const, ?_⟩
    have : A = {v | v.1 0 = 1}ᶜ := Set.ext fun v => by
      rcases hdisc v with h | h <;> simp [A, h]
    rw [this]
    exact (isClosed_eq hc continuous_const).isOpen_compl
  let F : C(M × Cube.boundary (Fin 1), X) :=
    ⟨fun y => if y.2 ∈ A then f₀ y.1 else f₁ y.1, by
      refine Continuous.if (fun y hy => absurd hy ?_) (by fun_prop) (by fun_prop)
      rw [show frontier {y : M × Cube.boundary (Fin 1) | y.2 ∈ A} = ∅ from
        (hA.preimage continuous_snd).frontier_eq]
      exact notMem_empty y⟩
  let g : M × Cube.boundary (Fin 1) → G := fun y => if y.2 ∈ A then 1 else k y.1
  obtain ⟨F', g', hF, hg, hH⟩ := exists_extension_cylinder hsurj hinj hπ hK e r hre 1
    (pullTransport U f₀) F g fun i s hs {a b} p hp => by
      rw [Subsingleton.elim i 0] at hp
      have ha : a.2.1 0 = s := by simpa using hp 0
      have hb : b.2.1 0 = s := by simpa using hp 1
      rcases hs with rfl | rfl
      · have m : ∀ t, (p t).2 ∈ A := hp
        rw [show g a = 1 from if_pos ha, show g b = 1 from if_pos hb]
        simp only [inv_one, one_mul, mul_one, pullTransport_toFun]
        exact U.toFun_congr _ _ fun t => if_pos (m t)
      · have m : ∀ v : Cube.boundary (Fin 1), v.1 0 = 1 → v ∉ A := fun v h h0 =>
          zero_ne_one (h0.symm.trans h)
        rw [show g a = k a.1 from if_neg (m _ ha), show g b = k b.1 from if_neg (m _ hb)]
        have hk : (pullTransport U f₁).toFun (p.map continuous_fst) =
            ((pullTransport U f₀).gauge k).toFun (p.map continuous_fst) := by rw [h]
        refine Eq.trans ?_ hk
        exact U.toFun_congr _ _ fun t => if_neg (m _ (hp t))
  let z₀ : Cube.boundary (Fin 1) := ⟨fun _ => 0, 0, .inl rfl⟩
  let z₁ : Cube.boundary (Fin 1) := ⟨fun _ => 1, 0, .inr rfl⟩
  refine ⟨⟨F'.comp ⟨fun y => (y.2, fun _ => y.1), by fun_prop⟩, fun m => (hF m z₀).trans
    (if_pos rfl), fun m => (hF m z₁).trans (if_neg fun h => zero_ne_one (α := I) h.symm)⟩,
    fun m => ?_⟩
  let p : Path (m, z₀.1) (m, z₁.1) := ⟨⟨fun t => (m, fun _ => t), by fun_prop⟩, rfl, rfl⟩
  refine Eq.trans (U.toFun_congr _ (p.map F'.continuous) fun t => ?_) ?_
  · rfl
  rw [hH p, (pullTransport U f₀).toFun_congr (p.map continuous_fst) (Path.refl m) fun t => rfl,
    PathTransport.map_refl, show g' (m, z₀.1) = 1 from (hg m z₀).trans (if_pos rfl),
    show g' (m, z₁.1) = k m from
      (hg m z₁).trans (if_neg fun h => zero_ne_one (α := I) h.symm)]
  simp

/-- **Homotopies with the same tracks.**  Two homotopies of maps whose tracks have the same
transports are joined by a family of homotopies with the same ends. -/
theorem exists_square_of_evalAt_eq {f₀ f₁ : C(M, X)} (H H' : f₀.Homotopy f₁)
    (h : ∀ m, U.toFun (H.evalAt m) = U.toFun (H'.evalAt m)) :
    ∃ S : C(M × I × I, X), (∀ m t, S (m, 0, t) = H (t, m)) ∧ (∀ m t, S (m, 1, t) = H' (t, m)) ∧
      ∀ m s, S (m, s, 0) = f₀ m ∧ S (m, s, 1) = f₁ m := by
  classical
  cases isEmpty_or_nonempty M with
  | inl hM =>
    exact ⟨⟨fun y => isEmptyElim y.1, continuous_of_discreteTopology⟩, isEmptyElim, isEmptyElim,
      isEmptyElim⟩
  | inr hM =>
  have : Nonempty X := hM.map f₀
  have hI : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  -- the map on the cylinder over the boundary of the square
  let F₀ : M × Cube.boundary (Fin 2) → X := fun y =>
    if y.2.1 0 = 0 then H (y.2.1 1, y.1)
    else if y.2.1 0 = 1 then H' (y.2.1 1, y.1)
    else if y.2.1 1 = 0 then f₀ y.1 else f₁ y.1
  have hside₀ : ∀ y : M × Cube.boundary (Fin 2), y.2.1 1 = 0 → F₀ y = f₀ y.1 := fun y hy => by
    simp only [F₀]
    split_ifs
    exacts [by rw [hy]; exact H.apply_zero _, by rw [hy]; exact H'.apply_zero _, rfl]
  have hside₁ : ∀ y : M × Cube.boundary (Fin 2), y.2.1 1 = 1 → F₀ y = f₁ y.1 := fun y hy => by
    simp only [F₀, if_neg (show y.2.1 1 ≠ 0 by rw [hy]; exact one_ne_zero)]
    split_ifs
    exacts [by rw [hy]; exact H.apply_one _, by rw [hy]; exact H'.apply_one _, rfl]
  have hleft : ∀ y : M × Cube.boundary (Fin 2), y.2.1 0 = 0 → F₀ y = H (y.2.1 1, y.1) :=
    fun y hy => if_pos hy
  have hright : ∀ y : M × Cube.boundary (Fin 2), y.2.1 0 = 1 → F₀ y = H' (y.2.1 1, y.1) :=
    fun y hy => (if_neg (by rw [hy]; exact one_ne_zero)).trans (if_pos hy)
  have hF₀ : Continuous F₀ := by
    let A : Fin 2 → I → Set (M × Cube.boundary (Fin 2)) := fun i s => {y | y.2.1 i = s}
    have hA : ∀ i s, IsClosed (A i s) := fun i s => isClosed_eq (continuous_boundaryCoord i) continuous_const
    rw [← continuousOn_univ]
    have hcov : (univ : Set (M × Cube.boundary (Fin 2))) = A 0 0 ∪ A 0 1 ∪ (A 1 0 ∪ A 1 1) := by
      refine (eq_univ_of_forall fun y => ?_).symm
      obtain ⟨i, hi⟩ := y.2.2
      fin_cases i
      exacts [Or.inl hi, Or.inr hi]
    rw [hcov]
    have hc₁ := continuous_boundaryCoord (Y := M) (1 : Fin 2)
    refine ((ContinuousOn.congr ?_ hleft).union_of_isClosed (ContinuousOn.congr ?_ hright)
      (hA _ _) (hA _ _)).union_of_isClosed ((ContinuousOn.congr ?_ hside₀).union_of_isClosed
      (ContinuousOn.congr ?_ hside₁) (hA _ _) (hA _ _)) ((hA _ _).union (hA _ _))
      ((hA _ _).union (hA _ _))
    all_goals exact Continuous.continuousOn (by fun_prop)
  -- the gauge on it
  let track : f₀.Homotopy f₁ → M → I → G := fun L m s =>
    U.toFun (((Path.refl m).prod (rayPath s)).map
      (L.toContinuousMap.comp ContinuousMap.prodSwap).continuous)
  have htrack₁ : ∀ (L : f₀.Homotopy f₁) m, track L m 1 = U.toFun (L.evalAt m) := fun L m =>
    U.toFun_congr _ _ fun t => congrArg (fun s => L (s, m)) (mul_one t)
  have htrack₀ : ∀ (L : f₀.Homotopy f₁) m, track L m 0 = 1 := fun L m => by
    simp only [track]
    rw [U.toFun_congr _ (Path.refl (f₀ m)) fun t => ?_]
    · exact U.map_refl _
    · exact (congrArg (fun s => L (s, m)) (mul_zero t)).trans (L.apply_zero m)
  let g : M × Cube.boundary (Fin 2) → G := fun y =>
    if y.2.1 0 = 0 then track H y.1 (y.2.1 1)
    else if y.2.1 0 = 1 then track H' y.1 (y.2.1 1)
    else if y.2.1 1 = 0 then 1 else U.toFun (H.evalAt y.1)
  have hg0 : ∀ y : M × Cube.boundary (Fin 2), y.2.1 1 = 0 → g y = 1 := fun y hy => by
    simp only [g]
    split_ifs
    exacts [by rw [hy, htrack₀], by rw [hy, htrack₀], rfl]
  have hg1 : ∀ y : M × Cube.boundary (Fin 2), y.2.1 1 = 1 → g y = U.toFun (H.evalAt y.1) :=
    fun y hy => by
      simp only [g, if_neg (show y.2.1 1 ≠ 0 by rw [hy]; exact one_ne_zero)]
      split_ifs
      exacts [by rw [hy, htrack₁], by rw [hy, htrack₁, h], rfl]
  obtain ⟨F', g', hF, -, -⟩ := exists_extension_cylinder hsurj hinj hπ hK e r hre 2
    (pullTransport U f₀) ⟨F₀, hF₀⟩ g fun i s hs {a b} p hp => by
      have ha : a.2.1 i = s := by simpa using hp 0
      have hb : b.2.1 i = s := by simpa using hp 1
      -- along a side on which a homotopy is given
      have hvert : ∀ L : f₀.Homotopy f₁, (∀ t, F₀ (p t) = L ((p t).2.1 1, (p t).1)) →
          U.toFun (p.map hF₀) = (track L a.1 (a.2.1 1))⁻¹ *
            (pullTransport U f₀).toFun (p.map continuous_fst) * track L b.1 (b.2.1 1) := by
        intro L hL
        let p' : Path (a.1, a.2.1 1) (b.1, b.2.1 1) :=
          p.map (f := fun y => (y.1, y.2.1 1)) (continuous_fst.prodMk (continuous_boundaryCoord 1))
        refine (U.toFun_congr _ (p'.map (L.toContinuousMap.comp
          ContinuousMap.prodSwap).continuous) hL).trans ?_
        rw [toFun_map_eq_of_simplyConnected_snd U (L.toContinuousMap.comp ContinuousMap.prodSwap)
          0 rayPath p']
        congr 2
        exact U.toFun_congr _ _ fun t => L.apply_zero _
      fin_cases i <;> rcases hs with rfl | rfl
      · rw [show g a = _ from if_pos ha, show g b = _ from if_pos hb]
        exact hvert H fun t => hleft _ (hp t)
      · have hne : ∀ {x : I}, x = 1 → x ≠ 0 := fun h => h ▸ one_ne_zero
        rw [show g a = _ from (if_neg (hne ha)).trans (if_pos ha),
          show g b = _ from (if_neg (hne hb)).trans (if_pos hb)]
        exact hvert H' fun t => hright _ (hp t)
      · rw [hg0 a ha, hg0 b hb]
        simp only [inv_one, one_mul, mul_one, pullTransport_toFun]
        exact U.toFun_congr _ _ fun t => hside₀ _ (hp t)
      · rw [hg1 a ha, hg1 b hb]
        have hk : (pullTransport U f₁).toFun (p.map continuous_fst) = _ :=
          congrArg (fun τ : PathTransport M G => τ.toFun (p.map continuous_fst))
            (pullTransport_eq_gauge_of_homotopy U H)
        exact (U.toFun_congr _ _ fun t => hside₁ _ (hp t)).trans hk
  refine ⟨F'.comp ⟨fun y => (y.1, ![y.2.1, y.2.2]), by fun_prop⟩, fun m t => ?_, fun m t => ?_,
    fun m s => ⟨?_, ?_⟩⟩
  · exact (hF m ⟨![0, t], 0, .inl rfl⟩).trans (hleft _ rfl)
  · exact (hF m ⟨![1, t], 0, .inr rfl⟩).trans (hright _ rfl)
  · exact (hF m ⟨![s, 0], 1, .inl rfl⟩).trans (hside₀ _ rfl)
  · exact (hF m ⟨![s, 1], 1, .inr rfl⟩).trans (hside₁ _ rfl)

/-- **The higher homotopy groups of the space of maps vanish.** -/
theorem subsingleton_homotopyGroup_continuousMap [LocallyCompactSpace M] (f : C(M, X)) (d : ℕ)
    (hd : 2 ≤ d) : Subsingleton (π_ d C(M, X) f) := by
  classical
  cases isEmpty_or_nonempty M with
  | inl hM =>
    have : Subsingleton C(M, X) := ⟨fun a b => ContinuousMap.ext isEmptyElim⟩
    exact ⟨fun a b => Quotient.inductionOn₂ a b fun p q => congrArg _
      (Subtype.ext (ContinuousMap.ext fun t => Subsingleton.elim _ _))⟩
  | inr hM =>
  have : Nonempty X := hM.map f
  have := simplyConnectedSpace_cube d
  suffices ∀ γ : Ω^ (Fin d) C(M, X) f, GenLoop.Homotopic γ GenLoop.const from
    ⟨fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound ((this p).trans (this q).symm)⟩
  intro γ
  let Φ : C(M × (I^(Fin d)), X) := γ.1.uncurry.comp ContinuousMap.prodSwap
  have hΦ : ∀ m v, Φ (m, v) = γ.1 v m := fun _ _ => rfl
  have hΦb : ∀ m v, v ∈ Cube.boundary (Fin d) → Φ (m, v) = f m := fun m v hv =>
    congrArg (fun φ : C(M, X) => φ m) (γ.2 v hv)
  -- the tracks from the origin
  let track : M → (I^(Fin d)) → G := fun m v =>
    U.toFun (((Path.refl m).prod (cubeRay v)).map Φ.continuous)
  have htrack : ∀ m v, v ∈ Cube.boundary (Fin d) → track m v = 1 := fun m v hv => by
    obtain ⟨q, hq⟩ := exists_path_boundary hd hv
    obtain ⟨Hq⟩ := SimplyConnectedSpace.paths_homotopic (cubeRay v) q
    simp only [track]
    rw [U.map_homotopic (γ' := ((Path.refl m).prod q).map Φ.continuous)
      (Path.Homotopic.map ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.refl _) Hq⟩ Φ),
      U.toFun_congr (((Path.refl m).prod q).map Φ.continuous) (Path.refl (f m))
        fun t => hΦb m _ (hq t)]
    exact U.map_refl _
  let tail : (I^(Fin (d + 1))) → (I^(Fin d)) := fun v i => v i.succ
  have htail : Continuous tail := continuous_pi fun i => continuous_apply _
  have hbd : ∀ v : I^(Fin (d + 1)), v ∈ Cube.boundary (Fin (d + 1)) → v 0 ≠ 0 → v 0 ≠ 1 →
      tail v ∈ Cube.boundary (Fin d) := fun v ⟨i, hi⟩ h0 h1 => by
    obtain ⟨j, rfl⟩ : ∃ j, Fin.succ j = i := Fin.exists_succ_eq.2 fun h =>
      hi.elim (h ▸ h0) (h ▸ h1)
    exact ⟨j, hi⟩
  -- the map on the cylinder over the boundary
  let F₀ : M × Cube.boundary (Fin (d + 1)) → X := fun y =>
    if y.2.1 0 = 0 then Φ (y.1, tail y.2.1) else f y.1
  have hin : ∀ y : M × Cube.boundary (Fin (d + 1)),
      tail y.2.1 ∈ Cube.boundary (Fin d) → F₀ y = f y.1 := fun y hy => by
    simp only [F₀]
    split_ifs
    exacts [hΦb _ _ hy, rfl]
  have hF₀ : Continuous F₀ := by
    let A : Set (M × Cube.boundary (Fin (d + 1))) := {y | y.2.1 0 = 0}
    let B : Set (M × Cube.boundary (Fin (d + 1))) :=
      {y | y.2.1 0 = 1} ∪ {y | tail y.2.1 ∈ Cube.boundary (Fin d)}
    have hA : IsClosed A := isClosed_eq (continuous_boundaryCoord 0) continuous_const
    have hB : IsClosed B := by
      refine (isClosed_eq (continuous_boundaryCoord 0) continuous_const).union ?_
      have hb : IsClosed (Cube.boundary (Fin d)) := by
        have : Cube.boundary (Fin d) =
            ⋃ i : Fin d, ({v | v i = 0} ∪ {v | v i = 1}) := by ext v; simp [Cube.boundary]
        rw [this]
        exact isClosed_iUnion_of_finite fun i =>
          (isClosed_eq (continuous_apply i) continuous_const).union
            (isClosed_eq (continuous_apply i) continuous_const)
      exact hb.preimage (htail.comp (continuous_subtype_val.comp continuous_snd))
    rw [← continuousOn_univ, show (univ : Set (M × Cube.boundary (Fin (d + 1)))) = A ∪ B from
      (eq_univ_of_forall fun y => by
        by_cases h0 : y.2.1 0 = 0
        · exact Or.inl h0
        by_cases h1 : y.2.1 0 = 1
        · exact Or.inr (Or.inl h1)
        exact Or.inr (Or.inr (hbd _ y.2.2 h0 h1))).symm]
    refine (ContinuousOn.congr ?_ fun y hy => if_pos hy).union_of_isClosed
      (ContinuousOn.congr (g := fun y => F₀ y) (f := fun y => f y.1) ?_ ?_) hA hB
    · exact Continuous.continuousOn (by fun_prop)
    · exact Continuous.continuousOn (by fun_prop)
    · rintro y (hy | hy)
      exacts [if_neg (by rw [hy]; exact one_ne_zero), hin y hy]
  let g : M × Cube.boundary (Fin (d + 1)) → G := fun y =>
    if y.2.1 0 = 0 then track y.1 (tail y.2.1) else 1
  obtain ⟨F', g', hF, -, -⟩ := exists_extension_cylinder hsurj hinj hπ hK e r hre (d + 1)
    (pullTransport U f) ⟨F₀, hF₀⟩ g fun i s hs {a b} p hp => by
      have ha : a.2.1 i = s := by simpa using hp 0
      have hb : b.2.1 i = s := by simpa using hp 1
      by_cases hcase : i = 0 ∧ s = 0
      · obtain ⟨rfl, rfl⟩ := hcase
        rw [show g a = _ from if_pos ha, show g b = _ from if_pos hb]
        let p' : Path (a.1, tail a.2.1) (b.1, tail b.2.1) :=
          p.map (f := fun y => (y.1, tail y.2.1)) (by fun_prop)
        refine (U.toFun_congr _ (p'.map Φ.continuous) fun t => if_pos (hp t)).trans ?_
        rw [toFun_map_eq_of_simplyConnected_snd U Φ (fun _ => 0) cubeRay p']
        congr 2
        exact U.toFun_congr _ _ fun t => hΦb _ _ ⟨⟨0, by omega⟩, .inl rfl⟩
      · have hf : ∀ y : M × Cube.boundary (Fin (d + 1)), y.2.1 i = s →
            F₀ y = f y.1 ∧ g y = 1 := fun y hy => by
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · have hs1 : s = 1 := hs.resolve_left fun h => hcase ⟨rfl, h⟩
            have h0 : ¬ y.2.1 0 = 0 := by rw [hy, hs1]; exact one_ne_zero
            exact ⟨if_neg h0, if_neg h0⟩
          · have ht : tail y.2.1 ∈ Cube.boundary (Fin d) :=
              ⟨j, hs.imp (fun h => hy.trans h) fun h => hy.trans h⟩
            refine ⟨hin y ht, ?_⟩
            simp only [g]
            split_ifs
            exacts [htrack _ _ ht, rfl]
        rw [(hf a ha).2, (hf b hb).2]
        simp only [inv_one, one_mul, mul_one, pullTransport_toFun]
        exact U.toFun_congr _ _ fun t => (hf _ (hp t)).1
  let S : C((I × (I^(Fin d))) × M, X) :=
    F'.comp ⟨fun y => (y.2, Fin.cons y.1.1 y.1.2), by fun_prop⟩
  refine ⟨{ toFun := fun y => S.curry y
            continuous_toFun := S.curry.continuous
            map_zero_left := fun v => ContinuousMap.ext fun m => ?_
            map_one_left := fun v => ContinuousMap.ext fun m => ?_
            prop' := fun t v hv => ContinuousMap.ext fun m => ?_ }⟩
  · refine (hF m ⟨Fin.cons 0 v, 0, .inl rfl⟩).trans ((if_pos rfl).trans ?_)
    exact congrArg Φ (Prod.ext (x := (m, tail (Fin.cons 0 v))) (y := (m, v)) rfl
      (funext fun i => Fin.cons_succ (α := fun _ => I) 0 v i))
  · exact (hF m ⟨Fin.cons 1 v, 0, .inr rfl⟩).trans (if_neg one_ne_zero)
  · obtain ⟨i, hi⟩ := hv
    refine (hF m ⟨Fin.cons t v, i.succ, by simpa using hi⟩).trans ((hin _ ⟨i, ?_⟩).trans ?_)
    · simpa [tail] using hi
    · exact (congrArg (fun φ : C(M, X) => φ m) (γ.2 v ⟨i, hi⟩)).symm

/-- **The first homotopy group of the space of maps** is in bijection with the gauge
transformations that fix the pulled back path transport. -/
theorem nonempty_pi_one_equiv_stabilizer [LocallyCompactSpace M] (f : C(M, X)) :
    Nonempty (π_ 1 C(M, X) f ≃
      {k : M → G // (pullTransport U f).gauge k = pullTransport U f}) := by
  -- a loop of maps is a homotopy from the map to itself
  let hom : Path f f → f.Homotopy f := fun γ =>
    { toContinuousMap := γ.toContinuousMap.uncurry
      map_zero_left := fun m => congrArg (fun φ : C(M, X) => φ m) γ.source
      map_one_left := fun m => congrArg (fun φ : C(M, X) => φ m) γ.target }
  let val : Path.Homotopic.Quotient f f → {k : M → G //
      (pullTransport U f).gauge k = pullTransport U f} :=
    Quotient.lift (fun γ => ⟨fun m => U.toFun ((hom γ).evalAt m),
      (pullTransport_eq_gauge_of_homotopy U (hom γ)).symm⟩) fun γ γ' hγ => Subtype.ext (funext
        fun m => U.map_homotopic (Path.Homotopic.map (f := ⟨fun φ : C(M, X) => φ m,
          continuous_eval_const m⟩) hγ))
  refine ⟨HomotopyGroup.pi1EquivFundamentalGroup.trans (Equiv.ofBijective val ⟨?_, ?_⟩)⟩
  · intro q q'
    induction q, q' using Quotient.inductionOn₂ with
    | _ γ γ' =>
      intro h
      obtain ⟨S, h0, h1, hends⟩ := exists_square_of_evalAt_eq hsurj hinj hπ hK e r hre (hom γ)
        (hom γ') fun m => congrFun (congrArg Subtype.val h) m
      let S' : C((I × I) × M, X) := S.comp ⟨fun y => (y.2, y.1), by fun_prop⟩
      refine Quotient.sound ⟨{ toFun := fun y => S'.curry y
                               continuous_toFun := S'.curry.continuous
                               map_zero_left := fun t => ContinuousMap.ext fun m => h0 m t
                               map_one_left := fun t => ContinuousMap.ext fun m => h1 m t
                               prop' := fun s t ht => ContinuousMap.ext fun m => ?_ }⟩
      rcases ht with rfl | rfl
      · exact (hends m s).1.trans (congrArg (fun φ : C(M, X) => φ m) γ.source).symm
      · exact (hends m s).2.trans (congrArg (fun φ : C(M, X) => φ m) γ.target).symm
  · rintro ⟨k, hk⟩
    obtain ⟨H, hH⟩ := exists_homotopy_evalAt hsurj hinj hπ hK e r hre f f k hk.symm
    let γ : Path f f :=
      ⟨H.curry, ContinuousMap.ext fun m => H.apply_zero m, ContinuousMap.ext fun m => H.apply_one m⟩
    exact ⟨⟦γ⟧, Subtype.ext (funext fun m => (U.toFun_congr _ _ fun t => rfl).trans (hH m))⟩

end Retract

end HomotopyFinite
