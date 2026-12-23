/-
Jets of sections at the vertices of a fixed map as vectors of the charts there.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.PointChart
import Canon.Lemmas.GromovWitten.VirtualClass.PolarVectorLimit

/-!
# Jets of sections at a vertex

Let a torus fix a stable map `f` to the sphere, and let covers of the degrees `μ i` end at a vertex.
A section of the pull-back of the tangent bundle of the sphere has a power series at the end of each
of these covers, and these have one constant term.  The chart of the space of stable maps at the
vertex consists of the terms of the degrees less than `μ i` and of the smoothings of the nodes at
the vertex.

## Main definitions

* `GromovWitten.IsJetSequence`: the vectors of sections and the smoothings of nodes.

## Main results

* `GromovWitten.exists_isJetSequence_polarBundle`: a vertex with a stable curve.
* `GromovWitten.exists_isJetSequence_nodeWeight`: a node between two covers.
* `GromovWitten.exists_isJetSequence_cover`: the end of one cover.
-/

open Filter Function Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

variable {g n L m : ℕ}

/-- **The vectors of sections and the smoothings of nodes** at a vertex where `L` covers of the
degrees `μ i` end.  A family `x` of `L` power series with one constant term has the vector `A x` of
the chart `V`.  It is zero if the terms of the degrees less than `μ i - r` are.  The nodes at the
vertex are smoothed in the lines `S j`: a vector `y` has the smoothings `U y`, and they are zero
exactly for the vectors `A x`.  The scalars act with the weights `k i * (μ i - l)` on the terms of
degree `l` and `e j` on the smoothings. -/
structure IsJetSequence {ι κ : Type} {w : ι → ℕ} (V : CurveBundle g n w) (μ k : Fin L → ℕ) (r : ℕ)
    (S : κ → CurveBundle g n fun _ : Unit => 1) (e : κ → ℕ)
    (A : ∀ C, (Fin L → ℕ → ℂ) →ₗ[ℂ] V.fibre C) (U : ∀ C, V.fibre C →ₗ[ℂ] ∀ j, (S j).fibre C) :
    Prop where
  jet_congr : ∀ {C x x'}, (∀ i, ∀ l < μ i, x i l = x' i l) → A C x = A C x'
  jet_eq_zero_iff : ∀ {C x}, (∀ i j, x i 0 = x j 0) → (A C x = 0 ↔ ∀ i, ∀ l < μ i - r, x i l = 0)
  exists_jet_eq_iff : ∀ {C y}, (∃ x, (∀ i j, x i 0 = x j 0) ∧ A C x = y) ↔ U C y = 0
  surjective_smoothing : ∀ C, Surjective (U C)
  jet_dilate : ∀ C t x, V.dilate C t (A C x) = A C fun i l => t ^ (k i * (μ i - l)) * x i l
  smoothing_dilate : ∀ C t y j, U C (V.dilate C t y) j = t ^ e j • U C y j
  jet_map : ∀ {C C'} (φ : RiemannSurface.Biholomorph C.carrier C'.carrier)
    (hφ : IsNodalIso C C' φ) x, V.map φ hφ (A C x) = A C' x
  smoothing_map : ∀ {C C'} (φ : RiemannSurface.Biholomorph C.carrier C'.carrier)
    (hφ : IsNodalIso C C' φ) y j, U C' (V.map φ hφ y) j = (S j).map φ hφ (U C y j)
  tendsto_jet : ∀ {C} {D : ℕ → StableNodalCurve g n} {h : ∀ k, C.carrier → (D k).carrier},
    IsNearLimit C D h → ∀ {x : ℕ → Fin L → ℕ → ℂ} {x₀}, Tendsto x atTop (𝓝 x₀) →
      V.TendsToVector h (fun k => A (D k) (x k)) (A C x₀)
  tendsto_smoothing : ∀ {C} {D : ℕ → StableNodalCurve g n} {h : ∀ k, C.carrier → (D k).carrier},
    IsNearLimit C D h → ∀ {y : ∀ k, V.fibre (D k)} {y₀}, V.TendsToVector h y y₀ →
      ∀ j, (S j).TendsToVector h (fun k => U (D k) (y k) j) (U C y₀ j)

/-- The chart at **a vertex with a stable curve**: tangent vectors at the marks smooth the nodes. -/
theorem exists_isJetSequence_polarBundle {μ k : Fin n → ℕ} (hn : 0 < n) (hμ : ∀ i, 0 < μ i)
    (hk : ∀ i, k i * μ i = m) : ∃ A U, IsJetSequence
      ((polarBundle g μ k).sum (.trivial g n fun _ : Unit => m)) μ k 0 tangentBundle k A U ∧
        ∀ C y i, U C y i = (y.1 i).1 := by
  let V := (polarBundle g μ k).sum (.trivial g n fun _ : Unit => m)
  let A (C : StableNodalCurve g n) : (Fin n → ℕ → ℂ) →ₗ[ℂ] V.fibre C :=
    { toFun := fun x => (fun i => (0, fun j => x i (j + 1)), fun _ => x ⟨0, hn⟩ 0)
      map_add' := fun x y => Prod.ext (funext fun i => Prod.ext (add_zero 0).symm rfl) rfl
      map_smul' := fun c x => Prod.ext (funext fun i => Prod.ext (smul_zero c).symm rfl) rfl }
  let U (C : StableNodalCurve g n) : V.fibre C →ₗ[ℂ] ∀ i, (tangentBundle i).fibre C :=
    { toFun := fun y i => (y.1 i).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h0 {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
      {h : ∀ k, C.carrier → (D k).carrier} (i : Fin n) :
      (tangentBundle i).TendsToVector h (fun _ => 0) 0 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
    simp
  refine ⟨A, U, ⟨fun {C x x'} hx => ?_, fun {C x} hx => ⟨fun h => ?_, fun h => ?_⟩,
    fun {C y} => ⟨?_, fun h => ?_⟩, fun _ u => ⟨(fun i => (u i, 0), 0), rfl⟩, fun C t x => ?_,
    fun _ _ _ _ => rfl, fun u hu x => ?_, fun _ _ _ _ => rfl, fun {C D h} H x x₀ hx => ?_,
    fun H _ _ hy j => ?_⟩, fun _ _ _ => rfl⟩
  · exact Prod.ext (funext fun i => Prod.ext rfl (funext fun j => hx i _ (by omega)))
      (funext fun _ => hx _ 0 (hμ _))
  · rintro i (_ | l) hl
    · exact (hx i ⟨0, hn⟩).trans (congrFun (congrArg Prod.snd h) ())
    · exact congrFun (congrArg Prod.snd (congrFun (congrArg Prod.fst h) i)) ⟨l, by omega⟩
  · exact Prod.ext (funext fun i => Prod.ext rfl (funext fun j => h i _ (by omega)))
      (funext fun _ => h _ 0 (hμ _))
  · rintro ⟨x, -, rfl⟩
    rfl
  · exact ⟨fun i l => l.casesOn (y.2 ()) fun l => if h : l < μ i - 1 then (y.1 i).2 ⟨l, h⟩ else 0,
      fun _ _ => rfl, Prod.ext (funext fun i => Prod.ext (congrFun h i).symm
        (funext fun j => dif_pos j.2)) rfl⟩
  · exact Prod.ext (funext fun i => Prod.ext ((tangentBundle i).dilate C (t ^ k i)).map_zero rfl)
      (funext fun _ => congrArg (t ^ · * x ⟨0, hn⟩ 0) (hk _).symm)
  · exact Prod.ext (funext fun i => Prod.ext ((tangentBundle i).map u hu).map_zero rfl) rfl
  · have hx' i l : Tendsto (fun k => x k i l) atTop (𝓝 (x₀ i l)) :=
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hx i) l
    exact (CurveBundle.tendsToVector_sum_iff H).2 ⟨(tendsToVector_polarBundle_iff H).2 fun i =>
      ⟨h0 i, tendsto_pi_nhds.2 fun j => hx' i _⟩,
        (CurveBundle.tendsToVector_trivial_iff H).2 (tendsto_pi_nhds.2 fun _ => hx' _ 0)⟩
  · exact ((tendsToVector_polarBundle_iff H).1 ((CurveBundle.tendsToVector_sum_iff H).1 hy).1 j).1

/-- The chart at **a node between two covers**. -/
theorem exists_isJetSequence_nodeWeight {μ k : Fin 2 → ℕ} (hμ : ∀ i, 0 < μ i)
    (hk : ∀ i, k i * μ i = m) : ∃ A U, IsJetSequence
      (.trivial g n (VertexChart.nodeWeight m (μ 0) (μ 1) (k 0) (k 1))) μ k 0
        (fun _ : Unit => .trivial g n fun _ : Unit => 1) (fun _ => k 0 + k 1) A U := by
  let A : (Fin 2 → ℕ → ℂ) →ₗ[ℂ] Fin (μ 0 - 1) ⊕ Fin (μ 1 - 1) ⊕ Unit ⊕ Unit → ℂ :=
    .pi (Sum.elim (fun j => .proj (j.1 + 1) ∘ₗ .proj 0)
      (Sum.elim (fun j => .proj (j.1 + 1) ∘ₗ .proj 1) (Sum.elim 0 fun _ => .proj 0 ∘ₗ .proj 0)))
  have hA : Continuous A := by
    refine continuous_pi fun i => ?_
    obtain j | j | j | j := i
    exacts [continuous_apply_apply 0 (j.1 + 1), continuous_apply_apply 1 (j.1 + 1),
      continuous_const, continuous_apply_apply 0 0]
  let U : (Fin (μ 0 - 1) ⊕ Fin (μ 1 - 1) ⊕ Unit ⊕ Unit → ℂ) →ₗ[ℂ] Unit → Unit → ℂ :=
    .pi fun _ => .pi fun _ => .proj (.inr (.inr (.inl ())))
  refine ⟨fun _ => A, fun _ => U, fun {C x x'} hx => ?_,
    fun {C x} hx => ⟨fun h => ?_, fun h => ?_⟩,
    fun {C y} => ⟨?_, fun h => ⟨![fun l => if h : l - 1 < μ 0 - 1 ∧ l ≠ 0 then y (.inl ⟨l - 1, h.1⟩)
      else y (.inr (.inr (.inr ()))), fun l => if h : l - 1 < μ 1 - 1 ∧ l ≠ 0 then
        y (.inr (.inl ⟨l - 1, h.1⟩)) else y (.inr (.inr (.inr ())))], ?_, ?_⟩⟩,
    fun _ u => ⟨fun _ => u () (), rfl⟩, fun C t x => ?_, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun H _ _ hx =>
      (CurveBundle.tendsToVector_trivial_iff H).2 ((hA.tendsto _).comp hx),
    fun H _ _ hy j => (CurveBundle.tendsToVector_trivial_iff H).2
      (tendsto_pi_nhds.2 fun _ => tendsto_pi_nhds.1
        ((CurveBundle.tendsToVector_trivial_iff H).1 hy) (.inr (.inr (.inl ()))))⟩
  · funext i
    obtain j | j | j | j := i
    exacts [hx 0 _ (by omega), hx 1 _ (by omega), rfl, hx 0 0 (hμ 0)]
  · have h0 : x 0 0 = 0 := congrFun h (.inr (.inr (.inr ())))
    refine Fin.forall_fin_two.2 ⟨fun l hl => ?_, fun l hl => ?_⟩ <;> obtain _ | l := l
    exacts [h0, congrFun h (.inl ⟨l, by omega⟩), (hx 1 0).trans h0,
      congrFun h (.inr (.inl ⟨l, by omega⟩))]
  · funext i
    obtain j | j | j | j := i
    exacts [h 0 _ (by omega), h 1 _ (by omega), rfl, h 0 0 (hμ 0)]
  · rintro ⟨x, -, rfl⟩
    rfl
  · simp [Fin.forall_fin_two]
  · funext i
    obtain j | j | j | j := i
    exacts [dif_pos ⟨j.2, j.1.succ_ne_zero⟩, dif_pos ⟨j.2, j.1.succ_ne_zero⟩,
      (congrFun (congrFun h ()) ()).symm, dif_neg fun h => h.2 rfl]
  · funext i
    obtain j | j | j | j := i
    exacts [rfl, rfl, mul_zero _, congrArg (t ^ · * x 0 0) (hk 0).symm]

/-- The chart at **the end of one cover**. -/
theorem exists_isJetSequence_cover (μ k : Fin 1 → ℕ) : ∃ A U, IsJetSequence
      (.trivial g n fun j : Fin (μ 0 - 1) => k 0 * (μ 0 - j)) μ k 1
        (fun j : Empty => j.elim) (fun _ => 0) A U := by
  let A : (Fin 1 → ℕ → ℂ) →ₗ[ℂ] Fin (μ 0 - 1) → ℂ := .pi fun j => .proj j.1 ∘ₗ .proj 0
  refine ⟨fun _ => A, fun _ => 0, fun hx => funext fun j => hx 0 j (by omega),
    fun _ => ⟨fun h i l hl => ?_, fun h => funext fun j => h 0 j j.2⟩,
    fun {_ y} => iff_of_true ⟨fun _ l => if h : l < μ 0 - 1 then y ⟨l, h⟩ else 0, fun _ _ => rfl,
      funext fun j => dif_pos j.2⟩ (Subsingleton.elim _ _),
    fun _ _ => ⟨0, Subsingleton.elim _ _⟩, fun _ _ _ => rfl, fun _ _ _ j => j.elim,
    fun _ _ _ => rfl, fun _ _ _ j => j.elim, fun H _ _ hx =>
      (CurveBundle.tendsToVector_trivial_iff H).2 (tendsto_pi_nhds.2 fun j =>
        tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hx 0) j), fun _ _ _ _ j => j.elim⟩
  obtain rfl := Subsingleton.elim i 0
  exact congrFun h ⟨l, hl⟩

end GromovWitten
