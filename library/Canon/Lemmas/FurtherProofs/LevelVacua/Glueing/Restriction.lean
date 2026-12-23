/-
Sewing near a curve from sewing near an extension.
-/
import Canon.Lemmas.Bordism.GlueingComparison
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ForgetPoints
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommRecoordinate
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Restriction
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Extension
import Canon.Lemmas.FurtherProofs.LevelVacua.Sewing

/-!
# Sewing near a curve with fewer points

An extension of a curve has, with smaller domains of its coordinates, only plumbed curves which
with fewer further points are plumbed from the curve.  As sections are compatible with propagation
of vacua, sections sewn near the extension are sewn near the curve.

## Main results

* `LevelVacua.IsSewnNear.of_isExtension`: sewing near the curve.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open BordismB CFT Filter Function Set Metric FarTopology.ConformalBlocks ModularFunctor

namespace LevelVacua

variable {D : LevelData} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m m' : ℕ} {j : Fin m ↪ Fin m'} {c : PointedCurve S m} {d : PointedCurve S m'}

/-- Propagation of vacua respects tensors put in at two marked points. -/
theorem IsPropagation.apply_insertPair [DecidableEq (PointIndex S m)]
    [DecidableEq (PointIndex S m')] {l : S.points → D.Label} {Φ : Module.Dual ℂ (StateSpace D l m)}
    {Φ' : Module.Dual ℂ (StateSpace D l m')} (h : IsPropagation D j l Φ Φ') {x y : S.points}
    (hxy : (Sum.inl x : PointIndex S m) ≠ Sum.inl y)
    (hxy' : (Sum.inl x : PointIndex S m') ≠ Sum.inl y)
    {u : ∀ i : PointIndex S m, D.module (pointWeight D l i)}
    {u' : ∀ i : PointIndex S m', D.module (pointWeight D l i)}
    (hl : ∀ z, u' (Sum.inl z) = u (Sum.inl z)) (hj : ∀ k, u' (Sum.inr (j k)) = u (Sum.inr k))
    (hnew : ∀ k ∉ range j, u' (Sum.inr k) = D.highestVector LabelSet.one)
    (T : D.module (pointWeight (m := m) D l (Sum.inl x)) ⊗[ℂ]
      D.module (pointWeight (m := m) D l (Sum.inl y))) :
    Φ' (insertPair hxy' u' T) = Φ (insertPair hxy u T) := by
  induction T using TensorProduct.induction_on with
  | zero =>
    exact (congrArg Φ' (map_zero (insertPair hxy' u'))).trans ((map_zero Φ').trans
      ((congrArg Φ (map_zero (insertPair hxy u))).trans (map_zero Φ)).symm)
  | tmul a b =>
    refine h _ _ (fun z => ?_) (fun k => ?_) fun k hk => ?_
    · by_cases hy : z = y
      · subst hy
        rw [Function.update_self, Function.update_self]
      · have hy1 : (Sum.inl z : PointIndex S m) ≠ Sum.inl y := fun e => hy (Sum.inl_injective e)
        have hy2 : (Sum.inl z : PointIndex S m') ≠ Sum.inl y := fun e => hy (Sum.inl_injective e)
        rw [Function.update_of_ne hy2, Function.update_of_ne hy1]
        by_cases hx : z = x
        · subst hx
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun e => hx (Sum.inl_injective e)),
            Function.update_of_ne (fun e => hx (Sum.inl_injective e))]
          exact hl z
    · rw [Function.update_of_ne Sum.inr_ne_inl, Function.update_of_ne Sum.inr_ne_inl,
        Function.update_of_ne Sum.inr_ne_inl, Function.update_of_ne Sum.inr_ne_inl]
      exact hj k
    · rw [Function.update_of_ne Sum.inr_ne_inl, Function.update_of_ne Sum.inr_ne_inl]
      exact hnew k hk
  | add a b ha hb =>
    exact (congrArg Φ' (map_add (insertPair hxy' u') a b)).trans ((map_add Φ' _ _).trans
      ((congrArg₂ (· + ·) ha hb).trans ((map_add Φ _ _).symm.trans
        (congrArg Φ (map_add (insertPair hxy u) a b)).symm)))

variable {G : S.Glueing p q g S'} {γ : SewingFamily D}

/-- Propagation of vacua respects sewing tensors. -/
theorem IsPropagation.apply_sewingTensor {l : S'.points → D.Label} {μ : D.Label}
    {Φ : Module.Dual ℂ (StateSpace D (G.label l μ) m)}
    {Φ' : Module.Dual ℂ (StateSpace D (G.label l μ) m')} (h : IsPropagation D j (G.label l μ) Φ Φ')
    {u : ∀ i, D.module (pointWeight (m := m) D (G.label l μ) i)}
    {u' : ∀ i, D.module (pointWeight (m := m') D (G.label l μ) i)}
    (hl : ∀ z, u' (Sum.inl z) = u (Sum.inl z)) (hj : ∀ k, u' (Sum.inr (j k)) = u (Sum.inr k))
    (hnew : ∀ k ∉ range j, u' (Sum.inr k) = D.highestVector LabelSet.one) (d : ℤ) :
    Φ' (sewingTensor G γ l μ d u') = Φ (sewingTensor G γ l μ d u) := by
  exact @IsPropagation.apply_insertPair _ S m m' j (Classical.decEq _) (Classical.decEq _) _
    _ _ h _ _ _ _ u u' hl hj hnew _

/-- **Sections sewn near an extension are sewn near the curve.** -/
theorem IsSewnNear.of_isExtension (hext : IsExtension j c d) (hd : d.IsAdapted g)
    (hp : ∀ x, ∃ k, d.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (hpl : ∀ e : PointedCurve S m', e.IsAdapted g →
      (∀ x, ∃ k, e.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x) →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ e', PointedCurve.IsPlumbed G e t e')
    (hsame : ∀ (t : ℝ) (c₁ c₂ : PointedCurve S' m), PointedCurve.IsPlumbed G c t c₁ →
      PointedCurve.IsPlumbed G c t c₂ → ∀ (l : S'.points → D.Label)
        (Φ : sectionSpace (MarkedSurface.Labeled.mk S' l)), Φ.1 m c₁ = Φ.1 m c₂) {ι : Type*}
    {l : ι → S'.points → D.Label} {Φ : ∀ i, sectionSpace (MarkedSurface.Labeled.mk S' (l i))}
    {Ψ : ∀ i μ, sectionSpace (MarkedSurface.Labeled.mk S (G.label (l i) μ))}
    (h : IsSewnNear G γ d l (fun i => (Φ i).1) fun i μ => (Ψ i μ).1) :
    IsSewnNear G γ c l (fun i => (Φ i).1) fun i μ => (Ψ i μ).1 := by
  classical
  obtain ⟨f, hf, hev⟩ := h
  obtain ⟨d₀, hd₀, hpt, hres⟩ := hext.exists_restriction G hd
  refine ⟨f, hf, ?_⟩
  filter_upwards [hev, hpl d₀ hd₀ (fun x => by simpa [hpt] using hp x)] with t ht ⟨d', hd'⟩
  obtain ⟨hdd, hkeep⟩ := hres t d' hd'
  intro i c' hc' u' u hu hk
  have hmeet : ∀ x, ∃ a : PointIndex S' m, d'.point (a.map id j) ∈
      connectedComponent (α := S'.surface.carrier) x := fun x => by
    obtain ⟨a, ha⟩ := c'.exists_point_mem x
    refine ⟨a, ?_⟩
    rcases a with y | k
    · rw [show d'.point (Sum.map id j (Sum.inl y)) = c'.point (Sum.inl y) from
        (d'.point_inl y).trans (c'.point_inl y).symm]
      exact ha
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hfur⟩ := hc'
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hfur'⟩ := hdd
      rw [show d'.point (Sum.map id j (Sum.inr k)) = c'.point (Sum.inr k) from
        G.bijOn_collapse.injOn (hfur' (j k)).1 (hfur k).1 ((hfur' (j k)).2.1.trans
          ((hext.2 (Sum.inr k)).1.trans (hfur k).2.1.symm))]
      exact ha
  -- the tensors for more points
  let e' : ∀ a, D.module (pointWeight (m := m') D (l i) a) :=
    fun a => match a with
      | Sum.inl y => u' (Sum.inl y)
      | Sum.inr k => Function.extend j (fun k => u' (Sum.inr k))
          (fun _ => D.highestVector LabelSet.one) k
  let e : ∀ μ a, D.module (pointWeight (m := m') D (G.label (l i) μ) a) :=
    fun μ a => match a with
      | Sum.inl x => u μ (Sum.inl x)
      | Sum.inr k => Function.extend j (fun k => u μ (Sum.inr k))
          (fun _ => D.highestVector LabelSet.one) k
  have hk' : ∀ μ k, e μ (Sum.inr k) = e' (Sum.inr k) := fun μ k => by
    show Function.extend _ _ _ k = Function.extend _ _ _ k
    simp_rw [hk]
  have hs := ht i d' hdd e' e (fun μ y x hx => hu μ y x hx) hk'
  rw [hsame t c' _ hc' (hkeep hmeet) (l i) (Φ i)]
  have hΦ : (Φ i).1 m' d' (PiTensorProduct.tprod ℂ e') =
      (Φ i).1 m (d'.keepPoints j hmeet) (PiTensorProduct.tprod ℂ u') :=
    (Φ i).2.2.1 m m' j _ _ (d'.isExtension_keepPoints j hmeet) u' e' (fun _ => rfl)
      (fun k => j.injective.extend_apply _ _ k) fun k hk => Function.extend_apply' _ _ _ hk
  refine Eq.mp (congrArg (HasSum _) hΦ) (hs.congr_fun fun a => ?_)
  have hp' := IsPropagation.apply_sewingTensor (γ := γ) ((Ψ i a.1).2.2.1 m m' j c d hext)
    (u := u a.1) (u' := e a.1) (fun _ => rfl) (fun k => j.injective.extend_apply _ _ k)
    (fun k hk => Function.extend_apply' _ _ _ hk) a.2
  exact congrArg (sewingCoefficient f a.1 t a.2 * ·) hp'.symm

end LevelVacua

end
