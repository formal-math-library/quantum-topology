/-
Glueings at disjoint pairs of points commute on sections.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommPlumbed
import Canon.Lemmas.FurtherProofs.LevelVacua.Factorisation.Compatible
import Canon.Lemmas.FurtherProofs.LevelVacua.Glueing.Assembly
import Canon.Lemmas.FurtherProofs.LevelVacua.Glueing.CommFlat
import Canon.Lemmas.FurtherProofs.LevelVacua.Glueing.CommRegroup
import Canon.Lemmas.FurtherProofs.LevelVacua.Glueing.CommRelabel
import Canon.Lemmas.FurtherProofs.LevelVacua.Glueing.CommUniform
import Canon.Lemmas.FurtherProofs.LevelVacua.Morphisms.SectionImage
import Canon.Lemmas.FurtherProofs.LevelVacua.Sewing
import Canon.Lemmas.FurtherProofs.LevelVacua.Spheres.Sections
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.Evaluation
import Canon.Lemmas.FurtherProofs.LevelVacua.Union.Equiv
import Canon.Lemmas.FurtherProofs.LevelVacua.VacuaFunctor

/-!
# Commuting glueings

On a curve plumbed in both orders along `(s, t) = (x ^ κ, x)` the two ways to sew a section have
one asymptotic expansion, which for almost all `κ` determines the section.  So the two
decompositions of the sections of the twice glued surface differ by a map which is the identity.

## Main results

* `LevelVacua.isSectionImage_sewing_comm`: the law.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open BordismB BordismB.MarkedSurface CFT ModularFunctor CategoryTheory Metric Set Filter
open Asymptotics FarTopology.ConformalBlocks

namespace LevelVacua

variable {D : LevelData} {S S₁ S₂ S₁₂ : MarkedSurface} {m : ℕ}
  {p q a b : S.points} {a₁ b₁ : S₁.points} {p₂ q₂ : S₂.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
  {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}
  {G₁ : S.Glueing p q c S₁} {G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂} {G₂ : S.Glueing a b d S₂}
  {G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂} {γ : SewingFamily D} {k : PointedCurve S m}
  {E₁ : ∀ l : S₁.points → D.Label,
    sectionSpace (Labeled.mk S₁ l) ≃ₗ[ℂ] ∀ μ, sectionSpace (Labeled.mk S (G₁.label l μ))}
  {E₁₂ : ∀ l : S₁₂.points → D.Label,
    sectionSpace (Labeled.mk S₁₂ l) ≃ₗ[ℂ] ∀ ν, sectionSpace (Labeled.mk S₁ (G₁₂.label l ν))}
  {E₂ : ∀ l : S₂.points → D.Label,
    sectionSpace (Labeled.mk S₂ l) ≃ₗ[ℂ] ∀ ν, sectionSpace (Labeled.mk S (G₂.label l ν))}
  {E₂₁ : ∀ l : S₁₂.points → D.Label,
    sectionSpace (Labeled.mk S₁₂ l) ≃ₗ[ℂ] ∀ μ, sectionSpace (Labeled.mk S₂ (G₂₁.label l μ))}
  {k₁ : ℝ → PointedCurve S₁ m} {h₁ : ℂ → ℂ} {h₁₂ : ℝ → ℂ → ℂ} {s₁ t₁ B : ℝ}
  {k₂ : ℝ → PointedCurve S₂ m} {h₂ : ℂ → ℂ} {h₂₁ : ℝ → ℂ → ℂ} {s₂ t₂ B₂ : ℝ}
  {l : S₁₂.points → D.Label}

namespace IsUniformSewing

/-- **One expansion serves both orders**: for sections whose decompositions correspond, the values
at curves plumbed in both orders, each times the factors of the other order, agree to all
orders. -/
theorem isBigO_sub_of_comm (hU : IsUniformSewing G₁ G₁₂ γ k E₁ E₁₂ k₁ h₁ h₁₂ s₁ t₁ B)
    (hU₂ : IsUniformSewing G₂ G₂₁ γ k E₂ E₂₁ k₂ h₂ h₂₁ s₂ t₂ B₂)
    (hcomm : MarkedSurface.Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁)
    (hlab : ∀ ν μ x, G₂.label (G₂₁.label l μ) ν x = G₁.label (G₁₂.label l ν) μ x)
    {Φ Φ' : sectionSpace (Labeled.mk S₁₂ l)}
    (hrel : ∀ ν μ v, (E₂ _ (E₂₁ l Φ' μ) ν).1 m k v =
      (E₁ _ (E₁₂ l Φ ν) μ).1 m k (relabelTensor (hlab ν μ) v)) {κ : ℝ} (hκ : 0 < κ)
    (C : ℝ → PointedCurve S₁₂ m)
    (hC : ∀ᶠ x in 𝓝[>] (0 : ℝ), PointedCurve.IsPlumbed G₁₂ (k₁ (x ^ κ)) x (C x))
    (hC₂ : ∀ᶠ x in 𝓝[>] (0 : ℝ), PointedCurve.IsPlumbed G₂₁ (k₂ x) (x ^ κ) (C x))
    (u' : ∀ i, D.module (pointWeight (m := m) D l i)) (n : ℕ) :
    (fun x => h₂₁ x ((x ^ κ : ℝ) : ℂ) * h₂ (x : ℂ) * Φ.1 m (C x) (PiTensorProduct.tprod ℂ u') -
      h₁₂ (x ^ κ) (x : ℂ) * h₁ ((x ^ κ : ℝ) : ℂ) * Φ'.1 m (C x) (PiTensorProduct.tprod ℂ u'))
      =O[𝓝[>] 0] fun x : ℝ => x ^ n := by
  classical
  obtain ⟨u₁, hu₁, hu₁'⟩ := exists_compatible_tensor G₁₂ l u'
  choose u hu hu' using fun ν => exists_compatible_tensor G₁ (G₁₂.label l ν) (u₁ ν)
  obtain ⟨u₂, hu₂, hu₂'⟩ := exists_compatible_tensor G₂₁ l u'
  choose v hv hv' using fun μ => exists_compatible_tensor G₂ (G₂₁.label l μ) (u₂ μ)
  have hcoef : ∀ i j, doubleCoefficient G₂ G₂₁ hcomm.collapse_p hcomm.collapse_q γ l k
        (fun μ ν => (E₂ _ (E₂₁ l Φ' μ) ν).1) v i j =
      doubleCoefficient G₁ G₁₂ hcomm.collapse_a hcomm.collapse_b γ l k
        (fun ν μ => (E₁ _ (E₁₂ l Φ ν) μ).1) u j i := fun i j => by
    have hoff := moduleCast_eq_of_isUnder hcomm.collapse_a hcomm.collapse_b hcomm.collapse_comp
      (hlab j.1 i.1) ⟨hu₁ j.1, hu₁' j.1⟩ ⟨hu j.1 i.1, hu' j.1 i.1⟩ ⟨hu₂ i.1, hu₂' i.1⟩
      ⟨hv i.1 j.1, hv' i.1 j.1⟩
    exact (hrel _ _ _).trans (congrArg _ (relabelTensor_doubleTensor hcomm.collapse_a
      hcomm.collapse_b hcomm.collapse_p hcomm.collapse_q (hlab j.1 i.1) hoff _ _))
  have hfin : {z : (D.Label × ℕ) × D.Label × ℕ |
      1 * sewingExponent z.1 + κ * sewingExponent z.2 < (n : ℝ)}.Finite :=
    ((finite_setOf_mul_sewingExponent_lt one_pos n).prod
      (finite_setOf_mul_sewingExponent_lt hκ n)).subset fun z hz =>
      ⟨lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hκ.le (sewingExponent_nonneg _))) hz,
        lt_of_le_of_lt (le_add_of_nonneg_left (mul_nonneg zero_le_one
          (sewingExponent_nonneg _))) hz⟩
  have hexp₁ := hU.isBigO_sub_sum hcomm.collapse_a hcomm.collapse_b l Φ
    (fun ν => ⟨hu₁ ν, hu₁' ν⟩) (fun ν μ => ⟨hu ν μ, hu' ν μ⟩) one_pos hκ C
    (hC.mono fun x hx => by rwa [Real.rpow_one]) n hfin.toFinset fun z => hfin.mem_toFinset
  have hexp₂ := hU₂.isBigO_sub_sum hcomm.collapse_p hcomm.collapse_q l Φ'
    (fun μ => ⟨hu₂ μ, hu₂' μ⟩) (fun μ ν => ⟨hv μ ν, hv' μ ν⟩) hκ one_pos C
    (hC₂.mono fun x hx => by rwa [Real.rpow_one]) n
    (hfin.toFinset.map (Equiv.prodComm _ _).toEmbedding) fun z => by
      rw [Finset.mem_map_equiv, Set.Finite.mem_toFinset]
      simp [add_comm]
  simp only [Finset.sum_map, Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.fst_swap,
    Prod.snd_swap, hcoef, Real.rpow_one, add_comm (κ * sewingExponent _)] at hexp₂
  simp only [Real.rpow_one] at hexp₁
  have hP := hU.tendsto_factor one_pos hκ
  have hQ := hU₂.tendsto_factor hκ one_pos
  simp only [Real.rpow_one] at hP hQ
  refine (((hP.mul hQ).isBigO_one ℝ).mul (hexp₁.sub hexp₂)).congr' ?_
    (Eventually.of_forall fun x => by simp [Real.rpow_natCast])
  filter_upwards [hP.eventually_ne one_ne_zero, hQ.eventually_ne one_ne_zero] with x hx hy
  rw [sub_sub_sub_cancel_right]
  generalize h₁₂ (x ^ κ) (x : ℂ) * h₁ ((x ^ κ : ℝ) : ℂ) = X at hx ⊢
  generalize h₂₁ x ((x ^ κ : ℝ) : ℂ) * h₂ (x : ℂ) = Y at hy ⊢
  field_simp

/-- **The difference of the two decompositions is the identity.** -/
theorem eq_one_of_comm (hU : IsUniformSewing G₁ G₁₂ γ k E₁ E₁₂ k₁ h₁ h₁₂ s₁ t₁ B)
    (hU₂ : IsUniformSewing G₂ G₂₁ γ k E₂ E₂₁ k₂ h₂ h₂₁ s₂ t₂ B₂)
    (hcomm : MarkedSurface.Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁)
    (hsep : PointedCurve.PairsSeparated k a b p q)
    (hlab : ∀ ν μ x, G₂.label (G₂₁.label l μ) ν x = G₁.label (G₁₂.label l ν) μ x)
    (A : Module.End ℂ (sectionSpace (Labeled.mk S₁₂ l)))
    (hA : ∀ Φ ν μ v, (E₂ _ (E₂₁ l (A Φ) μ) ν).1 m k v =
      (E₁ _ (E₁₂ l Φ ν) μ).1 m k (relabelTensor (hlab ν μ) v)) : A = 1 := by
  classical
  obtain ⟨κ, hκ, hκsep⟩ := exists_sewingExponent_eq D
  have hκlim : Tendsto (fun x : ℝ => x ^ κ) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa [Real.zero_rpow hκ.ne'] using
        ((Real.continuous_rpow_const hκ.le).tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_of_mem self_mem_nhdsWithin fun x hx => Real.rpow_pos_of_pos hx _⟩
  obtain ⟨d₀, -⟩ := hU.plumbed' _ ⟨half_pos hU.pos, half_lt_self hU.pos⟩ _
    ⟨half_pos hU.pos', half_lt_self hU.pos'⟩
  have hex : ∀ x : ℝ, ∃ c' : PointedCurve S₁₂ m, x ∈ Ioo 0 t₁ ∧ x ∈ Ioo 0 s₂ ∧
      x ^ κ ∈ Ioo 0 s₁ ∧ x ^ κ ∈ Ioo 0 t₂ → PointedCurve.IsPlumbed G₁₂ (k₁ (x ^ κ)) x c' ∧
        PointedCurve.IsPlumbed G₂₁ (k₂ x) (x ^ κ) c' := fun x => by
    by_cases hx : x ∈ Ioo 0 t₁ ∧ x ∈ Ioo 0 s₂ ∧ x ^ κ ∈ Ioo 0 s₁ ∧ x ^ κ ∈ Ioo 0 t₂
    · obtain ⟨hxt, hxs, hκs, -⟩ := hx
      obtain ⟨c₀, hc₀⟩ := hU.plumbed' _ hκs _ hxt
      obtain ⟨c', h'⟩ := PointedCurve.exists_doublyPlumbed hcomm hsep (hU.plumbed _ hκs)
        (hU₂.plumbed _ hxs) (hU.lift _ hκs a₁ a hcomm.collapse_a)
        (hU.lift _ hκs b₁ b hcomm.collapse_b) (hU₂.lift _ hxs p₂ p hcomm.collapse_p)
        (hU₂.lift _ hxs q₂ q hcomm.collapse_q) hc₀
      exact ⟨c', fun _ => h'⟩
    · exact ⟨d₀, fun h => absurd h hx⟩
  choose C hC using hex
  have hgood : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 t₁ ∧ x ∈ Ioo 0 s₂ ∧ x ^ κ ∈ Ioo 0 s₁ ∧
      x ^ κ ∈ Ioo 0 t₂ := by
    filter_upwards [Ioo_mem_nhdsGT hU.pos', Ioo_mem_nhdsGT hU₂.pos,
      hκlim.eventually (Ioo_mem_nhdsGT hU.pos), hκlim.eventually (Ioo_mem_nhdsGT hU₂.pos')]
      with x h₁ h₂ h₃ h₄ using ⟨h₁, h₂, h₃, h₄⟩
  have hP : Tendsto (fun x => h₁₂ (x ^ κ) (x : ℂ) * h₁ ((x ^ κ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.rpow_one] using hU.tendsto_factor one_pos hκ
  have hQ : Tendsto (fun x => h₂₁ x ((x ^ κ : ℝ) : ℂ) * h₂ (x : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.rpow_one] using hU₂.tendsto_factor hκ one_pos
  let V : (∀ i, D.module (pointWeight (m := m) D l i)) → ℝ →
      sectionSpace (Labeled.mk S₁₂ l) →ₗ[ℂ] ℂ := fun u' x =>
    { toFun := fun Φ => Φ.1 m (C x) (PiTensorProduct.tprod ℂ u')
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : FiniteDimensional ℂ (sectionSpace (Labeled.mk S₁₂ l)) :=
    finiteDimensional_sectionSpace d₀ (bijective_vacuumValue D _ d₀)
  refine eq_one_of_flat A V _ _ hQ hP (fun u' Φ => ?_) (fun u' Φ n => ?_) fun Φ hflat => ?_
  · obtain ⟨u₁, hu₁, hu₁'⟩ := exists_compatible_tensor G₁₂ l u'
    choose u hu hu' using fun ν => exists_compatible_tensor G₁ (G₁₂.label l ν) (u₁ ν)
    have hexp := hU.isBigO_sub_sum hcomm.collapse_a hcomm.collapse_b l Φ
      (fun ν => ⟨hu₁ ν, hu₁' ν⟩) (fun ν μ => ⟨hu ν μ, hu' ν μ⟩) one_pos hκ C
      (hgood.mono fun x hx => by rw [Real.rpow_one]; exact (hC x hx).1) 0 ∅ fun z => by
        simp only [Finset.notMem_empty, false_iff, not_lt, one_mul]
        exact add_nonneg (sewingExponent_nonneg _) (mul_nonneg hκ.le (sewingExponent_nonneg _))
    simp only [Finset.sum_empty, sub_zero, Real.rpow_one, Real.rpow_zero] at hexp
    refine ((hP.isBigO_one ℝ).mul hexp).congr' ?_ (Eventually.of_forall fun x => one_mul _)
    filter_upwards [hP.eventually_ne one_ne_zero] with x hx
    exact mul_div_cancel₀ _ hx
  · exact hU.isBigO_sub_of_comm hU₂ hcomm hlab (hA Φ) hκ C (hgood.mono fun x hx => (hC x hx).1)
      (hgood.mono fun x hx => (hC x hx).2) u' n
  · obtain ⟨x, ⟨hxt, hxs, hκs, hκt⟩, hne⟩ := (hgood.and (hP.eventually_ne one_ne_zero)).exists
    refine (bijective_vacuumValue D l (C x)).1 (Subtype.ext ?_)
    refine PiTensorProduct.ext (MultilinearMap.ext fun u' => ?_)
    obtain ⟨u₁, hu₁, hu₁'⟩ := exists_compatible_tensor G₁₂ l u'
    choose u hu hu' using fun ν => exists_compatible_tensor G₁ (G₁₂.label l ν) (u₁ ν)
    exact hU.eq_zero_of_flat hcomm.collapse_a hcomm.collapse_b l Φ (fun ν => ⟨hu₁ ν, hu₁' ν⟩)
      (fun ν μ => ⟨hu ν μ, hu' ν μ⟩) hκ hκsep C (hgood.mono fun x hx => (hC x hx).1)
      (hflat u') hxt hκs (left_ne_zero_of_mul hne) (hC x ⟨hxt, hxs, hκs, hκt⟩).1

end IsUniformSewing

/-- **The sewing isomorphisms of glueings at disjoint pairs of points commute.** -/
theorem isSectionImage_sewing_comm (γ : SewingFamily D)
    (hγ : ∀ a, IsSewingElements D a (LabelSet.dual a) (γ a))
    (E : ∀ {S S' : MarkedSurface} {p q : S.points}
      {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      (G : S.Glueing p q g S') (l : S'.points → D.Label),
      sectionSpace (Labeled.mk S' l) ≃ₗ[ℂ] ∀ μ, sectionSpace (Labeled.mk S (G.label l μ)))
    (hE : ∀ {S S' : MarkedSurface} {p q : S.points}
      {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      (G : S.Glueing p q g S') (m : ℕ) (c : PointedCurve S m), c.IsAdapted g →
      IsSewnNear G γ c (fun i : Σ l, sectionSpace (Labeled.mk S' l) => i.1)
        (fun i => i.2.1) fun i μ => (E G i.1 i.2 μ).1) (G₁ : S.Glueing p q c S₁)
    (G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂) (G₂ : S.Glueing a b d S₂) (G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂)
    (l : S₁₂.points → D.Label)
    (ι : ∀ μ ν, Labeled.mk S (G₁.label (G₁₂.label l ν) μ) ⟶
      Labeled.mk S (G₂.label (G₂₁.label l μ) ν)) (hι : ∀ μ ν, (ι μ ν).toMorphism = Morphism.id S)
    (ha : G₁.collapse a₁ = a) (hb : G₁.collapse b₁ = b) (hp : G₂.collapse p₂ = p)
    (hq : G₂.collapse q₂ = q)
    (hG : ∀ y ∉ Set.range G₁₂.seam, G₁₂.collapse y ∉ Set.range G₁.seam →
      G₁.collapse (G₁₂.collapse y) = G₂.collapse (G₂₁.collapse y))
    (Φ₀ : sectionSpace (Labeled.mk S₁₂ l)) (μ₀ ν₀ : D.Label) :
    IsSectionImage (ι μ₀ ν₀) (E G₁ (G₁₂.label l ν₀) (E G₁₂ l Φ₀ ν₀) μ₀)
      (E G₂ (G₂₁.label l μ₀) (E G₂₁ l Φ₀ μ₀) ν₀) := by
  classical
  have : Fintype D.Label := Fintype.ofFinite _
  have hcomm : MarkedSurface.Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁ := ⟨ha, hb, hp, hq, hG⟩
  obtain ⟨m, k, r, hkc, hkd, hx, hdisj, hr⟩ := exists_commCurve hcomm
  -- relabelling of sections
  have hlab : ∀ ν μ x, G₂.label (G₂₁.label l μ) ν x = G₁.label (G₁₂.label l ν) μ x :=
    fun ν μ => label_eq_of_id (ι μ ν) (hι μ ν)
  have hI : ∀ ν μ, ∃ I : sectionSpace (Labeled.mk S (G₁.label (G₁₂.label l ν) μ)) →ₗ[ℂ]
      sectionSpace (Labeled.mk S (G₂.label (G₂₁.label l μ) ν)),
      ∀ Ψ, IsSectionImage (ι μ ν) Ψ (I Ψ) := fun ν μ =>
    ⟨{ toFun := fun Ψ => (existsUnique_isSectionImage (ι μ ν) Ψ).exists.choose
       map_add' := fun Ψ Ψ' => (existsUnique_isSectionImage (ι μ ν) _).unique
         (existsUnique_isSectionImage (ι μ ν) _).exists.choose_spec
         (IsSectionImage.add (existsUnique_isSectionImage (ι μ ν) Ψ).exists.choose_spec
           (existsUnique_isSectionImage (ι μ ν) Ψ').exists.choose_spec)
       map_smul' := fun r Ψ => (existsUnique_isSectionImage (ι μ ν) _).unique
         (existsUnique_isSectionImage (ι μ ν) _).exists.choose_spec
         (IsSectionImage.smul (existsUnique_isSectionImage (ι μ ν) Ψ).exists.choose_spec r) },
      fun Ψ => (existsUnique_isSectionImage (ι μ ν) Ψ).exists.choose_spec⟩
  choose I hI using hI
  have hexp : letI := k.complexStructure.chartedSpace
      ∃ L Λ, IsFrameExponent S.surface S.lagrangian L Λ := by
    obtain ⟨Λ, hΛ⟩ := exists_isFrameExponent k.complexStructure
      (Morphism.id S).isotopyClass
    exact ⟨S.lagrangian, Λ, by rwa [show Morphism.push (Morphism.id S).isotopyClass S.lagrangian =
      S.lagrangian from Morphism.push_oneClass _] at hΛ⟩
  have hσ : ∀ ν μ Ψ v, (I ν μ Ψ).1 m k v = Ψ.1 m k (relabelTensor (hlab ν μ) v) := fun ν μ Ψ v =>
    (hI ν μ Ψ).apply_of_id (hι μ ν) k hexp v
  -- the difference of the decompositions
  let A : Module.End ℂ (sectionSpace (Labeled.mk S₁₂ l)) :=
    (E G₂₁ l).symm.toLinearMap ∘ₗ LinearMap.pi fun μ =>
      (E G₂ (G₂₁.label l μ)).symm.toLinearMap ∘ₗ LinearMap.pi fun ν =>
        I ν μ ∘ₗ LinearMap.proj μ ∘ₗ (E G₁ (G₁₂.label l ν)).toLinearMap ∘ₗ
          LinearMap.proj ν ∘ₗ (E G₁₂ l).toLinearMap
  have hA : ∀ Φ ν μ, E G₂ (G₂₁.label l μ) (E G₂₁ l (A Φ) μ) ν =
      I ν μ (E G₁ (G₁₂.label l ν) (E G₁₂ l Φ ν) μ) := fun Φ ν μ => by
    simp [A]
  suffices h1 : A = 1 by
    have := hA Φ₀ ν₀ μ₀
    rw [h1, Module.End.one_apply] at this
    rw [this]
    exact hI _ _ _
  -- both orders sew on uniform ranges
  obtain ⟨k₁, h₁, h₁₂, s₁, t₁, B, hU⟩ := exists_isUniformSewing hcomm γ hγ k hkc hkd hx hdisj hr
    (fun l => E G₁ l) (fun l => E G₁₂ l) (hE G₁ m k hkc) fun k' hk' => hE G₁₂ m k' hk'
  obtain ⟨k₂, h₂, h₂₁, s₂, t₂, B₂, hU₂⟩ := exists_isUniformSewing hcomm.symm γ hγ k hkd hkc hx
    hdisj hr (fun l => E G₂ l) (fun l => E G₂₁ l) (hE G₂ m k hkd) fun k' hk' => hE G₂₁ m k' hk'
  obtain ⟨hap, haq⟩ := Glueing.ne_left_and_ne_right G₁ ha
  obtain ⟨hbp, hbq⟩ := Glueing.ne_left_and_ne_right G₁ hb
  have hsep : PointedCurve.PairsSeparated k a b p q :=
    ⟨hdisj (fun e => hap (Sum.inl_injective e)), hdisj (fun e => haq (Sum.inl_injective e)),
      hdisj (fun e => hbp (Sum.inl_injective e)), hdisj (fun e => hbq (Sum.inl_injective e))⟩
  exact hU.eq_one_of_comm hU₂ hcomm hsep hlab A fun Φ ν μ v => by rw [hA, hσ]

end LevelVacua

end
