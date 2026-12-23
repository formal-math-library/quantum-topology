/-
The residues of converging stable maps without branch point at infinity.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.FibreTopology
import Canon.Lemmas.GromovWitten.VirtualClass.ForgetTangents
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinTailed
import Canon.Lemmas.GromovWitten.VirtualClass.ResidueLimit
import Canon.Lemmas.GromovWitten.VirtualClass.SimplePolarMap

/-!
# Residues of converging stable maps

A stable map of degree `d` without branch point at `∞` is a map with `d` simple poles on a stable
curve with spheres attached.  If such stable maps converge to another one, then the residues at the
poles converge, in the total space of the tangent lines over the moduli space of stable curves.

## Main results

* `GromovWitten.FixedMaps.StableMap.exists_tendsto_mk`: the marked domains converge.
* `GromovWitten.IsPolarJoin.exists_tendsto_residues`: the residues converge.
-/

open Function Set Filter Topology StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- The residue of a function on an isomorphic curve. -/
theorem IsResidue.map {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {f : X → ℂ} {x : X} {v : ℂ}
    (h : IsResidue f x v) (e : RiemannSurface.Biholomorph X Y) :
    IsResidue (fun y => f (e.toEquiv.symm y)) (e.toEquiv x) (curveDeriv e.toEquiv x v) := by
  set w : Y → ℂ := fun y => chartAt ℂ (e.toEquiv x) y - chartAt ℂ (e.toEquiv x) (e.toEquiv x)
  have hw : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) w (e.toEquiv x) (ContinuousLinearMap.id ℂ ℂ) := by
    have h1 : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ (e.toEquiv x)) (e.toEquiv x)
        (ContinuousLinearMap.id ℂ ℂ) :=
      hasMFDerivAt_extChartAt (I := 𝓘(ℂ)) (mem_chart_source ℂ (e.toEquiv x)) |>.congr_mfderiv
        mfderiv_extChartAt_self
    exact (HasMFDerivAt.sub h1 (hasMFDerivAt_const _ _)).congr_mfderiv (sub_zero _)
  have he := e.mdifferentiable_toFun x
  have h2 := h.tendsto_mul (hw.mdifferentiableAt.comp x he) (sub_self _)
  rw [curveDeriv_comp_at hw.mdifferentiableAt he,
    show curveDeriv w (e.toEquiv x) = ContinuousLinearMap.id ℂ ℂ from hw.mfderiv] at h2
  have h3 : Tendsto e.toEquiv.symm (𝓝[≠] e.toEquiv x) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun y hy h =>
      hy (e.toEquiv.symm_apply_eq.1 h)⟩
    have h4 : Tendsto e.toEquiv.symm (𝓝 (e.toEquiv x)) (𝓝 (e.toEquiv.symm (e.toEquiv x))) :=
      (e.mdifferentiable_invFun _).continuousAt.tendsto
    rw [Equiv.symm_apply_apply] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  refine (h2.comp h3).congr fun y => ?_
  simp [w]

namespace FixedMaps.StableMap

variable {g n d : ℕ} {q : Fin 3 → OnePoint ℂ}

/-- **The marked domains of converging stable maps** converge along an ultrafilter to the domain of
the limit, with some numbering of its fibres. -/
theorem exists_tendsto_mk (hq : Injective q) (hd : 0 < d) {α : Type*} {U : Ultrafilter α}
    {φ : α → StableMap g n d} {f : StableMap g n d}
    (hφ : Tendsto (fun a => (φ a).toModuli) U (𝓝 f.toModuli))
    {C : StableNodalCurve g (n + 3 * d)} (hC : IsFibreCurve f q C)
    {D : α → StableNodalCurve g (n + 3 * d)} (hD : ∀ᶠ a in U, IsFibreCurve (φ a) q (D a)) :
    ∃ D₀, IsFibreCurve f q D₀ ∧
      Tendsto (fun a => StableNodalCurve.Moduli.mk (D a)) U (𝓝 (.mk D₀)) := by
  by_contra h
  have h1 (σ : {σ : Equiv.Perm (Fin (n + 3 * d)) // RenumbersFibres σ}) :
      ∃ N ∈ 𝓝 (relabelMap g σ.1.symm (.mk C)),
        ¬ ∀ᶠ a in U, StableNodalCurve.Moduli.mk (D a) ∈ N := by
    by_contra! h1
    obtain ⟨E, hE⟩ := exists_mk_eq (relabelMap g σ.1.symm (.mk C))
    exact h ⟨E, hC.of_keepsMarks σ.2 (keepsMarks_iff.2 hE.symm), hE ▸ h1⟩
  choose N hN hNU using h1
  have h2 : ∀ᶠ a in U, ∃ f₁ C₁, toModuli f₁ = (φ a).toModuli ∧ IsFibreCurve f₁ q C₁ ∧
      StableNodalCurve.Moduli.mk C₁ ∈ ⋂ σ, relabelMap g σ.1.symm ⁻¹' N σ := by
    rw [nhds_toModuli_eq hq hd hC] at hφ
    exact tendsto_lift'.1 hφ _ (iInter_mem.2 fun σ =>
      (relabelMap g σ.1.symm).continuous.continuousAt (hN σ))
  have h3 : ∀ᶠ a in U, ∃ σ, StableNodalCurve.Moduli.mk (D a) ∈ N σ := by
    filter_upwards [h2, hD] with a ⟨f₁, C₁, h₁, hC₁, hO⟩ ha
    obtain ⟨σ, hσ, hk⟩ := hC₁.exists_keepsMarks ha h₁
    exact ⟨⟨σ, hσ⟩, keepsMarks_iff.1 hk ▸ mem_iInter.1 hO ⟨σ, hσ⟩⟩
  obtain ⟨σ, hσ⟩ := Ultrafilter.eventually_exists_iff.1 h3
  exact hNU σ hσ

end FixedMaps.StableMap

open FixedMaps FixedMaps.StableMap

/-- The domain of a polar map with simple poles, marked by the fibres over three regular values: the
poles, in their order, and the points over two other values. -/
theorem PolarMap.exists_isFibreMap {g d : ℕ} (P : PolarMap fun _ : Fin d => 1) (hP : P.IsStable g)
    (hd : 0 < d) {q : Fin 3 → OnePoint ℂ} (hq : Injective q) (h0 : q 0 = ∞)
    (h : ∀ i, (P.toStableMap hP).IsRegularValue (q i)) :
    ∃ (E : StableNodalCurve g (0 + 3 * d))
      (e : RiemannSurface.Biholomorph P.curve.carrier E.carrier),
      Sym2.map e.toEquiv '' P.curve.nodePairs = E.nodePairs ∧
        (∀ k, e.toEquiv (P.curve.mark k) = E.mark (Fin.castLE (by omega) k)) ∧
          IsFibreMap E q (P.toFun ∘ e.toEquiv.symm) ∧ IsFibreCurve (P.toStableMap hP) q E := by
  obtain ⟨y, hy, -, hyq⟩ := (P.toStableMap hP).exists_fibre_eq_range hd hq h
  let x : Fin 3 → Fin d → P.curve.carrier := update (fun i j => y (i, j)) 0 P.curve.mark
  have hx (i : Fin 3) : P.toFun ⁻¹' {q i} = range (x i) := by
    by_cases hi : i = 0
    · subst hi
      rw [h0, show x 0 = _ from update_self ..]
      exact Set.ext P.toFun_eq_infty_iff
    · rw [show x i = _ from update_of_ne hi ..]
      exact hyq i
  have hxi (i : Fin 3) : Injective (x i) := by
    by_cases hi : i = 0
    · subst hi
      rw [show x 0 = _ from update_self ..]
      exact P.curve.injective_mark
    · rw [show x i = _ from update_of_ne hi ..]
      exact hy.comp (Prod.mk_right_injective i)
  have hxq (i j) : P.toFun (x i j) = q i := (hx i).ge (mem_range_self j)
  have hN : (P.toStableMap hP).NumbersFibres q (uncurry x ∘ finProdFinEquiv.symm) := by
    refine ⟨hq, Injective.comp ?_ finProdFinEquiv.symm.injective,
      fun k => disjoint_left.1 (h _).2 (hxq _ _), fun i => ?_⟩
    · rintro ⟨i, j⟩ ⟨i', j'⟩ hp
      obtain rfl : i = i' := hq ((hxq i j).symm.trans ((congrArg P.toFun hp).trans (hxq i' j')))
      exact congrArg _ (hxi i hp)
    · refine (hx i).trans (congrArg range (funext fun j => ?_))
      rw [comp_apply, Equiv.symm_apply_apply]
      rfl
  have hm (i j) : hN.curve.mark (Fin.natAdd 0 (finProdFinEquiv (i, j))) = x i j :=
    (Fin.append_right (P.toStableMap hP).curve.mark _ _).trans
      (congrArg (uncurry x) (finProdFinEquiv.symm_apply_apply (i, j)))
  have hid : ∀ S : Set (Sym2 P.curve.carrier), Sym2.map (Equiv.refl _) '' S = S := fun S => by
    simp
  refine ⟨hN.curve, biholRefl _, hid _, fun k => ?_, ⟨P.mdifferentiable, P.toFun_node,
    P.finite_ncard_preimage_ne, fun i => ?_⟩, biholRefl _, hid _, fun i => i.elim0, fun i => ?_⟩
  · refine (congrFun (update_self ..) k).symm.trans ((hm 0 k).symm.trans (congrArg _ (Fin.ext ?_)))
    simp
  · exact (hx i).trans (congrArg range (funext fun j => (hm i j).symm))
  · exact (hx i).trans (congrArg range (funext fun j => (hm i j).symm))

variable {g d : ℕ}

/-- The residue of a map with simple poles, on an isomorphic curve. -/
theorem PolarMap.IsRootVector.isResidue {P : PolarMap fun _ : Fin d => 1} {k : Fin d} {t : ℂ}
    (h : P.IsRootVector k t) {E : Type*} [TopologicalSpace E] [ChartedSpace ℂ E] [RiemannSurface E]
    (e : RiemannSurface.Biholomorph P.curve.carrier E) :
    IsResidue (fun y => coordinate (P.toFun (e.toEquiv.symm y))) (e.toEquiv (P.curve.mark k))
      (curveDeriv e.toEquiv (P.curve.mark k) t) := by
  refine IsResidue.map (f := fun y => coordinate (P.toFun y)) ?_ e
  rw [isResidue_coordinate_iff (P.mdifferentiable _).continuousAt
    ((P.toFun_eq_infty_iff _).2 (mem_range_self k))]
  simpa only [PolarMap.IsRootVector, pow_one] using h

/-- The root vector at a pole on the stable curve, on an isomorphic curve. -/
theorem IsPolarJoin.curveDeriv_vector {n : ℕ} {μ : Fin n → ℕ} {C : StableNodalCurve g n}
    {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {f : C.carrier → ℂ} {P : PolarMap μ} {t : Fin n → ℂ}
    {i : C.carrier → P.curve.carrier} {j : Fin n → OnePoint ℂ → P.curve.carrier}
    (h : IsPolarJoin C x f P t i j) {k : Fin n} (hk : (x k).1 ≠ 0) {E : Type*} [TopologicalSpace E]
    [ChartedSpace ℂ E] [RiemannSurface E] (e : RiemannSurface.Biholomorph P.curve.carrier E) :
    curveDeriv e.toEquiv (P.curve.mark k) (t k) =
      curveDeriv (e.toEquiv ∘ i) (C.mark k) (x k).1 := by
  rw [h.vector_curve k hk, h.mark_curve k hk]
  exact (curveDeriv_comp_at (e.mdifferentiable_toFun _) (h.curve.1 _) _).symm

/-- **The residues of converging stable maps converge.**  Let the stable maps `P a`, which have
simple poles, tend to one without branch point at `∞`.  With some numbering of its poles this is a
map `P₀` with the following property.  If `P a` and `P₀` belong to functions on stable curves with
the residues `x a` and `x₀`, then `x a` tends to `x₀`. -/
theorem IsPolarJoin.exists_tendsto_residues (hg : 2 < 2 * g + d) (hd : 0 < d)
    {α : Type*} {U : Ultrafilter α} {P : α → PolarMap fun _ : Fin d => 1}
    {hP : ∀ a, (P a).IsStable g} {m₀ : StableMap.Moduli g 0 d}
    (hm : Tendsto (fun a => ((P a).toStableMap (hP a)).toModuli) U (𝓝 m₀))
    (hm₀ : ∞ ∉ m₀.branchPoints) {C : α → StableNodalCurve g d}
    {x : α → Fin d → ℂ × (Fin (1 - 1) → ℂ)} {f : ∀ a, (C a).carrier → ℂ}
    {t : α → Fin d → ℂ} {i : ∀ a, (C a).carrier → (P a).curve.carrier}
    {j : ∀ a, Fin d → OnePoint ℂ → (P a).curve.carrier}
    (h : ∀ a, IsPolarJoin (C a) (x a) (f a) (P a) (t a) (i a) (j a))
    (ht : ∀ a k, (P a).IsRootVector k (t a k)) :
    ∃ (P₀ : PolarMap fun _ : Fin d => 1) (hP₀ : P₀.IsStable g),
      (P₀.toStableMap hP₀).toModuli = m₀ ∧
        ∀ {C₀ : StableNodalCurve g d} {x₀ f₀ t₀ i₀ j₀}, IsPolarJoin C₀ x₀ f₀ P₀ t₀ i₀ j₀ →
          (∀ k, P₀.IsRootVector k (t₀ k)) →
            Tendsto (fun a => CurveBundle.Total.mk (C := C a)
              (V := .pi (tangentBundle (g := g))) fun k => (x a k).1) U
              (𝓝 (.mk (C := C₀) fun k => (x₀ k).1)) := by
  have hdn : d ≤ 0 + 3 * d := by omega
  obtain ⟨F, rfl⟩ := Quotient.exists_rep m₀
  obtain ⟨q, hq, h0, hqF⟩ : ∃ q : Fin 3 → OnePoint ℂ, Injective q ∧ q 0 = ∞ ∧
      ∀ i, F.IsRegularValue (q i) := by
    let u := (F.finite_not_isRegularValue.union (finite_singleton ∞)).infinite_compl.natEmbedding
    have hu (k) : F.IsRegularValue (u k) ∧ (u k : OnePoint ℂ) ≠ ∞ := by
      simpa only [mem_compl_iff, mem_union, mem_ofPred_eq, mem_singleton_iff, not_or, not_not] using
        (u k).2
    refine ⟨Fin.cons ∞ fun i : Fin 2 => u i, Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => (hu i).2 hi,
      fun i j h => Fin.ext (u.injective (Subtype.ext h))⟩, rfl,
      Fin.cases (F.isRegularValue_of_notMem_branchPoints hm₀) fun i => (hu i).1⟩
  obtain ⟨C', hC'⟩ := F.exists_isFibreCurve hd hq hqF
  obtain ⟨Φ, hΦ, key⟩ := exists_continuous_forgetTangents hg hdn
  have hev : ∀ᶠ a in U, ∃ Z : Σ E : StableNodalCurve g (0 + 3 * d),
      (E.carrier → OnePoint ℂ) × (Fin d → ℂ), IsFibreMap Z.1 q Z.2.1 ∧
        IsFibreCurve ((P a).toStableMap (hP a)) q Z.1 ∧
          (∀ k, IsResidue (fun y => coordinate (Z.2.1 y)) (Z.1.mark (Fin.castLE hdn k)) (Z.2.2 k)) ∧
            Φ (.mk (V := .pi fun k => tangentBundle (Fin.castLE hdn k)) (C := Z.1) Z.2.2) =
              .mk (V := .pi fun k => tangentBundle k) (C := C a) fun k => (x a k).1 := by
    have h1 := hm
    rw [show (⟦F⟧ : StableMap.Moduli g 0 d) = F.toModuli from rfl, nhds_toModuli_eq hq hd hC'] at h1
    refine (tendsto_lift'.1 h1 _ univ_mem).mono fun a ⟨f₁, C₁, hf₁, hC₁, _⟩ => ?_
    obtain ⟨E, e, he, hem, hE, hE'⟩ := (P a).exists_isFibreMap (hP a) hd hq h0 fun i =>
      (hC₁.of_toModuli_eq hf₁).isRegularValue i
    refine ⟨⟨E, _, fun k => curveDeriv e.toEquiv ((P a).curve.mark k) (t a k)⟩, hE, hE',
      fun k => hem k ▸ (ht a k).isResidue e, key he hem (h a).isTailed
        (fun k hk => (h a).curveDeriv_vector hk e) fun k hk => hk⟩
  have : Nonempty (Σ E : StableNodalCurve g (0 + 3 * d), (E.carrier → OnePoint ℂ) × (Fin d → ℂ)) :=
    ⟨⟨C', fun _ => ∞, 0⟩⟩
  obtain ⟨Z, hZ⟩ := Filter.skolem.1 hev
  obtain ⟨D₀, hD₀, hlim⟩ := exists_tendsto_mk hq hd hm hC' (hZ.mono fun a ha => ha.2.1)
  obtain ⟨e₀, he₀, -, hφ₀⟩ := hD₀.exists_isFibreMap
  obtain ⟨P₀, hP₀, e₁, he₁, hm₁⟩ := F.exists_polarMap hm₀
    (x := fun k => e₀.toEquiv (D₀.mark (Fin.castLE hdn k)))
    (e₀.toEquiv.injective.comp (D₀.injective_mark.comp (Fin.castLE_injective _))) (by
      have h1 := congrArg (e₀.toEquiv '' ·) (hφ₀.preimage_eq 0)
      simp only [preimage_comp, image_preimage_eq _ e₀.toEquiv.surjective, h0, ← range_comp] at h1
      refine h1.trans (congrArg range (funext fun k => congrArg (fun l => e₀.toEquiv (D₀.mark l))
        (Fin.ext ?_)))
      simp)
  refine ⟨P₀, hP₀, toModuli_eq_iff.2 ⟨e₁, he₁⟩, fun {C₀ x₀ f₀ t₀ i₀ j₀} hJ ht₀ => ?_⟩
  let e := biholTrans e₁ (biholSymm e₀)
  have he : Sym2.map e.toEquiv '' P₀.curve.nodePairs = D₀.nodePairs := by
    refine (Sym2.map.injective e₀.toEquiv.injective).image_injective ?_
    rw [he₀, ← he₁.1, ← image_comp]
    refine congrArg (· '' _) (funext fun z => ?_)
    rw [comp_apply, Sym2.map_map]
    exact congrArg (Sym2.map · z) (funext fun x => e₀.toEquiv.apply_symm_apply _)
  have hem (k) : e.toEquiv (P₀.curve.mark k) = D₀.mark (Fin.castLE hdn k) :=
    (congrArg e₀.toEquiv.symm (hm₁ k)).trans (e₀.toEquiv.symm_apply_apply _)
  have hf : (fun y => coordinate (P₀.toFun (e.toEquiv.symm y))) =
      fun y => coordinate ((F.toFun ∘ e₀.toEquiv) y) := funext fun y => congrArg coordinate <|
    (he₁.2.2 _).symm.trans (congrArg F.toFun (e₁.toEquiv.apply_symm_apply _))
  have h2 := hφ₀.tendsto_residue (hZ.mono fun a ha => ha.1) hq h0 hd hlim (Fin.castLE hdn)
    (hZ.mono fun a ha => ha.2.2.1) fun k => hem k ▸ hf ▸ (ht₀ k).isResidue e
  have h3 := (hΦ.tendsto _).comp h2
  rw [key he hem hJ.isTailed (fun k hk => hJ.curveDeriv_vector hk e) fun k hk => hk] at h3
  exact h3.congr' (hZ.mono fun a ha => ha.2.2.2)

end GromovWitten
