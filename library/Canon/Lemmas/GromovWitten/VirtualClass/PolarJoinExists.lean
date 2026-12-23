/-
Functions with polar parts on stable curves give polar maps.
-/
import Canon.Lemmas.GromovWitten.BranchMap.PolarBundle
import Canon.Lemmas.GromovWitten.FixedMaps.Existence
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoin
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinIso
import Canon.Lemmas.GromovWitten.VirtualClass.PoleExtension
import Canon.Lemmas.GromovWitten.VirtualClass.PolynomialMap
import Canon.Lemmas.GromovWitten.VirtualClass.RootCriterion
import Canon.Lemmas.GromovWitten.VirtualClass.SpherePattern
import Canon.Lemmas.RiemannSurface.InjectiveMaps
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Orders

/-!
# Polar maps from functions with polar parts

A function with given polar parts on a stable curve, joined with a sphere at every mark where the
number of the polar part is zero, is a stable polar map.

## Main results

* `GromovWitten.exists_isPolarJoin`
-/

open Function Set Filter Topology StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  sigmaChartedSpace riemannSurface_sigma

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {μ : Fin n → ℕ}

/-- The polynomial on the sphere at a mark: that of the polar part plus the value at the mark. -/
private theorem exists_polynomial {d : ℕ} (hd : 0 < d) (a : Fin (d - 1) → ℂ) (c : ℂ) :
    ∃ Q : Polynomial ℂ, Q.Monic ∧ Q.natDegree = d ∧
      ∀ w, Q.eval w = (polarPolynomial d a).eval w + c :=
  ⟨polarPolynomial d a + .C c, (monic_polarPolynomial a).add_of_left
    (Polynomial.degree_C_le.trans_lt (Polynomial.natDegree_pos_iff_degree_pos.1
      (by rwa [natDegree_polarPolynomial]))),
    by rw [Polynomial.natDegree_add_C, natDegree_polarPolynomial], fun w => by simp⟩

variable {N : ℕ} {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ}

/-- **Functions with polar parts give polar maps.** -/
theorem exists_isPolarJoin (hz : IsMarkCoordinates N z) (hμ : ∀ i, 0 < μ i)
    {C : StableNodalCurve g n} {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {f : C.carrier → ℂ}
    (hf : IsPolarFunction C (polarParts x (z C)) f) :
    ∃ (P : PolarMap μ) (t : Fin n → ℂ) (i : C.carrier → P.curve.carrier)
      (j : Fin n → OnePoint ℂ → P.curve.carrier), P.IsStable g ∧ (∀ k, P.IsRootVector k (t k)) ∧
        IsPolarJoin C x f P t i j := by
  classical
  have hp := hf.hasMarkPoles_polarParts hμ (hz.order_mark C)
  let K : Type := {k // (x k).1 = 0}
  obtain ⟨B, β, hB, hβ⟩ := FixedMaps.exists_markedSphere le_rfl
    (t := ![((0 : ℂ) : OnePoint ℂ), ∞, ((1 : ℂ) : OnePoint ℂ)]) fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
  obtain ⟨r, leg, hpat, hleg₁, hleg₂, hleg₃⟩ := exists_isGluingPattern_spheres g
    (m := fun k : K => k.1) Subtype.val_injective
  let Cs : ∀ v : Option K, StableNodalCurve (joinGenus g v) (joinPoints n v) := fun v =>
    Option.rec (motive := fun v => StableNodalCurve (joinGenus g v) (joinPoints n v)) C
      (fun _ => B) v
  obtain ⟨D, -, i, hi, hb, hn, hm⟩ := exists_isGluing hpat Cs
  obtain ⟨E, hE⟩ := exists_biholomorph_of_bijective
    (mdifferentiable_of_comp_sigmaMk fun p => (hi p).1)
    (isOpenEmbedding_of_partition (fun p => (hi p).2) hb.1) hb
  set i₀ : C.carrier → D.carrier := i none
  set j : K → OnePoint ℂ → D.carrier := fun k => i (some k) ∘ β.toEquiv with hj
  choose Q hQ hQd hQe using fun k : K => exists_polynomial (hμ k) (x k).2 (f (C.mark k))
  have hneg (k) (hk : (x k).1 ≠ 0) : RiemannSurface.order f (C.mark k) < 0 := by
    rw [hp.order_mark k hk]
    exact_mod_cast (by have := hμ k; omega : -(μ k : ℤ) < 0)
  -- the map
  set S : Set C.carrier := C.mark '' {k | (x k).1 ≠ 0}
  obtain ⟨F, hF, hFc, hFs⟩ : ∃ F : D.carrier → OnePoint ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧
      (∀ y, F (i₀ y) = withPoles S f y) ∧
        ∀ k w, F (j k w) = OnePoint.map (fun z => (Q k).eval z) w := by
    let G : (Σ v, (Cs v).carrier) → OnePoint ℂ := fun q =>
      Option.rec (motive := fun v => (Cs v).carrier → OnePoint ℂ) (withPoles S f)
        (fun k y => OnePoint.map (fun z => (Q k).eval z) (β.toEquiv.symm y)) q.1 q.2
    have hG (q : Σ v, (Cs v).carrier) : (G ∘ E.toEquiv.symm) (i q.1 q.2) = G q :=
      congrArg G (E.toEquiv.symm_apply_eq.2 (congrFun hE q).symm)
    refine ⟨G ∘ E.toEquiv.symm, MDifferentiable.comp (mdifferentiable_of_comp_sigmaMk ?_)
      E.mdifferentiable_invFun, fun y => hG ⟨none, y⟩, fun k w =>
        (hG ⟨some k, β.toEquiv w⟩).trans (congrArg (OnePoint.map fun z => (Q k).eval z)
          (β.toEquiv.symm_apply_apply w))⟩
    rintro (_ | k)
    · refine mdifferentiable_withPoles (toFinite S) (fun y hy => hp.mdifferentiableAt y
        fun k hk e => hy ⟨k, hk, e⟩) ?_
      rintro _ ⟨k, hk, rfl⟩
      exact hneg k hk
    · exact (mdifferentiable_map_eval (by rw [hQd]; exact hμ k)).comp
        β.mdifferentiable_invFun
  -- the nodes
  have htip (k : K) (l : Fin 3) : i (sphereSeat n k l).1 ((Cs (sphereSeat n k l).1).mark
      (sphereSeat n k l).2) = j k (![((0 : ℂ) : OnePoint ℂ), ∞, ((1 : ℂ) : OnePoint ℂ)] l) :=
    congrArg (i (some k)) (hβ l)
  have hnode (z) : z ∈ D.nodePairs ↔ z ∈ Sym2.map i₀ '' C.nodePairs ∨
      ∃ k : K, z = s(i₀ (C.mark k), j k ((0 : ℂ) : OnePoint ℂ)) := by
    rw [hn]
    constructor
    · rintro (hz | ⟨w, ⟨k, rfl⟩, rfl⟩)
      · obtain ⟨_ | k, hz⟩ := mem_iUnion.1 hz
        · exact .inl hz
        · obtain ⟨w, hw, -⟩ := hz
          exact absurd (hB ▸ hw : w ∈ (∅ : Set (Sym2 B.carrier))) (notMem_empty w)
      · refine .inr ⟨k, ?_⟩
        rw [Sym2.map_mk, htip]
        rfl
    · rintro (hz | ⟨k, rfl⟩)
      · exact .inl (mem_iUnion.2 ⟨none, hz⟩)
      · refine .inr ⟨_, ⟨k, rfl⟩, ?_⟩
        rw [Sym2.map_mk, htip]
        rfl
  have hvalue (y : C.carrier) (hy : ∀ k, (x k).1 ≠ 0 → C.mark k ≠ y) : F (i₀ y) = f y :=
    (hFc y).trans (withPoles_of_notMem fun ⟨k, hk, e⟩ => hy k hk e)
  have hmark0 (k) (hk : (x k).1 = 0) (l) (hl : (x l).1 ≠ 0) : C.mark l ≠ C.mark k := fun e =>
    hl (C.injective_mark e ▸ hk)
  have hnodeF : ∀ z ∈ D.nodePairs, ∀ x ∈ z, ∀ y ∈ z, F x = F y := by
    intro z hz a ha b hb'
    rcases (hnode z).1 hz with ⟨w, ⟨k, rfl⟩, rfl⟩ | ⟨k, rfl⟩
    · have hbr (p : Fin C.nodes × Bool) (l) (_ : (x l).1 ≠ 0) :
          C.mark l ≠ if p.2 then (C.node p.1).2 else (C.node p.1).1 := C.mark_ne_branch l p
      have h : F (i₀ (C.node k).1) = F (i₀ (C.node k).2) := by
        rw [hvalue (C.node k).1 (hbr (k, false)), hvalue (C.node k).2 (hbr (k, true)), hp.node_eq]
      rw [Sym2.map_mk] at ha hb'
      rcases Sym2.mem_iff.1 ha with rfl | rfl <;> rcases Sym2.mem_iff.1 hb' with rfl | rfl
      exacts [rfl, h, h.symm, rfl]
    · have h : F (i₀ (C.mark k)) = F (j k ((0 : ℂ) : OnePoint ℂ)) := by
        rw [hvalue _ (hmark0 k k.2), hFs, OnePoint.map_some, hQe, eval_zero_polarPolynomial (hμ _),
          zero_add]
      rcases Sym2.mem_iff.1 ha with rfl | rfl <;> rcases Sym2.mem_iff.1 hb' with rfl | rfl
      exacts [rfl, h, h.symm, rfl]
  -- the marks
  have hmc (k) (hk : (x k).1 ≠ 0) : D.mark (k.castAdd r) = i₀ (C.mark k) := by
    rw [hm, hleg₁ k fun ⟨k', h⟩ => hk (h ▸ k'.2)]
    rfl
  have hms (k : K) : D.mark (k.1.castAdd r) = j k ∞ := by
    rw [hm, hleg₂ k, htip]
    rfl
  have hbj : Bijective (Sum.elim i₀ fun p : K × OnePoint ℂ => j p.1 p.2) := by
    refine ⟨Injective.sumElim (hi none).2.injective ?_ ?_, fun y => ?_⟩
    · rintro ⟨k, w⟩ ⟨k', w'⟩ h
      obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1
        (hb.1 (a₁ := ⟨some k, β.toEquiv w⟩) (a₂ := ⟨some k', β.toEquiv w'⟩) h)
      obtain rfl := Option.some_injective _ h₁
      rw [β.toEquiv.injective (eq_of_heq h₂)]
    · rintro y ⟨k, w⟩ h
      cases (Sigma.mk.inj_iff.1 (hb.1 (a₁ := ⟨none, y⟩) (a₂ := ⟨some k, β.toEquiv w⟩) h)).1
    · obtain ⟨⟨_ | k, y'⟩, rfl⟩ := hb.2 y
      · exact ⟨.inl y', rfl⟩
      · exact ⟨.inr (k, β.toEquiv.symm y'), congrArg (i (some k)) (β.toEquiv.apply_symm_apply y')⟩
  have hjd (k : K) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (j k) ∧ IsOpenEmbedding (j k) :=
    ⟨(hi (some k)).1.comp β.mdifferentiable_toFun,
      (hi (some k)).2.comp (biholHomeomorph β).isOpenEmbedding⟩
  have hil (y : C.carrier) : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω i₀ y := isLocalDiffeomorphAt_of_injOn
    isOpen_univ (hi none).1.mdifferentiableOn (hi none).2.injective.injOn (mem_univ y)
  have hjl (k : K) (w : OnePoint ℂ) : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (j k) w :=
    isLocalDiffeomorphAt_of_injOn isOpen_univ (hjd k).1.mdifferentiableOn
      (hjd k).2.injective.injOn (mem_univ w)
  have := D.compactSpace
  let P : PolarMap μ :=
    { curve :=
        { carrier := D.carrier
          nodes := D.nodes
          node := D.node
          mark := fun k => D.mark (k.castAdd r)
          injective_branch := D.injective_branch
          injective_mark := D.injective_mark.comp (Fin.castAdd_injective _ _)
          mark_ne_branch := fun y => D.mark_ne_branch _ }
      toFun := F
      mdifferentiable := hF
      toFun_node := fun k => hnodeF _ ⟨k, rfl⟩ _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _)
      toFun_eq_infty_iff := fun y => by
        constructor
        · obtain ⟨y | ⟨k, w⟩, rfl⟩ := hbj.2 y
          · intro hy
            by_cases hyS : y ∈ S
            · obtain ⟨k, hk, rfl⟩ := hyS
              exact ⟨k, hmc k hk⟩
            · exact absurd ((hFc y).symm.trans hy) (by
                rw [withPoles_of_notMem hyS]; exact OnePoint.coe_ne_infty _)
          · intro hw
            induction w using OnePoint.rec with
            | infty => exact ⟨k, hms k⟩
            | coe w => exact absurd ((hFs k w).symm.trans hw) (by
                rw [OnePoint.map_some]; exact OnePoint.coe_ne_infty _)
        · rintro ⟨k, rfl⟩
          change F (D.mark (k.castAdd r)) = (∞ : OnePoint ℂ)
          by_cases hk : (x k).1 = 0
          · rw [hms ⟨k, hk⟩, hFs, OnePoint.map_infty]
          · rw [hmc k hk, hFc]
            exact withPoles_of_mem ⟨k, hk, rfl⟩
      order_mark := fun k => by
        change RiemannSurface.order (fun y => chartInfty (F y)) (D.mark (k.castAdd r)) = μ k
        by_cases hk : (x k).1 = 0
        · rw [hms ⟨k, hk⟩, ← order_comp_isLocalDiffeomorphAt (hjl (⟨k, hk⟩ : K) _)]
          change RiemannSurface.order (fun w => chartInfty (F (j ⟨k, hk⟩ w))) _ = _
          simp only [hFs]
          rw [order_map_eval (by rw [hQd]; exact hμ _), hQd]
        · rw [hmc k hk, ← order_comp_isLocalDiffeomorphAt (hil (C.mark k))]
          change RiemannSurface.order (fun y => chartInfty (F (i₀ y))) (C.mark k) = _
          simp only [hFc]
          rw [order_withPoles (toFinite S) (hneg k hk), hp.order_mark k hk]
          exact congrArg ((↑) : ℤ → WithTop ℤ) (neg_neg (μ k : ℤ)) }
  have hstab (y : D.carrier) (hy : ∀ y' ∈ connectedComponent y, F y' = F y) :
      connectedComponent y ⊆ range i₀ := by
    obtain ⟨y | ⟨k, w⟩, rfl⟩ := hbj.2 y
    · exact (connectedComponent_apply (fun p => (hi p).2) hb none y).trans_subset
        (image_subset_range _ _)
    · have hk (w') : F (j k w') = F (j k w) := hy _ ((isPreconnected_range
        (hjd k).2.continuous).subset_connectedComponent (mem_range_self w) (mem_range_self w'))
      have h := (hk ((0 : ℂ) : OnePoint ℂ)).trans (hk (∞ : OnePoint ℂ)).symm
      rw [hFs, hFs, OnePoint.map_some, OnePoint.map_infty] at h
      exact absurd h (OnePoint.coe_ne_infty _)
  let J (k : Fin n) (w : OnePoint ℂ) : D.carrier :=
    if hk : (x k).1 = 0 then j ⟨k, hk⟩ w else i₀ (C.mark k)
  have hJ (k) (hk : (x k).1 = 0) : J k = j ⟨k, hk⟩ := funext fun w => dif_pos hk
  refine ⟨P, fun k => if (x k).1 = 0 then
    curveDeriv (fun w : ℂ => J k (sphereInv (w : OnePoint ℂ))) (0 : ℂ) 1
      else curveDeriv i₀ (C.mark k) (x k).1, i₀, J, ⟨D.connected, D.genus_eq, fun y hy => ?_⟩,
        fun k => ?_, ?_⟩
  · refine (three_le_genus_add_ncard D y).trans (Nat.add_le_add_left (ncard_le_ncard
      (subset_inter ?_ inter_subset_right) ((((finite_range _).union
        (finite_range _))).inter_of_left _)) _)
    rintro y' ⟨⟨l, rfl⟩ | hy', hyy⟩
    · induction l using Fin.addCases with
      | left k => exact .inr ⟨k, rfl⟩
      | right l =>
        obtain ⟨k, hk⟩ := hleg₃ l
        obtain ⟨y', hy'⟩ := hstab y hy hyy
        rw [hm, hk, htip] at hy'
        exact absurd (hbj.1 (a₁ := .inl y') (a₂ := .inr (k, _)) hy') Sum.inl_ne_inr
    · exact .inl ((range_branch_eq D).ge hy')
  · by_cases hk : (x k).1 = 0
    · change P.IsRootVector k (if _ then _ else _)
      rw [if_pos hk, hJ k hk]
      have hl : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω
          (fun w : ℂ => j ⟨k, hk⟩ (sphereInv (w : OnePoint ℂ))) 0 :=
        isLocalDiffeomorphAt_of_injOn isOpen_univ
          ((hjd ⟨k, hk⟩).1.comp mdifferentiable_sphereInv_coe).mdifferentiableOn
          ((hjd ⟨k, hk⟩).2.injective.comp (sphereInvHomeomorph.injective.comp
            OnePoint.coe_injective)).injOn (mem_univ _)
      refine PolarMap.isRootVector_of_tendsto hl ?_ one_ne_zero
        (v := fun w => (Q ⟨k, hk⟩).eval (1 / w)) ?_ ?_
      · exact (congrArg _ sphereInv_zero).trans (hms ⟨k, hk⟩).symm
      · filter_upwards [self_mem_nhdsWithin] with w hw
        change F (j ⟨k, hk⟩ (sphereInv (w : OnePoint ℂ))) = _
        rw [sphereInv_coe_of_ne hw, hFs, OnePoint.map_some, one_div]
      · have h := tendsto_pow_mul_polarPart (hQ ⟨k, hk⟩) 1 (z := id) (c := id) (l := 𝓝[≠] 0)
          tendsto_id (tendsto_const_nhds.congr' (by
            filter_upwards [self_mem_nhdsWithin] with w hw using (div_self hw).symm))
        rw [hQd] at h
        exact h.congr fun w => by
          simp only [polarPart, chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id, sub_zero]
    · change P.IsRootVector k (if _ then _ else _)
      rw [if_neg hk]
      refine PolarMap.isRootVector_of_tendsto (hil _) (hmc k hk).symm hk (v := f) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((toFinite (C.mark '' {k}ᶜ)).isClosed.isOpen_compl.mem_nhds
            fun ⟨l, hl, e⟩ => hl (C.injective_mark e))] with y hy hy'
        refine hvalue y fun l _ e => ?_
        by_cases hl : l = k
        · exact hy (hl ▸ e.symm)
        · exact hy' ⟨l, hl, e⟩
      · have h := tendsto_pow_mul_of_sub (monic_polarPolynomial (x k).2)
          (by rw [natDegree_polarPolynomial]; exact hμ k) (x k).1
          (hz.mdifferentiableAt C k).self_of_nhds (hz.apply_mark C k) (hz.curveDeriv_mark C k)
          (hf.sub k).continuousAt
        rwa [natDegree_polarPolynomial] at h
  · refine ⟨hi none, fun k hk => ?_, ?_, hvalue, fun k hk w => ?_, fun w => (hnode w).trans
      (or_congr_right ⟨?_, ?_⟩), hmc, fun k hk => ?_, fun k hk => if_neg hk, fun k hk => if_pos hk⟩
    · rw [hJ k hk]
      exact hjd _
    · refine (congrArg Bijective (funext ?_)).mp hbj
      rintro (y | ⟨⟨k, hk⟩, w⟩)
      · rfl
      · exact (congrFun (hJ k hk) w).symm
    · rw [hJ k hk, ← hQe ⟨k, hk⟩, ← OnePoint.map_some]
      exact hFs _ _
    · rintro ⟨k, rfl⟩
      exact ⟨k, k.2, by rw [hJ k k.2]⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, by rw [hJ k hk]⟩
    · rw [hJ k hk]
      exact hms ⟨k, hk⟩

end GromovWitten
