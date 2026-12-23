/-
Families of stable maps of genus zero.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchCount
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.BranchFamily
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.Rigidity
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.SphereFamily
import Canon.Lemmas.GromovWitten.VirtualClass.RootVector
import Canon.Lemmas.StableMappingClass.Recon.Automorphisms

/-!
# Families of stable maps of genus zero

A stable map of genus zero and degree `d` without nodes is a rational function, determined by its
`d` poles, its `d` zeros and a point where it is `1`.  Three of these `2 d + 1` points can be fixed
by a coordinate of the sphere, and the others are free.  So the map belongs to a holomorphic family
over a ball of dimension `2 d - 2`.

## Main results

* `GromovWitten.FixedMaps.StableMap.exists_isFibreCurve_of_sphere`: holomorphic maps of the sphere
  are stable maps.
* `GromovWitten.FixedMaps.StableMap.IsFibreCurve.exists_isBallFamily`: the family.
-/

open Function Set Filter Topology Metric StableMappingClass.Moduli OnePoint
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {d r : ℕ} {q q' : Fin 3 → OnePoint ℂ} {f : StableMap 0 0 d}
  {C C' : StableNodalCurve 0 (0 + 3 * d)}

/-! ### Coordinates on the domain -/

/-- The domain of a stable map has as many nodes with its fibres as marks. -/
theorem IsFibreCurve.nodes_eq (hC : IsFibreCurve f q C) : f.curve.nodes = C.nodes := by
  obtain ⟨e, he, -⟩ := hC
  rw [← f.curve.ncard_nodePairs_eq, ← he,
    ncard_image_of_injective _ (Sym2.map.injective e.toEquiv.injective), ncard_nodePairs]

/-- A domain without nodes is a sphere, and `∞` can be a point that is not critical and has no value
in a given finite set. -/
theorem IsFibreCurve.exists_biholomorph (hd : 0 < d) (hf : f.curve.nodes = 0)
    (hC : IsFibreCurve f q C) {S : Set (OnePoint ℂ)} (hS : S.Finite) :
    ∃ e : RiemannSurface.Biholomorph (OnePoint ℂ) f.curve.carrier,
      f.toFun (e.toEquiv ∞) ∉ S ∧ mapRamification f.toFun (e.toEquiv ∞) = 0 := by
  have hn := hC.nodes_eq ▸ hf
  have := connectedSpace_carrier_of_nodes_eq_zero C hn
  have := C.compactSpace
  obtain ⟨w, hw⟩ := ((f.finite_ncard_ne.union hS).union
    ((finite_mapRamification f.mdifferentiable).image f.toFun)).infinite_compl.nonempty
  simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_not] at hw
  obtain ⟨⟨h1, h2⟩, h3⟩ := hw
  obtain ⟨y, rfl⟩ := nonempty_of_ncard_ne_zero (h1 ▸ hd.ne')
  obtain ⟨a, -⟩ := hC
  obtain ⟨x, hx⟩ : ∃ x, x ≠ a.toEquiv.symm y := by
    by_contra! h
    exact absurd (place_injective (C.injective_mark ((h (C.mark (place 0 ⟨0, hd⟩))).trans
      (h (C.mark (place 1 ⟨0, hd⟩))).symm))).1 (by decide)
  obtain ⟨e, he, -⟩ := exists_biholomorph_of_genus_eq_zero (genus_carrier_of_nodes_eq_zero hn) hx
  have h4 : (biholTrans e a).toEquiv ∞ = y :=
    (congrArg a.toEquiv he).trans (a.toEquiv.apply_symm_apply y)
  exact ⟨biholTrans e a, h4 ▸ h2, by_contra fun h => h3 ⟨y, h4 ▸ h, rfl⟩⟩

/-- The marked points of a fibre curve in a coordinate on the domain. -/
theorem IsFibreCurve.exists_coordinates (hC : IsFibreCurve f q C)
    {e : RiemannSurface.Biholomorph (OnePoint ℂ) f.curve.carrier}
    (he : f.toFun (e.toEquiv ∞) ∉ range q) :
    ∃ (a : RiemannSurface.Biholomorph (OnePoint ℂ) C.carrier) (t : Fin (0 + 3 * d) → ℂ)
      (φ : C.carrier → OnePoint ℂ), Injective t ∧ (∀ k, C.mark k = a.toEquiv (t k)) ∧
        IsFibreMap C q φ ∧ ∀ x, φ (a.toEquiv x) = f.toFun (e.toEquiv x) := by
  obtain ⟨a, -, -, h⟩ := hC.exists_isFibreMap
  have h1 (x) : (f.toFun ∘ a.toEquiv) ((biholTrans e (biholSymm a)).toEquiv x) =
      f.toFun (e.toEquiv x) := congrArg f.toFun (a.toEquiv.apply_symm_apply _)
  have h2 (k) : ∃ z : ℂ, C.mark k = (biholTrans e (biholSymm a)).toEquiv z := by
    obtain ⟨i, j, rfl⟩ := exists_place_eq k
    obtain ⟨x, hx⟩ := (biholTrans e (biholSymm a)).toEquiv.surjective (C.mark (place i j))
    induction x using OnePoint.rec with
    | infty => exact absurd ⟨i, ((h.preimage_eq i).ge (mem_range_self j)).symm.trans
        ((congrArg _ hx.symm).trans (h1 _))⟩ he
    | coe z => exact ⟨z, hx.symm⟩
  choose t ht using h2
  exact ⟨_, t, _, fun k l hkl => C.injective_mark (by rw [ht, ht, hkl]), ht, h, h1⟩

/-! ### Spheres with marked points -/

/-- Spheres with the same marked points are isomorphic. -/
theorem mk_eq_of_sphere {n : ℕ} {C D : StableNodalCurve 0 n} (hC : C.nodes = 0) (hD : D.nodes = 0)
    {a : RiemannSurface.Biholomorph (OnePoint ℂ) C.carrier}
    {b : RiemannSurface.Biholomorph (OnePoint ℂ) D.carrier} {t : Fin n → OnePoint ℂ}
    (ha : ∀ k, C.mark k = a.toEquiv (t k)) (hb : ∀ k, D.mark k = b.toEquiv (t k)) :
    StableNodalCurve.Moduli.mk C = .mk D := by
  refine mk_eq_mk_iff.2 ⟨biholTrans (biholSymm a) b, ?_, fun k => ?_⟩
  · have : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
    have : IsEmpty (Fin D.nodes) := by rw [hD]; infer_instance
    rw [StableNodalCurve.nodePairs, range_eq_empty, image_empty, StableNodalCurve.nodePairs,
      range_eq_empty]
  · rw [ha, hb]
    exact congrArg b.toEquiv (a.toEquiv.symm_apply_apply _).symm

/-- An automorphism of the sphere that fixes three points is the identity. -/
theorem eq_refl_of_fixes {a : RiemannSurface.Biholomorph (OnePoint ℂ) (OnePoint ℂ)}
    {x : Fin 3 → OnePoint ℂ} (hx : Injective x) (h : ∀ i, a.toEquiv (x i) = x i) :
    a.toEquiv = Equiv.refl _ := by
  by_contra hne
  obtain ⟨hfin, hle⟩ := ncard_fixedPoints_le a hne
  have h1 := ncard_le_ncard (range_subset_iff.2 h : range x ⊆ {y | a.toEquiv y = y}) hfin
  rw [genus_eq_zero_of_homeomorph (Homeomorph.refl (OnePoint ℂ))] at hle
  rw [← image_univ, ncard_image_of_injective _ hx, ncard_univ, Nat.card_fin] at h1
  omega

/-- **Holomorphic maps of the sphere are stable maps.**  Their fibre curves are spheres. -/
theorem exists_isFibreCurve_of_sphere {R : OnePoint ℂ → OnePoint ℂ}
    (hR : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) R) (hd : 0 < d) (hf : {q | (R ⁻¹' {q}).ncard ≠ d}.Finite) :
    ∃ (f : StableMap 0 0 d) (e : RiemannSurface.Biholomorph (OnePoint ℂ) f.curve.carrier),
      (∀ x, f.toFun (e.toEquiv x) = R x) ∧ ∀ {q} {t : Fin (0 + 3 * d) → OnePoint ℂ}, Injective t →
        (∀ i, R ⁻¹' {q i} = range fun j => t (place i j)) →
          ∃ (C : StableNodalCurve 0 (0 + 3 * d))
            (a : RiemannSurface.Biholomorph (OnePoint ℂ) C.carrier),
            C.nodes = 0 ∧ (∀ k, C.mark k = a.toEquiv (t k)) ∧ IsFibreCurve f q C := by
  have hg : Surface.genus (OnePoint ℂ) = 0 :=
    genus_eq_zero_of_homeomorph (Homeomorph.refl (OnePoint ℂ))
  let f : StableMap 0 0 d :=
    { curve :=
        { carrier := OnePoint ℂ
          nodes := 0
          node := fun k => k.elim0
          mark := fun i => i.elim0
          injective_branch := fun p => p.1.elim0
          injective_mark := fun i => i.elim0
          mark_ne_branch := fun i => i.elim0 }
      toFun := R
      connected := Quot.mk_surjective.connectedSpace continuous_quot_mk
      genus_eq := by
        rw [sum_genus_of_connected.1, sum_genus_of_connected.2, hg]
        rfl
      mdifferentiable := hR
      toFun_node := fun k => k.elim0
      finite_ncard_ne := hf
      stable := fun x h => by
        rw [PreconnectedSpace.connectedComponent_eq_univ] at h
        obtain ⟨q, hq⟩ := (hf.union (finite_singleton (R x))).infinite_compl.nonempty
        simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_not,
          mem_singleton_iff] at hq
        obtain ⟨y, hy⟩ := nonempty_of_ncard_ne_zero (hq.1 ▸ hd.ne')
        exact absurd (hy.symm.trans (h y trivial)) hq.2 }
  refine ⟨f, biholRefl _, fun x => rfl, fun {q t} ht h => ?_⟩
  obtain ⟨C, a, hC, ha⟩ := exists_smooth_of_connected hg (by omega) t ht
  refine ⟨C, a, hC, ha, biholSymm a, ?_, fun i => i.elim0, fun i => (h i).trans ?_⟩
  · have : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
    have : IsEmpty (Fin f.curve.nodes) := inferInstanceAs (IsEmpty (Fin 0))
    rw [StableNodalCurve.nodePairs, range_eq_empty, image_empty, NodalCurve.nodePairs,
      range_eq_empty]
  · exact congrArg range (funext fun j => (a.toEquiv.symm_apply_eq.2 (ha _)).symm)

/-! ### The family -/

/-- The points `t k`, moved by parameters: the points `3`, `4`, … by `b 0`, `b 1`, …. -/
def moved (t : Fin (0 + 3 * d) → ℂ) (b : Fin r → ℂ) (k : Fin (0 + 3 * d)) : ℂ :=
  t k + if h : 3 ≤ (k : ℕ) ∧ (k : ℕ) - 3 < r then b ⟨k - 3, h.2⟩ else 0

theorem moved_zero (t : Fin (0 + 3 * d) → ℂ) : moved t (0 : Fin r → ℂ) = t := by
  funext k
  simp [moved]

theorem analyticAt_moved (t : Fin (0 + 3 * d) → ℂ) (b : Fin r → ℂ) (k : Fin (0 + 3 * d)) :
    AnalyticAt ℂ (fun b => moved t b k) b := by
  refine analyticAt_const.fun_add ?_
  split_ifs with h
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) ⟨k - 3, h.2⟩).analyticAt b
  · exact analyticAt_const

/-- Up to automorphisms of the sphere, the first `2 d + 1` points determine the parameters. -/
theorem eq_of_moved_eq (hd : 0 < d) (hr : r + 2 = 2 * d) {t : Fin (0 + 3 * d) → ℂ}
    (ht : Injective t) {b b' : Fin r → ℂ} {a : RiemannSurface.Biholomorph (OnePoint ℂ) (OnePoint ℂ)}
    (h : ∀ k : Fin (0 + 3 * d), (k : ℕ) < 2 * d + 1 →
      a.toEquiv (moved t b k : ℂ) = (moved t b' k : ℂ)) : b = b' := by
  have hd3 : 3 ≤ 0 + 3 * d := by omega
  have h1 (b : Fin r → ℂ) (i : Fin 3) : moved t b (Fin.castLE hd3 i) = t (Fin.castLE hd3 i) := by
    simp [moved, i.2.not_ge]
  have h2 := eq_refl_of_fixes (a := a) (x := fun i => (t (Fin.castLE hd3 i) : OnePoint ℂ))
    (coe_injective.comp (ht.comp (Fin.castLE_injective _))) fun i => by
      have h3 := h (Fin.castLE hd3 i) (by simp; omega)
      rwa [h1, h1] at h3
  ext i
  have h3 := h ⟨i + 3, by omega⟩ (by simp; omega)
  rw [h2] at h3
  simpa [moved] using h3

/-- **Every stable map of genus zero without nodes belongs to a holomorphic family** over a ball of
dimension `2 d - 2`.  The domains marked by the fibres over the points `q i`, and those marked by
the fibres over the points `q' i`, are holomorphic families of curves.  The first `2 d + 1` marked
points determine the parameters. -/
theorem IsFibreCurve.exists_isBallFamily (hd : 0 < d) (hr : r + 2 = 2 * d)
    (hf : f.curve.nodes = 0) (hq : Injective q) (hC : IsFibreCurve f q C)
    (hC' : IsFibreCurve f q' C') :
    ∃ (B B' : ball (0 : Fin r → ℂ) 1 → StableNodalCurve 0 (0 + 3 * d))
      (g : ball (0 : Fin r → ℂ) 1 → StableMap 0 0 d),
      StableNodalCurve.IsBallFamily r B ∧ StableNodalCurve.IsBallFamily r B' ∧
      (∀ b, IsFibreCurve (g b) q (B b) ∧ IsFibreCurve (g b) q' (B' b)) ∧
      StableNodalCurve.Moduli.mk (B ⟨0, mem_ball_self one_pos⟩) = .mk C ∧
      StableNodalCurve.Moduli.mk (B' ⟨0, mem_ball_self one_pos⟩) = .mk C' ∧
      (∀ b b' D, KeepsMarks (B b) (Fin.castLE (by omega : 2 * d + 1 ≤ 0 + 3 * d)) D →
        KeepsMarks (B b') (Fin.castLE (by omega : 2 * d + 1 ≤ 0 + 3 * d)) D → b = b') ∧
      ∃ e, IsHolomorphicFamily g e := by
  obtain ⟨A, hA0, hA1, hA2⟩ := exists_gl_smul_eq hq
  have hA : A • q = standardTriple := funext fun i => by fin_cases i <;> assumption
  obtain ⟨e, he, hram⟩ := hC.exists_biholomorph hd hf ((finite_range q).union (finite_range q'))
  obtain ⟨a, t, φ, hti, ht, hφ, hφf⟩ := hC.exists_coordinates fun h => he (.inl h)
  obtain ⟨a', t', φ', hti', ht', hφ', hφf'⟩ := hC'.exists_coordinates fun h => he (.inr h)
  have hn := hC.nodes_eq ▸ hf
  have hn' := hC'.nodes_eq ▸ hf
  -- the map is a rational function, and the parameters move three fibres over the points `A • q i`
  -- and over the points `A • q' i`
  have hR (x) : A • f.toFun (e.toEquiv x) = markedMap hd t x := by
    rw [← hφf]
    exact (hA ▸ hφ.gl_smul A).apply_eq_markedMap hn hti ht x
  have hs (k) := analyticAt_moved t (0 : Fin r → ℂ) k
  have hs0 : Injective (moved t (0 : Fin r → ℂ)) := (moved_zero t).symm ▸ hti
  have hval (i j) : markedMap hd t (t (place i j)) = (A • q) i := by
    rw [← hR, ← hφf, ← ht]
    exact congrArg (A • ·) ((hφ.preimage_eq i).ge (mem_range_self j))
  obtain ⟨T, hT0, hT, hTu⟩ := exists_differentiableAt_marks (hd := hd) hs hs0 hti (q := A • q)
    fun i j => (moved_zero t).symm ▸ hval i j
  obtain ⟨T', hT0', hT', -⟩ := exists_differentiableAt_marks (hd := hd) hs hs0 hti' (q := A • q')
    fun i j => by
      rw [moved_zero, ← hR, ← hφf', ← ht']
      exact congrArg (A • ·) ((hφ'.preimage_eq i).ge (mem_range_self j))
  have hinj := eventually_injective (fun k => (hs k).continuousAt) hs0
  have hTt : ∀ᶠ b in 𝓝 (0 : Fin r → ℂ), ∀ k : Fin (0 + 3 * d), (k : ℕ) < 2 * d + 1 →
      T b k = moved t b k := eventually_all.2 fun k => eventually_imp_distrib_left.2 fun hk => by
    obtain ⟨i, j, rfl⟩ := exists_place_eq k
    have h1 := (hs (place i j)).continuousAt.tendsto
    rw [moved_zero] at h1
    filter_upwards [(tendsto_id.prodMk_nhds h1).eventually (hTu i j), hinj] with b hb hbi
    exact hb.1 (hA ▸ markedMap_apply hbi hk)
  obtain ⟨ε, hε, hball⟩ := eventually_nhds_iff_ball.1 (hinj.and (hT.and (hT'.and hTt)))
  have hb (b : Fin r → ℂ) (h : b ∈ ball (0 : Fin r → ℂ) 1) := hball ((ε : ℂ) • b) (by
    rw [mem_ball_zero_iff] at h ⊢
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact mul_lt_of_lt_one_right hε h)
  -- the maps and their fibre curves
  have key (b : ball (0 : Fin r → ℂ) 1) : ∃ (B B' : StableNodalCurve 0 (0 + 3 * d))
      (g : StableMap 0 0 d) (β : RiemannSurface.Biholomorph (OnePoint ℂ) B.carrier)
      (β' : RiemannSurface.Biholomorph (OnePoint ℂ) B'.carrier)
      (c : RiemannSurface.Biholomorph (OnePoint ℂ) g.curve.carrier),
      (B.nodes = 0 ∧ ∀ k, B.mark k = β.toEquiv (T ((ε : ℂ) • b.1) k)) ∧
      (B'.nodes = 0 ∧ ∀ k, B'.mark k = β'.toEquiv (T' ((ε : ℂ) • b.1) k)) ∧
      (IsFibreCurve g q B ∧ IsFibreCurve g q' B') ∧
      ∀ x, g.toFun (c.toEquiv x) = A⁻¹ • markedMap hd (moved t ((ε : ℂ) • b.1)) x := by
    obtain ⟨h1, ⟨-, h2, h3⟩, ⟨-, h2', h3'⟩, -⟩ := hb b b.2
    obtain ⟨g, c, hgc, hg⟩ := exists_isFibreCurve_of_sphere
      (isFraction_markedMap h1).mdifferentiable hd (finite_ncard_markedMap (hd := hd) h1)
    obtain ⟨B, β, hB, hβ, hgB⟩ := hg (coe_injective.comp h2) h3
    obtain ⟨B', β', hB', hβ', hgB'⟩ := hg (coe_injective.comp h2') h3'
    refine ⟨B, B', A⁻¹ • g, β, β', c, ⟨hB, hβ⟩, ⟨hB', hβ'⟩, ⟨?_, ?_⟩,
      fun x => congrArg (A⁻¹ • ·) (hgc x)⟩
    · rwa [← inv_smul_smul A q, isFibreCurve_gl_smul_iff]
    · rwa [← inv_smul_smul A q', isFibreCurve_gl_smul_iff]
  choose B B' g β β' c hB hB' hgB hgc using key
  have hε' : Differentiable ℂ fun b : Fin r → ℂ => (ε : ℂ) • b := by fun_prop
  refine ⟨B, B', g,
    isBallFamily_of_sphere (fun b => (hB b).1) (z := fun k b => T ((ε : ℂ) • b) k)
      (fun k b h => (((hb b h).2.1.1 k).comp b (hε' b)).differentiableWithinAt)
      fun b => ⟨β b, (hB b).2⟩,
    isBallFamily_of_sphere (fun b => (hB' b).1) (z := fun k b => T' ((ε : ℂ) • b) k)
      (fun k b h => (((hb b h).2.2.1.1 k).comp b (hε' b)).differentiableWithinAt)
      fun b => ⟨β' b, (hB' b).2⟩, hgB,
    mk_eq_of_sphere (hB _).1 hn (b := a) (hB _).2 fun k => by rw [ht, smul_zero, hT0],
    mk_eq_of_sphere (hB' _).1 hn' (b := a') (hB' _).2 fun k => by rw [ht', smul_zero, hT0'],
    fun b b' D h h' => ?_, c, ?_, fun w hw => ?_, fun w hw u hu => ?_⟩
  · obtain ⟨u, -, hu⟩ := h
    obtain ⟨u', -, hu'⟩ := h'
    have h1 := eq_of_moved_eq hd hr hti (b := (ε : ℂ) • b.1) (b' := (ε : ℂ) • b'.1) (a := biholTrans
      (β b) (biholTrans (biholSymm u) (biholTrans u' (biholSymm (β b'))))) fun k hk => by
        change (β b').toEquiv.symm (u'.toEquiv (u.toEquiv.symm ((β b).toEquiv _))) = _
        rw [← (hb b b.2).2.2.2 k hk, ← (hb b' b'.2).2.2.2 k hk, ← (hB b).2,
          Equiv.symm_apply_eq, ← (hB b').2]
        exact (congrArg u'.toEquiv (u.toEquiv.symm_apply_eq.2 (hu ⟨k, hk⟩).symm)).trans
          (hu' ⟨k, hk⟩)
    exact Subtype.ext (smul_right_injective _ (by exact_mod_cast hε.ne' : (ε : ℂ) ≠ 0) h1)
  · have h1 : (fun x => (g ⟨0, mem_ball_self one_pos⟩).toFun
        ((c ⟨0, mem_ball_self one_pos⟩).toEquiv x)) = fun x => f.toFun (e.toEquiv x) :=
      funext fun x => by rw [hgc, smul_zero, moved_zero, ← hR, inv_smul_smul]
    rw [← mapRamification_comp_right, h1, mapRamification_comp_right, hram]
  · obtain ⟨H, hH, hHw⟩ := exists_analyticAt_smul_markedMap (hd := hd) (b := (0 : Fin r → ℂ))
      (s := fun b => moved t ((ε : ℂ) • b)) (fun k => (analyticAt_moved t _ k).comp_of_eq
        analyticAt_id.fun_const_smul rfl) (by simpa using hs0) A⁻¹ (w := w)
        fun h => hw ((hgc _ w).trans h)
    exact ⟨H, hH, hHw.mono fun x hx b hbx => by rw [hgc, hbx, hx]⟩
  · have hd3 : 3 ≤ 0 + 3 * d := by omega
    have h1 (k : Fin (0 + 3 * d)) (v : ℂ) (h : (if h : 3 ≤ (k : ℕ) ∧ (k : ℕ) - 3 < r then
        u ⟨k - 3, h.2⟩ else 0) = v) :
        fderiv ℂ (fun b : Fin r → ℂ => moved t ((ε : ℂ) • b) k) 0 u = ε * v := by
      subst h
      unfold moved
      split_ifs with h
      · exact DFunLike.congr_fun ((((ε : ℂ) • ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : Fin r => ℂ) ⟨k - 3, h.2⟩).hasFDerivAt.const_add (t k)).fderiv) u
      · simp
    have h2 (i : Fin r) := fderiv_eq_zero_of_critical (hd := hd) (b := (0 : Fin r → ℂ))
      (s := fun b => moved t ((ε : ℂ) • b)) (fun k => (analyticAt_moved t _ k).comp_of_eq
        analyticAt_id.fun_const_smul rfl) (by simpa using hs0)
      (fun i j => by rw [smul_zero, moved_zero, hval, hA]) hr A⁻¹ hw (u := u) (fun j => by
        obtain ⟨H, hH, hHw, hHu⟩ := hu j
        refine ⟨H, hH, ?_, hHu⟩
        filter_upwards [hHw, continuousAt_fst.eventually (ball_mem_nhds 0 one_pos)] with x hx hx1
        rw [← hx ⟨x.1, hx1⟩ rfl, hgc]) (Fin.castLE_injective hd3) (by simp; omega)
      (fun i => (h1 _ 0 (dif_neg fun h => i.2.not_ge h.1)).trans (mul_zero _))
      (l := ⟨i + 3, by omega⟩) (by simp; omega)
    ext i
    exact (mul_eq_zero.1 ((h1 ⟨i + 3, by omega⟩ (u i) (by simp)).symm.trans (h2 i))).resolve_left
      (by exact_mod_cast hε.ne')

end GromovWitten.FixedMaps.StableMap
