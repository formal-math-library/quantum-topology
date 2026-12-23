/-
Dual curves, collar and bounding chains of an oriented Seifert surface of a knot.
-/
import Canon.Lemmas.Alexander.Blanchfield.OrientedPresentation
import Canon.Lemmas.Knot.SeifertLinkingPairing
import Canon.Lemmas.SingularHomology.LoopChain

/-!
# The chains of an oriented Seifert surface

Let `F` be an oriented Seifert surface of a knot `L` of `ℝ³` with positive normal `ν`, curves
`a i` of a basis and Seifert matrix `S`.  In the complement `U` of `F` there are smooth closed
curves `e i` dual to the `a i` for the linking number, `lk (e i, a j) = δ i j`, and a neighbourhood
`N` of `F` that misses them.  Curves `c j` of the interior of `F` in the classes of the `a j` have
push-offs `c j⁺`, `c j⁻` in `U` at the two ends of a collar in `N`; in `U` the 1-cycles
`c j⁺ - ∑ S l j e l` and `c j⁻ - ∑ S j l e l` bound, and in `N` each push-off differs from `a j`
by a boundary.  A loop that crosses the collar once from `+` to `-` has linking number `-1`.

## Main results

* `Knot.IsSeifertMatrix.IsOrientedSurface.exists_dual_collar_data`: these curves and chains.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Metric Set Filter LaurentPolynomial
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- Two closed curves of a path connected space with the same class in the abelianised group
differ by a boundary. -/
theorem exists_boundary_eq_loopChain_sub_of_eq {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] {x : X} {c c' : C(Circle, X)} {g g' : FundamentalGroup X x}
    (hg : FundamentalGroup.RepresentsLoop g c) (hg' : FundamentalGroup.RepresentsLoop g' c')
    (h : Additive.ofMul (Abelianization.of g) = Additive.ofMul (Abelianization.of g')) :
    ∃ w : singularChain X 2, singularChainBoundary X 2 w = loopChain c - loopChain c' := by
  obtain ⟨w, hw⟩ := exists_boundary_eq_sum_loopChain (x := x) Finset.univ ![1, -1] ![c, c']
    ![g, g'] (fun i _ => by fin_cases i <;> assumption) (by simp [Fin.sum_univ_two, h])
  exact ⟨w, by simpa [Fin.sum_univ_two, sub_eq_add_neg] using hw⟩

/-- A closed curve of a path connected space minus the combination of curves with the same class
is a boundary, when the classes of the abelianised group are told apart by `ℓ`. -/
theorem exists_boundary_eq_loopChain_sub_sum {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] {x : X} {r : ℕ}
    {ℓ : Additive (Abelianization (FundamentalGroup X x)) →+ (Fin r → ℤ)}
    (hℓ : Function.Injective ℓ) {e : Fin r → C(Circle, X)} {gd : Fin r → FundamentalGroup X x}
    (he : ∀ i, FundamentalGroup.RepresentsLoop (gd i) (e i))
    (hgd : ∀ i, ℓ (Additive.ofMul (Abelianization.of (gd i))) = Pi.single i 1)
    (col : Fin r → ℤ) {cc : C(Circle, X)} {gg : FundamentalGroup X x}
    (hrep : FundamentalGroup.RepresentsLoop gg cc)
    (hval : ℓ (Additive.ofMul (Abelianization.of gg)) = col) :
    ∃ w : singularChain X 2,
      singularChainBoundary X 2 w = loopChain cc - ∑ l, col l • loopChain (e l) := by
  have hzero : Additive.ofMul (Abelianization.of gg) +
      ∑ l, (-col l) • Additive.ofMul (Abelianization.of (gd l)) = 0 := by
    apply hℓ
    rw [map_add, map_sum, hval, map_zero]
    simp only [map_zsmul, hgd]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  obtain ⟨w, hw⟩ := exists_boundary_eq_sum_loopChain (x := x)
    (Finset.univ : Finset (Option (Fin r)))
    (fun o => o.elim 1 fun l => -col l) (fun o => o.elim cc e) (fun o => o.elim gg gd)
    (fun o _ => by rcases o with _ | l <;> [exact hrep; exact he l])
    (by rw [Fintype.sum_option]; simpa using hzero)
  refine ⟨w, hw.trans ?_⟩
  rw [Fintype.sum_option, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp

/-- A closed curve `e` off a set `F` and a smooth closed curve `a` of `F`: the value at `e` of the
linking homomorphism of `a` is their linking number, in either order. -/
theorem curveLinkingNumber_eq_toAdd_linkingHom {F C : Set (EuclideanSpace ℝ (Fin 3))}
    (a : C(Circle, F))
    {u₀ : ↥(cutOpen F C)} (e : C(Circle, ↥(cutOpen F C)))
    (hesm : ContDiff ℝ ∞ fun t : ℝ => ((e (Circle.exp t) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)))
    (g : FundamentalGroup ↥(cutOpen F C) u₀) (hg : FundamentalGroup.RepresentsLoop g e)
    (hK1 : ContDiff ℝ 1 fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hKp : Function.Periodic (fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
      (2 * Real.pi))
    (hKF : ∀ t : ℝ, (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) ∈ F) :
    curveLinkingNumber (fun t => ((e (Circle.exp t) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)))
        (fun t => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) =
      Multiplicative.toAdd (linkingHom hK1 hKp (cutOpenToCompl C hKF u₀)
        (FundamentalGroup.map (cutOpenToCompl C hKF) u₀ g)) := by
  let ei : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun z => ((e z : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)), by fun_prop⟩
  have hei : ∀ z, ei z ∉ range fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) := by
    rintro z ⟨t, ht⟩
    exact (e z).2 (show ei z ∈ F from ht ▸ hKF t)
  rw [linkingHom_eq_linkingWith hK1 hKp (cutOpenToCompl C hKF) hg ei hei fun z => rfl,
    toAdd_ofAdd, ← curveLinkingNumber_eq_linkingWith hK1 hKp (hesm.of_le (by simp)) ei hei
      fun t => rfl, curveLinkingNumber, curveLinkingNumber,
    linkingIntegral_symm (hesm.of_le (by simp)) hK1 fun s t hst =>
      (e (Circle.exp s)).2 (hst ▸ hKF t)]

variable {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **Curves and chains of an oriented Seifert surface.** -/
theorem IsSeifertMatrix.IsOrientedSurface.exists_dual_collar_data
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) (x₀ : F) {r : ℕ} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, ∃ γ : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop γ (a i) ∧
      b i = Additive.ofMul (Abelianization.of γ))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      S i j = curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (IsSeifertMatrix.pushOff ν ε fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))) :
    ∃ (u₀ : ↥(cutOpen F L.carrier)) (e : Fin r → C(Circle, ↥(cutOpen F L.carrier)))
      (N : Set (EuclideanSpace ℝ (Fin 3))) (Φ : ↥(F \ L.carrier) × ℝ → ↥(L.carrier)ᶜ)
      (hΦ : Continuous Φ) (ip im : C(↥(F \ L.carrier), ↥(cutOpen F L.carrier)))
      (hip : ∀ p, (ip p : ↥(L.carrier)ᶜ) = Φ (p, 1))
      (him : ∀ p, (im p : ↥(L.carrier)ᶜ) = Φ (p, -1)) (q : ↥(F \ L.carrier))
      (δp : Path u₀ (ip q)) (δm : Path u₀ (im q)) (c : Fin r → C(Circle, ↥(F \ L.carrier))),
      IsPathConnected (cutOpen F L.carrier) ∧ IsPathConnected (F \ L.carrier) ∧
      (∀ γ : FundamentalGroup ↥(cutOpen F L.carrier) u₀, L.componentLinkingHom 0
        (u₀ : ↥(L.carrier)ᶜ) (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ u₀ γ) =
          1) ∧
      L.componentLinkingHom 0 (u₀ : ↥(L.carrier)ᶜ) (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (VanKampen.crossLoop hΦ ip im hip him δp δm))) =
          Multiplicative.ofAdd (-1) ∧
      (∀ i, ContDiff ℝ ∞ fun t : ℝ =>
        ((e i (Circle.exp t) : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3))) ∧
      IsClosed N ∧ F ⊆ N ∧
      (∀ i z, ((e i z : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)) ∉ N) ∧
      (∀ x, ((Φ x : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)) ∈ N) ∧
      (∀ i j, curveLinkingNumber
        (fun t => ((e i (Circle.exp t) : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)))
        (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) = if i = j then 1 else 0) ∧
      (∀ j, ∃ w : singularChain ↥(cutOpen F L.carrier) 2, singularChainBoundary _ 2 w =
        loopChain (ip.comp (c j)) - ∑ l, S l j • loopChain (e l)) ∧
      (∀ j, ∃ w : singularChain ↥(cutOpen F L.carrier) 2, singularChainBoundary _ 2 w =
        loopChain (im.comp (c j)) - ∑ l, S j l • loopChain (e l)) ∧
      (∀ j (cp cm ca : C(Circle, N)),
        (∀ z, (cp z : EuclideanSpace ℝ (Fin 3)) = (Φ (c j z, 1) : ↥(L.carrier)ᶜ)) →
        (∀ z, (cm z : EuclideanSpace ℝ (Fin 3)) = (Φ (c j z, -1) : ↥(L.carrier)ᶜ)) →
        (∀ z, (ca z : EuclideanSpace ℝ (Fin 3)) = a j z) →
        (∃ w : singularChain N 2, singularChainBoundary N 2 w = loopChain cp - loopChain ca) ∧
        ∃ w : singularChain N 2, singularChainBoundary N 2 w = loopChain cm - loopChain ca) := by
  have h' := h
  obtain ⟨⟨g, hType⟩, hint, hedge, hν, hunit, ho⟩ := h
  have ho' : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0 :=
    fun γ w hγ hw => (ho γ w hγ hw).1
  have hK : IsClosed L.carrier := L.isClosed_carrier
  have hKne : L.carrier.Nonempty := ⟨L 0 0, Set.mem_iUnion.2 ⟨0, Set.mem_range_self _⟩⟩
  have hCF : L.carrier ⊆ F := fun p hp => IsSurfaceWithEdgeAt.mem (hedge p hp) hp
  have hFc : IsCompact F := isCompact_iff_compactSpace.2 hType.compactSpace
  have hFne : F.Nonempty := hKne.mono hCF
  have hB : IsPathConnected (F \ L.carrier) :=
    isPathConnected_diff_of_isSurfaceWithEdgeAt
      (isConnected_iff_connectedSpace.2 hType.connectedSpace) hint hedge
  have hU : IsPathConnected (cutOpen F L.carrier) :=
    isPathConnected_cutOpen hFc hint hedge hKne hB.isConnected.isPreconnected
  have hplanar : ∀ p : F, Surface.IsPlanarAt p ↔ (p : EuclideanSpace ℝ (Fin 3)) ∉ L.carrier :=
    fun p => ⟨fun hpl hp => (hedge p hp).not_isPlanarAt hp hpl,
      fun hp => (hint p ⟨p.2, hp⟩).isPlanarAt⟩
  have hdet : (S - S.transpose).det = 1 :=
    (det_seifertMatrix_sub_transpose hK hFc hint hedge hν hunit ho' hType hplanar
      a hsm b hb S hS).2
  choose γ hγrep hγb using hb
  obtain ⟨u, hu⟩ := hU.nonempty
  have hUpc : PathConnectedSpace ↥(cutOpen F L.carrier) :=
    isPathConnected_iff_pathConnectedSpace.1 hU
  have := hType.connectedSpace
  have hFpc : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  have hpo := h'.exists_pushOff_homs hU x₀ ⟨u, hu⟩ a hsm γ hγrep S hS
  obtain ⟨ε₀, hε₀, Ip, Im, ℓ, hℓp, hℓm, hℓlk, hpush, -⟩ := hpo
  obtain ⟨qm, η, m, hm, hqm, hη, hmC, hcore, hret, hlink⟩ := h'.exists_crossing_meridian 0
  let m' : C(Circle, ↥(L.carrier)ᶜ) := ⟨fun z => ⟨m z, hmC z⟩, m.continuous.subtype_mk _⟩
  -- the linking numbers with the basis determine the classes in the complement
  have hmod := exists_module_of_pushOff_homs_of_crossing.{0} hK hFc hint hedge hν hunit ho' hType
    hB hU x₀ ⟨u, hu⟩ hε₀ Ip Im hpush hqm hη m' hcore hret
  obtain ⟨φ, hφ, hφU, κ, hφm, hκ, hrel, huniv⟩ := hmod
  have := isCyclic_abelianization_complement_knot L (⟨u, hu⟩ : ↥(cutOpen F L.carrier))
  have hφlk := eq_inv_componentLinkingHom_of_linkingWith m hmC hm hlink φ hφ hφm
  have hker := MonoidHom.ker_eq_commutator_of_isCyclic_abelianization φ hφ
  have hp : ∀ i j, ℓ (Ip (b j)) i = S i j := fun i j => by rw [hγb j]; exact hℓp i j
  have hm' : ∀ i j, ℓ (Im (b j)) i = S j i := fun i j => by rw [hγb j]; exact hℓm i j
  have hℓbij := Alexander.bijective_of_det_sub_transpose_eq_one b Ip Im ℓ S hp hm' hdet
    (Alexander.surjective_sub_of_forall_linearMap_eq_zero κ Ip Im huniv fun M _ _ hM G =>
      Alexander.Module.linearMap_eq_zero_of_ker_eq_commutator φ hφ hker hM G)
  -- the dual curves
  have hdual : ∀ i : Fin r, ∃ gd : FundamentalGroup ↥(cutOpen F L.carrier) ⟨u, hu⟩,
      ℓ (Additive.ofMul (Abelianization.of gd)) = Pi.single i 1 := fun i => by
    obtain ⟨y, hy⟩ := hℓbij.2 (Pi.single i 1)
    obtain ⟨gd, rfl⟩ := exists_eq_ofMul_abelianizationOf y
    exact ⟨gd, hy⟩
  choose gd hgd using hdual
  choose e herep hesm using fun i => exists_smooth_representsLoop hFc hCF (gd i)
  -- a neighbourhood of the surface that misses them
  obtain ⟨δ, hδ, hδe⟩ : ∃ δ > 0, ∀ i z,
      ((e i z : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)) ∉ cthickening δ F := by
    let K' : Set (EuclideanSpace ℝ (Fin 3)) :=
      ⋃ i, range fun z => ((e i z : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3))
    have hK' : IsCompact K' := isCompact_iUnion fun i => isCompact_range (by fun_prop)
    have hdis : F ⊆ K'ᶜ := fun x hx hx' => by
      obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx'
      exact (e i z).2 hx
    obtain ⟨δ, hδ, hsub⟩ := hFc.exists_cthickening_subset_open hK'.isClosed.isOpen_compl hdis
    exact ⟨δ, hδ, fun i z hz => hsub hz (mem_iUnion.2 ⟨i, z, rfl⟩)⟩
  -- the collar within it
  obtain ⟨Φ, hΦ, ip, im, hip, him, δp, δm, hΦ0, hΦs, hΦp, hΦm, hrepm⟩ :=
    exists_collar_representsLoop_crossLoop hK hint hν hunit ho' hU ⟨u, hu⟩ (lt_min hε₀ hδ)
      hqm hη m' hcore hret
  have hΦN : ∀ x, ((Φ x : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)) ∈ cthickening δ F := by
    rintro ⟨p, t⟩
    obtain ⟨s, hs, hs'⟩ := hΦs p t
    refine mem_cthickening_of_dist_le _ _ _ _ p.2.1 ?_
    rw [hs', dist_eq_norm, add_sub_cancel_left, norm_smul, hunit p p.2.1, mul_one,
      Real.norm_eq_abs]
    exact hs.trans (min_le_right _ _)
  -- curves of the interior in the classes of the basis
  choose c₁ hc₁pl hc₁rep using fun j => hType.exists_representsLoop_isPlanarAt (γ j)
  let c : Fin r → C(Circle, ↥(F \ L.carrier)) := fun j =>
    ⟨fun z => ⟨c₁ j z, (c₁ j z).2, (hplanar _).1 (hc₁pl j z)⟩,
      (continuous_subtype_val.comp (c₁ j).continuous).subtype_mk _⟩
  choose gp hgp using fun j => FundamentalGroup.exists_representsLoop
    (⟨u, hu⟩ : ↥(cutOpen F L.carrier)) (ip.comp (c j))
  choose gm hgm using fun j => FundamentalGroup.exists_representsLoop
    (⟨u, hu⟩ : ↥(cutOpen F L.carrier)) (im.comp (c j))
  have hclass : ∀ j, Additive.ofMul (Abelianization.of (gp j)) = Ip (b j) ∧
      Additive.ofMul (Abelianization.of (gm j)) = Im (b j) := fun j => by
    rw [hγb j]
    exact hpush ip im
      (fun p => by
        obtain ⟨s, h1, h2, h3⟩ := hΦp p
        exact ⟨s, h1, h2.trans (min_le_left _ _), by rw [hip]; exact h3⟩)
      (fun p => by
        obtain ⟨s, h1, h2, h3⟩ := hΦm p
        exact ⟨s, h1, h2.trans (min_le_left _ _), by rw [him]; exact h3⟩)
      (c j) (gp j) (gm j) (γ j) (hgp j) (hgm j) (hc₁rep j)
  refine ⟨⟨u, hu⟩, e, cthickening δ F, Φ, hΦ.continuous, ip, im, hip, him, ⟨qm, hqm⟩, δp, δm, c,
    hU, hB, fun w => ?_, ?_, hesm, isClosed_cthickening, self_subset_cthickening F, hδe, hΦN,
    fun i j => ?_, fun j => exists_boundary_eq_loopChain_sub_sum hℓbij.1 herep hgd _ (hgp j) ?_,
    fun j => exists_boundary_eq_loopChain_sub_sum hℓbij.1 herep hgd _ (hgm j) ?_,
    fun j cp cm ca hcp hcm hca => ?_⟩
  · have h1 := hφlk (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _ w)
    rwa [MonoidHom.mem_ker.1 (hφU w), eq_comm, inv_eq_one] at h1
  · rw [← hlink]
    exact linkingHom_eq_linkingWith _ _ (L.complementInclusion 0) hrepm m hm fun z => rfl
  · refine ((curveLinkingNumber_eq_toAdd_linkingHom (a j) (e i) (hesm i) (gd i) (herep i)
      ((hsm j).of_le (by simp)) (fun t => by simp only [Circle.periodic_exp t])
      fun t => (a j _).2).trans (hℓlk j _ _ _ (gd i)).symm).trans ?_
    rw [hgd i, Pi.single_apply]
    simp [eq_comm]
  · rw [(hclass j).1]
    exact funext fun i => hp i j
  · rw [(hclass j).2]
    exact funext fun i => hm' i j
  · -- in the neighbourhood: along the collar, then inside the surface
    let inF : C(F, ↥(cthickening δ F)) :=
      ⟨fun x => ⟨x, self_subset_cthickening F x.2⟩, by fun_prop⟩
    obtain ⟨wF, hwF⟩ := exists_boundary_eq_loopChain_sub_of_eq (hc₁rep j) (hγrep j) rfl
    let wN := Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.ofHom inF)).app (op ⦋2⦌)) wF
    have hwN : singularChainBoundary _ 2 wN = loopChain (inF.comp (c₁ j)) - loopChain ca := by
      rw [show wN = singularChainPush 2 inF wF from rfl, singularChainBoundary_singularChainPush,
        hwF, map_sub]
      refine congrArg₂ (· - ·) (lmapDomain_loopChain inF (c₁ j))
        ((lmapDomain_loopChain inF (a j)).trans (congrArg loopChain ?_))
      exact ContinuousMap.ext fun z => Subtype.ext (hca z).symm
    have hend : ∀ (t : ℝ) (ct : C(Circle, ↥(cthickening δ F))),
        (∀ z, (ct z : EuclideanSpace ℝ (Fin 3)) = (Φ (c j z, t) : ↥(L.carrier)ᶜ)) →
        ∃ w : singularChain ↥(cthickening δ F) 2,
          singularChainBoundary _ 2 w = loopChain ct - loopChain ca := fun t ct hct => by
      let G : C(unitInterval × Circle, ↥(cthickening δ F)) :=
        ⟨fun x => ⟨(Φ (c j x.2, (x.1 : ℝ) * t) : ↥(L.carrier)ᶜ), hΦN _⟩,
          Continuous.subtype_mk (continuous_subtype_val.comp (hΦ.continuous.comp (by fun_prop))) _⟩
      refine ⟨annulusChain G + wN, ?_⟩
      rw [map_add, singularChainBoundary_annulusChain G (inF.comp (c₁ j)) ct
        (fun z => Subtype.ext (by
          show ((Φ (c j z, (0 : ℝ) * t) : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)) = _
          rw [zero_mul, hΦ0]
          rfl))
        (fun z => Subtype.ext (by
          show ((Φ (c j z, (1 : ℝ) * t) : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)) = _
          rw [one_mul, hct])), hwN, sub_add_sub_cancel]
    exact ⟨hend 1 cp hcp, hend (-1) cm hcm⟩

end Knot
