/-
An integral class of odd square on the complex projective plane.
-/
import Mathlib.Algebra.Module.CharacterModule
import Canon.Lemmas.Kirby.ProjectivePlaneSignature
import Canon.Lemmas.Manifold.FundamentalClassGenerator

/-!
# The projective plane has an integral class of square one

The line at infinity generates the integral `2`-cycles of the projective plane up to boundaries,
so an integral cocycle takes the value one on it.  Read with real coefficients it is cohomologous
to the two cocycles that compute the signature, so its cup square is one on a fundamental cycle.
Reduced modulo two it shows that the plane has nonzero second Wu class.

## Main results

* `Kirby.ProjectivePlane.exists_int_cocycle_cup_self_eq_one`.
* `Kirby.ProjectivePlane.exists_mod_two_cocycle_cup_self_notMem`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory Simplicial Opposite Set Function Module AlgebraicTopology

noncomputable section

namespace Kirby

namespace ProjectivePlane

/-- The two-sphere. -/
private abbrev S2 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- Every integral `2`-cycle is a multiple of the line up to a boundary. -/
theorem exists_boundary_eq_sub_zsmul_line {o : Manifold.Orientation (𝓡 2) S2}
    {μ : singularChain S2 2} (hμ : Manifold.IsFundamentalCycle o μ)
    {c : singularChain ProjectivePlane 2}
    (hc : singularChainBoundary ProjectivePlane 2 c = 0) :
    ∃ (k : ℤ) (w : singularChain ProjectivePlane 3), singularChainBoundary ProjectivePlane 3 w =
      c - k • singularChainPush 2 (line isLinePair_infinity) μ := by
  obtain ⟨e, u, hu, he⟩ := homologousRel_compl_origin (j := 0) zero_le_one c
    (by rw [hc]; exact Submodule.zero_mem _)
  obtain ⟨v, rfl⟩ := hu
  let ι : C(↥({origin}ᶜ : Set ProjectivePlane), ProjectivePlane) :=
    (ContinuousMap.id _).restrict {origin}ᶜ
  change singularChainBoundary ProjectivePlane 3 e = 0 - c - singularChainPush 2 ι v at he
  have hv : singularChainBoundary _ 2 v = 0 := by
    apply singularChainPush_injective 1 (f := ι) fun _ _ h => Subtype.ext h
    have h0 := congrArg (singularChainBoundary ProjectivePlane 2) he
    have hdd : singularChainBoundary ProjectivePlane 2
        (singularChainBoundary ProjectivePlane 3 e) = 0 :=
      singularChainBoundary_singularChainBoundary 1 e
    rw [hdd, map_sub, map_sub, hc, map_zero, sub_zero, zero_sub, eq_comm, neg_eq_zero,
      singularChainBoundary_singularChainPush] at h0
    rw [map_zero]
    exact h0
  obtain ⟨H⟩ := homotopic_infinityLine_sphereProj
  obtain ⟨b, hb⟩ := exists_boundary_eq_mapDomain_sub_of_homotopy
    ((ContinuousMap.Homotopy.refl ι).comp H) v hv
  have hr : singularChainBoundary S2 2 (singularChainPush 2 sphereProj v) = 0 := by
    rw [singularChainBoundary_singularChainPush, hv, map_zero]
  have : ConnectedSpace S2 := Subtype.connectedSpace
    (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  obtain ⟨k, w, hw⟩ := hμ.exists_boundary_eq_sub_zsmul hr
  have hline : ι.comp infinityLine = line isLinePair_infinity := rfl
  have hb' : singularChainBoundary ProjectivePlane 3 b = singularChainPush 2 ι v -
      singularChainPush 2 (line isLinePair_infinity) (singularChainPush 2 sphereProj v) := by
    rw [← singularChainPush_comp, ← hline]
    exact hb
  refine ⟨-k, -e - b - singularChainPush 3 (line isLinePair_infinity) w, ?_⟩
  rw [map_sub, map_sub, map_neg, he, hb', singularChainBoundary_singularChainPush, hw, map_sub,
    map_zsmul]
  module

/-- An integral cocycle takes the value one on the line. -/
theorem exists_int_cocycle_line_eq_one {o : Manifold.Orientation (𝓡 2) S2}
    {μ : singularChain S2 2} (hμ : Manifold.IsFundamentalCycle o μ) :
    ∃ A : singularCochain ProjectivePlane ℤ 2,
      singularCoboundary ℤ ProjectivePlane ℤ 2 A = 0 ∧
        Finsupp.linearCombination ℤ A (singularChainPush 2 (line isLinePair_infinity) μ) = 1 := by
  obtain ⟨a, ha, -, haμ⟩ := exists_cocycle_isVanishingOn_affine hμ 0
  have haμ' : Finsupp.linearCombination ℤ a
      (singularChainPush 2 (line isLinePair_infinity) μ) = 1 := haμ
  have hab : ∀ w : singularChain ProjectivePlane 3,
      Finsupp.linearCombination ℤ a (singularChainBoundary ProjectivePlane 3 w) = 0 := fun w => by
    rw [← linearCombination_singularCoboundary_eq (R := ℝ), ha, Finsupp.linearCombination_zero,
      LinearMap.zero_apply]
  let D : singularChain ProjectivePlane 2 →+ singularChain ProjectivePlane 1 :=
    AddMonoidHom.mk' (fun c => singularChainBoundary ProjectivePlane 2 c)
      (fun x y => map_add _ x y)
  -- the real cocycle is integral on cycles, so modulo one it extends over the boundary map
  haveI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hQ : Module.Baer ℤ (AddCircle (1 : ℝ)) := by apply Module.Baer.of_divisible
  obtain ⟨q, hqs, hq0⟩ : ∃ q : ℝ →+ AddCircle (1 : ℝ), Function.Surjective q ∧
      ∀ x, q x = 0 ↔ ∃ n : ℤ, (n : ℝ) = x := by
    refine ⟨QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)),
      QuotientAddGroup.mk'_surjective _, fun x => ?_⟩
    have h : QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) x = 0 ↔
        x ∈ AddSubgroup.zmultiples (1 : ℝ) := QuotientAddGroup.eq_zero_iff x
    exact h.trans (by simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one])
  have hint : ∀ c, D c = 0 → q (Finsupp.linearCombination ℤ a c) = 0 := fun c hc => by
    obtain ⟨k, w, hw⟩ := exists_boundary_eq_sub_zsmul_line hμ hc
    have h := hab w
    rw [hw, map_sub, map_zsmul, haμ', sub_eq_zero, zsmul_eq_mul, mul_one] at h
    exact (hq0 _).2 ⟨k, h.symm⟩
  have hinv : ∀ c c', D c = D c' →
      q (Finsupp.linearCombination ℤ a c) = q (Finsupp.linearCombination ℤ a c') :=
    fun c c' h => by
      rw [← sub_eq_zero, ← map_sub, ← map_sub]
      exact hint _ (by rw [map_sub, h, sub_self])
  have hrange : ∀ b : D.range, ∃ c, D c = b.1 := fun b => AddMonoidHom.mem_range.1 b.2
  choose s hs using hrange
  let G : D.range →+ AddCircle (1 : ℝ) :=
    AddMonoidHom.mk' (fun b => q (Finsupp.linearCombination ℤ a (s b))) (fun b b' => by
      have e : D (s b + s b') = b.1 + b'.1 := by rw [map_add, hs, hs]
      exact (hinv (s (b + b')) (s b + s b') ((hs (b + b')).trans e.symm)).trans
        ((congrArg q (map_add _ (s b) (s b'))).trans (map_add q _ _)))
  obtain ⟨ψ, hψ⟩ := hQ.extension_property_addMonoidHom D.range.subtype
    (fun _ _ h => Subtype.ext h) G
  have hψD : ∀ c, ψ (D c) = q (Finsupp.linearCombination ℤ a c) := fun c => by
    have h1 : ψ (D c) = q (Finsupp.linearCombination ℤ a (s ⟨D c, c, rfl⟩)) :=
      DFunLike.congr_fun hψ ⟨D c, c, rfl⟩
    exact h1.trans (hinv (s ⟨D c, c, rfl⟩) c (hs ⟨D c, c, rfl⟩))
  have hex : ∀ τ, ∃ x, q x = ψ (Finsupp.single τ 1) := fun τ => hqs _
  choose η hη using hex
  have hlift : q.comp (Finsupp.linearCombination ℤ η).toAddMonoidHom = ψ :=
    Finsupp.addHom_ext' fun τ => AddMonoidHom.ext_int (by
      change q (Finsupp.linearCombination ℤ η (Finsupp.single τ 1)) = ψ (Finsupp.single τ 1)
      rw [Finsupp.linearCombination_single, one_smul]
      exact hη τ)
  have hval : ∀ σ, ∃ n : ℤ, (n : ℝ) =
      a σ - Finsupp.linearCombination ℤ η (D (Finsupp.single σ 1)) := fun σ => (hq0 _).1 (by
    have h1 : q (Finsupp.linearCombination ℤ η (D (Finsupp.single σ 1))) =
        ψ (D (Finsupp.single σ 1)) := DFunLike.congr_fun hlift _
    rw [map_sub, sub_eq_zero, h1, hψD, Finsupp.linearCombination_single, one_smul])
  choose A hA using hval
  have hcast : ∀ c : singularChain ProjectivePlane 2,
      ((Finsupp.linearCombination ℤ A c : ℤ) : ℝ) =
        Finsupp.linearCombination ℤ a c - Finsupp.linearCombination ℤ η (D c) := by
    have h : (Int.castAddHom ℝ).comp (Finsupp.linearCombination ℤ A).toAddMonoidHom =
        (Finsupp.linearCombination ℤ a).toAddMonoidHom -
          (Finsupp.linearCombination ℤ η).toAddMonoidHom.comp D :=
      Finsupp.addHom_ext' fun σ => AddMonoidHom.ext_int (by
        change ((Finsupp.linearCombination ℤ A (Finsupp.single σ 1) : ℤ) : ℝ) =
          Finsupp.linearCombination ℤ a (Finsupp.single σ 1) -
            Finsupp.linearCombination ℤ η (D (Finsupp.single σ 1))
        rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
          one_smul, hA])
    exact fun c => DFunLike.congr_fun h c
  have hAb : ∀ w : singularChain ProjectivePlane 3,
      Finsupp.linearCombination ℤ A (singularChainBoundary ProjectivePlane 3 w) = 0 := fun w => by
    have h := hcast (singularChainBoundary ProjectivePlane 3 w)
    have h0 : D (singularChainBoundary ProjectivePlane 3 w) = 0 :=
      singularChainBoundary_singularChainBoundary 1 w
    rw [hab w, h0, map_zero, sub_zero] at h
    exact_mod_cast h
  refine ⟨A, ?_, ?_⟩
  · funext σ
    have h : Finsupp.linearCombination ℤ (singularCoboundary ℤ ProjectivePlane ℤ 2 A)
        (Finsupp.single σ 1) = 0 := by
      rw [linearCombination_singularCoboundary_eq (R := ℤ)]
      exact hAb _
    rw [Finsupp.linearCombination_single, one_smul] at h
    exact h
  · have h := hcast (singularChainPush 2 (line isLinePair_infinity) μ)
    have h0 : D (singularChainPush 2 (line isLinePair_infinity) μ) = 0 := by
      change singularChainBoundary ProjectivePlane 2
        (singularChainPush 2 (line isLinePair_infinity) μ) = 0
      rw [singularChainBoundary_singularChainPush, hμ.boundary_eq_zero, map_zero]
    rw [haμ', h0, map_zero, sub_zero] at h
    exact_mod_cast h

/-- **An integral cocycle of cup square one.** -/
theorem exists_int_cocycle_cup_self_eq_one :
    ∃ (z : singularChain ProjectivePlane 4) (A : singularCochain ProjectivePlane ℤ 2),
      singularChainBoundary ProjectivePlane 4 z = 0 ∧
        singularCoboundary ℤ ProjectivePlane ℤ 2 A = 0 ∧
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 A A) z = 1 := by
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace orientation (n := 4)
    finrank_euclideanSpace_fin
  obtain ⟨o, ho⟩ := exists_preservesAt_planeParam
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o (n := 2)
    finrank_euclideanSpace_fin
  obtain ⟨A, hA, hAμ⟩ := exists_int_cocycle_line_eq_one hμ
  refine ⟨z, A, hz.boundary_eq_zero, hA, ?_⟩
  obtain ⟨a, ha, hav, haμ⟩ := exists_cocycle_isVanishingOn_affine hμ 0
  obtain ⟨b, hb, hbv, hbμ⟩ := exists_cocycle_isVanishingOn_affine hμ 1
  have hval : ∀ {φ : singularCochain ProjectivePlane ℝ 2} {c c' : singularChain ProjectivePlane 2}
      {w : singularChain ProjectivePlane 3}, singularCoboundary ℝ ProjectivePlane ℝ 2 φ = 0 →
      singularChainBoundary ProjectivePlane 3 w = c - c' →
      Finsupp.linearCombination ℤ φ c = Finsupp.linearCombination ℤ φ c' := by
    intro φ c c' w hφ hw
    have h1 : Finsupp.linearCombination ℤ φ (singularChainBoundary ProjectivePlane 3 w) = 0 := by
      rw [← linearCombination_singularCoboundary_eq (R := ℝ), hφ, Finsupp.linearCombination_zero,
        LinearMap.zero_apply]
    rwa [hw, map_sub, sub_eq_zero] at h1
  obtain ⟨w₁, hw₁⟩ := exists_boundary_eq_front hμ.boundary_eq_zero
  obtain ⟨w₂, hw₂⟩ := exists_boundary_eq_back hμ.boundary_eq_zero
  have hbox := singularChainBoundary_boxChain_mem boxMap (A := affine 0) (B := affine 1)
    (fun q hq => by
      by_contra h
      obtain ⟨h0, h1⟩ := boxMap_notMem_affine_zero h
      rw [h0, h1] at hq
      norm_num at hq)
    (fun q hq => by
      by_contra h
      obtain ⟨h0, h1⟩ := boxMap_notMem_affine_one h
      rw [h0, h1] at hq
      norm_num at hq)
  have hzc := hz.boundary_eq_zero
  have hab : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a b) z = 1 := by
    rw [(linearCombination_cochainCup_eq_of_homologousRel (isOpen_affine 0) (isOpen_affine 1)
      compl_origin_subset ha hb hav hbv (by rw [hzc]; exact Submodule.zero_mem _) hbox
      (homologousRel_fundamentalCycle_boxChain hz)).1]
    exact linearCombination_cochainCup_boxMap hμ ho ha hb hav hbv ((hval ha hw₁).trans haμ)
      ((hval hb hw₂).trans ((hval hb hw₁).trans hbμ))
  let r : singularCochain ProjectivePlane ℝ 2 := fun σ => (A σ : ℝ)
  have hr : singularCoboundary ℝ ProjectivePlane ℝ 2 r = 0 := by
    funext σ
    have h := congrFun hA σ
    simp only [singularCoboundary_apply_eq_sum, zsmul_eq_mul, Pi.zero_apply] at h ⊢
    simpa [r] using congrArg (Int.cast : ℤ → ℝ) h
  have hcast : ∀ {k : ℕ} (φ : singularCochain ProjectivePlane ℤ k)
      (c : singularChain ProjectivePlane k),
      Finsupp.linearCombination ℤ (fun σ => (φ σ : ℝ)) c =
        ((Finsupp.linearCombination ℤ φ c : ℤ) : ℝ) := fun φ c => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Int.cast_sum, zsmul_eq_mul]
  have hrμ : Finsupp.linearCombination ℤ r (singularChainPush 2 (line isLinePair_infinity) μ) =
      1 := by
    rw [hcast, hAμ, Int.cast_one]
  obtain ⟨η, hη⟩ := exists_coboundary_eq_sub hμ hr ha (hrμ.trans haμ.symm)
  obtain ⟨η', hη'⟩ := exists_coboundary_eq_sub hμ hr hb (hrμ.trans hbμ.symm)
  have e : cochainCup (LinearMap.mul ℝ ℝ) 2 2 r r = cochainCup (LinearMap.mul ℝ ℝ) 2 2 a b +
      cochainCup (LinearMap.mul ℝ ℝ) 2 2 (singularCoboundary ℝ ProjectivePlane ℝ 1 η) b +
      cochainCup (LinearMap.mul ℝ ℝ) 2 2 r (singularCoboundary ℝ ProjectivePlane ℝ 1 η') := by
    rw [hη, hη', ← LinearMap.add_apply, ← map_add, add_sub_cancel, ← map_add, add_sub_cancel]
  have hone : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 r r) z = 1 := by
    have h1 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4
        (singularCoboundary ℝ ProjectivePlane ℝ 1 η) b) z = 0 :=
      linearCombination_cochainCupAux_coboundary_left_of_cycle (by omega) hzc η hb
    have h2 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4 r
        (singularCoboundary ℝ ProjectivePlane ℝ 1 η')) z = 0 :=
      linearCombination_cochainCupAux_coboundary_right_of_cycle (by omega) hzc η' hr
    rw [e, linearCombination_add_cochain, linearCombination_add_cochain, hab]
    exact add_eq_left.2 h2 |>.trans (add_eq_left.2 h1)
  have hc : cochainCup (LinearMap.mul ℝ ℝ) 2 2 r r =
      fun σ => ((cochainCup (LinearMap.mul ℤ ℤ) 2 2 A A σ : ℤ) : ℝ) := funext fun σ => by
    exact (Int.cast_mul _ _).symm
  rw [hc, hcast] at hone
  exact_mod_cast hone

/-- **A nonzero square modulo two.**  Some mod-2 cocycle of the plane has a cup square which is
no coboundary. -/
theorem exists_mod_two_cocycle_cup_self_notMem :
    ∃ φ ∈ relativeCocycles (ZMod 2) ProjectivePlane (ZMod 2) (∅ : Set ProjectivePlane) 2,
      cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 φ φ ∉
        relativeCoboundaries (ZMod 2) ProjectivePlane (ZMod 2) (∅ : Set ProjectivePlane) 4 := by
  obtain ⟨z, A, hz, hA, hone⟩ := exists_int_cocycle_cup_self_eq_one
  refine ⟨fun σ => (A σ : ZMod 2), ⟨mem_relativeCochains_iff_forall.2 fun σ hσ =>
    (hσ (stdSimplex.vertex 0)).elim, mem_singularCocycles_iff.2 ?_⟩, fun h => ?_⟩
  · funext σ
    have h := congrFun hA σ
    simp only [singularCoboundary_apply_eq_sum, zsmul_eq_mul, Pi.zero_apply] at h ⊢
    simpa using congrArg (Int.cast : ℤ → ZMod 2) h
  obtain ⟨η, -, hη⟩ := mem_relativeCoboundaries_succ_iff.1 h
  have h1 : Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 (fun σ => (A σ : ZMod 2))
        fun σ => (A σ : ZMod 2)) z = 0 := by
    rw [← hη, linearCombination_singularCoboundary_eq (R := ZMod 2)]
    exact (congrArg _ hz).trans (map_zero _)
  have hcup : (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 (fun σ => (A σ : ZMod 2))
      fun σ => (A σ : ZMod 2)) =
      fun σ => ((cochainCup (LinearMap.mul ℤ ℤ) 2 2 A A σ : ℤ) : ZMod 2) :=
    funext fun σ => (Int.cast_mul _ _).symm
  have h2 : Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 (fun σ => (A σ : ZMod 2))
        fun σ => (A σ : ZMod 2)) z = 1 := by
    rw [hcup, ← Int.cast_one, ← hone]
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Int.cast_sum, zsmul_eq_mul]
  exact zero_ne_one (h1.symm.trans h2)

end ProjectivePlane

end Kirby
