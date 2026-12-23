/-
The monodromies of meridians and parallels in the exterior of a cable.
-/
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Kirby.CableSpace.Monodromy
import Canon.Lemmas.Kirby.CableSpace.Tube
import Canon.Lemmas.Knot.ExteriorRetraction

/-!
# Classes in the exterior of a cable

A covering with commutative group of the exterior of a cable has on the meridian of a component of
the link the product of the monodromies of the meridians of its copies, and on its parallel the
monodromy of the parallel of any copy.  In the three-sphere the monodromy of the parallel of a
component is the product of those of the meridians to the powers given by the linking matrix.
So a class which is `1` on all meridians of the cable is `a i` on the meridian of the `i`-th
component and `∑ l, B i l * a l` on the circle factor of its cable space.

## Main results

* `Knot.Tube.monodromy_meridian_eq_prod`, `Knot.Tube.monodromy_parallel_eq`: in the cable space.
* `Knot.Tube.monodromy_parallel_eq_prod_zpow`: the linking formula in the exterior of a link.
-/

open scoped Manifold ContDiff Topology
open Set Metric FundamentalGroup unitInterval

noncomputable section

universe u

namespace IsQuotientCoveringMap

variable {F A G : Type u} [TopologicalSpace F] [TopologicalSpace A] {q : F → A} [CommGroup G]
  [MulAction G F]

/-- The monodromies of closed curves, through any connecting paths, form a homomorphism of the
fundamental group. -/
theorem exists_monodromyHom (hq : IsQuotientCoveringMap q G) (b₀ : A) :
    ∃ ξ : FundamentalGroup A b₀ →* G, ∀ (b : A) (P : Path b b₀) (γ : Path b b) (f : C(ℝ, A)),
      (∀ s : I, f s = γ s) → ∀ (L : C(ℝ, F)) (t : G), (∀ x, q (L x) = f x) →
        (∀ x, L (x + 1) = t • L x) →
          ξ (fundamentalGroupMulEquivOfPath P (fromPath (Path.Homotopic.Quotient.mk γ))) = t := by
  obtain ⟨e, he⟩ := hq.surjective b₀
  refine ⟨({ toFun := MulOpposite.unop, map_one' := rfl, map_mul' := fun _ _ => mul_comm _ _ } :
      Gᵐᵒᵖ →* G).comp
    (hq.fundamentalGroupToMulOpposite ⟨e, he⟩), fun b P γ f hf L t hL ht => ?_⟩
  set w := fundamentalGroupMulEquivOfPath P (fromPath (Path.Homotopic.Quotient.mk γ))
  have hw : hq.fundamentalGroupToMulOpposite ⟨e, he⟩ w = MulOpposite.op t := by
    rw [hq.fundamentalGroupToMulOpposite_apply_eq_Iff, MulOpposite.unop_op,
      show w = _ from fundamentalGroupMulEquivOfPath_apply P _,
      IsCoveringMap.monodromy_trans_apply, IsCoveringMap.monodromy_trans_apply]
    set e₁ := hq.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk P.symm) ⟨e, he⟩
    have hb : q (L 0) = b := by rw [hL, ← Icc.coe_zero, hf, γ.source]
    obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 (e₁.2.trans hb.symm)
    have hturn : hq.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) e₁ =
        hq.toPermFiber b t e₁ := by
      have := hq.toContinuousConstSMul
      refine Subtype.ext ?_
      rw [hq.toPermFiber_apply_apply_coe]
      let Γ : C(I, F) := ⟨fun s => g • L s, by fun_prop⟩
      have key := (hq.isCoveringMap.eq_liftPath_iff' (Γ := Γ) (γ := (γ : C(I, A)))
        (γ.source.trans e₁.2.symm)).2
        ⟨funext fun s => by simp [Γ, hq.map_smul, hL, hf], by simpa [Γ] using hg⟩
      refine (congrArg (fun Δ : C(I, F) => Δ 1) key.symm).trans ?_
      simp only [Γ, ContinuousMap.coe_mk, Icc.coe_one, ← hg]
      rw [show L 1 = t • L 0 by simpa using ht 0, smul_smul, smul_smul, mul_comm]
    have hback : hq.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk P) e₁ = ⟨e, he⟩ := by
      rw [← IsCoveringMap.monodromy_trans_apply, ← Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.reflSymmTrans P).symm⟩,
        Path.Homotopic.Quotient.mk_refl, IsCoveringMap.monodromy_refl, id]
    rw [show toPath (fromPath (Path.Homotopic.Quotient.mk γ)) = Path.Homotopic.Quotient.mk γ from
      rfl, hturn, hq.monodromy_toPermFiber, hback, hq.toPermFiber_apply_apply_coe]
  simp only [MonoidHom.comp_apply, hw]
  rfl

end IsQuotientCoveringMap

namespace Knot.Tube

variable {M F G : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace F] [CommGroup G] [MulAction G F] {n : ℕ} {L : Link (𝓡 3) M n}
  (T : Tube L) (a : Fin n → ℕ) {q : F → ↥(T.cableTube a).exterior}

private theorem mem_exterior_of_mem_cableDisc (i : Fin n) (t : ℝ) {z : ℂ}
    (hz : z ∈ cableDisc (a i)) : T i (t, z) ∈ (T.cableTube a).exterior :=
  T.exterior_cableTube a ▸ Or.inr (mem_iUnion.2 ⟨i, (t, z), ⟨mem_univ _, hz⟩, rfl⟩)

/-- **Meridians**: the monodromy of the meridian of a component is the product of those of the
meridians of its copies. -/
theorem monodromy_meridian_eq_prod (hq : IsQuotientCoveringMap q G) (i : Fin n)
    {Λ : C(ℝ, F)} {t : G}
    (hΛ : ∀ x, (q (Λ x) : M) = T i (0, Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)))
    (ht : ∀ x, Λ (x + 1) = t • Λ x) {N : Fin (a i) → C(ℝ, F)} {s : Fin (a i) → G}
    (hN : ∀ j x, (q (N j x) : M) = T.cableTube a (finSigmaFinEquiv ⟨i, j⟩)
      (0, Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)))
    (hs : ∀ j x, N j (x + 1) = s j • N j x) : t = ∏ j, s j := by
  have hexp : ∀ x : ℝ, ‖Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)‖ = 1 := fun x =>
    Complex.norm_exp_ofReal_mul_I _
  have hper : ∀ x : ℝ, Complex.exp ((2 * Real.pi * (x + 1) : ℝ) * Complex.I) =
      Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) := fun x => by
    rw [show (2 * Real.pi * (x + 1)) = 2 * Real.pi * x + 2 * Real.pi by ring]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  let κ : C(↥(cableDisc (a i)), ↥(T.cableTube a).exterior) :=
    ⟨fun z => ⟨T i (0, z), T.mem_exterior_of_mem_cableDisc a i 0 z.2⟩,
      ((T.continuous i).comp (by fun_prop)).subtype_mk _⟩
  have hmem : ∀ (v : I) (x : ℝ),
      (1 + (v : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) ∈ cableDisc (a i) := by
    intro v x
    have h : ‖(1 + (v : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)‖ = 1 + v := by
      rw [norm_mul, hexp, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith [v.2.1])]
    exact mem_cableDisc_of_one_le (by linarith [v.2.1]) (by linarith [v.2.2])
  let rim : C(ℝ, ↥(cableDisc (a i))) :=
    ⟨fun x => ⟨(2 : ℂ) * Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I), by
      have h := hmem 1 x
      norm_num at h ⊢
      exact h⟩, by fun_prop⟩
  obtain ⟨R, r, hR, hr⟩ := hq.exists_monodromy (κ.comp rim) fun x => by
    simp only [ContinuousMap.comp_apply, κ, rim, ContinuousMap.coe_mk]
    exact Subtype.ext (congrArg (fun w : ℂ => T i (0, 2 * w)) (hper x))
  have htr : t = r := by
    refine hq.monodromy_eq_of_homotopy
      ⟨fun p => κ ⟨_, hmem p.1 p.2⟩, by fun_prop⟩ (fun v x => ?_) (fun x => ?_) ht (fun x => ?_) hr
    · simp only [ContinuousMap.coe_mk]
      exact Subtype.ext (congrArg (fun w : ℂ => T i (0, (1 + (v : ℝ) : ℂ) * w)) (hper x))
    · exact Subtype.ext ((hΛ x).trans (by simp [κ]))
    · exact (hR x).trans (Subtype.ext (by simp [κ, rim]; norm_num))
  refine htr.trans ?_
  let hole : Fin (a i) → C(ℝ, ↥(cableDisc (a i))) := fun j =>
    ⟨fun x => ⟨cableCentre (a i) j +
        cableRadius (a i) * Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I), by
      rw [← cablePlug_circle j (hexp x)]
      refine ⟨(norm_cablePlug_lt j _).le.trans (by norm_num), fun l => ?_⟩
      rcases eq_or_ne l j with rfl | h
      · exact not_lt.1 fun h => ((norm_cablePlug_sub_lt_iff l _).1 h).ne (hexp x)
      · by_contra hl
        obtain ⟨w, -, hw⟩ := exists_cablePlug_eq l (not_le.1 hl)
        exact h (cablePlug_injective hw).1⟩, by fun_prop⟩
  refine hq.monodromy_rim_eq_prod (cableCentre (a i)) two_pos
    (by unfold cableRadius; positivity) (fun j => ?_) (fun j l h => ?_) κ rim
    (fun x => rfl) hole (fun j x => rfl) hR hr
    (fun j x => Subtype.ext ((hN j x).trans ?_)) hs
  · linarith [abs_cableCentre_add_le j, cableRadius_pos j]
  · linarith [cableCentre_add_le h, cableRadius_pos j]
  · rw [cableTube_apply, Equiv.symm_apply_apply]
    exact congrArg (fun w : ℂ => T i (0, w)) (cablePlug_circle j (hexp x))

/-- **The circle factor**: a component's parallel and that of each of its copies have the same
monodromy. -/
theorem monodromy_parallel_eq (hq : IsQuotientCoveringMap q G) (i : Fin n) (j : Fin (a i))
    {Λ : C(ℝ, F)} {t : G} (hΛ : ∀ x, (q (Λ x) : M) = T i (2 * Real.pi * x, 1))
    (ht : ∀ x, Λ (x + 1) = t • Λ x) {N : C(ℝ, F)} {s : G}
    (hN : ∀ x, (q (N x) : M) = T.cableTube a (finSigmaFinEquiv ⟨i, j⟩) (2 * Real.pi * x, 1))
    (hs : ∀ x, N (x + 1) = s • N x) : t = s := by
  have hin : ∀ l : Fin (a i), |cableCentre (a i) l| + cableRadius (a i) ≤ 2 := fun l => by
    linarith [abs_cableCentre_add_le l, cableRadius_pos l]
  have hc := IsQuotientCoveringMap.contractibleSpace_half (cableCentre (a i)) zero_le_two hin
    (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
  let S := {z : ↥(cableDisc (a i)) | 0 ≤ (1 : ℝ) * (z : ℂ).im}
  have : ContractibleSpace ↥S := hc
  have h1 : (1 : ℂ) ∈ cableDisc (a i) := mem_cableDisc_of_one_le (by simp) (by norm_num)
  have hj : cablePlug (a i) j 1 ∈ cableDisc (a i) := by
    refine ⟨(norm_cablePlug_lt j _).le.trans (by norm_num), fun l => ?_⟩
    rcases eq_or_ne l j with rfl | h
    · exact not_lt.1 fun h => ((norm_cablePlug_sub_lt_iff l _).1 h).ne norm_one
    · by_contra hl
      obtain ⟨w, -, hw⟩ := exists_cablePlug_eq l (not_le.1 hl)
      exact h (cablePlug_injective hw).1
  have h1S : (⟨1, h1⟩ : ↥(cableDisc (a i))) ∈ S := by show 0 ≤ (1 : ℝ) * (1 : ℂ).im; simp
  have hjS : (⟨_, hj⟩ : ↥(cableDisc (a i))) ∈ S := by
    show 0 ≤ (1 : ℝ) * (cablePlug (a i) j 1).im
    simp [cablePlug_circle j norm_one]
  let P : Path (⟨⟨1, h1⟩, h1S⟩ : ↥S) ⟨⟨_, hj⟩, hjS⟩ :=
    PathConnectedSpace.somePath _ _
  refine hq.monodromy_eq_of_homotopy ⟨fun p => ⟨T i (2 * Real.pi * p.2, ((P p.1 : ↥S) : ℂ)),
      T.mem_exterior_of_mem_cableDisc a i _ (P p.1).1.2⟩,
      ((T.continuous i).comp (by fun_prop)).subtype_mk _⟩
    (fun v x => Subtype.ext ?_) (fun x => Subtype.ext ((hΛ x).trans ?_)) ht
    (fun x => Subtype.ext ((hN x).trans ?_)) hs
  · show T i (2 * Real.pi * (x + 1), _) = T i (2 * Real.pi * x, _)
    rw [mul_add, mul_one]
    exact T.periodic i _ _
  · simp
  · rw [cableTube_apply, Equiv.symm_apply_apply]
    simp [ContinuousMap.coe_mk]

/-- **Linking**: in the exterior of a link of the three-sphere the monodromy of a parallel is the
product of those of the meridians to the powers of the linking matrix of the tube. -/
theorem monodromy_parallel_eq_prod_zpow {F G : Type} [TopologicalSpace F] [CommGroup G]
    [MulAction G F] {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {q : F → ↥T.exterior}
    (hq : IsQuotientCoveringMap q G) {μ Λ : Fin n → C(ℝ, F)} {s t : Fin n → G}
    (hμ : ∀ i x, (q (μ i x) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T i (0, Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)))
    (hs : ∀ i x, μ i (x + 1) = s i • μ i x)
    (hΛ : ∀ i x, (q (Λ i x) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T i (2 * Real.pi * x, 1))
    (ht : ∀ i x, Λ i (x + 1) = t i • Λ i x) (i : Fin n) :
    t i = ∏ l, s l ^ L.linkingMatrix (fun l => (T.corePair l).sphereLinkingNumber 0 1) i l := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := (isPathConnected_iff_pathConnectedSpace.1
    (Manifold3.isPathConnected_complement_of_tube T) : PathConnectedSpace L.complement)
  let y₀ := T.basePoint i
  let P : ∀ l, Path (T.basePoint l) y₀ := fun l => PathConnectedSpace.somePath _ _
  obtain ⟨ξ₀, hξ₀⟩ := hq.exists_monodromyHom (T.exteriorRetraction y₀)
  let ζ : FundamentalGroup L.complement y₀ →* G :=
    ξ₀.comp (FundamentalGroup.map T.exteriorRetraction y₀)
  have hζ : ∀ (l : Fin n) (γ : Path (T.basePoint l) (T.basePoint l)) (N : C(ℝ, F)) (g : G),
      (∀ v : I, ((γ v : L.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = q (N v)) →
      (∀ x, N (x + 1) = g • N x) →
      ζ (fundamentalGroupMulEquivOfPath (P l) (fromPath (Path.Homotopic.Quotient.mk γ))) = g := by
    intro l γ N g hγ hg
    have hf : ∀ v : I, q (N v) = T.exteriorRetraction (γ v) := fun v => by
      rw [← T.exteriorRetraction_exteriorInclusion (q (N v))]
      exact congrArg _ (Subtype.ext (hγ v).symm)
    have h := hξ₀ _ ((P l).map T.exteriorRetraction.continuous)
      (γ.map T.exteriorRetraction.continuous) ⟨fun x => q (N x),
        hq.isCoveringMap.continuous.comp N.continuous⟩ hf N g (fun _ => rfl) hg
    rw [← h]
    simp only [ζ, MonoidHom.comp_apply]
    congr 1
    rw [fundamentalGroupMulEquivOfPath_apply, fundamentalGroupMulEquivOfPath_apply]
    rw [show toPath (fromPath (Path.Homotopic.Quotient.mk γ)) =
      Path.Homotopic.Quotient.mk γ from rfl, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans]
    exact congrArg Path.Homotopic.Quotient.mk ((Path.map_trans ..).trans
      (congrArg₂ Path.trans rfl (Path.map_trans ..)))
  have hmer : ∀ l, ζ (fundamentalGroupMulEquivOfPath (P l)
      (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop l 1 0)))) = s l := fun l =>
    hζ l _ (μ l) _ (fun v => by rw [hμ, coe_torusLoop]; push_cast; ring_nf) (hs l)
  obtain ⟨ξ, hξm, hξp⟩ := T.exists_monoidHom_linkingMatrix hT P fun l => Additive.ofMul (s l)
  let ξ' : FundamentalGroup L.complement y₀ →* G :=
    (MulEquiv.multiplicativeAdditive G).toMonoidHom.comp ξ
  have heq : ζ = ξ' := MonoidHom.ext fun y => div_eq_one.1 <|
    (MonoidHom.div_apply ζ ξ' y).symm.trans (T.eq_one_of_forall_torusLoop (ζ / ξ') P (fun l => by
      rw [MonoidHom.div_apply, div_eq_one, hmer]
      simp only [ξ', MonoidHom.comp_apply, hξm]
      rfl) y)
  have hpar := hζ i (T.torusLoop i 0 1) (Λ i) _
    (fun v => by rw [hΛ, coe_torusLoop]; simp) (ht i)
  rw [← hpar, heq]
  simp only [ξ', MonoidHom.comp_apply, hξp]
  show Additive.toMul (∑ l, _ • Additive.ofMul (s l)) = _
  rw [toMul_sum]
  rfl

end Knot.Tube
