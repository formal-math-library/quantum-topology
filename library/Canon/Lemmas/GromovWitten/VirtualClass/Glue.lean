/-
A nodal curve with a map to the sphere that is glued from two polar maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.CapSide
import Canon.Lemmas.GromovWitten.VirtualClass.GluedMap
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Glue

/-!
# Gluing two polar maps

Let `P` and `Q` be polar maps with poles of the same orders, and let `D` and `E` be roots of them
over `R⁻¹ < |z|`, where `1 < R`.  The part of `P` over `|z| < R` and the part of `Q` over `|z| < R`
are glued along the annuli over `R⁻¹ < |z| < R`, the point with the parameter `u` to the point with
the parameter `u⁻¹`.  The result is a compact Riemann surface, on which `P` and `1 / Q` are one map
to the sphere.

## Main result

* `GromovWitten.exists_isGlued_of_isRoots`: two polar maps with roots are the sides of a curve.
-/

open Function Set OnePoint Metric Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {n : ℕ} {μ : Fin n → ℕ} {P Q : PolarMap μ} {R : ℝ} {D : Fin n → ℂ → P.curve.carrier}
  {E : Fin n → ℂ → Q.curve.carrier}

/-- The part of a polar map over `|z| < R`. -/
def PolarMap.part (P : PolarMap μ) (R : ℝ) : TopologicalSpace.Opens P.curve.carrier :=
  ⟨{x | P.toFun x ∈ sphereDisc R}, P.isOpen_preimage R⟩

/-- The annuli of the roots lie over `|z| < R`, and this is all that does. -/
theorem PolarMap.IsRoots.toFun_mem_iff (hD : P.IsRoots R D) (hR : 1 < R) {i : Fin n} {u : ℂ}
    (hu : u ∈ rootDisc (μ i) R) : P.toFun (D i u) ∈ sphereDisc R ↔ u ∈ rootRing (μ i) R := by
  rw [hD.toFun_apply i u hu, sphereInv_pow_mem_sphereDisc_iff (hD.pos hR i) hu]

/-- The annuli of the roots are what lies over `R⁻¹ < |z| < R`. -/
theorem PolarMap.IsRoots.exists_ring (hD : P.IsRoots R D) (hR : 1 < R) {x : P.curve.carrier}
    (hx : P.toFun x ∈ sphereDisc R) (hx' : sphereInv (P.toFun x) ∈ sphereDisc R) :
    ∃ i, ∃ u ∈ rootRing (μ i) R, D i u = x := by
  obtain ⟨i, u, hu, rfl⟩ := hD.exists_apply_eq x hx'
  exact ⟨i, u, (hD.toFun_mem_iff hR hu).1 hx, rfl⟩

/-- The inverses of the numbers in an annulus form the same annulus. -/
theorem inv_mem_rootRing {m : ℕ} {u : ℂ} (hu : u ∈ rootRing m R) : u⁻¹ ∈ rootRing m R :=
  ⟨hu.2.1, by rw [inv_inv]; exact hu.1, inv_ne_zero hu.2.2⟩

/-- The annuli are open. -/
theorem isOpen_rootRing (m : ℕ) (R : ℝ) : IsOpen (rootRing m R) :=
  isOpen_iff_mem_nhds.2 fun u hu => by
    filter_upwards [(isOpen_rootDisc m R).mem_nhds hu.1, (continuousAt_inv₀ hu.2.2).eventually
      ((isOpen_rootDisc m R).mem_nhds hu.2.1), isOpen_ne.mem_nhds hu.2.2] with v h1 h2 h3
    exact ⟨h1, h2, h3⟩

/-- The number `1` is in every annulus. -/
theorem one_mem_rootRing {m : ℕ} (hR : 1 < R) : (1 : ℂ) ∈ rootRing m R := by
  have h : (1 : ℂ) ∈ rootDisc m R := by rwa [mem_rootDisc, norm_one, one_pow]
  exact ⟨h, by rwa [inv_one], one_ne_zero⟩

/-- There is a map of the parts over `|z| < R` that takes the point with the parameter `u` to the
point with the parameter `u⁻¹`. -/
theorem exists_crossing [NeZero n] (hR : 1 < R) (hD : P.IsRoots R D) (hE : Q.IsRoots R E) :
    ∃ σ : P.part R → Q.part R, ∀ (x : P.part R) (i), ∀ u ∈ rootRing (μ i) R, D i u = x →
      (σ x : Q.curve.carrier) = E i u⁻¹ := by
  have hmem : ∀ i, ∀ u ∈ rootRing (μ i) R, E i u ∈ Q.part R := fun i u hu =>
    (hE.toFun_mem_iff hR hu.1).2 hu
  have h : ∀ x : P.part R, ∃ y : Q.part R, ∀ i, ∀ u ∈ rootRing (μ i) R, D i u = x →
      (y : Q.curve.carrier) = E i u⁻¹ := fun x => by
    by_cases hx : ∃ i, ∃ u ∈ rootRing (μ i) R, D i u = x
    · obtain ⟨i, u, hu, hux⟩ := hx
      refine ⟨⟨_, hmem i _ (inv_mem_rootRing hu)⟩, fun k v hv hvx => ?_⟩
      obtain rfl : k = i := by
        by_contra hki
        exact disjoint_left.1 (hD.disjoint hki) ⟨v, hv.1, hvx⟩ ⟨u, hu.1, hux⟩
      exact congrArg (fun w => E k w⁻¹) (hD.injOn k hu.1 hv.1 (hux.trans hvx.symm))
    · exact ⟨⟨_, hmem 0 1 (one_mem_rootRing hR)⟩, fun i u hu hux => absurd ⟨i, u, hu, hux⟩ hx⟩
  choose σ hσ using h
  exact ⟨σ, hσ⟩

section Crossing

variable {σ : P.part R → Q.part R}
  (hσ : ∀ (x : P.part R) (i), ∀ u ∈ rootRing (μ i) R, D i u = x →
    (σ x : Q.curve.carrier) = E i u⁻¹)
include hσ

/-- The value of the map at a point of an annulus. -/
theorem sphereInv_toFun_crossing (hR : 1 < R) (hD : P.IsRoots R D) (hE : Q.IsRoots R E)
    {x : P.part R} (hx : sphereInv (P.toFun x) ∈ sphereDisc R) :
    sphereInv (Q.toFun (σ x)) = P.toFun x := by
  obtain ⟨i, u, hu, hux⟩ := hD.exists_ring hR x.2 hx
  rw [hσ x i u hu hux, hE.toFun_apply i _ hu.2.1, sphereInv_sphereInv, ← hux,
    hD.toFun_apply i u hu.1, sphereInv_coe_of_ne (pow_ne_zero _ hu.2.2), inv_pow]

/-- The map is holomorphic on the annuli. -/
theorem contMDiffAt_crossing (hR : 1 < R) (hD : P.IsRoots R D) (hE : Q.IsRoots R E)
    {x : P.part R} (hx : sphereInv (P.toFun x) ∈ sphereDisc R) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω σ x := by
  obtain ⟨i, u, hu, hux⟩ := hD.exists_ring hR x.2 hx
  -- the parameter as a map into the part
  have hval := isLocalDiffeomorph_subtype_val (I := 𝓘(ℂ)) (n := ω) (P.part R) x
  have hDu := hD.isLocalDiffeomorphAt i u hu.1
  have hj : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (hval.localInverse ∘ D i) u :=
    IsLocalDiffeomorphAt.comp 𝓘(ℂ) (P.part R) hDu
      (hux ▸ hval.localInverse_isLocalDiffeomorphAt)
  have hx0 : (hval.localInverse ∘ D i) u = x := by
    rw [comp_apply, hux]
    exact hval.localInverse_left_inv hval.localInverse_mem_target
  have hinv : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (E i ∘ fun v : ℂ => v⁻¹) u := by
    refine IsLocalDiffeomorphAt.comp 𝓘(ℂ) Q.curve.carrier (isLocalDiffeomorphAt_of_deriv_ne_zero
      ?_ ?_) (hE.isLocalDiffeomorphAt i _ hu.2.1)
    · filter_upwards [isOpen_ne.mem_nhds hu.2.2] with v hv using contDiffAt_inv ℂ hv
    · simpa using hu.2.2
  have h1 : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω ((↑) ∘ σ : P.part R → Q.curve.carrier) x := by
    rw [← hx0]
    refine isLocalDiffeomorphAt_of_eventually_comp_eq hj hinv ?_
    have h2 : ∀ᶠ v in 𝓝 u, ((hval.localInverse (D i v) : P.part R) : P.curve.carrier) = D i v :=
      hDu.contMDiffAt.continuousAt.eventually (hux ▸ hval.localInverse_eventuallyEq_right)
    have h3 : ∀ᶠ v in 𝓝 u, v ∈ rootRing (μ i) R := (isOpen_rootRing _ _).mem_nhds hu
    filter_upwards [h2, h3] with v hv hv' using hσ _ i v hv' hv.symm
  exact (isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
    (isLocalDiffeomorph_subtype_val _ _) h1).contMDiffAt

/-- The map back. -/
theorem crossing_crossing (hR : 1 < R) (hD : P.IsRoots R D) {τ : Q.part R → P.part R}
    (hτ : ∀ (y : Q.part R) (i), ∀ u ∈ rootRing (μ i) R, E i u = y →
      (τ y : P.curve.carrier) = D i u⁻¹) {x : P.part R}
    (hx : sphereInv (P.toFun x) ∈ sphereDisc R) : τ (σ x) = x := by
  obtain ⟨i, u, hu, hux⟩ := hD.exists_ring hR x.2 hx
  exact Subtype.ext ((hτ _ i _ (inv_mem_rootRing hu) (hσ x i u hu hux).symm).trans
    (by rwa [inv_inv]))

end Crossing

/-- A point and its inverse do not both lie in the open unit disc. -/
theorem sphereInv_notMem_sphereDisc_one {q : OnePoint ℂ} (hq : q ∈ sphereDisc 1) :
    sphereInv q ∉ sphereDisc 1 := by
  obtain ⟨z, hz, rfl⟩ := hq
  rw [mem_ball_zero_iff] at hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · rw [sphereInv_coe_of_ne hz0, coe_mem_sphereDisc, norm_inv, not_lt]
    exact (one_le_inv₀ (norm_pos_iff.2 hz0)).2 hz.le

/-- A point whose inverse lies outside the disc `|z| < R`, where `1 < R`, is in the unit disc. -/
theorem mem_sphereDisc_one {q : OnePoint ℂ} (hR : 1 < R) (hq : sphereInv q ∉ sphereDisc R) :
    q ∈ sphereDisc 1 := by
  induction q using OnePoint.rec with
  | infty => exact absurd (by simpa using one_pos.trans hR) hq
  | coe z =>
    rw [coe_mem_sphereDisc]
    by_contra hz
    have hz1 : 1 ≤ ‖z‖ := not_lt.1 hz
    refine hq ?_
    rw [sphereInv_coe_of_ne (norm_pos_iff.1 (one_pos.trans_le hz1)), coe_mem_sphereDisc, norm_inv]
    exact (inv_le_one_of_one_le₀ hz1).trans_lt hR

/-- The part of a polar map over `|z| ≤ 1` is compact. -/
theorem PolarMap.isCompact_part (P : PolarMap μ) (hR : 1 < R) :
    IsCompact {x : P.part R | sphereInv (P.toFun x) ∉ sphereDisc 1} := by
  let S : Set P.curve.carrier := {x | sphereInv (P.toFun x) ∉ sphereDisc 1}
  have h1 : IsClosed S := ((isOpen_sphereDisc 1).preimage
    (continuous_sphereInv.comp P.mdifferentiable.continuous)).isClosed_compl
  have h2 : ((↑) : P.part R → P.curve.carrier) '' ((↑) ⁻¹' S) = S :=
    image_preimage_eq_of_subset fun x hx => by
      rw [Subtype.range_coe]
      by_contra h
      exact hx (mem_sphereDisc_one hR (by rwa [sphereInv_sphereInv]))
  exact Subtype.isCompact_iff.2 (h2.symm ▸ h1.isCompact)

/-- **Gluing two polar maps.**  If two polar maps have poles of the same orders, and roots `D` and
`E` over `R⁻¹ < |z|`, where `1 < R`, then a nodal curve with a map to the sphere is glued from them
by these roots. -/
theorem exists_isGlued_of_isRoots [NeZero n] (hR : 1 < R) (hD : P.IsRoots R D)
    (hE : Q.IsRoots R E) :
    ∃ (C : NodalCurve 0) (f : C.carrier → OnePoint ℂ) (j : P.curve.carrier → C.carrier)
      (k : Q.curve.carrier → C.carrier), IsGlued f P Q R D E j k := by
  obtain ⟨σ, hσ⟩ := exists_crossing hR hD hE
  obtain ⟨τ, hτ⟩ := exists_crossing hR hE hD
  have hfσ := fun x => sphereInv_toFun_crossing hσ hR hD hE (x := x)
  have hfτ := fun y => sphereInv_toFun_crossing hτ hR hE hD (x := y)
  let G : OpenGluing (P.part R) (Q.part R) :=
    { U := ⟨{x | sphereInv (P.toFun x) ∈ sphereDisc R}, (isOpen_sphereDisc R).preimage
        (continuous_sphereInv.comp (P.mdifferentiable.continuous.comp continuous_subtype_val))⟩
      V := ⟨{y | sphereInv (Q.toFun y) ∈ sphereDisc R}, (isOpen_sphereDisc R).preimage
        (continuous_sphereInv.comp (Q.mdifferentiable.continuous.comp continuous_subtype_val))⟩
      σ := σ
      τ := τ
      σ_mem := fun x hx => show sphereInv _ ∈ sphereDisc R from mem_of_eq_of_mem (hfσ x hx) x.2
      τ_mem := fun y hy => show sphereInv _ ∈ sphereDisc R from mem_of_eq_of_mem (hfτ y hy) y.2
      τ_σ := fun x hx => crossing_crossing hσ hR hD hτ hx
      σ_τ := fun y hy => crossing_crossing hτ hR hE hσ hy
      continuousOn_σ := fun x hx =>
        (contMDiffAt_crossing hσ hR hD hE hx).continuousAt.continuousWithinAt
      continuousOn_τ := fun y hy =>
        (contMDiffAt_crossing hτ hR hE hD hy).continuousAt.continuousWithinAt }
  have hGσ : ∀ x ∈ G.U, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω G.σ x := fun x hx =>
    contMDiffAt_crossing hσ hR hD hE hx
  have hGτ : ∀ y ∈ G.V, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω G.τ y := fun y hy =>
    contMDiffAt_crossing hτ hR hE hD hy
  have hman : IsManifold 𝓘(ℂ) ω G.Space := isManifold_openGluing hGσ hGτ
  obtain ⟨hl, hr⟩ := isLocalDiffeomorph_openGluing hGσ hGτ
  have : T2Space G.Space := G.t2Space fun x y hx hy =>
    ⟨{x | P.toFun x ∈ sphereDisc 1}, {y | Q.toFun y ∈ sphereDisc 1},
      (P.isOpen_preimage 1).preimage continuous_subtype_val,
      (Q.isOpen_preimage 1).preimage continuous_subtype_val, mem_sphereDisc_one hR hx,
      mem_sphereDisc_one hR hy, fun x' h1 h2 h3 => sphereInv_notMem_sphereDisc_one h3
        (mem_of_eq_of_mem (hfσ x' h2) h1)⟩
  have hin : ∀ {q : OnePoint ℂ}, sphereInv q ∈ sphereDisc 1 → sphereInv q ∈ sphereDisc R :=
    fun h => image_mono (ball_subset_ball hR.le) h
  have : CompactSpace G.Space := by
    refine G.compactSpace (P.isCompact_part hR) (Q.isCompact_part hR) (fun x => ?_) fun y => ?_
    · refine or_iff_not_imp_left.2 fun h => ?_
      have h' := not_not.1 h
      refine ⟨hin h', fun h1 => sphereInv_notMem_sphereDisc_one ?_ h'⟩
      exact mem_of_eq_of_mem (hfσ x (hin h')).symm h1
    · refine or_iff_not_imp_left.2 fun h => ?_
      have h' := not_not.1 h
      refine ⟨hin h', fun h1 => sphereInv_notMem_sphereDisc_one ?_ h'⟩
      exact mem_of_eq_of_mem (hfτ y (hin h')).symm h1
  have : RiemannSurface G.Space := { toIsManifold := hman, toT2Space := ‹_› }
  -- the branches of nodes
  have hP : ∀ p, P.curve.branch p ∈ P.part R := fun p =>
    (mem_sphereDisc_or hR _).resolve_right (hD.toFun_branch p)
  have hQ : ∀ p, Q.curve.branch p ∈ Q.part R := fun p =>
    (mem_sphereDisc_or hR _).resolve_right (hE.toFun_branch p)
  let b : (Fin P.curve.nodes ⊕ Fin Q.curve.nodes) × Bool → G.Space := fun p =>
    p.1.elim (fun k => G.inl ⟨_, hP (k, p.2)⟩) fun k => G.inr ⟨_, hQ (k, p.2)⟩
  have hb : Injective b := by
    rintro ⟨k | k, s⟩ ⟨l | l, t⟩ h
    · have h1 := congrArg Subtype.val (G.inl_injective h)
      have h2 := P.curve.injective_branch h1
      simp_all
    · exact absurd (G.inl_eq_inr_iff.1 h).1 (hD.toFun_branch _)
    · exact absurd (G.inl_eq_inr_iff.1 h.symm).1 (hD.toFun_branch _)
    · have h1 := congrArg Subtype.val (G.inr_injective h)
      have h2 := Q.curve.injective_branch h1
      simp_all
  let C : NodalCurve 0 :=
    { carrier := G.Space
      nodes := P.curve.nodes + Q.curve.nodes
      node := fun k => (b (finSumFinEquiv.symm k, false), b (finSumFinEquiv.symm k, true))
      mark := Fin.elim0
      injective_branch := by
        rintro ⟨k, s⟩ ⟨l, t⟩ h
        have h1 : b (finSumFinEquiv.symm k, s) = b (finSumFinEquiv.symm l, t) := by
          cases s <;> cases t <;> simpa using h
        simpa using hb h1
      injective_mark := fun i => i.elim0
      mark_ne_branch := fun i => i.elim0 }
  -- the map and the two embeddings
  let f : G.Space → OnePoint ℂ := G.desc (fun x => P.toFun x) fun y => sphereInv (Q.toFun y)
  have hfl : ∀ x, f (G.inl x) = P.toFun x := fun x => rfl
  have hfr : ∀ y, f (G.inr y) = sphereInv (Q.toFun y) := G.desc_inr fun x hx => (hfσ x hx).symm
  let o : G.Space := G.inl ⟨D 0 1, (hD.toFun_mem_iff hR (one_mem_rootRing hR).1).2
    (one_mem_rootRing hR)⟩
  let j : P.curve.carrier → G.Space := extend ((↑) : P.part R → _) G.inl fun _ => o
  let k : Q.curve.carrier → G.Space := extend ((↑) : Q.part R → _) G.inr fun _ => o
  have hj : ∀ x : P.part R, j x = G.inl x := Subtype.val_injective.extend_apply _ _
  have hk : ∀ y : Q.part R, k y = G.inr y := Subtype.val_injective.extend_apply _ _
  have hjf : ∀ x, P.toFun x ∈ sphereDisc R → f (j x) = P.toFun x := fun x hx =>
    (congrArg f (hj ⟨x, hx⟩)).trans (hfl _)
  have hkf : ∀ y, Q.toFun y ∈ sphereDisc R → f (k y) = sphereInv (Q.toFun y) := fun y hy =>
    (congrArg f (hk ⟨y, hy⟩)).trans (hfr _)
  have hPj : ∀ i, s(b (.inl i, false), b (.inl i, true)) =
      Sym2.map j s((P.curve.node i).1, (P.curve.node i).2) := fun i =>
    congrArg₂ (fun x y => s(x, y)) (hj ⟨_, hP (i, false)⟩).symm (hj ⟨_, hP (i, true)⟩).symm
  have hQk : ∀ i, s(b (.inr i, false), b (.inr i, true)) =
      Sym2.map k s((Q.curve.node i).1, (Q.curve.node i).2) := fun i =>
    congrArg₂ (fun x y => s(x, y)) (hk ⟨_, hQ (i, false)⟩).symm (hk ⟨_, hQ (i, true)⟩).symm
  exact ⟨C, f, j, k,
    { isLocalDiffeomorphAt_left := fun x hx => isLocalDiffeomorphAt_of_comp_right
        (isLocalDiffeomorph_subtype_val (P.part R) ⟨x, hx⟩)
        ((funext hj : j ∘ Subtype.val = G.inl) ▸ hl _)
      isLocalDiffeomorphAt_right := fun y hy => isLocalDiffeomorphAt_of_comp_right
        (isLocalDiffeomorph_subtype_val (Q.part R) ⟨y, hy⟩)
        ((funext hk : k ∘ Subtype.val = G.inr) ▸ hr _)
      bijOn_left := by
        refine ⟨fun x hx => ?_, fun x hx x' hx' h => ?_, fun z hz => ?_⟩
        · exact show f (j x) ∈ sphereDisc R from mem_of_eq_of_mem (hjf x hx) hx
        · exact congrArg Subtype.val (G.inl_injective
            ((hj ⟨x, hx⟩).symm.trans (h.trans (hj ⟨x', hx'⟩))))
        · obtain ⟨x | y, rfl⟩ := G.surjective_proj z
          · exact ⟨x, x.2, hj x⟩
          · have hy : sphereInv (Q.toFun y) ∈ sphereDisc R := mem_of_eq_of_mem (hfr y).symm hz
            exact ⟨τ y, (τ y).2, (hj _).trans (G.inr_of_mem hy).symm⟩
      bijOn_right := by
        refine ⟨fun y hy => ?_, fun y hy y' hy' h => ?_, fun z hz => ?_⟩
        · exact show sphereInv (f (k y)) ∈ sphereDisc R from mem_of_eq_of_mem
            ((congrArg sphereInv (hkf y hy)).trans (sphereInv_sphereInv _)) hy
        · exact congrArg Subtype.val (G.inr_injective
            ((hk ⟨y, hy⟩).symm.trans (h.trans (hk ⟨y', hy'⟩))))
        · obtain ⟨x | y, rfl⟩ := G.surjective_proj z
          · exact ⟨σ x, (σ x).2, (hk _).trans (G.inr_σ hz)⟩
          · exact ⟨y, y.2, hk y⟩
      apply_left := hjf
      apply_right := hkf
      apply_root := fun i u hu hu' h0 => by
        let x : P.part R := ⟨D i u, (hD.toFun_mem_iff hR hu).2 ⟨hu, hu', h0⟩⟩
        have hx : x ∈ G.U := by
          change sphereInv (P.toFun (D i u)) ∈ sphereDisc R
          rwa [hD.toFun_apply i u hu, sphereInv_sphereInv, coe_pow_mem_sphereDisc]
        rw [← hσ x i u ⟨hu, hu', h0⟩ rfl, hk]
        exact (hj x).trans (G.inr_σ hx).symm
      nodePairs_eq := by
        ext z
        constructor
        · rintro ⟨i, rfl⟩
          obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
          · exact Or.inl ⟨_, ⟨i, rfl⟩, by simp only [C, Equiv.symm_apply_apply, hPj]⟩
          · exact Or.inr ⟨_, ⟨i, rfl⟩, by simp only [C, Equiv.symm_apply_apply, hQk]⟩
        · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
          · exact ⟨finSumFinEquiv (.inl i), by simp only [C, Equiv.symm_apply_apply, hPj]⟩
          · exact ⟨finSumFinEquiv (.inr i), by simp only [C, Equiv.symm_apply_apply, hQk]⟩ }⟩

end GromovWitten

end
