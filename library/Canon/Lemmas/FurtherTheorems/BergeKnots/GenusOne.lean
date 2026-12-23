/-
A knot on a Heegaard torus of the sphere that is primitive on both sides is no trefoil.
-/
import Canon.Knot.DoublyPrimitive
import Canon.Lemmas.FloerLinks.Greene.Recognition.SurfaceTube
import Canon.Lemmas.FundamentalGroup.CircleProduct
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.LeftHomotopyInverse
import Canon.Lemmas.FundamentalGroup.SolidTorus
import Canon.Lemmas.Knot.ExteriorGroup
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.SurfaceKnotRank
import Canon.Lemmas.FurtherTheorems.BergeKnots.SurfaceCollar
import Canon.Lemmas.StableMappingClass.BoundingPair.ClosedCoverCrossing

/-!
# Curves on a Heegaard torus

Let a knot lie on the surface of a splitting of genus one and be primitive in both solid tori.  Each
solid torus off the knot has the group of the solid torus, which the parallel of the knot on the
surface generates.  The surface off the knot has at most the two sides of the knot as components, so
the parallel and the meridian generate the group of the knot, and they commute.  The group of the
trefoil is not abelian.

## Main results

* `FurtherTheorems.BergeKnots.exists_forall_commute`: the group of such a knot is abelian.
* `FurtherTheorems.BergeKnots.not_unorientedEquivalent_of_genus_one`: the trefoil is no such knot.
-/

open Set Function Topology Manifold3 FundamentalGroup FloerLinks.Greene
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FurtherTheorems.BergeKnots

section SolidTorus

variable {H Y : Type*} [TopologicalSpace H] [TopologicalSpace Y] [SimplyConnectedSpace Y]

/-- A primitive element of the group of a solid torus has winding number one up to sign. -/
theorem isUnit_of_isPrimitiveElement {G : Type*} [Group G] (e : G ≃* Multiplicative ℤ) {g : G}
    (hg : IsFreeGroup.IsPrimitiveElement g) : IsUnit (Multiplicative.toAdd (e g)) := by
  obtain ⟨ι, b, i, rfl⟩ := hg
  let f : G →* Multiplicative ℤ := b.lift fun _ => Multiplicative.ofAdd 1
  have h1 : f (b i) = Multiplicative.ofAdd 1 := by simp [f]
  have h2 : e.symm (e (b i)) =
      e.symm (Multiplicative.ofAdd 1) ^ Multiplicative.toAdd (e (b i)) := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl
  rw [e.symm_apply_apply] at h2
  rw [h2, map_zpow] at h1
  have h3 := congrArg Multiplicative.toAdd h1
  rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at h3
  exact IsUnit.of_mul_eq_one _ h3

/-- If a loop of a subspace of a solid torus whose group injects has winding number one up to sign,
then it generates the group. -/
theorem mem_zpowers_of_representsLoop {A : Type*} [TopologicalSpace A] (e : H ≃ₜ Circle × Y)
    {i : C(A, H)} {a₀ : A} (hi : Injective (FundamentalGroup.map i a₀)) {κ : C(Circle, A)}
    {g : FundamentalGroup A a₀} (hg : RepresentsLoop g κ)
    (hκ : IsUnit (Circle.degree
      ((ContinuousMap.fst.comp (e : C(H, Circle × Y))).comp (i.comp κ))))
    (a : FundamentalGroup A a₀) : a ∈ Subgroup.zpowers g := by
  have h1 := (hg.map i).homeoCircleProdEquiv_eq e
  set d := Circle.degree ((ContinuousMap.fst.comp (e : C(H, Circle × Y))).comp (i.comp κ))
  refine ⟨Multiplicative.toAdd (homeoCircleProdEquiv e (i a₀) (FundamentalGroup.map i a₀ a)) * d,
    hi ((homeoCircleProdEquiv e (i a₀)).injective (Multiplicative.toAdd.injective ?_))⟩
  have hd : d * d = 1 := Int.isUnit_mul_self hκ
  simp only [map_zpow, h1, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_assoc, hd, mul_one]

end SolidTorus

variable {M : Type} [TopologicalSpace M] [T2Space M] {H₁ H₂ : Set M}

/-- A handlebody off a closed part of its surface is a retract up to homotopy of the handlebody. -/
theorem exists_homotopic_id_sdiff {g : ℕ} {K : Set M} (h : IsHeegaardSplitting g H₁ H₂)
    (hK : K ⊆ H₁ ∩ H₂) : ∃ r : C(H₁, ↥((Subtype.val : ↥Kᶜ → M) ⁻¹' H₁)),
      (r.comp ⟨fun a => ⟨a.1.1, a.2⟩, by fun_prop⟩).Homotopic (ContinuousMap.id _) := by
  have : CompactSpace H₁ := isCompact_iff_compactSpace.1 h.isCompact_fst
  obtain ⟨G, hG0, hG⟩ := TopManifold.exists_push_off_boundary_at_once h.isTopologicalManifold_fst
  have hoff : ∀ (x : H₁) (s : I), (s ≠ 0 ∨ (x : M) ∉ K) → (G (x, s) : M) ∉ K := by
    intro x s hs hmem
    obtain ⟨y, hy, hyx⟩ := h.image_boundary_fst.symm.subset (hK hmem)
    have hx := hG x s (Subtype.ext hyx ▸ hy)
    obtain ⟨-, rfl⟩ := hx
    rw [hG0] at hmem
    exact hs.elim (fun h => h rfl) fun h => h hmem
  refine ⟨⟨fun x => ⟨⟨G (x, 1), hoff x 1 (Or.inl one_ne_zero)⟩, (G (x, 1)).2⟩, by fun_prop⟩,
    ⟨⟨⟨fun p => ⟨⟨G (⟨p.2.1.1, p.2.2⟩, σ p.1), hoff _ _ (Or.inr p.2.1.2)⟩, (G (_, _)).2⟩,
      by fun_prop⟩, fun a => ?_, fun a => ?_⟩⟩⟩
  · exact Subtype.ext (Subtype.ext (by simp))
  · exact Subtype.ext (Subtype.ext (by simp [hG0]))

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {k : Knot.Link (𝓡 3) M 1}

/-- **A solid torus off a primitive curve.** If a knot on the surface of a splitting of genus one is
primitive in the first solid torus, then its parallel on the surface generates the loops of the
solid torus off the knot. -/
theorem map_mem_zpowers_parallel (h : IsHeegaardSplitting 1 H₁ H₂) (hp : IsPrimitiveCurve H₁ k)
    (hk : k.carrier ⊆ H₁ ∩ H₂) {U : Knot.Tube k} (hU : ∀ t x : ℝ, U 0 (t, x) ∈ H₁)
    {b : ↥k.carrierᶜ} (hb : (b : M) ∈ H₁) (ℓ : Path b b)
    (hℓ : ∀ t : I, (ℓ t : M) = U 0 (2 * π * t, 1))
    (a : FundamentalGroup ↥((Subtype.val : ↥k.carrierᶜ → M) ⁻¹' H₁) ⟨b, hb⟩) :
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥((Subtype.val : ↥k.carrierᶜ → M) ⁻¹' H₁), ↥k.carrierᶜ)) ⟨b, hb⟩ a ∈
        Subgroup.zpowers (fromPath (Path.Homotopic.Quotient.mk ℓ)) := by
  have hUc := U.isOpenEmbedding_apply_arg.continuous
  obtain ⟨e₁, -⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, -⟩ := exists_homeomorph_handlebody_one
  let e : H₁ ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1 :=
    (e₁.trans e₂).trans (Homeomorph.prodComm _ _)
  have hU1 : ∀ t : ℝ, U 0 (t, 1) ∈ H₁ := fun t => by simpa using hU t 1
  let κ : C(Circle, ↥((Subtype.val : ↥k.carrierᶜ → M) ⁻¹' H₁)) :=
    ⟨fun z => ⟨⟨U 0 (Complex.arg (z : ℂ), 1), U.mem_complement 0 _ one_ne_zero⟩, hU1 _⟩,
      ((hUc.comp (by fun_prop : Continuous fun z : Circle => (z, (1 : ℂ)))).subtype_mk _).subtype_mk
        fun z => hU1 _⟩
  let ℓ' : Path (⟨b, hb⟩ : ↥((Subtype.val : ↥k.carrierᶜ → M) ⁻¹' H₁)) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨ℓ t, by
        show (ℓ t : M) ∈ H₁
        exact hℓ t ▸ hU1 _⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hrep : RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk ℓ')) κ :=
    representsLoop_fromPath ℓ' κ fun t => Subtype.ext (Subtype.ext
      ((U.apply_arg_exp 0 _ _).trans (hℓ t).symm))
  -- the knot and its parallel have the same winding number
  obtain ⟨hmem, hprim⟩ := hp
  let γ : C(Circle, H₁) := ⟨fun z => ⟨U 0 (Complex.arg (z : ℂ), ((0 : ℝ) : ℂ)), hU _ _⟩,
    (hUc.comp (by fun_prop : Continuous fun z : Circle => (z, ((0 : ℝ) : ℂ)))).subtype_mk _⟩
  have hγ : RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk (curveLoop H₁ k hmem))) γ :=
    representsLoop_fromPath _ γ fun t => Subtype.ext ((U.apply_arg_exp 0 _ _).trans (by
      rw [Complex.ofReal_zero, U.core]
      rfl))
  obtain ⟨r, hr⟩ := exists_homotopic_id_sdiff h hk
  obtain ⟨n, rfl⟩ := mem_zpowers_of_representsLoop e (map_injective_of_homotopic_id hr _) hrep (by
    have h1 := (hγ.of_homotopic (γ' := ContinuousMap.comp ⟨fun a => ⟨a.1.1, a.2⟩, by fun_prop⟩ κ)
      ⟨⟨⟨fun p => ⟨U 0 (Complex.arg (p.2 : ℂ), ((p.1 : ℝ) : ℂ)), hU _ _⟩,
        (hUc.comp (by fun_prop : Continuous fun p : I × Circle =>
          (p.2, ((p.1 : ℝ) : ℂ)))).subtype_mk _⟩, fun z => Subtype.ext (by simp [γ]),
        fun z => Subtype.ext (by simp [κ])⟩⟩).homeoCircleProdEquiv_eq e
    have h2 := isUnit_of_isPrimitiveElement (homeoCircleProdEquiv e _) hprim
    rwa [h1, toAdd_ofAdd] at h2) a
  exact ⟨n, (map_zpow (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
    C(↥((Subtype.val : ↥k.carrierᶜ → M) ⁻¹' H₁), ↥k.carrierᶜ)) ⟨b, hb⟩)
    (fromPath (Path.Homotopic.Quotient.mk ℓ')) n).symm⟩

variable [IsManifold (𝓡 3) ∞ M]

/-- **The group of a knot that is primitive on both sides of a Heegaard torus** is abelian: it is
generated by the parallel on the torus and the meridian. -/
theorem exists_forall_commute (h : IsSmoothHeegaardSplitting 1 H₁ H₂) (h₁ : IsPrimitiveCurve H₁ k)
    (h₂ : IsPrimitiveCurve H₂ k) {U : Knot.Tube k} (hU : IsSurfaceTube H₁ H₂ U) :
    ∃ b : ↥k.carrierᶜ, ∀ x y : FundamentalGroup ↥k.carrierᶜ b, Commute x y := by
  have hH := h.isHeegaardSplitting
  have hKc : IsClosed k.carrier := k.isClosed_carrier
  have hk : k.carrier ⊆ H₁ ∩ H₂ := by
    rintro _ ⟨_, ⟨i, rfl⟩, t, rfl⟩
    obtain rfl := Subsingleton.elim i 0
    exact ⟨h₁.choose t, h₂.choose t⟩
  let A₁ := (Subtype.val : ↥k.carrierᶜ → M) ⁻¹' H₁
  let A₂ := (Subtype.val : ↥k.carrierᶜ → M) ⁻¹' H₂
  have hreal : ∀ t x : ℝ, U 0 (t, (x : ℂ)) ∈ H₁ ∩ H₂ := fun t x =>
    ⟨(hU _ _).1.2 (by simp), (hU _ _).2.2 (by simp)⟩
  -- the torus about the knot
  let F : ℝ × ℝ → ↥k.carrierᶜ := U.torusMap 0
  have hF : Continuous F := U.continuous_torusMap 0
  have hp₁ : ∀ u v, F (u + 1, v) = F (u, v) := U.torusMap_add_one_left 0
  have hp₂ : ∀ u v, F (u, v + 1) = F (u, v) := U.torusMap_add_one_right 0
  have him : ∀ v : ℝ, (Complex.exp (2 * π * v * Complex.I)).im = Real.sin (2 * π * v) := fun v => by
    rw [← Complex.exp_ofReal_mul_I_im]
    push_cast
    rfl
  have hF₁ : ∀ s : I, F (0, -s / 2) ∈ A₁ := fun s => (hU _ _).1.2 (by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := π * s)
      (mul_nonneg Real.pi_pos.le s.2.1) (mul_le_of_le_one_right Real.pi_pos.le s.2.2)
    rw [him, show 2 * π * (-(s : ℝ) / 2) = -(π * s) by ring, Real.sin_neg]
    linarith)
  have hF₂ : ∀ s : I, F (0, s / 2) ∈ A₂ := fun s => (hU _ _).2.2 (by
    rw [him, show 2 * π * ((s : ℝ) / 2) = π * s by ring]
    exact Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le s.2.1) (mul_le_of_le_one_right Real.pi_pos.le s.2.2))
  let q₁ : Path (F (0, 0)) (F (0, -1 / 2)) := planePath hF (planeSegment (0, 0) (0, -1 / 2)) rfl rfl
  let q₂ : Path (F (0, 0)) (F (0, -1 / 2)) := planePath hF (planeSegment (0, 0) (0, 1 / 2)) rfl (by
    rw [← hp₂ 0 (-1 / 2)]
    norm_num)
  let c : ℤ → ℤ → Path (F (0, 0)) (F (0, 0)) := gridLoop hF hp₁ hp₂ (x := (0, 0)) rfl
  have hq : q₁.trans q₂.symm = c 0 (-1) := by
    ext t
    congr 1
    rw [gridLoop_apply, Path.trans_apply]
    split_ifs with ht
    · show F _ = F _
      congr 1
      ext
      · simp
      · simp
        ring
    · refine Eq.trans (show F _ = F _ from ?_) (hp₂ _ _)
      congr 1
      ext
      · simp
      · simp
        ring
  -- the sides of the knot in the surface
  have hside : ∀ x ∈ A₁ ∩ A₂, JoinedIn (A₁ ∩ A₂) (F (0, 0)) x ∨
      JoinedIn (A₁ ∩ A₂) (F (0, -1 / 2)) x := by
    obtain ⟨e⟩ := hH.nonempty_homeomorph_inter_torus
    have : LocallyPathConnectedSpace Circle :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
    have := e.isOpenEmbedding.locallyPathConnectedSpace
    have : ConnectedSpace ↥(H₁ ∩ H₂) := isConnected_iff_connectedSpace.1 hH.isConnected_inter
    have hΦ := isOpenEmbedding_surfaceCollar hU
    set Φ : Circle × ℝ → ↥(H₁ ∩ H₂) := fun p => ⟨U 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ)), _⟩
    have hcore : ∀ y : ↥(H₁ ∩ H₂), (y : M) ∈ k.carrier ↔ y ∈ Φ '' {z | z.2 = 0} := fun y => by
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, t, ht⟩
        obtain rfl := Subsingleton.elim i 0
        exact ⟨(Circle.exp t, 0), rfl, Subtype.ext ((U.apply_arg_exp 0 t _).trans
          (by rw [Complex.ofReal_zero, U.core, ← ht]))⟩
      · rintro ⟨⟨z, s⟩, rfl, rfl⟩
        exact mem_iUnion.2 ⟨0, Complex.arg (z : ℂ), by simp [Φ, U.core]⟩
    have hjoin : ∀ (a : ↥k.carrierᶜ) (p : ↥(H₁ ∩ H₂)) (x : ↥k.carrierᶜ) (hx : x ∈ A₁ ∩ A₂),
        (a : M) = p → JoinedIn (Φ '' {z | z.2 = 0})ᶜ p ⟨x, hx⟩ → JoinedIn (A₁ ∩ A₂) a x := by
      rintro a p x hx hap ⟨γ, hγ⟩
      exact ⟨{ toFun := fun t => ⟨γ t, fun h => hγ t ((hcore _).1 h)⟩
               source' := Subtype.ext (by simp [hap])
               target' := Subtype.ext (by simp) }, fun t => (γ t).2⟩
    refine fun x hx => (joinedIn_compl_core hΦ 1 (x := ⟨x, hx⟩) fun h => x.2 ((hcore _).2 h)).imp
      (hjoin _ _ x hx ?_) (hjoin _ _ x hx ?_)
    · show U 0 (_, _) = U 0 (_, _)
      simp
    · show U 0 (_, _) = U 0 (_, _)
      rw [show 2 * π * ((-1 / 2 : ℝ) : ℂ) * Complex.I = -(π * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      simp
  have hloc : ∀ x ∈ A₁ ∩ A₂, ∃ V W : Set ↥k.carrierᶜ, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
      (∀ (u v : ↥k.carrierᶜ) (p q : Path u v), (∀ t, p t ∈ W) → (∀ t, q t ∈ W) → p.Homotopic q) ∧
      (∀ y ∈ V ∩ A₁, JoinedIn (W ∩ A₁) y x) ∧ ∀ y ∈ V ∩ A₂, JoinedIn (W ∩ A₂) y x := by
    intro x hx
    obtain ⟨W, hW, hxW, hhom⟩ := exists_isOpen_homotopic_of_forall_mem hKc x
    obtain ⟨O₁, hO₁, hxO₁, hj₁⟩ :=
      exists_isOpen_joinedIn hH.isTopologicalManifold_fst hW hKc hxW hx.1
    obtain ⟨O₂, hO₂, hxO₂, hj₂⟩ :=
      exists_isOpen_joinedIn hH.isTopologicalManifold_snd hW hKc hxW hx.2
    exact ⟨W ∩ O₁ ∩ O₂, W, (hW.inter hO₁).inter hO₂, ⟨⟨hxW, hxO₁⟩, hxO₂⟩,
      fun _ h => h.1.1, hhom, fun y hy => hj₁ y ⟨hy.1.1.2, hy.2⟩,
      fun y hy => hj₂ y ⟨hy.1.2, hy.2⟩⟩
  have hb : F (0, 0) ∈ A₁ ∩ A₂ := ⟨by simpa using hF₁ 0, by simpa using hF₂ 0⟩
  have hr : F (0, -1 / 2) ∈ A₁ ∩ A₂ :=
    ⟨by simpa using hF₁ 1, by
      rw [← hp₂ 0 (-1 / 2)]
      convert hF₂ 1 using 3
      norm_num⟩
  have hcon : ∀ {H H' : Set M}, IsSmoothHeegaardSplitting 1 H H' → k.carrier ⊆ H ∩ H' →
      IsPathConnected ((Subtype.val : ↥k.carrierᶜ → M) ⁻¹' H) := fun {H H'} h' hk' => by
    have : PathConnectedSpace H :=
      isPathConnected_iff_pathConnectedSpace.1 h'.isSmoothHandlebody_fst.isPathConnected
    obtain ⟨r, hr⟩ := exists_homotopic_id_sdiff h'.isHeegaardSplitting hk'
    exact isPathConnected_iff_pathConnectedSpace.2 (pathConnectedSpace_of_homotopic_id hr)
  have hgen := StableMappingClass.closure_crossing_eq_top_of_closed_cover
    (hH.isClosed_fst.preimage continuous_subtype_val)
    (hH.isClosed_snd.preimage continuous_subtype_val)
    (by rw [← preimage_union, h.union_eq_univ, preimage_univ]) (hcon h hk)
    (hcon h.symm (inter_comm H₁ H₂ ▸ hk)) hb.1 hb.2 hr.1 hr.2 hside hloc q₁ (fun t => by
      convert hF₁ t using 1
      show F _ = F _
      congr 1
      ext
      · simp
      · simp
        ring) q₂ (fun t => by
      convert hF₂ t using 1
      show F _ = F _
      congr 1
      ext
      · simp
      · simp
        ring)
  rw [hq] at hgen
  -- the parallel and the meridian generate
  have hpar : ∀ t : I, (c 1 0 t : M) = U 0 (2 * π * t, 1) := fun t => by
    rw [gridLoop_apply]
    show U 0 (_, _) = _
    simp
  set κ := fromPath (Path.Homotopic.Quotient.mk (c 1 0))
  set μ := fromPath (Path.Homotopic.Quotient.mk (c 0 (-1)))
  have hκμ : Commute κ μ := gridLoop_commute hF hp₁ hp₂ rfl 1 0 0 (-1)
  have hmem := fun a => map_mem_zpowers_parallel hH h₁ hk (fun t x => (hreal t x).1) hb.1 (c 1 0)
    hpar a
  have hmem' := fun a => map_mem_zpowers_parallel h.symm.isHeegaardSplitting h₂
    (inter_comm H₁ H₂ ▸ hk) (fun t x => (hreal t x).2) hb.2 (c 1 0) hpar a
  have hle : (⊤ : Subgroup (FundamentalGroup ↥k.carrierᶜ (F (0, 0)))) ≤
      Subgroup.closure {κ, μ} := hgen.ge.trans ((Subgroup.closure_le _).2 (by
    have hκ : Subgroup.zpowers κ ≤ Subgroup.closure {κ, μ} :=
      Subgroup.zpowers_le.2 (Subgroup.subset_closure (mem_insert _ _))
    rintro x (rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact Subgroup.subset_closure (mem_insert_of_mem _ rfl)
    · exact hκ (hmem a)
    · exact hκ (hmem' a)))
  have hcomm : ∀ x ∈ ({κ, μ} : Set _), ∀ y ∈ ({κ, μ} : Set _), x * y = y * x := by
    rintro x (rfl | rfl) y (rfl | rfl)
    exacts [rfl, hκμ.eq, hκμ.symm.eq, rfl]
  have := Subgroup.isMulCommutative_closure hcomm
  exact ⟨F (0, 0), fun x y =>
    setLike_mul_comm (hle (Subgroup.mem_top x)) (hle (Subgroup.mem_top y))⟩

/-- **No trefoil lies on a Heegaard torus of the sphere as a curve that is primitive on both
sides.** -/
theorem not_unorientedEquivalent_of_genus_one
    {H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {k : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSmoothHeegaardSplitting 1 H₁ H₂) (h₁ : IsPrimitiveCurve H₁ k)
    (h₂ : IsPrimitiveCurve H₂ k) : ¬ (Knot.torusKnot 2 3 (by decide)).UnorientedEquivalent k := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rintro ⟨ρ, ε, hiso⟩
  obtain ⟨U, hU, -⟩ := exists_isSurfaceTube
    (M := ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩)
    h k h₁.choose h₂.choose isOpen_univ fun t => mem_univ _
  obtain ⟨b, hb⟩ := exists_forall_commute h h₁ h₂ hU
  obtain ⟨φ, hφ⟩ := hiso.exists_homeomorph_sphere
  have himg := Knot.Link.image_carrier_eq_of_forall hφ
  rw [Knot.Link.carrier_reorient, Knot.Link.carrier_reindex] at himg
  let T := Knot.TorusKnotTube.tube 2 3 (by decide) (-6)
  let x : ↥T.exterior := ⟨T 0 (0, 1), T.apply_mem_exterior_iff.2 (by simp)⟩
  obtain ⟨y, z, hyz⟩ := Knot.TorusKnotTube.exists_not_commute_exterior_two_three (by decide) x
  let ψ : ↥(Knot.torusKnot 2 3 (by decide)).complement ≃ₜ ↥k.carrierᶜ :=
    φ.subtype fun w => not_congr (by rw [← himg]; exact φ.injective.mem_set_image.symm)
  have : PathConnectedSpace ↥k.carrierᶜ := Knot.Link.pathConnectedSpace_complement_knot k
  let f := ((mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv x).trans
    (mulEquivOfHomotopyEquiv ψ.toHomotopyEquiv _)).trans
      (fundamentalGroupMulEquivOfPathConnected _ b)
  exact hyz ((hb (f y) (f z)).of_map f.injective)

end FurtherTheorems.BergeKnots
