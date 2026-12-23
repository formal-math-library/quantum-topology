/-
Paths in the boundary of the exterior of a knot.
-/
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ExteriorClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.TubeExterior
import Canon.Lemmas.Topology.CircleDegree
import Canon.Sutured.KnotClosure

/-!
# Paths in the boundary of the exterior of a knot

The two sutures cut the boundary torus of the exterior of a knot into two annuli, and the map dual
to a capped Seifert surface turns once round each of them.  So paths in one annulus are homotopic if
they have the same ends and turn equally often round the knot.

## Main results

* `InstantonKnot.isUnit_degree_suture`: the dual map turns once round every suture.
* `InstantonKnot.exists_homotopy_rPlus`: paths in `R₊`.
* `InstantonKnot.exists_homotopy_rMinus`: paths in `R₋`.
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.InstantonKnot

/-! ### Paths in half of the torus -/

/-- A path over a part of the circle without `-1` in the torus is covered by a path in the plane. -/
private theorem exists_lift_torus {p : C(I, Circle × Circle)}
    (hp : ∀ s, Complex.arg (p s).1 ≠ Real.pi) {y : ℝ} (hy : Circle.exp y = (p 0).2) :
    ∃ u v : C(I, ℝ), v 0 = y ∧ (∀ s, u s = Complex.arg (p s).1) ∧
      ∀ s, (Circle.exp (u s), Circle.exp (v s)) = p s := by
  have hc : Continuous fun s => Complex.arg (p s).1 := continuous_iff_continuousAt.2 fun s =>
    ContinuousAt.comp (f := fun s => ((p s).1 : ℂ)) (Complex.continuousAt_arg
      (Complex.mem_slitPlane_iff_arg.2 ⟨hp s, Circle.coe_ne_zero _⟩)) (by fun_prop)
  let p₂ : C(I, Circle) := ⟨fun s => (p s).2, by fun_prop⟩
  refine ⟨⟨_, hc⟩, Circle.isCoveringMap_exp.liftPath p₂ y hy.symm,
    Circle.isCoveringMap_exp.liftPath_zero _ _ _, fun s => rfl, fun s => Prod.ext ?_ ?_⟩
  · exact Circle.exp_arg _
  · exact congrFun (Circle.isCoveringMap_exp.liftPath_lifts p₂ y hy.symm) s

/-- **Paths in half of the torus** are homotopic if they have the same ends and a map to the circle
turns equally often along them. -/
private theorem exists_homotopy_torus {F : C(Circle × Circle, Circle)}
    (hF : ∀ (w : Circle) (E : C(Circle, Circle)), (∀ z, E z = F (w, z)) → Circle.degree E ≠ 0)
    {J : Set ℝ} (hJ : Convex ℝ J) (hJπ : J ⊆ Ioo (-Real.pi) Real.pi) {p q : C(I, Circle × Circle)}
    (hp : ∀ s, Complex.arg (p s).1 ∈ J) (hq : ∀ s, Complex.arg (q s).1 ∈ J) (h0 : p 0 = q 0)
    (h1 : p 1 = q 1) {A B : C(I, ℝ)} (hA : ∀ s, F (p s) = Circle.exp (A s))
    (hB : ∀ s, F (q s) = Circle.exp (B s)) (hA0 : A 0 = B 0) (hA1 : A 1 = B 1) :
    ∃ P : C(I × I, Circle × Circle), (∀ s, P (0, s) = p s) ∧ (∀ s, P (1, s) = q s) ∧
      (∀ t, P (t, 0) = p 0) ∧ (∀ t, P (t, 1) = p 1) ∧ ∀ x, Complex.arg (P x).1 ∈ J := by
  obtain ⟨y, hy⟩ := Circle.exp_surjective (p 0).2
  obtain ⟨u, v, hv, hu, hp'⟩ := exists_lift_torus (fun s => (hJπ (hp s)).2.ne) hy
  obtain ⟨u', v', hv', hu', hq'⟩ := exists_lift_torus (fun s => (hJπ (hq s)).2.ne)
    (hy.trans (congrArg Prod.snd h0))
  have hu0 : u 0 = u' 0 := by rw [hu, hu', h0]
  have hu1 : u 1 = u' 1 := by rw [hu, hu', h1]
  -- the map to the circle has a logarithm on the plane
  let κ : C(ℝ × ℝ, Circle × Circle) := ⟨fun x => (Circle.exp x.1, Circle.exp x.2), by fun_prop⟩
  have hp' (s : I) : κ (u s, v s) = p s := hp' s
  have hq' (s : I) : κ (u' s, v' s) = q s := hq' s
  obtain ⟨e, he⟩ := Circle.exp_surjective ((F.comp κ) 0)
  obtain ⟨h, ⟨-, hh⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (F.comp κ) 0 e he
  have hh' (x : ℝ × ℝ) : Circle.exp (h x) = F (κ x) := congrFun hh x
  have key {a b A : C(I, ℝ)} {p : C(I, Circle × Circle)} (hab : ∀ s, κ (a s, b s) = p s)
      (hA : ∀ s, F (p s) = Circle.exp (A s)) : A 1 - A 0 = h (a 1, b 1) - h (a 0, b 0) := by
    have h2 := congrFun (Circle.eq_of_exp_eq (F := fun s => A s + (h (a 0, b 0) - A 0))
      (G := fun s => h (a s, b s)) (by fun_prop) (by fun_prop) (fun s => ?_) 0 (by ring)) 1
    · linarith
    · rw [Circle.exp_add, Circle.exp_sub, ← hA, hh', hab, hh', hab, ← hA, div_self', mul_one]
  have h2 : h (u 1, v 1) = h (u 1, v' 1) := by
    have h3 := key hp' hA
    have h4 := key hq' hB
    rw [hu0, hv, ← hv'] at h3
    rw [← hu1] at h4
    linarith
  -- so the lifts have the same ends
  have hv1 : v 1 = v' 1 := by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
      (congrArg Prod.snd ((hp' 1).trans (h1.trans (hq' 1).symm)))
    let E : C(Circle, Circle) := ⟨fun z => F (Circle.exp (u 1), z), by fun_prop⟩
    have h3 := Circle.lift_add_int_mul (f := E) (F := fun t => h (u 1, t)) (by fun_prop)
      (fun t => hh' _) (v' 1) k
    have h4 : (k : ℝ) * Circle.degree E * (2 * Real.pi) = 0 := by
      simp only [← hk] at h3
      linarith
    have h5 : (Circle.degree E : ℝ) ≠ 0 := Int.cast_ne_zero.2 (hF _ E fun _ => rfl)
    have h6 : (k : ℝ) = 0 := by simpa [h5, Real.pi_ne_zero] using h4
    simpa [h6] using hk
  let P : I × I → ℝ × ℝ := fun x => ((1 - (x.1 : ℝ)) * u x.2 + x.1 * u' x.2,
    (1 - (x.1 : ℝ)) * v x.2 + x.1 * v' x.2)
  refine ⟨⟨fun x => κ (P x), by fun_prop⟩, fun s => ?_, fun s => ?_, fun t => ?_, fun t => ?_,
    fun x => ?_⟩
  · exact (congrArg κ (Prod.ext (by simp [P]) (by simp [P]))).trans (hp' s)
  · exact (congrArg κ (Prod.ext (by simp [P]) (by simp [P]))).trans (hq' s)
  · refine (congrArg κ (Prod.ext ?_ ?_)).trans (hp' 0)
    · simp only [P, ← hu0]
      ring
    · simp only [P, hv', hv]
      ring
  · refine (congrArg κ (Prod.ext ?_ ?_)).trans (hp' 1)
    · simp only [P, ← hu1]
      ring
    · simp only [P, ← hv1]
      ring
  · have h3 : (P x).1 ∈ J := hJ (hu x.2 ▸ hp x.2) (hu' x.2 ▸ hq x.2) (sub_nonneg.2 x.1.2.2) x.1.2.1
      (by ring)
    have h4 : Complex.arg (Circle.exp (P x).1) = (P x).1 :=
      Circle.arg_exp (hJπ h3).1 (hJπ h3).2.le
    exact h4.symm ▸ h3

/-! ### Pushing out of the annuli -/

section Push

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o}

/-- Maps to one side of the sutures are pushed out of the annuli. -/
private theorem exists_push {R : Set M} (hR : IsClosed R) {ε : ℝ} (hε : ε * ε = 1)
    (hγ : ∀ i p, γ.collar i p ∈ R ↔ 1 ≤ ε * p.2) {X : Type*} [TopologicalSpace X] (f : C(X, M))
    (hf : ∀ x, f x ∈ R ∨ ∃ i p, 0 < ε * p.2 ∧ γ.collar i p = f x) :
    ∃ g : C(X, M), (∀ x, g x ∈ R) ∧ ∀ x, f x ∈ R → g x = f x := by
  let Γ : Set (M × M) := (fun x => (x, x)) '' R ∪ ⋃ i, (fun p : Circle × ℝ =>
    (γ.collar i (p.1, ε * p.2), γ.collar i (p.1, ε))) '' (univ ×ˢ Icc 0 1)
  have hc (i) := (γ.collar i).contMDiff.continuous
  have hΓ : IsClosed Γ := (hR.isCompact.image (by fun_prop)).isClosed.union
    (isClosed_iUnion_of_finite fun i => ((isCompact_univ.prod isCompact_Icc).image
      (((hc i).comp (by fun_prop)).prodMk ((hc i).comp (by fun_prop)))).isClosed)
  have hε' (t : ℝ) : ε * (ε * t) = t := by rw [← mul_assoc, hε, one_mul]
  have hx (x : X) : ∃ y ∈ R, ∀ z, (f x, z) ∈ Γ ↔ z = y := by
    by_cases hx : f x ∈ R
    · refine ⟨f x, hx, fun z => ⟨?_, fun h => Or.inl ⟨_, hx, Prod.ext rfl h.symm⟩⟩⟩
      rintro (⟨w, -, h⟩ | h)
      · exact (Prod.mk.inj h).2.symm.trans (Prod.mk.inj h).1
      · obtain ⟨i, ⟨w, t⟩, ⟨-, -, ht⟩, h⟩ := mem_iUnion.1 h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have h3 := (hγ i _).1 (show γ.collar i (w, ε * t) ∈ R from h1 ▸ hx)
        rw [hε'] at h3
        rw [← h1, ← h2, show t = 1 from le_antisymm ht h3, mul_one]
    · obtain ⟨i, p, hp, hpx⟩ := (hf x).resolve_left hx
      refine ⟨γ.collar i (p.1, ε), (hγ i _).2 hε.ge, fun z => ⟨?_, ?_⟩⟩
      · rintro (⟨w, hw, h⟩ | h)
        · exact absurd ((Prod.mk.inj h).1 ▸ hw) hx
        · obtain ⟨i', p', -, h⟩ := mem_iUnion.1 h
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          obtain ⟨rfl, h3⟩ := collar_eq_collar (h1.trans hpx.symm)
          rw [← h2, ← h3]
      · rintro rfl
        refine Or.inr (mem_iUnion.2 ⟨i, (p.1, ε * p.2),
          ⟨trivial, hp.le, le_of_not_ge fun h => hx ?_⟩, Prod.ext ?_ rfl⟩)
        · exact hpx ▸ (hγ i p).2 h
        · simp only [hε']
          exact hpx
  choose g hg hgΓ using hx
  refine ⟨⟨g, ?_⟩, hg, fun x hx => ?_⟩
  · refine continuous_iff_isClosed.2 fun C hC => ?_
    have h1 := isClosedMap_fst_of_compactSpace (X := X) (Y := M) _
      ((hΓ.preimage (f.continuous.prodMap continuous_id)).inter (hC.preimage continuous_snd))
    convert h1 using 1
    ext x
    simp [hgΓ]
  · exact ((hgΓ x _).1 (Or.inl ⟨_, hx, rfl⟩)).symm

end Push

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] {oZ : Manifold.Orientation (𝓡 3) Z}
  {K : Knot.Link (𝓡 3) Z 1} [Fact (∃ F, Knot.IsSeifertSurface K F)]

/-- The map dual to a capped Seifert surface turns once round the meridians of every tube with this
exterior. -/
private theorem isUnit_degree_meridian (G : Sutured.KnotClosure K oZ) (T : Knot.Tube K)
    {c : C(Circle, G.M)} (hc : ∀ z : Circle, G.inclusion (c z) = T 0 (0, z)) {E : C(Circle, Circle)}
    (hE : ∀ z, (E z : ℂ) = G.cappedDual (G.closure.inclM (c z))) : IsUnit (Circle.degree E) := by
  obtain ⟨T', -, ⟨hr, ho⟩, -, -, ⟨hθ, hn, -⟩, ht⟩ := G.isSeifertCapping
  obtain ⟨-, hj, -⟩ := G.isKnotExterior
  obtain ⟨f, hf⟩ := exists_extension_complement hj hr
    (hθ.continuous.comp G.closure.inclM.continuous) fun _ => hn _
  have hmer (T : Knot.Tube K) : ∃ c : C(Circle, K.complement), ∀ z : Circle,
      (c z : Z) = T 0 (0, z) :=
    ⟨⟨fun z => ⟨T 0 (0, z), T.mem_complement 0 _ z.coe_ne_zero⟩,
      ((T.continuous 0).comp (by fun_prop)).subtype_mk _⟩, fun _ => rfl⟩
  obtain ⟨b, hb⟩ := T.exists_conjOn_preserves oZ
  obtain ⟨c₁, hc₁⟩ := hmer (T.conjOn b)
  obtain ⟨c', hc'⟩ := hmer T'
  have h1 : Circle.degree (f.comp c₁) = 1 := (degree_meridian_eq ho hb hc' hc₁ f).symm.trans
    (degree_eq_one_of_turnsPositively hr hf ht hc')
  let φ : Circle ≃ₜ Circle := bif b 0 then .inv Circle else .refl Circle
  have h2 : E = (f.comp c₁).comp φ := ContinuousMap.ext fun z => Circle.ext ?_
  · rw [h2, Circle.degree_comp, h1, one_mul, Int.isUnit_iff]
    exact Circle.degree_homeomorph φ
  · rw [hE]
    refine (hf (c₁ (φ z)) (c z) ?_).symm
    rw [hc₁, hc, Knot.Tube.conjOn_apply]
    cases hb0 : b 0 <;> simp [φ, hb0, Knot.Tube.discConjIf, ← Circle.coe_inv_eq_conj]

/-! ### The boundary torus -/

private theorem mem_upperPart_iff {q : Circle × Circle} :
    q ∈ upperPart ↔ Complex.arg q.1 ∈ Ioo 0 Real.pi := by
  constructor
  · intro hq
    exact ⟨(Complex.arg_nonneg_iff.2 (le_of_lt hq)).lt_of_ne fun h =>
      (ne_of_gt hq) (Complex.arg_eq_zero_iff.1 h.symm).2, (Complex.arg_le_pi _).lt_of_ne fun h =>
        (ne_of_gt hq) (Complex.arg_eq_pi_iff.1 h).2⟩
  · intro hq
    show 0 < (q.1 : ℂ).im
    rw [← Circle.exp_arg q.1, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_mem_Ioo hq

private theorem mem_lowerPart_iff {q : Circle × Circle} :
    q ∈ lowerPart ↔ Complex.arg q.1 ∈ Ioo (-Real.pi) 0 :=
  ⟨fun h => ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.2 h⟩, fun h => Complex.arg_neg_iff.1 h.2⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o} {T : Knot.Tube K}
  {j : M → Z}

omit [Fact (∃ F, Knot.IsSeifertSurface K F)] in
private theorem exists_boundary (h : IsTubeExterior γ T j oZ) :
    ∃ m : C(Circle × Circle, M), Injective m ∧ ∀ q, j (m q) = torusMap T q := by
  have hm (q) : torusMap T q ∈ range j := by
    rw [h.range_eq]
    exact T.isClosed_exterior.frontier_subset ((exists_torusMap_eq_iff T _).1 ⟨q, rfl⟩)
  choose m hm using hm
  refine ⟨⟨m, h.isEmbedding.continuous_iff.2 ?_⟩, fun p q hpq => torusMap_injective T ?_, hm⟩
  · rw [show j ∘ m = torusMap T from funext hm]
    exact (contMDiff_torusMap T).continuous
  · exact (hm p).symm.trans ((congrArg j hpq).trans (hm q))

omit [Fact (∃ F, Knot.IsSeifertSurface K F)] in
/-- The parts above and below the sutures are the halves of the boundary torus, up to an
isotopy. -/
private theorem exists_halves (h : IsTubeExterior γ T j oZ) : ∃ m : C(I × Circle × Circle, M),
    (∀ q, j (m (0, q)) = torusMap T q) ∧ Injective (fun q => m (1, q)) ∧
      (fun q => m (1, q)) '' upperPart = aboveSutures γ ∧
        (fun q => m (1, q)) '' lowerPart = belowSutures γ := by
  obtain ⟨m, hm, hmj⟩ := exists_boundary h
  obtain ⟨c, a, hc, -⟩ := h.exists_isMeridianPair
  obtain ⟨g, ⟨Φ, -, h2, h3, h4, -⟩, hgP, hgQ, -⟩ := hc.exists_standard
  have key {S : Set M} (hS : S ⊆ (𝓡∂ 3).boundary M) {U : Set (Circle × Circle)}
      (hU : g '' (torusMap T ⁻¹' (j '' S)) = U) : (fun q => m ((Φ 1).symm q)) '' U = S := by
    subst hU
    ext x
    constructor
    · rintro ⟨_, ⟨q, ⟨y, hy, hyq⟩, rfl⟩, rfl⟩
      rw [← hmj] at hyq
      simpa [← h4, ← h.isEmbedding.injective hyq] using hy
    · intro hx
      obtain ⟨q, hq⟩ := (h.mem_boundary_iff x).1 (hS hx)
      refine ⟨g q, ⟨q, ⟨x, hx, hq.symm⟩, rfl⟩, ?_⟩
      rw [← h4]
      exact h.isEmbedding.injective ((congrArg (j ∘ m) ((Φ 1).symm_apply_apply q)).trans
        ((hmj q).trans hq))
  refine ⟨⟨fun p => m ((Φ p.1).symm p.2), m.continuous.comp (h2.continuous.comp
    (by fun_prop : Continuous fun p : I × Circle × Circle => ((p.1 : ℝ), p.2)))⟩, fun q => ?_,
    hm.comp (Φ 1).symm.injective, key (fun x hx => ?_) hgP, key (fun x hx => ?_) hgQ⟩
  · refine Eq.trans (congrArg (j ∘ m) ?_) (hmj q)
    exact (Φ 0).toEquiv.symm_apply_eq.2 (h3 q).symm
  · exact (mem_boundary_iff_sutures h.tori).2 (Or.inl hx)
  · exact (mem_boundary_iff_sutures h.tori).2 (Or.inr (Or.inl hx))

/-! ### Paths round the knot -/

omit [T2Space Z] [Fact (∃ F, Knot.IsSeifertSurface K F)] in
private theorem exists_isTubeExterior (G : Sutured.KnotClosure K oZ) :
    ∃ T : Knot.Tube K, IsTubeExterior G.sutures T G.inclusion oZ := by
  obtain ⟨T, h1, h2, h3, h4, h5, h6, h7⟩ := G.isKnotExterior
  exact ⟨T, h1, h2, h3, h4, h5, h6, h7⟩

/-- The map dual to a capped Seifert surface turns once round the circles that are homotopic to
meridians in the exterior. -/
private theorem isUnit_degree_of_homotopy (G : Sutured.KnotClosure K oZ) {T : Knot.Tube K}
    {m : C(I × Circle × Circle, G.M)} (hm : ∀ q, G.inclusion (m (0, q)) = torusMap T q) (t : I)
    (w : Circle) {E : C(Circle, Circle)}
    (hE : ∀ z, (E z : ℂ) = G.cappedDual (G.closure.inclM (m (t, w, z)))) :
    IsUnit (Circle.degree E) := by
  obtain ⟨-, -, -, -, -, ⟨hθ, hn, -⟩, -⟩ := G.isSeifertCapping
  let F : C(I × Circle, Circle) := ⟨fun p => ⟨G.cappedDual (G.closure.inclM
    (m (p.1 * t, Circle.exp (p.1 * Complex.arg w), p.2))), mem_sphere_zero_iff_norm.2 (hn _)⟩,
      (hθ.continuous.comp (G.closure.inclM.continuous.comp
        (m.continuous.comp (by fun_prop)))).subtype_mk _⟩
  have h1 : (⟨fun z => F (0, z), by fun_prop⟩ : C(Circle, Circle)).Homotopic E :=
    ⟨⟨F, fun z => rfl, fun z => Circle.ext (by simp [F, hE])⟩⟩
  rw [← Circle.degree_eq_of_homotopic h1]
  refine isUnit_degree_meridian G T (c := ⟨fun z => m (0, 1, z), by fun_prop⟩) (fun z => ?_)
    fun z => ?_
  · exact (hm _).trans (by rw [← torusMap_exp, Circle.exp_zero])
  · show G.cappedDual (G.closure.inclM (m (0 * t, Circle.exp ((0 : I) * Complex.arg w), z))) = _
    simp

/-- The map dual to a capped Seifert surface turns once round every suture. -/
theorem isUnit_degree_suture (G : Sutured.KnotClosure K oZ) (i : Fin G.sutures.numAnnuli)
    {E : C(Circle, Circle)}
    (hE : ∀ z, (E z : ℂ) = G.cappedDual (G.closure.inclM (G.sutures.suture i z))) :
    IsUnit (Circle.degree E) := by
  obtain ⟨T, hT⟩ := exists_isTubeExterior G
  obtain ⟨m, hm, hmj⟩ := exists_boundary hT
  obtain ⟨t, ht⟩ := hT.exists_suture i
  have hj := hT.isEmbedding.injective
  have h1 (z : Circle) : ∃ w : Circle, m (Circle.exp t, w) = G.sutures.suture i z := by
    obtain ⟨⟨u, w⟩, ⟨rfl, hw⟩, he⟩ := ht.subset ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨⟨w, hw⟩, hj ((hmj _).trans ((torusMap_exp T _ _).trans he))⟩
  choose φ hφ using h1
  have hφc : Continuous φ := by
    have h2 := (m.continuous.isClosedEmbedding hm).isEmbedding.continuous_iff.2
      (show Continuous (m ∘ fun z => (Circle.exp t, φ z)) by
        rw [show (m ∘ fun z => (Circle.exp t, φ z)) = G.sutures.suture i from funext hφ]
        exact (G.sutures.collar i).contMDiff.continuous.comp (by fun_prop))
    exact continuous_snd.comp h2
  have hφb : Bijective φ := by
    refine ⟨fun z z' h => ?_, fun w => ?_⟩
    · exact (Prod.ext_iff.1 ((G.sutures.collar_isEmbedding i).injective ((hφ z).symm.trans
        ((congrArg (fun w => m (Circle.exp t, w)) h).trans (hφ z'))))).1
    · obtain ⟨_, ⟨z, rfl⟩, hz⟩ := ht.symm.subset
        ⟨(t, (w : ℂ)), ⟨rfl, mem_sphere_zero_iff_norm.2 w.norm_coe⟩, rfl⟩
      rw [← hφ, ← torusMap_exp, ← hmj] at hz
      exact ⟨z, (Prod.ext_iff.1 (hm (hj hz))).2⟩
  obtain ⟨-, -, -, -, -, ⟨hθ, hn, -⟩, -⟩ := G.isSeifertCapping
  let E' : C(Circle, Circle) := ⟨fun z => ⟨G.cappedDual (G.closure.inclM (m (Circle.exp t, z))),
    mem_sphere_zero_iff_norm.2 (hn _)⟩, (hθ.continuous.comp (G.closure.inclM.continuous.comp
      (m.continuous.comp (by fun_prop)))).subtype_mk _⟩
  let Φ : Circle ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2 (f := .ofBijective φ hφb) hφc
  have h2 : E = E'.comp Φ := ContinuousMap.ext fun z => Circle.ext ?_
  · rw [h2, Circle.degree_comp]
    exact (isUnit_degree_of_homotopy G (m := m.comp ⟨Prod.snd, continuous_snd⟩) hmj 0
      (Circle.exp t) fun _ => rfl).mul (Int.isUnit_iff.2 (Circle.degree_homeomorph Φ))
  · rw [hE, ← hφ]
    rfl

omit [T2Space Z] in
/-- Paths on one side of the sutures. -/
private theorem exists_homotopy_side (G : Sutured.KnotClosure K oZ) {R : Set G.M} (hR : IsClosed R)
    {ε : ℝ} (hε : ε * ε = 1) (hγ : ∀ i p, G.sutures.collar i p ∈ R ↔ 1 ≤ ε * p.2)
    {m : C(Circle × Circle, G.M)} (hm : Injective m)
    (hd : ∀ (w : Circle) (E : C(Circle, Circle)),
      (∀ z, (E z : ℂ) = G.cappedDual (G.closure.inclM (m (w, z)))) → IsUnit (Circle.degree E))
    {J : Set ℝ} (hJ : Convex ℝ J) (hJπ : J ⊆ Ioo (-Real.pi) Real.pi)
    (hmJ : m '' {q | Complex.arg q.1 ∈ J} =
      {x | x ∈ R ∨ ∃ i p, 0 < ε * p.2 ∧ G.sutures.collar i p = x}) {p q : C(I, G.M)}
    (hp : ∀ s, p s ∈ R) (hq : ∀ s, q s ∈ R) (h0 : p 0 = q 0) (h1 : p 1 = q 1) {A B : C(I, ℝ)}
    (hA : ∀ s, G.cappedDual (G.closure.inclM (p s)) = Complex.exp (A s * .I))
    (hB : ∀ s, G.cappedDual (G.closure.inclM (q s)) = Complex.exp (B s * .I)) (hA0 : A 0 = B 0)
    (hA1 : A 1 = B 1) : ∃ P : C(I × I, G.M), (∀ s, P (0, s) = p s) ∧ (∀ s, P (1, s) = q s) ∧
      (∀ t, P (t, 0) = p 0) ∧ (∀ t, P (t, 1) = p 1) ∧ ∀ x, P x ∈ R := by
  have hlift {p : C(I, G.M)} (hp : ∀ s, p s ∈ R) :
      ∃ p' : C(I, Circle × Circle), (∀ s, Complex.arg (p' s).1 ∈ J) ∧ ∀ s, m (p' s) = p s := by
    have h (s) : p s ∈ m '' {q | Complex.arg q.1 ∈ J} := hmJ ▸ Or.inl (hp s)
    choose p' hp' h using h
    refine ⟨⟨p', (m.continuous.isClosedEmbedding hm).isEmbedding.continuous_iff.2 ?_⟩, hp', h⟩
    rw [show m ∘ p' = p from funext h]
    exact p.continuous
  obtain ⟨p', hp', hmp⟩ := hlift hp
  obtain ⟨q', hq', hmq⟩ := hlift hq
  obtain ⟨-, -, -, -, -, ⟨hθ, hn, -⟩, -⟩ := G.isSeifertCapping
  obtain ⟨P, hP0, hP1, hPl, hPr, hPJ⟩ := exists_homotopy_torus
    (F := ⟨fun q => ⟨G.cappedDual (G.closure.inclM (m q)), mem_sphere_zero_iff_norm.2 (hn _)⟩,
      (hθ.continuous.comp (G.closure.inclM.continuous.comp m.continuous)).subtype_mk _⟩)
    (fun w E hE => (hd w E fun z => congrArg Subtype.val (hE z)).ne_zero) hJ hJπ hp' hq'
    (hm (by rw [hmp, hmq, h0])) (hm (by rw [hmp, hmq, h1]))
    (fun s => Circle.ext ((congrArg (G.cappedDual ∘ G.closure.inclM) (hmp s)).trans (hA s)))
    (fun s => Circle.ext ((congrArg (G.cappedDual ∘ G.closure.inclM) (hmq s)).trans (hB s))) hA0 hA1
  obtain ⟨P', hP', hPR⟩ := exists_push hR hε hγ (m.comp P) fun x => hmJ.subset ⟨_, hPJ x, rfl⟩
  have key {x : I × I} {y : G.M} (hy : y ∈ R) (h : m (P x) = y) : P' x = y :=
    (hPR x (h.symm ▸ hy)).trans h
  exact ⟨P', fun s => key (hp s) (by rw [hP0, hmp]), fun s => key (hq s) (by rw [hP1, hmq]),
    fun t => key (hp 0) (by rw [hPl, hmp]), fun t => key (hp 1) (by rw [hPr, hmp]), hP'⟩

private theorem exists_halves_dual (G : Sutured.KnotClosure K oZ) : ∃ m : C(Circle × Circle, G.M),
    Injective m ∧ (∀ (w : Circle) (E : C(Circle, Circle)),
      (∀ z, (E z : ℂ) = G.cappedDual (G.closure.inclM (m (w, z)))) → IsUnit (Circle.degree E)) ∧
      m '' upperPart = aboveSutures G.sutures ∧ m '' lowerPart = belowSutures G.sutures := by
  obtain ⟨T, hT⟩ := exists_isTubeExterior G
  obtain ⟨m, hm0, hm, hma, hmb⟩ := exists_halves hT
  exact ⟨⟨fun q => m (1, q), by fun_prop⟩, hm,
    fun w E hE => isUnit_degree_of_homotopy G hm0 1 w hE, hma, hmb⟩

/-- **Paths in `R₊`**, for the exterior of a knot, are homotopic if they have the same ends and turn
equally often round the knot. -/
theorem exists_homotopy_rPlus (G : Sutured.KnotClosure K oZ) {p q : C(unitInterval, G.M)}
    (hp : ∀ s, p s ∈ G.sutures.rPlus) (hq : ∀ s, q s ∈ G.sutures.rPlus) (h0 : p 0 = q 0)
    (h1 : p 1 = q 1) {A B : C(unitInterval, ℝ)}
    (hA : ∀ s, G.cappedDual (G.closure.inclM (p s)) = Complex.exp (A s * .I))
    (hB : ∀ s, G.cappedDual (G.closure.inclM (q s)) = Complex.exp (B s * .I)) (hA0 : A 0 = B 0)
    (hA1 : A 1 = B 1) : ∃ P : C(unitInterval × unitInterval, G.M), (∀ s, P (0, s) = p s) ∧
      (∀ s, P (1, s) = q s) ∧ (∀ t, P (t, 0) = p 0) ∧ (∀ t, P (t, 1) = p 1) ∧
        ∀ x, P x ∈ G.sutures.rPlus := by
  obtain ⟨m, hm, hd, hma, -⟩ := exists_halves_dual G
  refine exists_homotopy_side G G.sutures.isClosed_rPlus (one_mul 1) (fun i p => ?_) hm hd
    (convex_Ioo 0 Real.pi) (Ioo_subset_Ioo_left (by linarith [Real.pi_pos])) ?_ hp hq h0 h1 hA hB
    hA0 hA1
  · rw [G.sutures.mem_rPlus_iff, one_mul]
  · simp only [← mem_upperPart_iff, one_mul]
    exact hma

/-- **Paths in `R₋`**, for the exterior of a knot, are homotopic if they have the same ends and turn
equally often round the knot. -/
theorem exists_homotopy_rMinus (G : Sutured.KnotClosure K oZ) {p q : C(unitInterval, G.M)}
    (hp : ∀ s, p s ∈ G.sutures.rMinus) (hq : ∀ s, q s ∈ G.sutures.rMinus) (h0 : p 0 = q 0)
    (h1 : p 1 = q 1) {A B : C(unitInterval, ℝ)}
    (hA : ∀ s, G.cappedDual (G.closure.inclM (p s)) = Complex.exp (A s * .I))
    (hB : ∀ s, G.cappedDual (G.closure.inclM (q s)) = Complex.exp (B s * .I)) (hA0 : A 0 = B 0)
    (hA1 : A 1 = B 1) : ∃ P : C(unitInterval × unitInterval, G.M), (∀ s, P (0, s) = p s) ∧
      (∀ s, P (1, s) = q s) ∧ (∀ t, P (t, 0) = p 0) ∧ (∀ t, P (t, 1) = p 1) ∧
        ∀ x, P x ∈ G.sutures.rMinus := by
  obtain ⟨m, hm, hd, -, hmb⟩ := exists_halves_dual G
  refine exists_homotopy_side G G.sutures.isClosed_rMinus (ε := -1) (by norm_num) (fun i p => ?_) hm
    hd (convex_Ioo (-Real.pi) 0) (Ioo_subset_Ioo_right Real.pi_pos.le) ?_ hp hq h0 h1 hA hB hA0 hA1
  · rw [G.sutures.mem_rMinus_iff, neg_one_mul, le_neg]
  · simp only [← mem_lowerPart_iff, neg_one_mul, neg_pos]
    exact hmb

end FurtherProofs.InstantonKnot
