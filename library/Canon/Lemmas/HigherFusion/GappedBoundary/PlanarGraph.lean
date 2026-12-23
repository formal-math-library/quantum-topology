import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.Bordism.Higher.StrSimplex

/-!
# Framed bordisms that are graphs over a plane

A smooth function `h` of two variables `(x, t₀)` cuts out, in `ℝ × ℝ^3` with the height `x` and
the three coordinates `(t₀, t₁, t₂)` of a box, the hypersurface `t₁ = h(x, t₀)`.  When it is
bounded in the box and meets the cuts transversally it is a three-dimensional bordism embedded in
`ℝ^1 × ℝ^3`, the product of a planar family of curves with the direction `t₂`, and linear forms
that are injective on its tangent spaces frame it.  Circles, discs and pants of this shape are the
bordisms on which the value of a field theory at a circle is computed.

## Main definitions

* `HigherFusion.IsGraphBordism I h`: the conditions on `h`.
* `HigherFusion.planarBordism`, `HigherFusion.planarStrSimplex`: the bordism, plain and framed.
-/

open CategoryTheory Bundle HigherBord

open scoped ContDiff Topology

noncomputable section

namespace HigherFusion

variable {k : Fin 3 → ℕ} {I : ∀ i : Fin 3, IntSimplex (k i) 0} {h : ℝ × ℝ → ℝ}

/-- The pair `(x, t₀)` of a point of `ℝ × ℝ^3`, as a continuous linear map. -/
def planarPair : ((Fin 1 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ × ℝ :=
  ((ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The hypersurface `t₁ = h(x, t₀)` in the box spanned by the intervals `I`. -/
def planarGraph (I : ∀ i : Fin 3, IntSimplex (k i) 0) (h : ℝ × ℝ → ℝ) :
    Set (HigherBord.Total 1 3 0) :=
  {x | h (x.1 0, x.2.1 0) = x.2.1 1 ∧ x.2 ∈ boxFamily I}

/-- The two equations of a planar graph in the ambient vector space: the equation of the graph
and that of the extended `0`-simplex. -/
def planarEquation (h : ℝ × ℝ → ℝ) (e : Ambient 1 3 0) : Fin 2 → ℝ :=
  ![h (e.1 0, e.2.1 0) - e.2.1 1, e.2.2 0 - 1]

/-- The conditions under which the graph of `h` in the box of `I` is a bordism: `h` is smooth,
the graph is bounded in the height, over the cuts in the direction `0` the height can be moved
independently of the box coordinates, and over the cuts in the direction `1` the value of `h`
can be moved. -/
def IsGraphBordism (I : ∀ i : Fin 3, IntSimplex (k i) 0) (h : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ h ∧
    (∃ R : ℝ, ∀ x ∈ planarGraph I h, |x.1 0| ≤ R) ∧
    (∀ j, ∀ x ∈ planarGraph I h, (I 0).a j x.2.2 ≤ x.2.1 0 →
      x.2.1 0 ≤ (I 0).b j x.2.2 → fderiv ℝ h (x.1 0, x.2.1 0) (1, 0) ≠ 0) ∧
    ∀ j, ∀ x ∈ planarGraph I h, (I 1).a j x.2.2 ≤ x.2.1 1 →
      x.2.1 1 ≤ (I 1).b j x.2.2 → ∃ v : ℝ × ℝ, fderiv ℝ h (x.1 0, x.2.1 0) v ≠ 0

/-- The function of a graph bordism is smooth. -/
theorem IsGraphBordism.contDiff (hp : IsGraphBordism I h) : ContDiff ℝ ∞ h :=
  hp.1

/-- A graph bordism is bounded in the height. -/
theorem IsGraphBordism.bounded (hp : IsGraphBordism I h) :
    ∃ R : ℝ, ∀ x ∈ planarGraph I h, |x.1 0| ≤ R :=
  hp.2.1

/-- Over the cuts in the direction `0` the height of a graph bordism moves freely. -/
theorem IsGraphBordism.cut_zero (hp : IsGraphBordism I h) : ∀ j, ∀ x ∈ planarGraph I h,
    (I 0).a j x.2.2 ≤ x.2.1 0 → x.2.1 0 ≤ (I 0).b j x.2.2 →
      fderiv ℝ h (x.1 0, x.2.1 0) (1, 0) ≠ 0 :=
  hp.2.2.1

/-- Over the cuts in the direction `1` the value of the function of a graph bordism moves. -/
theorem IsGraphBordism.cut_one (hp : IsGraphBordism I h) : ∀ j, ∀ x ∈ planarGraph I h,
    (I 1).a j x.2.2 ≤ x.2.1 1 → x.2.1 1 ≤ (I 1).b j x.2.2 →
      ∃ v : ℝ × ℝ, fderiv ℝ h (x.1 0, x.2.1 0) v ≠ 0 :=
  hp.2.2.2

/-- The two equations of a planar graph are smooth. -/
theorem contDiff_planarEquation (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (planarEquation h) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun e : Ambient 1 3 0 => h (e.1 0, e.2.1 0) - e.2.1 1
    exact (hh.comp (by fun_prop)).sub (by fun_prop)
  · show ContDiff ℝ ∞ fun e : Ambient 1 3 0 => e.2.2 0 - 1
    fun_prop

/-- The derivative of the two equations. -/
theorem fderiv_planarEquation (hh : ContDiff ℝ ∞ h) (x e : Ambient 1 3 0) :
    fderiv ℝ (planarEquation h) x e =
      ![fderiv ℝ h (x.1 0, x.2.1 0) (e.1 0, e.2.1 0) - e.2.1 1, e.2.2 0] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((contDiff_planarEquation hh).differentiable (by simp) x) fun i => ?_
  fin_cases i
  · have h1 : HasDerivAt (fun s : ℝ => h ((x.1 0, x.2.1 0) + s • (e.1 0, e.2.1 0)))
        (fderiv ℝ h (x.1 0, x.2.1 0) (e.1 0, e.2.1 0)) 0 :=
      ((hh.differentiable (by simp)) _).hasFDerivAt.hasLineDerivAt _
    have h2 : HasDerivAt (fun s : ℝ => x.2.1 1 + s * e.2.1 1) (e.2.1 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.1 1)).const_add (x.2.1 1)
    exact h1.sub h2
  · have hs : HasDerivAt (fun s : ℝ => x.2.2 0 + s * e.2.2 0 - 1) (e.2.2 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 0)).const_add (x.2.2 0)).sub_const 1
    exact hs

/-- The two equations are a local equation of the graph at each of its points. -/
theorem IsGraphBordism.isLocalEquation (hp : IsGraphBordism I h) {x : HigherBord.Total 1 3 0}
    (hx : x ∈ planarGraph I h) :
    IsLocalEquation (HigherBord.Total.toAmbient '' planarGraph I h) x.toAmbient
      (planarEquation h) := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 1 I
  refine ⟨contDiff_planarEquation hp.contDiff, fun y => ?_, W, hWo, (hW x).2 hx.2, ?_⟩
  · refine ⟨(0, Pi.single (1 : Fin 3) (-y 0), fun _ => y 1), ?_⟩
    rw [fderiv_planarEquation hp.contDiff]
    funext i
    fin_cases i
    · simp only [Pi.zero_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide)]
      show fderiv ℝ h _ ((0 : ℝ), (0 : ℝ)) - -y 0 = y 0
      rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, map_zero]
      ring
    · rfl
  · ext e
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      have hsum : y.2.2.1 0 = 1 := by
        have := y.2.2.2
        rwa [Fin.sum_univ_one] at this
      funext i
      fin_cases i
      · exact sub_eq_zero.2 hy.1
      · show y.2.2.1 0 - 1 = 0
        rw [hsum, sub_self]
    · rintro ⟨h1, h2⟩
      have h0 : h (e.1 0, e.2.1 0) - e.2.1 1 = 0 := congrFun h1 0
      have hs : e.2.2 0 - 1 = 0 := congrFun h1 1
      let z : HigherBord.Total 1 3 0 := (e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_one]; linarith⟩)
      exact ⟨⟨z, ⟨sub_eq_zero.1 h0, (hW z).1 h2⟩, rfl⟩, h2⟩

/-- The graph is bounded in the height. -/
theorem IsGraphBordism.isBounded_fst (hp : IsGraphBordism I h) :
    Bornology.IsBounded (Prod.fst '' planarGraph I h) := by
  obtain ⟨R, hR⟩ := hp.bounded
  refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := max R 0)).subset ?_
  rintro v ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  intro i
  rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]
  exact (hR x hx).trans (le_max_left _ _)

/-- The graph is closed over the box. -/
theorem IsGraphBordism.mem_of_mem_closure (hp : IsGraphBordism I h) {x : HigherBord.Total 1 3 0}
    (hx : x ∈ closure (planarGraph I h)) (hbox : x.2 ∈ boxFamily I) : x ∈ planarGraph I h := by
  have hcl : IsClosed {y : HigherBord.Total 1 3 0 | h (y.1 0, y.2.1 0) = y.2.1 1} :=
    isClosed_eq (hp.contDiff.continuous.comp (by unfold HigherBord.Total; fun_prop))
      (by unfold HigherBord.Total; fun_prop)
  exact ⟨closure_minimal (fun y hy => hy.1) hcl hx, hbox⟩

/-- The bordism `t₁ = h(x, t₀)` in the box of `I`. -/
def planarBordism (I : ∀ i : Fin 3, IntSimplex (k i) 0) (h : ℝ × ℝ → ℝ)
    (hp : IsGraphBordism I h) : PBordSimplex 1 3 3 k 0 where
  I := I
  M := planarGraph I h
  subset_box _ hx := hx.2
  isBounded := hp.isBounded_fst
  isClosed _ hx hbox := hp.mem_of_mem_closure hx hbox
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded hp.isBounded_fst
      (fun _ hx hbox => hp.mem_of_mem_closure hx hbox) hK hKc
  submersion x hx := by
    refine ⟨⟨x, hx, rfl⟩, 2, planarEquation h, ?_, hp.isLocalEquation hx,
      fun e he => (hp.isLocalEquation hx).simplexProj_mem hx he, fun w hw => ⟨0, by simp, ?_⟩⟩
    · rw [finrank_ambient]
    · rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]
  cut_submersive i j x hx h1 h2 := by
    refine ⟨⟨x, hx, rfl⟩, 2, planarEquation h, ?_, hp.isLocalEquation hx,
      fun e he => (hp.isLocalEquation hx).cutProj_mem hx i he, fun w hw => ?_⟩
    · rw [finrank_ambient]
    · set D : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ h (x.1 0, x.2.1 0) with hD
      let W : Fin 3 → ℝ := fun m => if hm : i ≤ m then w.1 ⟨m, hm⟩ else 0
      have hkey : ∃ (a : ℝ) (T : Fin 3 → ℝ),
          D (a, T 0) = T 1 ∧ ∀ m, i ≤ m → T m = W m := by
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by
          fin_cases i <;> simp
        · refine ⟨(W 1 - D (0, W 0)) / D (1, 0), W, ?_, fun m _ => rfl⟩
          have h10 : D (1, 0) ≠ 0 := hp.cut_zero j x hx h1 h2
          have hsplit : (((W 1 - D (0, W 0)) / D (1, 0)), W 0) =
              ((W 1 - D (0, W 0)) / D (1, 0)) • ((1, 0) : ℝ × ℝ) + (0, W 0) := by simp
          rw [hsplit, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h10]
          ring
        · obtain ⟨v, hv⟩ := hp.cut_one j x hx h1 h2
          have hv' : D v ≠ 0 := hv
          refine ⟨(W 1 / D v) * v.1, ![(W 1 / D v) * v.2, W 1, W 2], ?_, fun m hm => ?_⟩
          · show D ((W 1 / D v) * v.1, (W 1 / D v) * v.2) = W 1
            rw [show (((W 1 / D v) * v.1), (W 1 / D v) * v.2) = (W 1 / D v) • v from rfl,
              map_smul, smul_eq_mul, div_mul_cancel₀ _ hv']
          · fin_cases m
            · exact absurd hm (by decide)
            · rfl
            · rfl
        · refine ⟨0, ![0, 0, W 2], ?_, fun m hm => ?_⟩
          · show D ((0 : ℝ), (0 : ℝ)) = 0
            rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, map_zero]
          · fin_cases m
            · exact absurd hm (by decide)
            · exact absurd hm (by decide)
            · rfl
      obtain ⟨a, T, hT, hT'⟩ := hkey
      refine ⟨(fun _ => a, T, 0), ?_, Prod.ext (funext fun m => ?_)
        (eq_zero_of_mem_simplexDirection_zero hw.2).symm⟩
      · rw [fderiv_planarEquation hp.contDiff]
        funext b
        fin_cases b
        · show D (a, T 0) - T 1 = 0
          rw [hT, sub_self]
        · rfl
      · exact (hT' m.1 m.2).trans (dif_pos m.2)

/-- A vector is tangent to the graph exactly when its component along `t₁` is the derivative of
`h` at its components along `(x, t₀)`. -/
theorem IsGraphBordism.mem_verticalSpace (hp : IsGraphBordism I h) {x : HigherBord.Total 1 3 0}
    (hx : x ∈ planarGraph I h) (u : (Fin 1 → ℝ) × (Fin 3 → ℝ)) :
    u ∈ verticalSpace (planarGraph I h) x ↔
      fderiv ℝ h (x.1 0, x.2.1 0) (u.1 0, u.2 0) = u.2 1 := by
  have hmem : x.toAmbient ∈ HigherBord.Total.toAmbient '' planarGraph I h := ⟨x, hx, rfl⟩
  change (u.1, u.2, (0 : Fin 1 → ℝ)) ∈
    tangentSpace (HigherBord.Total.toAmbient '' planarGraph I h) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker (hp.isLocalEquation hx) hmem, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, fderiv_planarEquation hp.contDiff]
  constructor
  · exact fun hu => sub_eq_zero.1 (congrFun hu 0)
  · intro hu
    funext i
    fin_cases i
    · exact sub_eq_zero.2 hu
    · rfl

/-- The tangent spaces of the graph have dimension three. -/
theorem IsGraphBordism.finrank_verticalSpace (hp : IsGraphBordism I h) {x : HigherBord.Total 1 3 0}
    (hx : x ∈ planarGraph I h) :
    Module.finrank ℝ (verticalSpace (planarGraph I h) x) = 3 := by
  set D : ((Fin 1 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
    (fderiv ℝ h (x.1 0, x.2.1 0)).comp planarPair -
      (ContinuousLinearMap.proj (1 : Fin 3)).comp (ContinuousLinearMap.snd ℝ _ _) with hD
  have hDu : ∀ u : (Fin 1 → ℝ) × (Fin 3 → ℝ),
      D u = fderiv ℝ h (x.1 0, x.2.1 0) (u.1 0, u.2 0) - u.2 1 := fun _ => rfl
  have heq : verticalSpace (planarGraph I h) x =
      LinearMap.ker (D : ((Fin 1 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] ℝ) := by
    ext u
    rw [hp.mem_verticalSpace hx, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hDu, sub_eq_zero]
  have hne : (D : ((Fin 1 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] ℝ) ≠ 0 := fun h0 => by
    have h1 : D (0, Pi.single (1 : Fin 3) 1) = 0 := LinearMap.congr_fun h0 _
    rw [hDu] at h1
    simp only [Pi.zero_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide)] at h1
    rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, map_zero] at h1
    norm_num at h1
  have hsum := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rw [heq]
  simp [Module.finrank_prod] at hsum
  omega

/-- Linear forms that are injective on the tangent spaces of the graph, as isomorphisms of these
with `ℝ^3`. -/
def IsGraphBordism.triv (hp : IsGraphBordism I h)
    (L : planarGraph I h → ((Fin 1 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hL : ∀ (x : planarGraph I h) u, fderiv ℝ h (x.1.1 0, x.1.2.1 0) (u.1 0, u.2 0) = u.2 1 →
      L x u = 0 → u = 0) (x : planarGraph I h) :
    verticalSpace (planarGraph I h) x.1 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.ofBijective ((L x).comp (Submodule.subtype _))
    (by
      have hinj : Function.Injective
          ((L x).comp (verticalSpace (planarGraph I h) x.1).subtype) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro u hu
        exact Subtype.ext (hL x u.1 ((hp.mem_verticalSpace x.2 u.1).1 u.2) hu)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [hp.finrank_verticalSpace x.2, finrank_euclideanSpace_fin])).1 hinj⟩)

/-- The graph of `h`, framed by the linear forms `L`. -/
def planarStrSimplex (I : ∀ i : Fin 3, IntSimplex (k i) 0) (h : ℝ × ℝ → ℝ)
    (hp : IsGraphBordism I h)
    (L : planarGraph I h → ((Fin 1 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hL : ∀ (x : planarGraph I h) u, fderiv ℝ h (x.1.1 0, x.1.2.1 0) (u.1 0, u.2 0) = u.2 1 →
      L x u = 0 → u = 0)
    (hc : Continuous fun p : planarGraph I h × ((Fin 1 → ℝ) × (Fin 3 → ℝ)) => L p.1 p.2) :
    StrSimplex (EuclideanSpace ℝ (Fin 3)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3)))
      1 3 3 k 0 :=
  StrSimplex.ofContinuous (planarBordism I h hp) (fun _ => PUnit.unit) continuous_const
    (fun x => hp.triv L hL x)
    ((Bundle.Trivial.isInducing_toProd PUnit.{1}
      (EuclideanSpace ℝ (Fin 3))).continuous_iff.2
        (continuous_const.prodMk (hc.comp
          (((continuous_fst.comp continuous_subtype_val).subtype_mk fun q => q.2.1).prodMk
            (continuous_snd.comp continuous_subtype_val)))))

/-- The triples of the graph of a framed planar bordism. -/
theorem mem_graphInf_planarStrSimplex (hp : IsGraphBordism I h)
    (L : planarGraph I h → ((Fin 1 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hL : ∀ (x : planarGraph I h) u, fderiv ℝ h (x.1.1 0, x.1.2.1 0) (u.1 0, u.2 0) = u.2 1 →
      L x u = 0 → u = 0)
    (hc : Continuous fun p : planarGraph I h × ((Fin 1 → ℝ) × (Fin 3 → ℝ)) => L p.1 p.2)
    (z : GraphInf (EuclideanSpace ℝ (Fin 3)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3)))
      3 0) :
    z ∈ (planarStrSimplex I h hp L hL hc).graphInf ↔
      ∃ (x : HigherBord.Total 1 3 0) (u : (Fin 1 → ℝ) × (Fin 3 → ℝ)) (hx : x ∈ planarGraph I h),
        fderiv ℝ h (x.1 0, x.2.1 0) (u.1 0, u.2 0) = u.2 1 ∧
          z = ((x.toInf, (extendZero 1 u.1, u.2)), ⟨PUnit.unit, L ⟨x, hx⟩ u⟩) := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.1.1, q.1.2, q.2.1, (hp.mem_verticalSpace q.2.1 q.1.2).1 q.2.2, rfl⟩
  · rintro ⟨x, u, hx, hu, rfl⟩
    exact ⟨⟨(x, u), hx, (hp.mem_verticalSpace hx u).2 hu⟩, rfl⟩

end HigherFusion

end
