/-
Sections of pulled back line bundles on the domains of torus-fixed stable maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CoverCohomology
import Canon.Lemmas.GromovWitten.FixedMaps.Uniqueness
import Canon.Lemmas.GromovWitten.Functions.Basic

/-!
# Sections on an assembled stable map

A stable map `f` to the sphere is put together from curves `C v` and covers.  A section of the pull
back of the line bundle `O(l)` is constant on the curves and a polynomial on every cover.

## Main definitions

* `GromovWitten.FixedMaps.IsAssembly.sectionValue`: the value of a section at a vertex.
* `GromovWitten.FixedMaps.IsAssembly.sectionPolynomial`: the polynomial of a section on a cover.
* `GromovWitten.FixedMaps.IsAssembly.sectionCoordinates`: the values and the inner coefficients.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.bijective_sectionCoordinates`: these are coordinates on the
  space of sections, if `l` is positive.
* `GromovWitten.FixedMaps.IsAssembly.lineSections_eq_bot`: there are no sections if `l` is negative.
* `GromovWitten.FixedMaps.IsAssembly.sectionCoordinates_sectionAction`: the weights of the torus.
* `GromovWitten.FixedMaps.IsAssembly.sectionCoordinates_pullSections`: the coordinates under an
  isomorphism.
-/

open Function Set Topology Filter Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open RiemannSurface StableMappingClass.Moduli
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- A function is holomorphic at a point of an open part if its restriction to the part is. -/
theorem mdifferentiableAt_of_comp {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {i : X → Y}
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (he : IsOpenEmbedding i) {s : Y → ℂ} {x : X}
    (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (s ∘ i) x) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s (i x) := by
  have : Nonempty X := ⟨x⟩
  have hx := leftInverse_invFun he.injective x
  refine (MDifferentiableAt.comp (I' := 𝓘(ℂ)) (i x) (by rwa [hx])
    ((mdifferentiableOn_invFun hi he).mdifferentiableAt (he.isOpen_range.mem_nhds ⟨x, rfl⟩)))
    |>.congr_of_eventuallyEq ?_
  filter_upwards [he.isOpen_range.mem_nhds ⟨x, rfl⟩] with y hy
  exact (congrArg s (invFun_eq hy)).symm

/-- The derivative along a field depends on the function near the point only. -/
theorem fieldDerivative_congr {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (ξ : atlas ℂ X → ℂ → ℂ) {s s' : X → ℂ} {x : X} (h : s =ᶠ[𝓝 x] s') :
    fieldDerivative ξ s x = fieldDerivative ξ s' x := by
  have hx := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
  rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at hx
  have h1 : s ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)] s' ∘ (chartAt ℂ x).symm := hx.eventually h
  exact congrArg (_ * ·) h1.deriv_eq

/-- The derivative of a composition along a field. -/
theorem fieldDerivative_comp {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    (ξ : atlas ℂ X → ℂ → ℂ) {u : X → ℂ} {x : X} (hu : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u x) {p : ℂ → ℂ}
    (hp : DifferentiableAt ℂ p (u x)) :
    fieldDerivative ξ (p ∘ u) x = deriv p (u x) * fieldDerivative ξ u x := by
  have h := differentiableAt_comp_symm hu ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (mem_chart_source ℂ x)
  have hx : (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = u x :=
    congrArg u ((chartAt ℂ x).left_inv (mem_chart_source ℂ x))
  have h1 := deriv_comp (h₂ := p) _ (hx ▸ hp) h
  rw [hx] at h1
  exact (congrArg (_ * ·) h1).trans (mul_left_comm _ _ _)

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {N : Fin a ⊕ Fin b → ℕ} {C C' : ∀ v, StableNodalCurve (Γ.genus v) (N v)}
  {f f' : StableMap g (h + n) d} {i : ∀ v, (C v).carrier → f.curve.carrier}
  {j : Fin e → OnePoint ℂ → f.curve.carrier} {i' : ∀ v, (C' v).carrier → f'.curve.carrier}
  {j' : Fin e → OnePoint ℂ → f'.curve.carrier} {l : ℤ} {t : ℂ}
  {ξ : atlas ℂ f.curve.carrier → ℂ → ℂ}

/-- A frame is defined at the vertices of its kind. -/
theorem endPoint_ne_framePole (s : Bool) : endPoint s ≠ framePole s := by
  cases s <;> simp [endPoint, framePole]

/-- A frame is not defined at the vertices of the other kind. -/
theorem framePole_not (s : Bool) : framePole (!s) = endPoint s := by
  cases s <;> simp [endPoint, framePole]

/-- The end of a cover lies over the point of its kind. -/
theorem map_pow_endPoint {d : ℕ} (hd : d ≠ 0) (s : Bool) :
    (OnePoint.map fun z : ℂ => z ^ d) (endPoint s) = endPoint s := by
  cases s <;> simp [endPoint, hd]

/-- **A section on a cover with given coefficients.** -/
theorem exists_mem_lineSections {κ : Type*} [IsEmpty κ] {node : κ → OnePoint ℂ × OnePoint ℂ} {d : ℕ}
    (hd : d ≠ 0) {l : ℤ} {N : ℕ} (hN : (N : ℤ) = l * d) (w : ℕ → ℂ) :
    ∃ v ∈ lineSections node (OnePoint.map fun z : ℂ => z ^ d) l,
      (∀ z : ℂ, v false z = ∑ r ∈ Finset.range (N + 1), w r * z ^ r) ∧ v true ∞ = w N := by
  refine ⟨∑ r ∈ Finset.range (N + 1), w r • monomialSection r (N - r), Submodule.sum_mem _
    fun r hr => Submodule.smul_mem _ _ (monomialSection_mem hd ?_), fun z => ?_, ?_⟩
  · have := Finset.mem_range.1 hr
    omega
  · simp only [Finset.sum_apply, Pi.smul_apply, monomialSection_coe, smul_eq_mul]
  · have h (r : ℕ) : monomialSection r (N - r) true ∞ = 0 ^ (N - r) := by
      rw [monomialSection_apply _ _ (by simp [framePole]), if_pos rfl, chartInfty_apply,
        sphereInv_infty, chartZero_coe]
    simp only [Finset.sum_apply, Pi.smul_apply, h, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem N (Finset.self_mem_range_succ N) fun r hr hrN => ?_,
      Nat.sub_self, pow_zero, mul_one]
    have := Finset.mem_range.1 hr
    rw [zero_pow (by omega), mul_zero]

/-- The value of a section at the end `∞` of a cover is the last coefficient. -/
theorem apply_infty_eq_coeff {κ : Type*} [IsEmpty κ] {node : κ → OnePoint ℂ × OnePoint ℂ} {d : ℕ}
    (hd : d ≠ 0) {l : ℤ} {N : ℕ} (hN : (N : ℤ) = l * d) {v : Bool → OnePoint ℂ → ℂ}
    (hv : v ∈ lineSections node (OnePoint.map fun z : ℂ => z ^ d) l) {p : Polynomial ℂ}
    (hp : ∀ z : ℂ, v false z = p.eval z) (hc : ∀ r, N < r → p.coeff r = 0) :
    v true ∞ = p.coeff N := by
  obtain ⟨w, hw, h1, h2⟩ := exists_mem_lineSections (node := node) hd hN p.coeff
  rw [← h2, ← sub_eq_zero]
  refine congrFun (congrFun (eq_zero_of_mem_lineSections hd (Submodule.sub_mem _ hv hw)
    fun z _ => ?_) true) ∞
  rw [Pi.sub_apply, Pi.sub_apply, h1, hp, sub_eq_zero]
  exact Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.2 hc)) z

/-- The coefficients of a section agree at the branches of a node. -/
theorem apply_eq_of_mem_nodePairs {g n d : ℕ} {f : StableMap g n d} {σ : Bool → f.curve.carrier → ℂ}
    (hσ : σ ∈ lineSections f.curve.node f.toFun l) {z : Sym2 f.curve.carrier}
    (hz : z ∈ f.curve.nodePairs) {x y : f.curve.carrier} (hx : x ∈ z) (hy : y ∈ z) (b : Bool) :
    σ b x = σ b y := by
  obtain ⟨k, rfl⟩ := hz
  have h := hσ.2.2 b k
  rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl
  exacts [rfl, h, h.symm, rfl]

/-- The **pull back of sections** by an isomorphism of stable maps. -/
def StableMap.IsIso.pullSections {g n d : ℕ} {f f' : StableMap g n d}
    {H : Biholomorph f.curve.carrier f'.curve.carrier} (hH : f.IsIso f' H) (l : ℤ) :
    lineSections f'.curve.node f'.toFun l →ₗ[ℂ] lineSections f.curve.node f.toFun l where
  toFun σ := ⟨fun b y => (σ : Bool → f'.curve.carrier → ℂ) b (H.toEquiv y),
    fun b y => ⟨fun hy => ((σ.2.1 b _).1 ((hH.2.2 y).trans_ne hy)).comp y
      (H.mdifferentiable_toFun y), fun hy => (σ.2.1 b _).2 ((hH.2.2 y).trans hy)⟩,
    fun y z hz hy => σ.2.2.1 _ z hz ((hH.2.2 y).trans hy), fun b k =>
      apply_eq_of_mem_nodePairs σ.2 (hH.1 ▸ ⟨_, ⟨k, rfl⟩, rfl⟩) (Sym2.mem_mk_left _ _)
        (Sym2.mem_mk_right _ _) b⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (Γ m i j) in
/-- The points of an assembled curve **at a vertex**: those of the curve of the vertex, and the ends
of the covers there. -/
def vertexSet (v : Fin a ⊕ Fin b) : Set f.curve.carrier :=
  {y | ¬ IsPoint Γ m v ∧ y ∈ range (i v)} ∪
    {y | ∃ s, slotVertex Γ m (.inl s) = v ∧ j s.1 (endPoint s.2) = y}

namespace IsAssembly

/-- The point over which the end of a cover lies. -/
theorem toFun_endPoint (hA : IsAssembly Γ m C f i j) (s : Fin e × Bool) :
    f.toFun (j s.1 (endPoint s.2)) = endPoint s.2 :=
  ((hA.cover s.1).2.2 _).trans (map_pow_endPoint (Γ.degree_pos s.1).ne' s.2)

/-- **A section is constant on the curves of the vertices.** -/
theorem apply_curve_eq (hA : IsAssembly Γ m C f i j) {σ : Bool → f.curve.carrier → ℂ}
    (hσ : σ ∈ lineSections f.curve.node f.toFun l) {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v)
    (b : Bool) (x y : (C v).carrier) : σ b (i v x) = σ b (i v y) := by
  obtain ⟨h1, h2, h3⟩ := hA.curve v hv
  by_cases hb : endPoint v.isRight = framePole b
  · rw [(hσ.1 b _).2 ((h3 x).trans hb), (hσ.1 b _).2 ((h3 y).trans hb)]
  · exact eq_of_mdifferentiable (C v) (f := σ b ∘ i v)
      (fun x => ((hσ.1 b (i v x)).1 (h3 x ▸ hb)).comp x (h1 x)) (fun k =>
        apply_eq_of_mem_nodePairs hσ ((hA.mem_nodePairs _).2 (.inl ⟨v, hv, _, ⟨k, rfl⟩, rfl⟩))
          (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) b) x y

/-- **A section has one value at a vertex**: on the curve and at the ends of the covers. -/
theorem apply_eq_of_mem_vertexSet (hA : IsAssembly Γ m C f i j) {σ : Bool → f.curve.carrier → ℂ}
    (hσ : σ ∈ lineSections f.curve.node f.toFun l) {v : Fin a ⊕ Fin b} {x y : f.curve.carrier}
    (hx : x ∈ vertexSet Γ m i j v) (hy : y ∈ vertexSet Γ m i j v) (b : Bool) : σ b x = σ b y := by
  by_cases hv : IsPoint Γ m v
  · obtain ⟨s, hs, rfl⟩ := hx.resolve_left fun h => h.1 hv
    obtain ⟨t, ht, rfl⟩ := hy.resolve_left fun h => h.1 hv
    rcases eq_or_ne s t with rfl | h
    · rfl
    · exact apply_eq_of_mem_nodePairs hσ
        ((hA.mem_nodePairs _).2 (.inr (.inr ⟨s, t, h, hs.trans ht.symm, hs ▸ hv, rfl⟩)))
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) b
  · have key {x} (hx : x ∈ vertexSet Γ m i j v) (y) : σ b x = σ b (i v y) := by
      rcases hx with ⟨-, x, rfl⟩ | ⟨s, rfl, rfl⟩
      · exact hA.apply_curve_eq hσ hv b x y
      · obtain ⟨z, hz, hs⟩ := exists_getElem?_slots (Γ := Γ) (m := m) (.inl s)
        rw [hA.length_slots _ hv] at hz
        rw [hA.apply_curve_eq hσ hv b y ((C _).mark ⟨z, hz⟩)]
        exact apply_eq_of_mem_nodePairs hσ ((hA.mem_nodePairs _).2 (.inr (.inl
          ⟨_, ⟨z, hz⟩, s, hv, hs, rfl⟩))) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) b
    obtain ⟨z⟩ := (C v).connected.toNonempty
    rw [key hx z.out, key hy z.out]

/-- There is a point at every vertex. -/
theorem nonempty_vertexSet (hA : IsAssembly Γ m C f i j) (v : Fin a ⊕ Fin b) :
    (vertexSet Γ m i j v).Nonempty := by
  by_cases hv : IsPoint Γ m v
  · obtain ⟨s, hs⟩ := hA.exists_slotVertex_eq hv
    exact ⟨_, .inr ⟨s, hs, rfl⟩⟩
  · obtain ⟨z⟩ := (C v).connected.toNonempty
    exact ⟨_, .inl ⟨hv, z.out, rfl⟩⟩

/-- The **value of a section at a vertex**, in the frame that is defined there. -/
def sectionValue (hA : IsAssembly Γ m C f i j) (l : ℤ) (v : Fin a ⊕ Fin b) :
    lineSections f.curve.node f.toFun l →ₗ[ℂ] ℂ where
  toFun σ := (σ : Bool → f.curve.carrier → ℂ) v.isRight (hA.nonempty_vertexSet v).some
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value at a vertex may be taken at any of its points. -/
theorem sectionValue_eq (hA : IsAssembly Γ m C f i j) (σ : lineSections f.curve.node f.toFun l)
    {v : Fin a ⊕ Fin b} {y : f.curve.carrier} (hy : y ∈ vertexSet Γ m i j v) :
    hA.sectionValue l v σ = (σ : Bool → f.curve.carrier → ℂ) v.isRight y :=
  hA.apply_eq_of_mem_vertexSet σ.2 (hA.nonempty_vertexSet v).some_mem hy _

/-- The restriction of a section to a cover is a section there. -/
theorem comp_cover_mem (hA : IsAssembly Γ m C f i j) {σ : Bool → f.curve.carrier → ℂ}
    (hσ : σ ∈ lineSections f.curve.node f.toFun l) (k : Fin e) :
    (fun b z => σ b (j k z)) ∈
      lineSections Empty.elim (OnePoint.map fun z : ℂ => z ^ (Γ.degree k : ℕ)) l := by
  obtain ⟨h1, -, h3⟩ := hA.cover k
  exact ⟨fun b z => ⟨fun hz => ((hσ.1 b (j k z)).1 ((h3 z).trans_ne hz)).comp z (h1 z),
    fun hz => (hσ.1 b (j k z)).2 ((h3 z).trans hz)⟩,
    fun z c hc hz => hσ.2.1 (j k z) c hc ((h3 z).trans hz), fun _ => isEmptyElim⟩

/-- The **polynomial of a section on a cover**, in the frame that is defined off `∞`. -/
def sectionPolynomial (hA : IsAssembly Γ m C f i j) (l : ℤ) (k : Fin e) :
    lineSections f.curve.node f.toFun l →ₗ[ℂ] Polynomial ℂ where
  toFun σ := (exists_polynomial_of_mem_lineSections (hA.comp_cover_mem σ.2 k)).choose
  map_add' σ τ := Polynomial.funext fun z => by
    have h (σ : lineSections f.curve.node f.toFun l) :=
      (exists_polynomial_of_mem_lineSections (hA.comp_cover_mem σ.2 k)).choose_spec.1 z
    rw [Polynomial.eval_add, ← h, ← h, ← h]
    rfl
  map_smul' c σ := Polynomial.funext fun z => by
    have h (σ : lineSections f.curve.node f.toFun l) :=
      (exists_polynomial_of_mem_lineSections (hA.comp_cover_mem σ.2 k)).choose_spec.1 z
    rw [Polynomial.eval_smul, ← h, ← h]
    rfl

/-- The values of the polynomial of a section are the values of the section. -/
theorem eval_sectionPolynomial (hA : IsAssembly Γ m C f i j)
    (σ : lineSections f.curve.node f.toFun l) (k : Fin e) (z : ℂ) :
    (hA.sectionPolynomial l k σ).eval z = (σ : Bool → f.curve.carrier → ℂ) false (j k z) :=
  ((exists_polynomial_of_mem_lineSections (hA.comp_cover_mem σ.2 k)).choose_spec.1 z).symm

/-- The degree of the polynomial of a section on a cover of degree `d` is at most `l d`. -/
theorem coeff_sectionPolynomial_eq_zero (hA : IsAssembly Γ m C f i j)
    (σ : lineSections f.curve.node f.toFun l) (k : Fin e) {r : ℕ} (hr : l * (Γ.degree k : ℕ) < r) :
    (hA.sectionPolynomial l k σ).coeff r = 0 :=
  (exists_polynomial_of_mem_lineSections (hA.comp_cover_mem σ.2 k)).choose_spec.2 r hr

/-- **Sections with given values and given restrictions to the covers** exist if these agree at the
ends of the covers. -/
theorem exists_section (hA : IsAssembly Γ m C f i j) (c : Fin a ⊕ Fin b → ℂ)
    (w : Fin e → Bool → OnePoint ℂ → ℂ)
    (hw : ∀ k, w k ∈ lineSections Empty.elim (OnePoint.map fun z : ℂ => z ^ (Γ.degree k : ℕ)) l)
    (hc : ∀ s : Fin e × Bool, w s.1 s.2 (endPoint s.2) = c (slotVertex Γ m (.inl s))) :
    ∃ σ : lineSections f.curve.node f.toFun l, (∀ v, hA.sectionValue l v σ = c v) ∧
      ∀ k b z, (σ : Bool → f.curve.carrier → ℂ) b (j k z) = w k b z := by
  set E := Equiv.ofBijective _ hA.bijective
  have hEi (v : {v // ¬ IsPoint Γ m v}) (x : (C v).carrier) : E (.inl ⟨v, x⟩) = i v x := rfl
  have hEj (k : Fin e) (z : OnePoint ℂ) : E (.inr ⟨k, z⟩) = j k z := rfl
  obtain ⟨σ, hi, hj⟩ : ∃ σ : Bool → f.curve.carrier → ℂ,
      (∀ v, ¬ IsPoint Γ m v → ∀ b x, σ b (i v x) = if v.isRight = b then c v else 0) ∧
        ∀ k b z, σ b (j k z) = w k b z := by
    refine ⟨fun b y => Sum.elim (fun p => if p.1.1.isRight = b then c p.1 else 0)
      (fun p => w p.1 b p.2) (E.symm y), fun v hv b x => ?_, fun k b z => ?_⟩
    · simp only [← hEi ⟨v, hv⟩, Equiv.symm_apply_apply, Sum.elim_inl]
    · simp only [← hEj, Equiv.symm_apply_apply, Sum.elim_inr]
  have hcov (y : f.curve.carrier) :
      (∃ v, ¬ IsPoint Γ m v ∧ ∃ x, i v x = y) ∨ ∃ k z, j k z = y := by
    obtain ⟨⟨v, x⟩ | ⟨k, z⟩, rfl⟩ := E.surjective y
    exacts [.inl ⟨v, v.2, x, (hEi v x).symm⟩, .inr ⟨k, z, (hEj k z).symm⟩]
  have hend (s : Fin e × Bool) (b : Bool) : σ b (j s.1 (endPoint s.2)) =
      if s.2 = b then c (slotVertex Γ m (.inl s)) else 0 := by
    rw [hj]
    split_ifs with h
    · rw [← h, hc]
    · exact ((hw s.1).1 b _).2 ((map_pow_endPoint (Γ.degree_pos s.1).ne' _).trans (by
        rw [← framePole_not]
        exact congrArg framePole (Bool.not_eq.2 h)))
  have hσ : σ ∈ lineSections f.curve.node f.toFun l := by
    refine ⟨fun b y => ?_, fun y z hz hy => ?_, fun b k => ?_⟩
    · obtain ⟨v, hv, x, rfl⟩ | ⟨k, z, rfl⟩ := hcov y
      · obtain ⟨h1, h2, h3⟩ := hA.curve v hv
        refine ⟨fun _ => mdifferentiableAt_of_comp h1 h2 ?_, fun h => ?_⟩
        · exact mdifferentiableAt_const.congr_of_eventuallyEq
            (Eventually.of_forall fun x => hi v hv b x)
        · rw [hi v hv, if_neg]
          rintro rfl
          exact endPoint_ne_framePole _ ((h3 x).symm.trans h)
      · obtain ⟨h1, h2, h3⟩ := hA.cover k
        refine ⟨fun h => mdifferentiableAt_of_comp h1 h2 ?_, fun h => ?_⟩
        · exact (((hw k).1 b z).1 ((h3 z).symm.trans_ne h)).congr_of_eventuallyEq
            (Eventually.of_forall fun z => hj k b z)
        · rw [hj]
          exact ((hw k).1 b z).2 ((h3 z).symm.trans h)
    · obtain ⟨v, hv, x, rfl⟩ | ⟨k, x, rfl⟩ := hcov y
      · have h := ((hA.curve v hv).2.2 x).symm.trans hy
        cases hb : v.isRight <;>
          simp only [hb, endPoint, if_true, if_false, Bool.false_eq_true] at h
        · exact absurd (OnePoint.coe_injective h).symm hz
        · exact absurd h (OnePoint.infty_ne_coe z)
      · rw [hj, hj]
        exact (hw k).2.1 x z hz (((hA.cover k).2.2 x).symm.trans hy)
    · have key (z) (hz : z ∈ f.curve.nodePairs) : ∃ c, ∀ x ∈ z, σ b x = c := by
        rcases (hA.mem_nodePairs z).1 hz with ⟨v, hv, z, -, rfl⟩ | ⟨v, x, s, hv, hs, rfl⟩ |
          ⟨s, t, -, hst, hv, rfl⟩
        · refine ⟨if v.isRight = b then c v else 0, fun x hx => ?_⟩
          obtain ⟨x, -, rfl⟩ := Sym2.mem_map.1 hx
          exact hi v hv b x
        · refine ⟨if v.isRight = b then c v else 0, fun x hx => ?_⟩
          rcases Sym2.mem_iff.1 hx with rfl | rfl
          · exact hi v hv b _
          · obtain rfl := slotVertex_of_getElem? hs
            rw [hend, isRight_slotVertex]
        · refine ⟨if s.2 = b then c (slotVertex Γ m (.inl s)) else 0, fun x hx => ?_⟩
          rcases Sym2.mem_iff.1 hx with rfl | rfl
          · exact hend s b
          · rw [hend, hst, ← isRight_slotVertex (Γ := Γ) (m := m) s, hst, isRight_slotVertex]
      obtain ⟨c, hc⟩ := key _ ⟨k, rfl⟩
      rw [hc _ (Sym2.mem_mk_left _ _), hc _ (Sym2.mem_mk_right _ _)]
  refine ⟨⟨σ, hσ⟩, fun v => ?_, hj⟩
  obtain ⟨y, hy⟩ := hA.nonempty_vertexSet v
  rw [hA.sectionValue_eq ⟨σ, hσ⟩ hy]
  rcases hy with ⟨hv, x, rfl⟩ | ⟨s, rfl, rfl⟩
  · exact (hi v hv _ x).trans (if_pos rfl)
  · exact (hend s _).trans (if_pos (isRight_slotVertex s).symm)

/-- The first coefficient on a cover is the value at its end over `0`. -/
theorem coeff_zero_sectionPolynomial (hA : IsAssembly Γ m C f i j)
    (σ : lineSections f.curve.node f.toFun l) (k : Fin e) :
    (hA.sectionPolynomial l k σ).coeff 0 = hA.sectionValue l (.inl (Γ.ends k).1) σ := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_sectionPolynomial]
  exact (hA.sectionValue_eq σ (.inr ⟨(k, false), rfl, rfl⟩)).symm

/-- The last coefficient on a cover is the value at its end over `∞`. -/
theorem coeff_last_sectionPolynomial (hA : IsAssembly Γ m C f i j)
    (σ : lineSections f.curve.node f.toFun l) (k : Fin e) {r : ℕ}
    (hr : (r : ℤ) = l * (Γ.degree k : ℕ)) :
    (hA.sectionPolynomial l k σ).coeff r = hA.sectionValue l (.inr (Γ.ends k).2) σ := by
  rw [← apply_infty_eq_coeff (Γ.degree_pos k).ne' hr (hA.comp_cover_mem σ.2 k)
    (fun z => (hA.eval_sectionPolynomial σ k z).symm)
    fun q hq => hA.coeff_sectionPolynomial_eq_zero σ k (by omega)]
  exact (hA.sectionValue_eq σ (.inr ⟨(k, true), rfl, rfl⟩)).symm

/-- A section is zero on a cover if its polynomial is. -/
theorem apply_cover_eq_zero (hA : IsAssembly Γ m C f i j) {σ : lineSections f.curve.node f.toFun l}
    {k : Fin e} (h : hA.sectionPolynomial l k σ = 0) (b : Bool) (z : OnePoint ℂ) :
    (σ : Bool → f.curve.carrier → ℂ) b (j k z) = 0 :=
  congrFun (congrFun (eq_zero_of_mem_lineSections (Γ.degree_pos k).ne' (hA.comp_cover_mem σ.2 k)
    fun z _ => by rw [← hA.eval_sectionPolynomial, h, Polynomial.eval_zero]) b) z

/-- A section is zero if its values at the vertices and its polynomials on the covers are. -/
theorem eq_zero_of_section (hA : IsAssembly Γ m C f i j) {σ : lineSections f.curve.node f.toFun l}
    (h : ∀ v, hA.sectionValue l v σ = 0) (h' : ∀ k, hA.sectionPolynomial l k σ = 0) : σ = 0 := by
  refine Subtype.ext (funext₂ fun b y => ?_)
  obtain ⟨⟨v, x⟩ | ⟨k, z⟩, rfl⟩ := hA.bijective.2 y
  · change (σ : Bool → f.curve.carrier → ℂ) b (i v x) = 0
    rcases eq_or_ne v.1.isRight b with rfl | hb
    · rw [← hA.sectionValue_eq σ (.inl ⟨v.2, x, rfl⟩), h]
    · refine (σ.2.1 b _).2 (((hA.curve v v.2).2.2 x).trans ?_)
      rw [← framePole_not, Bool.not_eq.2 hb]
  · exact hA.apply_cover_eq_zero (h' k) b z

/-- **There are no sections of a line bundle of negative degree**, if there is a cover. -/
theorem lineSections_eq_bot (hA : IsAssembly Γ m C f i j) (hl : l < 0) (k : Fin e) :
    lineSections f.curve.node f.toFun l = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun σ hσ => ?_
  have h (k : Fin e) : hA.sectionPolynomial l k ⟨σ, hσ⟩ = 0 := Polynomial.ext fun r =>
    hA.coeff_sectionPolynomial_eq_zero _ k
      ((mul_neg_of_neg_of_pos hl (Int.natCast_pos.2 (Γ.degree_pos k))).trans_le r.cast_nonneg)
  refine congrArg Subtype.val (hA.eq_zero_of_section (σ := ⟨σ, hσ⟩) (fun v => ?_) h)
  obtain ⟨s, rfl⟩ := FixedMaps.exists_slotVertex_eq (Γ := Γ) (m := m) k v
  rw [hA.sectionValue_eq _ (.inr ⟨s, rfl, rfl⟩), hA.apply_cover_eq_zero (h s.1)]

/-- The **coordinates of a section**: its values at the vertices, and its coefficients of `z ^ r`,
where `0 < r < l d`, on a cover of degree `d`. -/
def sectionCoordinates (hA : IsAssembly Γ m C f i j) (l : ℤ) :
    lineSections f.curve.node f.toFun l →ₗ[ℂ]
      (Fin a ⊕ Fin b → ℂ) × ∀ k, Finset.Ioo (0 : ℤ) (l * (Γ.degree k : ℕ)) → ℂ :=
  (LinearMap.pi fun v => hA.sectionValue l v).prod (LinearMap.pi fun k => LinearMap.pi fun r =>
    Polynomial.lcoeff ℂ (r : ℤ).toNat ∘ₗ hA.sectionPolynomial l k)

/-- **The coordinates determine a section and are arbitrary**, if the line bundle has a positive
degree or the map is constant. -/
theorem bijective_sectionCoordinates (hA : IsAssembly Γ m C f i j) (hl : e = 0 ∨ 0 < l) :
    Bijective (hA.sectionCoordinates l) := by
  have hl' (k : Fin e) : 0 < l := hl.resolve_left fun h => (h ▸ k).elim0
  have hN (k : Fin e) : ((l * (Γ.degree k : ℕ)).toNat : ℤ) = l * (Γ.degree k : ℕ) :=
    Int.toNat_of_nonneg (mul_nonneg (hl' k).le (Int.natCast_nonneg _))
  have hpos (k : Fin e) : 0 < l * (Γ.degree k : ℕ) :=
    mul_pos (hl' k) (Int.natCast_pos.2 (Γ.degree_pos k))
  refine ⟨(injective_iff_map_eq_zero _).2 fun σ hσ => ?_, fun ⟨c, q⟩ => ?_⟩
  · have h (v) : hA.sectionValue l v σ = 0 := congrFun (congrArg Prod.fst hσ) v
    refine hA.eq_zero_of_section h fun k => Polynomial.ext fun r => ?_
    rw [Polynomial.coeff_zero]
    rcases lt_trichotomy (r : ℤ) (l * (Γ.degree k : ℕ)) with hr | hr | hr
    · rcases r.eq_zero_or_pos with rfl | hr0
      · rw [coeff_zero_sectionPolynomial, h]
      · exact congrFun (congrFun (congrArg Prod.snd hσ) k)
          ⟨r, Finset.mem_Ioo.2 ⟨Int.natCast_pos.2 hr0, hr⟩⟩
    · rw [hA.coeff_last_sectionPolynomial σ k hr, h]
    · exact hA.coeff_sectionPolynomial_eq_zero σ k hr
  · set u : Fin e → ℕ → ℂ := fun k r => if r = 0 then c (.inl (Γ.ends k).1) else
      if h : (r : ℤ) ∈ Finset.Ioo (0 : ℤ) (l * (Γ.degree k : ℕ)) then q k ⟨r, h⟩ else
        c (.inr (Γ.ends k).2)
    choose w hw hw0 hw1 using fun k => exists_mem_lineSections (node := Empty.elim)
      (Γ.degree_pos k).ne' (hN k) (u k)
    have hlast (k : Fin e) : u k (l * (Γ.degree k : ℕ)).toNat = c (.inr (Γ.ends k).2) := by
      have := hpos k
      rw [← hN k] at this
      simp only [u]
      rw [if_neg (by omega), dif_neg]
      rw [hN, Finset.mem_Ioo]
      exact fun h => lt_irrefl _ h.2
    obtain ⟨σ, hc, hσ⟩ := hA.exists_section c w hw fun ⟨k, s⟩ => by
      cases s
      · refine (hw0 k 0).trans ?_
        rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (Nat.succ_pos _)) fun r _ hr => by
          rw [zero_pow hr, mul_zero], pow_zero, mul_one]
        rfl
      · exact (hw1 k).trans (hlast k)
    have hp (k : Fin e) : hA.sectionPolynomial l k σ =
        ∑ r ∈ Finset.range ((l * (Γ.degree k : ℕ)).toNat + 1), Polynomial.monomial r (u k r) :=
      Polynomial.funext fun z => by
        rw [eval_sectionPolynomial, hσ, hw0, Polynomial.eval_finsetSum]
        simp only [Polynomial.eval_monomial]
    refine ⟨σ, Prod.ext (funext hc) (funext₂ fun k r => ?_)⟩
    have hr := Finset.mem_Ioo.1 r.2
    change (hA.sectionPolynomial l k σ).coeff (r : ℤ).toNat = q k r
    rw [hp, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem (r : ℤ).toNat
      (Finset.mem_range.2 (by omega)) fun r' _ hr' => Polynomial.coeff_monomial_of_ne _ hr'.symm,
      Polynomial.coeff_monomial_same]
    simp only [u]
    have h0 : ((r : ℤ).toNat : ℤ) = r := Int.toNat_of_nonneg hr.1.le
    rw [if_neg (by omega), dif_pos (h0.symm ▸ r.2)]
    exact congrArg (q k) (Subtype.ext h0)

/-- **The torus turns a cover of degree `d` with the weight `t / d`.** -/
theorem fieldDerivative_cover (hA : IsAssembly Γ m C f i j)
    (hξ : IsTorusField f.curve.node f.toFun t ξ) {k : Fin e} {s : f.curve.carrier → ℂ}
    {p : Polynomial ℂ} (hs : ∀ z : ℂ, s (j k z) = p.eval z) {z : ℂ} (hz : z ≠ 0) :
    fieldDerivative ξ s (j k z) = t / (Γ.degree k : ℕ) * z * p.derivative.eval z := by
  obtain ⟨h1, h2, h3⟩ := hA.cover k
  set u : f.curve.carrier → ℂ := chartZero ∘ invFun (j k) with hu
  have hinv (x : OnePoint ℂ) : invFun (j k) (j k x) = x := leftInverse_invFun h2.injective x
  have huz (x : ℂ) : u (j k x) = x := by rw [hu, comp_apply, hinv, chartZero_coe]
  have hud : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u (j k z) :=
    (mdifferentiableAt_atlas chartZero_mem_atlas (by
      rw [hinv, chartZero_source]
      exact ⟨z, rfl⟩)).comp (j k z) ((mdifferentiableOn_invFun h1 h2).mdifferentiableAt
        (h2.isOpen_range.mem_nhds ⟨_, rfl⟩))
  have hnear : ∀ᶠ y in 𝓝 (j k z), ∃ x : ℂ, j k x = y := by
    have h := h2.isOpenMap _ OnePoint.isOpen_range_coe
    filter_upwards [h.mem_nhds ⟨_, ⟨z, rfl⟩, rfl⟩] with y hy
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hy
    exact ⟨x, rfl⟩
  have key {s : f.curve.carrier → ℂ} {p : Polynomial ℂ} (hs : ∀ z : ℂ, s (j k z) = p.eval z) :
      fieldDerivative ξ s (j k z) = p.derivative.eval z * fieldDerivative ξ u (j k z) := by
    rw [fieldDerivative_congr ξ (s' := (fun z => p.eval z) ∘ u) (hnear.mono fun y ⟨x, hx⟩ => by
      rw [← hx, hs, comp_apply, huz]), fieldDerivative_comp ξ hud p.differentiableAt, huz,
      Polynomial.deriv]
  have hd : ((Γ.degree k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Γ.degree_pos k).ne'
  have h := (hξ.fieldDerivative_eq _ _ (h3 z)).symm.trans
    (key (p := Polynomial.X ^ (Γ.degree k : ℕ)) fun x => by
      rw [comp_apply, h3, OnePoint.map_some, chartZero_coe, Polynomial.eval_pow, Polynomial.eval_X])
  rw [key hs, mul_comm]
  congr 1
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Γ.degree_pos k).ne'
  rw [Polynomial.derivative_X_pow, hr] at h
  simp only [Nat.succ_sub_one, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, pow_succ] at h
  rw [hr] at hd ⊢
  refine mul_left_cancel₀ (mul_ne_zero hd (pow_ne_zero r hz)) ?_
  rw [← h]
  field_simp

/-- **The weights of the torus on the coefficients on a cover.** -/
theorem coeff_sectionPolynomial_sectionAction (hA : IsAssembly Γ m C f i j)
    (hξ : IsTorusField f.curve.node f.toFun t ξ) (w : ℂ) (σ : lineSections f.curve.node f.toFun l)
    (k : Fin e) (r : ℕ) :
    (hA.sectionPolynomial l k (sectionAction f.mdifferentiable hξ w l σ)).coeff r =
      (w - r * (t / (Γ.degree k : ℕ))) * (hA.sectionPolynomial l k σ).coeff r := by
  have h : hA.sectionPolynomial l k (sectionAction f.mdifferentiable hξ w l σ) =
      Polynomial.C w * hA.sectionPolynomial l k σ - Polynomial.C (t / (Γ.degree k : ℕ)) *
        (Polynomial.X * (hA.sectionPolynomial l k σ).derivative) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((finite_singleton (0 : ℂ)).infinite_compl.mono
      fun z hz => ?_)
    rw [mem_ofPred_eq, hA.eval_sectionPolynomial, sectionAction_apply,
      hA.fieldDerivative_cover hξ (fun z => (hA.eval_sectionPolynomial σ k z).symm) hz,
      ← hA.eval_sectionPolynomial]
    · simp [frameWeight, mul_assoc]
    · rw [(hA.cover k).2.2]
      exact OnePoint.coe_ne_infty _
  rw [h, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  cases r with
  | zero => simp
  | succ r =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

/-- **The weight of the torus on the value at a vertex.** -/
theorem sectionValue_sectionAction (hA : IsAssembly Γ m C f i j)
    (hξ : IsTorusField f.curve.node f.toFun t ξ) (w : ℂ) (σ : lineSections f.curve.node f.toFun l)
    (v : Fin a ⊕ Fin b) :
    hA.sectionValue l v (sectionAction f.mdifferentiable hξ w l σ) =
      frameWeight t w l v.isRight * hA.sectionValue l v σ := by
  by_cases hv : IsPoint Γ m v
  · obtain ⟨⟨k, s⟩, rfl⟩ := hA.exists_slotVertex_eq hv
    rcases lt_or_ge l 0 with hl | hl
    · obtain rfl : σ = 0 := Subtype.ext ((Submodule.eq_bot_iff _).1
        (hA.lineSections_eq_bot hl k) σ σ.2)
      rw [map_zero, map_zero, mul_zero]
    cases s
    · have h := hA.coeff_sectionPolynomial_sectionAction hξ w σ k 0
      rw [coeff_zero_sectionPolynomial, coeff_zero_sectionPolynomial, Nat.cast_zero, zero_mul,
        sub_zero] at h
      exact h
    · have hN : ((l * (Γ.degree k : ℕ)).toNat : ℤ) = l * (Γ.degree k : ℕ) :=
        Int.toNat_of_nonneg (mul_nonneg hl (Int.natCast_nonneg _))
      have h := hA.coeff_sectionPolynomial_sectionAction hξ w σ k (l * (Γ.degree k : ℕ)).toNat
      rw [hA.coeff_last_sectionPolynomial _ k hN, hA.coeff_last_sectionPolynomial _ k hN,
        ← Int.cast_natCast (R := ℂ) (l * (Γ.degree k : ℕ)).toNat, hN] at h
      refine h.trans (congrArg (· * _) ?_)
      have hd : ((Γ.degree k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Γ.degree_pos k).ne'
      push_cast
      rw [frameWeight, if_pos (isRight_slotVertex (k, true))]
      field_simp
  · obtain ⟨h1, h2, h3⟩ := hA.curve v hv
    obtain ⟨z⟩ := (C v).connected.toNonempty
    have hy : i v z.out ∈ vertexSet Γ m i j v := .inl ⟨hv, z.out, rfl⟩
    have hs : (σ : Bool → f.curve.carrier → ℂ) v.isRight =ᶠ[𝓝 (i v z.out)]
        (fun _ => (σ : Bool → f.curve.carrier → ℂ) v.isRight (i v z.out)) := by
      filter_upwards [h2.isOpen_range.mem_nhds ⟨_, rfl⟩] with y ⟨x, hx⟩
      rw [← hx, hA.apply_curve_eq σ.2 hv]
    rw [hA.sectionValue_eq _ hy, hA.sectionValue_eq _ hy, sectionAction_apply _ _ _ _ _
      (h3 _ ▸ endPoint_ne_framePole _), fieldDerivative_congr ξ hs, fieldDerivative]
    simp [comp_def]


/-- **The torus multiplies the coordinates of a section by weights**: the value at a vertex by that
of the fibre of the line bundle, and the coefficient of `z ^ r` on a cover of degree `d` by
`w - r t / d`. -/
theorem sectionCoordinates_sectionAction (hA : IsAssembly Γ m C f i j)
    (hξ : IsTorusField f.curve.node f.toFun t ξ) (w : ℂ) (σ : lineSections f.curve.node f.toFun l) :
    (∀ v, (hA.sectionCoordinates l (sectionAction f.mdifferentiable hξ w l σ)).1 v =
      frameWeight t w l v.isRight * (hA.sectionCoordinates l σ).1 v) ∧
    ∀ k r, (hA.sectionCoordinates l (sectionAction f.mdifferentiable hξ w l σ)).2 k r =
      (w - (r : ℤ) * (t / (Γ.degree k : ℕ))) * (hA.sectionCoordinates l σ).2 k r := by
  refine ⟨hA.sectionValue_sectionAction hξ w σ, fun k r => ?_⟩
  refine (hA.coeff_sectionPolynomial_sectionAction hξ w σ k _).trans ?_
  rw [← Int.cast_natCast (R := ℂ) (r : ℤ).toNat, Int.toNat_of_nonneg (Finset.mem_Ioo.1 r.2).1.le]
  rfl

/-- **The coordinates under an isomorphism** that turns the covers by `ζ`: the values at the
vertices stay, and the coefficient of `z ^ r` is multiplied by `ζ ^ r`. -/
theorem sectionCoordinates_pullSections (hA : IsAssembly Γ m C f i j)
    (hA' : IsAssembly Γ m C' f' i' j') {H : Biholomorph f.curve.carrier f'.curve.carrier}
    (hH : f.IsIso f' H) (hi : ∀ v, ¬ IsPoint Γ m v → ∀ x, H.toEquiv (i v x) ∈ range (i' v))
    {ζ : Fin e → ℂ} (hj : ∀ k z, H.toEquiv (j k z) = j' k (OnePoint.map (ζ k * ·) z))
    (σ : lineSections f'.curve.node f'.toFun l) :
    (∀ v, (hA.sectionCoordinates l (hH.pullSections l σ)).1 v = (hA'.sectionCoordinates l σ).1 v) ∧
    ∀ k r, (hA.sectionCoordinates l (hH.pullSections l σ)).2 k r =
      ζ k ^ (r : ℤ) * (hA'.sectionCoordinates l σ).2 k r := by
  refine ⟨fun v => ?_, fun k r => ?_⟩
  · obtain ⟨y, hy⟩ := hA.nonempty_vertexSet v
    refine (hA.sectionValue_eq (hH.pullSections l σ) hy).trans
      (hA'.sectionValue_eq σ (v := v) (y := H.toEquiv y) ?_).symm
    rcases hy with ⟨hv, x, rfl⟩ | ⟨⟨k, s⟩, hs, rfl⟩
    · exact .inl ⟨hv, hi v hv x⟩
    · refine .inr ⟨(k, s), hs, ?_⟩
      rw [hj]
      cases s <;> simp [endPoint]
  · have h : hA.sectionPolynomial l k (hH.pullSections l σ) =
        (hA'.sectionPolynomial l k σ).comp (Polynomial.C (ζ k) * Polynomial.X) :=
      Polynomial.funext fun z => by
        rw [hA.eval_sectionPolynomial, Polynomial.eval_comp, hA'.eval_sectionPolynomial]
        refine (congrArg ((σ : Bool → f'.curve.carrier → ℂ) false) (hj k z)).trans ?_
        simp
    refine (congrArg (fun p => Polynomial.coeff p (r : ℤ).toNat) h).trans ?_
    rw [Polynomial.comp_C_mul_X_coeff, mul_comm, ← zpow_natCast,
      Int.toNat_of_nonneg (Finset.mem_Ioo.1 r.2).1.le]
    rfl

end IsAssembly

end GromovWitten.FixedMaps
