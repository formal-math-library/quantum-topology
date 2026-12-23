/-
The star of a Kähler form is the Hodge star of its metric.
-/
import Canon.Lemmas.Links2.Proofs.HodgeTheory.Form
import Canon.Lemmas.Manifold.HodgeStarOrthonormal
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.KahlerField
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.KahlerStarAt
import Canon.Models.ConeMetric
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The star of a Kähler form

`HodgeRiemann.Form.star w` is an operator on the forms at a point of `ℂ^d` that depends on a
positive form `w` of degree two fixed by multiplication by `i`.  For a Kähler form `w` on `ℂ^d` it
is the Hodge star of the Riemannian metric `w (u, i v)` and of the orientation by the coordinates
`x₁, y₁, x₂, y₂, …`, multiplied in each degree `k` by the sign `(-1) ^ (k (k + 1) / 2)`.

Both are computed in a complex frame in which `w` is the standard form.  Its vectors are an
orthonormal basis, so the Hodge star exchanges an increasing tuple of them with the complementary
one up to the sign of this arrangement of the coordinates.

## Main definitions

* `Published2.Links.HodgeTheory.kahlerMetric`: the metric of a Kähler form.
* `Published2.Links.HodgeTheory.complexOrientation`: the orientation.

## Main results

* `Published2.Links.HodgeTheory.formsEquiv_star`: the two stars agree up to the sign.
-/

open HodgeRiemann Module Finset
open scoped Manifold ContDiff Bundle

noncomputable section

namespace Published2.Links.HodgeTheory

variable {d : ℕ}

/-! ### The sign of a set of coordinates against its complement -/

/-- The value of a form on a list of vectors. -/
def onList (f : Form d) (L : List (Fin d → ℂ)) : ℝ :=
  formsEquiv d f L.length L.get

theorem formsEquiv_cast (f : Form d) {m n : ℕ} (h : m = n) (v : Fin n → Fin d → ℂ) :
    formsEquiv d f m (v ∘ Fin.cast h) = formsEquiv d f n v := by
  subst h
  rfl

/-- The first vector of a list is taken by the first factor of a product. -/
theorem onList_coordForm_mul (a : Coord d) (f : Form d) {L : List (Fin d → ℂ)}
    (h : ∀ v ∈ L, Form.coordFun a v = 0) :
    onList (Form.coordForm a * f) (Form.coordVec a :: L) = onList f L := by
  refine (formsEquiv_coordForm_mul a f (Form.coordVec a :: L).get).trans ?_
  rw [Fin.sum_univ_succ, sum_eq_zero fun i _ => ?_, add_zero]
  · simp [Form.coordFun_coordVec, onList]
    rfl
  · have h0 : Form.coordFun a L[(i : ℕ)] = 0 := h _ (L.getElem_mem i.isLt)
    simp [h0]

theorem onList_prod_mul (f : Form d) {L : List (Fin d → ℂ)} : ∀ {S : List (Coord d)}, S.Nodup →
    (∀ a ∈ S, ∀ v ∈ L, Form.coordFun a v = 0) →
      onList ((S.map Form.coordForm).prod * f) (S.map Form.coordVec ++ L) = onList f L
  | [], _, _ => by simp
  | a :: S, hS, h => by
    rw [List.map_cons, List.prod_cons, mul_assoc, List.map_cons, List.cons_append,
      onList_coordForm_mul,
      onList_prod_mul f hS.of_cons fun b hb => h b (List.mem_cons_of_mem a hb)]
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hv
      rw [Form.coordFun_coordVec, if_neg]
      rintro rfl
      exact (List.nodup_cons.1 hS).1 hb
    · exact h a List.mem_cons_self v hv

/-- A monomial is the product of the coordinates of its set in increasing order. -/
theorem monomial_eq_prod (S : Finset (Coord d)) :
    Form.monomial S = (S.sort.map Form.coordForm).prod := by
  rw [← Form.exteriorEquiv_basis, Form.basis_eq_prod]
  refine (map_list_prod (Form.exteriorAlgEquiv d) _).trans ?_
  rw [List.map_map]
  exact congrArg List.prod (List.map_congr_left fun a _ => by
    rw [Form.coordForm_eq, Function.comp_apply, Pi.basisFun_apply])

theorem onList_ofFn (f : Form d) {n : ℕ} (v : Fin n → Fin d → ℂ) :
    onList f (List.ofFn v) = formsEquiv d f n v := by
  have h : (List.ofFn v).get = v ∘ Fin.cast List.length_ofFn := funext fun i => List.get_ofFn v i
  rw [onList, h, formsEquiv_cast]

theorem ofFn_orderEmbOfFin (S : Finset (Coord d)) {k : ℕ} (h : #(S) = k) :
    List.ofFn (S.orderEmbOfFin h) = S.sort := by
  refine List.ext_getElem (by simp [h]) fun i h₁ h₂ => ?_
  rw [List.getElem_ofFn, orderEmbOfFin_apply]
  rfl

/-- The value of a form on the coordinates of a set in increasing order is its coefficient. -/
theorem onList_sort (f : Form d) (S : Finset (Coord d)) :
    onList f (S.sort.map Form.coordVec) = f S := by
  rw [← ofFn_orderEmbOfFin S rfl, List.map_ofFn, onList_ofFn]
  exact formsEquiv_coordVec f ⟨S, rfl⟩

/-- The value of the volume form on the coordinates of a set in increasing order, followed by those
of its complement. -/
theorem formsEquiv_univ_append (S : Finset (Coord d)) {k l : ℕ} (hS : #(S) = k) (hT : #(Sᶜ) = l) :
    formsEquiv d (Form.monomial univ) (k + l)
        (Form.coordVec ∘ Fin.append (S.orderEmbOfFin hS) (Sᶜ.orderEmbOfFin hT)) =
      ((∏ a ∈ S, Coord.placeSign a Sᶜ : ℤ) : ℝ) := by
  set c : ℤ := ∏ a ∈ S, Coord.placeSign a Sᶜ
  have hc : (c : ℝ) * c = 1 := by
    rw [← Int.cast_mul, ← prod_mul_distrib, prod_congr rfl fun a _ => Coord.placeSign_mul_self a Sᶜ,
      prod_const_one, Int.cast_one]
  have h1 : onList (Form.monomial S * Form.monomial Sᶜ)
      (S.sort.map Form.coordVec ++ Sᶜ.sort.map Form.coordVec) = 1 := by
    rw [monomial_eq_prod, onList_prod_mul _ (S.sort_nodup (· ≤ ·)), onList_sort,
      Form.monomial_apply, if_pos rfl]
    intro a ha v hv
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hv
    rw [Form.coordFun_coordVec, if_neg]
    rintro rfl
    exact mem_compl.1 ((mem_sort _).1 hb) ((mem_sort _).1 ha)
  have h2 : Form.monomial S * Form.monomial Sᶜ = (c : ℝ) • Form.monomial univ := by
    refine Form.ext fun T => ?_
    rw [Form.smul_apply, Form.monomial_apply]
    split_ifs with h
    · subst h
      refine (Form.top_mul (Form.monomial S) (Form.monomial Sᶜ)).trans ?_
      rw [sum_eq_single S]
      · simp [Form.monomial_apply, c]
      · intro T _ h
        simp [Form.monomial_apply, h]
      · simp
    · rw [mul_zero]
      refine Form.mul_mem_gr (Form.monomial_mem_gr S) (Form.monomial_mem_gr Sᶜ) T fun h' => h ?_
      rw [card_add_card_compl] at h'
      exact (card_eq_iff_eq_univ T).1 h'
  have h3 : onList ((c : ℝ) • Form.monomial univ)
      (S.sort.map Form.coordVec ++ Sᶜ.sort.map Form.coordVec) = c * onList (Form.monomial univ)
      (S.sort.map Form.coordVec ++ Sᶜ.sort.map Form.coordVec) := by
    rw [onList, map_smul]
    rfl
  rw [h2, h3] at h1
  have h4 : List.ofFn (Form.coordVec ∘ Fin.append (S.orderEmbOfFin hS) (Sᶜ.orderEmbOfFin hT)) =
      S.sort.map Form.coordVec ++ Sᶜ.sort.map Form.coordVec := by
    rw [← List.map_ofFn, List.ofFn_fin_append, ofFn_orderEmbOfFin, ofFn_orderEmbOfFin,
      List.map_append]
  rw [← onList_ofFn, h4]
  linear_combination c * h1 - onList (Form.monomial univ)
    (S.sort.map Form.coordVec ++ Sᶜ.sort.map Form.coordVec) * hc

/-! ### The Hodge star on an orthonormal basis numbered by the coordinates -/

theorem card_coord (d : ℕ) : Fintype.card (Coord d) = 2 * d := by
  simp [Fintype.card_prod, mul_comm]

theorem formsEquiv_univ {n : ℕ} (hn : Fintype.card (Coord d) = n) :
    formsEquiv d (Form.monomial univ) n (Form.coordVec ∘ monoEquivOfFin (Coord d) hn) = 1 :=
  (formsEquiv_coordVec (Form.monomial univ) ⟨univ, hn⟩).trans (by simp [Form.monomial_apply])

section Space

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {n : ℕ} [Fact (finrank ℝ W = n)]
  (o : Orientation ℝ W (Fin n)) (b : OrthonormalBasis (Coord d) ℝ W)
  (hn : Fintype.card (Coord d) = n)

/-- The volume form on the vectors of a positive orthonormal basis is that of the coordinates. -/
theorem volumeForm_comp (hb : o.volumeForm (b ∘ monoEquivOfFin (Coord d) hn) = 1)
    (s : Fin n → Coord d) :
    o.volumeForm (b ∘ s) = formsEquiv d (Form.monomial univ) n (Form.coordVec ∘ s) := by
  let T : (Fin d → ℂ) ≃ₗ[ℝ] W := (coordBasis d).equiv b.toBasis (Equiv.refl _)
  have hT : ∀ {m : ℕ} (s : Fin m → Coord d), T ∘ Form.coordVec ∘ s = b ∘ s := fun s =>
    funext fun i => by
      have h := (coordBasis d).equiv_apply (s i) b.toBasis (Equiv.refl _)
      rw [coordBasis_apply] at h
      simpa using h
  let e : Basis (Fin n) ℝ (Fin d → ℂ) :=
    (coordBasis d).reindex (monoEquivOfFin (Coord d) hn).toEquiv.symm
  have he : (e : Fin n → Fin d → ℂ) = Form.coordVec ∘ monoEquivOfFin (Coord d) hn :=
    funext fun i => by simp [e, coordBasis_apply]
  have h : o.volumeForm.compLinearMap T.toLinearMap =
      (formsEquiv d (Form.monomial univ) n).toAlternatingMap := by
    rw [AlternatingMap.eq_smul_basis_det e (o.volumeForm.compLinearMap _),
      AlternatingMap.eq_smul_basis_det e (formsEquiv d (Form.monomial univ) n).toAlternatingMap, he]
    congr 1
    refine Eq.trans ?_ (formsEquiv_univ hn).symm
    rw [← hb, ← hT]
    rfl
  rw [← hT]
  exact congrArg (fun w : (Fin d → ℂ) [⋀^Fin n]→ₗ[ℝ] ℝ => w (Form.coordVec ∘ s)) h

variable [FiniteDimensional ℝ W] {k l : ℕ}

/-- On the vectors outside a set the Hodge star of a form is its value on those of the set, up to
the sign of the set against its complement. -/
theorem hodgeStar_apply_compl (hb : o.volumeForm (b ∘ monoEquivOfFin (Coord d) hn) = 1)
    (S : Finset (Coord d)) (hS : #(S) = k) (hT : #(Sᶜ) = l) (α : W [⋀^Fin k]→L[ℝ] ℝ) :
    o.hodgeStar l α (b ∘ Sᶜ.orderEmbOfFin hT) =
      ((∏ a ∈ S, Coord.placeSign a Sᶜ : ℤ) : ℝ) * α (b ∘ S.orderEmbOfFin hS) := by
  have hkl : k + l = n := by rw [← hS, ← hT, card_add_card_compl, hn]
  subst hkl
  let b' : OrthonormalBasis (Fin (k + l)) ℝ W :=
    b.reindex ((finSumEquivOfFinset hS hT).symm.trans finSumFinEquiv)
  have hb' : (b' : Fin (k + l) → W) = b ∘ Fin.append (S.orderEmbOfFin hS) (Sᶜ.orderEmbOfFin hT) :=
    funext fun i => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [b']
  have hr : (Fin.append (S.orderEmbOfFin hS) (Sᶜ.orderEmbOfFin hT)) ∘ Fin.natAdd k =
      Sᶜ.orderEmbOfFin hT := funext fun i => Fin.append_right _ _ i
  have hl : (Fin.append (S.orderEmbOfFin hS) (Sᶜ.orderEmbOfFin hT)) ∘ Fin.castAdd l =
      S.orderEmbOfFin hS := funext fun i => Fin.append_left _ _ i
  have h := o.hodgeStar_apply_natAdd rfl b' α
  rw [hb', Function.comp_assoc, hr, Function.comp_assoc b _ (Fin.castAdd l), hl] at h
  rw [h, smul_eq_mul, ← formsEquiv_univ_append S hS hT, ← volumeForm_comp o b hn hb]
  rfl

end Space

/-! ### The metric of a Kähler form -/

/-- The bilinear form `α (u, i v)` of a form of degree two. -/
def metricForm (α : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun u v => α ![u, Complex.I • v])
    (fun u u' v => α.toAlternatingMap.map_vecCons_add ![Complex.I • v] u u')
    (fun c u v => α.toAlternatingMap.map_vecCons_smul ![Complex.I • v] c u)
    (fun u v v' => by
      rw [smul_add]
      exact (α.curryLeft u).toAlternatingMap.map_vecCons_add ![] _ _)
    (fun c u v => by
      rw [smul_comm]
      exact (α.curryLeft u).toAlternatingMap.map_vecCons_smul ![] c _)).toContinuousBilinearMap

theorem metricForm_apply (α : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (u v : Fin d → ℂ) :
    metricForm α u v = α ![u, Complex.I • v] :=
  rfl

theorem formsEquiv_coordForm (a : Coord d) (v : Fin 1 → Fin d → ℂ) :
    formsEquiv d (Form.coordForm a) 1 v = Form.coordFun a (v 0) := by
  have h1 : ∀ v : Fin 0 → Fin d → ℂ, formsEquiv d (1 : Form d) 0 v = 1 := fun v => by
    have h := onList_sort (1 : Form d) ∅
    rw [sort_empty, List.map_nil, ← Form.monomial_empty, Form.monomial_apply, if_pos rfl] at h
    rw [← onList_ofFn, List.ofFn_zero, ← Form.monomial_empty, h]
  have h := formsEquiv_coordForm_mul a (1 : Form d) v
  rw [mul_one] at h
  simpa [h1] using h

/-- The standard form has the standard metric. -/
theorem metricForm_standardForm (u v : Fin d → ℂ) :
    metricForm (formsEquiv d (Form.standardForm d) 2) u v =
      ∑ a, Form.coordFun a u * Form.coordFun a v := by
  have h : ∀ a b : Coord d,
      formsEquiv d (Form.coordForm a * Form.coordForm b) 2 ![u, Complex.I • v] =
      Form.coordFun a u * Form.coordFun b (Complex.I • v) -
        Form.coordFun a (Complex.I • v) * Form.coordFun b u := fun a b => by
    have h := formsEquiv_coordForm_mul a (Form.coordForm b) ![u, Complex.I • v]
    rw [Fin.sum_univ_two, formsEquiv_coordForm, formsEquiv_coordForm] at h
    refine h.trans ?_
    simp [Fin.removeNth, Fin.succAbove, sub_eq_add_neg]
  rw [metricForm_apply, Form.standardForm, map_sum, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply]
  simp only [h]
  rw [← (toLex : Fin d × Fin 2 ≃ Coord d).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  simp [Fin.sum_univ_two, Form.coordFun, mul_comm]

section Frame

variable {w : Form d} {g : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)}
  (hg : Form.pullback (g.toLinearMap.restrictScalars ℝ) w = Form.standardForm d)

include hg in
/-- In a unitary frame the metric is the standard one. -/
theorem metricForm_frame (u v : Fin d → ℂ) :
    metricForm (formsEquiv d w 2) (g u) (g v) = ∑ a, Form.coordFun a u * Form.coordFun a v := by
  rw [← metricForm_standardForm, ← hg, metricForm_apply, metricForm_apply, formsEquiv_pullback]
  congr 1
  funext i
  fin_cases i
  · rfl
  · exact (map_smul g _ _).symm

end Frame

section Kahler

variable {w : (Fin d → ℂ) → Form d} (hw : Form.IsKahlerField w)

include hw in
theorem contDiff_metricForm : ContDiff ℝ ∞ fun z => metricForm (formsEquiv d (w z) 2) := by
  refine contDiff_clm_apply_iff.2 fun u => contDiff_clm_apply_iff.2 fun v => ?_
  let L : Form d →ₗ[ℝ] ℝ :=
    { toFun := fun f => formsEquiv d f 2 ![u, Complex.I • v]
      map_add' := fun f f' => by rw [map_add]; rfl
      map_smul' := fun c f => by rw [map_smul]; rfl }
  exact Form.contDiff_linearMap_apply L hw.contDiff

include hw in
/-- A Kähler form has a unitary frame at every point, which carries its star to the standard one. -/
theorem exists_frame (z : Fin d → ℂ) : ∃ g : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ),
    Form.pullback (g.toLinearMap.restrictScalars ℝ) (w z) = Form.standardForm d ∧
      ∀ f, Form.pullback (g.toLinearMap.restrictScalars ℝ) (Form.star (w z) f) =
        Form.stdStar d (Form.pullback (g.toLinearMap.restrictScalars ℝ) f) :=
  Form.isStarAt_star (hw.mem_gr z) (hw.invariant z) (hw.positive z)

include hw in
/-- The metric is bounded below by the norm. -/
theorem exists_mul_sq_le (z : Fin d → ℂ) :
    ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ metricForm (formsEquiv d (w z) 2) v v := by
  obtain ⟨g, hg, -⟩ := exists_frame hw z
  set K := ∑ a, ‖g (Form.coordVec a)‖ ^ 2
  have hK : 0 ≤ K := sum_nonneg fun a _ => sq_nonneg _
  refine ⟨(K + 1)⁻¹, by positivity, fun v => ?_⟩
  obtain ⟨u, rfl⟩ := g.surjective v
  have h1 : ‖g u‖ ≤ ∑ a, |Form.coordFun a u| * ‖g (Form.coordVec a)‖ := by
    conv_lhs => rw [← Form.sum_coordFun u, map_sum]
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun a _ => ?_)
    rw [show g (Form.coordFun a u • Form.coordVec a) = Form.coordFun a u • g (Form.coordVec a) from
      (g.restrictScalars ℝ).map_smul _ _, norm_smul, Real.norm_eq_abs]
  have h2 := sum_mul_sq_le_sq_mul_sq univ (fun a => |Form.coordFun a u|)
    fun a => ‖g (Form.coordVec a)‖
  simp only [sq_abs] at h2
  rw [metricForm_frame hg, inv_mul_le_iff₀ (by positivity)]
  simp only [← sq]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2,
    sum_nonneg fun (a : Coord d) (_ : a ∈ univ) => sq_nonneg (Form.coordFun a u)]

/-- The metric `w (u, i v)` of a Kähler form `w` on `ℂ^d`. -/
def kahlerMetric : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
    fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z :=
  ConeMetric.ofCoercive (fun z => metricForm (formsEquiv d (w z) 2)) (contDiff_metricForm hw)
    (fun z u v => by
      obtain ⟨g, hg, -⟩ := exists_frame hw z
      obtain ⟨u, rfl⟩ := g.surjective u
      obtain ⟨v, rfl⟩ := g.surjective v
      rw [metricForm_frame hg, metricForm_frame hg]
      exact sum_congr rfl fun a _ => mul_comm _ _)
    (exists_mul_sq_le hw)

theorem kahlerMetric_inner (z u v : Fin d → ℂ) :
    (kahlerMetric hw).inner z u v = formsEquiv d (w z) 2 ![u, Complex.I • v] :=
  rfl

/-- The orientation of `ℂ^d` by the real coordinates `x₁, y₁, x₂, y₂, …`. -/
def complexOrientation (d : ℕ) : Manifold.Orientation 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) :=
  .ofModel 𝓘(ℝ, Fin d → ℂ) ((coordBasis d).reindex
    (monoEquivOfFin (Coord d) (finrank_eq_card_basis (coordBasis d)).symm).toEquiv.symm).orientation

/-- Complex linear isomorphisms preserve the orientation. -/
theorem orientation_map_complex (g : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) {n : ℕ} (e : Coord d ≃ Fin n) :
    (((coordBasis d).reindex e).map (g.restrictScalars ℝ)).orientation =
      ((coordBasis d).reindex e).orientation := by
  rw [Basis.orientation_map, Orientation.map_eq_iff_det_pos _ _
    (finrank_eq_card_basis ((coordBasis d).reindex e)).symm]
  refine (Form.det_restrictScalars_complex g.toLinearMap).symm ▸ Complex.normSq_pos.2 ?_
  exact g.isUnit_det'.ne_zero

/-- **The star of a Kähler form is the Hodge star of its metric**, up to a sign that depends on the
degree. -/
theorem formsEquiv_star (f : (Fin d → ℂ) → Form d) {k l : ℕ} (h : k + l = 2 * d) :
    (fun z => formsEquiv d (Form.star (w z) (f z)) l) = hodgeSign k • Manifold.hodgeStar
      (kahlerMetric hw) (complexOrientation d) l fun z => formsEquiv d (f z) k := by
  funext z
  let _ : Bundle.RiemannianBundle fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z :=
    ⟨(kahlerMetric hw).toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) z) = finrank ℝ (Fin d → ℂ)) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin d → ℂ))
  obtain ⟨g, hg, hs⟩ := exists_frame hw z
  let B : Basis (Coord d) ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
    (coordBasis d).map (g.restrictScalars ℝ)
  have hB : ∀ a, B a = g (Form.coordVec a) := fun a => by
    rw [← coordBasis_apply]
    exact (coordBasis d).map_apply (g.restrictScalars ℝ) a
  have hon : Orthonormal ℝ B := orthonormal_iff_ite.2 fun a b => by
    refine (congrArg₂ (fun u v => (kahlerMetric hw).inner z u v) (hB a) (hB b)).trans ?_
    refine (metricForm_frame hg _ _).trans ?_
    simp [Form.coordFun_coordVec, eq_comm]
  have hn : Fintype.card (Coord d) = finrank ℝ (Fin d → ℂ) :=
    (finrank_eq_card_basis (coordBasis d)).symm
  let b := B.toOrthonormalBasis hon
  have hb : ∀ a, b a = g (Form.coordVec a) := fun a =>
    (congrFun (B.coe_toOrthonormalBasis hon) a).trans (hB a)
  let b' := b.reindex (monoEquivOfFin (Coord d) hn).toEquiv.symm
  have hb' : b'.toBasis = ((coordBasis d).reindex
      (monoEquivOfFin (Coord d) hn).toEquiv.symm).map (g.restrictScalars ℝ) :=
    Basis.eq_of_apply_eq fun i => by
      have h1 : ((coordBasis d).reindex (monoEquivOfFin (Coord d) hn).toEquiv.symm).map
          (g.restrictScalars ℝ) i = g (Form.coordVec (monoEquivOfFin (Coord d) hn i)) := by
        simp [coordBasis_apply]
      rw [OrthonormalBasis.coe_toBasis, OrthonormalBasis.reindex_apply]
      exact (hb _).trans h1.symm
  have ho : b'.toBasis.orientation = (complexOrientation d).toFun z :=
    (congrArg Basis.orientation hb').trans (orientation_map_complex g _)
  have hvol :
      ((complexOrientation d).toFun z).volumeForm (b ∘ monoEquivOfFin (Coord d) hn) = 1 := by
    have hbb : b ∘ monoEquivOfFin (Coord d) hn = b'.toBasis := funext fun i => by
      rw [OrthonormalBasis.coe_toBasis, OrthonormalBasis.reindex_apply]
      rfl
    rw [Orientation.volumeForm_robust _ b' ho, hbb, Basis.det_self]
  refine ExteriorAlgebra.ext_increasing ((coordBasis d).map (g.restrictScalars ℝ)) fun t => ?_
  obtain ⟨T, hT⟩ := t
  obtain ⟨S, rfl⟩ : ∃ S, T = Sᶜ := ⟨Tᶜ, (compl_compl T).symm⟩
  have hT' : #(Sᶜ) = l := hT
  have hS : #(S) = k := by
    have h1 := card_add_card_compl S
    rw [card_coord] at h1
    omega
  have hpull : ∀ (F : Form d) {q : ℕ} (T : Finset (Coord d)) (hq : #(T) = q),
      formsEquiv d F q (b ∘ T.orderEmbOfFin hq) =
        Form.pullback (g.toLinearMap.restrictScalars ℝ) F T := fun F q T hq => by
    refine Eq.trans ?_ (formsEquiv_coordVec _ (⟨T, hq⟩ : Set.powersetCard (Coord d) q))
    rw [formsEquiv_pullback]
    congr 1
    exact funext fun i => hb _
  have h1 := hodgeStar_apply_compl ((complexOrientation d).toFun z) b hn hvol S hS hT'
    (formsEquiv d (f z) k)
  have h2 := hpull (Form.star (w z) (f z)) Sᶜ hT'
  have h3 := hpull (f z) S hS
  rw [hs, Form.stdStar_apply, compl_compl] at h2
  have hv : (coordBasis d).map (g.restrictScalars ℝ) ∘
      Set.powersetCard.ofFinEmbEquiv.symm ⟨Sᶜ, hT⟩ = b ∘ Sᶜ.orderEmbOfFin hT' :=
    funext fun i => (hB _).trans (hb _).symm
  have key : ∀ x : ℝ, (-1) ^ #(slice 0 S) * x =
      hodgeSign k * (((∏ a ∈ S, Coord.placeSign a Sᶜ : ℤ) : ℝ) * x) := fun x => by
    rw [← hS]
    linear_combination
      (x * hodgeSign #(S) * ((∏ a ∈ S, Coord.placeSign a Sᶜ : ℤ) : ℝ)) *
        neg_one_pow_mul_self (R := ℝ) #(slice 0 S) -
      x * (-1) ^ #(slice 0 S) * Form.hodgeSign_mul_prod_placeSign S
  rw [hv]
  exact h2.trans ((key _).trans (congrArg (hodgeSign k * ·) (h1.trans (congrArg _ h3)).symm))

end Kahler

end Published2.Links.HodgeTheory
