/-
Open subsets of normed spaces are dominated by the realisations of their singular complexes.
-/
import Canon.Lemmas.CobordismProgram.Realization.Counit
import Mathlib.Topology.PartitionOfUnity

/-!
# Open sets and the realisations of their singular complexes

For an open subset `W` of a real normed space, the evaluation `|Sing W| ⟶ W` of singular simplices
has a section up to homotopy.  A partition of unity subordinate to small balls gives weights at the
centres of these balls, and a point goes to the point with its weights in the affine simplex of the
centres.

## Main results

* `FurtherNotions.exists_section_counit_of_isOpen`
-/

open CategoryTheory Opposite Set
open scoped Topology unitInterval

namespace FurtherNotions

namespace CounitSection

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E}

/-- The affine singular simplex with given vertices. -/
def affine {n : ℕ} (v : Fin (n + 1) → E) (hv : convexHull ℝ (range v) ⊆ W) :
    C(stdSimplex ℝ (Fin (n + 1)), W) where
  toFun z := ⟨∑ i, z i • v i, hv ((convex_convexHull ℝ _).sum_mem (fun i _ => z.2.1 i) z.2.2
    fun i _ => subset_convexHull ℝ _ (mem_range_self i))⟩
  continuous_toFun := Continuous.subtype_mk (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) _

/-- The point with given weights of an affine simplex in the realisation of the singular complex. -/
noncomputable def point {n : ℕ} (v : Fin (n + 1) → E) (hv : convexHull ℝ (range v) ⊆ W)
    (z : stdSimplex ℝ (Fin (n + 1))) : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of W)) :=
  SSet.toTopSimplexMap (n := .mk n)
    ((TopCat.toSSetObjEquiv (TopCat.of W) (op (.mk n))).symm (affine v hv)) z

/-- The point of the realisation depends continuously on the weights. -/
theorem continuous_point {n : ℕ} (v : Fin (n + 1) → E) (hv : convexHull ℝ (range v) ⊆ W) :
    Continuous (point v hv) :=
  (SSet.toTopSimplexMap _).continuous

/-- The evaluation sends the point with given weights to the point of the affine simplex with these
weights. -/
theorem counit_point {n : ℕ} (v : Fin (n + 1) → E) (hv : convexHull ℝ (range v) ⊆ W)
    (z : stdSimplex ℝ (Fin (n + 1))) :
    sSetTopAdj.counit.app (TopCat.of W) (point v hv z) = affine v hv z :=
  CobordismProgram.Realization.counit_toTopSimplexMap _ z

/-- The weights that a map of the vertices carries on have the same weighted sum as the old weights
at the images of the vertices. -/
theorem sum_map_smul {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (v : Fin (n + 1) → E)
    (z : stdSimplex ℝ (Fin (m + 1))) :
    ∑ j, stdSimplex.map f z j • v j = ∑ i, z i • v (f i) := by
  simp_rw [CobordismProgram.Realization.map_apply_eq_sum, Finset.sum_smul, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-- The weights on a face give the same point as their extension by zero. -/
theorem point_comp {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (v : Fin (n + 1) → E)
    (hv : convexHull ℝ (range v) ⊆ W) (hf : convexHull ℝ (range (v ∘ f)) ⊆ W)
    (z : stdSimplex ℝ (Fin (m + 1))) :
    point (v ∘ f) hf z = point v hv (stdSimplex.map f z) := by
  have h := SSet.toTopSimplexMap_map (SimplexCategory.Hom.mk f : .mk m ⟶ .mk n)
    ((TopCat.toSSetObjEquiv (TopCat.of W) (op (.mk n))).symm (affine v hv)) z
  refine Eq.trans ?_ h
  refine congrArg (fun s => SSet.toTopSimplexMap s z)
    ((TopCat.toSSetObjEquiv (TopCat.of W) (op (.mk m))).injective
      (ContinuousMap.ext fun w => Subtype.ext ?_))
  exact (sum_map_smul f v w).symm

/-- Two ordered simplices with vertices in an ordered set `ι` and the same weights there give the
same point. -/
theorem point_eq_point {ι : Type*} [LinearOrder ι] {c : ι → E} {w : ι → ℝ} {m n : ℕ}
    (e : Fin (m + 1) ↪o ι) (e' : Fin (n + 1) ↪o ι) (he : convexHull ℝ (range (c ∘ e)) ⊆ W)
    (he' : convexHull ℝ (range (c ∘ e')) ⊆ W) {z : stdSimplex ℝ (Fin (m + 1))}
    {z' : stdSimplex ℝ (Fin (n + 1))} (hz : ∀ i, z i = w (e i)) (hz' : ∀ i, z' i = w (e' i))
    (hw : ∀ x, x ∉ range e → w x = 0) (hr : range e ⊆ range e') :
    point (c ∘ e) he z = point (c ∘ e') he' z' := by
  choose f hf using fun i => hr (mem_range_self i)
  have hf' : e' ∘ f = e := funext hf
  have hmono : Monotone f := fun i j hij => e'.le_iff_le.1 (by rw [hf, hf]; exact e.monotone hij)
  have hinj : Function.Injective f := fun i j hij => e.injective (by rw [← hf, ← hf, hij])
  have hmap : stdSimplex.map f z = z' := stdSimplex.ext (funext fun j => by
    by_cases hj : j ∈ range f
    · obtain ⟨i, rfl⟩ := hj
      exact (CobordismProgram.Realization.map_apply_of_injective hinj z i).trans
        (by rw [hz, hz', hf])
    · refine (CobordismProgram.Realization.map_apply_eq_zero f z fun i hi =>
        absurd ⟨i, hi⟩ hj).trans ?_
      refine ((hz' j).trans (hw _ ?_)).symm
      rintro ⟨i, hi⟩
      exact hj ⟨i, e'.injective ((hf i).trans hi)⟩)
  have h : ∀ (v : Fin (m + 1) → E) (hv : convexHull ℝ (range v) ⊆ W), v = (c ∘ e') ∘ f →
      point v hv z = point (c ∘ e') he' (stdSimplex.map f z) := by
    rintro _ hv rfl
    exact point_comp ⟨f, hmono⟩ (c ∘ e') he' hv z
  rw [← hmap]
  exact h _ he (by rw [Function.comp_assoc, hf'])

end CounitSection

open CounitSection

/-- An open subset of a normed space is dominated by the realisation of its singular complex. -/
theorem exists_section_counit_of_isOpen {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) :
    ∃ q : TopCat.of W ⟶ SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of W)),
      (q ≫ sSetTopAdj.counit.app (TopCat.of W)).hom.Homotopic (ContinuousMap.id W) := by
  classical
  obtain ⟨_, -⟩ := exists_wellFoundedLT W
  have hr : ∀ x : W, ∃ r > 0, Metric.ball (x : E) (2 * r) ⊆ W := fun x => by
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hW x x.2
    exact ⟨r / 2, half_pos hr, by rwa [mul_div_cancel₀ r two_ne_zero]⟩
  choose r hr0 hrW using hr
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun x : W => {p : W | dist (p : E) x < r x})
    (fun x => isOpen_lt (by fun_prop) continuous_const)
    (fun x _ => mem_iUnion.2 ⟨x, by simpa using hr0 x⟩)
  let c : W → E := Subtype.val
  -- The centres of the balls near a point lie, with the point, in a convex part of `W`.
  have hhull : ∀ (p : W) (F : Finset W) {n : ℕ} (hF : F.card = n + 1), F ⊆ ρ.fintsupport p →
      ∃ B : Set E, Convex ℝ B ∧ B ⊆ W ∧ c p ∈ B ∧
        convexHull ℝ (range (c ∘ F.orderEmbOfFin hF)) ⊆ B := by
    intro p F n hF hFp
    obtain ⟨x₀, hx₀, hmax⟩ := F.exists_max_image r
      (Finset.card_pos.1 (by rw [hF]; exact n.succ_pos))
    have hd : ∀ x ∈ F, dist (p : E) x < r x := fun x hx =>
      hρ x ((ρ.mem_fintsupport_iff p x).1 (hFp hx))
    refine ⟨_, convex_ball (x₀ : E) (2 * r x₀), hrW x₀, ?_, convexHull_min ?_ (convex_ball _ _)⟩
    · exact Metric.mem_ball.2 ((hd x₀ hx₀).trans (by linarith [hr0 x₀]))
    · rintro _ ⟨i, rfl⟩
      have hx := F.orderEmbOfFin_mem hF i
      exact Metric.mem_ball.2 ((dist_triangle_left _ _ (p : E)).trans_lt
        ((add_lt_add (hd _ hx) (hd x₀ hx₀)).trans_le (by linarith [hmax _ hx])))
  have hsum : ∀ (p : W) (F : Finset W) {n : ℕ} (hF : F.card = n + 1), ρ.finsupport p ⊆ F →
      (fun i => ρ (F.orderEmbOfFin hF i) p) ∈ stdSimplex ℝ (Fin (n + 1)) := fun p F n hF h => by
    have e := congrArg (fun G : Finset W => ∑ x ∈ G, ρ x p) (F.map_orderEmbOfFin_univ hF)
    exact ⟨fun i => ρ.nonneg _ _, ((Finset.sum_map _ _ _).symm.trans e).trans
      (ρ.sum_finsupport' (mem_univ p) h)⟩
  have hcard : ∀ p : W, ∃ n : ℕ, (ρ.finsupport p).card = n + 1 := fun p =>
    Nat.exists_eq_add_one_of_ne_zero fun h => by
      have h1 := ρ.sum_finsupport (mem_univ p)
      rw [Finset.card_eq_zero.1 h, Finset.sum_empty] at h1
      exact zero_ne_one h1
  choose n hn using hcard
  have hv : ∀ p : W, convexHull ℝ (range (c ∘ (ρ.finsupport p).orderEmbOfFin (hn p))) ⊆ W :=
    fun p => by
      obtain ⟨B, -, hB, -, h⟩ := hhull p _ (hn p) (ρ.finsupport_subset_fintsupport p)
      exact h.trans hB
  let q : W → SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of W)) := fun p =>
    point _ (hv p) ⟨_, hsum p _ (hn p) subset_rfl⟩
  have hq : Continuous q := continuous_iff_continuousAt.2 fun p₀ => by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (ρ.fintsupport p₀).card = m + 1 :=
      Nat.exists_eq_add_one_of_ne_zero fun h => by
        have h1 := Finset.card_le_card (ρ.finsupport_subset_fintsupport p₀)
        rw [h, hn p₀] at h1
        omega
    obtain ⟨B, -, hB, -, h⟩ := hhull p₀ _ hm subset_rfl
    refine ContinuousOn.continuousAt (s := {p | ρ.finsupport p ⊆ ρ.fintsupport p₀}) ?_
      (ρ.eventually_finsupport_subset p₀)
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_point _ (h.trans hB)).comp (Continuous.subtype_mk
      (continuous_pi fun i => (ρ ((ρ.fintsupport p₀).orderEmbOfFin hm i)).continuous.comp
        continuous_subtype_val) fun p => hsum p.1 _ hm p.2)).congr fun p => ?_
    refine (point_eq_point (w := fun x => ρ x p.1) _ _ (hv p.1) (h.trans hB) (fun i => rfl)
      (fun i => rfl) (fun x hx => ?_) ?_).symm
    · rw [Finset.range_orderEmbOfFin] at hx
      simpa using hx
    · rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin]
      exact p.2
  let g : C(W, W) := (TopCat.ofHom ⟨q, hq⟩ ≫ sSetTopAdj.counit.app (TopCat.of W)).hom
  have hseg : ∀ (t : I) (p : W), (1 - t : ℝ) • c (g p) + (t : ℝ) • c p ∈ W := fun t p => by
    obtain ⟨B, hB, hBW, hp, h⟩ := hhull p _ (hn p) (ρ.finsupport_subset_fintsupport p)
    refine hBW (hB (h ?_) hp (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _))
    rw [show g p = affine _ (hv p) ⟨_, hsum p _ (hn p) subset_rfl⟩ from counit_point _ (hv p) _]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => ρ.nonneg _ _)
      (hsum p _ (hn p) subset_rfl).2 fun i _ => subset_convexHull ℝ _ (mem_range_self i)
  refine ⟨TopCat.ofHom ⟨q, hq⟩, ⟨{
    toFun := fun x => ⟨_, hseg x.1 x.2⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun p => Subtype.ext ?_
    map_one_left := fun p => Subtype.ext ?_ }⟩⟩
  · change (1 - (0 : ℝ)) • c (g p) + (0 : ℝ) • c p = c (g p)
    rw [sub_zero, one_smul, zero_smul, add_zero]
  · change (1 - (1 : ℝ)) • c (g p) + (1 : ℝ) • c p = c p
    rw [sub_self, one_smul, zero_smul, zero_add]

end FurtherNotions
