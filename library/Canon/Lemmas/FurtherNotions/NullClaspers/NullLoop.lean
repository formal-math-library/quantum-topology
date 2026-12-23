/-
Null-homologous loops, and null claspers by one atlas of star charts.
-/
import Canon.Lemmas.Clasper.ExtendOne
import Canon.Lemmas.FloerApplications.HaydenSundberg.RectangleLoops
import Canon.Lemmas.FurtherTheory.NullMove.ChartLoop
import Canon.Lemmas.StatementNotions.NullType.Meridians

/-!
# Null-homologous loops and null claspers

A loop is null-homologous when the elements of the fundamental group which represent it are products
of commutators.  A clasper in the complement of a knot is null as soon as the leaves of one atlas of
star charts are null-homologous there: a loop in a leaf is homotopic to a power of its core.

## Main definitions and results

* `FurtherNotions.NullClaspers.IsNullLoop`: null-homologous loops.
* `FurtherNotions.NullClaspers.isNullLoop_of_mem_leaf`: loops in a leaf with a null-homologous core.
* `FurtherNotions.NullClaspers.isNullClasper_of_isAtlas`: the criterion.
-/

open Set Clasper FundamentalGroup TopologicalSpace
open StatementNotions.NullType
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherNotions.NullClaspers

section Loops

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {ℓ ℓ' : C(Circle, X)}

/-- A loop is **null-homologous** when every element of the fundamental group which represents it is
a product of commutators. -/
def IsNullLoop (ℓ : C(Circle, X)) : Prop :=
  ∀ (x : X) (g : FundamentalGroup X x), RepresentsLoop g ℓ → g ∈ commutator (FundamentalGroup X x)

/-- A loop is null-homologous when its own class is trivial in the abelianised fundamental group. -/
theorem isNullLoop_of_abelianization
    (h : Abelianization.of (fromPath (Path.Homotopic.Quotient.mk (circleLoop ℓ))) = 1) :
    IsNullLoop ℓ := fun _ _ hg =>
  mem_commutator_of_representsLoop (ContinuousMap.id X) h (fun _ => rfl) hg

/-- The class of a null-homologous loop is trivial in the abelianised fundamental group. -/
theorem IsNullLoop.abelianization (h : IsNullLoop ℓ) :
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk (circleLoop ℓ))) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (h _ _ (representsLoop_fromPath _ _ fun _ => rfl))

/-- The image of a null-homologous loop is null-homologous. -/
theorem IsNullLoop.comp (h : IsNullLoop ℓ) (f : C(X, Y)) : IsNullLoop (f.comp ℓ) := fun _ _ hg =>
  mem_commutator_of_representsLoop f h.abelianization (fun _ => rfl) hg

/-- A loop which is freely homotopic to a null-homologous one is null-homologous. -/
theorem IsNullLoop.of_homotopic (h : IsNullLoop ℓ) (hℓ : ℓ.Homotopic ℓ') : IsNullLoop ℓ' :=
  fun x g hg => h x g (hg.of_homotopic hℓ.symm)

/-- A loop which contracts is null-homologous. -/
theorem isNullLoop_of_nullhomotopic (h : ℓ.Nullhomotopic) : IsNullLoop ℓ := fun x g hg => by
  rw [hg.eq_one_iff_nullhomotopic.2 h]
  exact one_mem _

/-- A null-homologous loop composed with a map of the circle to itself is null-homologous. -/
theorem IsNullLoop.comp_circle (h : IsNullLoop ℓ) (u : C(Circle, Circle)) :
    IsNullLoop (ℓ.comp u) := fun x g hg =>
  (QuotientGroup.eq_one_iff _).1 (FarFloer.HaydenSundberg.killsLoop_comp_circle
    (φ := Abelianization.of (G := FundamentalGroup X x))
    (fun g hg => (QuotientGroup.eq_one_iff _).2 (h x g hg)) u g hg)

end Loops

section Leaves

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

omit [T2Space M] in
/-- The chart of a leaf is injective. -/
theorem injOn_leafDomain (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (l : Fin nl) :
    InjOn (χ (Sum.inl l)) leafDomain := fun p hp q hq e => by
  rcases (h.2.2.2.2.2.2.1 (Sum.inl l) (Sum.inl l) p q hp hq).1 e with
    ⟨-, e⟩ | ⟨x, y, hxy, -, hx, hy, -⟩
  · exact e
  · exact absurd ((endConstituent_eq_inl_iff.1 hx).trans (endConstituent_eq_inl_iff.1 hy).symm) hxy

/-- The points from `z`, for `s = 0`, along the ray of `z` to the circle of radius `3 / 4`. -/
def annulusSlide (s : ℝ) (z : ℂ) : ℝ × ℂ :=
  (0, (((1 - s) * ‖z‖ + s * (3 / 4) : ℝ) : ℂ) * (z / (‖z‖ : ℂ)))

/-- The slide starts at the point. -/
theorem annulusSlide_zero {z : ℂ} (hz : z ≠ 0) : annulusSlide 0 z = (0, z) := by
  have : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  rw [annulusSlide, sub_zero, one_mul, zero_mul, add_zero, mul_div_cancel₀ _ this]

/-- The slide ends on the circle of radius `3 / 4`. -/
theorem annulusSlide_one {z : ℂ} {t : ℝ} (h : z / (‖z‖ : ℂ) = Circle.exp t) :
    annulusSlide 1 z = leafCircle t := by
  rw [annulusSlide, leafCircle, h, Circle.coe_exp]
  norm_num

/-- The slide of a point of the standard annulus stays in the domain of the chart of a leaf. -/
theorem annulusSlide_mem_leafDomain {z : ℂ} (hz : ((0 : ℝ), z) ∈ stdAnnulus) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1) : annulusSlide s z ∈ leafDomain := by
  obtain ⟨⟨-, h2, -⟩, h3⟩ := hz
  simp only at h2 h3
  have hn : ‖(((1 - s) * ‖z‖ + s * (3 / 4) : ℝ) : ℂ) * (z / (‖z‖ : ℂ))‖ =
      (1 - s) * ‖z‖ + s * (3 / 4) := by
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm,
      div_self (by linarith), mul_one, Real.norm_of_nonneg (by nlinarith)]
  refine ⟨Or.inl ⟨by simp [annulusSlide], ?_⟩, ?_⟩
  · show ‖_‖ < 3
    rw [annulusSlide, hn]
    nlinarith
  · show 2 / 5 < ‖_‖
    rw [annulusSlide, hn]
    nlinarith

omit [T2Space M] in
/-- **Loops in a leaf.**  If the circle round the hole of a leaf is null-homologous in an open set
that contains the chart of the leaf, so is every loop in the leaf. -/
theorem isNullLoop_of_mem_leaf (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {l : Fin nl}
    {X : Opens M} (hX : ∀ p ∈ leafDomain, χ (Sum.inl l) p ∈ X) {c : C(Circle, X)}
    (hc : ∀ t : ℝ, (c (Circle.exp t) : M) = χ (Sum.inl l) (leafCircle t)) (hn : IsNullLoop c)
    {ℓ : C(Circle, X)} (hℓ : ∀ z, (ℓ z : M) ∈ leaf l) : IsNullLoop ℓ := by
  have hemb := isOpenEmbedding_domRestrict_of_injOn (isOpen_chartDomain (Sum.inl l :
    Fin nl ⊕ Fin nd ⊕ Fin nn)) (h.1 (Sum.inl l)).continuousOn (injOn_leafDomain h l)
  have hsub : stdAnnulus ⊆ leafDomain :=
    stdPiece_subset_chartDomain (Sum.inl l : Fin nl ⊕ Fin nd ⊕ Fin nn)
  obtain ⟨q, hqc, hqm, hqe⟩ : ∃ q : Circle → ℂ, Continuous q ∧
      (∀ z, ((0 : ℝ), q z) ∈ stdAnnulus) ∧ ∀ z, χ (Sum.inl l) (0, q z) = ℓ z := by
    have hq : ∀ z, ∃ q : ℂ, ((0 : ℝ), q) ∈ stdAnnulus ∧ χ (Sum.inl l) (0, q) = ℓ z := fun z => by
      have h1 := hℓ z
      rw [h.2.2.1 l] at h1
      obtain ⟨⟨a, q⟩, hq, he⟩ := h1
      obtain rfl : a = 0 := hq.1.1
      exact ⟨q, hq, he⟩
    choose q hqm hqe using hq
    have : Continuous fun z => (⟨(0, q z), hsub (hqm z)⟩ : leafDomain) :=
      hemb.isInducing.continuous_iff.2
        ((continuous_subtype_val.comp ℓ.continuous).congr fun z => (hqe z).symm)
    exact ⟨q, continuous_snd.comp (continuous_subtype_val.comp this), hqm, hqe⟩
  have hne : ∀ z, q z ≠ 0 := fun z e => by
    have h1 := (hqm z).2
    rw [e, norm_zero] at h1
    norm_num at h1
  have hne' : ∀ z, (‖q z‖ : ℂ) ≠ 0 := fun z => by simpa using hne z
  have hqn : Continuous fun z => q z / (‖q z‖ : ℂ) :=
    hqc.div₀ (Complex.continuous_ofReal.comp hqc.norm) hne'
  let u : C(Circle, Circle) := ⟨fun z => ⟨q z / (‖q z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    simp [hne z])⟩, hqn.subtype_mk _⟩
  have hF : Continuous fun p : I × Circle => annulusSlide p.1 (q p.2) := by
    refine continuous_const.prodMk ((Complex.continuous_ofReal.comp ?_).mul
      (hqn.comp continuous_snd))
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (hqc.comp continuous_snd).norm).add ((continuous_subtype_val.comp continuous_fst).mul
        continuous_const)
  have hD : ∀ p : I × Circle, annulusSlide p.1 (q p.2) ∈ leafDomain := fun p =>
    annulusSlide_mem_leafDomain (hqm p.2) p.1.2.1 p.1.2.2
  let F : C(I × Circle, X) := ⟨fun p => ⟨χ (Sum.inl l) (annulusSlide p.1 (q p.2)), hX _ (hD p)⟩,
    ((h.1 (Sum.inl l)).continuousOn.comp_continuous hF hD).subtype_mk _⟩
  have h0 : ∀ z, F (0, z) = ℓ z := fun z => Subtype.ext (by
    rw [← hqe z, ← annulusSlide_zero (hne z)]
    rfl)
  have h1 : ∀ z, F (1, z) = c (u z) := fun z => Subtype.ext (by
    obtain ⟨t, ht⟩ := Circle.exp_surjective (u z)
    rw [← ht, hc t, ← annulusSlide_one (congrArg Subtype.val ht.symm)]
    rfl)
  exact (hn.comp_circle u).of_homotopic (ContinuousMap.Homotopic.symm ⟨⟨F, h0, h1⟩⟩)

/-- The circle round the hole of a leaf as a loop in the complement of the knot. -/
theorem exists_leafLoop {K : Knot.Link (𝓡 3) M 1}
    (h : IsAtlas o K.carrier leaf diskLeaf node edge ends twist χ) (l : Fin nl) :
    ∃ c : C(Circle, K.complement), ∀ t : ℝ,
      (c (Circle.exp t) : M) = χ (Sum.inl l) (leafCircle t) := by
  have hD : ∀ z : Circle, ((0 : ℝ), (3 / 4 : ℂ) * z) ∈ leafDomain := fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [Circle.coe_exp]
    exact leafCircle_mem_leafDomain t
  refine ⟨⟨fun z => ⟨χ (Sum.inl l) (0, (3 / 4 : ℂ) * z), (K.mem_complement _).2 fun i t e =>
    h.2.2.2.2.2.2.2.1 l _ (hD z) (mem_iUnion.2 ⟨i, t, e⟩)⟩,
    ((h.1 (Sum.inl l)).continuousOn.comp_continuous (by fun_prop) hD).subtype_mk _⟩, fun t => ?_⟩
  rw [leafCircle, ← Circle.coe_exp]
  rfl

/-- **Null claspers by one atlas**: an allowable clasper with a node is null for the knot when the
leaves of one atlas of star charts are null-homologous in the complement of the knot. -/
theorem isNullClasper_of_isAtlas {K : Knot.Link (𝓡 3) M 1} {G : GraphClasper o K.carrier}
    (ha : G.IsAllowable) (hn : 0 < G.numNodes)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o K.carrier G.leaf G.diskLeaf G.node G.edge ends twist χ)
    (hl : ∀ (l : Fin G.numLeaves) (c : C(Circle, K.complement)),
      (∀ t : ℝ, (c (Circle.exp t) : M) = χ (Sum.inl l) (leafCircle t)) → IsNullLoop c) :
    G.IsNullClasper K := by
  refine ⟨ha, hn, fun ends' twist' χ' h' l L h0 h1 => ?_⟩
  obtain ⟨c, hc⟩ := exists_leafLoop h l
  obtain ⟨c', hc'⟩ := exists_leafLoop h' l
  have hnull : IsNullLoop c' := isNullLoop_of_mem_leaf h (fun p hp => (K.mem_complement _).2
    fun i t e => h.2.2.2.2.2.2.2.1 l p hp (mem_iUnion.2 ⟨i, t, e⟩)) hc (hl l c hc) fun z => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [hc' t, h'.2.2.1 l]
      exact mem_image_of_mem _ (FurtherTheory.NullMove.core_mem_stdAnnulus t)
  have hS : ∀ x : K.complement, (x : M) ∈ (range (L 0))ᶜ := fun x ⟨t, ht⟩ =>
    (K.mem_complement _).1 x.2 0 t ((h0 t).symm.trans ht)
  let j : C(K.complement, ↥(range (L 0))ᶜ) :=
    ⟨fun x => ⟨x, hS x⟩, continuous_subtype_val.subtype_mk _⟩
  exact (QuotientGroup.eq_one_iff _).2 (hnull.comp j _ _ (representsLoop_fromPath _ _ fun s =>
    Subtype.ext ((hc' _).trans (h1 _).symm)))

end Leaves

end FurtherNotions.NullClaspers

end
