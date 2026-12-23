/-
Products that are not zero are carried by diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.ComplexStructure
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.CarriedBack

/-!
# Products that are not zero and diffeomorphisms

Let an orientation preserving diffeomorphism of surfaces carry the circles of the families of a
multi-diagram, in any order, to those of another one.  Three families have a product of classes
that is not zero when the families with their images do.

## Main results

* `FurtherProofs.ContactClass.hasNonzeroProduct_iff_of_isCarriedMulti`: the statement.
-/

open scoped Manifold ContDiff ENNReal TensorProduct
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)

noncomputable section

namespace FurtherProofs.ContactClass

variable {N N₁ : ℕ}

section Reordered

variable {M : MultiDiagram N₁} {a b : Fin N₁} {hab : a ≠ b}
  {c : Fin N → Fin M.d → Circle → M.Surface} (h : AreFamilies (M.pair a b hab) c)
  {ι : Fin N → Fin N₁} {π : Fin N → Equiv.Perm (Fin M.d)}
  (hπ : ∀ i k, range (c i k) = range (M.curve (ι i) (π i k))) {i j l : Fin N} {hij : i ≠ j}
  {hjl : j ≠ l} {hil : i ≠ l} {hij' : ι i ≠ ι j} {hjl' : ι j ≠ ι l} {hil' : ι i ≠ ι l}
  {P Q R : M.PathOn} {K : M.FamilyOn}

/-- The differentials for the circles in another order have the same entries. -/
theorem hatDifferential_reorderedPoint (hk : M.k = 1) {hij : i ≠ j} {hij' : ι i ≠ ι j}
    (P : M.PathOn) (x y : M.Generator (ι i) (ι j)) :
    (h.multi.pair i j hij).hatDifferential P (Finsupp.single (h.reorderedPoint hπ i j x) 1)
        (h.reorderedPoint hπ i j y) =
      (M.pair (ι i) (ι j) hij').hatDifferential P (Finsupp.single x 1) y := by
  have : Subsingleton (Fin M.k) := by
    rw [hk]
    infer_instance
  let m : Fin M.k := ⟨0, by rw [hk]; exact one_pos⟩
  have := (h.multi.pair i j hij).finite_generator
  have := (M.pair (ι i) (ι j) hij').finite_generator
  exact (MinusTriangle.levelCount_zero h.multi.w m P _ _).trans
    ((h.discs_reorderedPoint hπ (m := m) P x y 0).trans
      (MinusTriangle.levelCount_zero M.w m P _ _).symm)

/-- Products for the circles in another order. -/
theorem isNonzeroProduct_reorderedPoint_iff (hk : M.k = 1) {S : Set (M.Generator (ι i) (ι j))} :
    IsNonzeroProduct (D := h.multi) hij hjl hil P Q R K (h.reorderedPoint hπ i j '' S) ↔
      IsNonzeroProduct hij' hjl' hil' P Q R K S := by
  let m : Fin M.k := ⟨0, by rw [hk]; exact one_pos⟩
  have hK : ∀ x y v, triangleMap (range ∘ h.multi.curve i) (range ∘ h.multi.curve j)
      (range ∘ h.multi.curve l) h.multi.w K (Finsupp.single (h.reorderedPoint hπ i j x) 1 ⊗ₜ
        Finsupp.single (h.reorderedPoint hπ j l y) 1) (h.reorderedPoint hπ i l v) =
      triangleMap (range ∘ M.curve (ι i)) (range ∘ M.curve (ι j)) (range ∘ M.curve (ι l)) M.w K
        (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v := fun x y v =>
    (triangleMap_single_apply (D := h.multi) hk m hil K _ _ _).trans
      ((h.triangles_reorderedPoint hπ m K x y v 0).trans
        (triangleMap_single_apply hk m hil' K _ _ _).symm)
  constructor
  · refine fun H => H.carried (h.reorderedPoint hπ i j).symm (h.reorderedPoint hπ j l).symm
      (h.reorderedPoint hπ i l).symm (fun x y => ?_) (fun x y => ?_) (fun x y => ?_)
      (fun x y v => ?_) ?_
    · obtain ⟨x, rfl⟩ := (h.reorderedPoint hπ i j).surjective x
      obtain ⟨y, rfl⟩ := (h.reorderedPoint hπ i j).surjective y
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact (hatDifferential_reorderedPoint h hπ hk P x y).symm
    · obtain ⟨x, rfl⟩ := (h.reorderedPoint hπ j l).surjective x
      obtain ⟨y, rfl⟩ := (h.reorderedPoint hπ j l).surjective y
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact (hatDifferential_reorderedPoint h hπ hk Q x y).symm
    · obtain ⟨x, rfl⟩ := (h.reorderedPoint hπ i l).surjective x
      obtain ⟨y, rfl⟩ := (h.reorderedPoint hπ i l).surjective y
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact (hatDifferential_reorderedPoint h hπ hk R x y).symm
    · obtain ⟨x, rfl⟩ := (h.reorderedPoint hπ i j).surjective x
      obtain ⟨y, rfl⟩ := (h.reorderedPoint hπ j l).surjective y
      obtain ⟨v, rfl⟩ := (h.reorderedPoint hπ i l).surjective v
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact (hK x y v).symm
    · rintro _ ⟨x, hx, rfl⟩
      rwa [Equiv.symm_apply_apply]
  · exact fun H => H.carried (h.reorderedPoint hπ i j) (h.reorderedPoint hπ j l)
      (h.reorderedPoint hπ i l) (hatDifferential_reorderedPoint h hπ hk P)
      (hatDifferential_reorderedPoint h hπ hk Q) (hatDifferential_reorderedPoint h hπ hk R) hK
      (mapsTo_image _ S)

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- A regular family over the triangle is one for the circles in another order. -/
theorem isFamilyOver_reorderedData (hι : Surjective ι) {Δ : MultiAnalyticData M}
    (hK : IsFamilyOver Δ (ι i) (ι j) (ι l) P Q R K) :
    IsFamilyOver (h.reorderedData hι hπ Δ) i j l P Q R K :=
  ⟨hasRegularTriangles_of_perm (hπ i) (hπ j) (hπ l) hK.1, hK.2.imp fun _ hT =>
    ⟨hT.1, isTriangleFamily_of_perm (hπ i) (hπ j) (hπ l) hT.2⟩⟩

/-- **Products that are not zero for the circles in another order.** -/
theorem hasNonzeroProduct_reorderedPoint_iff (hι : Bijective ι) (hk : M.k = 1)
    (hM : h.multi.IsAdmissible) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {S : Set (M.Generator (ι i) (ι j))}
    (hS : IsClassClosed (h.multi.pair i j hij) (h.reorderedPoint hπ i j '' S)) :
    HasNonzeroProduct h.multi i j l (h.reorderedPoint hπ i j '' S) ↔
      HasNonzeroProduct M (ι i) (ι j) (ι l) S := by
  constructor
  · intro H
    obtain ⟨Δ⟩ := M.nonempty_multiAnalyticData
    obtain ⟨P, hP⟩ := exists_regularPath Δ (hι.1.ne hij)
    obtain ⟨Q, hQ⟩ := exists_regularPath Δ (hι.1.ne hjl)
    obtain ⟨R, hR⟩ := exists_regularPath Δ (hι.1.ne hil)
    obtain ⟨K, hK⟩ := IsBlock.exists_isFamilyOver Δ (hι.1.ne hij) (hι.1.ne hjl) (hι.1.ne hil)
      hP hQ hR
    have hP' := h.isRegularPath_reorderedData hι.2 hπ (hij := hij) hP
    have hQ' := h.isRegularPath_reorderedData hι.2 hπ (hij := hjl) hQ
    have hR' := h.isRegularPath_reorderedData hι.2 hπ (hij := hil) hR
    exact ⟨_, _, _, Δ, P, Q, R, K, hP, hQ, hR, hK, (isNonzeroProduct_reorderedPoint_iff h hπ hk).1
      (HasNonzeroProduct.isNonzeroProduct (D := h.multi) hk hM hS H hP' hQ' hR'
        (isFamilyOver_reorderedData h hπ hι.2 hK))⟩
  · rintro ⟨_, _, _, Δ, P, Q, R, K, hP, hQ, hR, hK, H⟩
    exact ⟨hij, hjl, hil, h.reorderedData hι.2 hπ Δ, P, Q, R, K,
      h.isRegularPath_reorderedData hι.2 hπ hP, h.isRegularPath_reorderedData hι.2 hπ hQ,
      h.isRegularPath_reorderedData hι.2 hπ hR, isFamilyOver_reorderedData h hπ hι.2 hK,
      (isNonzeroProduct_reorderedPoint_iff h hπ hk).2 H⟩

end Reordered

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {M : MultiDiagram N} {M₁ : MultiDiagram N₁} {ι : Fin N → Fin N₁}
  {i j l : Fin N}

/-- **Products that are not zero are carried by diffeomorphisms** that take the circles of the
families to circles. -/
theorem hasNonzeroProduct_iff_of_isCarriedMulti (hι : Injective ι)
    {Φ : M.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M₁.Surface} (hΦ : IsOrientationPreservingOn Φ univ)
    (h : IsCarriedMulti M M₁ ι Φ) (hM : M.IsAdmissible) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {S : Set (M.Generator i j)} (hS : IsClassClosed (M.pair i j hij) S) :
    HasNonzeroProduct M₁ (ι i) (ι j) (ι l) {y | ∃ x ∈ S, Carries Φ x.1 y.1} ↔
      HasNonzeroProduct M i j l S := by
  have hd := h.d_eq
  obtain ⟨two, g, k, d, hdk, hd', S₁, hS₁, curve, w, hemb, hdisj, htr, htri, hw, hw', hcomp⟩ := M₁
  obtain rfl : d = M.d := hd
  obtain rfl : g = M.genus := h.genus
  obtain rfl : k = M.k := h.one'.trans h.one.symm
  change M.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₁ at Φ
  obtain rfl : w = Φ ∘ M.w := funext fun m => (h.w m m).symm
  let Z : MarkedSurface M.Surface := ⟨S₁, Φ, hΦ⟩
  let M₁ : MultiDiagram N₁ := ⟨two, M.genus, M.k, M.d, hdk, hd', S₁, hS₁, curve, Φ ∘ M.w, hemb,
    hdisj, htr, htri, hw, hw', hcomp⟩
  have hc : AreFamilies (M₁.pair _ _ (zero_ne_one_index M₁)) (markedMulti M Z).curve :=
    ⟨M.two_le, fun i => ⟨(markedMulti M Z).curve_isSmoothEmbedding i,
      (markedMulti M Z).curve_disjoint i, fun m => (markedMulti M Z).w_notMem m i,
      (markedMulti M Z).component i⟩, (markedMulti M Z).transverse,
      fun _ _ _ => circleSet_inter_eq_empty (markedMulti M Z)⟩
  have hperm : ∀ i, ∃ π : Equiv.Perm (Fin M.d), ∀ k,
      range ((markedMulti M Z).curve i k) = range (M₁.curve (ι i) (π k)) := fun i =>
    IsConjugateDiagram.exists_equiv_of_range_eq (M₁.curve_disjoint (ι i))
      ((markedMulti M Z).curve_disjoint i) (fun _ => range_nonempty _) (fun _ => range_nonempty _)
      (h.curve i)
  choose π hπ using hperm
  have hS₁ : (hc.reorderedPoint hπ i j '' {y | ∃ x ∈ S, Carries Φ x.1 y.1} :
      Set ((markedMulti M Z).Generator i j)) = markedPoint M Z i j '' S := by
    have key : ∀ (x : M.Generator i j) (y : M₁.Generator (ι i) (ι j)), Carries Φ x.1 y.1 ↔
        markedPoint M Z i j x = hc.reorderedPoint hπ i j y := fun x y => by
      have hx : Carries Φ x.1 (markedPoint M Z i j x).1 := by
        obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x.1
        exact ⟨p, Equiv.refl _, hp, (symmetricMap_mk Φ p).symm.trans (congrArg _ hp)⟩
      exact ⟨fun hy => Subtype.ext (hx.unique hy),
        fun hy => (Subtype.ext_iff.1 hy : (markedPoint M Z i j x).1 = y.1) ▸ hx⟩
    ext y
    constructor
    · rintro ⟨y, ⟨x, hx, hxy⟩, rfl⟩
      exact ⟨x, hx, (key x y).1 hxy⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := (hc.reorderedPoint hπ i j).surjective (markedPoint M Z i j x)
      exact ⟨y, ⟨x, hx, (key x y).2 hy.symm⟩, hy⟩
  refine (hasNonzeroProduct_reorderedPoint_iff (M := M₁) hc hπ ⟨hι, h.surjective⟩ h.one
    (isAdmissible_markedMulti hM Z) hij hjl hil
    (hS₁ ▸ isClassClosed_image_markedPoint hS Z)).symm.trans ?_
  refine Iff.trans ?_ (hasNonzeroProduct_markedMulti_iff h.one hM hij hjl hil Z hS)
  exact iff_of_eq (congrArg (HasNonzeroProduct (markedMulti M Z) i j l) hS₁)

end FurtherProofs.ContactClass

end
