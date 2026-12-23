import Canon.Lemmas.GeometricCanonicalBasis.ContractibleMorphism
import Canon.Lemmas.GeometricCanonicalBasis.LineClass.Plane
import Canon.Lemmas.GeometricCanonicalBasis.LineClass.Point
import Canon.Lemmas.GeometricCanonicalBasis.LineClass.Slope
import Canon.Lemmas.GeometricCanonicalBasis.ProjectiveLineClass

/-!
# A class on a part of the scheme of lines

In the scheme of lines in a free module, let `a` and `b` be two coordinates. Where one of these two
rows of the universal line is not zero, their quotient is a map to the projective line. On the lines
in the plane of the two coordinates this map is an isomorphism in cohomology. So the class of the
projective line gives a class that is not zero on these lines.

## Main results

* `exists_rowOpens_hom`: the quotient of two coordinates.
* `exists_class_rowOpens`: a class that is not zero on the lines in a plane.
-/

universe u

open CategoryTheory AlgebraicGeometry Matrix

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {S Z P : Scheme.{u}} {ι : Type} [Fintype ι] {z : Z ⟶ S} {F : Matrix ι ι Γ(Z, ⊤)}

/-- If the rows of the matrix of a line are multiples of the row with number `m`, the factor of this
row is `1`. -/
theorem IsLine.eq_one_of_forall_eq_mul {R : Type*} [CommRing R] {f : Matrix ι ι R} (hf : IsLine f)
    {r : ι → R} {m : ι} (h : ∀ i j, f i j = r i * f m j) : r m = 1 := by
  rw [← mul_one (r m), ← hf.sum_mul_eq_one h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    conv_rhs => rw [h m i]
    ring

/-- Let one of the rows in `t` be nonzero. Where the row `m` is nonzero, all rows are multiples of
it, in a universal way. -/
theorem exists_rowOpens_chart (hF : IsUniversalLine z F) {t : Finset ι} {m : ι} (hm : m ∈ t) :
    ∃ (A : Scheme.{u}) (v : A ⟶ (rowOpens F t).toScheme) (r : ι → Γ(A, ⊤)), IsOpenImmersion v ∧
      (∀ i j, F.map (v ≫ (rowOpens F t).ι).appTop.hom i j =
        r i * F.map (v ≫ (rowOpens F t).ι).appTop.hom m j) ∧
      (∀ x, x ∈ Set.range v ↔ ∃ j, x.1 ∈ Z.basicOpen (F m j)) ∧
      ∀ {T : Scheme.{u}} (g : T ⟶ (rowOpens F t).toScheme) (s : ι → Γ(T, ⊤)),
        (∀ i j, F.map (g ≫ (rowOpens F t).ι).appTop.hom i j =
          s i * F.map (g ≫ (rowOpens F t).ι).appTop.hom m j) →
            ∃ l : T ⟶ A, l ≫ v = g ∧ ∀ i, l.appTop (r i) = s i := by
  classical
  obtain ⟨φ, r, h₁, h₂, h₃, -, h₅⟩ := hF.exists_chart m
  have h₆ : Set.range φ ⊆ Set.range (rowOpens F t).ι := by
    rw [Scheme.Opens.range_ι]
    exact fun x hx => mem_rowOpens.2 ⟨m, hm, (h₃ x).1 hx⟩
  have h₇ := IsOpenImmersion.lift_fac (rowOpens F t).ι φ h₆
  have h₈ (x : rowOpens F t) : x ∈ Set.range (IsOpenImmersion.lift (rowOpens F t).ι φ h₆) ↔
      ∃ j, x.1 ∈ Z.basicOpen (F m j) := by
    rw [← h₃]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, congr($h₇ y).symm⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, (rowOpens F t).ι.isOpenEmbedding.injective ((congr($h₇ y)).trans hy)⟩
  have h₉ (i j : ι) :
      F.map (IsOpenImmersion.lift (rowOpens F t).ι φ h₆ ≫ (rowOpens F t).ι).appTop.hom i j =
        r i * F.map (IsOpenImmersion.lift (rowOpens F t).ι φ h₆ ≫
          (rowOpens F t).ι).appTop.hom m j := by
    rw [h₇]
    exact h₅ i j
  refine ⟨_, IsOpenImmersion.lift (rowOpens F t).ι φ h₆, r, inferInstance, h₉, h₈, ?_⟩
  intro T g s hs
  have hF' := hF.isLine.map (g ≫ (rowOpens F t).ι).appTop.hom
  have hg : Set.range g ⊆ Set.range (IsOpenImmersion.lift (rowOpens F t).ι φ h₆) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨j, hj⟩ := exists_mem_basicOpen_of_sum_mul_eq_one (hF'.sum_mul_eq_one hs) x
    refine (h₈ _).2 ⟨j, ?_⟩
    rwa [map_apply, ← Scheme.preimage_basicOpen_top] at hj
  obtain ⟨l, rfl⟩ : ∃ l, l ≫ IsOpenImmersion.lift (rowOpens F t).ι φ h₆ = g :=
    ⟨_, IsOpenImmersion.lift_fac _ g hg⟩
  refine ⟨l, rfl, fun i => congrFun (hF'.eq_of_forall_eq_mul (r := fun i => l.appTop (r i))
    (fun i j => ?_) hs) i⟩
  rw [Category.assoc, Scheme.Hom.comp_appTop]
  exact (congrArg l.appTop (h₉ i j)).trans (map_mul _ _ _)

variable [DecidableEq ι]

/-- The quotient of the coordinates `a` and `b` of a line is a point of the projective line. -/
theorem exists_rowOpens_hom (hF : IsUniversalLine z F) {p : P ⟶ S} (L : ProjectiveLine p)
    (a b : ι) : ∃ ρ : (rowOpens F {a, b}).toScheme ⟶ P, ρ ≫ p = (rowOpens F {a, b}).ι ≫ z ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ (rowOpens F {a, b}).toScheme) (r : ι → Γ(T, ⊤)),
        (∀ i j, F.map (t ≫ (rowOpens F {a, b}).ι).appTop.hom i j =
          r i * F.map (t ≫ (rowOpens F {a, b}).ι).appTop.hom a j) →
            t ≫ ρ = affinePoint (t ≫ (rowOpens F {a, b}).ι ≫ z) (r b) ≫ L.z) ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ (rowOpens F {a, b}).toScheme) (r : ι → Γ(T, ⊤)),
        (∀ i j, F.map (t ≫ (rowOpens F {a, b}).ι).appTop.hom i j =
          r i * F.map (t ≫ (rowOpens F {a, b}).ι).appTop.hom b j) →
            t ≫ ρ = affinePoint (t ≫ (rowOpens F {a, b}).ι ≫ z) (r a) ≫ L.w := by
  obtain ⟨A, u, r, hu, hr, hu', hu''⟩ := exists_rowOpens_chart hF (t := {a, b}) (m := a) (by simp)
  obtain ⟨B, v, s, hv, hs, hv', hv''⟩ := exists_rowOpens_chart hF (t := {a, b}) (m := b) (by simp)
  have huv : Set.range u ∪ Set.range v = Set.univ := Set.eq_univ_of_forall fun x => by
    obtain ⟨m, hm, h⟩ := mem_rowOpens.1 x.2
    obtain rfl | rfl : m = a ∨ m = b := by simpa using hm
    · exact Or.inl ((hu' x).2 h)
    · exact Or.inr ((hv' x).2 h)
  obtain ⟨ρ, h₁, h₂⟩ := exists_glue huv
    (affinePoint (u ≫ (rowOpens F {a, b}).ι ≫ z) (r b) ≫ L.z)
    (affinePoint (v ≫ (rowOpens F {a, b}).ι ≫ z) (s a) ≫ L.w) fun {W} α β h => by
      have hF' := hF.isLine.map ((α ≫ u) ≫ (rowOpens F {a, b}).ι).appTop.hom
      have e₁ (i j) : F.map ((α ≫ u) ≫ (rowOpens F {a, b}).ι).appTop.hom i j = α.appTop (r i) *
          F.map ((α ≫ u) ≫ (rowOpens F {a, b}).ι).appTop.hom a j := by
        rw [Category.assoc, Scheme.Hom.comp_appTop]
        exact (congrArg α.appTop (hr i j)).trans (map_mul _ _ _)
      have e₂ (i j) : F.map ((α ≫ u) ≫ (rowOpens F {a, b}).ι).appTop.hom i j = β.appTop (s i) *
          F.map ((α ≫ u) ≫ (rowOpens F {a, b}).ι).appTop.hom b j := by
        rw [h, Category.assoc, Scheme.Hom.comp_appTop]
        exact (congrArg β.appTop (hs i j)).trans (map_mul _ _ _)
      have e₃ := congrFun (hF'.eq_of_forall_eq_mul e₁
        (r' := fun i => β.appTop (s i) * α.appTop (r b)) fun i j => by
          rw [e₂, e₁ b, mul_assoc]) a
      rw [reassoc_of% comp_affinePoint, reassoc_of% comp_affinePoint, reassoc_of% h, L.eq_iff,
        mul_comm, ← e₃]
      exact hF'.eq_one_of_forall_eq_mul e₁
  refine ⟨ρ, hom_ext_of_range_union huv ?_ ?_, fun t r' hr' => ?_, fun t r' hr' => ?_⟩
  · rw [reassoc_of% h₁, L.z_comp, AffineSpace.homOfVector_over]
  · rw [reassoc_of% h₂, L.w_comp, AffineSpace.homOfVector_over]
  · obtain ⟨l, rfl, hl⟩ := hu'' t r' hr'
    rw [Category.assoc, h₁, reassoc_of% comp_affinePoint, hl, Category.assoc]
  · obtain ⟨l, rfl, hl⟩ := hv'' t r' hr'
    rw [Category.assoc, h₂, reassoc_of% comp_affinePoint, hl, Category.assoc]

end

attribute [local instance] HasDerivedCategory.standard

open AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [IsAlgClosed k]

/-- The scheme of lines in a free module of rank two has the cohomology of the projective line. -/
theorem ProjectiveLine.IsSlope.isIso_constantUnit (hℓ : (ℓ : k) ≠ 0) {S X P : Scheme.{u}}
    (s : S ⟶ Spec (.of k)) {f : P ⟶ S} {L : ProjectiveLine f} {q : X ⟶ S}
    {h : Matrix (Fin 2) (Fin 2) Γ(X, ⊤)} (hq : IsUniversalLine q h) {π : X ⟶ P} (w : π ≫ f = q)
    (hπ : L.IsSlope q (h 0 0) (h 0 1) (h 1 0) (h 1 1) π)
    (hπ' : L.symm.IsSlope q (h 1 1) (h 1 0) (h 0 1) (h 0 0) π) : IsIso (constantUnit ℓ π) := by
  refine isIso_of_forall_exists _ fun x => ?_
  obtain hx | hx : x ∈ Set.range L.z ∪ Set.range L.w := L.range_union ▸ Set.mem_univ x
  · obtain ⟨e, sq⟩ := hπ.exists_isPullback hq w
    exact ⟨_, L.z, inferInstance, hx, (isIso_map_constantUnit_iff sq).2
      (isIso_constantUnit_line hℓ (𝔸(PUnit.{u + 1}; S) ↘ S ≫ s))⟩
  · obtain ⟨e, sq⟩ := ProjectiveLine.IsSlope.exists_isPullback hq.submatrix (L := L.symm) hπ' w
    exact ⟨_, L.w, inferInstance, hx, (isIso_map_constantUnit_iff sq).2
      (isIso_constantUnit_line hℓ (𝔸(PUnit.{u + 1}; S) ↘ S ≫ s))⟩

/-- A line in the plane of two coordinates. -/
theorem IsLine.mul_mul_transpose_apply {R : Type*} [CommRing R] {ι : Type*} {V : Matrix ι (Fin 2) R}
    {g : Matrix (Fin 2) (Fin 2) R} (hg : IsLine g) {r : R} {m : Fin 2} (h : IsUnit (g m m))
    (h' : ∀ n, n ≠ m → g n m = r * g m m) {a : ι} (ha : ∀ p, V a p = if p = m then 1 else 0)
    (i j : ι) : (V * g * V.transpose) i j =
      (∑ p, V i p * if p = m then 1 else r) * (V * g * V.transpose) a j := by
  have h₀ (p q) : g p q = (if p = m then 1 else r) * g m q := by
    split_ifs with hp
    · rw [hp, one_mul]
    · refine h.mul_right_cancel ?_
      rw [hg.hasRankLEOne p m q m, h' p hp]
      ring
  have h₁ (i j) : (V * g * V.transpose) i j =
      (∑ p, V i p * if p = m then 1 else r) * ∑ q, g m q * V j q := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by
      rw [h₀ p q, Matrix.transpose_apply]
      ring
  have h₂ : (∑ p, V a p * if p = m then 1 else r) = 1 := by
    simp only [ha, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [h₁ i j, h₁ a j, h₂, one_mul]

/-- Where one of the coordinates `a` and `b` is not zero, there is a class of degree two that is not
zero on the lines in a plane. -/
theorem exists_class_rowOpens {ι : Type} [Fintype ι] [DecidableEq ι] (hℓ : (ℓ : k) ≠ 0)
    {Z : Scheme.{u}} {z : Z ⟶ Spec (.of k)} {F : Matrix ι ι Γ(Z, ⊤)} (hF : IsUniversalLine z F)
    {a b : ι} (hab : a ≠ b) :
    ∃ (c : ShiftedHom (constant ℓ (rowOpens F {a, b}).toScheme) (constant ℓ _) (2 : ℤ))
      (T : Scheme.{u}) (x : T ⟶ (rowOpens F {a, b}).toScheme) (g : Matrix (Fin 2) (Fin 2) Γ(T, ⊤))
      (v : Matrix ι (Fin 2) k) (w : Matrix (Fin 2) ι k), IsLine g ∧ w * v = 1 ∧
      F.map (x ≫ (rowOpens F {a, b}).ι).appTop.hom =
        v.map ((Scheme.ΓSpecIso (.of k)).inv ≫ (x ≫ (rowOpens F {a, b}).ι ≫ z).appTop).hom * g *
          w.map ((Scheme.ΓSpecIso (.of k)).inv ≫ (x ≫ (rowOpens F {a, b}).ι ≫ z).appTop).hom ∧
      pullbackClass x c ≠ 0 := by
  obtain ⟨P, f, ⟨L⟩⟩ := exists_projectiveLine (Spec (.of k))
  obtain ⟨c, hc⟩ := exists_isClassBasis hℓ L
  obtain ⟨ρ, hρf, hρ, hρ'⟩ := exists_rowOpens_hom hF L a b
  obtain ⟨T, q, G, -, -, hG⟩ := exists_isUniversalLine (Fin 2) (Spec (.of k))
  let V (R : Type u) [CommRing R] : Matrix ι (Fin 2) R :=
    .of fun i j => if i = ![a, b] j then 1 else 0
  have hV (R : Type u) [CommRing R] : (V R).transpose * V R = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [V, Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    fin_cases i <;> fin_cases j <;> simp [hab, hab.symm]
  have hV' {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R') : (V R).map φ = V R' := by
    ext i j
    simp [V, apply_ite φ]
  have hl : IsLine (V Γ(T, ⊤) * G * (V Γ(T, ⊤)).transpose) :=
    hG.isLine.of_mul_eq (by rw [Matrix.mul_assoc, hV, Matrix.mul_one])
  obtain ⟨x, ⟨hx, hx'⟩, -⟩ := hF.existsUnique q hl
  have hx'' : Set.range x ⊆ Set.range (rowOpens F {a, b}).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    obtain ⟨i, hi⟩ := exists_mem_basicOpen_of_sum_mul_eq_one (x := 1)
      ((Finset.sum_congr rfl fun i _ => one_mul _).trans hl.trace_eq) t
    refine mem_rowOpens.2 ⟨i, ?_, i, ?_⟩
    · by_contra hi'
      obtain ⟨h₁, h₂⟩ : i ≠ a ∧ i ≠ b := by simpa using hi'
      have h₃ : (V Γ(T, ⊤) * G * (V Γ(T, ⊤)).transpose).diag i = 0 := by
        simp [V, Matrix.mul_apply, h₁, h₂]
      rw [h₃, Scheme.basicOpen_zero] at hi
      exact hi
    · rw [← hx'] at hi
      exact (Scheme.preimage_basicOpen_top x (F i i)).ge hi
  obtain ⟨y, rfl⟩ : ∃ y, y ≫ (rowOpens F {a, b}).ι = x :=
    ⟨_, IsOpenImmersion.lift_fac (rowOpens F {a, b}).ι x hx''⟩
  refine ⟨pullbackClass ρ c, T, y, G, V k, (V k).transpose, hG.isLine, hV k, ?_, ?_⟩
  · rw [Matrix.transpose_map, hV', hx']
  · rw [pullbackClass_comp]
    have hy {W : Scheme.{u}} (t : W ⟶ T) : F.map ((t ≫ y) ≫ (rowOpens F {a, b}).ι).appTop.hom =
        V Γ(W, ⊤) * G.map t.appTop.hom * (V Γ(W, ⊤)).transpose := by
      rw [Category.assoc]
      refine (map_map_appTop F _ t).symm.trans ?_
      rw [hx', Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hV']
    have hz {W : Scheme.{u}} (t : W ⟶ T) (r : Γ(W, ⊤)) (h : IsUnit (t.appTop (G 0 0)))
        (h' : t.appTop (G 1 0) = r * t.appTop (G 0 0)) :
        t ≫ y ≫ ρ = affinePoint (t ≫ q) r ≫ L.z := by
      have h₁ := hρ (t ≫ y) _ fun i j => by
        rw [hy]
        exact (hG.isLine.map t.appTop.hom).mul_mul_transpose_apply (V := V _) (m := 0) h
          (by simpa [Fin.forall_fin_two] using h') (a := a)
          (by simp [V, Fin.forall_fin_two, hab]) i j
      simpa [V, hab, hab.symm, ← hx] using h₁
    have hw {W : Scheme.{u}} (t : W ⟶ T) (r : Γ(W, ⊤)) (h : IsUnit (t.appTop (G 1 1)))
        (h' : t.appTop (G 0 1) = r * t.appTop (G 1 1)) :
        t ≫ y ≫ ρ = affinePoint (t ≫ q) r ≫ L.w := by
      have h₁ := hρ' (t ≫ y) _ fun i j => by
        rw [hy]
        exact (hG.isLine.map t.appTop.hom).mul_mul_transpose_apply (V := V _) (m := 1) h
          (by simpa [Fin.forall_fin_two] using h') (a := b)
          (by simp [V, Fin.forall_fin_two, hab.symm]) i j
      simpa [V, hab, hab.symm, ← hx] using h₁
    obtain ⟨h₁, h₂⟩ := isLine_fin_two_iff.1 hG.isLine
    have : IsIso (constantUnit ℓ (y ≫ ρ)) := ProjectiveLine.IsSlope.isIso_constantUnit hℓ (𝟙 _) hG
      (by rw [Category.assoc, hρf, ← Category.assoc, hx]) (ProjectiveLine.isSlope_aux h₁ h₂ hz hw)
      (ProjectiveLine.isSlope_aux ((add_comm _ _).trans h₁)
        ((mul_comm _ _).trans (h₂.trans (mul_comm _ _))) hw hz)
    rw [← pullbackClass_zero, (bijective_pullbackClass (m := 2) (y ≫ ρ)).1.ne_iff]
    exact fun h => (hc (𝟙 _) f (𝟙 P) (IsPullback.of_horiz_isIso ⟨by simp⟩)).ne_zero <| by
      rw [h, pullbackClass_zero]

end ComparisonTheorems.GeometricCanonicalBasis
