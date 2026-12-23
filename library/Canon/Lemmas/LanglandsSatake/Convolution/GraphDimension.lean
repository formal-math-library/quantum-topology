/-
The dimensions of the parts of the graph ambients and their parity along the maps of graphs.
-/
import Canon.Lemmas.LanglandsSatake.Convolution.ProductDimension
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothPairDimension
import Canon.Lemmas.LanglandsStatement.Satake.AmbientCharts
import Canon.LanglandsSatake.CodimensionClasses

/-!
# Dimensions of the graph ambients

The subspaces of dimension `d` of an `S`-dimensional window form a Grassmannian of dimension
`d (S - d)`. Composing a graph of dimension `d'` with one of dimension `d` gives one of dimension
`d' + d - |middle window|`, and the windows have even dimensions. So the relative dimensions of
the composition and of the action of graphs are even on every part of constant dimensions.

## Main results

* `LanglandsSatake.mem_dimensionLocus_graphAmbient`
* `LanglandsSatake.even_relativeDimension_graphComp`, `LanglandsSatake.even_relativeDimension_graphAct`
* `LanglandsSatake.even_of_mem_codimensionLocus_graphComp`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement ClassicalLanglands
  TopologicalSpace Grassmannian

open scoped Matrix

universe u v

namespace LanglandsSatake

section Factor

variable {K : Type u} [Field K] {ι κ ν : Type u} [Fintype ι] [Fintype κ] [Fintype ν]

variable (K ι) in
/-- The union of the Grassmannians is smooth. -/
theorem smooth_latticeFactor : Smooth (latticeFactor K ι).hom := by
  have := isZariskiLocalAtSource_smooth.{u}
  exact IsZariskiLocalAtSource.sigmaDesc (P := @Smooth.{u}) fun d =>
    Grassmannian.smooth_toBase K ι d

/-- The subspaces of dimension `d` form the part of dimension `d (S - d)`. -/
theorem mem_dimensionLocus_latticeFactor (d : Fin (Fintype.card ι + 1))
    (z : Grassmannian.scheme K ι d) : latticeFactorι K ι d z ∈
      dimensionLocus (latticeFactor K ι) ((d : ℕ) * (Fintype.card ι - d)) := by
  classical
  obtain ⟨J, hJz⟩ := Opens.mem_iSup.1
    ((iSup_basicOpen_coordinate K ι d).ge (Opens.mem_top z))
  have hinj : Function.Injective J := by
    intro a b hab
    by_contra ne
    refine hJz ?_
    have h0 : coordinate (k := K) J = 0 := Subtype.ext (by
      rw [coe_coordinate, minorInAmbient,
        Matrix.det_zero_of_column_eq ne (fun i => by simp [hab]), map_zero]
      rfl)
    rw [h0]
    exact zero_mem _
  have hcard : Nat.card (ChartVariables J) = (d : ℕ) * (Fintype.card ι - d) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl]
    congr 2
    exact (Set.card_range_of_injective hinj).trans (Fintype.card_fin _)
  have := isOpenImmersion_latticeFactorChart K hinj
  rw [← hcard]
  refine mem_dimensionLocus_of_affineSpace_chart (latticeFactorChart K hinj) ?_
    ((latticeFactorι_mem_range_chart K hinj z).2 hJz)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (latticeFactorι_hom K ι d)).trans ?_)
  exact Grassmannian.point_toBase _ _ _ _

/-- The graphs of dimension `d` form the part of dimension `d (S - d)`. -/
theorem mem_dimensionLocus_graphFactor {x : (graphFactor K ι κ).left}
    {d : Fin (Fintype.card (ι ⊕ κ) + 1)} {z : Grassmannian.scheme K (ι ⊕ κ) d}
    (h : (graphFactorι K ι κ).left x = latticeFactorι K (ι ⊕ κ) d z) :
    x ∈ dimensionLocus (graphFactor K ι κ) ((d : ℕ) * (Fintype.card (ι ⊕ κ) - d)) := by
  have := isOpenImmersion_graphFactorι K ι κ
  refine preimage_dimensionLocus_le (graphFactorι K ι κ) _ ?_
  show (graphFactorι K ι κ).left x ∈ dimensionLocus (latticeFactor K (ι ⊕ κ)) _
  exact h ▸ mem_dimensionLocus_latticeFactor d z

/-- A point of the kernel of a right invertible matrix lies in the Grassmannian of the number of
its rows. -/
theorem exists_latticeFactorι_of_isPointOf {A : Type u} [CommRing A] [Algebra K A] {n : Type v}
    [Fintype n] [DecidableEq n] {P : Matrix n ι A} {T : Matrix ι n A} (hT : P * T = 1)
    {z : Spec (CommRingCat.of A) ⟶ (latticeFactor K ι).left}
    (hz : IsPointOf z (LinearMap.ker P.mulVecLin)) (p : PrimeSpectrum A) :
    ∃ (d : Fin (Fintype.card ι + 1)) (w : Grassmannian.scheme K ι d),
      z p = latticeFactorι K ι d w ∧ (d : ℕ) = Fintype.card n := by
  obtain ⟨d, φ, hφ, rfl⟩ := hz
  have : Nontrivial A := p.nontrivial
  exact ⟨d, φ.1 p, rfl, isLocallyPresented_unique (hφ ▸ (pointsEquiv K ι d A φ).2)
    (isLocallyPresented_ker_of_mul_eq_one hT)⟩

/-- The matrix of a graph has at least as many rows as the source has coordinates. -/
theorem GraphMatrix.card_le [DecidableEq ι] {A : Type u} [CommRing A] [Nontrivial A] {n : Type v}
    [Fintype n] [DecidableEq n] {r : Type*} [Fintype r] [DecidableEq r]
    (G : GraphMatrix A ι κ n r) : Fintype.card ι ≤ Fintype.card n := by
  refine card_le_of_injective A G.source.mulVecLin fun v w h => ?_
  have := congrArg (G.leftInv *ᵥ ·) h
  simpa [Matrix.mulVec_mulVec, G.leftInv_mul_source] using this

/-- The dimensions of a graph, a subspace and the image. -/
theorem exists_dimensions_imageHom (x : (graphFactor K ι κ ⨯ latticeFactor K ι).left) :
    ∃ (d e c : ℕ), d ≤ Fintype.card (ι ⊕ κ) ∧ e ≤ Fintype.card ι ∧ c ≤ Fintype.card κ ∧
      c + Fintype.card ι = d + e ∧
      (prod.fst : graphFactor K ι κ ⨯ latticeFactor K ι ⟶ _).left x ∈
        dimensionLocus (graphFactor K ι κ) (d * (Fintype.card (ι ⊕ κ) - d)) ∧
      (prod.snd : graphFactor K ι κ ⨯ latticeFactor K ι ⟶ _).left x ∈
        dimensionLocus (latticeFactor K ι) (e * (Fintype.card ι - e)) ∧
      (imageHom K ι κ).left x ∈ dimensionLocus (latticeFactor K κ) (c * (Fintype.card κ - c)) := by
  classical
  obtain ⟨A, j, _, ⟨p, rfl⟩, _, N, V, hN, hV⟩ := exists_nhd_isPointOf
    (prod.fst ≫ graphFactorι K ι κ) (prod.snd : graphFactor K ι κ ⨯ latticeFactor K ι ⟶ _) x
  obtain ⟨d, e, h⟩ := exists_away_matrices
    (z := j ≫ (prod.fst : graphFactor K ι κ ⨯ latticeFactor K ι ⟶ _).left)
    (by rwa [Category.assoc]) hV
  obtain ⟨g, hg, G, L, L', hL, hG, hV'⟩ := h p
  obtain ⟨q, rfl⟩ := exists_comap_eq p hg
  have : Nontrivial (Localization.Away g) := q.nontrivial
  let a : Spec (CommRingCat.of (Localization.Away g)) ⟶ (graphFactor K ι κ ⨯ latticeFactor K ι).left :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) ≫ j
  have h₁ : IsPointOf (a ≫ (prod.fst ≫ graphFactorι K ι κ).left)
      (LinearMap.ker G.matrix.mulVecLin) := by
    have := hN.map (Localization.Away g)
    rwa [hG, ← Category.assoc] at this
  have h₂ : IsPointOf (a ≫ (prod.snd : graphFactor K ι κ ⨯ latticeFactor K ι ⟶ _).left)
      (LinearMap.ker L.mulVecLin) := by
    have := hV.map (Localization.Away g)
    rwa [hV', ← Category.assoc] at this
  have h₃ := isPointOf_imageHom h₁ h₂
  rw [G.relationImage_ker] at h₃
  obtain ⟨T, hT⟩ := G.exists_image_mul_eq_one hL
  obtain ⟨d₁, w₁, e₁, f₁⟩ := exists_latticeFactorι_of_isPointOf G.matrix_mul_eq_one h₁ q
  obtain ⟨d₂, w₂, e₂, f₂⟩ := exists_latticeFactorι_of_isPointOf hL h₂ q
  obtain ⟨d₃, w₃, e₃, f₃⟩ := exists_latticeFactorι_of_isPointOf hT h₃ q
  have hle := G.card_le
  rw [Fintype.card_fin] at hle f₁ f₂
  have f₃' : (d₃ : ℕ) = e + (d - Fintype.card ι) :=
    f₃.trans (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin])
  refine ⟨d₁, d₂, d₃, Nat.lt_succ_iff.1 d₁.2, Nat.lt_succ_iff.1 d₂.2, Nat.lt_succ_iff.1 d₃.2,
    by omega, ?_, ?_, ?_⟩
  · exact mem_dimensionLocus_graphFactor e₁
  · have := mem_dimensionLocus_latticeFactor d₂ w₂
    rw [← e₂] at this
    exact this
  · have := mem_dimensionLocus_latticeFactor d₃ w₃
    rw [← e₃] at this
    exact this

/-- The dimensions of two graphs and their composite. -/
theorem exists_dimensions_compHom (x : (graphFactor K κ ν ⨯ graphFactor K ι κ).left) :
    ∃ (d' d c : ℕ), d' ≤ Fintype.card (κ ⊕ ν) ∧ d ≤ Fintype.card (ι ⊕ κ) ∧
      c ≤ Fintype.card (ι ⊕ ν) ∧ c + Fintype.card κ = d' + d ∧
      (prod.fst : graphFactor K κ ν ⨯ graphFactor K ι κ ⟶ _).left x ∈
        dimensionLocus (graphFactor K κ ν) (d' * (Fintype.card (κ ⊕ ν) - d')) ∧
      (prod.snd : graphFactor K κ ν ⨯ graphFactor K ι κ ⟶ _).left x ∈
        dimensionLocus (graphFactor K ι κ) (d * (Fintype.card (ι ⊕ κ) - d)) ∧
      (compHom K ι κ ν).left x ∈
        dimensionLocus (graphFactor K ι ν) (c * (Fintype.card (ι ⊕ ν) - c)) := by
  classical
  obtain ⟨A, j, _, ⟨p, rfl⟩, _, N', N, hN', hN⟩ := exists_nhd_isPointOf
    (prod.fst ≫ graphFactorι K κ ν) (prod.snd ≫ graphFactorι K ι κ) x
  obtain ⟨d', d, h⟩ := exists_away_graphMatrices
    (z' := j ≫ (prod.fst : graphFactor K κ ν ⨯ graphFactor K ι κ ⟶ _).left)
    (z := j ≫ (prod.snd : graphFactor K κ ν ⨯ graphFactor K ι κ ⟶ _).left)
    (by rwa [Category.assoc]) (by rwa [Category.assoc])
  obtain ⟨g, hg, G', G, hG', hG⟩ := h p
  obtain ⟨q, rfl⟩ := exists_comap_eq p hg
  have : Nontrivial (Localization.Away g) := q.nontrivial
  let a : Spec (CommRingCat.of (Localization.Away g)) ⟶
      (graphFactor K κ ν ⨯ graphFactor K ι κ).left :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) ≫ j
  have h₁ : IsPointOf (a ≫ (prod.fst ≫ graphFactorι K κ ν).left)
      (LinearMap.ker G'.matrix.mulVecLin) := by
    have := hN'.map (Localization.Away g)
    rwa [hG', ← Category.assoc] at this
  have h₂ : IsPointOf (a ≫ (prod.snd ≫ graphFactorι K ι κ).left)
      (LinearMap.ker G.matrix.mulVecLin) := by
    have := hN.map (Localization.Away g)
    rwa [hG, ← Category.assoc] at this
  have h₃ := isPointOf_compHom h₁ h₂
  rw [G'.relationComp_ker] at h₃
  obtain ⟨d₁, w₁, e₁, f₁⟩ := exists_latticeFactorι_of_isPointOf G'.matrix_mul_eq_one h₁ q
  obtain ⟨d₂, w₂, e₂, f₂⟩ := exists_latticeFactorι_of_isPointOf G.matrix_mul_eq_one h₂ q
  obtain ⟨d₃, w₃, e₃, f₃⟩ :=
    exists_latticeFactorι_of_isPointOf (G'.comp G).matrix_mul_eq_one h₃ q
  have hle := G'.card_le
  rw [Fintype.card_fin] at hle f₁ f₂
  have f₃' : (d₃ : ℕ) = d + (d' - Fintype.card κ) :=
    f₃.trans (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin])
  exact ⟨d₁, d₂, d₃, Nat.lt_succ_iff.1 d₁.2, Nat.lt_succ_iff.1 d₂.2, Nat.lt_succ_iff.1 d₃.2,
    by omega, mem_dimensionLocus_graphFactor e₁, mem_dimensionLocus_graphFactor e₂,
    mem_dimensionLocus_graphFactor e₃⟩

omit [Fintype ι] [Fintype κ] [Fintype ν] in
/-- Equal maps over the base agree at a point. -/
theorem left_apply_congr {X Y : Over (Spec (CommRingCat.of K))} {f g : X ⟶ Y} (h : f = g)
    (x : X.left) : f.left x = g.left x := by
  rw [h]

/-- With an even number of coordinates the dimension of a Grassmannian has the parity of the
dimension of its subspaces. -/
theorem even_mul_sub_iff {d S : ℕ} (hd : d ≤ S) (hS : Even S) :
    Even (d * (S - d)) ↔ Even d := by
  rw [Nat.even_mul, Nat.even_sub hd]
  simp [hS]

end Factor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The windows have even dimensions. -/
theorem even_card_slots (j : Fin ρ.count) (a : ℕ) : Even (Fintype.card (ρ.Slots j a)) :=
  ⟨ρ.size j * a, by simp [two_mul, mul_add]⟩

/-- The dimension of the graph ambient at a point with given dimensions of the graphs. -/
theorem mem_dimensionLocus_graphAmbient (a b : ℕ) {x : (graphAmbient ρ a b).left}
    (n : Fin ρ.count → ℕ)
    (h : ∀ j, (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j b)) j).left x ∈
      dimensionLocus (graphFactor k (ρ.Slots j a) (ρ.Slots j b)) (n j)) :
    x ∈ dimensionLocus (graphAmbient ρ a b) (∑ j, n j) :=
  mem_dimensionLocus_pi (X := fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j b)) n h

/-- The dimension of the lattice ambient at a point with given dimensions of the subspaces. -/
theorem mem_dimensionLocus_latticeAmbient (a : ℕ) {x : (ρ.latticeAmbient a k).left}
    (n : Fin ρ.count → ℕ)
    (h : ∀ j, (Pi.π (fun j => latticeFactor k (ρ.Slots j a)) j).left x ∈
      dimensionLocus (latticeFactor k (ρ.Slots j a)) (n j)) :
    x ∈ dimensionLocus (ρ.latticeAmbient a k) (∑ j, n j) :=
  mem_dimensionLocus_pi (X := fun j => latticeFactor k (ρ.Slots j a)) n h

/-- **On every part of constant dimensions the composition of graphs has even relative
dimension.** -/
theorem even_relativeDimension_graphComp (a b c : ℕ) {p : ℕ × ℕ}
    {x : (graphAmbient ρ b c ⨯ graphAmbient ρ a b).left}
    (hx : x ∈ dimensionPairLocus (graphComp ρ a b c) p) : Even (p.1 - p.2) := by
  have hsm := smooth_prod_hom (smooth_graphAmbient ρ b c) (smooth_graphAmbient ρ a b)
  have := smooth_graphComp ρ a b c
  have hle := le_of_mem_dimensionPairLocus (graphComp ρ a b c) hx
  let xj (j : Fin ρ.count) : (graphFactor k (ρ.Slots j b) (ρ.Slots j c) ⨯
      graphFactor k (ρ.Slots j a) (ρ.Slots j b)).left :=
    (prod.map (Pi.π (fun j => graphFactor k (ρ.Slots j b) (ρ.Slots j c)) j)
      (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j b)) j)).left x
  choose d' d e hd' hd he hsum h₁ h₂ h₃ using fun j => exists_dimensions_compHom (xj j)
  let n' (j : Fin ρ.count) := d' j * (Fintype.card (ρ.Slots j b ⊕ ρ.Slots j c) - d' j)
  let n (j : Fin ρ.count) := d j * (Fintype.card (ρ.Slots j a ⊕ ρ.Slots j b) - d j)
  let m (j : Fin ρ.count) := e j * (Fintype.card (ρ.Slots j a ⊕ ρ.Slots j c) - e j)
  have hn' : (prod.fst : graphAmbient ρ b c ⨯ graphAmbient ρ a b ⟶ _).left x ∈
      dimensionLocus (graphAmbient ρ b c) (∑ j, n' j) :=
    mem_dimensionLocus_graphAmbient ρ b c n' fun j => by
      have := h₁ j
      exact Eq.subst (motive := fun y => y ∈ dimensionLocus _ _)
        (left_apply_congr (prod.map_fst
          (Pi.π (fun j => graphFactor k (ρ.Slots j b) (ρ.Slots j c)) j)
          (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j b)) j)) x) this
  have hn : (prod.snd : graphAmbient ρ b c ⨯ graphAmbient ρ a b ⟶ _).left x ∈
      dimensionLocus (graphAmbient ρ a b) (∑ j, n j) :=
    mem_dimensionLocus_graphAmbient ρ a b n fun j => by
      have := h₂ j
      exact Eq.subst (motive := fun y => y ∈ dimensionLocus _ _)
        (left_apply_congr (prod.map_snd
          (Pi.π (fun j => graphFactor k (ρ.Slots j b) (ρ.Slots j c)) j)
          (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j b)) j)) x) this
  have hm : (graphComp ρ a b c).left x ∈ dimensionLocus (graphAmbient ρ a c) (∑ j, m j) :=
    mem_dimensionLocus_graphAmbient ρ a c m fun j => by
      have := h₃ j
      have e : prod.map (Pi.π (fun j => graphFactor k (ρ.Slots j b) (ρ.Slots j c)) j)
          (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j b)) j) ≫
            compHom k (ρ.Slots j a) (ρ.Slots j b) (ρ.Slots j c) =
          graphComp ρ a b c ≫ Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j c)) j :=
        (Pi.lift_π (fun j => prod.map
          (Pi.π (fun j => graphFactor k (ρ.Slots j b) (ρ.Slots j c)) j)
          (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j b)) j) ≫
            compHom k (ρ.Slots j a) (ρ.Slots j b) (ρ.Slots j c)) j).symm
      exact Eq.subst (motive := fun y => y ∈ dimensionLocus _ _)
        (left_apply_congr e x) this
  rw [Nat.even_sub hle, dimensionLocus_unique hx.1 (mem_dimensionLocus_prod hn' hn),
    dimensionLocus_unique hx.2 hm]
  have h : Even (∑ j, (n' j + n j + m j)) := Finset.even_sum _ fun j _ => by
    have hS := fun x y => (even_card_slots ρ j x).add (even_card_slots ρ j y)
    simp only [← Fintype.card_sum] at hS
    rw [Nat.even_add, Nat.even_add, even_mul_sub_iff (hd' j) (hS b c),
      even_mul_sub_iff (hd j) (hS a b), even_mul_sub_iff (he j) (hS a c), ← Nat.even_add,
      ← hsum j, Nat.even_add]
    simp
  simp only [Finset.sum_add_distrib] at h
  exact Nat.even_add.1 h

/-- **On every part of constant dimensions the action of graphs has even relative dimension.** -/
theorem even_relativeDimension_graphAct (a b : ℕ) {p : ℕ × ℕ}
    {x : (graphAmbient ρ a b ⨯ ρ.latticeAmbient a k).left}
    (hx : x ∈ dimensionPairLocus (graphAct ρ a b) p) : Even (p.1 - p.2) := by
  have hsm := smooth_prod_hom (smooth_graphAmbient ρ a b) (ρ.smooth_latticeAmbient a k)
  have := smooth_graphAct ρ a b
  have hle := le_of_mem_dimensionPairLocus (graphAct ρ a b) hx
  let xj (j : Fin ρ.count) : (graphFactor k (ρ.Slots j a) (ρ.Slots j b) ⨯
      latticeFactor k (ρ.Slots j a)).left :=
    (prod.map (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j b)) j)
      (Pi.π (fun j => latticeFactor k (ρ.Slots j a)) j)).left x
  choose d e c hd he hc hsum h₁ h₂ h₃ using fun j => exists_dimensions_imageHom (xj j)
  let n (j : Fin ρ.count) := d j * (Fintype.card (ρ.Slots j a ⊕ ρ.Slots j b) - d j)
  let l (j : Fin ρ.count) := e j * (Fintype.card (ρ.Slots j a) - e j)
  let m (j : Fin ρ.count) := c j * (Fintype.card (ρ.Slots j b) - c j)
  have hn : (prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left x ∈
      dimensionLocus (graphAmbient ρ a b) (∑ j, n j) :=
    mem_dimensionLocus_graphAmbient ρ a b n fun j => by
      have := h₁ j
      exact Eq.subst (motive := fun y => y ∈ dimensionLocus _ _)
        (left_apply_congr (prod.map_fst
          (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j b)) j)
          (Pi.π (fun j => latticeFactor k (ρ.Slots j a)) j)) x) this
  have hl : (prod.snd : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left x ∈
      dimensionLocus (ρ.latticeAmbient a k) (∑ j, l j) :=
    mem_dimensionLocus_latticeAmbient ρ a l fun j => by
      have := h₂ j
      exact Eq.subst (motive := fun y => y ∈ dimensionLocus _ _)
        (left_apply_congr (prod.map_snd
          (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j b)) j)
          (Pi.π (fun j => latticeFactor k (ρ.Slots j a)) j)) x) this
  have hm : (graphAct ρ a b).left x ∈ dimensionLocus (ρ.latticeAmbient b k) (∑ j, m j) :=
    mem_dimensionLocus_latticeAmbient ρ b m fun j => by
      have := h₃ j
      have e : prod.map (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j b)) j)
          (Pi.π (fun j => latticeFactor k (ρ.Slots j a)) j) ≫
            imageHom k (ρ.Slots j a) (ρ.Slots j b) =
          graphAct ρ a b ≫ Pi.π (fun j => latticeFactor k (ρ.Slots j b)) j :=
        (Pi.lift_π (fun j => prod.map
          (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j b)) j)
          (Pi.π (fun j => latticeFactor k (ρ.Slots j a)) j) ≫
            imageHom k (ρ.Slots j a) (ρ.Slots j b)) j).symm
      exact Eq.subst (motive := fun y => y ∈ dimensionLocus _ _)
        (left_apply_congr e x) this
  rw [Nat.even_sub hle, dimensionLocus_unique hx.1 (mem_dimensionLocus_prod hn hl),
    dimensionLocus_unique hx.2 hm]
  have h : Even (∑ j, (n j + l j + m j)) := Finset.even_sum _ fun j _ => by
    have hS := (even_card_slots ρ j a).add (even_card_slots ρ j b)
    rw [← Fintype.card_sum] at hS
    rw [Nat.even_add, Nat.even_add, even_mul_sub_iff (hd j) hS,
      even_mul_sub_iff (he j) (even_card_slots ρ j a),
      even_mul_sub_iff (hc j) (even_card_slots ρ j b), ← Nat.even_add, ← hsum j, Nat.even_add]
    simp
  simp only [Finset.sum_add_distrib] at h
  exact Nat.even_add.1 h

/-- The degrees of the classes along the composition of graphs are even when the shift is. -/
theorem even_of_mem_codimensionLocus_graphComp (a b c : ℕ) {δ n : ℕ} (hδ : Even δ)
    {x : (graphAmbient ρ b c ⨯ graphAmbient ρ a b).left}
    (hx : x ∈ haveI := smooth_prod_hom (smooth_graphAmbient ρ b c) (smooth_graphAmbient ρ a b)
      codimensionLocus (graphComp ρ a b c) δ n) : Even n := by
  have hsm := smooth_prod_hom (smooth_graphAmbient ρ b c) (smooth_graphAmbient ρ a b)
  obtain ⟨p, hp⟩ := Opens.mem_iSup.1 hx
  obtain ⟨e, hp⟩ := Opens.mem_iSup.1 hp
  have h := even_relativeDimension_graphComp ρ a b c hp
  rw [e, Nat.add_sub_cancel_left] at h
  exact (Nat.even_add.1 h).1 hδ

end LanglandsSatake
