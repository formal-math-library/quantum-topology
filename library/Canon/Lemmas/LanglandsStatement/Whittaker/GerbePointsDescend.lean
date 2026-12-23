import Canon.LanglandsStatement.SquareRootGerbe
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts
import Canon.Lemmas.RingTheory.InvertibleSubringDescent
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.RingTheory.FiniteType

/-!
# Points of the gerbe of square roots descend

If the points of a prestack over each algebra form an essentially small groupoid, so do those of
the gerbe of square roots of a line on it.  If its points descend to subalgebras of finite type,
two descended points map to a third and morphisms of descended points are determined by the
composites, the same holds for the gerbe: an invertible module and a pairing on it descend to any
subalgebra with enough elements.

## Main results

* `LanglandsStatement.essentiallySmall_fiber_squareRootGerbe`
* `LanglandsStatement.SquareRootPoint.exists_descended`,
  `LanglandsStatement.SquareRootPoint.exists_descended_pair`,
  `LanglandsStatement.SquareRootPoint.eq_of_comp_eq`: the three properties of descent.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace LanglandsStatement

open DerivedGeometry

section Algebra

variable {R A : Type u} [CommRing R] [CommRing A] {σ : R →+* A} {M N : Type u} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module A N]

/-- The images of generators under a semilinear map with spanning image generate. -/
theorem span_image_eq_top_of_semilinear {f : M →+ N} (hf : ∀ r x, f (r • x) = σ r • f x)
    (hspan : Submodule.span A (Set.range f) = ⊤) {s : Set M} (hs : Submodule.span R s = ⊤) :
    Submodule.span A (f '' s) = ⊤ := by
  refine top_unique (hspan ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ Submodule.span R s := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [hf]; exact Submodule.smul_mem _ _ hx

/-- A surjective semilinear map has spanning image. -/
theorem span_range_eq_top_of_surjective {f : M →+ N} (hf : Function.Surjective f) :
    Submodule.span A (Set.range f) = ⊤ := by
  rw [Set.range_eq_univ.2 hf, Submodule.span_univ]

end Algebra

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- A morphism of prestack points over an injective map of algebras has injective map of lines. -/
theorem StackLine.map_injective {a b : X.obj} (φ : a ⟶ b)
    (hφ : Function.Injective (X.p.map φ)) : Function.Injective (L.map φ) :=
  Module.Invertible.injective_of_semilinear (σ := (X.p.map φ).hom.toRingHom) hφ _ (L.map_smul φ)
    (L.span_range_map φ)

namespace SquareRootPoint

/-- A morphism over an injective map of algebras has injective map of roots. -/
theorem Hom.root_injective {P Q : SquareRootPoint L} (m : P ⟶ Q)
    (h : Function.Injective (X.p.map m.point)) : Function.Injective m.root :=
  Module.Invertible.injective_of_semilinear (σ := (X.p.map m.point).hom.toRingHom) h _
    m.root_smul m.span_range_root

/-- Morphisms into a point over a subalgebra are determined by their composites. -/
theorem eq_of_comp_eq {P : SquareRootPoint L}
    (hE : ∀ {a d : X.obj} (χ : d ⟶ P.point) (g g' : a ⟶ d), Function.Injective (X.p.map χ) →
      g ≫ χ = g' ≫ χ → g = g')
    {A D : SquareRootPoint L} (χ : D ⟶ P) (g g' : A ⟶ D)
    (hχ : Function.Injective (X.p.map χ.point)) (h : g ≫ χ = g' ≫ χ) : g = g' :=
  Hom.ext (hE χ.point g.point g'.point hχ (congrArg Hom.point h))
    (AddMonoidHom.ext fun x => χ.root_injective hχ
      (DFunLike.congr_fun (congrArg Hom.root h) x))

/-- A point of the gerbe descends along a descended point of the prestack, with two generating
families of its root. -/
theorem exists_descend_families (P : SquareRootPoint L) {d : X.obj} (χ : d ⟶ P.point)
    (hd : Algebra.FiniteType k (X.p.obj d))
    (T U : Finset P.root) (hT : Submodule.span (X.p.obj P.point) (T : Set P.root) = ⊤)
    (hU : Submodule.span (X.p.obj P.point) (U : Set P.root) = ⊤) :
    ∃ (Q : SquareRootPoint L) (μ : Q ⟶ P) (g : d ⟶ Q.point),
      Algebra.FiniteType k (X.p.obj Q.point) ∧ Function.Injective (X.p.map μ.point) ∧
        g ≫ μ.point = χ ∧ (T : Set P.root) ⊆ Set.range μ.root ∧
        (U : Set P.root) ⊆ Set.range μ.root ∧
        Submodule.span (X.p.obj Q.point) (μ.root ⁻¹' (T : Set P.root)) = ⊤ ∧
        Submodule.span (X.p.obj Q.point) (μ.root ⁻¹' (U : Set P.root)) = ⊤ := by
  classical
  obtain ⟨s, hs⟩ := Module.Invertible.exists_descend T U hT hU
  obtain ⟨Z, hZ⟩ := (Module.Finite.fg_top : (⊤ : Submodule (X.p.obj d) (L.module d)).FG)
  have hZ' := span_image_eq_top_of_semilinear (σ := (X.p.map χ).hom.toRingHom) (L.map_smul χ)
    (L.span_range_map χ) hZ
  -- the pairing in the generators
  have hc : ∀ p : T × T, ∃ c : Z → X.p.obj P.point,
      ∑ z : Z, c z • L.map χ z = P.square p.1 p.2 := fun p => by
    refine (Submodule.mem_span_range_iff_exists_fun _).1 ?_
    rw [show Set.range (fun z : Z => L.map χ z) = L.map χ '' (Z : Set (L.module d)) by
      rw [Set.image_eq_range]; rfl, hZ']
    exact Submodule.mem_top
  choose c hc using hc
  have he : ∀ z : Z, ∃ e : T × T → X.p.obj P.point,
      ∑ p : T × T, e p • P.square p.1 p.2 = L.map χ z := fun z => by
    refine (Submodule.mem_span_range_iff_exists_fun _).1 ?_
    have h : ∀ w, TensorProduct.lift P.square w ∈
        Submodule.span (X.p.obj P.point) (Set.range fun p : T × T => P.square p.1 p.2) := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        rw [lift.tmul]
        have hxy := Submodule.apply_mem_map₂ P.square (hT ▸ Submodule.mem_top (x := x))
          (hT ▸ Submodule.mem_top (x := y))
        rw [Submodule.map₂_span_span] at hxy
        refine Submodule.span_mono ?_ hxy
        rintro _ ⟨x, hx, y, hy, rfl⟩
        exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
      | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    obtain ⟨w, hw⟩ := P.square_surjective (L.map χ z)
    exact hw ▸ h w
  choose e he using he
  obtain ⟨G, hG⟩ := hd.out
  let s' : Finset (X.p.obj P.point) := G.image (X.p.map χ).hom ∪ s ∪
    Finset.univ.image (fun q : (T × T) × Z => c q.1 q.2) ∪
    Finset.univ.image (fun q : Z × (T × T) => e q.1 q.2)
  let S : Subalgebra k (X.p.obj P.point) := Algebra.adjoin k (s' : Set (X.p.obj P.point))
  have hGS : ∀ x : X.p.obj d, (X.p.map χ).hom x ∈ S := fun x => by
    have hx : (X.p.map χ).hom x ∈ (Algebra.adjoin k (G : Set (X.p.obj d))).map (X.p.map χ).hom :=
      ⟨x, hG ▸ Algebra.mem_top, rfl⟩
    rw [AlgHom.map_adjoin] at hx
    refine Algebra.adjoin_mono ?_ hx
    rintro _ ⟨y, hy, rfl⟩
    simp only [s', Finset.coe_union, Finset.coe_image]
    exact Or.inl (Or.inl (Or.inl ⟨y, hy, rfl⟩))
  obtain ⟨b, m, i, hm⟩ := X.exists_lift_iso d
    (CommAlgCat.ofHom ((X.p.map χ).hom.codRestrict S hGS) : X.p.obj d ⟶ CommAlgCat.of k S)
  obtain ⟨χ', hχ', hfac⟩ := X.exists_factor m χ (i.inv ≫ CommAlgCat.ofHom S.val) (by
    rw [hm, Category.assoc, Iso.hom_inv_id_assoc]
    rfl)
  let g : X.p.obj b →+* X.p.obj P.point := (X.p.map χ').hom.toRingHom
  have hg : Function.Injective g := by
    change Function.Injective (X.p.map χ').hom
    rw [hχ']
    exact Subtype.val_injective.comp (CommAlgCat.algEquivOfIso i).symm.injective
  have hmem : ∀ x ∈ (s' : Set (X.p.obj P.point)), x ∈ Set.range g := fun x hx => by
    refine ⟨i.hom.hom ⟨x, Algebra.subset_adjoin hx⟩, ?_⟩
    change (X.p.map χ').hom _ = x
    rw [hχ']
    exact congrArg Subtype.val ((CommAlgCat.algEquivOfIso i).symm_apply_apply _)
  have hbft : Algebra.FiniteType k (X.p.obj b) :=
    have : Algebra.FiniteType k S := (Subalgebra.fg_iff_finiteType _).mp ⟨s', rfl⟩
    Algebra.FiniteType.equiv this (CommAlgCat.algEquivOfIso i)
  obtain ⟨N', _, _, f, hN', hf, hfi, hTf, hUf, hTs, hUs⟩ := hs g hg fun x hx => hmem x (by
    simp only [s', Finset.coe_union]
    exact Or.inl (Or.inl (Or.inr hx)))
  -- the generators of the line below
  have hz : ∀ z : Z, L.map χ z = L.map χ' (L.map m z) := fun z => by rw [← L.map_comp, hfac]
  have hpT : ∀ p : T × T, P.square p.1 p.2 ∈ Set.range (L.map χ') := fun p => by
    choose c' hc' using fun z : Z => hmem (c p z) (by
      simp only [s', Finset.coe_union, Finset.coe_image]
      exact Or.inl (Or.inr ⟨(p, z), by simp, rfl⟩))
    refine ⟨∑ z : Z, c' z • L.map m z, ?_⟩
    rw [map_sum, ← hc]
    exact Finset.sum_congr rfl fun z _ => by
      rw [L.map_smul, hz, ← hc' z]
      rfl
  have hrange : ∀ x y : N', P.square (f x) (f y) ∈ Set.range (L.map χ') := fun x y => by
    have hx : x ∈ Submodule.span (X.p.obj b) (f ⁻¹' (T : Set P.root)) := hTs ▸ Submodule.mem_top
    have hy : y ∈ Submodule.span (X.p.obj b) (f ⁻¹' (T : Set P.root)) := hTs ▸ Submodule.mem_top
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y hx hy => exact hpT (⟨f x, hx⟩, ⟨f y, hy⟩)
    | zero_left y _ => exact ⟨0, by simp⟩
    | zero_right x _ => exact ⟨0, by simp⟩
    | add_left x x' y _ _ _ h h' =>
      obtain ⟨w, hw⟩ := h
      obtain ⟨w', hw'⟩ := h'
      exact ⟨w + w', by rw [map_add, map_add, map_add, LinearMap.add_apply, hw, hw']⟩
    | add_right x y y' _ _ _ h h' =>
      obtain ⟨w, hw⟩ := h
      obtain ⟨w', hw'⟩ := h'
      exact ⟨w + w', by rw [map_add, map_add, map_add, hw, hw']⟩
    | smul_left r x y _ _ h =>
      obtain ⟨w, hw⟩ := h
      exact ⟨r • w, by rw [L.map_smul, hf, LinearMap.map_smul₂, hw]; rfl⟩
    | smul_right r x y _ _ h =>
      obtain ⟨w, hw⟩ := h
      exact ⟨r • w, by rw [L.map_smul, hf, map_smul, hw]; rfl⟩
  choose B hB using hrange
  have hLi := StackLine.map_injective (L := L) χ' hg
  let root : ModuleCat.{u} (X.p.obj b) := ModuleCat.of (X.p.obj b) N'
  let sq : root →ₗ[X.p.obj b] root →ₗ[X.p.obj b] L.module b :=
    LinearMap.mk₂ (X.p.obj b) B
      (fun x x' y => hLi (by
        rw [map_add, hB, hB, hB, map_add, map_add, LinearMap.add_apply]))
      (fun r x y => hLi (by rw [L.map_smul, hB, hB, hf, LinearMap.map_smul₂]; rfl))
      (fun x y y' => hLi (by rw [map_add, hB, hB, hB, map_add, map_add]))
      fun r x y => hLi (by rw [L.map_smul, hB, hB, hf, map_smul]; rfl)
  have hsq : ∀ x y, L.map χ' (sq x y) = P.square (f x) (f y) := hB
  have hsurj : Function.Surjective (TensorProduct.lift sq) := by
    refine LinearMap.range_eq_top.1 (top_unique ?_)
    rw [← span_image_eq_top_of_semilinear (σ := (X.p.map m).hom.toRingHom) (L.map_smul m)
      (L.span_range_map m) hZ, Submodule.span_le]
    rintro _ ⟨z, hzZ, rfl⟩
    choose e' he' using fun p : T × T => hmem (e ⟨z, hzZ⟩ p) (by
      simp only [s', Finset.coe_union, Finset.coe_image]
      exact Or.inr ⟨(⟨z, hzZ⟩, p), by simp, rfl⟩)
    choose t ht using fun t : T => hTf t.2
    refine ⟨∑ p : T × T, e' p • (t p.1 ⊗ₜ t p.2), hLi ?_⟩
    rw [map_sum, map_sum, ← hz ⟨z, hzZ⟩, ← he ⟨z, hzZ⟩]
    exact Finset.sum_congr rfl fun p _ => by
      rw [map_smul, lift.tmul, L.map_smul, hsq, ht, ht, ← he' p]
      rfl
  exact ⟨⟨b, root, hN', sq, hsurj⟩,
    { point := χ'
      root := f
      root_smul := hf
      span_range_root := top_unique (hT ▸ Submodule.span_mono hTf)
      map_square := hsq }, m, hbft, hg, hfac, hTf, hUf, hTs, hUs⟩

/-- A morphism into a point factors through a descended point containing the images of generators
of its root. -/
theorem exists_lift_to_descended {P A Q : SquareRootPoint L} (φ : A ⟶ P) (μ : Q ⟶ P)
    (hμ : Function.Injective (X.p.map μ.point)) (g : A.point ⟶ Q.point)
    (hg : g ≫ μ.point = φ.point) {s : Set A.root}
    (hs : Submodule.span (X.p.obj A.point) s = ⊤) (hrange : φ.root '' s ⊆ Set.range μ.root)
    (hspan : Submodule.span (X.p.obj Q.point) (μ.root ⁻¹' (φ.root '' s)) = ⊤) :
    ∃ ν : A ⟶ Q, ν.point = g ∧ ν ≫ μ = φ := by
  have hmap : ∀ r : X.p.obj A.point,
      (X.p.map μ.point).hom ((X.p.map g).hom r) = (X.p.map φ.point).hom r := fun r => by
    rw [← hg, X.p.map_comp]; rfl
  have hex : ∀ x : A.root, ∃ y, μ.root y = φ.root x := fun x => by
    have hx : x ∈ Submodule.span (X.p.obj A.point) s := hs ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => exact hrange ⟨x, hx, rfl⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨v, hv⟩ := hx
      obtain ⟨w, hw⟩ := hy
      exact ⟨v + w, by rw [map_add, map_add, hv, hw]⟩
    | smul r x _ hx =>
      obtain ⟨v, hv⟩ := hx
      exact ⟨(X.p.map g).hom r • v, by rw [μ.root_smul, φ.root_smul, hv, hmap]⟩
  choose h hh using hex
  have hinj := μ.root_injective hμ
  let root : A.root →+ Q.root := AddMonoidHom.mk' h fun x y =>
    hinj (by rw [map_add, hh, hh, hh, map_add])
  have hroot : ∀ x, μ.root (root x) = φ.root x := hh
  refine ⟨⟨g, root, fun r x => hinj (by rw [hroot, μ.root_smul, hroot, φ.root_smul, hmap]), ?_,
    fun x y => StackLine.map_injective (L := L) μ.point hμ (by
      rw [← L.map_comp, hg, φ.map_square, μ.map_square, hroot, hroot])⟩, rfl, ?_⟩
  · refine top_unique (hspan ▸ Submodule.span_mono ?_)
    rintro y ⟨x, -, hy⟩
    exact ⟨x, hinj ((hroot x).trans hy)⟩
  · exact Hom.ext hg (AddMonoidHom.ext hroot)

/-- **A point of the gerbe descends** when the point of the prestack does. -/
theorem exists_descended (P : SquareRootPoint L)
    (hD : ∃ (a : X.obj) (φ : a ⟶ P.point),
      Algebra.FiniteType k (X.p.obj a) ∧ Function.Injective (X.p.map φ)) :
    ∃ (A : SquareRootPoint L) (φ : A ⟶ P),
      Algebra.FiniteType k (X.p.obj A.point) ∧ Function.Injective (X.p.map φ.point) := by
  obtain ⟨a, φ, hft, -⟩ := hD
  obtain ⟨T, hT⟩ := (Module.Finite.fg_top : (⊤ : Submodule (X.p.obj P.point) P.root).FG)
  obtain ⟨Q, μ, -, hQ, hμ, -⟩ := P.exists_descend_families φ hft T T hT hT
  exact ⟨Q, μ, hQ, hμ⟩

/-- **Two descended points of the gerbe map to a third** when those of the prestack do. -/
theorem exists_descended_pair (P : SquareRootPoint L)
    (hH : ∀ {a c : X.obj} (φ : a ⟶ P.point) (ψ : c ⟶ P.point),
      Algebra.FiniteType k (X.p.obj a) → Algebra.FiniteType k (X.p.obj c) →
      Function.Injective (X.p.map φ) → Function.Injective (X.p.map ψ) →
      ∃ (d : X.obj) (χ : d ⟶ P.point) (g : a ⟶ d) (h : c ⟶ d),
        Algebra.FiniteType k (X.p.obj d) ∧ Function.Injective (X.p.map χ) ∧
          g ≫ χ = φ ∧ h ≫ χ = ψ)
    {A C : SquareRootPoint L} (φ : A ⟶ P) (ψ : C ⟶ P)
    (hA : Algebra.FiniteType k (X.p.obj A.point)) (hC : Algebra.FiniteType k (X.p.obj C.point))
    (hφ : Function.Injective (X.p.map φ.point)) (hψ : Function.Injective (X.p.map ψ.point)) :
    ∃ (D : SquareRootPoint L) (χ : D ⟶ P) (g : A ⟶ D) (h : C ⟶ D),
      Algebra.FiniteType k (X.p.obj D.point) ∧ Function.Injective (X.p.map χ.point) ∧
        g ≫ χ = φ ∧ h ≫ χ = ψ := by
  classical
  obtain ⟨d, χ, g, h, hd, -, hg, hh⟩ := hH φ.point ψ.point hA hC hφ hψ
  obtain ⟨sA, hsA⟩ := (Module.Finite.fg_top : (⊤ : Submodule (X.p.obj A.point) A.root).FG)
  obtain ⟨sC, hsC⟩ := (Module.Finite.fg_top : (⊤ : Submodule (X.p.obj C.point) C.root).FG)
  obtain ⟨Q, μ, r, hQ, hμ, hr, hTr, hUr, hTs, hUs⟩ :=
    P.exists_descend_families χ hd (sA.image φ.root) (sC.image ψ.root)
      (by
        rw [Finset.coe_image]
        exact span_image_eq_top_of_semilinear (σ := (X.p.map φ.point).hom.toRingHom)
          φ.root_smul φ.span_range_root hsA)
      (by
        rw [Finset.coe_image]
        exact span_image_eq_top_of_semilinear (σ := (X.p.map ψ.point).hom.toRingHom)
          ψ.root_smul ψ.span_range_root hsC)
  rw [Finset.coe_image] at hTr hTs hUr hUs
  obtain ⟨g', -, hg'⟩ := exists_lift_to_descended φ μ hμ (g ≫ r)
    (by rw [Category.assoc, hr, hg]) hsA hTr hTs
  obtain ⟨h', -, hh'⟩ := exists_lift_to_descended ψ μ hμ (h ≫ r)
    (by rw [Category.assoc, hr, hh]) hsC hUr hUs
  exact ⟨Q, μ, g', h', hQ, hμ, hg', hh'⟩

end SquareRootPoint

/-- A standard finite module over the algebra of a point. -/
private abbrev quotientModule {a : X.obj} {n : ℕ}
    (K : Submodule (X.p.obj a) (Fin n → X.p.obj a)) : ModuleCat.{u} (X.p.obj a) :=
  ModuleCat.of _ ((Fin n → X.p.obj a) ⧸ K)

/-- The roots over a point form a small family up to isomorphism. -/
theorem SquareRootPoint.exists_small_roots (a : X.obj) :
    ∃ (ι : Type u) (Q : ι → SquareRootPoint L) (hQ : ∀ i, (Q i).point = a),
      ∀ (P : SquareRootPoint L) (φ : a ⟶ P.point) (ψ : P.point ⟶ a), φ ≫ ψ = 𝟙 a →
        ψ ≫ φ = 𝟙 P.point → ∃ (i : ι) (m : Q i ⟶ P), m.point = eqToHom (hQ i) ≫ φ := by
  classical
  let D : Type u := Σ (n : ℕ) (K : Submodule (X.p.obj a) (Fin n → X.p.obj a)),
    {B : quotientModule K →ₗ[X.p.obj a] quotientModule K →ₗ[X.p.obj a] L.module a //
      Module.Invertible (X.p.obj a) (quotientModule K) ∧
        Function.Surjective (TensorProduct.lift B)}
  let Q : D → SquareRootPoint L := fun t =>
    { point := a
      root := quotientModule t.2.1
      invertible := t.2.2.2.1
      square := t.2.2.1
      square_surjective := t.2.2.2.2 }
  refine ⟨D, Q, fun _ => rfl, fun P φ ψ hφψ hψφ => ?_⟩
  let σ : X.p.obj a →+* X.p.obj P.point := (X.p.map φ).hom.toRingHom
  have hσ : Function.Bijective σ := by
    refine Function.bijective_iff_has_inverse.2 ⟨(X.p.map ψ).hom, fun r => ?_, fun r => ?_⟩
    · exact congrArg (fun f => f.hom r) ((X.p.map_comp φ ψ).symm.trans
        ((congrArg X.p.map hφψ).trans (X.p.map_id _)))
    · exact congrArg (fun f => f.hom r) ((X.p.map_comp ψ φ).symm.trans
        ((congrArg X.p.map hψφ).trans (X.p.map_id _)))
  have hψσ : ∀ r, (X.p.map ψ).hom (σ r) = r := fun r =>
    congrArg (fun f => f.hom r) ((X.p.map_comp φ ψ).symm.trans
      ((congrArg X.p.map hφψ).trans (X.p.map_id _)))
  -- the root over the representative
  obtain ⟨G, hG⟩ := (Module.Finite.fg_top : (⊤ : Submodule (X.p.obj P.point) P.root).FG)
  obtain ⟨s, hs⟩ := Module.Invertible.exists_descend G G hG hG
  obtain ⟨N, _, _, f, hN, hf, hfi, hGf, -, hGs, -⟩ := hs σ hσ.1 fun r _ => hσ.2 r
  have hfs : Function.Surjective f := fun y => by
    have hy : y ∈ Submodule.span (X.p.obj P.point) (G : Set P.root) := hG ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy => exact hGf hy
    | zero => exact ⟨0, map_zero f⟩
    | add y z _ _ hy hz =>
      obtain ⟨v, rfl⟩ := hy
      obtain ⟨w, rfl⟩ := hz
      exact ⟨v + w, map_add f v w⟩
    | smul r y _ hy =>
      obtain ⟨v, rfl⟩ := hy
      obtain ⟨r', rfl⟩ := hσ.2 r
      exact ⟨r' • v, hf r' v⟩
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' (X.p.obj a) N
  let K := LinearMap.ker π
  let e : (quotientModule K) ≃ₗ[X.p.obj a] N := π.quotKerEquivOfSurjective hπ
  let F : (quotientModule K) →+ P.root := f.comp e.toLinearMap.toAddMonoidHom
  have hF : ∀ r x, F (r • x) = σ r • F x := fun r x => by
    change f (e (r • x)) = _
    rw [map_smul, hf]
    rfl
  have hFs : Function.Surjective F := hfs.comp e.surjective
  let B : (quotientModule K) →ₗ[X.p.obj a]
      (quotientModule K) →ₗ[X.p.obj a] L.module a :=
    LinearMap.mk₂ _ (fun x y => L.map ψ (P.square (F x) (F y)))
      (fun x x' y => by rw [map_add, map_add, LinearMap.add_apply, map_add])
      (fun r x y => by rw [hF, LinearMap.map_smul₂, L.map_smul, hψσ])
      (fun x y y' => by rw [map_add, map_add, map_add])
      fun r x y => by rw [hF, map_smul, L.map_smul, hψσ]
  have hinv : Module.Invertible (X.p.obj a) (quotientModule K) :=
    have := hN
    Module.Invertible.congr e.symm
  have hBs : Function.Surjective (TensorProduct.lift B) := fun z => by
    have h : ∀ w, ∃ w', TensorProduct.lift B w' = L.map ψ (TensorProduct.lift P.square w) :=
      fun w => by
        induction w using TensorProduct.induction_on with
        | zero => exact ⟨0, by simp⟩
        | tmul x y =>
          obtain ⟨x', rfl⟩ := hFs x
          obtain ⟨y', rfl⟩ := hFs y
          exact ⟨x' ⊗ₜ y', by rw [lift.tmul, lift.tmul]; rfl⟩
        | add v w hv hw =>
          obtain ⟨v', hv'⟩ := hv
          obtain ⟨w', hw'⟩ := hw
          exact ⟨v' + w', by rw [map_add, map_add, map_add, hv', hw']⟩
    obtain ⟨w, hw⟩ := P.square_surjective (L.map φ z)
    obtain ⟨w', hw'⟩ := h w
    exact ⟨w', by rw [hw', hw, ← L.map_comp, hφψ, L.map_id]⟩
  let Q₀ : SquareRootPoint L :=
    { point := a, root := quotientModule K, invertible := hinv, square := B,
      square_surjective := hBs }
  have hsq : ∀ x y : quotientModule K, L.map φ (B x y) = P.square (F x) (F y) := fun x y => by
    change L.map φ (L.map ψ _) = _
    rw [← L.map_comp, hψφ, L.map_id]
  let m : Q₀ ⟶ P :=
    { point := φ
      root := F
      root_smul := hF
      span_range_root := span_range_eq_top_of_surjective hFs
      map_square := hsq }
  exact ⟨⟨n, K, B, hinv, hBs⟩, m, (Category.id_comp φ).symm⟩

variable (L) in
/-- **The points of the gerbe over an algebra form an essentially small groupoid** when those of
the prestack do. -/
theorem essentiallySmall_fiber_squareRootGerbe (R : CommAlgCat.{u} k)
    [EssentiallySmall.{u} (X.p.Fiber R)] :
    EssentiallySmall.{u} ((squareRootGerbe L).p.Fiber R) := by
  have : Small.{u} (Skeleton (X.p.Fiber R)) :=
    ((essentiallySmall_iff _).mp inferInstance).1
  let rep := fromSkeleton (X.p.Fiber R)
  choose ι Q hQ hex using fun c : Skeleton (X.p.Fiber R) =>
    SquareRootPoint.exists_small_roots (L := L) (rep.obj c).1
  have hR : ∀ t : Σ c, ι c, X.p.obj (Q t.1 t.2).point = R := fun t =>
    (congrArg X.p.obj (hQ t.1 t.2)).trans (rep.obj t.1).2
  let pt : (Σ c, ι c) → Skeleton ((squareRootGerbe L).p.Fiber R) := fun t =>
    toSkeleton (Functor.Fiber.mk (p := (squareRootGerbe L).p) (a := Q t.1 t.2) (hR t))
  refine (essentiallySmall_iff _).mpr ⟨small_of_surjective (f := pt) fun x => ?_, inferInstance⟩
  obtain ⟨⟨P, hP⟩, rfl⟩ := Quotient.exists_rep x
  let c := toSkeleton (Functor.Fiber.mk (p := X.p) (a := P.point) hP)
  let i : rep.obj c ≅ Functor.Fiber.mk (p := X.p) (a := P.point) hP :=
    fromSkeletonToSkeletonIso _
  let φ : (rep.obj c).1 ⟶ P.point := Functor.Fiber.fiberInclusion.map i.hom
  let ψ : P.point ⟶ (rep.obj c).1 := Functor.Fiber.fiberInclusion.map i.inv
  have hφψ : φ ≫ ψ = 𝟙 _ := congrArg Subtype.val i.hom_inv_id
  have hψφ : ψ ≫ φ = 𝟙 _ := congrArg Subtype.val i.inv_hom_id
  obtain ⟨j, m, hm⟩ := hex c P φ ψ hφψ hψφ
  refine ⟨⟨c, j⟩, ?_⟩
  have hφl : X.p.IsHomLift (𝟙 R) φ :=
    inferInstanceAs (X.p.IsHomLift (𝟙 R) (Functor.Fiber.fiberInclusion.map i.hom))
  have h₁ : (SquareRootPoint.base L).IsHomLift (𝟙 R) m := by
    refine IsHomLift.of_fac _ _ _ (hR ⟨c, j⟩) hP ?_
    change 𝟙 R = eqToHom _ ≫ X.p.map m.point ≫ eqToHom _
    rw [hm, X.p.map_comp, eqToHom_map]
    simp only [Category.assoc]
    exact (IsHomLift.fac X.p (𝟙 R) φ).trans (eqToHom_trans_assoc _ _ _).symm
  have := SquareRootPoint.isStronglyCocartesian m
  have : IsIso ((SquareRootPoint.base L).map m) := by
    change IsIso (X.p.map m.point)
    rw [hm]
    have : IsIso φ := ⟨ψ, hφψ, hψφ⟩
    infer_instance
  have : IsIso m := Functor.IsStronglyCocartesian.isIso_of_base_isIso (SquareRootPoint.base L)
    ((SquareRootPoint.base L).map m) m
  have : (SquareRootPoint.base L).IsHomLift (𝟙 R) (asIso m).hom := h₁
  have h₂ := IsHomLift.lift_id_inv (SquareRootPoint.base L) R (asIso m)
  exact Quotient.sound ⟨⟨⟨m, h₁⟩, ⟨(asIso m).inv, h₂⟩,
    Functor.Fiber.hom_ext (IsIso.hom_inv_id m), Functor.Fiber.hom_ext (IsIso.inv_hom_id m)⟩⟩

end LanglandsStatement
