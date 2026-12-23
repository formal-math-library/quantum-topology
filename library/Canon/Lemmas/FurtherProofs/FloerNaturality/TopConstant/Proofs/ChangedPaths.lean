/-
Unital triples do not depend on the paths at the vertices.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.TriangleMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.ChangedCorner
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.HatStrips
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.TopDegree

/-!
# Unital triples and the paths

On an admissible triple the path at one vertex of a triangle can be changed: triangles followed or
preceded by the strips of multiplicity zero of a joining are counted by a family with the other
path. The strips are an isomorphism of hat complexes and keep the chains of the highest degree, so
the triples that are unital for some regular paths at the vertices are so for all.

## Main results

* `FurtherProofs.FloerNaturality.IsHatIso.isTopIn`: isomorphisms of hat complexes keep top cycles.
* `FurtherProofs.FloerNaturality.exists_isFamilyOver_fst`,
  `FurtherProofs.FloerNaturality.exists_isFamilyOver_snd`,
  `FurtherProofs.FloerNaturality.exists_isFamilyOver_top`: another path at one vertex.
* `FurtherProofs.FloerNaturality.hasUnit_of_isRegularPath`: unital triples and the paths.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (triangles)
open FloerTheory.AbsoluteGrading
open FurtherTheory.TriangleLevels (HasTriangleAntichain)
open FloerAnalysis.FlavourLevels (PlusPath convolve)
open scoped Manifold ENNReal TensorProduct

noncomputable section

namespace FurtherProofs.FloerNaturality

section Top

variable {δ : PointedDegree} {E : PointedDiagram} {J J' : PlusPath E}
  {Φ : (E.Generator →₀ ZMod 2) →ₗ[ZMod 2] (E.Generator →₀ ZMod 2)}

/-- Isomorphisms of hat complexes keep the chains of the highest degree. -/
theorem IsHatIso.mem_topChains (h : IsHatIso E J J' Φ) (hδ : IsMoveDegree δ) (hk : E.k = 1)
    {t : E.Generator →₀ ZMod 2} (ht : t ∈ topChains δ E) : Φ t ∈ topChains δ E := by
  rw [topChains, Finsupp.supported_eq_span_single] at ht
  induction ht using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem _ hx =>
    obtain ⟨x, ⟨hx, hxd⟩, rfl⟩ := hx
    refine (Finsupp.mem_supported _ _).2 fun y hy => ?_
    have hd := h.degree x y (Finsupp.mem_support_iff.1 hy)
    refine ⟨fun m hm => hx m ?_, ?_⟩
    · simpa using (hd.trans hm).trans hd.symm
    · have := hδ.classes E hk x y 0 hx hd
      rw [← hxd]
      push_cast at this
      linarith

/-- **Isomorphisms of hat complexes** take top cycles to top cycles. -/
theorem IsHatIso.isTopIn (h : IsHatIso E J J' Φ) (hδ : IsMoveDegree δ) (hk : E.k = 1)
    {t : E.Generator →₀ ZMod 2} (ht : IsTopIn (E.hatDifferential J) (topChains δ E) t) :
    IsTopIn (E.hatDifferential J') (topChains δ E) (Φ t) where
  mem := h.mem_topChains hδ hk ht.mem
  map_eq_zero := by rw [← h.comm, ht.map_eq_zero, map_zero]
  notMem_range := by
    rintro ⟨u, hu⟩
    obtain ⟨v, rfl⟩ := h.bijective.2 u
    exact ht.notMem_range ⟨v, h.bijective.1 ((h.comm v).trans hu)⟩

end Top

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- On an admissible multi-diagram comparable domains of triangles are equal. -/
theorem hasTriangleAntichain_of_isAdmissible (h : D.IsAdmissible) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) :
    HasTriangleAntichain ∅ x y v := by
  intro ψ ψ' μ _ _ hw hle q hq k hk
  obtain ⟨f, hf, ha, hfm⟩ := D.exists_triangleDomain_of_class hij hjl hil ψ
  obtain ⟨f', hf', ha', hfm'⟩ := D.exists_triangleDomain_of_class hij hjl hil ψ'
  have hwoff := D.w_notMem_familySet
  have hφ : D.IsMultiPeriodicDomain fun x => f' x - f x :=
    D.isMultiPeriodicDomain_of_alternating (hf'.sub hf) (fun m => sub_eq_zero.2
      ((hfm' _ (hwoff m) _).1 (hw m _ ((hfm _ (hwoff m) _).2 rfl))).symm)
      fun a b p κ δ Ψ hab hd => by
        have := ha a b p κ δ Ψ hab hd
        have := ha' a b p κ δ Ψ hab hd
        linarith
  have h0 := h.eq_zero_of_nonneg hφ (fun p hp => sub_nonneg.2
    (hle p hp (notMem_empty p) _ _ ((hfm p hp _).2 rfl) ((hfm' p hp _).2 rfl))) hq
  exact (hfm' q hq k).2 (((hfm q hq k).1 hk).trans (sub_eq_zero.1 h0).symm)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D}

/-- Regular paths at the vertices of an admissible triple. -/
theorem isTriangleSetting_of_isRegularPath (hk : D.k = 1) (h : D.IsAdmissible) (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) {J : Fin N → Fin N → D.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij (J i j)) (hQ : Δ.IsRegularPath 3 j l hjl (J j l))
    (hR : Δ.IsRegularPath 3 i l hil (J i l)) :
    IsTriangleSetting (i := i) (j := j) (l := l) Δ J univ univ univ := by
  have hpos : ∀ {a b : Fin N} {hab : a ≠ b} {P : D.PathOn}, Δ.IsRegularPath 3 a b hab P →
      HasPositiveIndexOn D P (univ : Set (D.Generator a b)) := fun {a b hab P} hP =>
    hasPositiveIndexOn_of_isLowRegular (p := 3) (by norm_num) ENNReal.ofNat_ne_top hab hP.path
      (fun _ _ _ => iff_of_true trivial trivial) (isLowRegular_of_isRegularPath hP univ)
  exact ⟨⟨hij, hjl, hil⟩, hk, hP.path, hQ.path, hR.path, hpos hP, hpos hQ, hpos hR,
    fun x _ y _ v _ => hasTriangleAntichain_of_isAdmissible h hij hjl hil x y v⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The entries of the hat triangle map are the numbers of triangles of multiplicity zero. -/
theorem triangleMap_single_apply (hk : D.k = 1) (m : Fin D.k) (hil : i ≠ l) (K : D.FamilyOn)
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) :
    triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
      (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v = triangles m K x y v 0 := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  exact MinusTriangle.triangleLevelCount_zero D.w m K x y v

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Maps of a product of free modules that agree on generators. -/
theorem tensor_ext {A B C : Type*}
    {f g : (A →₀ ZMod 2) ⊗[ZMod 2] (B →₀ ZMod 2) →ₗ[ZMod 2] (C →₀ ZMod 2)}
    (h : ∀ x y v, f (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v =
      g (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v) : f = g := by
  ext x y v
  exact h x y v

variable (hk : D.k = 1) (h : D.IsAdmissible) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {P Q R P' : D.PathOn} (hP : Δ.IsRegularPath 3 i j hij P) (hQ : Δ.IsRegularPath 3 j l hjl Q)
  (hR : Δ.IsRegularPath 3 i l hil R) {K : D.FamilyOn} (hK : IsFamilyOver Δ i j l P Q R K)
include hk h hP hQ hR hK

/-- **Another path at the top vertex.** -/
theorem exists_isFamilyOver_top (hP' : Δ.IsRegularPath 3 i l hil P') :
    ∃ K' Φ, IsFamilyOver Δ i j l P Q P' K' ∧ IsHatIso (D.pair i l hil) R P' Φ ∧
      triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K' =
        Φ ∘ₗ triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  let m : Fin D.k := ⟨0, by rw [hk]; exact one_pos⟩
  obtain ⟨J, rfl, rfl, rfl⟩ := exists_paths_eq hij hjl P Q R
  obtain ⟨J', e₁, e₂, rfl⟩ := exists_paths_eq hij hjl (J i j) (J j l) P'
  obtain ⟨S, hS, -⟩ := exists_isLowRegularJoining (Δ.pairData i l hil) hp hp'
    (isLowRegular_of_isRegularPath hR univ) (isLowRegular_of_isRegularPath hP' univ) hR.path
    hP'.path
  have hc : IsTriangleCount Δ 3 m J univ univ univ fun x y v => triangles m K x y v :=
    fun b => ⟨K, hK, fun _ _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨K', hK', hKc⟩ := (hc.splice_top
    (isTriangleSetting_of_isRegularPath hk h hij hjl hil hP hQ hR) hp hp' e₁ e₂ hS).1 0
  refine ⟨K', hatStrips (E := D.pair i l hil) m S, ?_, isHatIso_hatStrips (E := D.pair i l hil) hk
    (h.pair hil) m hp hp' hS, tensor_ext fun x y v => ?_⟩
  · rwa [← e₁, ← e₂]
  have := (D.pair i l hil).finite_generator
  have := Fintype.ofFinite (D.Generator i l)
  rw [triangleMap_single_apply hk m hil, LinearMap.comp_apply, MinusDual.apply_eq_sum,
    hKc x trivial y trivial v trivial 0 le_rfl]
  simp only [triangleMap_single_apply hk m hil, convolve]
  rw [finsum_eq_sum_of_fintype]
  simp only [Finset.Icc_self, Finset.sum_singleton, sub_zero]
  exact Finset.sum_congr rfl fun v' _ =>
    congrArg (_ * ·) (hatStrips_single_apply (E := D.pair i l hil) m S v' v).symm

/-- **Another path at the second vertex.** -/
theorem exists_isFamilyOver_snd (hP' : Δ.IsRegularPath 3 j l hjl P') :
    ∃ K' Φ, IsFamilyOver Δ i j l P P' R K' ∧ IsHatIso (D.pair j l hjl) P' Q Φ ∧
      triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K' =
        triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K ∘ₗ
          LinearMap.lTensor _ Φ := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  let m : Fin D.k := ⟨0, by rw [hk]; exact one_pos⟩
  obtain ⟨J, rfl, rfl, rfl⟩ := exists_paths_eq hij hjl P Q R
  obtain ⟨J', e₁, rfl, e₂⟩ := exists_paths_eq hij hjl (J i j) P' (J i l)
  obtain ⟨S, hS, -⟩ := exists_isLowRegularJoining (Δ.pairData j l hjl) hp hp'
    (isLowRegular_of_isRegularPath hP' univ) (isLowRegular_of_isRegularPath hQ univ) hP'.path
    hQ.path
  have hc : IsTriangleCount Δ 3 m J univ univ univ fun x y v => triangles m K x y v :=
    fun b => ⟨K, hK, fun _ _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨K', hK', hKc⟩ := hc.splice_snd
    (isTriangleSetting_of_isRegularPath hk h hij hjl hil hP hQ hR) hp hp' e₁ e₂ hS 0
  refine ⟨K', hatStrips (E := D.pair j l hjl) m S, ?_, isHatIso_hatStrips (E := D.pair j l hjl) hk
    (h.pair hjl) m hp hp' hS, tensor_ext fun x y v => ?_⟩
  · rwa [← e₁, ← e₂]
  have := (D.pair j l hjl).finite_generator
  have := Fintype.ofFinite (D.Generator j l)
  rw [triangleMap_single_apply hk m hil, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    hKc x trivial y trivial v trivial 0 le_rfl]
  refine Eq.trans ?_ (MinusDual.apply_eq_sum
    (triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K ∘ₗ
      TensorProduct.mk (ZMod 2) _ _ (Finsupp.single x 1)) _ v).symm
  simp only [convolve]
  rw [finsum_eq_sum_of_fintype]
  simp only [Finset.Icc_self, Finset.sum_singleton, sub_zero]
  exact Finset.sum_congr rfl fun y' _ => congrArg₂ (· * ·)
    (hatStrips_single_apply (E := D.pair j l hjl) m S y y').symm
    (triangleMap_single_apply hk m hil K x y' v).symm

/-- **Another path at the first vertex.** -/
theorem exists_isFamilyOver_fst (hP' : Δ.IsRegularPath 3 i j hij P') :
    ∃ K' Φ, IsFamilyOver Δ i j l P' Q R K' ∧ IsHatIso (D.pair i j hij) P' P Φ ∧
      triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K' =
        triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K ∘ₗ
          LinearMap.rTensor _ Φ := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  let m : Fin D.k := ⟨0, by rw [hk]; exact one_pos⟩
  obtain ⟨J, rfl, rfl, rfl⟩ := exists_paths_eq hij hjl P Q R
  obtain ⟨J', rfl, e₁, e₂⟩ := exists_paths_eq hij hjl P' (J j l) (J i l)
  obtain ⟨S, hS, -⟩ := exists_isLowRegularJoining (Δ.pairData i j hij) hp hp'
    (isLowRegular_of_isRegularPath hP' univ) (isLowRegular_of_isRegularPath hP univ) hP'.path
    hP.path
  have hc : IsTriangleCount Δ 3 m J univ univ univ fun x y v => triangles m K x y v :=
    fun b => ⟨K, hK, fun _ _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨K', hK', hKc⟩ := hc.splice_fst
    (isTriangleSetting_of_isRegularPath hk h hij hjl hil hP hQ hR) hp hp' e₁ e₂ hS 0
  refine ⟨K', hatStrips (E := D.pair i j hij) m S, ?_, isHatIso_hatStrips (E := D.pair i j hij) hk
    (h.pair hij) m hp hp' hS, tensor_ext fun x y v => ?_⟩
  · rwa [← e₁, ← e₂]
  have := (D.pair i j hij).finite_generator
  have := Fintype.ofFinite (D.Generator i j)
  rw [triangleMap_single_apply hk m hil, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    hKc x trivial y trivial v trivial 0 le_rfl]
  refine Eq.trans ?_ (MinusDual.apply_eq_sum
    (triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K ∘ₗ
      (TensorProduct.mk (ZMod 2) _ _).flip (Finsupp.single y 1)) _ v).symm
  simp only [convolve]
  rw [finsum_eq_sum_of_fintype]
  simp only [Finset.Icc_self, Finset.sum_singleton, sub_zero]
  exact Finset.sum_congr rfl fun x' _ => congrArg₂ (· * ·)
    (hatStrips_single_apply (E := D.pair i j hij) m S x x').symm
    (triangleMap_single_apply hk m hil K x' y v).symm

omit hK in
/-- **Unital triples do not depend on the paths** at the vertices. -/
theorem hasUnit_of_isRegularPath {δ : PointedDegree} (hδ : IsMoveDegree δ) {Q' R' : D.PathOn}
    (hP' : Δ.IsRegularPath 3 i j hij P') (hQ' : Δ.IsRegularPath 3 j l hjl Q')
    (hR' : Δ.IsRegularPath 3 i l hil R') (hu : HasUnit (topChains δ) Δ hij hjl hil P Q R) :
    HasUnit (topChains δ) Δ hij hjl hil P' Q' R' := by
  obtain ⟨K, hK, hu⟩ := hu
  obtain ⟨K₁, Φ₁, hK₁, hΦ₁, e₁⟩ := exists_isFamilyOver_fst hk h hij hjl hil hP hQ hR hK hP'
  obtain ⟨K₂, Φ₂, hK₂, hΦ₂, e₂⟩ := exists_isFamilyOver_snd hk h hij hjl hil hP' hQ hR hK₁ hQ'
  obtain ⟨K₃, Φ₃, hK₃, hΦ₃, e₃⟩ := exists_isFamilyOver_top hk h hij hjl hil hP' hQ' hR hK₂ hR'
  refine ⟨K₃, hK₃, fun s t hs ht => ?_⟩
  have := hΦ₃.isTopIn hδ hk (hu _ _ (hΦ₁.isTopIn hδ hk hs) (hΦ₂.isTopIn hδ hk ht))
  rw [e₃, e₂, e₁]
  exact this

end FurtherProofs.FloerNaturality
