/-
Points of the scheme of graphs, and the points of images and composites of relations.
-/
import Canon.LanglandsSatake.GraphAmbient
import Canon.Lemmas.LanglandsSatake.GraphComposition.FactorPoints
import Canon.Lemmas.LanglandsSatake.GraphComposition.RelationLocalization

/-!
# Points of the scheme of graphs

Locally on the base, a point of the scheme of graphs from `k^ι` to `k^κ` has a graph matrix, and
every graph matrix gives such a point.  Hence the image of a subspace under a graph and the
composite of two graphs are points, and they commute with base change.

## Main results

* `LanglandsSatake.exists_isPointOf_relationImage`,
  `LanglandsSatake.exists_isPointOf_relationComp`.
* `LanglandsSatake.extendSubmodule_relationImage_of_isPointOf`,
  `LanglandsSatake.extendSubmodule_relationComp_of_isPointOf`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry LanglandsStatement Grassmannian

universe u v w

namespace LanglandsSatake

section Away

variable {A : Type u} [CommRing A] (p : PrimeSpectrum A)

/-- A prime of a localisation at an element outside `p` lies over `p`. -/
theorem exists_comap_eq {g : A} (hg : g ∉ p.asIdeal) :
    ∃ q : PrimeSpectrum (Localization.Away g),
      PrimeSpectrum.comap (algebraMap A (Localization.Away g)) q = p := by
  have : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away g))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g]
    exact hg
  exact this

/-- Two localisations near `p` map to a third. -/
theorem exists_away_mul {g g' : A} (hg : g ∉ p.asIdeal) (hg' : g' ∉ p.asIdeal) :
    ∃ h ∉ p.asIdeal, Nonempty (Localization.Away g →ₐ[A] Localization.Away h) ∧
      Nonempty (Localization.Away g' →ₐ[A] Localization.Away h) :=
  ⟨g * g', fun hmem => (p.2.mem_or_mem hmem).elim hg hg',
    ⟨{ IsLocalization.Away.awayToAwayRight (S := Localization.Away g) g g' with
      commutes' := IsLocalization.Away.awayToAwayRight_eq g g' }⟩,
    ⟨{ IsLocalization.Away.awayToAwayLeft (S := Localization.Away g') g' g with
      commutes' := IsLocalization.Away.awayToAwayLeft_eq g' g }⟩⟩

/-- An element outside a prime over `p` becomes a unit in a localisation near `p`. -/
theorem exists_away_isUnit {g : A} (hg : g ∉ p.asIdeal) (q : PrimeSpectrum (Localization.Away g))
    (hq : PrimeSpectrum.comap (algebraMap A (Localization.Away g)) q = p)
    {u : Localization.Away g} (hu : u ∉ q.asIdeal) :
    ∃ h ∉ p.asIdeal, ∃ φ : Localization.Away g →ₐ[A] Localization.Away h, IsUnit (φ u) := by
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj g u
  have hap : a ∉ p.asIdeal := fun hmem => hu <| by
    rw [← hq] at hmem
    have hmem' : algebraMap A (Localization.Away g) a ∈ q.asIdeal := hmem
    rw [← ha] at hmem'
    refine (q.2.mem_or_mem hmem').resolve_right fun h => q.2.ne_top ?_
    exact Ideal.eq_top_of_isUnit_mem _ h ((IsLocalization.Away.algebraMap_isUnit g).pow m)
  let φ : Localization.Away g →ₐ[A] Localization.Away (g * a) :=
    { IsLocalization.Away.awayToAwayRight (S := Localization.Away g) g a with
      commutes' := IsLocalization.Away.awayToAwayRight_eq g a }
  refine ⟨g * a, fun h => (p.2.mem_or_mem h).elim hg hap, φ, ?_⟩
  have hu' : IsUnit (algebraMap A (Localization.Away (g * a)) a) :=
    isUnit_of_dvd_unit (map_dvd _ ⟨g, mul_comm g a⟩)
      (IsLocalization.Away.algebraMap_isUnit (g * a))
  rw [← φ.commutes a, ← ha, map_mul] at hu'
  exact isUnit_of_mul_isUnit_left hu'

/-- An algebra map between localisations carries an extended submodule to the extended one. -/
theorem extendSubmodule_algHom {ι : Type u} {B C : Type u} [CommRing B] [CommRing C] [Algebra A B]
    [Algebra A C] (φ : B →ₐ[A] C) {N : Submodule A (ι → A)} {d : Type v} [Fintype d]
    [DecidableEq d] [Fintype ι] {P : Matrix d ι B} {T : Matrix ι d B} (hT : P * T = 1)
    (h : extendSubmodule B N = LinearMap.ker P.mulVecLin) :
    extendSubmodule C N = LinearMap.ker (P.map φ).mulVecLin := by
  let _ : Algebra B C := φ.toRingHom.toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  rw [← extendSubmodule_extendSubmodule (B := B) C, h]
  let e := (Fintype.equivFin d).symm
  have he : P.submatrix e id * T.submatrix id e = 1 := by
    rw [← Matrix.submatrix_mul _ _ e id e Function.bijective_id, hT, Matrix.submatrix_one_equiv]
  have hker : ∀ {R : Type u} [CommRing R] (P : Matrix d ι R),
      LinearMap.ker (P.submatrix e id).mulVecLin = LinearMap.ker P.mulVecLin := fun P => by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    refine ⟨fun hv => funext fun x => ?_, fun hv => funext fun x => congrFun hv (e x)⟩
    obtain ⟨x, rfl⟩ := e.surjective x
    exact congrFun hv x
  rw [← hker P, extendSubmodule_ker he, ← Matrix.submatrix_map, hker]
  rfl

end Away

/-- Morphisms from an affine scheme that agree near every point agree. -/
theorem specHom_ext_away {A : Type u} [CommRing A] {Y : Scheme.{u}}
    {f f' : Spec (CommRingCat.of A) ⟶ Y}
    (h : ∀ p : PrimeSpectrum A, ∃ g ∉ p.asIdeal,
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) ≫ f =
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) ≫ f') : f = f' := by
  choose g hg he using h
  have hspan : Ideal.span (Set.range g) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hg ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  exact (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of A) g hspan).openCover.hom_ext _ _ he

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι κ ν : Type u} [Fintype ι] [Fintype κ] [Fintype ν]

/-- A submodule that is near every prime the kernel of a right invertible matrix with rows in one
type is that of a point. -/
theorem exists_isPointOf_of_local {n : Type v} [Fintype n] [DecidableEq n]
    {N : Submodule A (ι → A)}
    (h : ∀ p : PrimeSpectrum A, ∃ g ∉ p.asIdeal, ∃ (P : Matrix n ι (Localization.Away g))
      (T : Matrix ι n (Localization.Away g)), P * T = 1 ∧
        extendSubmodule (Localization.Away g) N = LinearMap.ker P.mulVecLin) :
    ∃ z : Spec (CommRingCat.of A) ⟶ (latticeFactor k ι).left, IsPointOf z N := by
  classical
  obtain hA | hA := subsingleton_or_nontrivial A
  · refine ⟨_, 0, (pointsEquiv k ι _ A).symm ⟨N, fun p => isEmptyElim p⟩,
      by rw [Equiv.apply_symm_apply], rfl⟩
  have hN : IsLocallyPresented (Fintype.card n) N := fun p => by
    obtain ⟨g, hg, P, T, hT, hP⟩ := h p
    obtain ⟨q, hq⟩ := exists_comap_eq p hg
    let e := (Fintype.equivFin n).symm
    have he : P.submatrix e id * T.submatrix id e = 1 := by
      rw [← Matrix.submatrix_mul _ _ e id e Function.bijective_id, hT, Matrix.submatrix_one_equiv]
    obtain ⟨J, hJ⟩ := exists_minor_notMem he q.asIdeal q.2.ne_top
    obtain ⟨g', hg', φ, hφ⟩ := exists_away_isUnit p hg q hq hJ
    refine ⟨g', hg', (P.map φ).submatrix e id, ⟨J, ?_⟩, ?_⟩
    · rw [Matrix.submatrix_map, Matrix.submatrix_map]
      show IsUnit (φ.toRingHom.mapMatrix ((P.submatrix e id).submatrix id J)).det
      rw [← RingHom.map_det]
      exact hφ
    · rw [extendSubmodule_algHom φ hT hP]
      ext v
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      refine ⟨fun hv => funext fun x => congrFun hv (e x), fun hv => funext fun x => ?_⟩
      obtain ⟨x, rfl⟩ := e.surjective x
      exact congrFun hv x
  have hn : Fintype.card n ≤ Fintype.card ι := by
    obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum A))
    obtain ⟨g, hg, P, T, hT, -⟩ := h p
    obtain ⟨q, -⟩ := exists_comap_eq p hg
    have := q.nontrivial
    refine card_le_of_surjective (Localization.Away g) P.mulVecLin fun w => ⟨T.mulVec w, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hT, Matrix.one_mulVec]
  exact ⟨_, ⟨Fintype.card n, Nat.lt_succ_of_le hn⟩, (pointsEquiv k ι _ A).symm ⟨N, hN⟩,
    by rw [Equiv.apply_symm_apply], rfl⟩

variable [DecidableEq ι]

/-- Near every prime, a graph point of one dimension has a graph matrix. -/
theorem exists_away_graphMatrix {d : Fin (Fintype.card (ι ⊕ κ) + 1)}
    (φ : {φ : Spec (CommRingCat.of A) ⟶ Grassmannian.scheme k (ι ⊕ κ) d //
      φ ≫ toBase k (ι ⊕ κ) d = Spec.map (CommRingCat.ofHom (algebraMap k A))})
    (hφ : ∀ x, (φ.1 ≫ latticeFactorι k (ι ⊕ κ) d) x ∈ graphOpens k ι κ) (p : PrimeSpectrum A) :
    ∃ g ∉ p.asIdeal,
      ∃ G : GraphMatrix (Localization.Away g) ι κ (Fin d) (Fin (d - Fintype.card ι)),
        extendSubmodule (Localization.Away g) (pointsEquiv k (ι ⊕ κ) d A φ).1 =
          LinearMap.ker G.matrix.mulVecLin := by
  classical
  obtain ⟨g, hg, M, hM⟩ := (pointsEquiv k (ι ⊕ κ) d A φ).2 p
  obtain ⟨J, hJ⟩ := hM.exists_isUnit_minor
  obtain ⟨S, hS⟩ := exists_rightInverse hJ
  obtain ⟨q, hq⟩ := exists_comap_eq p hg
  have hpt := classifies_pointsEquiv φ (Localization.Away g) M J hJ hM
  -- the image of the prime lies in the open of graphs of dimension `d`
  have hmem : chartPoint (k := k) M J hJ q ∈ graphOpensOfDim k ι κ d := by
    obtain ⟨d', w, hw, he⟩ := TopologicalSpace.Opens.mem_iSup.1
      (hφ (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) q))
    have he' : latticeFactorι k (ι ⊕ κ) d' w =
        latticeFactorι k (ι ⊕ κ) d (chartPoint (k := k) M J hJ q) := by
      rw [← hpt]
      exact he
    obtain rfl := latticeFactorι_eq k (ι ⊕ κ) he'
    rwa [← (latticeFactorι k (ι ⊕ κ) d').isOpenEmbedding.injective he']
  obtain ⟨J₂, hJ₂⟩ := TopologicalSpace.Opens.mem_iSup.1 hmem.1
  obtain ⟨J₁, hJ₁⟩ := TopologicalSpace.Opens.mem_iSup.1 hmem.2
  have hdet : ∀ J', chartPoint (k := k) M J hJ q ∈
      Proj.basicOpen (grading k (ι ⊕ κ) d) (coordinate J') →
        (M.submatrix id J').det ∉ q.asIdeal := fun J' hJ' => by
    have hx : q ∈ chartPoint (k := k) M J hJ ⁻¹ᵁ
        Proj.basicOpen (grading k (ι ⊕ κ) d) (coordinate J') := hJ'
    rw [chartPoint_preimage_basicOpen] at hx
    exact hx
  obtain ⟨g', hg', ψ, hψ⟩ := exists_away_isUnit p hg q hq
    (fun h => (q.2.mem_or_mem h).elim (hdet _ hJ₂) (hdet _ hJ₁) :
      (M.submatrix id (Sum.inr ∘ J₂)).det * (M.submatrix id J₁.1).det ∉ q.asIdeal)
  rw [map_mul] at hψ
  have hunit : ∀ J', IsUnit (ψ (M.submatrix id J').det) →
      IsUnit ((M.map ψ).submatrix id J').det := fun J' h => by
    rw [Matrix.submatrix_map]
    convert h using 1
    exact (RingHom.map_det ψ.toRingHom _).symm
  obtain ⟨G, hG⟩ := GraphMatrix.exists_of_minors (M.map ψ) (J₂ := J₂)
    (hunit _ (isUnit_of_mul_isUnit_left hψ)) (J₁ := J₁.1) (fun i => J₁.2 i)
    (hunit _ (isUnit_of_mul_isUnit_right hψ))
  exact ⟨g', hg', G, by rw [hG]; exact extendSubmodule_algHom ψ hS hM.eq_ker⟩

/-- A graph matrix with rows in any finite type is one with rows `Fin m`. -/
def GraphMatrix.reindex {n : Type v} [Fintype n] [DecidableEq n] {r : Type w} [Fintype r]
    [DecidableEq r] (G : GraphMatrix A ι κ n r) {n' : Type} [Fintype n'] [DecidableEq n']
    (e : n' ≃ n) : GraphMatrix A ι κ n' r where
  source := G.source.submatrix e id
  target := G.target.submatrix e id
  leftInv := G.leftInv.submatrix id e
  rest := G.rest.submatrix id e
  complement := G.complement.submatrix e id
  rightInv := G.rightInv.submatrix id e
  leftInv_mul_source := by
    rw [← Matrix.submatrix_mul _ _ id e id e.bijective, G.leftInv_mul_source]
    exact Matrix.submatrix_one id Function.injective_id
  rest_mul_source := by
    rw [← Matrix.submatrix_mul _ _ id e id e.bijective, G.rest_mul_source]
    rfl
  leftInv_mul_complement := by
    rw [← Matrix.submatrix_mul _ _ id e id e.bijective, G.leftInv_mul_complement]
    rfl
  rest_mul_complement := by
    rw [← Matrix.submatrix_mul _ _ id e id e.bijective, G.rest_mul_complement]
    exact Matrix.submatrix_one id Function.injective_id
  add_eq_one := by
    rw [← Matrix.submatrix_mul _ _ e id e Function.bijective_id,
      ← Matrix.submatrix_mul _ _ e id e Function.bijective_id]
    refine Eq.trans ?_ (Matrix.submatrix_one_equiv e)
    rw [← G.add_eq_one]
    rfl
  target_mul_rightInv := by
    rw [← Matrix.submatrix_mul _ _ e id e Function.bijective_id, G.target_mul_rightInv,
      Matrix.submatrix_one_equiv]

/-- The kernel of a graph matrix is a point in the open of graphs. -/
theorem IsPointOf.mem_graphOpens {n : Type v} [Fintype n] [DecidableEq n] {r : Type w}
    [Fintype r] [DecidableEq r] (G : GraphMatrix A ι κ n r)
    {z : Spec (CommRingCat.of A) ⟶ (latticeFactor k (ι ⊕ κ)).left}
    (hz : IsPointOf z (LinearMap.ker G.matrix.mulVecLin)) (x : PrimeSpectrum A) :
    z x ∈ graphOpens k ι κ := by
  classical
  have : Nontrivial A := x.nontrivial
  obtain ⟨d, φ, hφ, rfl⟩ := hz
  have hcard : Fintype.card n = d :=
    isLocallyPresented_unique (isLocallyPresented_ker_of_mul_eq_one G.matrix_mul_eq_one)
      (hφ ▸ (pointsEquiv k (ι ⊕ κ) d A φ).2)
  let e : Fin d ≃ n := (finCongr hcard.symm).trans (Fintype.equivFin n).symm
  -- the matrix over the residue field
  let K := FractionRing (A ⧸ x.asIdeal)
  let GK := (G.reindex e).map (algebraMap A K)
  have hN : extendSubmodule K (pointsEquiv k (ι ⊕ κ) d A φ).1 =
      LinearMap.ker GK.matrix.mulVecLin := by
    have hker : LinearMap.ker (G.reindex e).matrix.mulVecLin =
        LinearMap.ker G.matrix.mulVecLin := by
      have he : (G.reindex e).matrix = G.matrix.submatrix e id := by
        ext a (c | c) <;> rfl
      ext v
      rw [he]
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      refine ⟨fun hv => funext fun y => ?_, fun hv => funext fun y => congrFun hv (e y)⟩
      obtain ⟨y, rfl⟩ := e.surjective y
      exact congrFun hv y
    rw [hφ, ← hker, GraphMatrix.map_matrix]
    exact extendSubmodule_ker (G.reindex e).matrix_mul_eq_one K
  have hli : LinearIndependent K GK.matrix.row := by
    refine Matrix.vecMul_injective_iff.1 fun c c' hcc => ?_
    have := congrArg (fun v => Matrix.vecMul v (Matrix.fromRows (0 : Matrix ι (Fin d) K) GK.rightInv))
      hcc
    simp only at this
    rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, GK.matrix_mul_eq_one, Matrix.vecMul_one,
      Matrix.vecMul_one] at this
  have hspan : ∀ v, v ∈ Submodule.span K (Set.range GK.matrix.row) ↔
      ∃ c, Matrix.vecMul c GK.matrix = v := fun v => by
    rw [← range_vecMulLinear]
    rfl
  have hmem : ∀ J : Fin d → ι ⊕ κ, IsUnit (GK.matrix.submatrix id J).det →
      φ.1 x ∈ Proj.basicOpen (grading k (ι ⊕ κ) d) (coordinate J) := by
    intro J hJ
    have h := classifies_pointsEquiv φ K GK.matrix J hJ ⟨⟨J, hJ⟩, hN⟩
    obtain ⟨y⟩ := (inferInstance : Nonempty (PrimeSpectrum K))
    have hy : Spec.map (CommRingCat.ofHom (algebraMap A K)) y = x := by
      refine PrimeSpectrum.ext ?_
      show Ideal.comap (algebraMap A K) y.asIdeal = x.asIdeal
      rw [(Ideal.eq_bot_or_top y.asIdeal).resolve_right y.2.ne_top,
        ← RingHom.ker_eq_comap_bot, IsScalarTower.algebraMap_eq A (A ⧸ x.asIdeal) K,
        RingHom.ker_comp_of_injective _ (IsFractionRing.injective (A ⧸ x.asIdeal) K),
        Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
    rw [← hy]
    show (Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ φ.1) y ∈ _
    rw [h]
    have hpre := chartPoint_preimage_basicOpen (k := k) GK.matrix hJ J
    have hy' : y ∈ PrimeSpectrum.basicOpen (GK.matrix.submatrix id J).det :=
      fun hy' => y.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hy' hJ)
    rw [← hpre] at hy'
    exact hy'
  refine TopologicalSpace.Opens.mem_iSup.2 ⟨d, φ.1 x, ⟨?_, ?_⟩, rfl⟩
  · obtain ⟨J, hJ⟩ := exists_minor_inr hli fun v hv hv0 => by
      obtain ⟨c, rfl⟩ := (hspan v).1 hv
      have h2 : Matrix.vecMul c GK.target = 0 := by
        rw [GraphMatrix.matrix, Matrix.vecMul_fromCols] at hv0
        exact hv0
      have := congrArg (fun v => Matrix.vecMul v GK.rightInv) h2
      rw [Matrix.vecMul_vecMul, GK.target_mul_rightInv, Matrix.vecMul_one,
        Matrix.zero_vecMul] at this
      rw [this, Matrix.zero_vecMul]
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨J, hmem _ hJ⟩
  · obtain ⟨J, hsub, hJ⟩ := exists_minor_inl hli fun f => by
      refine ⟨_, (hspan _).2 ⟨Matrix.vecMul f GK.leftInv, rfl⟩, ?_⟩
      rw [Matrix.vecMul_vecMul, GraphMatrix.matrix, Matrix.mul_fromCols, GK.leftInv_mul_source,
        Matrix.vecMul_fromCols, Sum.elim_comp_inl, Matrix.vecMul_one]
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨J, hsub⟩, hmem _ hJ⟩

end LanglandsSatake
