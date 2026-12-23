import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GeneralizedInverse
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramGlue
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramFrame
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramRange
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Along
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.OrbitChart

/-!
# Torsors induced along a closed subgroup

A torsor of a closed subgroup `Spec H'` of a group `Spec H` with a normalised integral and a
self-paired generating comatrix is the reduction of an induced torsor of `Spec H`, and maps of the
torsors of the subgroup extend uniquely to the induced torsors.

## Main results

* `LanglandsSpectral.exists_gramFrameData`: generating rows with a generalised inverse of their
  Gram matrix.
* `LanglandsSpectral.HomAlong.existsUnique_map`: the extension of maps of reductions.
* `LanglandsSpectral.exists_induced`: induced torsors exist.
-/

noncomputable section

universe u

open TensorProduct Coalgebra Matrix RightComodule RightComodule.IsAlgebraCoaction HopfAlgebra

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {n : ℕ} {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)}

/-- A torsor has finitely many generating rows with a generalised inverse of their Gram
matrix. -/
theorem exists_gramFrameData (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c)
    {B : Type u} [CommRing B] [Algebra k B] (P : AffineTorsor k H B) :
    ∃ (a : ℕ) (v : Fin a → P.rows c) (G K : Matrix (Fin a) (Fin a) B),
      Submodule.span B (Set.range v) = ⊤ ∧
      (∀ i j, algebraMap B P (G i j) =
        ∑ l, (v i : Fin n → P) l * (v j : Fin n → P) (σ l)) ∧ G * K * G = G := by
  classical
  have : Module.Finite B (P.rows c) := P.isTorsor.finite_equivariantRows hc
  obtain ⟨a, v, hv⟩ := Module.Finite.exists_fin (R := B) (M := P.rows c)
  choose g hg using fun i j ↦ P.exists_algebraMap_eq_pairing hσ (v i) (v j)
  obtain ⟨K, hK⟩ := (Matrix.of g).exists_mul_mul_eq_self_of_minors n
    (AffineTorsor.span_det_gram_eq_top (G := Matrix.of g) hg hc hv)
    (AffineTorsor.det_gram_submatrix_eq_zero (G := Matrix.of g) hg)
  exact ⟨a, v, Matrix.of g, K, hv, hg, hK⟩

/-- The frames of the image comatrix: the coaction is the image of that of the comatrix. -/
theorem coaction_frameRing_comp (hc : FDComod.IsComatrix (k := k) c) {N : ℕ}
    (x : FrameRing k N n) :
    (FrameRing.coaction (isComatrix_comp π hc)).coact x =
      Algebra.TensorProduct.map (AlgHom.id k _) (π : H →ₐ[k] H')
        ((FrameRing.coaction hc).coact x) := by
  refine DFunLike.congr_fun (f := (FrameRing.isAlgebraCoaction (isComatrix_comp π hc)).algHom)
    (g := (Algebra.TensorProduct.map (AlgHom.id k _) (π : H →ₐ[k] H')).comp
      (FrameRing.isAlgebraCoaction (N := N) hc).algHom) (FrameRing.algHom_ext fun ⟨s, r, j⟩ ↦ ?_) x
  simp only [RightComodule.IsAlgebraCoaction.algHom_apply, AlgHom.comp_apply,
    FrameRing.coaction_coord, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg _ ?_
  cases s
  · rfl
  · exact (map_antipode π _).symm

/-- Functions invariant under a group are invariant under the subgroup. -/
theorem map_mem_invariants_of_frame (hc : FDComod.IsComatrix (k := k) c) {N : ℕ}
    {q : FrameRing k N n} (hq : q ∈ (FrameRing.coaction hc).invariants) :
    q ∈ (FrameRing.coaction (isComatrix_comp π hc)).invariants := by
  rw [RightComodule.mem_invariants] at hq ⊢
  rw [coaction_frameRing_comp hc, hq, Algebra.TensorProduct.map_tmul, map_one]
  rfl

namespace HomAlong

variable {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']

/-- The image of a frame of a torsor under a map along a map of groups is a frame. -/
theorem isEquivariant_comp_frame (hc : FDComod.IsComatrix (k := k) c) {N : ℕ}
    {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B} {U : AffineTorsor k H' B'} (r : HomAlong π ψ T U)
    {θ : FrameRing k N n →ₐ[k] T.A}
    (hθ : (FrameRing.coaction hc).IsEquivariant T.coaction θ.toLinearMap) :
    (FrameRing.coaction (isComatrix_comp π hc)).IsEquivariant U.coaction
      (r.toAlgHom.comp θ).toLinearMap := by
  refine LinearMap.ext fun x ↦ ?_
  show (r.toAlgHom.comp θ).toLinearMap.rTensor H'
    ((FrameRing.coaction (isComatrix_comp π hc)).coact x) = U.coaction.coact (r.toAlgHom (θ x))
  rw [r.coact_apply, coaction_frameRing_comp hc, ← AlgHom.toLinearMap_apply θ, ← hθ.apply x]
  induction (FrameRing.coaction hc).coact x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul y h => simp

variable {μ : H →ₗ[k] k}

/-- **Maps of reductions extend uniquely to the torsors they reduce.** -/
theorem existsUnique_map (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c)
    (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) {χ : B →ₐ[k] B'}
    {T : AffineTorsor k H B} {T' : AffineTorsor k H' B} (r : HomAlong π (AlgHom.id k B) T T')
    {U : AffineTorsor k H B'} {U' : AffineTorsor k H' B'}
    (r' : HomAlong π (AlgHom.id k B') U U') (h' : AffineTorsor.Hom χ T' U') :
    ∃! h : AffineTorsor.Hom χ T U, r'.toAlgHom.comp h.toAlgHom = h'.toAlgHom.comp r.toAlgHom := by
  classical
  obtain ⟨a, v, G, K, hv, hG, hK⟩ := exists_gramFrameData hσ hc T
  obtain ⟨θ, ⟨hθ, hθv, hθu⟩, -⟩ := T.existsUnique_gramFrame hσ hc hv hG hK
  let hc' := isComatrix_comp π hc
  let θ' : FrameRing k a n →ₐ[k] U'.A := h'.toAlgHom.comp (r.toAlgHom.comp θ)
  have hθ' : (FrameRing.coaction hc').IsEquivariant U'.coaction θ'.toLinearMap :=
    FrameRing.isEquivariant_hom_comp hc' h' (r.isEquivariant_comp_frame hc hθ)
  let e : Matrix (Fin a) (Fin a) B' := (G * K).map χ
  have hθ'u : ∀ i j, θ' (FrameRing.projection k n i j) = algebraMap B' U'.A (e i j) := fun i j ↦ by
    show h'.toAlgHom (r.toAlgHom (θ _)) = _
    rw [hθu, r.map_algebraMap, h'.map_algebraMap]
    rfl
  -- the rows upstairs
  let w' : Fin a → U'.rows fun i j ↦ π (c i j) :=
    fun i ↦ h'.mapRows (r.mapRows (v i))
  have hw' : ∀ i l, (w' i : Fin n → U'.A) l = θ' (FrameRing.coord (false, i, l)) := fun i l ↦ by
    show h'.toAlgHom (r.toAlgHom ((v i : Fin n → T.A) l)) = _
    rw [show (v i : Fin n → T.A) l = θ (FrameRing.coord (false, i, l)) from
      (congrFun (congrFun hθv i) l).symm]
    rfl
  have hwgen : Submodule.span B' (Set.range w') = ⊤ := by
    have h := U'.span_range_frameRows θ' hθ' hθ'u
    rwa [show w' = fun i ↦ U'.isTorsor.frameRows θ' hθ' i from
      funext fun i ↦ Subtype.ext (funext (hw' i))]
  let E := LinearEquiv.ofBijective (r'.mapRows (c := c)) (r'.bijective_mapRows hc)
  let w : Fin a → U.rows c := fun i ↦ E.symm (w' i)
  have hrw : ∀ i, r'.mapRows (w i) = w' i := fun i ↦ E.apply_symm_apply (w' i)
  have hw : Submodule.span B' (Set.range w) = ⊤ := by
    rw [show Set.range w = E.symm '' Set.range w' from Set.range_comp _ _,
      ← LinearEquiv.coe_coe, Submodule.span_image, hwgen, Submodule.map_top, LinearEquiv.range]
  choose g hg using fun i j ↦ U.exists_algebraMap_eq_pairing hσ (w i) (w j)
  have hgG : ∀ i j, g i j = χ (G i j) := fun i j ↦ by
    have := U'.isTorsor.faithfullyFlat
    refine FaithfulSMul.algebraMap_injective B' U'.A ?_
    rw [← h'.map_algebraMap, show algebraMap B' U'.A (g i j) =
      r'.toAlgHom (algebraMap B' U.A (g i j)) from (r'.map_algebraMap _).symm, hg,
      show algebraMap B T'.A (G i j) = r.toAlgHom (algebraMap B T.A (G i j)) from
        (r.map_algebraMap _).symm, hG, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, map_mul, map_mul, ← r'.mapRows_apply, ← r'.mapRows_apply, hrw, hrw]
    rfl
  have hG' : ∀ i j, algebraMap B' U.A ((G.map χ) i j) =
      ∑ l, (w i : Fin n → U.A) l * (w j : Fin n → U.A) (σ l) := fun i j ↦ by
    rw [Matrix.map_apply, ← hgG, hg]
  have hK' : G.map χ * K.map χ * G.map χ = G.map χ := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hK]
  obtain ⟨η, ⟨hη, hηv, hηu⟩, hηuniq⟩ := U.existsUnique_gramFrame hσ hc hw hG' hK'
  have hηθ : r'.toAlgHom.comp η = θ' := by
    refine FrameRing.ext_of_frameMatrix (Matrix.ext fun i l ↦ ?_) fun i j ↦ ?_
    · show r'.toAlgHom (η (FrameRing.coord (false, i, l))) = θ' (FrameRing.coord (false, i, l))
      rw [show η (FrameRing.coord (false, i, l)) = (w i : Fin n → U.A) l from
        congrFun (congrFun hηv i) l, ← r'.mapRows_apply, hrw, hw']
    · rw [AlgHom.comp_apply, hηu, r'.map_algebraMap, hθ'u]
      simp [e, Matrix.map_mul]
  let φ := T.isTorsor.framePoint θ hθ
  let f₀ : (FrameRing.torsor hc hμ htop).Hom φ T :=
    FrameRing.frameHom hc hμ htop θ hθ (T.isTorsor.algebraMap_framePoint θ hθ)
  have hpt : ∀ q : (FrameRing.isAlgebraCoaction (N := a) hc).invariantSubalgebra,
      algebraMap B' U.A (χ (φ q)) = η q := fun q ↦ by
    obtain ⟨b, hb⟩ := U.isTorsor.mem_range_algebraMap (hη.map_mem_invariants (m := (q :
      FrameRing k a n)) q.2)
    have : b = χ (φ q) := by
      have := U'.isTorsor.faithfullyFlat
      refine FaithfulSMul.algebraMap_injective B' U'.A ?_
      rw [← h'.map_algebraMap, show algebraMap B' U'.A b = r'.toAlgHom (algebraMap B' U.A b) from
        (r'.map_algebraMap _).symm, hb,
        show algebraMap B T'.A (φ q) = r.toAlgHom (algebraMap B T.A (φ q)) from
          (r.map_algebraMap _).symm, T.isTorsor.algebraMap_framePoint]
      exact DFunLike.congr_fun hηθ (q : FrameRing k a n)
    exact this ▸ hb
  let g₀ : (FrameRing.torsor hc hμ htop).Hom (χ.comp φ) U :=
    FrameRing.frameHom hc hμ htop η hη hpt
  obtain ⟨h, hh, -⟩ := f₀.existsUnique_extend (χ := χ) (χ' := χ.comp φ) (fun _ ↦ rfl) g₀
  have hsq : r'.toAlgHom.comp h.toAlgHom = h'.toAlgHom.comp r.toAlgHom := by
    refine algHom_ext_of_hom f₀ (fun b ↦ ?_) ?_
    · rw [AlgHom.comp_apply, h.map_algebraMap, r'.map_algebraMap, AlgHom.comp_apply,
        r.map_algebraMap, h'.map_algebraMap]
      rfl
    · rw [AlgHom.comp_assoc, hh]
      exact hηθ
  refine ⟨h, hsq, fun h₁ hh₁ ↦ ?_⟩
  have hrows : ∀ i, h₁.mapRows (v i) = w i := fun i ↦ by
    refine E.injective (Eq.trans ?_ (E.apply_symm_apply (w' i)).symm)
    exact Subtype.ext (funext fun l ↦ DFunLike.congr_fun hh₁ ((v i : Fin n → T.A) l))
  have : h₁.toAlgHom.comp θ = η := hηuniq _ ⟨FrameRing.isEquivariant_hom_comp hc h₁ hθ, by
    ext i l
    show h₁.toAlgHom (θ (FrameRing.coord (false, i, l))) = (w i : Fin n → U.A) l
    rw [← hrows, show θ (FrameRing.coord (false, i, l)) = (v i : Fin n → T.A) l from
      congrFun (congrFun hθv i) l]
    rfl, fun i j ↦ by
    show h₁.toAlgHom (θ _) = _
    rw [hθu, h₁.map_algebraMap, ← Matrix.map_mul]
    rfl⟩
  exact AffineTorsor.Hom.extend_unique f₀ (this.trans hh.symm)

end HomAlong

variable {μ : H →ₗ[k] k}

/-- **Every torsor of the subgroup is the reduction of an induced torsor.** -/
theorem exists_induced (π : H →ₐc[k] H') (hσ : IsSelfPairing c σ)
    (hc : FDComod.IsComatrix (k := k) c) (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    {B : Type u} [CommRing B] [Algebra k B] (T' : AffineTorsor k H' B) :
    ∃ T : AffineTorsor k H B, Nonempty (HomAlong π (AlgHom.id k B) T T') := by
  let hc' := isComatrix_comp π hc
  obtain ⟨a, v, G, K, hv, hG, hK⟩ := exists_gramFrameData (isSelfPairing_comp π hσ) hc' T'
  obtain ⟨θ, ⟨hθ, -, -⟩, -⟩ :=
    T'.existsUnique_gramFrame (isSelfPairing_comp π hσ) hc' hv hG hK
  let incl : (FrameRing.isAlgebraCoaction (N := a) hc).invariantSubalgebra →ₐ[k]
      (FrameRing.isAlgebraCoaction (N := a) hc').invariantSubalgebra :=
    (Subalgebra.val _).codRestrict _ fun q ↦ (mem_invariantSubalgebra _).2
      (map_mem_invariants_of_frame hc ((mem_invariantSubalgebra _).1 q.2))
  let φ := (T'.isTorsor.framePoint θ hθ).comp incl
  let Z := FrameRing.torsor (N := a) hc hμ htop
  have hgθ : ∀ x, T'.coaction.coact (θ x) =
      Algebra.TensorProduct.map θ (π : H →ₐ[k] H') ((FrameRing.coaction hc).coact x) := fun x ↦ by
    rw [← AlgHom.toLinearMap_apply θ, ← hθ.apply x, coaction_frameRing_comp hc]
    induction (FrameRing.coaction hc).coact x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul y h => simp
  let g : HomAlong π φ Z T' :=
    { toAlgHom := θ
      coact_apply := hgθ
      map_algebraMap := fun q ↦ (T'.isTorsor.algebraMap_framePoint θ hθ (incl q)).symm }
  obtain ⟨e, -, -⟩ := HomAlong.existsUnique_extend (Z.baseChangeHom φ) (χ := AlgHom.id k B)
    (χ' := φ) (fun _ ↦ rfl) g
  exact ⟨Z.baseChange φ, ⟨e⟩⟩

end LanglandsSpectral
