import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Points

/-!
# The families at the points of the functions

Where the Gram matrices of a point of the functions lie in the rank locus, the families with
generating sections of these Gram matrices form an affine scheme over the parameters.  The
universal families of the members give it sections over a cover, which agree, so the point is the
point of a family, and that family is universal among those with this point.

See more: Faltings, *Stable G-bundles and projective connections*, §1.

## Main results

* `LanglandsSpectral.GramAtlas.exists_gramAlgebra_over`: families with given Gram matrices.
* `LanglandsSpectral.GramAtlas.exists_family`: the family at a point.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (IsSelfPairing)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor

universe u

namespace LanglandsSpectral

open Matrix

/-- Applying two maps of parameters in succession is applying their composite. -/
theorem map_tensorProductMap_comp {k A R R' R'' : Type u} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R''] [Algebra k R'']
    {ι ι' : Type*} (f : R' →ₐ[k] R'') (g : R →ₐ[k] R') (G : Matrix ι ι' (R ⊗[k] A)) :
    (G.map (Algebra.TensorProduct.map g (AlgHom.id k A))).map
        (Algebra.TensorProduct.map f (AlgHom.id k A)) =
      G.map (Algebra.TensorProduct.map (f.comp g) (AlgHom.id k A)) :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, ← AlgHom.comp_apply,
      ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]

end LanglandsSpectral

namespace LanglandsSpectral

open Algebra

/-- A map inverting an element extends to the localisation at it. -/
theorem exists_comp_toAlgHom {k R S' : Type u} [CommRing k] [CommRing R] [Algebra k R]
    [CommRing S'] [Algebra k S'] (r : R) {f : R →ₐ[k] S'} (hu : IsUnit (f r)) :
    ∃ φ : Localization.Away r →ₐ[k] S', φ.comp (IsScalarTower.toAlgHom k R _) = f :=
  ⟨IsLocalization.Away.liftAlgHom r hu, liftAlgHom_comp_toAlgHom r hu⟩

end LanglandsSpectral

namespace LanglandsSpectral.GramAtlas

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {n : ℕ}
  {C : TwoChartCurve k} {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {m : ℤ} {a : ℕ}
  (D : GramAtlas C c σ m a) {S : Type u} [CommRing S] [Algebra k S]

omit [Algebra.FiniteType k H] in
/-- Where the members cover, the matrices have generalized inverses. -/
theorem exists_inverse {A : Type u} [CommRing A] [Algebra k A]
    {G : Matrix (Fin a) (Fin a) (D.P ⊗[k] A)}
    (hmem : ∀ i, algebraMap D.P (D.P ⊗[k] A) (D.g i) ∈ Ideal.span (Set.range
      fun p : (Fin n → Fin a) × (Fin n → Fin a) ↦ (G.submatrix p.1 p.2).det))
    (hzero : ∀ f f' : Fin (n + 1) → Fin a, (G.submatrix f f').det = 0) {χ : D.P →ₐ[k] S}
    (hχ : Ideal.span (Set.range fun i ↦ χ (D.g i)) = ⊤) :
    ∃ K, G.map (Algebra.TensorProduct.map χ (AlgHom.id k A)) * K *
        G.map (Algebra.TensorProduct.map χ (AlgHom.id k A)) =
      G.map (Algebra.TensorProduct.map χ (AlgHom.id k A)) := by
  refine Matrix.exists_mul_mul_eq_self_of_minors _ n ?_ fun f f' ↦ ?_
  · rw [eq_top_iff, ← Ideal.map_top (algebraMap S (S ⊗[k] A)), ← hχ, Ideal.map_span,
      Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have h := Ideal.mem_map_of_mem (Algebra.TensorProduct.map χ (AlgHom.id k A)) (hmem i)
    rw [Ideal.map_span, ← Set.range_comp] at h
    show χ (D.g i) ⊗ₜ[k] (1 : A) ∈ _
    simpa [Function.comp_def, AlgHom.map_det, Matrix.submatrix_map] using h
  · have h := congrArg (Algebra.TensorProduct.map χ (AlgHom.id k A)) (hzero f f')
    rwa [map_zero, AlgHom.map_det, AlgHom.mapMatrix_apply, ← Matrix.submatrix_map] at h

variable (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c) {μ : H →ₗ[k] k}
  (hμ : RightComodule.IsNormalizedIntegral μ)
  (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)

include hσ hc hμ htop

/-- **Families with given Gram matrices**: over parameters where the members cover, the families
with generating sections of the matrices of `χ` are represented. -/
theorem exists_gramAlgebra_over {χ : D.P →ₐ[k] S}
    (hχ : Ideal.span (Set.range fun i ↦ χ (D.g i)) = ⊤) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (j : S →ₐ[k] B) (U : TwoChartTorsor H C B)
      (v : Fin a → U.P₀.rows c × U.P₁.rows c),
      (∀ l, v l ∈ U.sections c m) ∧ U.IsGenerating v ∧
      U.IsGram σ v (D.G₀.map (Algebra.TensorProduct.map (j.comp χ) (AlgHom.id k C.A₀)))
        (D.G₁.map (Algebra.TensorProduct.map (j.comp χ) (AlgHom.id k C.A₁))) ∧
      ∀ (S' : Type u) [CommRing S'] [Algebra k S'] (f : S →ₐ[k] S') (T : TwoChartTorsor H C S')
        (w : Fin a → T.P₀.rows c × T.P₁.rows c), (∀ l, w l ∈ T.sections c m) → T.IsGenerating w →
        T.IsGram σ w (D.G₀.map (Algebra.TensorProduct.map (f.comp χ) (AlgHom.id k C.A₀)))
          (D.G₁.map (Algebra.TensorProduct.map (f.comp χ) (AlgHom.id k C.A₁))) →
        ∃! ψ : B →ₐ[k] S', ψ.comp j = f ∧ ∃ h : Hom ψ U T, ∀ l, h.mapPair (v l) = w l := by
  obtain ⟨K₀, hK₀⟩ := D.exists_inverse D.mem_minors₀ (fun f f' ↦ (D.minors_eq_zero f f').1) hχ
  obtain ⟨K₁, hK₁⟩ := D.exists_inverse D.mem_minors₁ (fun f f' ↦ (D.minors_eq_zero f f').2) hχ
  obtain ⟨B, _, _, _, _, U, v, -, hv, hgen, hgram, huniv⟩ :=
    exists_gramAlgebra hσ hc hμ htop hK₀ hK₁ (D.isTwistedMatrix.map χ)
  rw [map_tensorProductMap_comp, map_tensorProductMap_comp] at hgram
  refine ⟨B, inferInstance, inferInstance, IsScalarTower.toAlgHom k S B, U, v, hv, hgen, hgram,
    fun S' _ _ f T w hw hwgen hwG ↦ ?_⟩
  let : Algebra S S' := f.toRingHom.toAlgebra
  have : IsScalarTower k S S' := IsScalarTower.of_algHom f
  have hto : IsScalarTower.toAlgHom k S S' = f := AlgHom.ext fun _ ↦ rfl
  obtain ⟨ψ, hψ, huniq⟩ := huniv S' T w hw hwgen
    (by rwa [map_tensorProductMap_comp, map_tensorProductMap_comp, hto])
  refine ⟨ψ.restrictScalars k, ⟨AlgHom.ext ψ.commutes, hψ⟩, fun ψ' ⟨hψ', hh'⟩ ↦ ?_⟩
  let ψS : B →ₐ[S] S' := { ψ' with commutes' := fun x ↦ AlgHom.congr_fun hψ' x }
  exact (AlgHom.ext fun _ ↦ rfl : ψ' = ψS.restrictScalars k).trans
    (congrArg (AlgHom.restrictScalars k) (huniq ψS hh'))

omit [Algebra.FiniteType k H] hσ hc hμ htop in
variable (x : D.functions →ₐ[k] S) {B : Type u} [CommRing B] [Algebra k B] (j : S →ₐ[k] B)
  (U : TwoChartTorsor H C B) (v : Fin a → U.P₀.rows c × U.P₁.rows c) in
/-- A map out of a family over the parameters meets a member at the point: it classifies the base
change of the universal family of the member along the map lying over the point. -/
def Meets (i : D.ι) {S' : Type u} [CommRing S'] [Algebra k S'] (f : S →ₐ[k] S')
    (θ : B →ₐ[k] S') : Prop :=
  θ.comp j = f ∧ ∃ (ψ : D.B i →ₐ[k] S') (W : TwoChartTorsor H C S') (hV : Hom ψ (D.U i) W)
    (hU : Hom θ U W), ψ.comp (D.proj i) = f.comp x ∧
      ∀ l, hU.mapPair (v l) = hV.mapPair (D.v i l)

variable {D} {x : D.functions →ₐ[k] S} {B : Type u} [CommRing B] [Algebra k B] {j : S →ₐ[k] B}
  {U : TwoChartTorsor H C B} {v : Fin a → U.P₀.rows c × U.P₁.rows c}

omit [Algebra.FiniteType k H] hσ hc hμ htop in
/-- Meeting is natural. -/
theorem Meets.map {i : D.ι} {S' S'' : Type u} [CommRing S'] [Algebra k S'] [CommRing S'']
    [Algebra k S''] {f : S →ₐ[k] S'} {θ : B →ₐ[k] S'} (φ : S' →ₐ[k] S'')
    (h : D.Meets x j U v i f θ) : D.Meets x j U v i (φ.comp f) (φ.comp θ) := by
  obtain ⟨hj, ψ, W, hV, hU, hψ, he⟩ := h
  obtain ⟨W', ⟨e⟩⟩ := W.exists_hom φ
  refine ⟨by rw [AlgHom.comp_assoc, hj], φ.comp ψ, W', e.comp hV, e.comp hU,
    by rw [AlgHom.comp_assoc, hψ, AlgHom.comp_assoc], fun l ↦ ?_⟩
  exact (Hom.mapPair_comp _ _ _).trans
    ((congrArg e.mapPair (he l)).trans (Hom.mapPair_comp _ _ _).symm)

omit [Algebra.FiniteType k H] hσ hμ htop in
/-- Maps meeting members over one map of the parameters are equal. -/
theorem Meets.eq (huniv : ∀ (S' : Type u) [CommRing S'] [Algebra k S'] (f : S →ₐ[k] S')
      (T : TwoChartTorsor H C S') (w : Fin a → T.P₀.rows c × T.P₁.rows c),
      (∀ l, w l ∈ T.sections c m) → T.IsGenerating w →
      T.IsGram σ w
        (D.G₀.map (Algebra.TensorProduct.map (f.comp (x.comp D.toFunctions)) (AlgHom.id k C.A₀)))
        (D.G₁.map (Algebra.TensorProduct.map (f.comp (x.comp D.toFunctions)) (AlgHom.id k C.A₁))) →
      ∃! ψ : B →ₐ[k] S', ψ.comp j = f ∧ ∃ h : Hom ψ U T, ∀ l, h.mapPair (v l) = w l)
    {i i' : D.ι} {S' : Type u} [CommRing S'] [Algebra k S'] {f : S →ₐ[k] S'}
    {θ θ' : B →ₐ[k] S'} (h : D.Meets x j U v i f θ) (h' : D.Meets x j U v i' f θ') : θ = θ' := by
  obtain ⟨hj, ψ, W, hV, hU, hψ, he⟩ := h
  obtain ⟨hj', ψ', W', hV', hU', hψ', he'⟩ := h'
  have hi : D.Classifies i ψ W (hV.mapPair ∘ D.v i) := ⟨hV, fun _ ↦ rfl⟩
  have hκ : ∀ p, ψ (D.κ i p) = f (x (D.toFunctions p)) := fun p ↦
    DFunLike.congr_fun hψ (D.toFunctions p)
  have hκ' : ∀ p, ψ' (D.κ i' p) = f (x (D.toFunctions p)) := fun p ↦
    DFunLike.congr_fun hψ' (D.toFunctions p)
  have hu : IsUnit (ψ.comp (D.κ i) (D.g i')) := by
    rw [AlgHom.comp_apply, hκ, ← hκ']
    exact (D.isGramFamily i').isUnit.map ψ'
  obtain ⟨ψ'', hψ'', -⟩ :=
    D.existsUnique_classifies hc i' hi.mem (hi.isGenerating hc) hi.isGram hu
  have hu' : IsUnit (f.comp x (D.toFunctions (D.g i'))) := by
    rw [AlgHom.comp_apply, ← hκ']
    exact (D.isGramFamily i').isUnit.map ψ'
  obtain rfl : ψ'' = ψ' := (D.existsUnique_lift hc i' (f.comp x) hu').unique
    ((AlgHom.ext fun y ↦ (apply_eq_of_classifies y hi hψ'').symm).trans hψ) hψ'
  obtain ⟨g, hg⟩ := hψ''
  obtain ⟨e, hge⟩ := exists_factor_mapPair (c := c) hV' (AlgHom.id_comp _).symm g
  have hgram := hi.isGram
  rw [show ψ.comp (D.κ i) = f.comp (x.comp D.toFunctions) from AlgHom.ext hκ] at hgram
  refine ((huniv S' f W _ hi.mem (hi.isGenerating hc) hgram).unique ⟨hj, hU, he⟩
    ⟨hj', ?_⟩)
  rw [← AlgHom.id_comp θ']
  exact ⟨e.comp hU', fun l ↦ (Hom.mapPair_comp _ _ _).trans
    ((congrArg e.mapPair (he' l)).trans ((hge (D.v i' l)).trans (hg l)))⟩

omit [Algebra.FiniteType k H] hσ hμ htop in
/-- Over the part where a member is invertible some map meets it. -/
theorem exists_meets (huniv : ∀ (S' : Type u) [CommRing S'] [Algebra k S'] (f : S →ₐ[k] S')
      (T : TwoChartTorsor H C S') (w : Fin a → T.P₀.rows c × T.P₁.rows c),
      (∀ l, w l ∈ T.sections c m) → T.IsGenerating w →
      T.IsGram σ w
        (D.G₀.map (Algebra.TensorProduct.map (f.comp (x.comp D.toFunctions)) (AlgHom.id k C.A₀)))
        (D.G₁.map (Algebra.TensorProduct.map (f.comp (x.comp D.toFunctions)) (AlgHom.id k C.A₁))) →
      ∃! ψ : B →ₐ[k] S', ψ.comp j = f ∧ ∃ h : Hom ψ U T, ∀ l, h.mapPair (v l) = w l)
    {S' : Type u} [CommRing S'] [Algebra k S'] (f : S →ₐ[k] S') (i : D.ι)
    (hu : IsUnit (f (x (D.toFunctions (D.g i))))) :
    ∃ θ : B →ₐ[k] S', D.Meets x j U v i f θ := by
  obtain ⟨ψ, hψ, -⟩ := D.existsUnique_lift hc i (f.comp x) hu
  obtain ⟨W, ⟨hV⟩⟩ := (D.U i).exists_hom ψ
  have hi : D.Classifies i ψ W (hV.mapPair ∘ D.v i) := ⟨hV, fun _ ↦ rfl⟩
  have hgram := hi.isGram
  rw [show ψ.comp (D.κ i) = f.comp (x.comp D.toFunctions) from
    AlgHom.ext fun p ↦ DFunLike.congr_fun hψ (D.toFunctions p)] at hgram
  obtain ⟨θ, ⟨hθ, hU, he⟩, -⟩ := huniv S' f W _ hi.mem (hi.isGenerating hc) hgram
  exact ⟨θ, hθ, ψ, W, hV, hU, hψ, he⟩

omit [Algebra.FiniteType k H] hσ hμ htop in
/-- Classifying points over a part of the parameters on which the family meets a member lie over
the point. -/
theorem Classifies.comp_proj_of_meets {T : TwoChartTorsor H C S}
    {w : Fin a → T.P₀.rows c × T.P₁.rows c} {θ : B →ₐ[k] S} {S' L : Type u} [CommRing S']
    [Algebra k S'] [CommRing L] [Algebra k L] {T' : TwoChartTorsor H C S'} {f : S →ₐ[k] S'}
    {q : S →ₐ[k] L} {i : D.ι} {ψ' : D.B i →ₐ[k] S'} {h : Hom f T T'}
    (hψ' : D.Classifies i ψ' T' (h.mapPair ∘ w)) (hT : Hom θ U T)
    (hwT : ∀ l, hT.mapPair (v l) = w l) {φ : L →ₐ[k] S'}
    (hφ : φ.comp q = f) (hM : D.Meets x j U v i q (q.comp θ)) :
    ψ'.comp (D.proj i) = f.comp x := by
  obtain ⟨-, ψ, W, hV, hU, hψ, he⟩ := hM
  obtain ⟨b, hb⟩ := exists_factor_mapPair (c := c) hT rfl hU
  obtain ⟨e, he'⟩ := exists_factor_mapPair (c := c) b hφ.symm h
  have hi : D.Classifies i (φ.comp ψ) T' (h.mapPair ∘ w) :=
    ⟨e.comp hV, fun l ↦ (Hom.mapPair_comp _ _ _).trans ((congrArg e.mapPair (he l)).symm.trans
      ((congrArg e.mapPair ((hb (v l)).symm.trans (congrArg b.mapPair (hwT l)))).trans
        (he' (w l))))⟩
  rw [hψ'.unique hi hc, AlgHom.comp_assoc, hψ, ← AlgHom.comp_assoc, hφ]

omit [Algebra.FiniteType k H] hσ hμ htop in
/-- A family with the generating sections is the family of a member where some map meets it, so
its classifying points lie over the point. -/
theorem isPoint_of_meets {T : TwoChartTorsor H C S} {w : Fin a → T.P₀.rows c × T.P₁.rows c}
    {θ : B →ₐ[k] S} (hT : Hom θ U T) (hwT : ∀ l, hT.mapPair (v l) = w l)
    (hG : T.IsGram σ w
      (D.G₀.map (Algebra.TensorProduct.map (x.comp D.toFunctions) (AlgHom.id k C.A₀)))
      (D.G₁.map (Algebra.TensorProduct.map (x.comp D.toFunctions) (AlgHom.id k C.A₁))))
    (hM : ∀ i, D.Meets x j U v i
      (IsScalarTower.toAlgHom k S (Localization.Away (x (D.toFunctions (D.g i)))))
      ((IsScalarTower.toAlgHom k S _).comp θ)) : D.IsPoint x T w := by
  intro i S' _ _ f T' h ψ' hψ'
  have hu : IsUnit (f (x (D.toFunctions (D.g i)))) := by
    rw [show f (x (D.toFunctions (D.g i))) = f.comp (x.comp D.toFunctions) (D.g i) from rfl,
      ← hψ'.comp_eq (hG.map_comp h), AlgHom.comp_apply]
    exact (D.isGramFamily i).isUnit.map ψ'
  obtain ⟨φ, hφ⟩ := exists_comp_toAlgHom (x (D.toFunctions (D.g i))) hu
  exact hψ'.comp_proj_of_meets hc hT hwT hφ (hM i)

variable (D) in
/-- **The family at a point**: where the members cover, a point of the functions is the point of a
family with generating sections, to which the families with the same point receive maps. -/
theorem exists_family (hx : Ideal.span (Set.range fun i ↦ x (D.toFunctions (D.g i))) = ⊤) :
    ∃ (T : TwoChartTorsor H C S) (w : Fin a → T.P₀.rows c × T.P₁.rows c),
      (∀ l, w l ∈ T.sections c m) ∧ T.IsGenerating w ∧ D.IsPoint x T w ∧
      ∀ (S' : Type u) [CommRing S'] [Algebra k S'] (f : S →ₐ[k] S') (T' : TwoChartTorsor H C S')
        (w' : Fin a → T'.P₀.rows c × T'.P₁.rows c), (∀ l, w' l ∈ T'.sections c m) →
        T'.IsGenerating w' → D.IsPoint (f.comp x) T' w' →
        ∃ h : Hom f T T', ∀ l, h.mapPair (w l) = w' l := by
  obtain ⟨B, _, _, j, U, v, hv, hvgen, hvG, huniv⟩ :=
    D.exists_gramAlgebra_over hσ hc hμ htop (χ := x.comp D.toFunctions) hx
  choose θi hM using fun i ↦ exists_meets hc huniv
    (IsScalarTower.toAlgHom k S (Localization.Away (x (D.toFunctions (D.g i))))) i
    (IsLocalization.Away.algebraMap_isUnit (x (D.toFunctions (D.g i))))
  obtain ⟨θ, hθ⟩ := exists_glue_away hx θi fun i l S' _ _ φ φ' he ↦
    ((hM i).map φ).eq hc huniv (he.symm ▸ (hM l).map φ')
  have hθid : θ.comp j = AlgHom.id k S := ext_away hx fun i ↦ by
    rw [← AlgHom.comp_assoc, AlgHom.comp_id, hθ i]
    exact (hM i).1
  obtain ⟨T, ⟨hT⟩⟩ := U.exists_hom θ
  have hTG := hvG.map_comp hT
  rw [← AlgHom.comp_assoc, hθid, AlgHom.id_comp] at hTG
  refine ⟨T, hT.mapPair ∘ v, fun l ↦ hT.mapPair_mem_sections (hv l), hT.isGenerating hc hvgen,
    isPoint_of_meets hc hT (fun _ ↦ rfl) hTG fun i ↦ (hθ i).symm ▸ hM i,
    fun S' _ _ f T' w' hw' hgen' hpt ↦ ?_⟩
  obtain ⟨χ', hG'⟩ := D.exists_isGram S' T' w' hw'
  obtain rfl : (f.comp x).comp D.toFunctions = χ' := hpt.comp_toFunctions hG' hc hw' hgen'
  obtain ⟨θ', ⟨hθ'j, hUT, hUT'⟩, -⟩ := huniv S' f T' w' hw' hgen' hG'
  obtain rfl : θ' = f.comp θ := ext_away (span_range_gram_eq_top hG' hc hgen') fun i ↦ by
    obtain ⟨V', b, ψ', hψ'⟩ := exists_classifies_away hG' hc hw' hgen' i
    obtain ⟨g, hg⟩ := id hψ'
    let r : S := x (D.toFunctions (D.g i))
    have hu : IsUnit ((IsScalarTower.toAlgHom k S' (Localization.Away (f r))).comp f r) :=
      IsLocalization.Away.algebraMap_isUnit (f r)
    let f' : Localization.Away r →ₐ[k] Localization.Away (f r) :=
      IsLocalization.Away.liftAlgHom r hu
    have hf : f'.comp (IsScalarTower.toAlgHom k S _) = (IsScalarTower.toAlgHom k S' _).comp f :=
      liftAlgHom_comp_toAlgHom r hu
    have h₁ := (hM i).map f'
    rw [hf, ← hθ i, ← AlgHom.comp_assoc, hf, AlgHom.comp_assoc _ f θ] at h₁
    refine (h₁.eq hc huniv ⟨(AlgHom.comp_assoc _ _ _).trans (congrArg _ hθ'j), ψ', V', g,
      b.comp hUT,
      (hpt i _ _ V' b ψ' hψ').trans (AlgHom.comp_assoc _ _ _).symm, fun l ↦ ?_⟩).symm
    exact (Hom.mapPair_comp _ _ _).trans ((congrArg b.mapPair (hUT' l)).trans (hg l).symm)
  obtain ⟨e, he⟩ := exists_factor_mapPair (c := c) hT rfl hUT
  exact ⟨e, fun l ↦ (he (v l)).trans (hUT' l)⟩

end LanglandsSpectral.GramAtlas

end
