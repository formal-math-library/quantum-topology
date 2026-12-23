import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Exists

/-!
# The universal Gram families of one twist as an atlas

The families with generating sections are sorted by their Gram matrices; over the members of a
cover of the rank locus of these by basic opens they are represented.  A point of such an algebra
classifies a framed family when the universal family maps to it over the point with the sections
matched; classifying points are unique and compatible.

See more: Faltings, *Stable G-bundles and projective connections*, §1.

## Main definitions

* `LanglandsSpectral.GramAtlas`: the universal families over a cover of the rank locus.
* `LanglandsSpectral.GramAtlas.Classifies`: classifying points.

## Main results

* `LanglandsSpectral.GramAtlas.exists_gramAtlas`: atlases exist.
* `LanglandsSpectral.GramAtlas.existsUnique_classifies`: classifying points exist uniquely.
* `LanglandsSpectral.GramAtlas.exists_transition`: the changes of members.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (IsSelfPairing)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor

universe u

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ}

/-- **A Gram atlas**: twisted matrices with vanishing minors, universal for the Gram matrices of
sections, and universal families over a finite cover of their rank locus by basic opens. -/
structure GramAtlas (C : TwoChartCurve k) (c : Fin n → Fin n → H) (σ : Equiv.Perm (Fin n))
    (m : ℤ) (a : ℕ) where
  /-- The algebra of twisted matrices. -/
  P : Type u
  [commRingP : CommRing P]
  [algebraP : Algebra k P]
  /-- The universal matrix on the first chart. -/
  G₀ : Matrix (Fin a) (Fin a) (P ⊗[k] C.A₀)
  /-- The universal matrix on the second chart. -/
  G₁ : Matrix (Fin a) (Fin a) (P ⊗[k] C.A₁)
  /-- The index of the members of the cover. -/
  ι : Type u
  [finite : Finite ι]
  /-- The functions cutting out the members. -/
  g : ι → P
  /-- The parameters of the families over the members. -/
  B : ι → Type u
  [commRing : ∀ i, CommRing (B i)]
  [algebra : ∀ i, Algebra k (B i)]
  /-- The parameters are finitely presented. -/
  finitePresentation : ∀ i, Algebra.FinitePresentation k (B i)
  /-- The maps to the matrices. -/
  κ : ∀ i, P →ₐ[k] B i
  /-- The families. -/
  U : ∀ i, TwoChartTorsor H C (B i)
  /-- Their sections. -/
  v : ∀ i, Fin a → (U i).P₀.rows c × (U i).P₁.rows c
  /-- They are universal. -/
  isGramFamily : ∀ i, IsGramFamily σ m G₀ G₁ (g i) (κ i) (U i) (v i)
  /-- The points are determined by their matrices. -/
  ext : ∀ (R : Type u) [CommRing R] [Algebra k R] (χ χ' : P →ₐ[k] R),
    G₀.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₀)) =
      G₀.map (Algebra.TensorProduct.map χ' (AlgHom.id k C.A₀)) →
    G₁.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₁)) =
      G₁.map (Algebra.TensorProduct.map χ' (AlgHom.id k C.A₁)) → χ = χ'
  /-- The matrices are twisted. -/
  isTwistedMatrix : C.IsTwistedMatrix (2 * m) G₀ G₁
  /-- Their large minors vanish. -/
  minors_eq_zero : ∀ f f' : Fin (n + 1) → Fin a,
    (G₀.submatrix f f').det = 0 ∧ (G₁.submatrix f f').det = 0
  /-- The members lie in the rank locus of the first chart. -/
  mem_minors₀ : ∀ i, algebraMap P (P ⊗[k] C.A₀) (g i) ∈ Ideal.span (Set.range
    fun p : (Fin n → Fin a) × (Fin n → Fin a) ↦ (G₀.submatrix p.1 p.2).det)
  /-- The members lie in the rank locus of the second chart. -/
  mem_minors₁ : ∀ i, algebraMap P (P ⊗[k] C.A₁) (g i) ∈ Ideal.span (Set.range
    fun p : (Fin n → Fin a) × (Fin n → Fin a) ↦ (G₁.submatrix p.1 p.2).det)
  /-- Sections have Gram matrices. -/
  exists_isGram : ∀ (R : Type u) [CommRing R] [Algebra k R] (T : TwoChartTorsor H C R)
    (w : Fin a → T.P₀.rows c × T.P₁.rows c), (∀ j, w j ∈ T.sections c m) →
    ∃ χ : P →ₐ[k] R, T.IsGram σ w (G₀.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₀)))
      (G₁.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₁)))
  /-- The members cover the rank locus. -/
  cover : ∀ (K : Type u) [Field K] [Algebra k K] (φ : P →ₐ[k] K),
    Ideal.span (Set.range fun fg : (Fin n → Fin a) × (Fin n → Fin a) ↦
      ((G₀.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₀))).submatrix fg.1 fg.2).det) = ⊤ →
    Ideal.span (Set.range fun fg : (Fin n → Fin a) × (Fin n → Fin a) ↦
      ((G₁.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₁))).submatrix fg.1 fg.2).det) = ⊤ →
    ∃ i, φ (g i) ≠ 0

namespace GramAtlas

variable {C : TwoChartCurve k} {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {m : ℤ} {a : ℕ}

instance (D : GramAtlas C c σ m a) : CommRing D.P := D.commRingP

instance (D : GramAtlas C c σ m a) : Algebra k D.P := D.algebraP

instance (D : GramAtlas C c σ m a) : Finite D.ι := D.finite

instance (D : GramAtlas C c σ m a) (i : D.ι) : CommRing (D.B i) := D.commRing i

instance (D : GramAtlas C c σ m a) (i : D.ι) : Algebra k (D.B i) := D.algebra i

/-- **Atlases exist.** -/
theorem exists_gramAtlas [Algebra.FiniteType k H] (hσ : IsSelfPairing c σ)
    (hc : FDComod.IsComatrix (k := k) c) {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) (m : ℤ) (a : ℕ) :
    Nonempty (GramAtlas C c σ m a) := by
  classical
  obtain ⟨P, _, _, _, G₀, G₁, hG, hGn, huniv⟩ := C.exists_matrixAlgebra (2 * m) a (n + 1)
  have : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing k P
  obtain ⟨s, hs, hsK⟩ := TwoChartCurve.exists_rankLocus hG n
  choose B cB aB κ U v hfp hκ hv hgen hgram hB using fun g : s ↦
    exists_gramAlgebra_away hσ hc hμ htop hG hGn (hs g g.2).1 (hs g g.2).2
  exact ⟨{
    P, G₀, G₁
    ι := s
    g := fun i ↦ i.1
    B, κ, U, v
    finitePresentation := hfp
    isGramFamily := fun g ↦ ⟨hκ g, hv g, hgen g, hgram g, hB g⟩
    ext := fun R _ _ χ χ' e₀ e₁ ↦ by
      refine (huniv R _ _ (hG.map χ') fun f f' ↦ ⟨?_, ?_⟩).unique ⟨e₀, e₁⟩ ⟨rfl, rfl⟩ <;>
        rw [Matrix.submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
      · rw [(hGn f f').1, map_zero]
      · rw [(hGn f f').2, map_zero]
    isTwistedMatrix := hG
    minors_eq_zero := hGn
    mem_minors₀ := fun i ↦ (hs i i.2).1
    mem_minors₁ := fun i ↦ (hs i i.2).2
    exists_isGram := fun R _ _ T w hw ↦
      exists_isGram_point (m := m) (P := P) (G₀ := G₀) (G₁ := G₁) hσ hw (huniv R)
    cover := fun K _ _ φ h₀ h₁ ↦ by
      obtain ⟨g, hg, hne⟩ := hsK K φ h₀ h₁
      exact ⟨⟨g, hg⟩, hne⟩ }⟩

variable (D : GramAtlas C c σ m a) {S : Type u} [CommRing S] [Algebra k S]
  {T : TwoChartTorsor H C S} {w : Fin a → T.P₀.rows c × T.P₁.rows c}

/-- The point classifies the family: the universal family maps to it over the point, sections to
sections. -/
def Classifies (i : D.ι) (ψ : D.B i →ₐ[k] S) (T : TwoChartTorsor H C S)
    (w : Fin a → T.P₀.rows c × T.P₁.rows c) : Prop :=
  ∃ h : Hom ψ (D.U i) T, ∀ j, h.mapPair (D.v i j) = w j

variable {D} {i j : D.ι} {ψ : D.B i →ₐ[k] S} {ψ' : D.B j →ₐ[k] S}

/-- Classified sections are sections of the twist. -/
theorem Classifies.mem (hψ : D.Classifies i ψ T w) (l : Fin a) : w l ∈ T.sections c m := by
  obtain ⟨h, hh⟩ := hψ
  exact hh l ▸ h.mapPair_mem_sections ((D.isGramFamily i).mem l)

/-- Classified sections generate. -/
theorem Classifies.isGenerating (hψ : D.Classifies i ψ T w) (hc : FDComod.IsComatrix (k := k) c) :
    T.IsGenerating w := by
  obtain ⟨h, hh⟩ := hψ
  obtain rfl : w = h.mapPair ∘ D.v i := funext fun l ↦ (hh l).symm
  exact h.isGenerating hc (D.isGramFamily i).isGenerating

/-- Classified sections have the Gram matrices of the point. -/
theorem Classifies.isGram (hψ : D.Classifies i ψ T w) :
    T.IsGram σ w (D.G₀.map (Algebra.TensorProduct.map (ψ.comp (D.κ i)) (AlgHom.id k C.A₀)))
      (D.G₁.map (Algebra.TensorProduct.map (ψ.comp (D.κ i)) (AlgHom.id k C.A₁))) := by
  obtain ⟨h, hh⟩ := hψ
  obtain rfl : w = fun l ↦ h.mapPair (D.v i l) := funext fun l ↦ (hh l).symm
  exact (D.isGramFamily i).isGram.map_comp h

/-- The point lies over the Gram matrices of the family. -/
theorem Classifies.comp_eq (hψ : D.Classifies i ψ T w) {χ : D.P →ₐ[k] S}
    (hG : T.IsGram σ w (D.G₀.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₀)))
      (D.G₁.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₁)))) : ψ.comp (D.κ i) = χ :=
  D.ext S _ _ (hψ.isGram.unique hG).1 (hψ.isGram.unique hG).2

/-- Two classifying points have one image in the matrices. -/
theorem Classifies.comp_eq_comp (hψ : D.Classifies i ψ T w) (hψ' : D.Classifies j ψ' T w) :
    ψ.comp (D.κ i) = ψ'.comp (D.κ j) :=
  hψ.comp_eq hψ'.isGram

/-- Classifying points are unique. -/
theorem Classifies.unique {ψ₂ : D.B i →ₐ[k] S} (hψ : D.Classifies i ψ T w)
    (hψ₂ : D.Classifies i ψ₂ T w) (hc : FDComod.IsComatrix (k := k) c) : ψ = ψ₂ := by
  obtain ⟨h, hh⟩ := hψ
  obtain ⟨h₂, hh₂⟩ := hψ₂
  exact (D.isGramFamily i).eq_of_mapPair_eq D.ext hc h h₂ fun l ↦ (hh l).trans (hh₂ l).symm

/-- They are natural. -/
theorem Classifies.map {S' : Type u} [CommRing S'] [Algebra k S'] {f : S →ₐ[k] S'}
    {T' : TwoChartTorsor H C S'} (hψ : D.Classifies i ψ T w) (h' : Hom f T T') :
    D.Classifies i (f.comp ψ) T' (h'.mapPair ∘ w) := by
  obtain ⟨h, hh⟩ := hψ
  exact ⟨h'.comp h, fun l ↦ (Hom.mapPair_comp _ _ _).trans (congrArg _ (hh l))⟩

variable (D) in
/-- **Classifying points exist uniquely where the member is met.** -/
theorem existsUnique_classifies (hc : FDComod.IsComatrix (k := k) c) (i : D.ι)
    (hw : ∀ l, w l ∈ T.sections c m) (hgen : T.IsGenerating w) {χ : D.P →ₐ[k] S}
    (hG : T.IsGram σ w (D.G₀.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₀)))
      (D.G₁.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₁))))
    (hu : IsUnit (χ (D.g i))) : ∃! ψ : D.B i →ₐ[k] S, D.Classifies i ψ T w := by
  obtain ⟨ψ, ⟨-, h, hh⟩, -⟩ := (D.isGramFamily i).existsUnique S χ T w hu hw hgen hG
  exact ⟨ψ, ⟨h, hh⟩, fun ψ₂ hψ₂ ↦ hψ₂.unique ⟨h, hh⟩ hc⟩

/-- A member is invertible at its classifying points. -/
theorem Classifies.isUnit (hψ : D.Classifies i ψ T w) (hψ' : D.Classifies j ψ' T w) :
    IsUnit (ψ' (D.κ j (D.g i))) := by
  rw [← AlgHom.comp_apply, ← hψ.comp_eq_comp hψ']
  exact (D.isGramFamily i).isUnit.map ψ

variable (D) in
/-- **The change of members**: over the part of the member `j` in `i` the family of `j` has a
classifying point of `i`, which computes every classifying point of `i`. -/
theorem exists_transition (hc : FDComod.IsComatrix (k := k) c) (i j : D.ι) :
    ∃ e : D.B i →ₐ[k] Localization.Away (D.κ j (D.g i)),
      e.comp (D.κ i) =
        (IsScalarTower.toAlgHom k (D.B j) (Localization.Away (D.κ j (D.g i)))).comp (D.κ j) ∧
      ∀ (S : Type u) [CommRing S] [Algebra k S] (T : TwoChartTorsor H C S)
        (w : Fin a → T.P₀.rows c × T.P₁.rows c) (f : Localization.Away (D.κ j (D.g i)) →ₐ[k] S),
        D.Classifies j (f.comp (IsScalarTower.toAlgHom k (D.B j) _)) T w →
          D.Classifies i (f.comp e) T w := by
  obtain ⟨V, ⟨hV⟩⟩ := (D.U j).exists_hom
    (IsScalarTower.toAlgHom k (D.B j) (Localization.Away (D.κ j (D.g i))))
  have hj : D.Classifies j (IsScalarTower.toAlgHom k (D.B j) _) V (hV.mapPair ∘ D.v j) :=
    ⟨hV, fun _ ↦ rfl⟩
  obtain ⟨e, he, -⟩ := D.existsUnique_classifies hc i hj.mem (hj.isGenerating hc) hj.isGram
    (IsLocalization.Away.algebraMap_isUnit (D.κ j (D.g i)))
  refine ⟨e, he.comp_eq hj.isGram, fun S _ _ T w f ⟨h, hh⟩ ↦ ?_⟩
  obtain ⟨h', hh'⟩ := hV.exists_factor (χ := f) rfl h
  obtain rfl : w = h'.mapPair ∘ (hV.mapPair ∘ D.v j) := funext fun l ↦
    (hh l).symm.trans ((Hom.mapPair_congr hh' (D.v j l)).symm.trans (Hom.mapPair_comp _ _ _))
  exact he.map h'

/-- Classifying points of two members factor through the part where both are met. -/
theorem Classifies.exists_factor (hψ : D.Classifies i ψ T w) (hψ' : D.Classifies j ψ' T w) :
    ∃ f : Localization.Away (D.κ j (D.g i)) →ₐ[k] S,
      f.comp (IsScalarTower.toAlgHom k (D.B j) _) = ψ' :=
  ⟨IsLocalization.Away.liftAlgHom (D.κ j (D.g i)) (hψ.isUnit hψ'),
    AlgHom.ext fun x ↦ IsLocalization.Away.lift_eq _ (hψ.isUnit hψ') x⟩

end GramAtlas

end LanglandsSpectral

end
