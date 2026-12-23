import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Exists
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.ReducedFamily

/-!
# Universal framed families of a closed subgroup

The universal reductions of the universal framed families of the group are universal framed
families of the subgroup, with the image comatrix.

## Main results

* `LanglandsSpectral.OrbitChart.exists_universalFrames`
-/

noncomputable section

universe u

open TensorProduct RightComodule HopfAlgebra
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral.OrbitChart

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'} (O : OrbitChart π) {n : ℕ}
  {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {μ : H →ₗ[k] k} {C : TwoChartCurve k}

/-- Over a member of a cover of an induced family, a change of parameters of its reduction comes
from a universal reduction over the points where two parameters are invertible. -/
private theorem isUnit_iff_exists_hom_of_member (hσ : IsSelfPairing c σ)
    (hc : FDComod.IsComatrix (k := k) c) (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) {a : ℕ}
    {B B' R : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing R]
    [Algebra k R] {T₀ : TwoChartTorsor H C B} {v₀ : Fin a → T₀.P₀.rows c × T₀.P₁.rows c}
    {U₁ : TwoChartTorsor H' C B'}
    {v₁ : Fin a → (U₁.P₀.rows fun i j ↦ π (c i j)) × U₁.P₁.rows fun i j ↦ π (c i j)}
    (hlift : ∃ (V : TwoChartTorsor H C B') (r : FamilyAlong π V U₁) (q : B →ₐ[k] B')
      (h : TwoChartTorsor.Hom q T₀ V), ∀ l, r.mapPair (h.mapPair (v₀ l)) = v₁ l)
    {T : TwoChartTorsor H C R} {U' : TwoChartTorsor H' C R} (r' : FamilyAlong π T U')
    {w : Fin a → T.P₀.rows c × T.P₁.rows c} {g : R}
    (hgcov : ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
      (T' : TwoChartTorsor H C R') (h : TwoChartTorsor.Hom f T T'), IsUnit (f g) ↔
        ∃ (ψ : B →ₐ[k] R') (h' : TwoChartTorsor.Hom ψ T₀ T'),
          ∀ j, h'.mapPair (v₀ j) = h.mapPair (w j))
    {Tᵢ : TwoChartTorsor H C (Localization.Away g)}
    {hT : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R (Localization.Away g)) T Tᵢ}
    {Uᵢ : TwoChartTorsor H' C (Localization.Away g)}
    (hU : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R (Localization.Away g)) U' Uᵢ)
    {rᵢ : FamilyAlong π Tᵢ Uᵢ} (hr : r'.Commutes rᵢ hT hU) {θ : B →ₐ[k] Localization.Away g}
    (hθ : TwoChartTorsor.Hom θ T₀ Tᵢ) (hθv : ∀ j, hθ.mapPair (v₀ j) = hT.mapPair (w j))
    {z : Localization.Away g}
    (hziff : ∀ (R' : Type u) [CommRing R'] [Algebra k R']
      (f : Localization.Away g →ₐ[k] R') (U'' : TwoChartTorsor H' C R')
      (h : TwoChartTorsor.Hom f Uᵢ U''), IsUnit (f z) ↔
        ∃ (ψ : B' →ₐ[k] R') (h' : TwoChartTorsor.Hom ψ U₁ U''),
          ∀ l, h'.mapPair (v₁ l) = h.mapPair (rᵢ.mapPair (hθ.mapPair (v₀ l))))
    {e : ℕ} {y : R} (hy : z * algebraMap R (Localization.Away g) g ^ e = algebraMap R _ y)
    {R' : Type u} [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R') {U'' : TwoChartTorsor H' C R'}
    (h : TwoChartTorsor.Hom f U' U'') :
    IsUnit (f (g * y)) ↔ ∃ (ψ : B' →ₐ[k] R') (h' : TwoChartTorsor.Hom ψ U₁ U''),
      ∀ j, h'.mapPair (v₁ j) = h.mapPair (r'.mapPair (w j)) := by
  -- the point over the member of the cover
  have key : IsUnit (f g) →
      ∃ (f' : Localization.Away g →ₐ[k] R') (e' : TwoChartTorsor.Hom f' Uᵢ U''),
        (IsUnit (f y) ↔ IsUnit (f' z)) ∧
          ∀ j, e'.mapPair (rᵢ.mapPair (hθ.mapPair (v₀ j))) =
            h.mapPair (r'.mapPair (w j)) := fun hug ↦ by
    obtain ⟨f', e', hf', he'⟩ :=
      hU.exists_hom_away (c := fun i j ↦ π (c i j)) h hug
    refine ⟨f', e', ?_, fun j ↦ ?_⟩
    · have hy' := congrArg f' hy
      rw [map_mul, map_pow, ← IsScalarTower.toAlgHom_apply k R _ g,
        ← IsScalarTower.toAlgHom_apply k R _ y, ← AlgHom.comp_apply f'
            (IsScalarTower.toAlgHom k R (Localization.Away g)),
        ← AlgHom.comp_apply f' (IsScalarTower.toAlgHom k R (Localization.Away g)), hf'] at hy'
      rw [← hy', IsUnit.mul_iff, and_iff_left (hug.pow _)]
    · rw [hθv, ← hr.mapPair, he']
  rw [map_mul, IsUnit.mul_iff]
  constructor
  · rintro ⟨hug, huy⟩
    obtain ⟨f', e', hiff, he'⟩ := key hug
    obtain ⟨ψ, h', hh'⟩ := (hziff R' f' U'' e').1 (hiff.1 huy)
    exact ⟨ψ, h', fun j ↦ (hh' j).trans (he' j)⟩
  · rintro ⟨ψ, h', hh'⟩
    obtain ⟨T₂, ⟨h₂⟩⟩ := T.exists_hom f
    obtain ⟨r'', hr''⟩ := r'.exists_familyAlong_hom h₂ h
    obtain ⟨V, r, q, l, hl⟩ := hlift
    obtain ⟨L, hL⟩ := r.exists_hom r'' hσ hc hμ htop h'
    have hug : IsUnit (f g) := (hgcov R' f T₂ h₂).2 ⟨_, L.comp l, fun j ↦ by
      refine (r''.bijective_mapPair hc).1 ?_
      rw [TwoChartTorsor.Hom.mapPair_comp, ← hL.mapPair, hl, hh', hr''.mapPair]⟩
    obtain ⟨f', e', hiff, he'⟩ := key hug
    exact ⟨hug, hiff.2 ((hziff R' f' U'' e').2
      ⟨ψ, h', fun j ↦ (hh' j).trans (he' j).symm⟩)⟩

variable [Algebra.FiniteType k H]

include O in
/-- **Finitely many universal framed families of a closed subgroup exist.** -/
theorem exists_universalFrames (hπ : Function.Surjective π) (hσ : IsSelfPairing c σ)
    (hc : FDComod.IsComatrix (k := k) c) (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) (m : ℤ) (a : ℕ) :
    ∃ F : UniversalFrames C (fun i j ↦ π (c i j)) m a, Finite F.ι := by
  classical
  obtain ⟨F, hF⟩ := ClassicalLanglands.BunG.exists_universalFrames (C := C) hσ hc hμ htop m a
  choose J hJ B' cB aB U v hfp hcech hfr hlift hcov hext using fun i : F.ι ↦
    haveI := F.finitePresentation i
    O.exists_reducedFamilies hπ hσ hc hμ htop (F.surjective_cech i) (F.isFrame i)
      fun R _ _ T' ψ ψ' h h' hh ↦ by
        obtain ⟨e, e₀, e₁, e₂⟩ := F.ext i R T' ψ ψ' h h' hh
        exact ⟨e, Prod.ext e₀ (Prod.ext e₁ e₂)⟩
  refine ⟨{
    ι := (i : F.ι) × J i
    B := fun i ↦ B' i.1 i.2
    finitePresentation := fun i ↦ hfp i.1 i.2
    U := fun i ↦ U i.1 i.2
    v := fun i ↦ v i.1 i.2
    surjective_cech := fun i ↦ hcech i.1 i.2
    isFrame := fun i ↦ hfr i.1 i.2
    cover := ?_
    ext := fun i R _ _ T ψ ψ' h h' hh ↦ by
      obtain ⟨e, em⟩ := hext i.1 i.2 R T ψ ψ' h h' hh
      exact ⟨e, congrArg (·.1) em, congrArg (·.2.1) em, congrArg (·.2.2) em⟩ }, ?_⟩
  · intro R _ _ U' w hw₀ hw
    obtain ⟨T, ⟨r'⟩⟩ := exists_familyAlong π hσ hc hμ htop U'
    obtain ⟨w, rfl⟩ : ∃ w' : Fin a → T.P₀.rows c × T.P₁.rows c,
        (fun j ↦ r'.mapPair (w' j)) = w :=
      ⟨fun j ↦ ((r'.bijective_mapPair hc).2 (w j)).choose,
        funext fun j ↦ ((r'.bijective_mapPair hc).2 (w j)).choose_spec⟩
    obtain ⟨g, hg, hgcov⟩ := F.cover R T w ((r'.surjective_cech_iff hc _).1 hw₀)
      ((r'.isFrame_mapPair_iff hc m w).1 hw)
    let p := fun i ↦ IsScalarTower.toAlgHom k R (Localization.Away (g i))
    choose Tᵢ hT' using fun i ↦ T.exists_hom (p i)
    have hT := fun i ↦ (hT' i).some
    choose Uᵢ hU' using fun i ↦ U'.exists_hom (p i)
    have hU := fun i ↦ (hU' i).some
    choose rᵢ hr using fun i ↦ r'.exists_familyAlong_hom (hT i) (hU i)
    choose θ hθ hθv using fun i ↦ (hgcov i _ (p i) (Tᵢ i) (hT i)).1
      (IsLocalization.Away.algebraMap_isUnit (g i))
    choose z hz hziff using fun i ↦ hcov i _ (Tᵢ i) (Uᵢ i) (rᵢ i) (θ i) (hθ i)
    choose e y hy using fun i : (i : F.ι) × J i ↦ IsLocalization.Away.surj (g i.1) (z i.1 i.2)
    refine ⟨fun i ↦ g i.1 * y i, ?_, fun i R' _ _ f U'' h ↦ ?_⟩
    · by_contra hne
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
      let _ := Ideal.Quotient.field M
      obtain ⟨i, hi⟩ : ∃ i, g i ∉ M := by
        by_contra! hall
        exact hM.ne_top
          (top_le_iff.1 (hg.ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 hall))))
      let f : Localization.Away (g i) →ₐ[k] R ⧸ M :=
        IsLocalization.liftAlgHom (M := Submonoid.powers (g i)) (f := Ideal.Quotient.mkₐ k M)
          fun x ↦ by
            obtain ⟨x, l, rfl⟩ := x
            simpa using (IsUnit.mk0 _ fun h ↦ hi (Ideal.Quotient.eq_zero_iff_mem.1 h)).pow l
      have hf : ∀ x, f (algebraMap R _ x) = Ideal.Quotient.mk M x := fun x ↦
        IsLocalization.lift_eq _ x
      obtain ⟨j, hj⟩ : ∃ j, f (z i j) ≠ 0 := by
        by_contra! hall
        refine one_ne_zero (α := R ⧸ M) ((map_one f).symm.trans ?_)
        exact RingHom.mem_ker.1 ((Ideal.span_le.2 (Set.range_subset_iff.2 hall) :
          Ideal.span (Set.range (z i)) ≤ RingHom.ker f) (hz i ▸ Submodule.mem_top))
      have hyM : y ⟨i, j⟩ ∈ M :=
        (hM.isPrime.mem_or_mem (hle (Ideal.subset_span ⟨⟨i, j⟩, rfl⟩))).resolve_left hi
      have h2 := congrArg f (hy ⟨i, j⟩)
      rw [map_mul, map_pow, hf, hf, Ideal.Quotient.eq_zero_iff_mem.2 hyM, mul_eq_zero] at h2
      exact hj (h2.resolve_right
        (pow_ne_zero _ fun h ↦ hi (Ideal.Quotient.eq_zero_iff_mem.1 h)))
    exact isUnit_iff_exists_hom_of_member hσ hc hμ htop (hlift i.1 i.2) r' (hgcov i.1) (hU i.1)
      (hr i.1) (hθ i.1) (hθv i.1) (hziff i.1 i.2) (hy i) f h
  · have := hJ
    exact (inferInstance : Finite ((i : F.ι) × J i))

end LanglandsSpectral.OrbitChart
