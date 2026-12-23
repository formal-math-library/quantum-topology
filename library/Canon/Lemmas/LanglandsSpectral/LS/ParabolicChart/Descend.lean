import Canon.Lemmas.ClassicalLanglands.BunG.PointsDescend.Family
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction

/-!
# Families of torsors of a closed subgroup descend

The induced family descends to a subalgebra of finite type of the parameters, and so do its orbit
points after enlarging the subalgebra, hence the family itself.

## Main results

* `LanglandsSpectral.OrbitChart.IsPoint.exists_factor`
* `LanglandsSpectral.OrbitChart.exists_descend`
-/

noncomputable section

universe u

open TensorProduct Coalgebra RightComodule RightComodule.IsAlgebraCoaction HopfAlgebra
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral.OrbitChart

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} (O : OrbitChart π)

/-- An orbit point comes from a torsor mapping injectively that sees its values and the
coefficients of a relation between them. -/
theorem IsPoint.exists_factor {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] {χ : B' →ₐ[k] B} {P' : AffineTorsor k H B'} {P : AffineTorsor k H B}
    (j : AffineTorsor.Hom χ P' P) (hj : Function.Injective j.toAlgHom) {ψ : O.Q →ₐ[k] P.A}
    (hψ : O.IsPoint P ψ) {a : Fin O.m → P.A} (ha : ∑ l, a l * ψ (O.q l) = 1)
    (hψr : ∀ x, ψ x ∈ j.toAlgHom.range) (har : ∀ l, a l ∈ j.toAlgHom.range) :
    ∃ φ : O.Q →ₐ[k] P'.A, O.IsPoint P' φ ∧ j.toAlgHom.comp φ = ψ := by
  let φ := (AlgEquiv.ofInjective j.toAlgHom hj).symm.toAlgHom.comp
    (ψ.codRestrict j.toAlgHom.range hψr)
  have hφ : ∀ x, j.toAlgHom (φ x) = ψ x := fun x ↦ congrArg Subtype.val
    ((AlgEquiv.ofInjective j.toAlgHom hj).apply_symm_apply ⟨ψ x, hψr x⟩)
  refine ⟨φ, ⟨LinearMap.ext fun x ↦ ?_, ?_⟩, AlgHom.ext hφ⟩
  · refine Module.Flat.rTensor_preserves_injective_linearMap (M := H) j.toAlgHom.toLinearMap hj ?_
    simp only [LinearMap.comp_apply]
    rw [j.isEquivariant.apply, ← LinearMap.rTensor_comp_apply,
      show j.toAlgHom.toLinearMap ∘ₗ φ.toLinearMap = ψ.toLinearMap from LinearMap.ext hφ,
      hψ.isEquivariant.apply]
    exact congrArg P.coaction.coact (hφ x).symm
  · choose b hb using har
    rw [Ideal.eq_top_iff_one, show (1 : P'.A) = ∑ l, b l * φ (O.q l) from hj (by
      rw [map_one, map_sum, ← ha]
      exact Finset.sum_congr rfl fun l _ ↦
        ((map_mul _ _ _).trans (congrArg₂ (· * ·) (hb l) (hφ _))).symm)]
    exact Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)


/-- An orbit point over a chart is defined over all large enough parameters. -/
theorem exists_finset_point {B : Type u} [CommRing B] [Algebra k B] {P : AffineTorsor k H B}
    {ψ : O.Q →ₐ[k] P.A} (hψ : O.IsPoint P ψ) {B₁ : Type u} [CommRing B₁] [Algebra k B₁]
    {χ₁ : B₁ →ₐ[k] B} {P₁ : AffineTorsor k H B₁} (j₁ : AffineTorsor.Hom χ₁ P₁ P) :
    ∃ s : Finset B, ∀ (B' : Type u) [CommRing B'] [Algebra k B'] (χ : B' →ₐ[k] B)
      (P' : AffineTorsor k H B') (j : AffineTorsor.Hom χ P' P), Function.Injective χ →
        Set.range j₁.toAlgHom ⊆ Set.range j.toAlgHom → (s : Set B) ⊆ Set.range χ →
          ∃ φ : O.Q →ₐ[k] P'.A, O.IsPoint P' φ ∧ j.toAlgHom.comp φ = ψ := by
  classical
  obtain ⟨G, hG⟩ := O.fg
  obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (hψ.span_eq_top ▸ Submodule.mem_top :
    (1 : P.A) ∈ Ideal.span (Set.range fun l ↦ ψ (O.q l)))
  choose s hs using j₁.exists_finset_mem_range
  have hGQ : ∀ g ∈ G, g ∈ O.Q := fun g hg ↦ hG ▸ Algebra.subset_adjoin hg
  let X : Finset P.A := (G.attach.image fun g : {x // x ∈ G} ↦ ψ ⟨g, hGQ g g.2⟩) ∪
      Finset.univ.image a
  refine ⟨X.biUnion s, fun B' _ _ χ P' j hχ hj hst ↦ ?_⟩
  rw [Finset.coe_biUnion, Set.iUnion₂_subset_iff] at hst
  have hX : ∀ x ∈ X, x ∈ j.toAlgHom.range := fun x hx ↦ hs x B' χ P' j hj (hst x hx)
  refine IsPoint.exists_factor O j (j.injective hχ) hψ ha (fun x ↦ ?_) fun l ↦
    hX _ (Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ l)))
  obtain ⟨x, hx⟩ := x
  have hx' : x ∈ Algebra.adjoin k (G : Set H) := hG.symm ▸ hx
  induction hx' using Algebra.adjoin_induction with
  | mem y hy =>
    exact hX _ (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩))
  | algebraMap r =>
    rw [show (⟨algebraMap k H r, hx⟩ : O.Q) = algebraMap k O.Q r from rfl, AlgHom.commutes]
    exact algebraMap_mem _ r
  | add u v hu hv ihu ihv =>
    rw [show (⟨u + v, hx⟩ : O.Q) = ⟨u, hG ▸ hu⟩ + ⟨v, hG ▸ hv⟩ from rfl, map_add]
    exact add_mem (ihu _) (ihv _)
  | mul u v hu hv ihu ihv =>
    rw [show (⟨u * v, hx⟩ : O.Q) = ⟨u, hG ▸ hu⟩ * ⟨v, hG ▸ hv⟩ from rfl, map_mul]
    exact mul_mem (ihu _) (ihv _)

variable {C : TwoChartCurve k} [Algebra.FinitePresentation k H] {n : ℕ}
  {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {μ : H →ₗ[k] k}

include O in
/-- **Families of torsors of the subgroup come from subalgebras of finite type of the
parameters.** -/
theorem exists_descend (hπ : Function.Surjective π) (hσ : IsSelfPairing c σ)
    (hc : FDComod.IsComatrix (k := k) c) (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    {R : Type u} [CommRing R] [Algebra k R] (U : TwoChartTorsor H' C R) :
    ∃ (S : Subalgebra k R) (U₀ : TwoChartTorsor H' C S), S.FG ∧
      Nonempty (TwoChartTorsor.Hom S.val U₀ U) := by
  obtain ⟨T, ⟨r⟩⟩ := exists_familyAlong π hσ hc hμ htop U
  obtain ⟨ψ₀, ψ₁, h₀, h₁, heq, e₀, e₁⟩ := r.exists_points O
  obtain ⟨S₁, T₁, hS₁, ⟨g₁⟩⟩ := T.exists_descend hc hμ htop
  obtain ⟨s₀, hs₀⟩ := O.exists_finset_point h₀ g₁.hom₀
  obtain ⟨s₁, hs₁⟩ := O.exists_finset_point h₁ g₁.hom₁
  obtain ⟨S₂, hS₂, hS₂'⟩ := exists_fg_subset_range C.A₀ s₀
  obtain ⟨S₃, hS₃, hS₃'⟩ := exists_fg_subset_range C.A₁ s₁
  let S := S₁ ⊔ S₂ ⊔ S₃
  let i : S₁ →ₐ[k] S :=
    Subalgebra.inclusion (le_sup_left.trans le_sup_left : S₁ ≤ S)
  obtain ⟨T', ⟨g⟩⟩ := T₁.exists_hom i
  obtain ⟨e, ⟨he₀, he₁, -⟩, -⟩ := g.existsUnique_factor (χ := S.val) (fun _ ↦ rfl) g₁
  obtain ⟨φ₀, hφ₀, hφ₀e⟩ := hs₀ _ _ _ e.hom₀
    (map_id_injective C.A₀ S.val Subtype.val_injective)
    (by rintro _ ⟨x, rfl⟩; exact ⟨g.map₀ x, DFunLike.congr_fun he₀ x⟩)
    (hS₂' S (le_sup_right.trans le_sup_left))
  obtain ⟨φ₁, hφ₁, hφ₁e⟩ := hs₁ _ _ _ e.hom₁
    (map_id_injective C.A₁ S.val Subtype.val_injective)
    (by rintro _ ⟨x, rfl⟩; exact ⟨g.map₁ x, DFunLike.congr_fun he₁ x⟩)
    (hS₃' S le_sup_right)
  have hag : T'.ι₀.toAlgHom.comp φ₀ = T'.ι₁.toAlgHom.comp φ₁ := by
    refine AlgHom.ext fun x ↦ e.homOverlap.injective
      (map_id_injective C.A S.val Subtype.val_injective) ?_
    show (e.map.comp T'.ι₀.toAlgHom) (φ₀ x) = (e.map.comp T'.ι₁.toAlgHom) (φ₁ x)
    rw [e.comm₀, e.comm₁]
    show T.ι₀.toAlgHom (e.map₀ (φ₀ x)) = T.ι₁.toAlgHom (e.map₁ (φ₁ x))
    rw [show e.map₀ (φ₀ x) = ψ₀ x from DFunLike.congr_fun hφ₀e x,
      show e.map₁ (φ₁ x) = ψ₁ x from DFunLike.congr_fun hφ₁e x]
    exact DFunLike.congr_fun heq x
  obtain ⟨U₀, r₀, q₀, q₁, q, k₀, k₁, k'⟩ := O.exists_familyReduction hπ hφ₀ hφ₁ hag
  obtain ⟨h', -⟩ := r₀.exists_hom_reduction r q₀ q₁ q k₀ k₁ k' e
    (fun x ↦ (congrArg r.hom₀.toAlgHom (DFunLike.congr_fun hφ₀e x)).trans (e₀ x))
    fun x ↦ (congrArg r.hom₁.toAlgHom (DFunLike.congr_fun hφ₁e x)).trans (e₁ x)
  exact ⟨S, U₀, (hS₁.sup hS₂).sup hS₃, ⟨h'⟩⟩

end LanglandsSpectral.OrbitChart
