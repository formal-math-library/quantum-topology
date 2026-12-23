/-
Linear algebra of the excision isomorphisms of instanton homology.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.GradedTriangle

/-!
# Linear algebra of crosswise gluings

Instanton homology turns a crosswise gluing of two closed 3-manifolds into a tensor product of
generalised eigenspaces, on which the operators of surfaces act as derivations. If the factor of one
of the manifolds is a line, then the other one keeps its summands, up to a shift of the grading
modulo two.

## Main results

* `FurtherProofs.InstantonKnot.GradedOperators.exists_finrank_summand_eq`: gluing with a line
  along surfaces.
* `FurtherProofs.InstantonKnot.GradedOperators.exists_finrank_summand_add_eq`: gluing along tori,
  where the genus grows.
* `FurtherProofs.InstantonKnot.topEigenspace_smul_add`: copies of a surface and a torus.
* `FurtherProofs.InstantonKnot.finrank_eq_one_of_bijOn`: the factors of a line are lines.
-/

open scoped TensorProduct
open Set Module InstantonFloer.Admissible
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {A B P : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup P] [Module ℂ P]

/-- Generalised eigenvalues of commuting operators add. -/
theorem mem_maxGenEigenspace_add {X Y : End ℂ A} (h : Commute X Y) {z w : ℂ} {x : A}
    (hx : x ∈ End.maxGenEigenspace X z) (hy : x ∈ End.maxGenEigenspace Y w) :
    x ∈ End.maxGenEigenspace (X + Y) (z + w) := by
  rw [End.mem_maxGenEigenspace] at hx hy ⊢
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  set X' := X - z • (1 : End ℂ A)
  set Y' := Y - w • (1 : End ℂ A)
  have hc : Commute X' Y' := (h.sub_left ((Commute.one_left Y).smul_left z)).sub_right
    ((Commute.one_right _).smul_right w)
  have hX : X + Y - (z + w) • (1 : End ℂ A) = X' + Y' := by
    simp only [X', Y']
    module
  refine ⟨m + n, ?_⟩
  rw [hX, hc.add_pow', LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have h0 : (X' ^ ij.1 * Y' ^ ij.2) x = 0 := by
    have hij' := Finset.mem_antidiagonal.1 hij
    obtain h1 | h1 : m ≤ ij.1 ∨ n ≤ ij.2 := by omega
    · rw [(hc.pow_pow _ _).eq, ← Nat.sub_add_cancel h1, pow_add]
      simp [hm]
    · rw [← Nat.sub_add_cancel h1, pow_add]
      simp [hn]
  rw [LinearMap.smul_apply, h0, smul_zero]

/-- The generalised eigenvalues of a multiple. -/
theorem mem_maxGenEigenspace_smul {X : End ℂ A} {z : ℂ} {x : A} (c : ℂ)
    (hx : x ∈ End.maxGenEigenspace X z) : x ∈ End.maxGenEigenspace (c • X) (c * z) := by
  rw [End.mem_maxGenEigenspace] at hx ⊢
  obtain ⟨m, hm⟩ := hx
  refine ⟨m, ?_⟩
  rw [show c • X - (c * z) • (1 : End ℂ A) = c • (X - z • 1) by module, smul_pow,
    LinearMap.smul_apply, hm, smul_zero]

/-- Copies of a surface and a torus have the same top part. -/
theorem topEigenspace_smul_add {R T Q : End ℂ A} (hRT : Commute R T)
    (hT : End.maxGenEigenspace Q 2 ≤ End.maxGenEigenspace T 0) {k : ℕ} (hk : 0 < k) {g h : ℤ}
    (hh : h - 1 = k * (g - 1)) :
    topEigenspace ((k : ℂ) • R + T) Q h = topEigenspace R Q g := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hz : 2 * (h : ℂ) - 2 = k * (2 * (g : ℂ) - 2) := by
    have := congrArg (Int.cast : ℤ → ℂ) hh
    push_cast at this
    linear_combination 2 * this
  ext x
  refine and_congr_left fun hQ => ⟨fun hx => ?_, fun hx => ?_⟩
  · have hc : Commute ((k : ℂ) • R + T) ((-1 : ℂ) • T) :=
      ((hRT.smul_left _).add_left (Commute.refl T)).smul_right _
    have h1 := mem_maxGenEigenspace_smul (k : ℂ)⁻¹ (mem_maxGenEigenspace_add hc hx
      (mem_maxGenEigenspace_smul (-1) (hT hQ)))
    rwa [neg_one_smul, add_neg_cancel_right, smul_smul, inv_mul_cancel₀ hk', one_smul, mul_zero,
      add_zero, hz, inv_mul_cancel_left₀ hk'] at h1
  · have h1 := mem_maxGenEigenspace_add (hRT.smul_left (k : ℂ))
      (mem_maxGenEigenspace_smul (k : ℂ) hx) (hT hQ)
    rwa [add_zero, ← hz] at h1

section Gluing

variable {S : Submodule ℂ A} {S' : Submodule ℂ P} {U : Submodule ℂ B} {e : A →ₗ[ℂ] P →ₗ[ℂ] B}
  (he : BijOn (TensorProduct.lift e) (Submodule.map₂ (TensorProduct.mk ℂ A P) S S') U)
include he

/-- A vector of the second factor gives an injection of the first one. -/
theorem injOn_flip {y : P} (hy : y ∈ S') (h0 : y ≠ 0) : InjOn (e.flip y) S := by
  intro x hx x' hx' h
  have h1 : x ⊗ₜ[ℂ] y = x' ⊗ₜ[ℂ] y := he.injOn (Submodule.apply_mem_map₂ _ hx hy)
    (Submodule.apply_mem_map₂ _ hx' hy) (by simpa using h)
  obtain ⟨f, hf⟩ := not_forall.1 fun h => h0 ((Module.forall_dual_apply_eq_zero_iff ℂ y).1 h)
  have h2 := congrArg (TensorProduct.rid ℂ A ∘ f.lTensor A) h1
  simpa [hf] using h2

theorem map_flip {y : P} (hy : S' = Submodule.span ℂ {y}) : S.map (e.flip y) = U := by
  subst hy
  rw [Submodule.map₂_span_singleton_eq_map_flip] at he
  refine SetLike.coe_injective ?_
  rw [← he.image_eq, Submodule.map_coe, Submodule.map_coe, image_image]
  exact image_congr fun x _ => by simp

/-- If a tensor product is a line, then so is each factor. -/
theorem finrank_eq_one_of_bijOn [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    (hU : finrank ℂ U = 1) : finrank ℂ S = 1 := by
  have hU' : U ≠ ⊥ := by
    rintro rfl
    simp at hU
  obtain ⟨u, hu, hu0⟩ := U.ne_bot_iff.1 hU'
  obtain ⟨t, ht, rfl⟩ := he.surjOn hu
  have hS' : S' ≠ ⊥ := by
    rintro rfl
    rw [Submodule.map₂_bot_right] at ht
    exact hu0 (by rw [(Submodule.mem_bot ℂ).1 ht, map_zero])
  have hS : S ≠ ⊥ := by
    rintro rfl
    rw [Submodule.map₂_bot_left] at ht
    exact hu0 (by rw [(Submodule.mem_bot ℂ).1 ht, map_zero])
  obtain ⟨y, hy, hy0⟩ := S'.ne_bot_iff.1 hS'
  have h1 (x : A) (hx : x ∈ S) : e.flip y x ∈ U := by
    simpa using he.mapsTo (Submodule.apply_mem_map₂ _ hx hy)
  refine le_antisymm (hU ▸ LinearMap.finrank_le_finrank_of_injective
    (f := (e.flip y).restrict h1) fun a b hab => Subtype.ext (injOn_flip he hy hy0 a.2 b.2
      (congrArg Subtype.val hab))) (Submodule.one_le_finrank_iff.2 hS)

end Gluing

/-- The derivation of a tensor product given by two operators. -/
def tensorDerivation (X : End ℂ A) (Y : End ℂ P) : End ℂ (A ⊗[ℂ] P) :=
  X.rTensor P + Y.lTensor A

theorem tensorDerivation_mem {X : End ℂ A} {Y : End ℂ P} {S : Submodule ℂ A} {S' : Submodule ℂ P}
    (hS : ∀ x ∈ S, X x ∈ S) (hS' : ∀ y ∈ S', Y y ∈ S') {t : A ⊗[ℂ] P}
    (ht : t ∈ Submodule.map₂ (TensorProduct.mk ℂ A P) S S') :
    tensorDerivation X Y t ∈ Submodule.map₂ (TensorProduct.mk ℂ A P) S S' := by
  have h : Submodule.map₂ (TensorProduct.mk ℂ A P) S S' ≤
      (Submodule.map₂ (TensorProduct.mk ℂ A P) S S').comap (tensorDerivation X Y) :=
    Submodule.map₂_le.2 fun x hx y hy => add_mem (Submodule.apply_mem_map₂ _ (hS x hx) hy)
      (Submodule.apply_mem_map₂ _ hx (hS' y hy))
  exact h ht

/-- Generalised eigenvalues add in tensor products. -/
theorem tmul_mem_maxGenEigenspace {X : End ℂ A} {Y : End ℂ P} {z w : ℂ} {x : A} {y : P}
    (hx : x ∈ End.maxGenEigenspace X z) (hy : y ∈ End.maxGenEigenspace Y w) :
    x ⊗ₜ[ℂ] y ∈ End.maxGenEigenspace (tensorDerivation X Y) (z + w) := by
  refine mem_maxGenEigenspace_add ?_ ?_ ?_
  · exact LinearMap.ext fun t => by
      rw [Module.End.mul_apply, Module.End.mul_apply, ← LinearMap.comp_apply,
        ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  · exact apply_mem_maxGenEigenspace (a := (TensorProduct.mk ℂ A P).flip y) (fun x => by simp) hx
  · exact apply_mem_maxGenEigenspace (a := TensorProduct.mk ℂ A P x) (fun x => by simp) hy

/-- The generalised eigenspace in a tensor product of invariant subspaces for an eigenvalue that is
a sum of eigenvalues in one way only. -/
theorem map₂_inf_maxGenEigenspace [FiniteDimensional ℂ A] [FiniteDimensional ℂ P] {X : End ℂ A}
    {Y : End ℂ P} {S : Submodule ℂ A} {S' : Submodule ℂ P} (hS : ∀ x ∈ S, X x ∈ S)
    (hS' : ∀ y ∈ S', Y y ∈ S') {z₀ w₀ : ℂ}
    (h : ∀ z w, z + w = z₀ + w₀ → S ⊓ End.maxGenEigenspace X z ≠ ⊥ →
      S' ⊓ End.maxGenEigenspace Y w ≠ ⊥ → z = z₀ ∧ w = w₀) :
    Submodule.map₂ (TensorProduct.mk ℂ A P) S S' ⊓
        End.maxGenEigenspace (tensorDerivation X Y) (z₀ + w₀) =
      Submodule.map₂ (TensorProduct.mk ℂ A P) (S ⊓ End.maxGenEigenspace X z₀)
        (S' ⊓ End.maxGenEigenspace Y w₀) := by
  have hle (z w : ℂ) : Submodule.map₂ (TensorProduct.mk ℂ A P) (S ⊓ End.maxGenEigenspace X z)
      (S' ⊓ End.maxGenEigenspace Y w) ≤ End.maxGenEigenspace (tensorDerivation X Y) (z + w) :=
    Submodule.map₂_le.2 fun x hx y hy => tmul_mem_maxGenEigenspace hx.2 hy.2
  refine le_antisymm (fun t ht => ?_)
    (le_inf (Submodule.map₂_le_map₂ inf_le_left inf_le_left) (hle z₀ w₀))
  have h1 : Submodule.map₂ (TensorProduct.mk ℂ A P) S S' ≤
      Submodule.map₂ (TensorProduct.mk ℂ A P) (S ⊓ End.maxGenEigenspace X z₀)
        (S' ⊓ End.maxGenEigenspace Y w₀) ⊔
          ⨆ (u : ℂ) (_ : u ≠ z₀ + w₀), End.maxGenEigenspace (tensorDerivation X Y) u := by
    have hX : S = ⨆ z, S ⊓ End.maxGenEigenspace X z :=
      Submodule.eq_iSup_inf_genEigenspace ⊤ hS (End.iSup_maxGenEigenspace_eq_top X)
    have hY : S' = ⨆ w, S' ⊓ End.maxGenEigenspace Y w :=
      Submodule.eq_iSup_inf_genEigenspace ⊤ hS' (End.iSup_maxGenEigenspace_eq_top Y)
    conv_lhs => rw [hX, hY]
    simp only [Submodule.map₂_iSup_left, Submodule.map₂_iSup_right]
    refine iSup_le fun w => iSup_le fun z => ?_
    by_cases hzw : z + w = z₀ + w₀
    · by_cases hz : S ⊓ End.maxGenEigenspace X z = ⊥
      · rw [hz, Submodule.map₂_bot_left]
        exact bot_le
      by_cases hw : S' ⊓ End.maxGenEigenspace Y w = ⊥
      · rw [hw, Submodule.map₂_bot_right]
        exact bot_le
      obtain ⟨rfl, rfl⟩ := h z w hzw hz hw
      exact le_sup_left
    · exact ((hle z w).trans (le_iSup₂_of_le (z + w) hzw le_rfl)).trans le_sup_right
  obtain ⟨n, hn, n', hn', rfl⟩ := Submodule.mem_sup.1 (h1 ht.1)
  have h2 : n' ∈ End.maxGenEigenspace (tensorDerivation X Y) (z₀ + w₀) := by
    have := sub_mem ht.2 (hle z₀ w₀ hn)
    rwa [add_sub_cancel_left] at this
  rw [Submodule.disjoint_def.1 (End.independent_maxGenEigenspace _ (z₀ + w₀)) _ h2 hn', add_zero]
  exact hn

namespace GradedOperators

/-- A line has a parity. -/
theorem exists_eq_span_singleton (L : GradedOperators P) {h : ℤ}
    (hline : finrank ℂ ↥(topEigenspace L.surface L.point h) = 1) :
    ∃ (r : ZMod 2) (y : P), y ≠ 0 ∧ y ∈ L.part r ∧
      topEigenspace L.surface L.point h = Submodule.span ℂ {y} := by
  have hL : IsGradedBy (topEigenspace L.surface L.point h) L.part := by
    have h0 : IsGradedBy ⊤ L.part := ⟨L.isCompl.disjoint, by simp [L.isCompl.sup_eq_top]⟩
    have h' := (h0.inf_maxGenEigenspace L.surface_mem (2 * (h : ℂ) - 2)).inf_maxGenEigenspace
      L.point_mem 2
    rwa [top_inf_eq] at h'
  have : Module.Finite ℂ ↥(topEigenspace L.surface L.point h) :=
    Module.finite_of_finrank_pos (hline ▸ one_pos)
  have key {y : P} (hy : y ∈ topEigenspace L.surface L.point h) (hy0 : y ≠ 0) :
      topEigenspace L.surface L.point h = Submodule.span ℂ {y} :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hy)
      ((finrank_span_singleton hy0).trans hline.symm)).symm
  obtain ⟨v, hv0, -⟩ := finrank_eq_one_iff'.1 hline
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hL.2 v.2)
  by_cases hy0 : y = 0
  · have hz0 : z ≠ 0 := by
      rintro rfl
      exact hv0 (Subtype.ext (by rw [← hyz, hy0, add_zero]; rfl))
    exact ⟨1, z, hz0, hz.2, key hz.1 hz0⟩
  · exact ⟨0, y, hy0, hy.2, key hy.1 hy0⟩

/-- An isomorphism of the top parts with the product by a line keeps the summands. -/
theorem exists_finrank_summand_eq_of_bijOn [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    (G : GradedOperators A) (L : GradedOperators P) (G' : GradedOperators B) {g h g' : ℤ}
    {e : A →ₗ[ℂ] P →ₗ[ℂ] B} {s : ZMod 2}
    (hs : ∀ p q, ∀ x ∈ G.part p, ∀ y ∈ L.part q, e x y ∈ G'.part (p + q + s))
    (hgrading : ∀ x y, G'.grading (e x y) = e (G.grading x) y + e x (L.grading y))
    (he : BijOn (TensorProduct.lift e) (Submodule.map₂ (TensorProduct.mk ℂ A P)
      (topEigenspace G.surface G.point g) (topEigenspace L.surface L.point h))
      (topEigenspace G'.surface G'.point g'))
    (hline : finrank ℂ ↥(topEigenspace L.surface L.point h) = 1)
    (hnull : topEigenspace L.surface L.point h ≤ End.maxGenEigenspace L.grading 0) :
    ∃ s', ∀ i q, finrank ℂ ↥(G.summand g i ⊓ G.part q) =
      finrank ℂ ↥(G'.summand g' i ⊓ G'.part (q + s')) := by
  obtain ⟨r, y, hy0, hyr, hy⟩ := L.exists_eq_span_singleton hline
  have hyt : y ∈ topEigenspace L.surface L.point h := hy ▸ Submodule.mem_span_singleton_self y
  have hyg : L.grading y = 0 := by
    have h1 : L.grading y ∈ topEigenspace L.surface L.point h :=
      ⟨End.mapsTo_maxGenEigenspace_of_comm L.commute_surface_grading _ hyt.1,
        End.mapsTo_maxGenEigenspace_of_comm L.commute_point_grading _ hyt.2⟩
    rw [hy] at h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
    have h2 : y ∈ End.maxGenEigenspace L.grading c :=
      (End.genEigenspace L.grading c).monotone le_top (End.mem_eigenspace_iff.2 hc.symm)
    obtain rfl : c = 0 := by
      by_contra h0
      exact hy0 (Submodule.disjoint_def.1 (End.disjoint_genEigenspace L.grading h0 ⊤ ⊤) y h2
        (hnull hyt))
    rw [← hc, zero_smul]
  have hφ (x : A) : e.flip y (G.grading x) = G'.grading (e.flip y x) := by
    simp [hgrading, hyg]
  have hp (p : ZMod 2) (x : A) (hx : x ∈ G.part p) : e.flip y x ∈ G'.part (p + (r + s)) := by
    rw [← add_assoc]
    exact hs p r x hx y hyr
  refine ⟨r + s, fun i q => ?_⟩
  have h1 := map_inf_maxGenEigenspace_eq (a := e.flip y) (b := (0 : B →ₗ[ℂ] B))
    (S := topEigenspace G.surface G.point g) (T := topEigenspace G'.surface G'.point g') hφ
    (fun x hx => ⟨End.mapsTo_maxGenEigenspace_of_comm G.commute_surface_grading _ hx.1,
      End.mapsTo_maxGenEigenspace_of_comm G.commute_point_grading _ hx.2⟩)
    (by rw [map_flip he hy, LinearMap.ker_zero, top_inf_eq]) (2 * (i : ℂ))
  have h2 := map_inf_eq_of_exact (G.isGradedBy_summand (g := g) i)
    (G'.isGradedBy_summand (g := g') i) hp h1 q
  rw [LinearMap.ker_zero, top_inf_eq] at h2
  have hinj : Function.Injective ((e.flip y).domRestrict (G.summand g i ⊓ G.part q)) :=
    fun a b hab => Subtype.ext (injOn_flip he hyt hy0 a.2.1.1 b.2.1.1 hab)
  rw [← h2, (LinearEquiv.ofInjective _ hinj).finrank_eq, LinearMap.range_domRestrict]

/-- A gluing with a line along the surfaces keeps the summands. -/
theorem exists_finrank_summand_eq [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    (G : GradedOperators A) (L : GradedOperators P)
    (G' : GradedOperators B) {g : ℤ} {e : A →ₗ[ℂ] P →ₗ[ℂ] B} {s : ZMod 2}
    (hs : ∀ p q, ∀ x ∈ G.part p, ∀ y ∈ L.part q, e x y ∈ G'.part (p + q + s))
    (hgrading : ∀ x y, G'.grading (e x y) = e (G.grading x) y + e x (L.grading y))
    (he : BijOn (TensorProduct.lift e) (Submodule.map₂ (TensorProduct.mk ℂ A P)
      (topEigenspace G.surface G.point g) (topEigenspace L.surface L.point g))
      (topEigenspace G'.surface G'.point g))
    (hline : finrank ℂ ↥(topEigenspace L.surface L.point g) = 1)
    (hnull : topEigenspace L.surface L.point g ≤ End.maxGenEigenspace L.grading 0) :
    ∃ s', ∀ i q, finrank ℂ ↥(G.summand g i ⊓ G.part q) =
      finrank ℂ ↥(G'.summand g i ⊓ G'.part (q + s')) :=
  exists_finrank_summand_eq_of_bijOn G L G' hs hgrading he hline hnull

/-- **A gluing along tori keeps the summands**, and the genus grows. -/
theorem exists_finrank_summand_add_eq [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [FiniteDimensional ℂ P] (G : GradedOperators A) (L : GradedOperators P)
    (G' : GradedOperators B) {g h : ℤ} {e : A →ₗ[ℂ] P →ₗ[ℂ] B} {s : ZMod 2}
    (hs : ∀ p q, ∀ x ∈ G.part p, ∀ y ∈ L.part q, e x y ∈ G'.part (p + q + s))
    (hsurface : ∀ x y, G'.surface (e x y) = e (G.surface x) y + e x (L.surface y))
    (hgrading : ∀ x y, G'.grading (e x y) = e (G.grading x) y + e x (L.grading y))
    (he : BijOn (TensorProduct.lift e) (Submodule.map₂ (TensorProduct.mk ℂ A P)
      (End.maxGenEigenspace G.point 2) (End.maxGenEigenspace L.point 2))
      (End.maxGenEigenspace G'.point 2))
    (hG : ∀ z, End.maxGenEigenspace G.surface z ⊓ End.maxGenEigenspace G.point 2 ≠ ⊥ →
      ∃ k : ℤ, k < g ∧ z = 2 * k)
    (hL : ∀ z, End.maxGenEigenspace L.surface z ⊓ End.maxGenEigenspace L.point 2 ≠ ⊥ →
      ∃ k : ℤ, k ≤ h ∧ z = 2 * k)
    (hline : finrank ℂ ↥(topEigenspace L.surface L.point (h + 1)) = 1)
    (hnull : topEigenspace L.surface L.point (h + 1) ≤ End.maxGenEigenspace L.grading 0) :
    ∃ s', ∀ i q, finrank ℂ ↥(G.summand g i ⊓ G.part q) =
      finrank ℂ ↥(G'.summand (g + h) i ⊓ G'.part (q + s')) := by
  refine exists_finrank_summand_eq_of_bijOn G L G' hs hgrading ?_ hline hnull
  have h1 := map₂_inf_maxGenEigenspace (X := G.surface) (Y := L.surface)
    (End.mapsTo_maxGenEigenspace_of_comm G.commute_surface_point.symm 2)
    (End.mapsTo_maxGenEigenspace_of_comm L.commute_surface_point.symm 2)
    (z₀ := 2 * (g : ℂ) - 2) (w₀ := 2 * ((h + 1 : ℤ) : ℂ) - 2) fun z w hzw hz hw => by
      obtain ⟨k, hk, rfl⟩ := hG z (by rwa [inf_comm])
      obtain ⟨l, hl, rfl⟩ := hL w (by rwa [inf_comm])
      have h2 : k + l = g + h - 1 := by
        have : ((k + l : ℤ) : ℂ) = (g + h - 1 : ℤ) := by
          push_cast at hzw ⊢
          linear_combination hzw / 2
        exact_mod_cast this
      obtain rfl : l = h := by omega
      obtain rfl : g = k + 1 := by omega
      constructor <;> push_cast <;> ring
  have h2 : (Submodule.map₂ (TensorProduct.mk ℂ A P) (End.maxGenEigenspace G.point 2)
      (End.maxGenEigenspace L.point 2)).map (TensorProduct.lift e) =
        LinearMap.ker (0 : B →ₗ[ℂ] B) ⊓ End.maxGenEigenspace G'.point 2 := by
    rw [LinearMap.ker_zero, top_inf_eq]
    exact SetLike.coe_injective he.image_eq
  have h3 := map_inf_maxGenEigenspace_eq (X := tensorDerivation G.surface L.surface)
    (Y := G'.surface) (fun t => ?_) (fun t ht => ?_) h2
    (2 * (g : ℂ) - 2 + (2 * ((h + 1 : ℤ) : ℂ) - 2))
  · rw [h1, LinearMap.ker_zero, top_inf_eq, inf_comm, inf_comm (End.maxGenEigenspace L.point 2),
      inf_comm (End.maxGenEigenspace G'.point 2)] at h3
    have h4 : 2 * (g : ℂ) - 2 + (2 * ((h + 1 : ℤ) : ℂ) - 2) = 2 * ((g + h : ℤ) : ℂ) - 2 := by
      push_cast
      ring
    rw [h4] at h3
    have h5 := he.injOn.mono (s₁ := Submodule.map₂ (TensorProduct.mk ℂ A P)
      (topEigenspace G.surface G.point g) (topEigenspace L.surface L.point (h + 1)))
      (Submodule.map₂_le_map₂ inf_le_right inf_le_right)
    exact congrArg (fun U : Submodule ℂ B => (U : Set B)) h3 ▸ h5.bijOn_image
  · induction t with
    | zero => simp
    | tmul x y => simp [tensorDerivation, hsurface]
    | add t t' ht ht' => rw [map_add, map_add, map_add, map_add, ht, ht']
  · exact tensorDerivation_mem (End.mapsTo_maxGenEigenspace_of_comm G.commute_surface_point.symm 2)
      (End.mapsTo_maxGenEigenspace_of_comm L.commute_surface_point.symm 2) ht

end GradedOperators

end FurtherProofs.InstantonKnot
