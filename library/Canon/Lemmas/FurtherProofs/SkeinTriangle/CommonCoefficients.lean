/-
Maps made inside a neck have the same coefficients for all slices which contain the neck.
-/
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NeckAction
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NeckCopy
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NeckProduct

/-!
# Common coefficients

The slice `J` is the boundary of a region in the cylinder over a slice `N₀`, and its generators have
even degree.  Many slices `N` contain a copy of the part of `N₀` below the region.  For each of them
the solutions outside the region give chain maps, one for each generator of `J`.  The products of
these maps are combinations of them, up to homotopy and sign, with coefficients which do not depend
on `N`.

## Main definition

* `FurtherProofs.SkeinTriangle.neckMap b θ`: the chain map of the generator `θ`.

## Main results

* `FurtherProofs.SkeinTriangle.exists_isInnerNeck`: the boundary of a region is a neck.
* `FurtherProofs.SkeinTriangle.IsInnerNeck.exists_isNeckAction`: **common coefficients**.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Function

noncomputable section

namespace FurtherProofs.SkeinTriangle

open InstantonKnot.Join (IsCut earlyEnd)
open Orbifold SingularCube
open FloerSlice (coe_ofMatrix)

/-- The endomorphisms of the chains which count solutions outside a neck, one for each class on the
neck. -/
def neckMap {N J : FloerSlice} (b : Entries (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
    (Sum.elim (fun _ : Unit => N) noSlice)) (θ : J.Generator) : AddMonoid.End N.Chain :=
  ofMatrix (outsideMatrix b θ)

section

variable {G : Type*} [Fintype G]

/-- Matrices as endomorphisms of a free group. -/
private def ofMatrixHom (G : Type*) [Fintype G] : Matrix G G ℤ →+ AddMonoid.End (G →₀ ℤ) where
  toFun := ofMatrix
  map_zero' := DFunLike.ext _ _ fun c => DFunLike.coe_injective
    ((coe_ofMatrix (0 : Matrix G G ℤ) c).trans (Matrix.vecMul_zero _))
  map_add' A B := DFunLike.ext _ _ fun c => DFunLike.coe_injective
    ((coe_ofMatrix (A + B) c).trans ((Matrix.vecMul_add _ _ _).trans
      (congrArg₂ (· + ·) (coe_ofMatrix A c).symm (coe_ofMatrix B c).symm)))

private theorem ofMatrixHom_one [DecidableEq G] : ofMatrixHom G 1 = 1 :=
  DFunLike.ext _ _ fun c => DFunLike.coe_injective
    ((coe_ofMatrix (1 : Matrix G G ℤ) c).trans (Matrix.vecMul_one _))

private theorem ofMatrixHom_mul (A B : Matrix G G ℤ) :
    ofMatrixHom G (A * B) = ofMatrixHom G B * ofMatrixHom G A :=
  DFunLike.ext _ _ fun c => DFunLike.coe_injective (by
    show ⇑(ofMatrix (A * B) c) = ⇑(ofMatrix B (ofMatrix A c))
    rw [coe_ofMatrix, coe_ofMatrix, coe_ofMatrix, Matrix.vecMul_vecMul])

/-- Combinations of the endomorphisms are given by those of the matrices. -/
theorem sum_smul_neckMap {N J : FloerSlice}
    (b : Entries (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => N) noSlice)) (x : J.Generator → ℤ) :
    ∑ θ, x θ • neckMap b θ = ofMatrix (∑ θ, x θ • outsideMatrix b θ) :=
  ((map_sum (ofMatrixHom N.Generator) _ _).trans
    (Finset.sum_congr rfl fun θ _ => map_zsmul (ofMatrixHom _) (x θ) _)).symm

/-- Homotopic numbers outside a neck have homotopic endomorphisms. -/
theorem exists_neckMap_sub_mem {N J : FloerSlice} (hJ : J.IsEven)
    {b b' : Entries (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => N) noSlice)} {r r'} (h : Entries.IsHomotopic r r' b b') :
    ∃ s : ℤˣ, ∀ θ, neckMap b' θ - s • neckMap b θ ∈
      nullHomotopic (S := AddMonoid.End N.Chain) N.boundary := by
  obtain ⟨s, hs⟩ := exists_outsideMatrix hJ h
  refine ⟨s, fun θ => (hs θ).elim fun k hk => ⟨ofMatrixHom _ k, ?_⟩⟩
  have h1 : ofMatrixHom N.Generator (N.differential * k + k * N.differential) = _ :=
    congrArg (ofMatrixHom N.Generator) hk
  rw [map_add, ofMatrixHom_mul, ofMatrixHom_mul, map_sub] at h1
  exact (add_comm _ _).trans (h1.trans (congrArg (_ - ·) (map_zsmul (ofMatrixHom _) (s : ℤ) _)))

end

variable {N₀ J : FloerSlice} {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N₀.Space)}
  {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N₀.Space} {β : ℝ}

/-- The coefficients of a neck. -/
theorem IsInnerNeck.exists_isNeckAction {f : ℝ × N₀.Space → ℝ} {δ : ℝ}
    (h : IsInnerNeck N₀ J c n f β δ) (hJ : J.IsEven) (hK : IsCompact K)
    (hf : ∀ t, ∀ z ∉ K, 1 ≤ f (t, z)) :
    ∃ (u : J.Generator → ℤ) (p : J.Generator → J.Generator → J.Generator → ℤ),
      ∀ {N : FloerSlice} {κ : OpenPartialHomeomorph N₀.Space N.Space}
        {W : N₀.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}, IsCopy N₀ N κ W K →
        ∀ {R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
          (Sum.elim (fun _ : Unit => N) noSlice)} {r r' b},
          R.IsOuter (c.trans ((OpenPartialHomeomorph.refl ℝ).prod κ))
            (fun p => (n p).trans (W (c p).2)) (copyLevel κ f) β →
          R.IsCount r r' b → IsNeckAction u p N.boundary (neckMap b) := by
  obtain ⟨g, hg⟩ := exists_isLonger h.pos_left h.pos
  obtain ⟨X, L, R, _, _, _, _, a, S, hX, hXp, hL, hR⟩ := h.exists_isComposite
  obtain ⟨X', P, R', _, _, _, _, a', S', hX', hXp', hP, hR'⟩ := h.exists_isComposite_around hg
  obtain ⟨q, hq⟩ := Countable.exists_injective_nat (Empty ⊕ Empty)
  obtain ⟨q', hq'⟩ := Countable.exists_injective_nat (Empty ⊕ Unit)
  obtain ⟨q₁, hq₁⟩ := Countable.exists_injective_nat ((Unit ⊕ Unit) ⊕ Empty)
  obtain ⟨u, hu⟩ := L.exists_isCount hq hq'
  obtain ⟨p, hp⟩ := P.exists_isCount hq₁ hq'
  refine ⟨fun η => u (Sum.rec isEmptyElim isEmptyElim) (Sum.rec isEmptyElim fun _ => η),
    fun θ θ' η => p (Sum.rec (Sum.rec (fun _ => θ') fun _ => θ) isEmptyElim)
      (Sum.rec isEmptyElim fun _ => η), fun {N _ _} hκ {R r r' b} hR hb =>
        ⟨?_, fun θ => ?_, ?_, ?_⟩⟩
  · exact (ofMatrixHom_mul N.differential N.differential).symm.trans
      ((congrArg _ N.differential_mul_self).trans (map_zero _))
  · exact (ofMatrixHom_mul _ _).symm.trans ((congrArg (ofMatrixHom _)
      (differential_mul_outsideMatrix hJ hb θ).symm).trans (ofMatrixHom_mul _ _))
  · obtain ⟨s, k, hk⟩ := (h.copy hK hκ hf).exists_one hJ hR hb (hL.copy hκ hf) hu
    have h1 := congrArg (ofMatrixHom N.Generator) hk
    rw [map_sub, map_sum, map_add, ofMatrixHom_mul, ofMatrixHom_mul] at h1
    exact ⟨s, ofMatrixHom _ k, (congrArg₂ (· - ·)
      (Finset.sum_congr rfl fun η _ => (map_zsmul (ofMatrixHom _) _ _).symm)
      ((congrArg (s • ·) ofMatrixHom_one.symm).trans
        (map_zsmul (ofMatrixHom _) (s : ℤ) _).symm)).trans (h1.trans (add_comm _ _))⟩
  · obtain ⟨s, hs⟩ := (h.copy hK hκ hf).exists_mul hJ hg hR hb (hP.copy hκ hf) hp
    refine ⟨s, fun θ θ' => ?_⟩
    obtain ⟨k, hk⟩ := hs θ' θ
    have h1 := congrArg (ofMatrixHom N.Generator) hk
    rw [map_sub, map_sum, map_add, ofMatrixHom_mul, ofMatrixHom_mul] at h1
    exact ⟨ofMatrixHom _ k, (congrArg₂ (· - ·)
      (Finset.sum_congr rfl fun η _ => (map_zsmul (ofMatrixHom _) _ _).symm)
      ((congrArg (s • ·) (ofMatrixHom_mul _ _).symm).trans
        (map_zsmul (ofMatrixHom _) (s : ℤ) _).symm)).trans (h1.trans (add_comm _ _))⟩

variable {η : Type*} [IsEmpty η] {Z : η → Type*} [∀ k, TopologicalSpace (Z k)]
  {c' : ∀ k, OpenPartialHomeomorph (ℝ × Z k) (ℝ × N₀.Space)} {A V : Set (ℝ × N₀.Space)}

/-- The boundary of a region in the cylinder is a neck, if the region is largest at the time
zero. -/
theorem exists_isInnerNeck (hc : IsMark N₀.bundle.cylinder J c n)
    (h : IsCut (fun _ : Unit => c) c' A V) (hK : IsCompact K)
    (hβ : A ∪ c.target ⊆ Ioo (-β) β ×ˢ K) (h0 : ∀ t z, (t, z) ∉ V → (0, z) ∉ V) :
    ∃ f δ, IsInnerNeck N₀ J c n f β δ ∧ (∀ x, 0 < f x ↔ x ∈ V) ∧ ∀ t, ∀ z ∉ K, 1 ≤ f (t, z) := by
  obtain ⟨f, hf, hfc, hft, hfV, hf1⟩ := h.exists_level
  have hfβ (x) (hx : f x < 1) : x ∈ Ioo (-β) β ×ˢ K := hβ (hf1 x hx)
  have h1 : IsCompact {x | f x ≤ 0} :=
    (isCompact_Icc.prod hK).of_isClosed_subset (isClosed_le hf continuous_const) fun x hx =>
      (hfβ x (lt_of_le_of_lt hx one_pos)).imp_left fun h => Ioo_subset_Icc_self h
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1
    ((h1.image continuous_snd).eventually_forall_of_forall_eventually
      (P := fun s z => f (s, z) < 1 / 4) (x₀ := 0) fun z hz => by
        obtain ⟨x, hx, rfl⟩ := hz
        have h3 : f (0, x.2) ≤ 0 := not_lt.1 fun h4 =>
          h0 x.1 x.2 (fun h5 => ((hfV x).2 h5).not_ge hx) ((hfV _).1 h4)
        exact hf.continuousAt.eventually_lt_const (h3.trans_lt (by norm_num)))
  have hβ0 : 0 < β := by
    have h3 : c (0, Classical.arbitrary J.Space) ∈ c.target :=
      c.map_source ((h.source_eq ()).ge ⟨by norm_num, trivial⟩)
    have h4 := (hβ (.inr h3)).1
    linarith [h4.1, h4.2]
  refine ⟨f, min (ε / 2) β, ⟨lt_min (half_pos hε) hβ0, min_le_right _ _, hc, h.source_eq (), hf,
    fun t y ht => hfc t ht y, hft, fun x hx => abs_lt.2 (hfβ x hx).1, fun s t z hz hs =>
      h2 ?_ z ⟨(t, z), hz, rfl⟩⟩, hfV, fun t z hz => not_lt.1 fun h3 => hz (hfβ _ h3).2⟩
  rw [Real.dist_eq, sub_zero]
  exact (hs.trans (min_le_left _ _)).trans_lt (half_lt_self hε)

end FurtherProofs.SkeinTriangle
