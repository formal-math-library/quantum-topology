/-
Chevalley involutions of a connected semisimple group differ by conjugations.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.Involution
import Canon.Lemmas.SatakeCategory.DualGroup.FrameAutomorphism

/-!
# Chevalley involutions

A Chevalley involution of a connected semisimple group is an involution with differential `-1` on
a Cartan subalgebra.  Cartan subalgebras are conjugate, and an automorphism that is the identity on
a Cartan subalgebra is the conjugation by a point of its torus, so two Chevalley involutions
differ by the conjugation by a point.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_isRootSpanned_of_isCartanSubalgebra`,
  `exists_isCartanSubalgebra_of_isRootSpanned`: Cartan subalgebras are the root-spanned subspaces.
* `FurtherTheory.GinzburgKazhdan.exists_chevalleyInvolution`: a Chevalley involution.
* `FurtherTheory.GinzburgKazhdan.exists_pointConjugation_eq`: two of them differ by a conjugation.
-/

noncomputable section

open HopfAlgebra LieAlgebra Module RootPairing SatakeCategory WithConv

universe u

namespace FurtherTheory.GinzburgKazhdan

section Cartan

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

/-- A Cartan subalgebra of a semisimple Lie algebra is root-spanned. -/
theorem exists_isRootSpanned_of_isCartanSubalgebra [FiniteDimensional K L] [IsAlgClosed K]
    [IsKilling K L] (C : LieSubalgebra K L) [C.IsCartanSubalgebra] :
    ∃ (m : ℕ) (e : Fin m → L) (α : Fin m → Dual K C.toSubmodule),
      IsRootSpanned C.toSubmodule e α := by
  let S : Set L := {x | x ≠ 0 ∧ ∃ χ : C → K, χ ≠ 0 ∧ x ∈ rootSpace C χ}
  obtain ⟨v, hvS, hv, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K S
  have hlie : ∀ {χ : C → K} {x : L}, x ∈ rootSpace C χ → ∀ y : C, ⁅(y : L), x⁆ = χ y • x :=
    fun hx y ↦ IsKilling.lie_eq_smul_of_mem_rootSpace hx y
  refine ⟨_, v, IsRootSpanned.exists_roots (fun h h' ↦ ?_) (fun l ↦ ?_) (fun h l ↦ ?_) ?_⟩
  · exact congrArg Subtype.val (trivial_lie_zero C C h h')
  · obtain ⟨hx, χ, hχ, hxχ⟩ := hvS l
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hχ
    exact ⟨y, by rw [hlie hxχ y]; exact smul_ne_zero hy hx⟩
  · obtain ⟨-, χ, -, hxχ⟩ := hvS l
    exact ⟨χ h, hlie hxχ h⟩
  · rw [hv, eq_top_iff, ← LieSubmodule.top_toSubmodule (R := K) (L := C) (M := L),
      ← LieModule.iSup_genWeightSpace_eq_top' K C L, LieSubmodule.iSup_toSubmodule, iSup_le_iff]
    intro χ x hx
    by_cases hχ : (χ : C → K) = 0
    · refine Submodule.mem_sup_right ?_
      have : x ∈ rootSpace C (0 : C → K) := hχ ▸ hx
      rwa [rootSpace_zero_eq] at this
    · by_cases hx0 : x = 0
      · rw [hx0]; exact zero_mem _
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨hx0, χ, hχ, hx⟩)

/-- A root-spanned subspace is a Cartan subalgebra. -/
theorem exists_isCartanSubalgebra_of_isRootSpanned {c : Submodule K L} {m : ℕ} {e : Fin m → L}
    {α : Fin m → Dual K c} (hc : IsRootSpanned c e α) :
    ∃ C : LieSubalgebra K L, C.IsCartanSubalgebra ∧ C.toSubmodule = c := by
  let C : LieSubalgebra K L := ⟨c, fun {x y} hx hy ↦ by
    rw [show ⁅x, y⁆ = 0 from hc.lie_eq_zero ⟨x, hx⟩ ⟨y, hy⟩]; exact zero_mem c⟩
  have : Infinite K := .of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hab : IsLieAbelian C := ⟨fun x y ↦ Subtype.ext (hc.lie_eq_zero x y)⟩
  refine ⟨C, ⟨inferInstance, le_antisymm (fun y hy ↦ ?_) C.le_normalizer⟩, rfl⟩
  obtain ⟨h, hh⟩ := hc.exists_regular
  refine hc.mem_of_lie_eq_zero hh ?_
  have hy' : ⁅(h : L), y⁆ ∈ c := by
    rw [← lie_skew]
    exact neg_mem ((LieSubalgebra.mem_normalizer_iff C y).1 hy h h.2)
  obtain ⟨u, hu, h₀, hh₀, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := y))
  rw [lie_add, hc.lie_eq_zero h ⟨h₀, hh₀⟩, add_zero] at hy' ⊢
  have hle : Submodule.span K (Set.range e) ≤
      (⨆ (a : K) (_ : a ≠ 0), Module.End.eigenspace (ad K L (h : L)) a).comap (ad K L (h : L)) := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro l
    refine Submodule.mem_iSup_of_mem (α l h) (Submodule.mem_iSup_of_mem (hh l) ?_)
    rw [ad_apply, hc.lie_eq h l]
    exact Submodule.smul_mem _ _ (Module.End.mem_eigenspace_iff.2 (hc.lie_eq h l))
  exact Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep (ad K L (h : L)) 0) _
    (Module.End.mem_eigenspace_iff.2 (by
      rw [zero_smul]; exact hc.lie_eq_zero h ⟨_, hy'⟩)) (hle hu)

end Cartan

section Conjugation

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Conjugating twice is conjugating by the product. -/
theorem pointConjugation_pointConjugation (p q : H →ₐ[k] k) (x : H) :
    pointConjugation q (pointConjugation p x) = pointConjugation (toConv p * toConv q).ofConv x :=
  DFunLike.congr_fun (pointConjugationEquiv_trans p q) x

/-- Conjugating by a point and then by its inverse. -/
theorem pointConjugation_pointInv_pointConjugation (p : H →ₐ[k] k) (x : H) :
    pointConjugation (pointInv p) (pointConjugation p x) = x := by
  have h := pointConjugation_pointInv (pointInv p) x
  rwa [show pointInv (pointInv p) = p from congrArg ofConv
    ((congrArg Inv.inv (toConv_pointInv p)).trans (inv_inv (toConv p)))] at h

end Conjugation

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Frame

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {ι Y : Type u} [AddCommGroup Y] [Fintype ι] {P : RootDatum ι X Y} {b : P.Base}
  (T : TriangularFrame φ b) (F : RootDecomposition φ P)

include F in
/-- An automorphism that fixes the Lie algebra of the torus rescales the root vectors of opposite
roots inversely. -/
theorem map_f_eq_inv_smul {a : H →ₐc[k] H}
    (ha : ∀ l, PointDerivation.map a (torusLie φ l) = torusLie φ l)
    {i : b.support} {c : k} (hc : PointDerivation.map a (T.e i) = c • T.e i) :
    PointDerivation.map a (T.f i) = c⁻¹ • T.f i := by
  have hi : P.root (P.reflectionPerm i i) = -P.root i := by
    rw [P.root_reflectionPerm, P.reflection_apply_self]
  have hcoroot : torusLie φ (corootMap k P i) ≠ 0 := fun h0 ↦ by
    have h2 := DFunLike.congr_fun (torusLieHom_injective φ T.surjective
      ((torusLieHom_apply φ _).trans (h0.trans (map_zero (torusLieHom φ)).symm))) (P.root i)
    rw [corootMap_apply, P.root_coroot'_eq_pairing, P.pairing_same] at h2
    simp at h2
  have hef : ⁅T.e i, T.f i⁆ = torusLie φ (corootMap k P i) := by rw [T.lie_e_f, if_pos rfl]
  have hf0 : T.f i ≠ 0 := fun h ↦ hcoroot (by rw [← hef, h, lie_zero])
  obtain ⟨p, hp⟩ := Submodule.mem_span_singleton.1 (F.mem_span_rootVec
    (i := P.reflectionPerm i i) (ξ := PointDerivation.map a (T.f i)) fun l ↦ by
      conv_lhs => rw [← ha l, ← LieHom.map_lie, T.lie_torus_f, map_smul]
      rw [hi, map_neg])
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 (F.mem_span_rootVec
    (i := P.reflectionPerm i i) (ξ := T.f i) fun l ↦ by rw [T.lie_torus_f, hi, map_neg])
  have hq0 : q ≠ 0 := fun h ↦ hf0 (by rw [← hq, h, zero_smul])
  have hd : PointDerivation.map a (T.f i) = (p / q) • T.f i := by
    rw [← hp, ← hq, smul_smul, div_mul_cancel₀ p hq0]
  have h1 := congrArg (PointDerivation.map a) hef
  rw [LieHom.map_lie, hc, hd, ha, smul_lie, lie_smul, hef, smul_smul] at h1
  rw [hd, eq_inv_of_mul_eq_one_right (smul_left_injective k hcoroot (h1.trans (one_smul k _).symm))]

variable [IsAlgClosed k] [Algebra.FiniteType k H] [Module.Finite ℤ X]
  [ConnectedSpace (PrimeSpectrum H)]

include T F in
/-- An automorphism that fixes the Lie algebra of the torus is the conjugation by a point. -/
theorem exists_pointConjugationEquiv_eq (a : H ≃ₐc[k] H)
    (ha : ∀ l, PointDerivation.map (a : H →ₐc[k] H) (torusLie φ l) = torusLie φ l) :
    ∃ t : H →ₐ[k] k, a = pointConjugationEquiv t := by
  -- the simple root vectors are rescaled
  have hline : ∀ i, ∃ c : k, PointDerivation.map (a : H →ₐc[k] H) (T.e i) = c • T.e i := fun i ↦ by
    obtain ⟨p, hp⟩ := Submodule.mem_span_singleton.1 (F.mem_span_rootVec (i := (i : ι))
      (ξ := PointDerivation.map (a : H →ₐc[k] H) (T.e i)) fun l ↦ by
        conv_lhs => rw [← ha l, ← LieHom.map_lie, T.lie_torus_e, map_smul])
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 (F.mem_span_rootVec (i := (i : ι))
      (ξ := T.e i) fun l ↦ T.lie_torus_e l i)
    have hq0 : q ≠ 0 := fun h ↦ T.e_ne_zero i (by rw [← hq, h, zero_smul])
    exact ⟨p / q, by rw [← hp, ← hq, smul_smul, div_mul_cancel₀ p hq0]⟩
  choose c hc using hline
  have hc0 : ∀ i, c i ≠ 0 := fun i h ↦ T.e_ne_zero i (map_injective a (by
    rw [hc, h, zero_smul, map_zero]))
  obtain ⟨t, ht, hte⟩ := T.exists_pointConjugation_smul c hc0
  have ht' : ∀ l, PointDerivation.map (pointConjugationEquiv t : H →ₐc[k] H) (torusLie φ l) =
      torusLie φ l := fun l ↦ PointDerivation.ext fun x ↦ by
    rw [PointDerivation.toForm_map, toForm_torusLie, toForm_torusLie]
    exact congrArg _ (ht x)
  refine ⟨t, DFunLike.ext _ _ fun x ↦ ?_⟩
  let v := Sum.elim (torusLie φ) (Sum.elim T.e T.f)
  refine DFunLike.congr_fun (eq_of_forall_toForm_eq v
    (fun s ↦ PointDerivation.map (pointConjugationEquiv t : H →ₐc[k] H) (v s)) T.lieSpan_generators
    (φ := (a : H →ₐc[k] H)) (ψ := (pointConjugationEquiv t : H →ₐc[k] H)) ?_ fun _ _ ↦ rfl) x
  suffices h : ∀ s, PointDerivation.map (a : H →ₐc[k] H) (v s) =
      PointDerivation.map (pointConjugationEquiv t : H →ₐc[k] H) (v s) from fun s x ↦ by
    rw [← h]; rfl
  rintro (l | i | i)
  · exact (ha l).trans (ht' l).symm
  · exact (hc i).trans (hte i).symm
  · exact (map_f_eq_inv_smul T F ha (hc i)).trans (map_f_eq_inv_smul T F ht' (hte i)).symm

include T F in
/-- An involution that is `-1` on a root-spanned subspace is the one that is `-1` on the torus up
to a conjugation. -/
theorem exists_pointConjugation_eq_of_torus [P.IsReduced] {ω θ : H →ₐc[k] H} (hω : ∀ a, ω (ω a) = a)
    (hωt : ∀ l, PointDerivation.map ω (torusLie φ l) = -torusLie φ l) (hθ : ∀ a, θ (θ a) = a)
    {c : Submodule k (PointDerivation k H)} {m : ℕ} {e : Fin m → PointDerivation k H}
    {α : Fin m → Dual k c} (hc : IsRootSpanned c e α)
    (hθc : ∀ x ∈ c, PointDerivation.map θ x = -x) :
    ∃ u : H →ₐ[k] k, ∀ x, θ x = pointConjugation u (ω x) := by
  obtain ⟨m', e', α', hc'⟩ := F.exists_isRootSpanned
  obtain ⟨g, hg⟩ := hc'.exists_map_eq hasExponentials_adjointRepresentation
    (fun g x y ↦ by
      rw [lieAdjointRepresentation_apply, lieAdjointRepresentation_apply,
        lieAdjointRepresentation_apply]
      exact PointDerivation.adjoint_bracket g.ofConv x y) hc
  let ω' : H ≃ₐc[k] H := BialgEquiv.ofBialgHom ω ω (BialgHom.ext hω) (BialgHom.ext hω)
  let θ' : H ≃ₐc[k] H := BialgEquiv.ofBialgHom θ θ (BialgHom.ext hθ) (BialgHom.ext hθ)
  let E : H ≃ₐc[k] H := (pointConjugationEquiv (pointInv g.ofConv)).trans
    (θ'.trans ((pointConjugationEquiv g.ofConv).trans ω'))
  have hE : ∀ l, PointDerivation.map (E : H →ₐc[k] H) (torusLie φ l) = torusLie φ l := fun l ↦ by
    have h1 : PointDerivation.map (E : H →ₐc[k] H) (torusLie φ l) = PointDerivation.map
        (pointConjugationEquiv (pointInv g.ofConv) : H →ₐc[k] H) (PointDerivation.map θ
          (PointDerivation.map (pointConjugationEquiv g.ofConv : H →ₐc[k] H)
            (PointDerivation.map ω (torusLie φ l)))) := rfl
    have h2 : PointDerivation.map (pointConjugationEquiv g.ofConv : H →ₐc[k] H) (torusLie φ l) =
        lieAdjointRepresentation k H g (torusLie φ l) := map_pointConjugationEquiv _ _
    have h3 : PointDerivation.map θ (lieAdjointRepresentation k H g (torusLie φ l)) =
        -lieAdjointRepresentation k H g (torusLie φ l) := hθc _ (hg _ ⟨l, torusLieHom_apply φ l⟩)
    rw [h1, hωt, map_neg, h2, map_neg, h3, neg_neg, map_pointConjugationEquiv, toConv_pointInv,
      toConv_ofConv, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply]
  obtain ⟨t, ht⟩ := exists_pointConjugationEquiv_eq T F E hE
  have h1 : ∀ x, ω (pointConjugation g.ofConv (θ x)) =
      pointConjugation t (pointConjugation g.ofConv x) := fun x ↦ by
    have h2 := DFunLike.congr_fun ht (pointConjugation g.ofConv x)
    change ω (pointConjugation g.ofConv (θ (pointConjugation (pointInv g.ofConv)
      (pointConjugation g.ofConv x)))) = _ at h2
    rwa [pointConjugation_pointInv_pointConjugation] at h2
  have hcomp : ∀ p : H →ₐ[k] k, (p.comp (ω : H →ₐ[k] H)).comp (ω : H →ₐ[k] H) = p := fun p ↦
    AlgHom.ext fun y ↦ congrArg p (hω y)
  refine ⟨(toConv ((toConv g.ofConv * toConv t).ofConv.comp (ω : H →ₐ[k] H)) *
    toConv (pointInv g.ofConv)).ofConv, fun x ↦ ?_⟩
  rw [← pointConjugation_pointConjugation, pointConjugation_bialgHom, hcomp,
    ← pointConjugation_pointConjugation, ← h1, hω, pointConjugation_pointInv_pointConjugation]

end Frame

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.HasTrivialRadical k (PointDerivation k H)]

variable (k H) in
/-- There is an involution that is `-1` on a root-spanned subspace, and every such involution is it
up to a conjugation. -/
theorem exists_chevalleyInvolution : ∃ ω : H →ₐc[k] H, (∀ a, ω (ω a) = a) ∧
    (∃ (c : Submodule k (PointDerivation k H)) (m : ℕ) (e : Fin m → PointDerivation k H)
      (α : Fin m → Dual k c), IsRootSpanned c e α ∧ ∀ x ∈ c, PointDerivation.map ω x = -x) ∧
    ∀ θ : H →ₐc[k] H, (∀ a, θ (θ a) = a) →
      (∃ (c : Submodule k (PointDerivation k H)) (m : ℕ) (e : Fin m → PointDerivation k H)
        (α : Fin m → Dual k c), IsRootSpanned c e α ∧ ∀ x ∈ c, PointDerivation.map θ x = -x) →
      ∃ u : H →ₐ[k] k, ∀ x, θ x = pointConjugation u (ω x) := by
  have hH : IsReductive k H := isReductive_of_isSemisimple
  obtain ⟨X, hX, hfree, hfin, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := k) (H := H)
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition hφ fun ξ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax hξ
  have := Fintype.ofFinite ι
  obtain ⟨b, -⟩ := RootPairing.exists_base_isPos_of_closed (P := R) (S := ∅) (by simp) (by simp)
  obtain ⟨T, -⟩ := F.exists_triangularFrame b (fun i ↦ F.rootVec i) (fun i l ↦ F.lie_torus l i)
    fun i ↦ F.rootVec_ne_zero i
  obtain ⟨ω, hω, hωt, -⟩ := T.exists_chevalleyInvolution hH (c := fun _ ↦ 1) fun _ ↦ one_ne_zero
  obtain ⟨m, e, α, hc⟩ := F.exists_isRootSpanned
  refine ⟨ω, hω, ⟨_, m, e, α, hc, ?_⟩, ?_⟩
  · rintro _ ⟨l, rfl⟩
    exact hωt l
  · rintro θ hθ ⟨c, m', e', α', hc', hθc⟩
    exact exists_pointConjugation_eq_of_torus T F hω hωt hθ hc' hθc

/-- **Two involutions that are `-1` on root-spanned subspaces differ by a conjugation.** -/
theorem exists_pointConjugation_eq {θ θ' : H →ₐc[k] H} (hθ : ∀ a, θ (θ a) = a)
    (hθ' : ∀ a, θ' (θ' a) = a)
    (hc : ∃ (c : Submodule k (PointDerivation k H)) (m : ℕ) (e : Fin m → PointDerivation k H)
        (α : Fin m → Dual k c), IsRootSpanned c e α ∧ ∀ x ∈ c, PointDerivation.map θ x = -x)
    (hc' : ∃ (c : Submodule k (PointDerivation k H)) (m : ℕ) (e : Fin m → PointDerivation k H)
        (α : Fin m → Dual k c), IsRootSpanned c e α ∧ ∀ x ∈ c, PointDerivation.map θ' x = -x) :
    ∃ u : H →ₐ[k] k, ∀ x, θ' x = pointConjugation u (θ x) := by
  obtain ⟨ω, -, -, hall⟩ := exists_chevalleyInvolution k H
  obtain ⟨u, hu⟩ := hall θ hθ hc
  obtain ⟨u', hu'⟩ := hall θ' hθ' hc'
  refine ⟨(toConv (pointInv u) * toConv u').ofConv, fun x ↦ ?_⟩
  rw [hu', hu, ← pointConjugation_pointConjugation, pointConjugation_pointInv_pointConjugation]

end FurtherTheory.GinzburgKazhdan

end
