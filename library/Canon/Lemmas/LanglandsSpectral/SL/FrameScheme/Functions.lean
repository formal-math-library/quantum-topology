import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.GramAtlas

/-!
# The functions on the framed families of one twist

A function on the families with generating sections that are met by a member of a Gram atlas is a
compatible family of elements of the algebras of the members.  These functions restrict onto each
member after inverting its function, so the families form an open part of an affine scheme.

See more: Faltings, *Stable G-bundles and projective connections*, §1.

## Main definitions

* `LanglandsSpectral.GramAtlas.functions`: the compatible families.
* `LanglandsSpectral.GramAtlas.proj`, `LanglandsSpectral.GramAtlas.toFunctions`: restriction to a
  member and the functions of the Gram matrices.

## Main results

* `LanglandsSpectral.GramAtlas.exists_proj_eq`, `LanglandsSpectral.GramAtlas.exists_pow_mul_eq`:
  a member is the localisation at its function.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor

universe u

namespace LanglandsSpectral.GramAtlas

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {C : TwoChartCurve k}
  {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {m : ℤ} {a : ℕ}

/-- The families of elements with one value at all classifying points of one family. -/
def functions (D : GramAtlas C c σ m a) : Subalgebra k (∀ i, D.B i) where
  carrier := {x | ∀ (i j : D.ι) (S : Type u) [CommRing S] [Algebra k S] (T : TwoChartTorsor H C S)
    (w : Fin a → T.P₀.rows c × T.P₁.rows c) (ψ : D.B i →ₐ[k] S) (ψ' : D.B j →ₐ[k] S),
      D.Classifies i ψ T w → D.Classifies j ψ' T w → ψ (x i) = ψ' (x j)}
  mul_mem' {x y} hx hy i j S _ _ T w ψ ψ' hψ hψ' := by
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul, hx i j S T w ψ ψ' hψ hψ',
      hy i j S T w ψ ψ' hψ hψ']
  add_mem' {x y} hx hy i j S _ _ T w ψ ψ' hψ hψ' := by
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add, hx i j S T w ψ ψ' hψ hψ',
      hy i j S T w ψ ψ' hψ hψ']
  algebraMap_mem' r i j S _ _ T w ψ ψ' _ _ := by
    rw [Pi.algebraMap_apply, Pi.algebraMap_apply, AlgHom.commutes, AlgHom.commutes]

variable (D : GramAtlas C c σ m a)

/-- A function on one member. -/
def proj (i : D.ι) : D.functions →ₐ[k] D.B i :=
  (Pi.evalAlgHom k D.B i).comp D.functions.val

/-- Restriction to a member is evaluation. -/
theorem proj_apply (i : D.ι) (x : D.functions) : D.proj i x = x.1 i :=
  rfl

/-- The functions of the Gram matrices. -/
def toFunctions : D.P →ₐ[k] D.functions :=
  (AlgHom.pi D.κ).codRestrict D.functions fun p _ _ _ _ _ _ _ _ _ hψ hψ' ↦
    DFunLike.congr_fun (hψ.comp_eq_comp hψ') p

/-- They restrict to the functions of the matrices. -/
theorem proj_comp_toFunctions (i : D.ι) : (D.proj i).comp D.toFunctions = D.κ i :=
  rfl

variable {D}

/-- A function has one value at the classifying points of one family. -/
theorem apply_eq_of_classifies (x : D.functions) {i j : D.ι} {S : Type u} [CommRing S]
    [Algebra k S] {T : TwoChartTorsor H C S} {w : Fin a → T.P₀.rows c × T.P₁.rows c}
    {ψ : D.B i →ₐ[k] S} {ψ' : D.B j →ₐ[k] S} (hψ : D.Classifies i ψ T w)
    (hψ' : D.Classifies j ψ' T w) : ψ (D.proj i x) = ψ' (D.proj j x) :=
  x.2 i j S T w ψ ψ' hψ hψ'

variable (D) (hc : FDComod.IsComatrix (k := k) c)

include hc in
/-- **Functions on one member extend after multiplying by a power of its function.** -/
theorem exists_proj_eq (i : D.ι) (b : D.B i) :
    ∃ (N : ℕ) (x : D.functions), D.proj i x = D.κ i (D.g i) ^ N * b := by
  classical
  have := Fintype.ofFinite D.ι
  choose e he hcl using D.exists_transition hc
  choose Nj z hz using fun j ↦ IsLocalization.Away.surj (D.κ j (D.g i)) (e i j b)
  let N := Finset.univ.sup Nj
  let z' := fun j ↦ D.κ j (D.g i) ^ (N - Nj j) * z j
  have hval : ∀ {S : Type u} [CommRing S] [Algebra k S] {T : TwoChartTorsor H C S}
      {w : Fin a → T.P₀.rows c × T.P₁.rows c} {j : D.ι} {ψ : D.B i →ₐ[k] S}
      {ψ' : D.B j →ₐ[k] S}, D.Classifies i ψ T w → D.Classifies j ψ' T w →
      ψ' (z' j) = ψ (D.κ i (D.g i) ^ N * b) := by
    intro S _ _ T w j ψ ψ' hψ hψ'
    obtain ⟨f, hf⟩ := hψ.exists_factor hψ'
    have hj := hcl i j S T w f (hf.symm ▸ hψ')
    have hg : ψ' (D.κ j (D.g i)) = ψ (D.κ i (D.g i)) :=
      (DFunLike.congr_fun (hψ.comp_eq_comp hψ') (D.g i)).symm
    have h₁ : ψ' (z j) = ψ b * ψ (D.κ i (D.g i)) ^ Nj j := by
      have h := congrArg f (hz j)
      rw [map_mul, map_pow] at h
      rw [← hg, ← hf, hψ.unique hj hc, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, ← h]
      rfl
    rw [map_mul, map_pow, hg, h₁, map_mul, map_pow, mul_left_comm, ← pow_add,
      Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ j)), mul_comm]
  have hM : ∀ p : D.ι × D.ι, ∃ M : ℕ,
      algebraMap _ (Localization.Away (D.κ p.2 (D.g p.1))) (D.κ p.2 (D.g i)) ^ M *
        (e p.1 p.2 (z' p.1) -
          algebraMap _ (Localization.Away (D.κ p.2 (D.g p.1))) (z' p.2)) = 0 := by
    rintro ⟨j, l⟩
    let L := Localization.Away (D.κ l (D.g j))
    let G : L := algebraMap _ L (D.κ l (D.g i))
    let q : L →ₐ[k] Localization.Away G := IsScalarTower.toAlgHom k L _
    obtain ⟨V, ⟨hV⟩⟩ := (D.U l).exists_hom (q.comp (IsScalarTower.toAlgHom k (D.B l) L))
    have hl : D.Classifies l (q.comp (IsScalarTower.toAlgHom k (D.B l) L)) V
        (hV.mapPair ∘ D.v l) := ⟨hV, fun _ ↦ rfl⟩
    have hj := hcl j l _ V _ q hl
    obtain ⟨ψ, hψ, -⟩ := D.existsUnique_classifies hc i hl.mem (hl.isGenerating hc) hl.isGram
      (IsLocalization.Away.algebraMap_isUnit G)
    have h0 : algebraMap L (Localization.Away G) (e j l (z' j) - algebraMap _ L (z' l)) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact (hval hψ hj).trans (hval hψ hl).symm
    obtain ⟨M, hM⟩ := IsLocalization.Away.exists_of_eq (S := Localization.Away G) G
      (h0.trans (map_zero _).symm)
    exact ⟨M, hM.trans (mul_zero _)⟩
  choose M hM using hM
  let M₀ := Finset.univ.sup M
  refine ⟨M₀ + N, ⟨fun j ↦ D.κ j (D.g i) ^ M₀ * z' j, fun j l S _ _ T w ψ ψ' hψ hψ' ↦ ?_⟩, ?_⟩
  · obtain ⟨f, hf⟩ := hψ.exists_factor hψ'
    have hj := hψ.unique (hcl j l S T w f (hf.symm ▸ hψ')) hc
    have hg : ψ (D.κ j (D.g i)) = ψ' (D.κ l (D.g i)) :=
      DFunLike.congr_fun (hψ.comp_eq_comp hψ') (D.g i)
    have h := congrArg f (hM (j, l))
    rw [map_mul, map_pow, map_sub, map_zero, ← IsScalarTower.toAlgHom_apply k,
      ← IsScalarTower.toAlgHom_apply k, ← AlgHom.comp_apply, ← AlgHom.comp_apply, hf,
      ← AlgHom.comp_apply, ← hj, mul_sub, sub_eq_zero] at h
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
      (Finset.le_sup (Finset.mem_univ (j, l)) : M (j, l) ≤ M₀)
    have h' : ψ' (D.κ l (D.g i)) ^ M (j, l) * ψ (z' j) =
        ψ' (D.κ l (D.g i)) ^ M (j, l) * ψ' (z' l) :=
      h.trans (congrArg (_ * ·) (DFunLike.congr_fun hf (z' l)))
    change ψ (D.κ j (D.g i) ^ M₀ * z' j) = ψ' (D.κ l (D.g i) ^ M₀ * z' l)
    rw [map_mul ψ (D.κ j (D.g i) ^ M₀), map_mul ψ' (D.κ l (D.g i) ^ M₀), map_pow, map_pow, hg,
      show M₀ = d + M (j, l) from hd.trans (add_comm _ _), pow_add, mul_assoc, mul_assoc, h']
  · have hi : D.Classifies i (AlgHom.id k (D.B i)) (D.U i) (D.v i) :=
      ⟨Hom.id _, fun _ ↦ rfl⟩
    rw [proj_apply, pow_add, mul_assoc]
    exact congrArg (_ * ·) (hval hi hi)

include hc in
/-- **Functions agreeing on a member agree after multiplying by a power of its function.** -/
theorem exists_pow_mul_eq (i : D.ι) {x y : D.functions} (h : D.proj i x = D.proj i y) :
    ∃ M : ℕ, D.toFunctions (D.g i) ^ M * x = D.toFunctions (D.g i) ^ M * y := by
  classical
  have := Fintype.ofFinite D.ι
  have key : ∀ j, ∃ M : ℕ, D.κ j (D.g i) ^ M * D.proj j x = D.κ j (D.g i) ^ M * D.proj j y := by
    intro j
    let L := Localization.Away (D.κ j (D.g i))
    let q := IsScalarTower.toAlgHom k (D.B j) L
    obtain ⟨V, ⟨hV⟩⟩ := (D.U j).exists_hom q
    have hj : D.Classifies j q V (hV.mapPair ∘ D.v j) := ⟨hV, fun _ ↦ rfl⟩
    obtain ⟨ψ, hψ, -⟩ := D.existsUnique_classifies hc i hj.mem (hj.isGenerating hc) hj.isGram
      (IsLocalization.Away.algebraMap_isUnit (D.κ j (D.g i)))
    exact IsLocalization.Away.exists_of_eq (S := L) (D.κ j (D.g i))
      ((apply_eq_of_classifies x hψ hj).symm.trans
        ((congrArg ψ h).trans (apply_eq_of_classifies y hψ hj)))
  choose M hM using key
  refine ⟨Finset.univ.sup M, Subtype.ext (funext fun j ↦ ?_)⟩
  change D.κ j (D.g i) ^ _ * D.proj j x = D.κ j (D.g i) ^ _ * D.proj j y
  rw [← Nat.add_sub_cancel' (Finset.le_sup (Finset.mem_univ j) : M j ≤ Finset.univ.sup M), pow_add,
    mul_comm (_ ^ M j), mul_assoc, hM, ← mul_assoc]

end LanglandsSpectral.GramAtlas

end
