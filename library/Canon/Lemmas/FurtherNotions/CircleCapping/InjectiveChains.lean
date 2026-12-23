/-
Products of chains with a vertex that are injective.
-/
import Canon.ChainFactorization.DGModule
import Canon.Lemmas.StatementNotions.OpenModuli.CrossLaws

/-!
# Injective products with a vertex

Gluing a fixed surface to families is injective on chains if it is so on simplices.  Such a map is a
quasi-isomorphism if its image contains a subcomplex with the homology of the target, and every
cycle is homologous to one whose image lies in that subcomplex.

## Main results

* `FurtherNotions.CircleCapping.injective_cross`
* `FurtherNotions.CircleCapping.isHomologyIso_codRestrict`
-/

open CategoryTheory Simplicial StatementNotions.OpenModuli OrientedSimplicialSet
open ChainFactorization.EilenbergZilber FieldTheoryResults.BlobAction

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

variable {K : Type u} [CommRing K] {d : ℤ} {X Y Z : OrientedSimplicialSet.{u}}

open scoped Classical in
/-- A map of chains that is, up to signs, an injective map on simplices is injective. -/
theorem injective_of_chain {F : ∀ n, X.simplices _⦋n⦌ → Z.simplices _⦋n⦌}
    (hF : ∀ n, Function.Injective (F n))
    (hm : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) σ,
      Z.simplices.map θ.op (F n σ) = F m (X.simplices.map θ.op σ))
    (hr : ∀ n σ, Z.reverse (F n σ) = F n (X.reverse σ)) {f : X.Chains K d →ₗ[K] Z.Chains K d}
    (c : ℕ → ℤˣ) (h : ∀ {n} (σ : X.simplices _⦋n⦌), f (chain K d σ) = c n • chain K d (F n σ)) :
    Function.Injective f := by
  let G : ∀ n, Z.simplices _⦋n⦌ → X.Chains K d := fun n τ =>
    if h : ∃ σ, F n σ = τ then c n • chain K d h.choose else 0
  have hG : ∀ n σ, G n (F n σ) = c n • chain K d σ := fun n σ => by
    have h : ∃ σ', F n σ' = F n σ := ⟨σ, rfl⟩
    rw [show G n (F n σ) = c n • chain K d h.choose from dif_pos h, hF n h.choose_spec]
  have hG' : ∀ n τ, (¬ ∃ σ, F n σ = τ) → G n τ = 0 := fun n τ h => dif_neg h
  let g : Z.Chains K d →ₗ[K] X.Chains K d := lift G
    (fun n τ => by
      by_cases hτ : ∃ σ, F n σ = τ
      · obtain ⟨σ, rfl⟩ := hτ
        rw [hr, hG, hG, chain_reverse, smul_comm]
      · rw [hG' n τ hτ, hG' n _ fun ⟨σ, hσ⟩ => hτ ⟨X.reverse σ, by
          rw [← hr, hσ, Z.reverse_reverse]⟩, smul_zero])
    fun n τ hd => by
      by_cases hτ : ∃ σ, F n σ = τ
      · obtain ⟨σ, rfl⟩ := hτ
        rw [hG, chain_degenerate, smul_zero]
        obtain _ | n := n
        · simp at hd
        rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hd ⊢
        obtain ⟨i, τ, hτ⟩ := hd
        refine ⟨i, X.simplices.δ i.castSucc σ, hF _ ?_⟩
        refine (hm (SimplexCategory.σ i) _).symm.trans ?_
        refine (congrArg (Z.simplices.σ i) (hm (SimplexCategory.δ i.castSucc) σ).symm).trans ?_
        rw [← hτ]
        exact congrArg (Z.simplices.σ i) (SSet.δ_comp_σ_self_apply _ _)
      · exact hG' n τ hτ
  exact Function.LeftInverse.injective (g := g) fun x =>
    LinearMap.congr_fun (f := g ∘ₗ f) (g := .id) (chains_ext fun {n} σ => by
      rw [LinearMap.comp_apply, h, LinearMap.map_smul_of_tower, lift_chain, hG, smul_smul,
        Int.units_mul_self, one_smul, LinearMap.id_apply]) x

/-- The product of a vertex with a simplex. -/
theorem cross_vertex (P : OrientedPairing X Y Z) (v : X.simplices _⦋0⦌) {n : ℕ}
    (σ : Y.simplices _⦋n⦌) (θ : ⦋n⦌ ⟶ ⦋0⦌) : P.cross K d (chain K d v) (chain K d σ) =
      (d * X.degree v * n).negOnePow • chain K d (P.toFun n (X.simplices.map θ.op v) σ) := by
  rw [P.cross_chain, OrientedPairing.shuffle, Nat.zero_add, Finset.powersetCard_zero,
    Finset.sum_singleton, show EZ.sgn 0 ∅ = 1 from rfl, Int.cast_one, one_smul,
    OrientedPairing.term, gop_ext (EZ.bmono _) monotone_id (g := fun x => x) fun i hi => rfl,
    gop_id, Subsingleton.elim (gop n 0 _ _) θ, Int.cast_smul_eq_zsmul, ← Units.smul_def,
    show Y.simplices.map (𝟙 ⦋n⦌).op σ = σ by simp]

/-- The product with a vertex is injective on chains if it is injective on simplices. -/
theorem injective_cross (P : OrientedPairing X Y Z) (v : X.simplices _⦋0⦌)
    (h : ∀ n, Function.Injective
      (P.toFun n (X.simplices.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v))) :
    Function.Injective (P.cross K d (chain K d v)) :=
  injective_of_chain h (fun {m n} θ σ => by
      rw [P.map_toFun, ← Functor.map_comp_apply]
      rfl)
    (fun n σ => (P.reverse_right n _ σ).symm) (fun n => (d * X.degree v * n).negOnePow)
    fun σ => cross_vertex P v σ _

/-- The product with a vertex on the right is injective on chains if it is so on simplices. -/
theorem injective_flip_cross (P : OrientedPairing X Y Z) (v : Y.simplices _⦋0⦌)
    (h : ∀ n, Function.Injective fun σ =>
      P.toFun n σ (Y.simplices.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v)) :
    Function.Injective ((P.cross K d).flip (chain K d v)) :=
  injective_of_chain h (fun {m n} θ σ => by
      rw [P.map_toFun, ← Functor.map_comp_apply]
      rfl)
    (fun n σ => (P.reverse_left n σ _).symm) (fun _ => 1)
    fun σ => (P.cross_vertex_right σ v _).trans (one_smul _ _).symm

section Criterion

variable {R A B B' : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup B'] [Module R B'] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dB' : B' →ₗ[R] B'}

open ChainFactorization

/-- **An injective map** to a summand of a complex, the image of `p`, is a quasi-isomorphism if it
meets a subcomplex with the homology of the whole complex, in two ways: its image contains the
projection of the subcomplex, and every cycle is homologous to one that it sends to the
subcomplex. -/
theorem isHomologyIso_codRestrict (hdd : ∀ x, dA (dA x) = 0) {f : A →ₗ[R] B}
    (hf : Function.Injective f) (hfd : ∀ x, f (dA x) = dB (f x)) {p : B →ₗ[R] B}
    (hpd : ∀ y, p (dB y) = dB (p y)) (hpp : ∀ y, p (p y) = p y) (hpf : ∀ x, f x ∈ LinearMap.range p)
    (hd : ∀ y ∈ LinearMap.range p, dB y ∈ LinearMap.range p) {j : B' →ₗ[R] B}
    (hj : Function.Injective j) (h : IsHomologyIso dB' dB j)
    (hpj : ∀ y, p (j y) ∈ LinearMap.range f)
    (hr : ∀ x, dA x = 0 → ∃ x', x' - x ∈ LinearMap.range dA ∧ f x' ∈ LinearMap.range j) :
    IsHomologyIso dA (dB.restrict hd) (f.codRestrict _ hpf) := by
  have hp : ∀ y ∈ LinearMap.range p, p y = y := fun _ ⟨y, hy⟩ => hy ▸ hpp y
  have hjd : ∀ y, j (dB' y) = dB (j y) := LinearMap.congr_fun h.1
  have hA : ∀ c, dB (f c) = 0 → dA c = 0 := fun c hc => hf (by rw [hfd, hc, map_zero])
  refine ⟨LinearMap.ext fun x => Subtype.ext (hfd x), fun x hx ⟨w, hw⟩ => ?_, fun z hz => ?_⟩
  · obtain ⟨x', ⟨c, hc⟩, y, hy⟩ := hr x hx
    have hw : dB w = f x := congrArg Subtype.val hw
    have hx' : dA x' = 0 := by rw [← sub_add_cancel x' x, map_add, hx, ← hc, hdd, add_zero]
    obtain ⟨u, hu⟩ := h.2.1 y (hj (by rw [hjd, hy, ← hfd, hx', map_zero, map_zero]))
      ⟨w + f c, by rw [map_add, hw, ← hfd, hc, map_sub, add_sub_cancel, hy]⟩
    obtain ⟨c', hc'⟩ := hpj u
    refine ⟨c' - c, ?_⟩
    rw [map_sub, hc, sub_eq_iff_eq_add, add_sub_cancel]
    exact hf (by rw [hfd, hc', ← hpd, ← hjd, hu, hy, hp _ (hpf x')])
  · obtain ⟨y, hy, w, hw⟩ := h.2.2 z.1 (congrArg Subtype.val hz)
    obtain ⟨c, hc⟩ := hpj y
    refine ⟨c, hA c ?_, ⟨p w, w, rfl⟩, Subtype.ext ?_⟩
    · rw [hc, ← hpd, ← hjd, hy, map_zero, map_zero]
    · show dB (p w) = z.1 - f c
      rw [← hpd, hw, map_sub, hc, hp _ z.2]

end Criterion

end FurtherNotions.CircleCapping
