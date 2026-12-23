import Canon.Lemmas.LanglandsStatement.Hecke.ModificationCoords

/-!
# Bounds of modifications along a band ideal

Along a band ideal the lattices of two modifications of a torsor are moved into each other by a
power of the ideal, and a lattice is determined by its multiples by a power.  A finite projective
module has finitely many elements spanning it modulo a power over the parameters.

## Main results

* `BeilinsonDrinfeldGrassmannian.IsBandIdeal.le_of_smul_le_smul`
* `BeilinsonDrinfeldGrassmannian.IsBandIdeal.exists_pow_smul_rowsImage_le`
* `BeilinsonDrinfeldGrassmannian.IsBandIdeal.exists_spanning`
-/

noncomputable section

universe u

open HopfAlgebra
open scoped TensorProduct

namespace BeilinsonDrinfeldGrassmannian.IsBandIdeal

variable {R S K : Type u} [CommRing R] [CommRing S] [CommRing K] [Algebra R S] [Algebra S K]
  {I : Ideal S} (hI : IsBandIdeal R K I)

include hI

/-- A submodule of a module over `K` is determined by its multiples by a power of the ideal. -/
theorem le_of_smul_le_smul {M : Type*} [AddCommGroup M] [Module S M] [Module K M]
    [IsScalarTower S K M] {Λ Λ' : Submodule S M} {m : ℕ} (h : (I ^ m) • Λ ≤ (I ^ m) • Λ') :
    Λ ≤ Λ' := by
  obtain ⟨r, t, q, ht, hq, h1⟩ := hI.exists_inverse_family m
  intro w hw
  have hdiv : ∀ j, q j • t j • w ∈ Λ' := fun j => by
    refine Submodule.smul_induction_on (p := fun u => q j • u ∈ Λ')
      (h (Submodule.smul_mem_smul (ht j) hw)) (fun s hs u hu => ?_) fun a b ha hb => by
        rw [smul_add]; exact add_mem ha hb
    obtain ⟨y, hy⟩ := hq j s hs
    rw [← algebraMap_smul K s u, smul_smul, mul_comm, ← hy, algebraMap_smul]
    exact Submodule.smul_mem _ _ hu
  rw [← one_smul K w, ← h1, Finset.sum_smul]
  exact sum_mem fun j _ => by rw [mul_comm, mul_smul, algebraMap_smul]; exact hdiv j

/-- A finite projective module is spanned over the parameters by finitely many elements modulo a
power of the ideal. -/
theorem exists_spanning {E : Type u} [AddCommGroup E] [Module S E] [Module.Projective S E]
    [Module.Finite S E] [Module R E] [IsScalarTower R S E] (e : ℕ) :
    ∃ (ι : Type u) (_ : Fintype ι) (z : ι → E),
      ∀ v, ∃ r, v - Fintype.linearCombination R z r ∈ (I ^ e) • (⊤ : Submodule S E) := by
  have : Module.Finite R (E ⧸ (I ^ e) • (⊤ : Submodule S E)) := by
    obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' S E
    have := hI.finite_quotient e
    let back : Fin n → (S ⧸ I ^ e) →ₗ[R] E ⧸ (I ^ e) • (⊤ : Submodule S E) := fun l =>
      ((Submodule.liftQ (I ^ e) (((I ^ e) • (⊤ : Submodule S E)).mkQ ∘ₗ
        LinearMap.toSpanSingleton S E (p (Pi.single l 1))) fun s hs =>
          (Submodule.Quotient.mk_eq_zero _).2
            (Submodule.smul_mem_smul hs trivial))).restrictScalars R
    refine Module.Finite.of_surjective (∑ l, back l ∘ₗ LinearMap.proj l) fun w => ?_
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ w
    obtain ⟨u, rfl⟩ := hp v
    refine ⟨fun l => Ideal.Quotient.mk _ (u l), ?_⟩
    conv_rhs => rw [pi_eq_sum_univ' u, map_sum, map_sum]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul]
    rfl
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R (E ⧸ (I ^ e) • (⊤ : Submodule S E))
  choose z hz using fun i : ULift.{u} (Fin n) =>
    Submodule.mkQ_surjective _ (p (Pi.single i.down 1))
  refine ⟨ULift.{u} (Fin n), inferInstance, z, fun v => ?_⟩
  obtain ⟨r, hr⟩ := hp (((I ^ e) • (⊤ : Submodule S E)).mkQ v)
  refine ⟨fun i => r i.down, (Submodule.Quotient.eq _).1 (hr.symm.trans ?_)⟩
  conv_lhs => rw [pi_eq_sum_univ' r, map_sum]
  rw [← Submodule.mkQ_apply, Fintype.linearCombination_apply, map_sum]
  refine (Fintype.sum_equiv Equiv.ulift _ _ fun i => ?_).symm
  rw [← algebraMap_smul S (r i.down) (z i), map_smul, hz, map_smul, algebraMap_smul]
  rfl

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra k S] [Algebra k K]
  [IsScalarTower k S K] {P : AffineTorsor k H K} [Algebra S P] [IsScalarTower S K P]
  {n : ℕ} {c : Fin n → Fin n → H}

/-- **The lattices of two modifications are moved into each other by a power of the ideal.** -/
theorem exists_pow_smul_rowsImage_le (hc : FDComod.IsComatrix (k := k) c)
    {Q Q' : AffineTorsor k H S} (g : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) Q P)
    (g' : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) Q' P) :
    ∃ m, (I ^ m) • g'.rowsImage c ≤ g.rowsImage c := by
  classical
  let φ : Q.rows c →ₗ[S] P.isAlgebraCoaction.equivariantRows c P.isTorsor.isInvariantOver :=
    { toFun := g.mapRows
      map_add' := map_add g.mapRows
      map_smul' := fun b v => (g.mapRows_smul b v).trans (algebraMap_smul K b _) }
  have hsurj := (g.bijective_liftBaseChange_rows (fun _ => rfl) hc φ fun _ => rfl).2
  -- every section is moved into the lattice by some power
  have key : ∀ w ∈ g'.rowsImage c, ∃ N, ∀ t ∈ I ^ N, t • w ∈ g.rowsImage c := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨x, hx⟩ := hsurj ⟨_, g'.comp_mem_rows hv⟩
    suffices ∀ x, ∃ N, ∀ t ∈ I ^ N,
        t • (φ.liftBaseChange K x : Fin n → P.A) ∈ g.rowsImage c by
      obtain ⟨N, hN⟩ := this x
      exact ⟨N, fun t ht => cast (congrArg (· ∈ g.rowsImage c)
        (congrArg (t • ·) (congrArg Subtype.val hx))) (hN t ht)⟩
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, fun t _ => by simp⟩
    | tmul b v =>
      obtain ⟨N, hN⟩ := hI.exists_pow_mul_mem b
      refine ⟨N, fun t ht => ?_⟩
      obtain ⟨y, hy⟩ := hN t ht
      rw [LinearMap.liftBaseChange_tmul, Submodule.coe_smul, ← algebraMap_smul K t, smul_smul, ← hy,
        algebraMap_smul]
      exact Submodule.smul_mem _ _ ⟨v, v.2, rfl⟩
    | add a b ha hb =>
      obtain ⟨N, hN⟩ := ha
      obtain ⟨N', hN'⟩ := hb
      refine ⟨max N N', fun t ht => ?_⟩
      rw [map_add, Submodule.coe_add, smul_add]
      exact add_mem (hN t (Ideal.pow_le_pow_right (le_max_left _ _) ht))
        (hN' t (Ideal.pow_le_pow_right (le_max_right _ _) ht))
  have := Q'.isTorsor.finite_equivariantRows hc
  have hfg : (g'.rowsImage c).FG :=
    Submodule.FG.map _ (Module.Finite.iff_fg.1 (inferInstanceAs (Module.Finite S
      (Q'.isAlgebraCoaction.equivariantRows c Q'.isTorsor.isInvariantOver))))
  obtain ⟨G, hG⟩ := hfg
  choose N hN using fun w : G => key w.1 (hG ▸ Submodule.subset_span w.2)
  refine ⟨G.attach.sup N, Submodule.smul_le.2 fun t ht w hw => ?_⟩
  rw [← hG] at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    exact hN ⟨w, hw⟩ t (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_attach G ⟨w, hw⟩)) ht)
  | zero => rw [smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul s a _ ha => rw [smul_comm]; exact Submodule.smul_mem _ s ha

end BeilinsonDrinfeldGrassmannian.IsBandIdeal
