import Canon.Lemmas.LanglandsTheory.UnitAssociative.HomologyTensor

/-!
# The product of a map of tuples with two inputs

At a position with two inputs the values on classes of a map of tuples are a product of the
homology of the two inputs that adds degrees; when the map is a tensor product on homology,
functionals on the two factors multiply along it.

## Main results

* `LanglandsTheory.IsHomologyTensor.exists_pairProduct`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Koszul CommDGAlgCat

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {A B : ModuleTuple.{u} k} {G : A ⟶ B} {j : Fin B.index.card}

/-- **The product of two inputs** of a tensor product on homology. -/
theorem IsHomologyTensor.exists_pairProduct (hG : IsHomologyTensor G j) {i₁ i₂ : Fin A.index.card}
    (hne : i₁ ≠ i₂) (hfib : fibre G.indexHom j = {i₁, i₂}) :
    ∃ m : ∀ p q, (A.obj i₁).homology p → (A.obj i₂).homology q → (B.obj j).homology (p + q),
      (∀ (e : Fin A.index.card → ℤ) (ξ : ∀ c, (A.obj c).homology (e c)),
        (⟨_, classValue G j ξ⟩ : Σ n, (B.obj j).homology n) = ⟨_, m _ _ (ξ i₁) (ξ i₂)⟩) ∧
      ∀ (φ : ∀ i, (A.obj i₁).homology i →ₗ[A.alg.zeroHomology] A.alg.zeroHomology)
        (ψ : ∀ i, (A.obj i₂).homology i →ₗ[A.alg.zeroHomology] A.alg.zeroHomology),
        ∃ Φ : ∀ n, (B.obj j).homology n →+ A.alg.zeroHomology,
          ∀ p q a b, Φ _ (m p q a b) = φ p a * ψ q b := by
  classical
  let e : ℤ → ℤ → Fin A.index.card → ℤ := fun p q =>
    Function.update (Function.update 0 i₁ p) i₂ q
  have e₁ : ∀ p q, e p q i₁ = p := fun p q => by simp [e, hne]
  have e₂ : ∀ p q, e p q i₂ = q := fun p q => by simp [e]
  have hsum : ∀ p q, ∑ c ∈ fibre G.indexHom j, e p q c = p + q := fun p q => by
    rw [hfib, Finset.sum_pair hne, e₁, e₂]
  let z : ∀ p q, (A.obj i₁).cycles p → (A.obj i₂).cycles q → ∀ c, (A.obj c).cycles (e p q c) :=
    fun p q x y c =>
      if h₁ : c = i₁ then h₁ ▸ (⟨x.1, (e₁ p q).symm ▸ x.2⟩ : (A.obj i₁).cycles (e p q i₁))
      else if h₂ : c = i₂ then h₂ ▸ (⟨y.1, (e₂ p q).symm ▸ y.2⟩ : (A.obj i₂).cycles (e p q i₂))
      else 0
  have z₁ : ∀ p q x y, (z p q x y i₁).1 = x.1 := fun p q x y => congrArg Subtype.val (dif_pos rfl)
  have z₂ : ∀ p q x y, (z p q x y i₂).1 = y.1 := fun p q x y => by
    simp only [z]
    rw [dif_neg hne.symm]
    exact congrArg Subtype.val (dif_pos trivial)
  have hmem : ∀ p q x y, (G.maps j).toFun (cycleTuple (z p q x y)) ∈ (B.obj j).cycles (p + q) :=
    fun p q x y => (congrArg (fun m => _ ∈ (B.obj j).cycles m) (hsum p q)).mp
      (toFun_mem_cycles G j _)
  refine ⟨fun p q a b => QuotientAddGroup.mk ⟨_, hmem p q a.out b.out⟩, ?key, fun φ ψ => ?_⟩
  case key =>
    intro d ξ
    obtain ⟨x, rfl⟩ : ∃ x : ∀ c, (A.obj c).cycles (d c), (fun c => QuotientAddGroup.mk (x c)) = ξ :=
      ⟨fun c => (ξ c).out, funext fun c => QuotientAddGroup.out_eq' _⟩
    let x' : ∀ c, (A.obj c).cycles (d c) := fun c =>
      (QuotientAddGroup.mk (x c) : (A.obj c).homology (d c)).out
    refine Eq.trans (congrArg (Sigma.mk _) (classValue_congr G j fun c _ =>
      (QuotientAddGroup.out_eq' (QuotientAddGroup.mk (x c) : (A.obj c).homology (d c))).symm)) ?_
    refine (congrArg (Sigma.mk _) (classValue_mk G j x')).trans
      (apply_mk_congr (N := B.obj j) (fun n w => (⟨n, w⟩ : Σ n, (B.obj j).homology n)) ?_ ?_ _ _)
    · rw [hfib, Finset.sum_pair hne]
    · refine (G.maps j).congr' fun c hc => ?_
      rw [hfib, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact DGModule.Homog.ext (e₁ _ _).symm (z₁ _ _ _ _).symm
      · exact DGModule.Homog.ext (e₂ _ _).symm (z₂ _ _ _ _).symm
  let χ : ∀ c i, (A.obj c).homology i →ₗ[A.alg.zeroHomology] A.alg.zeroHomology := fun c i =>
    if h₁ : c = i₁ then h₁ ▸ φ i else if h₂ : c = i₂ then h₂ ▸ ψ i else 0
  obtain ⟨Φ, hΦ⟩ := hG.detect χ
  refine ⟨Φ, fun p q a b => ?_⟩
  have h := hΦ (e p q) fun c => QuotientAddGroup.mk (z p q a.out b.out c)
  rw [classValue_mk] at h
  refine Eq.trans ?_ ((h.trans ((Finset.prod_congr hfib fun _ _ => rfl).trans
    (Finset.prod_pair hne))).trans (congrArg₂ (· * ·) ?_ ?_))
  · exact apply_mk_congr (fun n w => Φ n w) (hsum p q).symm rfl _ _
  · refine (apply_mk_congr (fun n w => χ i₁ n w) (e₁ p q) (y := a.out.1) (z₁ p q _ _) _ a.out.2).trans ?_
    simp [χ]
  · refine (apply_mk_congr (fun n w => χ i₂ n w) (e₂ p q) (y := b.out.1) (z₂ p q _ _)
      _ b.out.2).trans ?_
    simp [χ, hne.symm]

end LanglandsTheory

end
