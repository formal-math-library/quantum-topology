/-
The collapsed homology of a component with many marks.
-/
import Canon.Lemmas.Grid.Torsion.Join
import Canon.Lemmas.Grid.Torsion.KnotMinus

/-!
# Many marks on one component

Marking a further column of the component of the marks doubles the collapsed homology, so the
homology with several marks on one component consists of copies of that with one mark.  An
injective map of two such homologies that commutes with the variables compares the torsion orders
of minus grid homology.

## Main results

* `Grid.Diagram.exists_prod_equiv_insertMark`: one mark more.
* `Grid.Diagram.exists_pi_equiv_collapsedHomology`: any number of marks.
* `Grid.Diagram.powTorsionOrder_markedMinusHomology_le_of_injective`: the comparison.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n n' l l' : ℕ}

/-- **One mark more on the component of the marks** doubles the collapsed homology. -/
theorem exists_prod_equiv_insertMark (G : Diagram n) {m : Fin (l + 1) → Fin n} {j' : Fin n}
    (hcomp : G.comp j' = G.comp (m 0)) (hj' : j' ∉ Set.range m)
    (m₁ : Fin (l + 1 + 1) → Fin n) (hm₁ : Set.range m₁ = insert j' (Set.range m)) :
    ∃ e : (G.collapsedHomology m × G.collapsedHomology m) ≃ₗ[ZMod 2] G.collapsedHomology m₁,
      ∀ p, e (G.collapsedVar m p.1, G.collapsedVar m p.2) = G.collapsedVar m₁ (e p) := by
  have h0 : m 0 ∈ Set.range m₁ := hm₁ ▸ Set.mem_insert_of_mem _ ⟨0, rfl⟩
  obtain ⟨q, hq⟩ := (G.comp_eq_comp_iff.1 hcomp.symm).exists_nat_pow_eq
  let U : Gens n →ₗ[ZMod 2] Gens n :=
    mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m 0) + mulVar (ZMod 2) (Equiv.Perm (Fin n)) j'
  let f₀ : Gens n →ₗ[ZMod 2] Gens n :=
    ∑ s ∈ Finset.range q, G.countOp (ZMod 2) ∅ (Pi.single ((G.next ^ (s + 1)) (m 0)) 1)
  have hdf : ∀ z, G.countOp (ZMod 2) ∅ 0 (f₀ z) = U z + f₀ (G.countOp (ZMod 2) ∅ 0 z) := fun z => by
    have hz := LinearMap.congr_fun (G.countOp_homotopy_sum (k := ZMod 2) ∅ (m 0) q) z
    simp only [blockedMulVar, Finset.notMem_empty, if_false, hq] at hz
    change G.countOp (ZMod 2) ∅ 0 (f₀ z) + f₀ (G.countOp (ZMod 2) ∅ 0 z) = U z at hz
    rw [← hz, add_assoc, ZModModule.add_self, add_zero]
  have hf₀U : ∀ i, f₀ ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) i =
      mulVar (ZMod 2) (Equiv.Perm (Fin n)) i ∘ₗ f₀ := fun i => by
    refine LinearMap.ext fun z => ?_
    simp only [f₀, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ =>
      (LinearMap.congr_fun (G.mulVar_comp_countOp (k := ZMod 2) ∅
        (Pi.single ((G.next ^ (a + 1)) (m 0)) 1) i) z).symm
  have hUd : ∀ z, G.countOp (ZMod 2) ∅ 0 (U z) = U (G.countOp (ZMod 2) ∅ 0 z) := fun z => by
    have h1 := LinearMap.congr_fun (G.mulVar_comp_countOp (k := ZMod 2) ∅ 0 (m 0)) z
    have h2 := LinearMap.congr_fun (G.mulVar_comp_countOp (k := ZMod 2) ∅ 0 j') z
    simp only [LinearMap.comp_apply] at h1 h2
    simp only [U, LinearMap.add_apply, map_add, h1, h2]
  have hUR : ∀ z, U z ∈ collapseRel m₁ := fun z => by
    obtain ⟨a, ha⟩ := h0
    obtain ⟨b, hb⟩ : j' ∈ Set.range m₁ := hm₁ ▸ Set.mem_insert _ _
    simp only [U, LinearMap.add_apply, ← ha, ← hb]
    exact mulVar_add_mulVar_mem_collapseRel m₁ a b z
  have hsplit : ∀ r ∈ collapseRel m₁, ∃ r' ∈ collapseRel m, ∃ y, r = r' + U y := fun r hr =>
    exists_add_of_mem_collapseRel_insert hm₁ ⟨0, rfl⟩ hr
  have hcancel : ∀ z, U z ∈ collapseRel m → z ∈ collapseRel m := fun z hz => by
    refine mem_collapseRel_of_mulVar_add_mem (fun t ht => hj' ⟨t, ht⟩) 0 ?_
    simpa only [U, LinearMap.add_apply, add_comm] using hz
  have hle : collapseRel m ≤ collapseRel m₁ := fun r hr => by
    rw [collapseRel_eq_of_range_eq (m' := (Fin.snoc m j' : Fin (l + 1 + 1) → Fin n))
      (hm₁.trans (Fin.range_snoc ..).symm), collapseRel_eq_sup_last, Fin.snoc_comp_castSucc]
    exact Submodule.mem_sup_left hr
  have hfR : ∀ r ∈ collapseRel m, f₀ r ∈ collapseRel m := fun r hr =>
    Submodule.mem_comap.1 (collapseRel_le_comap f₀ (fun t => hf₀U (m t)) hr)
  obtain ⟨i, hi⟩ := G.exists_isInduced_id_of_le hle
  obtain ⟨f, hf⟩ := (G.existsUnique_isInduced m₁ G m₁ f₀
    (collapseRel_le_comap f₀ fun t => hf₀U (m₁ t)) fun z => by
      rw [hdf, ZModModule.sub_eq_add, add_left_comm, ZModModule.add_self, add_zero]
      exact hUR z).exists
  have hvi := collapsedVar_comp_of_isInduced_id h0 hi
  have hvf : G.collapsedVar m₁ ∘ₗ f = f ∘ₗ G.collapsedVar m₁ :=
    ((G.isInduced_collapsedVar m₁).comp hf).unique
      (by simpa [hf₀U] using hf.comp (G.isInduced_collapsedVar m₁))
  have hbij : Function.Bijective (LinearMap.coprod i (f ∘ₗ i)) :=
    ⟨injective_coprod_of_homotopy hdf hUd hsplit hcancel hfR hi hf,
      surjective_coprod_of_homotopy hdf hUd hsplit hcancel hfR hi hf⟩
  refine ⟨LinearEquiv.ofBijective _ hbij, fun p => ?_⟩
  have h1 := LinearMap.congr_fun hvi p.1
  have h2 := LinearMap.congr_fun hvi p.2
  have h3 := LinearMap.congr_fun hvf (i p.2)
  simp only [LinearMap.comp_apply] at h1 h2 h3
  simp only [LinearEquiv.ofBijective_apply, LinearMap.coprod_apply, LinearMap.comp_apply, map_add,
    h1, h2, h3]

/-- **Several marks on one component**: the collapsed homology consists of copies of that with
the first mark alone. -/
theorem exists_pi_equiv_collapsedHomology (G : Diagram n) :
    ∀ {l : ℕ} (m : Fin (l + 1) → Fin n), Function.Injective m →
      (∀ t, G.comp (m t) = G.comp (m 0)) →
      ∃ e : (Fin (2 ^ l) → G.collapsedHomology (fun _ : Fin 1 => m 0)) ≃ₗ[ZMod 2]
          G.collapsedHomology m,
        ∀ p, e (fun a => G.collapsedVar _ (p a)) = G.collapsedVar m (e p) := by
  intro l
  induction l with
  | zero =>
    intro m _ _
    obtain ⟨a, rfl⟩ : ∃ a, m = fun _ => a :=
      ⟨m 0, funext fun t => by rw [Fin.fin_one_eq_zero t]⟩
    exact ⟨LinearEquiv.funUnique (Fin 1) _ _, fun p => rfl⟩
  | succ l ih =>
    intro m hm hcomp
    obtain ⟨e, he⟩ := ih (m ∘ Fin.castSucc) (hm.comp (Fin.castSucc_injective _))
      fun t => hcomp t.castSucc
    obtain ⟨e₁, he₁⟩ := G.exists_prod_equiv_insertMark (m := m ∘ Fin.castSucc)
      (j' := m (Fin.last _)) (hcomp (Fin.last _))
      (fun ⟨t, ht⟩ => Fin.castSucc_ne_last t (hm ht)) m (by
        conv_lhs => rw [← Fin.snoc_init_self m]
        exact Fin.range_snoc ..)
    refine ⟨(LinearEquiv.funCongrLeft (ZMod 2) _
        (finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two])))).trans
      ((LinearEquiv.sumArrowLequivProdArrow _ _ (ZMod 2) _).trans ((e.prodCongr e).trans e₁)),
      fun p => ?_⟩
    refine Eq.trans ?_ (he₁ _)
    show e₁ _ = e₁ _
    congr 1
    exact Prod.ext (he _) (he _)

/-- An additive map that commutes with the variable is linear over `F₂[v]`. -/
theorem exists_linearMap_of_X_smul {M N : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin 1) (ZMod 2)) M] [AddCommGroup N]
    [Module (MvPolynomial (Fin 1) (ZMod 2)) N] (f : M →+ N)
    (hf : ∀ x, f ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • x) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • f x) :
    ∃ F : M →ₗ[MvPolynomial (Fin 1) (ZMod 2)] N, ∀ x, F x = f x := by
  refine ⟨{ f with map_smul' := fun p x => ?_ }, fun _ => rfl⟩
  change f (p • x) = p • f x
  induction p using MvPolynomial.induction_on generalizing x with
  | C a => rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;> simp
  | add p q hp hq => rw [add_smul, add_smul, map_add, hp, hq]
  | mul_X p i hp => rw [Subsingleton.elim i 0, mul_smul, mul_smul, hp, hf]

/-- **An injective map of the homologies with many marks compares the torsion orders.** -/
theorem powTorsionOrder_markedMinusHomology_le_of_injective (G : Diagram n) (G' : Diagram n')
    {m : Fin (l + 1) → Fin n} {m' : Fin (l' + 1) → Fin n'} (hm : Function.Injective m)
    (hm' : Function.Injective m') (hcomp : ∀ t, G.comp (m t) = G.comp (m 0))
    (hcomp' : ∀ t, G'.comp (m' t) = G'.comp (m' 0))
    (φ : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m') (hφ : Function.Injective φ)
    (hv : ∀ x, φ (G.collapsedVar m x) = G'.collapsedVar m' (φ x)) :
    Module.powTorsionOrder (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))
        (G.markedMinusHomology (ZMod 2) (fun _ => 1) (fun _ : Fin 1 => m 0)) ≤
      Module.powTorsionOrder (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))
        (G'.markedMinusHomology (ZMod 2) (fun _ => 1) (fun _ : Fin 1 => m' 0)) := by
  obtain ⟨e, he⟩ := G.exists_pi_equiv_collapsedHomology m hm hcomp
  obtain ⟨e', he'⟩ := G'.exists_pi_equiv_collapsedHomology m' hm' hcomp'
  obtain ⟨g, hg⟩ := G.exists_collapsedHomology_addEquiv fun _ : Fin 1 => m 0
  obtain ⟨g', hg'⟩ := G'.exists_collapsedHomology_addEquiv fun _ : Fin 1 => m' 0
  obtain ⟨ψ, hψ, hψv⟩ : ∃ ψ : G.collapsedHomology (fun _ : Fin 1 => m 0) →ₗ[ZMod 2]
      (Fin (2 ^ l') → G'.collapsedHomology (fun _ : Fin 1 => m' 0)), Function.Injective ψ ∧
      ∀ x, ψ (G.collapsedVar _ x) = fun a => G'.collapsedVar _ (ψ x a) := by
    refine ⟨e'.symm.toLinearMap ∘ₗ φ ∘ₗ e.toLinearMap ∘ₗ LinearMap.pi fun _ => LinearMap.id,
      fun x y hxy => congrFun (e.injective (hφ (e'.symm.injective hxy))) ⟨0, Nat.two_pow_pos l⟩,
      fun x => ?_⟩
    refine e'.injective ?_
    rw [he']
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [← hv, ← he]
    rfl
  let f : G.markedMinusHomology (ZMod 2) (fun _ => 1) (fun _ : Fin 1 => m 0) →+
      (Fin (2 ^ l') → G'.markedMinusHomology (ZMod 2) (fun _ => 1) (fun _ : Fin 1 => m' 0)) :=
    (AddMonoidHom.pi fun a => g'.symm.toAddMonoidHom.comp
      ((LinearMap.proj a).comp ψ).toAddMonoidHom).comp g.toAddMonoidHom
  have hfa : ∀ x a, g' (f x a) = ψ (g x) a := fun x a => g'.apply_symm_apply _
  obtain ⟨F, hF⟩ := exists_linearMap_of_X_smul f fun x => funext fun a => g'.injective (by
    rw [hfa, hg, hψv, Pi.smul_apply, hg', hfa])
  refine (Module.powTorsionOrder_le_of_injective F fun x y hxy => ?_).trans_eq
    Module.powTorsionOrder_pi
  rw [hF, hF] at hxy
  exact g.injective (hψ (funext fun a => by rw [← hfa, hxy, hfa]))

end Diagram

end Grid
